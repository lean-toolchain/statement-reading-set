import StatementReadingSet.Util
import Lean
import StatementReadingSet.Config
import StatementReadingSet.Decl
/-! Trust classification: which modules/declarations are folded as "no need to read". -/
namespace StatementReadingSet
open Lean

structure TrustCtx where
  /-- module prefix → source label, longest prefix first -/
  moduleRoots : Array (Name × String)
  /-- declarations listed in enabled `names_file` sources -/
  userNames : Std.HashMap Name String
  /-- label order for folding: core, packages by name, user sources in config order -/
  labelOrder : Array String
  deriving Inhabited

private def defaultRoots : List (String × List String) :=
  [("mathlib", ["Mathlib"]), ("batteries", ["Batteries"]), ("Qq", ["Qq"]), ("aesop", ["Aesop"]),
   ("plausible", ["Plausible"]), ("proofwidgets", ["ProofWidgets"]),
   ("LeanSearchClient", ["LeanSearchClient"]), ("importGraph", ["ImportGraph"])]

/-- Top-level module roots of a Lake package checkout: its top-level `*.lean` files. -/
def packageRoots (pkgDir : System.FilePath) : IO (Array String) := do
  if !(← pkgDir.isDir) then return #[]
  let mut out := #[]
  for e in ← pkgDir.readDir do
    if e.fileName.endsWith ".lean" && e.fileName != "lakefile.lean" then
      out := out.push (Str.dropRight e.fileName 5)
  return out.qsort (· < ·)

def findPackageDir (packagesDir : System.FilePath) (pkg : String) : IO (Option System.FilePath) := do
  if !(← packagesDir.isDir) then return none
  for e in ← packagesDir.readDir do
    if e.fileName.toLower == pkg.toLower then return some e.path
  return none

def rootsFor (packagesDir : System.FilePath) (pkg : String) : IO (Array String) := do
  let found ← match ← findPackageDir packagesDir pkg with
    | some d => packageRoots d
    | none => pure #[]
  if !found.isEmpty then return found
  return ((defaultRoots.find? (·.1.toLower == pkg.toLower)).map (·.2.toArray)).getD #[]

def TrustCtx.build (cfg : Config) (packagesDir repoRoot : System.FilePath) : IO TrustCtx := do
  let mut roots : Array (Name × String) := #[]
  for m in cfg.trustModules do roots := roots.push (m.toName, "trusted:core")
  let pkgs := cfg.trustPackages.qsort (· < ·)
  for p in pkgs do
    for r in ← rootsFor packagesDir p do roots := roots.push (r.toName, s!"trusted:{p}")
  let mut userNames : Std.HashMap Name String := {}
  let mut userLabels := #[]
  for s in cfg.sources do
    if !s.enabled then continue
    let label := s!"user:{s.name}"
    userLabels := userLabels.push label
    if let some p := s.package then
      for r in ← rootsFor packagesDir p do roots := roots.push (r.toName, label)
    if let some f := s.namesFile then
      let path := if (System.FilePath.mk f).isAbsolute then System.FilePath.mk f else repoRoot / f
      if ← path.pathExists then
        for line in (← IO.FS.readFile path).splitOn "\n" do
          let l := Str.trim line
          if !l.isEmpty && !l.startsWith "#" then userNames := userNames.insert l.toName label
      else
        IO.eprintln s!"srs: warning: names_file not found: {path}"
  -- longest prefix wins
  let sortedRoots := roots.qsort fun a b => a.1.getNumParts > b.1.getNumParts ||
    (a.1.getNumParts == b.1.getNumParts && a.1.toString < b.1.toString)
  let pkgLabels := pkgs.map (s!"trusted:{·}")
  return { moduleRoots := sortedRoots, userNames, labelOrder := #["trusted:core"] ++ pkgLabels ++ userLabels }

/-- Source label if `n` is trusted (by package/module or user list), else `none`. -/
def TrustCtx.label? (t : TrustCtx) (env : Environment) (n : Name) : Option String :=
  let byModule := (moduleOf? env n).bind fun m =>
    (t.moduleRoots.find? fun (r, _) => r.isPrefixOf m).map (·.2)
  match byModule with
  | some l => if l.startsWith "trusted:" then some l else (t.userNames.get? n).orElse fun _ => some l
  | none => t.userNames.get? n

def TrustCtx.isTrustedLabel (l : String) : Bool := l.startsWith "trusted:"

end StatementReadingSet
