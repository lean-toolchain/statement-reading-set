import StatementReadingSet.Util
import Lean
import StatementReadingSet.Types
import StatementReadingSet.Decl
/-! Source locations: declaration ranges, file paths, source text, line counts. -/
namespace StatementReadingSet
open Lean

structure SourceCtx where
  repoRoot : System.FilePath
  /-- directories to look up `Mod/Sub.lean` in (repo first, then package checkouts) -/
  roots : Array System.FilePath
  deriving Inhabited

/-- `srcDir` values declared in the repository's Lake configuration (module names are relative
to them). -/
def lakeSrcDirs (repoRoot : System.FilePath) : IO (Array String) := do
  let mut out := #[]
  for f in ["lakefile.toml", "lakefile.lean"] do
    let p := repoRoot / f
    if !(← p.pathExists) then continue
    for line in (← IO.FS.readFile p).splitOn "\n" do
      let l := Str.trim line
      if l.startsWith "srcDir" then
        match l.splitOn "\"" with
        | _ :: d :: _ =>
          let d := if d.startsWith "./" then Str.drop d 2 else d
          if !d.isEmpty && d != "." && !out.contains d then out := out.push d
        | _ => pure ()
  return out

def SourceCtx.build (repoRoot packagesDir : System.FilePath) : IO SourceCtx := do
  let mut roots := #[repoRoot]
  for d in ← lakeSrcDirs repoRoot do roots := roots.push (repoRoot / d)
  if ← packagesDir.isDir then
    let es ← packagesDir.readDir
    for e in es.qsort (·.fileName < ·.fileName) do roots := roots.push e.path
  return { repoRoot, roots }

def SourceCtx.fileOf? (s : SourceCtx) (mod : Name) : IO (Option System.FilePath) := do
  let rel := System.mkFilePath (mod.components.map toString) |>.addExtension "lean"
  for r in s.roots do
    let p := r / rel
    if ← p.pathExists then return some p
  return none

/-- Path relative to the repository root when inside it. -/
def SourceCtx.display (s : SourceCtx) (p : System.FilePath) : String :=
  let root := s.repoRoot.toString
  let root := if root.endsWith "/" then root else root ++ "/"
  if p.toString.startsWith root then (Str.drop p.toString root.length) else p.toString

structure DeclSource where
  file : Option String := none
  range : Option Range' := none
  lines : Nat := 0
  text : Option String := none
  deriving Inhabited

def toRange (r : DeclarationRange) : Range' :=
  { start := { line := r.pos.line, col := r.pos.column }, «end» := { line := r.endPos.line, col := r.endPos.column } }

instance : MonadEnv (ReaderT Environment IO) where
  getEnv := read
  modifyEnv _ := pure ()

def declRange? (env : Environment) (n : Name) : IO (Option DeclarationRange) := do
  let r ← (findDeclarationRanges? n : ReaderT Environment IO _) |>.run env
  return r.map (·.range)

def lineCount (env : Environment) (n : Name) : IO Nat := do
  return match ← declRange? env n with
    | some r => r.endPos.line - r.pos.line + 1
    | none => 0

/-- Full source information for a (custom) declaration. -/
def declSource (s : SourceCtx) (env : Environment) (n : Name) : IO DeclSource := do
  let some r ← declRange? env n | return {}
  let lines := r.endPos.line - r.pos.line + 1
  let some mod := moduleOf? env n | return { range := toRange r, lines }
  let some path ← s.fileOf? mod | return { range := toRange r, lines }
  let content ← IO.FS.readFile path
  let ls := (content.splitOn "\n").toArray
  let sel := ls.extract (r.pos.line - 1) r.endPos.line
  let sel := if sel.size > 0 then
      let sel := sel.set! (sel.size - 1) (Str.take sel[sel.size - 1]! r.endPos.column)
      sel.set! 0 (Str.drop sel[0]! r.pos.column)
    else sel
  return { file := s.display path, range := toRange r, lines, text := "\n".intercalate sel.toList }

end StatementReadingSet
