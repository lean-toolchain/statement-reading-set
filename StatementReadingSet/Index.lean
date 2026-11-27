import Lean
import StatementReadingSet.StructHash
import StatementReadingSet.Trust
/-! Trusted index: structural hash of every trusted def/structure/inductive/class/instance. Cached on disk. -/
namespace StatementReadingSet
open Lean

structure TrustedIndex where
  byHash : Std.HashMap String (Array Name) := {}
  byName : Std.HashMap Name String := {}
  deriving Inhabited

def indexableKind (k : String) : Bool :=
  k == "def" || k == "abbrev" || k == "instance" || k == "structure" || k == "class" || k == "inductive"

def TrustedIndex.insert (ix : TrustedIndex) (n : Name) (h : String) : TrustedIndex :=
  { byHash := ix.byHash.insert h ((ix.byHash.getD h #[]).push n), byName := ix.byName.insert n h }

def TrustedIndex.toJson (ix : TrustedIndex) : Json :=
  let entries := ix.byName.toArray.qsort (fun a b => Name.lt a.1 b.1)
  Json.arr (entries.map fun (n, h) => Json.arr #[Lean.toJson n.toString, Lean.toJson h])

def TrustedIndex.ofJson (j : Json) : Except String TrustedIndex := do
  let arr ← j.getArr?
  arr.foldlM (init := {}) fun ix e => do
    let n ← (← e.getArrVal? 0).getStr?
    let h ← (← e.getArrVal? 1).getStr?
    return ix.insert n.toName h

/-- Candidates for the index: trusted, non-auxiliary, indexable declarations. -/
def indexCandidates (env : Environment) (isTrusted : Name → Bool) : Array Name :=
  let all := env.constants.fold (init := #[]) fun acc n _ =>
    if isTrusted n && !isAuxName env n && (classifyRef env n matches .node _)
       && indexableKind (declKind env n) then acc.push n else acc
  all.qsort Name.lt

def buildIndex (env : Environment) (isTrusted : Name → Bool) (names : Array Name) : TrustedIndex :=
  names.foldl (init := {}) fun ix n => ix.insert n (trustedHash env isTrusted n)

/-- Load the cached index for `key`, or build and store it. -/
def loadOrBuildIndex (env : Environment) (isTrusted : Name → Bool) (key : String) (rebuild : Bool) :
    IO TrustedIndex := do
  let home := (← IO.getEnv "XDG_CACHE_HOME").getD (((← IO.getEnv "HOME").getD ".") ++ "/.cache")
  let dir : System.FilePath := home / "srs"
  let path := dir / s!"{key}.index.json"
  if !rebuild && (← path.pathExists) then
    match Json.parse (← IO.FS.readFile path) >>= TrustedIndex.ofJson with
    | .ok ix => return ix
    | .error _ => pure ()
  let t0 ← IO.monoMsNow
  let names := indexCandidates env isTrusted
  IO.eprintln s!"srs: building trusted index ({names.size} declarations)…"
  let ix := buildIndex env isTrusted names
  IO.FS.createDirAll dir
  IO.FS.writeFile path ix.toJson.compress
  IO.eprintln s!"srs: trusted index built in {(← IO.monoMsNow) - t0} ms → {path}"
  return ix

end StatementReadingSet
