import Lean
import StatementReadingSet.Types
import StatementReadingSet.Render
/-! `srs diff`: compare two reading-set JSON files (`srs/diff@1`). -/
namespace StatementReadingSet
open Lean

structure Delta where
  read_decls : Int
  read_lines : Int
  deriving ToJson, FromJson

structure NewSuggestion where
  name : String
  replace_with : String
  saves_lines : Nat
  deriving ToJson, FromJson, BEq

structure TheoremDiff where
  root : String
  delta : Delta
  added : Array String
  removed : Array String
  changed : Array String
  new_suggestions : Array NewSuggestion
  deriving ToJson, FromJson

structure DiffResult where
  schema : String := "srs/diff@1"
  theorems : Array TheoremDiff
  deriving ToJson, FromJson

private def sugg (r : TheoremResult) : Array NewSuggestion :=
  r.read.foldl (init := #[]) fun acc i =>
    acc ++ i.suggestions.map fun s => { name := i.name, replace_with := s.replace_with, saves_lines := s.saves_lines }

def diffResults (base head : ReadingSet) : DiffResult := Id.run do
  let mut out := #[]
  for h in head.results do
    let b? := base.results.find? (·.root == h.root)
    let bRead := (b?.map (·.read)).getD #[]
    let bNames := bRead.map (·.name)
    let hNames := h.read.map (·.name)
    let added := (hNames.filter (!bNames.contains ·)).qsort (· < ·)
    let removed := (bNames.filter (!hNames.contains ·)).qsort (· < ·)
    let changed := (h.read.filter fun i => bRead.any fun j => j.name == i.name && j.struct_hash != i.struct_hash)
      |>.map (·.name) |>.qsort (· < ·)
    let bs := (b?.map sugg).getD #[]
    let ns := (sugg h).filter (!bs.contains ·)
    let bSum := (b?.map (·.summary))
    out := out.push {
      root := h.root
      delta := { read_decls := (h.summary.read_decls : Int) - ((bSum.map (·.read_decls)).getD 0 : Nat),
                 read_lines := (h.summary.read_lines : Int) - ((bSum.map (·.read_lines)).getD 0 : Nat) }
      added, removed, changed, new_suggestions := ns }
  return { theorems := out }

private def signed (i : Int) : String := if i >= 0 then s!"+{i}" else toString i

def renderDiffMd (d : DiffResult) : String := Id.run do
  let mut out := "<!-- srs -->\n### Statement Reading Set\n\n"
  for t in d.theorems do
    out := out ++ s!"- Reading set of `{t.root}`: {signed t.delta.read_decls} declarations / {signed t.delta.read_lines} lines\n"
    if !t.added.isEmpty then out := out ++ "  - added: " ++ ", ".intercalate (t.added.toList.map (s!"`{·}`")) ++ "\n"
    if !t.removed.isEmpty then out := out ++ "  - removed: " ++ ", ".intercalate (t.removed.toList.map (s!"`{·}`")) ++ "\n"
    if !t.changed.isEmpty then out := out ++ "  - changed: " ++ ", ".intercalate (t.changed.toList.map (s!"`{·}`")) ++ "\n"
    for s in t.new_suggestions do
      out := out ++ s!"  - 💡 A definition used by `{s.name}` is structurally identical to `{s.replace_with}`. Replacing it saves {s.saves_lines} lines of reading\n"
  return out

end StatementReadingSet
