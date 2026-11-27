import StatementReadingSet.Toml
/-! `srs.toml` configuration. -/
namespace StatementReadingSet

structure UserSource where
  name : String
  enabled : Bool := false
  package : Option String := none
  namesFile : Option String := none
  deriving Inhabited, Repr

structure Config where
  trustPackages : Array String := #["mathlib", "batteries", "Qq", "aesop", "plausible",
    "proofwidgets", "LeanSearchClient", "importGraph"]
  trustModules : Array String := #["Init", "Std", "Lean"]
  sources : Array UserSource := #[]
  ciTheorems : Array String := #[]
  ciFailOverLines : Option Nat := none
  ciFailOverDefs : Option Nat := none
  deriving Inhabited, Repr

open Toml in
private def strs : Option Val → Option (Array String)
  | some (.arr xs) => some (xs.filterMap fun | .str s => some s | _ => none)
  | _ => none

open Toml in
def Config.parse (src : String) : Except String Config := do
  let tables ← Toml.parse src
  let mut c : Config := {}
  for t in tables do
    match t.path, t.isArrayElem with
    | "trust", false =>
      if let some ps := strs (t.get? "packages") then c := { c with trustPackages := ps }
      if let some ms := strs (t.get? "modules") then c := { c with trustModules := ms }
    | "trust.sources", true =>
      let name ← match t.get? "name" with | some (.str s) => pure s | _ => throw "trust.sources needs name"
      let enabled := match t.get? "enabled" with | some (.bool b) => b | _ => false
      let package := match t.get? "package" with | some (.str s) => some s | _ => none
      let namesFile := match t.get? "names_file" with | some (.str s) => some s | _ => none
      c := { c with sources := c.sources.push { name, enabled, package, namesFile } }
    | "ci", false =>
      if let some ts := strs (t.get? "theorems") then c := { c with ciTheorems := ts }
      if let some (.int n) := t.get? "fail_over_lines" then c := { c with ciFailOverLines := some n.toNat }
      if let some (.int n) := t.get? "fail_over_defs" then c := { c with ciFailOverDefs := some n.toNat }
    | _, _ => pure ()
  return c

end StatementReadingSet
