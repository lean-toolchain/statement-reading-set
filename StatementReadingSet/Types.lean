import Lean.Data.Json
/-! Output data model, schema `srs/reading-set@1`. -/
namespace StatementReadingSet
open Lean

def toolVersion : String := "0.1.0"

structure Pos' where
  line : Nat
  col : Nat
  deriving Inhabited, BEq, ToJson, FromJson, Repr

structure Range' where
  start : Pos'
  «end» : Pos'
  deriving Inhabited, BEq, ToJson, FromJson, Repr

structure Warning where
  code : String
  message : String
  related : Option String := none
  deriving Inhabited, BEq, ToJson, FromJson, Repr

structure Suggestion where
  code : String
  replace_with : String
  saves_lines : Nat
  deriving Inhabited, BEq, ToJson, FromJson, Repr

structure ReadItem where
  name : String
  kind : String
  module : String
  file : Option String
  range : Option Range'
  lines : Nat
  source : String
  docstring : Option String
  used_by : Array String
  struct_hash : String
  warnings : Array Warning := #[]
  suggestions : Array Suggestion := #[]
  annotations : Array Json := #[]
  /-- declared `private` (the name is shown without Lean's internal private prefix) -/
  «private» : Bool := false
  deriving Inhabited, ToJson, FromJson

structure IdenticalDecl where
  name : String
  identical_to : String
  identical_source : String
  deriving Inhabited, ToJson, FromJson

structure Folded where
  source : String
  count : Nat
  decls : Json   -- array of names, or array of `IdenticalDecl` for `identical`
  deriving Inhabited, ToJson, FromJson

structure Summary where
  read_decls : Nat
  read_lines : Nat
  closure_decls : Nat
  closure_lines : Nat
  ratio : Float
  deriving Inhabited, ToJson, FromJson

structure RootStatement where
  type_pp : String
  file : Option String
  range : Option Range'
  deriving Inhabited, ToJson, FromJson

structure TheoremResult where
  root : String
  summary : Summary
  root_statement : RootStatement
  read : Array ReadItem
  folded : Array Folded
  axioms : Array String
  warnings : Array Warning := #[]   -- root-level warnings (e.g. notation-unresolved)
  deriving Inhabited, ToJson, FromJson

structure Inputs where
  repo : String
  commit : String
  toolchain : String
  mathlib_commit : Option String
  config_sha256 : String
  deriving Inhabited, ToJson, FromJson

structure ReadingSet where
  schema : String := "srs/reading-set@1"
  tool : Json := Json.mkObj [("name", "srs"), ("version", toolVersion)]
  inputs : Inputs
  results : Array TheoremResult
  deriving Inhabited, ToJson, FromJson

/-- Round to 5 decimal places (deterministic textual output). -/
def round5 (x : Float) : Float := (x * 100000).round / 100000

end StatementReadingSet
