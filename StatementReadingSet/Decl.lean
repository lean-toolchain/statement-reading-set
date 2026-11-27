import Lean
/-! Declaration-level helpers: kinds, owner mapping (constructor → inductive, …), auxiliary detection. -/
namespace StatementReadingSet
open Lean Meta

/-- How a constant reference is handled when building closures and hashes. -/
inductive RefKind where
  /-- an ordinary declaration that becomes its own node -/
  | node (n : Name)
  /-- constructor / recursor / projection / casesOn …: stands for its inductive `owner` -/
  | part (owner : Name) (tag : String)
  /-- compiler/elaborator auxiliary (`match_1`, `_proof_1`, …): inlined into the referencing decl -/
  | inline (n : Name)
  deriving Inhabited, BEq, Repr

private def isAuxComponent (s : String) : Bool :=
  s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_"

/-- True when the declaration was written in source (Lean recorded a declaration range for it).
Compiler/elaborator auxiliaries such as `match_1` or `_proof_1` have no range. -/
def hasSourceRange (env : Environment) (n : Name) : Bool :=
  (declRangeExt.find? (level := .exported) env n <|> declRangeExt.find? (level := .server) env n).isSome

/-- True for elaborator/compiler auxiliaries: matchers, and internal-looking names that have no
source range. A user declaration named `eq_foo` or `_hidden` has a range and is never auxiliary. -/
def isAuxName (env : Environment) (n : Name) : Bool :=
  let user := (privateToUserName? n).getD n
  isMatcherCore env n ||
  (!hasSourceRange env n && user.components.any fun c => match c with
    | .str _ s => isAuxComponent s
    | _ => true)

/-- Declarations Lean generates for every inductive type `I` (`I.ctorIdx`, `I.casesOn`, …). -/
def inductiveGeneratedSuffixes : List String :=
  ["ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType", "noConfusionType", "noConfusion",
   "casesOn", "recOn", "brecOn", "binductionOn", "below", "ibelow", "sizeOf_spec"]

def classifyRef (env : Environment) (n : Name) : RefKind :=
  match env.find? n with
  | some (.ctorInfo ci) =>
      .part ci.induct s!"ctor#{ci.cidx}"
  | some (.recInfo _) => .part n.getPrefix "rec"
  | _ =>
    if let some info := env.getProjectionFnInfo? n then
      match env.find? info.ctorName with
      | some (.ctorInfo ci) => .part ci.induct s!"proj#{info.i}"
      | _ => .node n
    else if isAuxRecursor env n || isNoConfusion env n ||
        (match n, env.find? n.getPrefix with
         | .str _ last, some (.inductInfo _) => inductiveGeneratedSuffixes.contains last
         | _, _ => false) then
      .part n.getPrefix (match n with | .str _ s => s | _ => "aux")
    else if isAuxName env n then
      .inline n
    else .node n

/-- Human-facing declaration kind. -/
def declKind (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.axiomInfo _) => "axiom"
  | some (.opaqueInfo _) => "opaque"
  | some (.thmInfo _) => "theorem"
  | some (.quotInfo _) => "quot"
  | some (.inductInfo _) =>
      if isClass env n then "class" else if isStructure env n then "structure" else "inductive"
  | some (.defnInfo _) =>
      if isInstanceCore env n then "instance"
      else if getReducibilityStatusCore env n == .reducible then "abbrev"
      else "def"
  | some (.ctorInfo _) => "constructor"
  | some (.recInfo _) => "recursor"
  | none => "unknown"

/-- A `def`/`abbrev` whose value is a type (a type synonym such as `def OrderDual α := α`).
Such definitions exist to carry different instances, so structural identity with another
type former (e.g. `Id`) says nothing about interchangeability. -/
def isTypeFormerDef (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo d) => d.type.getForallBody.isSort
  | _ => false

/-- Name as a user would write it (private prefix removed). -/
def displayName (n : Name) : String := ((privateToUserName? n).getD n).toString

def isTheorem (env : Environment) (n : Name) : Bool :=
  match env.find? n with | some (.thmInfo _) => true | _ => false

def moduleOf? (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.bind fun idx => env.header.moduleNames[idx.toNat]?

/-- Constructor types of an inductive (declaration order). -/
def ctorTypes (env : Environment) (n : Name) : Array Expr :=
  match env.find? n with
  | some (.inductInfo ii) => ii.ctors.toArray.filterMap fun c => (env.find? c).map (·.type)
  | _ => #[]

/-- Field default-value auxiliaries of a structure, if any. -/
def structDefaults (env : Environment) (n : Name) : Array Expr :=
  if !isStructure env n then #[] else
  (getStructureFields env n).filterMap fun f =>
    [n ++ f ++ `_default, n ++ (Name.mkSimple ((f.toString) ++ "._default"))].findSome? fun d =>
      (env.find? d).bind (·.value?)

/-- Raw "meaning" expressions of a node: what must be read to know what it means (proofs not yet removed). -/
def meaningExprs (env : Environment) (n : Name) : Array Expr :=
  match env.find? n with
  | some (.defnInfo d) => #[d.type, d.value]
  | some (.inductInfo i) => #[i.type] ++ ctorTypes env n ++ structDefaults env n
  | some ci => #[ci.type]
  | none => #[]

end StatementReadingSet
