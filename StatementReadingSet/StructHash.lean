import Lean
import StatementReadingSet.Decl
import StatementReadingSet.Sha256
/-!
Name-independent structural (Merkle) hash of declarations.

`H(c) = SHA256(kind ‖ #levelParams ‖ E(type) ‖ E(rest))`. References to trusted declarations are
serialized as `T:<name>`, to other declarations as `H:<hash>`; references inside a strongly
connected component (mutual / self recursion) as `R:<index>` with a canonical in-SCC order.
Binder names and `mdata` are dropped; binder info is kept. Universe parameters are replaced by
their position. Proof subterms (applications headed by a theorem) become `PROOF`.
Long subterm serializations are replaced by their own SHA-256, which keeps the input linear in the
DAG size.
-/
namespace StatementReadingSet
open Lean

def hashVersion : String := "srs-hash-2"

/-- Kind used for hashing (instances and abbrevs are distinguished from plain defs). -/
def hashKind (env : Environment) (n : Name) : String := declKind env n

structure HashState where
  done : Std.HashMap Name String := {}
  deriving Inhabited

abbrev HashM := ReaderT (Environment × (Name → Bool)) (StateM HashState)

private def lvlStr (ps : List Name) : Level → String
  | .zero => "0"
  | .succ l => s!"S({lvlStr ps l})"
  | .max a b => s!"M({lvlStr ps a},{lvlStr ps b})"
  | .imax a b => s!"I({lvlStr ps a},{lvlStr ps b})"
  | .param n => match ps.idxOf? n with | some i => s!"u{i}" | none => s!"p:{n}"
  | .mvar _ => "?"

private def normLvl (ps : List Name) (l : Level) : String := lvlStr ps l.normalize

private def biStr : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

/-- Serializer. `ref` maps an owner (node) declaration to its reference string. -/
partial def serialize (env : Environment) (isTrusted : Name → Bool) (ps : List Name)
    (ref : Name → String) (e : Expr) : String :=
  (go e |>.run {} |>.1)
where
  short (s : String) : String := if s.length > 96 then "#" ++ Sha256.hex s else s
  constRef (n : Name) (us : List Level) (depth : Nat) : StateM (Std.HashMap Expr String) String := do
    let lv := ",".intercalate (us.map (normLvl ps))
    if isTheorem env n then return "PROOF"
    if isTrusted n then return s!"T:{n}\{{lv}}"
    match classifyRef env n with
    | .node m => return s!"{ref m}\{{lv}}"
    | .part o tag => return s!"P:{ref o}/{tag}\{{lv}}"
    | .inline m =>
      if depth > 8 then return s!"{ref m}"
      match env.find? m with
      | some ci =>
        let body := (ci.value?.getD ci.type)
        let s ← go' body (depth + 1)
        return s!"I:({short s})\{{lv}}"
      | none => return s!"?{m}"
  go (e : Expr) : StateM (Std.HashMap Expr String) String := go' e 0
  go' (e : Expr) (depth : Nat) : StateM (Std.HashMap Expr String) String := do
    if let some s := (← get).get? e then return s
    let s ← match e with
      | .bvar i => pure s!"#{i}"
      | .sort l => pure s!"S({normLvl ps l})"
      | .const n us => constRef n us depth
      | .app .. =>
        let f := e.getAppFn
        if let .const n _ := f then
          if isTheorem env n then pure "PROOF" else app e depth
        else app e depth
      | .lam _ t b bi => do pure s!"L{biStr bi}({short (← go' t depth)},{short (← go' b depth)})"
      | .forallE _ t b bi => do pure s!"F{biStr bi}({short (← go' t depth)},{short (← go' b depth)})"
      | .letE _ t v b _ => do
        pure s!"Z({short (← go' t depth)},{short (← go' v depth)},{short (← go' b depth)})"
      | .lit (.natVal k) => pure s!"N{k}"
      | .lit (.strVal s) => pure s!"Q{repr s}"
      | .mdata _ b => go' b depth
      | .proj s i b => do
        let sr := if isTrusted s then s!"T:{s}" else ref s
        pure s!"J({sr},{i},{short (← go' b depth)})"
      | .fvar _ => pure "fvar" | .mvar _ => pure "mvar"
    modify (·.insert e s)
    return s
  app (e : Expr) (depth : Nat) : StateM (Std.HashMap Expr String) String := do
    let f ← go' e.getAppFn depth
    let args ← e.getAppArgs.mapM fun a => do return short (← go' a depth)
    return s!"A({short f};{";".intercalate args.toList})"

/-- Owner declarations (non-trusted nodes/inductives) referenced by the hash body of `n`. -/
partial def hashDeps (env : Environment) (isTrusted : Name → Bool) (n : Name) : Array Name := Id.run do
  let mut out : Std.HashSet Name := {}
  let mut visitedInline : Std.HashSet Name := {}
  let mut todo := meaningExprs' n
  while !todo.isEmpty do
    let e := todo.back!; todo := todo.pop
    for c in e.getUsedConstants do
      if isTheorem env c || isTrusted c then continue
      match classifyRef env c with
      | .node m => out := out.insert m
      | .part o _ => if !isTrusted o then out := out.insert o
      | .inline m =>
        if !visitedInline.contains m then
          visitedInline := visitedInline.insert m
          if let some ci := env.find? m then todo := todo.push (ci.value?.getD ci.type)
  for s in projStructs n do if !isTrusted s then out := out.insert s
  return out.toArray.qsort Name.lt
where
  meaningExprs' (n : Name) : Array Expr := hashExprs env n
  projStructs (n : Name) : Array Name := Id.run do
    let mut acc := #[]
    for e in hashExprs env n do
      let rec collect (e : Expr) (acc : Array Name) : Array Name :=
        match e with
        | .proj s _ b => collect b (acc.push s)
        | .app f a => collect a (collect f acc)
        | .lam _ t b _ | .forallE _ t b _ => collect b (collect t acc)
        | .letE _ t v b _ => collect b (collect v (collect t acc))
        | .mdata _ b => collect b acc
        | _ => acc
      acc := collect e acc
    return acc
  hashExprs (env : Environment) (n : Name) : Array Expr :=
    match env.find? n with
    | some (.defnInfo d) => #[d.type, d.value]
    | some (.inductInfo i) => #[i.type] ++ ctorTypes env n
    | some ci => #[ci.type]
    | none => #[]

/-- Hash body for `n`, given a reference function. -/
def hashBody (env : Environment) (isTrusted : Name → Bool) (n : Name) (ref : Name → String) : String :=
  match env.find? n with
  | none => s!"missing:{n}"
  | some ci =>
    let ps := ci.levelParams
    let ser := serialize env isTrusted ps ref
    let head := s!"{hashVersion}|{hashKind env n}|{ps.length}|{ser ci.type}"
    match ci with
    | .defnInfo d => head ++ "|" ++ ser d.value
    | .inductInfo i =>
      -- constructor and field names are part of how an inductive is used (`Pt.x`, `.zero`),
      -- so they are kept (binder names elsewhere are dropped)
      let ctorNames := i.ctors.map fun c => match c with | .str _ s => s | _ => "?"
      let fields := if isStructure env n then (getStructureFields env n).toList.map toString else []
      head ++ s!"|{i.numParams}|{i.numIndices}|{ctorNames}|{fields}|" ++
        "|".intercalate ((ctorTypes env n).map ser).toList
    | _ => head

/-- Tarjan SCC over the non-trusted hash-dependency graph reachable from `start`.
Returns SCCs with dependencies before dependents. -/
partial def sccsFrom (deps : Name → Array Name) (start : Array Name) (skip : Name → Bool) :
    Array (Array Name) := Id.run do
  -- iterative-ish via recursion in StateM
  let rec visit (v : Name) : StateM (Nat × Std.HashMap Name Nat × Std.HashMap Name Nat ×
      Array Name × Std.HashSet Name × Array (Array Name)) Unit := do
    let (idx, index, low, stack, onStack, out) ← get
    set (idx + 1, index.insert v idx, low.insert v idx, stack.push v, onStack.insert v, out)
    for w in deps v do
      if skip w then continue
      let (_, index, _, _, onStack, _) ← get
      if !index.contains w then
        visit w
        modify fun (i, ix, lo, st, on, o) => (i, ix, lo.insert v (min (lo.get! v) (lo.get! w)), st, on, o)
      else if onStack.contains w then
        modify fun (i, ix, lo, st, on, o) => (i, ix, lo.insert v (min (lo.get! v) (ix.get! w)), st, on, o)
    let (i, ix, lo, st, on, o) ← get
    if lo.get! v == ix.get! v then
      let mut st := st; let mut on := on; let mut comp := #[]
      repeat
        let w := st.back!; st := st.pop; on := on.erase w; comp := comp.push w
        if w == v then break
      set (i, ix, lo, st, on, o.push (comp.qsort Name.lt))
  let mut s := (0, {}, {}, #[], {}, #[])
  for v in start do
    if skip v then continue
    if !s.2.1.contains v then s := (visit v |>.run s).2
  return s.2.2.2.2.2

/-- Compute structural hashes for all non-trusted declarations reachable from `roots`
(memoized in `cache`). -/
def computeHashes (env : Environment) (isTrusted : Name → Bool) (roots : Array Name)
    (cache : Std.HashMap Name String) : Std.HashMap Name String := Id.run do
  let depsMemo := fun n => hashDeps env isTrusted n
  let sccs := sccsFrom depsMemo roots (fun n => isTrusted n || cache.contains n)
  let mut done := cache
  for comp in sccs do
    let inComp := fun n => comp.contains n
    let hasSelf := comp.size == 1 && (depsMemo comp[0]!).contains comp[0]!
    if comp.size == 1 && !hasSelf then
      let n := comp[0]!
      let d := done
      let ref := fun m => if isTrusted m then s!"T:{m}" else s!"H:{d.getD m s!"?{m}"}"
      done := done.insert n (Sha256.hex (hashBody env isTrusted n ref))
    else
      -- canonical order by temporary hash (in-SCC refs as R:?), ties by name
      let d := done
      let tmpRef := fun m => if isTrusted m then s!"T:{m}" else if inComp m then "R:?" else s!"H:{d.getD m "?"}"
      let tmp := comp.map fun n => (Sha256.hex (hashBody env isTrusted n tmpRef), n)
      let ordered := tmp.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && Name.lt a.2 b.2)
      let names := ordered.map (·.2)
      let ref := fun m => if isTrusted m then s!"T:{m}"
        else match names.idxOf? m with
          | some i => s!"R:{i}"
          | none => s!"H:{d.getD m "?"}"
      for n in names do
        done := done.insert n (Sha256.hex (hashBody env isTrusted n ref))
  return done

/-- Hash of a declaration all of whose references are trusted (used for the trusted index). -/
def trustedHash (env : Environment) (isTrusted : Name → Bool) (n : Name) : String :=
  -- treat `n` itself (and its constructors/recursors) as non-trusted so self references are
  -- serialized as `R:0`, exactly like an untrusted clone would be.
  let owner := fun m => match classifyRef env m with | .part o _ => o | _ => m
  let isT := fun m => isTrusted m && owner m != n
  (computeHashes env isT #[n] {}).getD n ""

end StatementReadingSet
