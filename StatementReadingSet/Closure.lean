import Lean
import StatementReadingSet.Decl
/-!
Statement closure. Starting from the root's *type*, collect every declaration needed to fix the
meaning, skipping proof subterms (`Meta.isProof`). Constructors/recursors/projections are replaced
by their inductive; auxiliaries are inlined into the referencing declaration.
-/
namespace StatementReadingSet
open Lean Meta

/-- Constants occurring in `e` outside proof subterms. -/
partial def constsOutsideProofs (e : Expr) : MetaM (Array Name) := do
  let r ← (go e).run {}
  return r.2.toArray.qsort Name.lt
where
  go (e : Expr) : StateRefT (Std.HashSet Name) MetaM Unit := do
    if e.getUsedConstants.isEmpty && !(e.find? (·.isProj)).isSome then return
    let isPf ← try (isProof e : MetaM Bool) catch _ => pure false
    if isPf then return
    match e with
    | .const n _ => modify (·.insert n)
    | .app .. => do go e.getAppFn; for a in e.getAppArgs do go a
    | .lam n t b bi => do
      go t
      withLocalDecl n bi t fun x => go (b.instantiate1 x)
    | .forallE n t b bi => do
      go t
      withLocalDecl n bi t fun x => go (b.instantiate1 x)
    | .letE n t v b _ => do
      go t; go v
      withLetDecl n t v fun x => go (b.instantiate1 x)
    | .mdata _ b => go b
    | .proj s _ b => do modify (·.insert s); go b
    | _ => pure ()

/-- Cheap variant (no type inference): drop theorems, everything else counted.
Used for the transitive closure of trusted declarations (only for counting). -/
def constsCheap (env : Environment) (e : Expr) : Array Name :=
  e.getUsedConstants.filter (!isTheorem env ·)

structure Edge where
  src : Name
  dst : Name
  deriving BEq, Hashable

/-- Map a raw constant to the closure node it stands for (following inlined auxiliaries). -/
partial def resolveRefs (env : Environment) (raw : Array Name)
    (inlineExprs : Name → MetaM (Array Name)) : MetaM (Array Name) := do
  let mut out : Std.HashSet Name := {}
  let mut seenInline : Std.HashSet Name := {}
  let mut todo := raw
  while !todo.isEmpty do
    let c := todo.back!; todo := todo.pop
    match classifyRef env c with
    | .node m => out := out.insert m
    | .part o _ => out := out.insert o
    | .inline m =>
      if seenInline.contains m then continue
      seenInline := seenInline.insert m
      todo := todo ++ (← inlineExprs m)
  return out.toArray.qsort Name.lt

/-- Direct meaning-dependencies of a node, proof subterms skipped. -/
def directDeps (n : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let raw ← (meaningExprs env n).foldlM (init := #[]) fun acc e => do
    return acc ++ (← constsOutsideProofs e)
  let inl := fun (m : Name) => do
    match env.find? m with
    | some ci => constsOutsideProofs (ci.value?.getD ci.type)
    | none => pure #[]
  let deps ← resolveRefs env raw inl
  return deps.filter (· != n)

/-- Direct dependencies, cheap variant (for trusted transitive counting). -/
def directDepsCheap (env : Environment) (n : Name) : Array Name := Id.run do
  let mut out : Std.HashSet Name := {}
  let mut seen : Std.HashSet Name := {}
  let mut todo := (meaningExprs env n).foldl (init := #[]) fun acc e => acc ++ constsCheap env e
  while !todo.isEmpty do
    let c := todo.back!; todo := todo.pop
    match classifyRef env c with
    | .node m => out := out.insert m
    | .part o _ => out := out.insert o
    | .inline m =>
      if seen.contains m then continue
      seen := seen.insert m
      if let some ci := env.find? m then todo := todo ++ constsCheap env (ci.value?.getD ci.type)
  return (out.erase n).toArray.qsort Name.lt

end StatementReadingSet
