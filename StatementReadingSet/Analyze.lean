import StatementReadingSet.Util
import Lean
import StatementReadingSet.Types
import StatementReadingSet.Closure
import StatementReadingSet.Trust
import StatementReadingSet.Index
import StatementReadingSet.Source
/-! Per-theorem analysis: closure → classification → ordering → result. -/
namespace StatementReadingSet
open Lean Meta

/-- last name component → trusted, non-auxiliary, non-instance declarations (built once per run) -/
abbrev ClashIndex := Std.HashMap String (Array Name)

structure Ctx where
  trust : TrustCtx
  index : TrustedIndex
  src : SourceCtx
  maxItems : Option Nat := none
  clashIndex : IO.Ref (Option ClashIndex)

def lastComponent (n : Name) : String :=
  match (privateToUserName? n).getD n with | .str _ s => s | _ => ""

/-- Build the clash index lazily: only runs when some theorem has declarations to read. -/
def Ctx.getClashIndex (ctx : Ctx) (env : Environment) : IO ClashIndex := do
  if let some ix := ← ctx.clashIndex.get then return ix
  let ix := env.constants.fold (init := ({} : ClashIndex)) fun acc n _ =>
    if isAuxName env n || (ctx.trust.label? env n).isNone || declKind env n == "instance" then acc
    else
      let s := lastComponent n
      acc.insert s ((acc.getD s #[]).push n)
  ctx.clashIndex.set (some ix)
  return ix

/-- Number of explicit binders and whether the type ends in `Prop`/`Sort`. A cheap, name-free
signature used to tell "the same concept redefined" from "an unrelated name collision". -/
def typeShape (env : Environment) (n : Name) : Option (Nat × String) := do
  let ci ← env.find? n
  let rec go : Expr → Nat → Nat × String
    | .forallE _ _ b bi, k => go b (if bi.isExplicit then k + 1 else k)
    | .mdata _ e, k => go e k
    | .sort .zero, k => (k, "Prop")
    | .sort _, k => (k, "Sort")
    | _, k => (k, "other")
  return go ci.type 0

/-- `ns` names a type (`List`, `Char`, `Real`), so declarations in it are about that type.
A namespace such as `Function` is not a type. -/
def isTypeNamespace (env : Environment) (ns : Name) : Bool :=
  match env.find? ns with
  | some (.inductInfo _) => true
  | some ci => ci.type.getForallBody.isSort
  | none => false

/-- Namespaces of tactic/metaprogramming code. A statement's custom concept is never "the same"
as `Lean.Level` or `Lean.Grind.Ring`, so these are not clash targets. -/
def metaNamespaces : List Name :=
  [`Lean, `Std, `Aesop, `Qq, `ImportGraph, `ProofWidgets, `Plausible, `LeanSearchClient, `Batteries.Tactic, `Mathlib.Tactic, `Mathlib.Meta]

/-- A trusted declaration `d` with the same last name as custom `c` is a meaningful clash only when
the two plausibly denote the same concept:

* they share a namespace component (`Foo.Nat.Prime` vs `Nat.Prime`), or
* `d` lives in the namespace of a type that `c`'s type mentions (`Foo.Prime : ℕ → Prop` vs
  `Nat.Prime`), or
* `d` is a root-level, or in a single non-type namespace, *predicate or type former* (`Monotone`,
  `Function.Injective`; but not `List.Nodup` or `Char.lt`, which are about their type) and both have the same shape (explicit arity, result `Prop`/`Sort`).
  Data-valued functions are excluded here: short names like `map` or `neg` collide constantly.

Structure projections (`Neg.neg`, `Add.add`) and metaprogramming namespaces are never a clash target: a custom definition with a
field's name usually *implements* that field. Instances are never compared (generated names). -/
def clashRelevant (env : Environment) (c d : Name) : Bool :=
  if env.isProjectionFn d || metaNamespaces.contains d.getRoot then false else
  let cu := (privateToUserName? c).getD c
  let cNs := cu.getPrefix.components
  let dNs := d.getPrefix.components
  let shared := cNs.any (fun x => dNs.contains x)
  let typeConsts := match env.find? c with
    | some ci => ci.type.getUsedConstants
    | none => #[]
  let typeNs := !d.getPrefix.isAnonymous && typeConsts.contains d.getPrefix
  let shallowSameShape := match typeShape env c with
    | some sh@(arity, r) =>
      r != "other" && some sh == typeShape env d &&
      -- nullary types (`Level`, `Color`) only clash with root-level ones (`Real`)
      (dNs.isEmpty || (dNs.length == 1 && arity ≥ 1 && !isTypeNamespace env d.getPrefix))
    | none => false
  shared || typeNs || shallowSameShape

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

private def sortNames (xs : Array Name) : Array Name := xs.qsort fun a b => a.toString < b.toString

/-- Kahn topological sort over the SCC-condensed graph; ties by (module, start line, name). -/
def orderRead (env : Environment) (nodes : Array Name) (deps : Std.HashMap Name (Array Name))
    (key : Name → (String × Nat × String)) : Array Name := Id.run do
  let inSet : Std.HashSet Name := Std.HashSet.ofArray nodes
  let depsIn := fun n => ((deps.getD n #[]).filter inSet.contains)
  let comps := sccsFrom depsIn (nodes.qsort Name.lt) (fun _ => false)
  let mut compOf : Std.HashMap Name Nat := {}
  for i in [0:comps.size] do
    for n in comps[i]! do compOf := compOf.insert n i
  let lt := fun (a b : String × Nat × String) =>
    a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))
  let compKey := fun (i : Nat) =>
    (comps[i]!.map key).foldl (init := key comps[i]![0]!) fun m k => if lt k m then k else m
  -- dependency comps of each comp
  let mut cdeps : Array (Std.HashSet Nat) := comps.map fun _ => {}
  let mut users : Array (Array Nat) := comps.map fun _ => #[]
  for i in [0:comps.size] do
    for n in comps[i]! do
      for d in depsIn n do
        let j := compOf.getD d i
        if j != i && !(cdeps[i]!.contains j) then
          cdeps := cdeps.set! i (cdeps[i]!.insert j)
          users := users.set! j (users[j]!.push i)
  let mut indeg := cdeps.map (·.size)
  let mut ready : Array Nat := (Array.range comps.size).filter (indeg[·]! == 0)
  let mut out := #[]
  while !ready.isEmpty do
    ready := ready.qsort fun a b => lt (compKey a) (compKey b)
    let c := ready[0]!; ready := ready.eraseIdx! 0
    let members := comps[c]!.qsort fun a b => lt (key a) (key b)
    out := out ++ members
    for u in users[c]! do
      indeg := indeg.set! u (indeg[u]! - 1)
      if indeg[u]! == 0 then ready := ready.push u
  let _ := env
  return out

/-- Analyze one root declaration. -/
def analyze (ctx : Ctx) (root : Name) : MetaM TheoremResult := do
  let env ← getEnv
  let some rootInfo := env.find? root | throwError "unknown declaration {root}"
  let label? := fun n => ctx.trust.label? env n
  let isTrustedForHash := fun n => (label? n).isSome
  -- 1. closure walk
  let rootRaw ← constsOutsideProofs rootInfo.type
  let rootDeps ← resolveRefs env rootRaw fun m => do
    match env.find? m with
    | some ci => constsOutsideProofs (ci.value?.getD ci.type)
    | none => pure #[]
  let rootDeps := rootDeps.filter (· != root)
  let mut usedBy : Std.HashMap Name (Std.HashSet Name) := {}
  let mut depsMap : Std.HashMap Name (Array Name) := {}
  let mut visited : Std.HashSet Name := {}
  let mut queue : Array Name := rootDeps
  for d in rootDeps do usedBy := usedBy.insert d ((usedBy.getD d {}).insert root)
  let mut trustedBoundary : Array (Name × String) := #[]
  let mut identical : Array (Name × Name × String) := #[]   -- (custom, trusted twin, source)
  let mut readSet : Array Name := #[]
  let mut hashes : Std.HashMap Name String := {}
  let mut warnings : Array Warning := #[]
  while !queue.isEmpty do
    let c := queue[0]!; queue := queue.eraseIdx! 0
    if visited.contains c then continue
    visited := visited.insert c
    if let some l := label? c then
      trustedBoundary := trustedBoundary.push (c, l); continue
    hashes := computeHashes env isTrustedForHash #[c] hashes
    let h := hashes.getD c ""
    let kind := declKind env c
    let twin := if isTypeFormerDef env c then #[] else
      (ctx.index.byHash.getD h #[]).filter fun d =>
        declKind env d == kind && (label? d).isSome && !isTypeFormerDef env d
    if let some d := (sortNames twin)[0]? then
      identical := identical.push (c, d, (label? d).getD "?"); continue
    readSet := readSet.push c
    let ds ← directDeps c
    depsMap := depsMap.insert c ds
    for d in ds do
      usedBy := usedBy.insert d ((usedBy.getD d {}).insert c)
      if !visited.contains d then queue := queue.push d
  -- 2. trusted transitive closure (for folded counts, closure size, axioms)
  let mut trustedAll0 : Std.HashMap Name String := {}
  let mut tq := trustedBoundary.map (·.1)
  while !tq.isEmpty do
    let c := tq.back!; tq := tq.pop
    if trustedAll0.contains c then continue
    let l := (label? c).getD "trusted:core"
    trustedAll0 := trustedAll0.insert c l
    for d in directDepsCheap env c do
      if !trustedAll0.contains d then tq := tq.push d
  -- trusted closure may reach non-trusted decls only if trust config is inconsistent; ignore them
  let trustedAll : Std.HashMap Name String := trustedAll0.fold (init := {}) fun acc n l =>
    if (label? n).isSome then acc.insert n l else acc
  -- 3. axioms
  let allClosure : Array Name := readSet ++ identical.map (·.1) ++ trustedAll.toArray.map (·.1)
  let axioms := sortNames (allClosure.filter fun n => declKind env n == "axiom")
  let nonstd := axioms.filter (!standardAxioms.contains ·)
  -- nonstandard trusted axioms are added to `read`
  for a in nonstd do
    if !readSet.contains a then readSet := readSet.push a
  -- 4. order
  let keyOf := fun (n : Name) => ((moduleOf? env n).map toString |>.getD "", 0, n.toString)
  let mut lineKey : Std.HashMap Name Nat := {}
  for n in readSet do
    lineKey := lineKey.insert n ((← declRange? env n).map (·.pos.line) |>.getD 0)
  let lk := lineKey
  let key := fun n => let (m, _, s) := keyOf n; (m, lk.getD n 0, s)
  let ordered := orderRead env readSet depsMap key
  -- 5. identical suggestions (saves_lines)
  let readS : Std.HashSet Name := Std.HashSet.ofArray readSet
  let mut suggestionsFor : Std.HashMap Name (Array Suggestion) := {}
  let mut rootSuggestions : Array Suggestion := #[]
  for (c, d, _) in identical do
    -- customs reachable only through c
    let mut seen : Std.HashSet Name := {}
    let mut q := #[c]
    let mut saves := 0
    while !q.isEmpty do
      let x := q.back!; q := q.pop
      if seen.contains x || (label? x).isSome || readS.contains x then continue
      seen := seen.insert x
      saves := saves + (← lineCount env x)
      for y in ← directDeps x do q := q.push y
    let s : Suggestion := { code := "reuse-identical", replace_with := d.toString, saves_lines := saves }
    for u in (usedBy.getD c {}).toArray do
      if u == root then rootSuggestions := rootSuggestions.push s
      else suggestionsFor := suggestionsFor.insert u ((suggestionsFor.getD u #[]).push s)
  -- 6. name clashes: last component equal to a trusted decl of the same kind with a different hash
  let lastOf := lastComponent
  let clashCands : ClashIndex ← if readSet.isEmpty then pure {} else ctx.getClashIndex env
  -- 7. build items
  let limit := ctx.maxItems.getD ordered.size
  let mut items : Array ReadItem := #[]
  for n in ordered.extract 0 limit do
    let kind := declKind env n
    let src ← declSource ctx.src env n
    let mut ws : Array Warning := #[]
    let h := hashes.getD n ""
    let h ← if h.isEmpty then
        pure ((computeHashes env isTrustedForHash #[n] hashes).getD n "")
      else pure h
    -- name clash
    let cands := if kind == "instance" then #[] else
      (clashCands.getD (lastOf n) #[]).filter fun d => declKind env d == kind && clashRelevant env n d
    let cands := cands.filter fun d =>
      let dh := ctx.index.byName.getD d (trustedHash env isTrustedForHash d)
      dh != h
    if !cands.isEmpty then
      -- longest common namespace suffix, then name order
      let suff := fun (d : Name) =>
        let a := n.components.reverse; let b := d.components.reverse
        (a.zip b).takeWhile (fun (x, y) => x == y) |>.length
      let best := (sortNames cands).foldl (init := (sortNames cands)[0]!) fun m d =>
        if suff d > suff m then d else m
      let srcName := (label? best).getD ""
      let pkg := if srcName.startsWith "trusted:" then Str.drop srcName 8 else srcName
      ws := ws.push { code := "name-clash", related := best.toString,
                      message := s!"same name as {best} ({pkg}) but a different definition" }
    if kind == "opaque" || (Compiler.getImplementedBy? env n).isSome then
      ws := ws.push { code := "opaque-unfoldable", message := "opaque/implemented_by: the definition body cannot be read" }
    if kind == "axiom" && !standardAxioms.contains n then
      ws := ws.push { code := "nonstandard-axiom", message := s!"nonstandard axiom {n}" }
    let text ← match src.text with
      | some t => pure t
      | none => do
        let ci := env.find? n |>.get!
        pure s!"{kind} {n} : {← ppExpr ci.type}"
    items := items.push {
      name := displayName n, «private» := isPrivateName n, kind, module := (moduleOf? env n).map toString |>.getD "",
      file := src.file, range := src.range, lines := src.lines, source := text,
      docstring := ← findDocString? env n,
      used_by := ((usedBy.getD n {}).toArray.map displayName).qsort (· < ·),
      struct_hash := h, warnings := ws,
      suggestions := (suggestionsFor.getD n #[]).qsort (·.replace_with < ·.replace_with) }
  -- 8. folded groups
  let mut groups : Std.HashMap String (Array Name) := {}
  for (n, l) in trustedAll.toArray do groups := groups.insert l ((groups.getD l #[]).push n)
  let mut folded : Array Folded := #[]
  for l in ctx.trust.labelOrder do
    let ns := sortNames (groups.getD l #[])
    folded := folded.push { source := l, count := ns.size, decls := toJson (ns.map displayName) }
  let idSorted := identical.qsort fun a b => a.1.toString < b.1.toString
  let idDecls : Array IdenticalDecl := idSorted.map fun (c, d, s) =>
    { name := displayName c, identical_to := displayName d, identical_source := s }
  folded := folded.push { source := "identical", count := idSorted.size, decls := toJson idDecls }
  -- 9. summary
  let readLines := items.foldl (· + ·.lines) 0
  let mut closureLines := readLines
  for (c, _, _) in identical do closureLines := closureLines + (← lineCount env c)
  for (n, _) in trustedAll.toArray do closureLines := closureLines + (← lineCount env n)
  let closureDecls := readSet.size + identical.size + trustedAll.size
  let ratio := if closureLines == 0 then 0 else round5 (readLines.toFloat / closureLines.toFloat)
  let rootSrc ← declSource ctx.src env root
  if !rootSuggestions.isEmpty then
    warnings := warnings ++ rootSuggestions.map fun s =>
      { code := "reuse-identical", message := s!"the statement uses a definition identical to {s.replace_with}; replacing it saves {s.saves_lines} lines", related := s.replace_with }
  return {
    root := root.toString
    summary := { read_decls := items.size, read_lines := readLines, closure_decls := closureDecls,
                 closure_lines := closureLines, ratio }
    root_statement := { type_pp := toString (← ppExpr rootInfo.type), file := rootSrc.file, range := rootSrc.range }
    read := items, folded, axioms := axioms.map toString, warnings }

end StatementReadingSet
