# How srs works

Everything below runs inside Lean (`MetaM`) on the elaborated environment of the target project. It is deterministic and uses no LLM.

## 1. Loading the target

`bin/srs` creates a temporary Lake workspace that requires the target repository (as a path dependency, reusing its `.lake/packages`) and this tool. It finds the modules that declare the requested names (a source search on the last name component), builds only those, and runs `srs-core`, which imports them and gets a Lean `Environment`. If no module is found, the whole target is built and every built module is imported. The target's sources are never modified.

All names are checked before any analysis starts. Every unknown name is reported at once, with up to five suggestions: names that only lack a namespace first, then the closest names by edit distance.

srs must be built with the same toolchain as the target, because `.olean` files are not compatible across Lean versions. An unsupported toolchain exits with code 3.

## 2. The statement closure

The closure of a root theorem is the smallest set of declarations that:

- contains every constant in the root's **type** (its statement, not its proof), and
- for every declaration in the set, contains every constant in its **meaning terms**.

| Declaration kind | Meaning terms |
|---|---|
| `def`, `abbrev`, `instance` | type and value, with proof subterms removed |
| `theorem` | type only (proof irrelevance) |
| `inductive`, `structure`, `class` | type, all constructor types, structure field defaults |
| constructor, recursor, projection, `casesOn`, … | replaced by the inductive type they belong to |
| `axiom`, `opaque` | type only |
| `match_`, `_proof_` and other auxiliaries | inlined into the declaration that uses them and never listed |
| `I.ctorIdx`, `I.noConfusion` and other declarations Lean generates for an inductive `I` | replaced by `I` |

**What counts as auxiliary.** A declaration is auxiliary when it is a matcher, or when it has an internal-looking name (`_…`, `match_…`, `proof_…`, `eq_…`) *and* no source range. Every declaration written in source has a range, so a user definition named `eq_foo` or `_hidden` is always listed.

**Proof subterms are skipped.** While walking a value, every subterm `e` with `Meta.isProof e` is skipped. Binders are opened with local declarations so that the check is done in the right context. If the check throws, srs descends into the subterm anyway, to stay on the safe side.

**Instances, coercions and notation** that the statement uses are elaborated into constants (`instHAdd`, `Nat.cast`, …), so the rules above pick them up automatically.

**The walk stops at the trust boundary.** A trusted declaration joins the closure, so it is counted in a folded group, but srs does not walk into its meaning terms for the read list. srs does follow trusted declarations transitively, but only to count folded groups, `closure_lines` and axioms. In that pass theorem constants are dropped instead of running `isProof`, which is much cheaper and never affects the read list.

## 3. Classification

Each declaration in the closure (other than the root) gets the first class that applies:

1. **Trusted.** Its module matches a prefix in `trust.modules` (core) or belongs to a package in `trust.packages`. A package's modules are found by looking at the top-level `.lean` files of its checkout in `.lake/packages`. Label: `trusted:core` or `trusted:<package>`.
2. **User source.** It belongs to an enabled `[[trust.sources]]` entry, either by package or by `names_file`. Label: `user:<name>`.
3. **Identical.** Its structural hash equals that of an indexed trusted declaration of the same kind. srs does not walk into it, because it is already known to equal something trusted. Type synonyms (a `def` or `abbrev` whose value is a type, such as `def OrderDual α := α`) are never folded this way: they exist to carry different instances, so being structurally equal to `Id` says nothing about being interchangeable.
4. **Read.** Everything else.

## 4. Structural hash

The goal: declarations that differ only in names get the same hash, and any difference that matters for meaning gives a different hash.

```
H(c) = SHA-256( version | kind | #universe params | E(type) | E(rest) )
```

`rest` is the value for definitions. For inductive types it is the number of parameters and indices, the constructor and field names, and the constructor types in declaration order.

`E(e)` serializes an `Expr` canonically:

- Bound variables use de Bruijn indices. Binder names are dropped, but binder info (explicit, implicit, instance) is kept, so that an identical definition really can replace the other.
- Universe parameters are replaced by their position, and levels are normalized.
- A reference to a trusted constant is written `T:<name>`. A reference to any other declaration is written `H:<its hash>`, so hashes are Merkle-style: changing a definition changes the hash of everything that uses it.
- Constructors, recursors and projections are written relative to their inductive type. Auxiliary declarations are inlined.
- Applications headed by a theorem are written `PROOF`, which is proof irrelevance without type inference.
- `mdata` is dropped. Long sub-serializations are replaced by their own SHA-256, which keeps the hash input linear in the size of the shared term.

**Constructor and field names are part of the hash.** They are part of how a type is used (`Pt.x`, `.zero`). Without them, any two structures with the same field types would count as "identical", and srs would suggest replacing one with the other.

**Mutual recursion.** srs computes strongly connected components of the reference graph. Inside a component, references are written `R:<index>`. The index comes from a canonical order: srs first hashes each member with in-component references written as `R:?`, then sorts by that hash and breaks ties by name. Self-recursive types are handled the same way. When srs hashes a trusted declaration for the index, it treats that declaration as untrusted for its own self-references, so a copy and its original serialize the same way.

**The trusted index** holds the hash of every trusted `def`, `abbrev`, `instance`, `structure`, `class` and `inductive` that the target imports. It is cached in `~/.cache/srs/`. The cache key covers the toolchain, the Lake manifest, the imported module set, the trust settings and the hash version. Declarations from `names_file` sources are few, so srs hashes them on every run.

## 5. Warnings and suggestions

| Code | When |
|---|---|
| `name-clash` | A declaration to read has the same last name component as a trusted declaration of the same kind, a different hash, and plausibly the same concept: they share a namespace component (`Foo.Nat.Prime` vs `Nat.Prime`); or the trusted one lives in the namespace of a type the custom declaration's type mentions (`Foo.Prime : ℕ → Prop` vs `Nat.Prime`); or the trusted one is a predicate or type former at the root or in a single non-type namespace with the same shape, meaning the same explicit arity and result kind (`Foo.Injective` vs `Function.Injective`, `Foo.Monotone` vs `Monotone`). Instances, structure projections (`Neg.neg`) and metaprogramming namespaces (`Lean`, `Std`, `Aesop`, …) are never compared. If several match, srs picks the one with the longest matching namespace suffix |
| `nonstandard-axiom` | An axiom in the closure other than `propext`, `Classical.choice`, `Quot.sound`. It is also added to the read list |
| `opaque-unfoldable` | `opaque` or `@[implemented_by]`: the body cannot be read |
| `notation-unresolved` | Custom notation could not be collected |
| `reuse-identical` (suggestion) | A declaration was classified as identical. `saves_lines` counts its own lines plus the custom declarations that were only reachable through it. srs attaches the suggestion to the read items that use the declaration. If the root uses it directly, srs puts it in the result's warnings instead |

srs suggests reuse only for exact structural matches, never for definitions that are merely similar.

## 6. Notation

User-defined notation and macros change how a statement reads, so the custom syntax used in the root's signature is listed with kind `notation`. srs re-runs the commands of the root's module on top of the already loaded environment, finds the command that contains the root, and takes the syntax node kinds inside its `declSig`. Kinds that are parser declarations from untrusted modules become items. Only the root's signature is examined.

## 7. Ordering and line counts

- **Read list**: srs topologically sorts the graph of declarations to read after collapsing strongly connected components, so dependencies come first. Ties are broken by module name, start line, then name.
- **Names** are shown as written in source: private declarations lose Lean's internal `_private…` prefix and are marked `"private": true` in JSON.
- **Folded lists** and `used_by` are sorted by name. Groups appear in this order: core, trusted packages by name, user sources in configuration order, then identical.
- **Lines**: a declaration's line count runs from the first to the last line of its declaration range, including its docstring. Without a range, the count is 0 and the source falls back to the pretty-printed type.
- **`closure_lines`** sums the line counts of the whole closure, including trusted declarations reached transitively.

## Machine-readable output

### `srs read --format json` → `srs/reading-set@1`

```jsonc
{
  "schema": "srs/reading-set@1",
  "tool": {"name": "srs", "version": "0.1.0"},
  "inputs": {"repo": "...", "commit": "...", "toolchain": "4.36.0",
             "mathlib_commit": "...", "config_sha256": "..."},
  "results": [{
    "root": "Fixture.usesNice",
    "summary": {"read_decls": 3, "read_lines": 6, "closure_decls": 24,
                "closure_lines": 255, "ratio": 0.02353},          // read_lines / closure_lines, 5 decimals
    "root_statement": {"type_pp": "...", "file": "Fixture/Main.lean", "range": {...}},
    "read": [{                                                    // dependency order
      "name": "Fixture.Prime",
      "kind": "def",               // def | abbrev | instance | structure | class | inductive | opaque | axiom | theorem | notation
      "module": "Fixture.Defs", "file": "Fixture/Defs.lean",
      "range": {"start": {"line": 25, "col": 0}, "end": {"line": 26, "col": 63}},
      "lines": 2,
      "source": "/-- ... -/\ndef Prime ...",
      "docstring": "...",
      "used_by": ["Fixture.Nice", "Fixture.usesNice"],
      "struct_hash": "ae51a09009…",
      "warnings": [{"code": "name-clash", "message": "...", "related": "Nat.Prime"}],
      "suggestions": [],           // {"code": "reuse-identical", "replace_with": "...", "saves_lines": N}
      "annotations": [],           // reserved for other tools
      "private": false
    }],
    "folded": [
      {"source": "trusted:core", "count": 21, "decls": ["And", "..."]},
      {"source": "trusted:mathlib", "count": 0, "decls": []},
      {"source": "identical", "count": 0, "decls": []}   // entries: {"name", "identical_to", "identical_source"}
    ],
    "axioms": [],
    "warnings": []                 // result-level: reuse-identical on the root, notation-unresolved
  }]
}
```

JSON object keys are written in Lean's `Json` order, which is deterministic but not the order shown here.

### `srs diff --format json` → `srs/diff@1`

```jsonc
{"schema": "srs/diff@1", "theorems": [{
  "root": "Fixture.usesNice",
  "delta": {"read_decls": 0, "read_lines": 2},
  "added": ["Fixture.Extra"], "removed": ["Fixture.zeroBelow"],
  "changed": ["Fixture.Nice", "Fixture.Prime"],   // struct_hash changed
  "new_suggestions": []                           // {"name", "replace_with", "saves_lines"}
}]}
```

Because hashes are Merkle-style, changing a definition also marks every listed definition that uses it as `changed`.

## Limitations

- `name-clash` is a heuristic. A data-valued function (not a predicate or type) whose namespace shares nothing with the trusted one is not compared, so such a clash is missed; comparing them flagged unrelated short names (`map`, `neg`) on real projects.
- The wrapper finds modules by searching source text for the declaration's last name component. Declarations created by macros (or named in an unusual way) are not found; srs then builds the whole target.

- Notation is collected only from the root's signature, not from the bodies of custom definitions.
- Folding is limited to trusted packages, user sources, and exact structural identity. Definitions that are equivalent but written differently are not folded.
- Byte-identical output has been checked on macOS. The computation has no platform-dependent parts, but other platforms have not been verified.
- The GitHub Action has not yet been run on a real pull request.
