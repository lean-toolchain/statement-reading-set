# srs — Statement Reading Set

**Read only what you need to trust a Lean theorem statement.**

- **Input**: a theorem name.
- **Output**: the definitions you must read to understand its statement, in reading order.

Anything from Lean core, Mathlib, or another source you trust is folded away.

- **Reviewers** see how much custom code stands behind a statement, and read only that.
- **Authors** see the reading cost while designing, and learn when Mathlib already has a definition.
- **CI** reports how each pull request changes that cost.

## The problem

**Lean checks proofs, not meaning.** Whether a statement says what its author intended is up to the reviewer. The reviewer has to read every definition the statement uses.

**The cost depends on custom definitions.**
- Built only from Mathlib: minutes to check.
- Built on a project's own definitions: thousands to hundreds of thousands of lines.

**Nobody measures it.** There is no standard tool. Projects write one-off scripts, and reviewers decide by hand what to read.

## What srs solves

```
$ srs read Fixture.usesNice
Reading required: 3 custom declarations / 6 lines (2.35% of 255 dependency lines)
  ▸ Lean core (unchanged) 21

1. Fixture.zeroBelow (def, Fixture/Defs.lean:9, 2 lines)
   used by: Fixture.Nice
   │ def zeroBelow (n : ℕ) : {k : ℕ // k ≤ n} := ⟨0, helperLemma n⟩

2. Fixture.Prime (def, Fixture/Defs.lean:26, 2 lines)
   warning: same name as Nat.Prime (mathlib) but a different definition
   used by: Fixture.Nice, Fixture.usesNice
   │ def Prime (p : ℕ) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

3. Fixture.Nice (def, Fixture/Defs.lean:48, 2 lines)
   used by: Fixture.usesNice
   │ def Nice (n : ℕ) : Prop := Prime n ∧ (zeroBelow n).1 = 0
```

Reading this output from top to bottom:

- **The summary line gives the reading cost as a number.** It shows how much you must read and how small that is compared with everything the statement depends on.
- **Folded groups remove what you don't need to read.** Declarations from Lean core, Mathlib, and its dependencies are counted but not listed. Every folded group can be expanded (in Markdown and HTML output), so you can always see what was folded and why.
- **The numbered list is in reading order.** A definition always comes before the definitions that use it. `used by` tells you where each one matters.
- **Only the statement counts, not the proof.** `helperLemma` appears only inside a proof term, so it is not on the list. A proof never changes what a statement means.
- **Instances, coercions and notation are included.** They can change a statement's meaning (`+` on your own type means whatever your instance says), so they are listed like any other definition.
- **Warnings point at likely traps.** `Fixture.Prime` shares a name with Mathlib's `Nat.Prime` but is defined differently, so it deserves extra care.
- **Identical copies are folded, and replacing them is suggested.** A custom definition that is structurally identical to a trusted one is not listed. Instead you get a suggestion to reuse the original:

```
$ srs read Fixture.usesIdentical
Reading required: 0 custom declarations / 0 lines (0% of 400 dependency lines)
  ▸ Lean core (unchanged) 31
  ▸ Mathlib (unchanged) 3
  ▸ structurally identical to trusted declarations 1
  ! the statement uses a definition identical to Finset.card; replacing it saves 2 lines
```

Each declaration in a statement's dependencies ends up in exactly one place:

| Where it goes | When |
|---|---|
| Folded: Lean core / a trusted package | It comes from a trusted module or package (Mathlib and its dependencies by default) |
| Folded: a trusted source you added | You listed it, or its package, as trusted. Each source is shown separately |
| Folded: structurally identical | Its definition is identical to a trusted declaration of the same kind. Names may differ |
| **Read** | Everything else |

The computation is deterministic and uses no LLM. The same commit and configuration always give the same list, byte for byte.

srs deliberately does **not** judge whether a definition is correct (that is your job, and srs only tells you what to read), look at proof dependencies, or detect vacuous hypotheses.

## Quick start

Requirements: [elan](https://github.com/leanprover/elan). The target repository must use a Lean toolchain that srs supports (currently `leanprover/lean4:v4.36.0`).

```sh
git clone https://github.com/lean-toolchain/statement-reading-set
export PATH="$PWD/statement-reading-set/bin:$PATH"

cd path/to/your-lean-project
lake exe cache get              # if the project uses Mathlib
srs read MyProject.MainTheorem
srs read MyProject.MainTheorem --format html --out reading-set.html
```

srs never edits your project's sources. It creates a temporary Lake workspace that depends on your project, builds only the modules that declare the theorems you asked for (with your project's toolchain), and analyzes the result. The first run in a project also builds an index of trusted declarations, which takes a few seconds to a minute, and caches it in `~/.cache/srs/`.

## Usage

```
srs read <Decl.Name>... [options]       compute reading sets
srs diff <base.json> <head.json> [...]  compare two JSON results (for CI)
srs index-trusted [--rebuild]           build the trusted index ahead of time
```

`srs read` takes fully qualified names. All names are checked before the analysis starts; every unknown name is reported at once with suggestions (a name missing its namespace suggests the qualified name first). When you give several names, each gets its own result.

| Option | Meaning |
|---|---|
| `--format term\|md\|html\|json` | Output format (default `term`) |
| `--out PATH` | Write to a file instead of stdout |
| `--config PATH` | Configuration file (default `srs.toml` in the repository root) |
| `--max-items N` | List at most N declarations to read |
| `--no-notation` | Skip collecting custom notation, which re-runs the root's module and is the slowest step |
| `--rebuild` | Rebuild the trusted index |

| `srs diff` option | Meaning |
|---|---|
| `--format md\|json` | Output format (default `md`, ready to paste as a PR comment) |
| `--fail-over-lines N` | Exit with 1 if any theorem's reading set grows by more than N lines |
| `--fail-over-defs N` | Exit with 1 if any theorem's reading set grows by more than N declarations |

### Output formats

- **`term`**: the colored terminal view shown above.
- **`md`**: the same content as Markdown. Folded groups become `<details>` blocks, so it works as a GitHub comment.
- **`html`**: a single self-contained page. Each item has a "read" checkbox, stored only in your browser, and links to the definitions that use it.
- **`json`**: machine-readable output (`srs/reading-set@1`) for other tools. See [How it works](docs/how-it-works.md#machine-readable-output).

### Trusting more sources

By default srs trusts Lean core and Mathlib with its dependencies. To fold more, add an `srs.toml` to the repository root:

```toml
[[trust.sources]]
name = "reviewed in this repo"
enabled = true
names_file = "reviewed.txt"      # one fully qualified declaration name per line

[[trust.sources]]
name = "Formal Conjectures"
enabled = false                  # extra sources are off until you turn them on
package = "formal_conjectures"   # a Lake package your project already depends on
```

Each source is shown in its own folded group, because sources are not equally trustworthy. The full set of options:

```toml
[trust]
packages = ["mathlib", "batteries", "Qq", "aesop", "plausible",
            "proofwidgets", "LeanSearchClient", "importGraph"]   # default
modules  = ["Init", "Std", "Lean"]                               # core module prefixes (default)

[ci]
theorems = ["MyProject.MainTheorem", "MyProject.Corollary2"]     # representative statements
fail_over_lines = 200                                            # optional threshold
```

### In CI

The bundled GitHub Action computes the reading sets of `[ci].theorems` at the pull request's base and head, then posts (or updates) one comment:

```
- Reading set of `MyProject.MainTheorem`: +1 declarations / +12 lines
  - added: `MyProject.Extra`
  - changed: `MyProject.IsNice`
  - 💡 A definition used by `MyProject.Foo` is structurally identical to `Finset.card`. Replacing it saves 40 lines of reading
```

```yaml
on: pull_request
permissions:
  pull-requests: write
jobs:
  srs:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with: { fetch-depth: 0 }
      - uses: lean-toolchain/statement-reading-set@v0
        with:
          config: srs.toml
```

If `fail_over_lines` is set, the job fails when a pull request grows a reading set by more than that.

### Exit codes

| Code | Meaning |
|---|---|
| 0 | Success |
| 1 | `srs diff` threshold exceeded |
| 2 | Usage error or unknown declaration |
| 3 | Unsupported toolchain |
| 4 | The target or srs failed to build |

## Benchmarks

Theorems from [physlib](https://github.com/leanprover-community/physlib), a physics formalization on Mathlib, at a pinned commit (tracked in CI by `test/real-regress.sh`):

| Theorem | To read | Dependencies | Share |
|---|---|---|---|
| `qMutualInfo_strong_subadditivity` | 29 decls / 130 lines | 10,480 lines | 1.2% |
| `MState.no_cloning` | 24 decls / 124 lines | 6,277 lines | 2.0% |
| `Mixable.mix_zero` | 6 decls / 50 lines | 3,423 lines | 1.5% |
| `FreeParticle.kineticEnergy_conserved` | 23 decls / 112 lines | 7,361 lines | 1.5% |
| `RigidBody.rotationalKineticEnergy_eq_integral` | 20 decls / 122 lines | 8,644 lines | 1.4% |

Run time and memory (macOS, 16 GB RAM):

| Run | Time | Peak memory |
|---|---|---|
| 4 physlib theorems in one run, trusted index built from scratch | 79 s | 3.1 GB |
| Strong subadditivity with Mathlib untrusted (1,320 decls to read) | 94 s | 2.1 GB |
| Trusted index for all of Mathlib, first run only (then cached) | 5 min 13 s | — |
| GitHub Action on a pull request (`ubuntu-latest`) | about 3.5 min | — |

## Documentation

- [docs/how-it-works.md](docs/how-it-works.md): how the closure, folding, structural identity and ordering are computed, the JSON output format, and known limitations
- [docs/development.md](docs/development.md): how to work on srs itself

## License

[MIT](LICENSE)
