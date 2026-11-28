# Developing srs

This page covers how to work on srs: how to change it safely and how to check your changes. For how the computation itself works, see [how-it-works.md](how-it-works.md).

## How the repository is laid out for verification

The implementation and everything that verifies it live in one repository, so every change is checked against the same commit:

- The root is the srs Lake package (`StatementReadingSet/`, `Main.lean`, `bin/srs`).
- `examples/` is a single Lake workspace that requires Mathlib and srs itself by path (`..`). It always builds against your current code.
  - `examples/fixture/`: small declarations, each isolating one behavior. Used by the acceptance checks.
  - `examples/<project>/`: small but realistic projects. Each has an `srs.toml` (the theorems to track) and an `expected.json` (the reviewed output). Used by the regression check.
- `test/` holds the checks:

| Check | What it guards |
|---|---|
| `lake env lean test/Unit.lean` | pure helpers (number formatting, SHA-256, config parsing) |
| `test/run.sh` | behavior: assertions on fixture output (`test/check.py`), determinism, `srs diff` |
| `test/regress.sh` | regressions: every example's output must equal its `expected.json` |
| `test/smoke.sh` | the user path: `bin/srs` on the examples workspace, as a user would run it |
| `test/real-regress.sh` | real projects pinned to a fixed revision (`test/real/projects.json`) must give the output in `test/real/<name>.expected.json` |

CI runs all of them on every push and pull request; the real-project check runs as a separate, parallel job because it builds part of each pinned project.

## Match the toolchain first

srs reads `.olean` files, and those only load into the exact Lean version that wrote them. So srs is always built with the same toolchain as the project it analyzes, and each supported toolchain needs its own build.

To move to a new toolchain:

1. Update `lean-toolchain` here and in `examples/`. Point the Mathlib `rev` in `examples/lakefile.toml` at the matching tag and run `lake update` in `examples/`.
2. Run `lake build`. Breakage usually comes from core API changes, not logic. String functions that now return `Slice`, and stricter struct-instance layout, are typical. Keep such workarounds in small helpers (see `StatementReadingSet/Util.lean`) instead of scattering them.
3. Run all checks (below). A toolchain bump is done only when they pass. If `test/regress.sh` reports differences, decide for each one whether it is a real change in Mathlib or a regression in srs before updating the expected files.

## The edit–check loop

```sh
lake build                                 # build the library and srs-core
cd examples
lake exe cache get                         # once: Mathlib build cache
lake build                                 # rebuild fixtures and examples after editing them
lake exe srs-core read Fixture.usesNice --repo fixture --import Fixture   # look at real output
```

- `lake exe srs-core` inside `examples/` rebuilds srs-core first, so you always run your current code.
- Pass `--import <Library>` to load only the library you are looking at, and `--repo <its directory>` so file paths and `srs.toml` resolve as they would for a user.
- Loading Mathlib takes most of the run time. Batch several theorem names into one `read` when you are exploring.
- The trusted index is cached in `~/.cache/srs/`. Its key includes the hash version and the imported module set, so it normally invalidates itself. Pass `--rebuild` when you are not sure.
- Pass `--no-notation` when you are not working on notation. Collecting notation re-runs the root's module and is the slowest step.

## Start every behavior change with a fixture

The fixture library imports only the parts of Mathlib it needs. Each fixture theorem isolates one behavior: proof irrelevance, instances, identical copies, name clashes, mutual inductives, notation.

When you add or fix a behavior:

1. Add the smallest declaration that shows it to `examples/fixture/Fixture/Defs.lean`, and a theorem using it to `Main.lean`.
2. Write the expected result as an assertion in `test/check.py`, and add the theorem to the list in `test/run.sh`.
3. Watch the assertion fail, then implement.

Assert on the meaning, not the whole output. For example, check that `X` is in `read`, that `X` comes before `Y`, or that a warning with code `C` mentions `Z`. Then unrelated changes don't break the test.

Regressions found on real projects belong in the fixtures too (`usesAuxNames`, `usesSynonym`, `usesBox`, `usesPrivate'`, `usesDeriving`). When you find a wrong result on a real project, first reduce it to a fixture declaration that reproduces it, then fix it.

A bug in the user-facing path (the wrapper, file lookup, rendering) belongs in `test/smoke.sh` or `test/Unit.lean` instead, because the acceptance checks call `srs-core` directly.

Also test the negative case. Every rule that folds something away needs a test where a near miss is *not* folded (see `MyCard2`). A wrong fold hides a definition from every reader, so it is the most expensive bug srs can have.

## Keep the output deterministic

The same commit and configuration must produce byte-identical output. The test suite checks this by running twice and comparing. Rules that keep it true:

- Sort every list you emit by a defined key. Never emit hash map or hash set iteration order.
- Never feed anything into a hash that depends on names (except where documented), source positions, memory addresses, or the machine.
- Keep timing and progress messages on stderr only.

## Changing the hash

The structural hash decides what gets folded, so treat changes to it carefully:

- Bump `hashVersion` in `StructHash.lean` whenever serialization changes. It is part of the index cache key, so stale indexes are discarded.
- Re-check the identity tests. A copy of a trusted definition must still fold, a one-token change must not, and renamed mutual inductives must still hash equal.
- Hash a trusted declaration and an untrusted copy of it through the same code path. Asymmetries, such as treating self-references differently, silently break identity.

## Tracking regressions with the examples

`test/regress.sh` compares each example's full JSON output with its `expected.json`, after removing the repository path and commit. A difference means the output changed. Read the diff and decide:

- **A regression**: fix srs.
- **An intended change** (a new field, a better rule): run `test/regress.sh --update`, review the `expected.json` diff as part of your change, and explain it in the commit message.

To track a new kind of project, add a directory under `examples/` with its sources, an `srs.toml` whose `[ci].theorems` lists the statements to follow, and a `[[lean_lib]]` entry (with `srcDir`) in `examples/lakefile.toml`. Then run `test/regress.sh --update` and review the new `expected.json` by hand: it becomes the reference.

## Tracking real projects

The examples are written for srs, so they only contain the cases we already thought of. `test/real-regress.sh` also follows a few theorems from real formalization projects, each pinned to one commit in `test/real/projects.json`:

- Only the listed `modules` are built. The project's `.lake/packages` is linked to the one in `examples/`, so the pinned revision must use the same Mathlib commit as `examples/` (the script checks this).
- The expected file is a digest made by `test/real/digest.py`: names, kinds, line counts, structural hashes, `used_by`, warnings and folded counts. Source text is not stored.
- A difference is read the same way as for the examples: a regression to fix, or an intended change to accept with `--update` and explain.

When you move to a new toolchain or Mathlib, re-pin each project to a revision that uses the new Mathlib, run `test/real-regress.sh --update`, and review the digest diff: differences then come from the projects and Mathlib, not only from srs. To add a project, append an entry (name, url, rev, modules, theorems) and run `--update`.

## Changing the output format

The JSON format is meant for other tools, so they depend on its fields.

- Adding a field is fine. Renaming or removing one, or changing its meaning, means bumping the schema version (`srs/reading-set@N`, `srs/diff@N`).
- `srs diff` must still read results from the previous version, because CI compares a base commit computed by the old code with a head computed by the new code.
- Update [how-it-works.md](how-it-works.md#machine-readable-output) in the same change.

## Before opening a pull request

```sh
lake build && lake env lean test/Unit.lean
test/run.sh        # ends with ALL TESTS PASSED
test/regress.sh    # ends with ALL EXAMPLES MATCH
test/smoke.sh      # ends with SMOKE PASSED
test/real-regress.sh   # ends with ALL REAL PROJECTS MATCH
```

`test/run.sh` restores the fixture sources even if it fails halfway, but check `git status` in `examples/fixture` anyway.

Then update the documentation that your change affects. User-visible behavior, options and exit codes go in the README. Rules and output fields go in `how-it-works.md`.

## Releasing

srs uses [semantic versioning](https://semver.org). While the major version is 0, a minor bump (`0.2.0`) may change behavior or the JSON format; a patch bump (`0.1.1`) only fixes bugs.

1. Update the version in `lakefile.toml` and `toolVersion` in `StatementReadingSet/Types.lean`.
2. Merge to `main` with all checks passing.
3. Tag the release and move the major tag that users reference from their workflows (`uses: lean-toolchain/statement-reading-set@v0`):

```sh
git tag -a v0.1.1 -m "v0.1.1" && git push origin v0.1.1
git tag -f v0 v0.1.1 && git push -f origin v0
gh release create v0.1.1 --generate-notes
```

Moving `v0` is the one force-push in this workflow: it is a tag, not a branch, and moving it is how users of `@v0` receive fixes.
