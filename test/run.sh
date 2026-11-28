#!/usr/bin/env bash
# Acceptance tests on the `Fixture` library of the examples workspace
# (needs network once for the Mathlib cache).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
WS="$(cd "$HERE/../examples" && pwd)"
FX="$WS/fixture"
OUT="$(mktemp -d "${TMPDIR:-/tmp}/srs-test.XXXXXX")"
trap 'rm -rf "$OUT"; [ -f "$FX/Fixture/Defs.lean.orig" ] && mv "$FX/Fixture/Defs.lean.orig" "$FX/Fixture/Defs.lean"' EXIT
cd "$WS"
[ -d .lake/packages/mathlib/.lake/build ] || lake exe cache get
lake build Fixture srs-core >/dev/null

THMS=(Fixture.mathlibOnly Fixture.usesIdentical Fixture.usesNearCopy Fixture.usesInstance
      Fixture.usesNice Fixture.usesMutual "Fixture.usesMutual'" Fixture.usesNotation
      Fixture.usesAuxNames Fixture.usesSynonym Fixture.usesBox "Fixture.usesPrivate'" Fixture.usesDeriving
      Fixture.usesNsConcepts Fixture.usesBoxNeg)
srs() { lake exe srs-core "$@" --repo "$FX" --workspace "$WS" --import Fixture --commit fixture; }
srs read "${THMS[@]}" --format json --out "$OUT/a.json"
srs read "${THMS[@]}" --format json --out "$OUT/b.json"
python3 "$HERE/check.py" "$OUT/a.json" "$OUT/b.json"

# unknown names: all reported, namespace-aware suggestions
set +e
srs read Fixture.nope1 usesNice Fixture.nope2 2> "$OUT/cli.err" >/dev/null
code=$?
set -e
python3 "$HERE/check.py" cli "$OUT/cli.err" "$code"

# renderers smoke test
srs read Fixture.usesNice --format md --out "$OUT/r.md";   grep -q "Reading required" "$OUT/r.md"
srs read Fixture.usesNice --format html --out "$OUT/r.html"; grep -q 'id="srs-data"' "$OUT/r.html"
echo "PASS renderers (md, html)"

# user trust source (names_file) via srs.toml
cat > "$OUT/srs.toml" <<TOML
[trust]
modules = ["Init", "Std", "Lean"]   # comment

[[trust.sources]]
name = "reviewed"
enabled = true
names_file = "$OUT/reviewed.txt"

[[trust.sources]]
name = "disabled"
enabled = false
names_file = "$OUT/reviewed.txt"
TOML
printf '# reviewed\nFixture.Prime\n' > "$OUT/reviewed.txt"
srs read Fixture.usesNice --config "$OUT/srs.toml" --format json --out "$OUT/u.json"
python3 - "$OUT/u.json" <<'PY'
import json, sys
r = json.load(open(sys.argv[1]))["results"][0]
names = [i["name"] for i in r["read"]]
f = {g["source"]: g for g in r["folded"]}
assert "Fixture.Prime" not in names, names
assert f["user:reviewed"]["decls"] == ["Fixture.Prime"], f
assert "user:disabled" not in f, f
print("PASS user trust source folds Fixture.Prime separately; disabled source ignored")
PY

# diff: add Extra, change Prime, drop zeroBelow from Nice
cp fixture/Fixture/Defs.lean fixture/Fixture/Defs.lean.orig
python3 - "$FX/Fixture/Defs.lean" <<'PY'
import sys; p = sys.argv[1]; s = open(p).read()
s = s.replace("def Prime (p : ℕ) : Prop := 2 ≤ p ∧", "def Prime (p : ℕ) : Prop := 3 ≤ p ∧")
s = s.replace("def Nice (n : ℕ) : Prop := Prime n ∧ (zeroBelow n).1 = 0",
  "def Extra (n : ℕ) : Prop :=\n  n ≠ 1 ∧\n  n ≠ 4\n\n/-- Nice. -/\ndef Nice (n : ℕ) : Prop := Prime n ∧ Extra n")
open(p, "w").write(s)
PY
lake build Fixture >/dev/null
srs read Fixture.usesNice --format json --out "$OUT/head.json"
mv fixture/Fixture/Defs.lean.orig fixture/Fixture/Defs.lean
lake build Fixture >/dev/null
set +e
srs diff "$OUT/a.json" "$OUT/head.json" --format json --fail-over-lines 0 --out "$OUT/diff.json"
code=$?
set -e
python3 "$HERE/check.py" diff "$OUT/diff.json" "$code"
srs diff "$OUT/a.json" "$OUT/head.json" --format md
echo "ALL TESTS PASSED"
