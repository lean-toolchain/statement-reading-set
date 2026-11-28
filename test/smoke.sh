#!/usr/bin/env bash
# End-to-end smoke test of the user-facing wrapper (bin/srs) on the examples workspace.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
OUT="$(mktemp -d "${TMPDIR:-/tmp}/srs-smoke.XXXXXX")"
trap 'rm -rf "$OUT"' EXIT
# bin/srs runs under `set -u`; macOS ships bash 3.2, where expanding an empty array with
# "${a[@]}" is an error. Every array expansion must use the guarded form ${a[@]+"${a[@]}"}.
if grep -nE '(^|[^+])"\$\{[A-Za-z_]+\[@\]\}"' "$ROOT/bin/srs" | grep -vE '\[@\]\+"' ; then
  echo "FAIL bin/srs: unguarded array expansion (breaks on bash 3.2 when the array is empty)"; exit 1
fi
echo "PASS bin/srs: array expansions are safe on bash 3.2"

cd "$ROOT/examples"
SRS="$ROOT/bin/srs"

"$SRS" read QuantumStates.mix_le_one --format json --out "$OUT/r.json"
"$SRS" read QuantumStates.mix_le_one --format md --out "$OUT/r.md"
set +e; "$SRS" read mix_le_one 2> "$OUT/err.txt" >/dev/null; code=$?; set -e

python3 - "$OUT/r.json" "$OUT/r.md" "$OUT/err.txt" "$code" <<'PY'
import json, re, sys
r = json.load(open(sys.argv[1]))["results"][0]
md = open(sys.argv[2]).read()
err = open(sys.argv[3]).read()
fails = []
def check(c, m):
    print(("PASS " if c else "FAIL ") + m)
    if not c: fails.append(m)
check(any(i["kind"] == "notation" for i in r["read"]), "wrapper: notation found in a project that uses srcDir")
check(all(i["file"] for i in r["read"]), "wrapper: every item has a source file (srcDir resolved)")
check(not any(w["code"] == "notation-unresolved" for w in r["warnings"]), "wrapper: no notation-unresolved warning")
m = re.search(r"of ([0-9,]+) dependency lines", md)
check(m is not None and re.fullmatch(r"\d{1,3}(,\d{3})*", m.group(1)) is not None,
      f"markdown: thousands separators are well formed ({m.group(1) if m else None})")
check(sys.argv[4] == "2" and "QuantumStates.mix_le_one" in err, "wrapper: unknown name exits 2 and suggests the qualified name")
sys.exit(1 if fails else 0)
PY
echo "SMOKE PASSED"
