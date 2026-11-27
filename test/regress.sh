#!/usr/bin/env bash
# Golden regression over every example project in examples/.
#
#   test/regress.sh            compare current output with examples/*/expected.json
#   test/regress.sh --update   rewrite the expected files (review the diff before committing)
#
# Each example directory holds an `srs.toml` whose [ci].theorems lists the statements to track.
# Machine- and checkout-specific inputs (repository path, commit) are removed before comparing.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
WS="$(cd "$HERE/../examples" && pwd)"
UPDATE=0; [ "${1:-}" = "--update" ] && UPDATE=1
OUT="$(mktemp -d "${TMPDIR:-/tmp}/srs-regress.XXXXXX")"
trap 'rm -rf "$OUT"' EXIT

cd "$WS"
[ -d .lake/packages/mathlib/.lake/build ] || lake exe cache get
lake build >/dev/null

normalize() {
  python3 - "$1" "$2" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
for k in ("repo", "commit"):
    d["inputs"].pop(k, None)
json.dump(d, open(sys.argv[2], "w"), indent=2, sort_keys=True, ensure_ascii=False)
open(sys.argv[2], "a").write("\n")
PY
}

fail=0
for dir in "$WS"/*/; do
  ex="$(basename "$dir")"
  [ -f "$dir/srs.toml" ] || continue
  lib="$(cd "$dir" && ls *.lean | head -1)"; lib="${lib%.lean}"
  thms=$(sed -n '/^\[ci\]/,/^\[/p' "$dir/srs.toml" | sed -n 's/^theorems *= *\[\(.*\)\]/\1/p' | tr -d '",')
  # shellcheck disable=SC2086
  lake exe srs-core read $thms --config "$dir/srs.toml" --repo "$dir" --workspace "$WS" \
    --import "$lib" --commit regress --format json --out "$OUT/$ex.raw.json"
  normalize "$OUT/$ex.raw.json" "$OUT/$ex.json"
  if [ $UPDATE = 1 ]; then
    cp "$OUT/$ex.json" "$dir/expected.json"; echo "UPDATED $ex"
  elif diff -u "$dir/expected.json" "$OUT/$ex.json" > "$OUT/$ex.diff"; then
    echo "PASS $ex"
  else
    echo "FAIL $ex (output differs from expected.json)"; head -60 "$OUT/$ex.diff"; fail=1
  fi
done
[ $fail = 0 ] && echo "ALL EXAMPLES MATCH" || exit 1
