#!/usr/bin/env bash
# Regression tracking on real Lean projects pinned to a fixed revision (test/real/projects.json).
#
#   test/real-regress.sh            compare with test/real/<name>.expected.json
#   test/real-regress.sh --update   rewrite the expected files (review the diff before committing)
#
# Each project must use the same Mathlib commit as examples/, so the Mathlib build is shared:
# the project's .lake/packages is linked to examples/.lake/packages. Only the listed modules are
# built. The expected files hold a digest (names, kinds, line counts, hashes, warnings), not the
# projects' source text.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
WS="$ROOT/examples"
WORK="${SRS_REAL_DIR:-$ROOT/.lake/real}"
UPDATE=0; [ "${1:-}" = "--update" ] && UPDATE=1
OUT="$(mktemp -d "${TMPDIR:-/tmp}/srs-real.XXXXXX")"
trap 'rm -rf "$OUT"' EXIT

cd "$WS"
[ -d .lake/packages/mathlib/.lake/build ] || lake exe cache get
lake build srs-core >/dev/null
WS_LEAN_PATH="$(lake env printenv LEAN_PATH)"
SRS_CORE="$ROOT/.lake/build/bin/srs-core"
WS_MATHLIB=$(python3 -c "import json;print(next(p['rev'] for p in json.load(open('$WS/lake-manifest.json'))['packages'] if p['name']=='mathlib'))")

fail=0
count=$(python3 -c "import json;print(len(json.load(open('$HERE/real/projects.json'))))")
for idx in $(seq 0 $((count - 1))); do
  get() { python3 -c "import json,sys;v=json.load(open('$HERE/real/projects.json'))[$idx]['$1'];print(' '.join(v) if isinstance(v,list) else v)"; }
  name=$(get name); url=$(get url); rev=$(get rev); mods=$(get modules); thms=$(get theorems)
  dir="$WORK/$name"
  if [ "$(git -C "$dir" rev-parse HEAD 2>/dev/null || true)" != "$rev" ]; then
    rm -rf "$dir"; mkdir -p "$dir"
    git -C "$dir" init -q
    git -C "$dir" fetch -q --depth 1 "$url" "$rev"
    git -C "$dir" checkout -q FETCH_HEAD
  fi
  P_MATHLIB=$(python3 -c "import json;print(next(p['rev'] for p in json.load(open('$dir/lake-manifest.json'))['packages'] if p['name']=='mathlib'))")
  if [ "$P_MATHLIB" != "$WS_MATHLIB" ]; then
    echo "FAIL $name: pinned revision uses Mathlib $P_MATHLIB, examples/ uses $WS_MATHLIB; pin a matching revision"
    fail=1; continue
  fi
  mkdir -p "$dir/.lake"
  [ -L "$dir/.lake/packages" ] || { rm -rf "$dir/.lake/packages"; ln -s "$WS/.lake/packages" "$dir/.lake/packages"; }
  # shellcheck disable=SC2086
  (cd "$dir" && lake build $mods >"$OUT/$name.build.log" 2>&1) \
    || { tail -30 "$OUT/$name.build.log"; echo "FAIL $name: build failed"; fail=1; continue; }
  # shellcheck disable=SC2086
  (cd "$dir" && LEAN_PATH="$WS_LEAN_PATH:$dir/.lake/build/lib/lean" "$SRS_CORE" read $thms \
      --import "$(echo $mods | tr ' ' ',')" --repo "$dir" --workspace "$dir" --commit "$rev" \
      --format json --out "$OUT/$name.raw.json")
  python3 "$HERE/real/digest.py" "$OUT/$name.raw.json" "$OUT/$name.json"
  exp="$HERE/real/$name.expected.json"
  if [ $UPDATE = 1 ]; then
    cp "$OUT/$name.json" "$exp"; echo "UPDATED $name"
  elif diff -u "$exp" "$OUT/$name.json" > "$OUT/$name.diff"; then
    echo "PASS $name"
  else
    echo "FAIL $name (output differs from $name.expected.json)"; head -80 "$OUT/$name.diff"; fail=1
  fi
done
[ $fail = 0 ] && echo "ALL REAL PROJECTS MATCH" || exit 1
