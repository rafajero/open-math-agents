#!/usr/bin/env bash
set -euo pipefail
round="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:?set LEAN_PATH to Mathlib and Sumner_TwoLeafPools}"
export PYTHONDONTWRITEBYTECODE=1
python3 "$round/census106.py" "$work"
PYTHONPATH="$round/../104" python3 - "$work/masks.dat" <<'PY'
import sys
from search104 import classify
forests,fit,_,minimal=classify()
with open(sys.argv[1],'w') as out:
    for key,es in forests.items():
        print(int(fit[key] is not None),minimal.index(es)+1 if es in minimal else 0,
              len(es),*(7*a+b for a,b in es),file=out)
PY
c++ -std=c++17 -O3 "$round/../104/audit104.cpp" -o "$work/audit"
"$work/audit" "$work/masks.dat" < "$work/queries.dat" >/dev/null
compile() {
  local src="$1"
  lean -j1 -s131072 --root="$(dirname "$src")" -DwarningAsError=true -o "$work/$(basename "$src" .lean).olean" "$src"
}
compile "$round/../103/Sumner_Terminal103.lean"
compile "$round/../104/Sumner_Check104.lean"
compile "$round/../105/Sumner_Census105.lean"
for name in Census Count Palette Block Cut; do compile "$round/Sumner_${name}106.lean"; done
for src in "$work"/Five*.lean; do lean -j1 -s131072 -DwarningAsError=true "$src"; done
