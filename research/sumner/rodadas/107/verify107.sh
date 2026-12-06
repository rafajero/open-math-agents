#!/usr/bin/env bash
set -euo pipefail
round="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:?supply existing Mathlib and Sumner_TwoLeafPools cache}"
export PYTHONDONTWRITEBYTECODE=1
python3 "$round/census107.py" "$work/tabs"
(cd "$work/tabs" && sha256sum -c "$round/tables.sha256")
c++ -O3 -std=c++17 "$round/audit107.cpp" -o "$work/audit"
"$work/audit" "$work/tabs"
python3 "$round/ports107.py" "$work/tabs"
python3 "$round/mixed107.py" "$work/tabs"
python3 "$round/cert107.py" "$work/certs"
compile() {
  local src="$1"
  lean -j1 -s131072 --root="$(dirname "$src")" -DwarningAsError=true -o "$work/$(basename "$src" .lean).olean" "$src"
}
compile "$round/../103/Sumner_Terminal103.lean"
compile "$round/../104/Sumner_Check104.lean"
for mod in Cut Extension Ports Host; do compile "$round/Sumner_${mod}107.lean"; done
for src in "$work"/certs/Ports*.lean; do lean -j1 -s131072 -DwarningAsError=true "$src"; done
