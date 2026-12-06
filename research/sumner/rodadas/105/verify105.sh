#!/usr/bin/env bash
set -euo pipefail
round="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:?set LEAN_PATH to the Sumner and Mathlib caches}"
export PYTHONDONTWRITEBYTECODE=1
python3 "$round/eight105.py" "$work/proofs"
python3 "$round/audit105.py" "$work/audit"
compile() {
  local src="$1"
  lean -j1 -s131072 --root="$(dirname "$src")" -DwarningAsError=true -o "$work/$(basename "$src" .lean).olean" "$src"
}
compile "$round/../103/Sumner_Terminal103.lean"
compile "$round/../104/Sumner_Check104.lean"
compile "$round/../104/Sumner_Pruning104.lean"
for mod in Sumner_Pruning105 Sumner_Census105 Sumner_Heart105 Sumner_Cut105; do
  compile "$round/$mod.lean"
done
for cert in "$work"/proofs/Four*.lean; do
  lean -j1 -s131072 -DwarningAsError=true "$cert"
done
