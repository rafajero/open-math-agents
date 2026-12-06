#!/usr/bin/env bash
# Lean 4.8, the repository cache and Mathlib are supplied by the caller.
set -euo pipefail
round_dir="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:?set LEAN_PATH to the existing Sumner and Mathlib cache}"
python3 "$round_dir/certify104.py" "$work"
python3 "$round_dir/obstructions104.py" "$work"
cmp "$round_dir/obstructions.tsv" "$work/obstructions.tsv"
cmp "$round_dir/patterns.tsv" "$work/patterns.tsv"
python3 "$round_dir/kernel104.py" "$work"
compile_module() {
  local file="$1"
  local mod
  mod="$(basename "$file" .lean)"
  lean -j1 --root="$(dirname "$file")" -DwarningAsError=true -o "$work/$mod.olean" "$file"
}
compile_module "$round_dir/../103/Sumner_Terminal103.lean"
for mod in Sumner_Forks104 Sumner_Pruning104 Sumner_Cut104 Sumner_Check104; do
  compile_module "$round_dir/$mod.lean"
done
for level in "$work"/Level*.lean; do
  lean -j1 -s131072 -DwarningAsError=true "$level" > "$level.log"
  if rg -q 'sorryAx|error:' "$level.log"; then exit 1; fi
  wc -l "$level.log"
done
