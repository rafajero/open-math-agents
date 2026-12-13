#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
mkdir -p checked
export LEAN_PATH="$PWD/checked:$LEAN_PATH"
for m in Support21 Defer21 Chain21 Pair21 Front21; do
  lean -j2 -DwarningAsError=true -o checked/$m.olean "$m.lean" > checked/$m.log || { cat checked/$m.log; exit 1; }
  cat checked/$m.log
done
