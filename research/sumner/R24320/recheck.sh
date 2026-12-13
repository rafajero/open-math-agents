#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
mkdir -p checked
export LEAN_PATH="$PWD/checked:$LEAN_PATH"
for m in FanPool20 Select20 Seed20 Sharp20; do
  lean -j2 -DwarningAsError=true -o checked/$m.olean "$m.lean" > checked/$m.log || { cat checked/$m.log; exit 1; }
  cat checked/$m.log
done
