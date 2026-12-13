#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
mkdir -p checked
export LEAN_PATH="$PWD/checked:$LEAN_PATH"
for m in Pin Trim EdgeStep Tight Short Reserve Chain6 Mixed6 PinForest SidePlus CenterPlus; do
  lean -j2 -DwarningAsError=true -o checked/$m.olean "$m.lean" > checked/$m.log || { cat checked/$m.log; exit 1; }
  cat checked/$m.log
done
