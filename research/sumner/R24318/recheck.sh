#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
mkdir -p checked
export LEAN_PATH="$PWD/checked:$LEAN_PATH"
for m in Leaves Sink Band Flexible LiftOne Prune8 Step8 Short8 Reserve8 Chain8 Mixed8 Side8 Center8; do
  lean -j2 -DwarningAsError=true -o checked/$m.olean "$m.lean" > checked/$m.log || { cat checked/$m.log; exit 1; }
  cat checked/$m.log
done
