#!/usr/bin/env bash
set -euo pipefail
# Run from this directory in the Lean 4.33.1 / Mathlib 4.33.1 environment.
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
sha256sum -c SHA256SUMS
for m in A166Core Quad Cosets Lines Early Extra Plan Planes Packed Projection Pilot Batch Sample SampleUse Chain Bits Last Narrow Q8641 Q12097 Q19009 Q20161 Q21121 Q26881 Q28513 Q43201 Q47521 Finish A000166FourPrimeResidues End; do
  lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
for m in Audit ChainAudit EndAudit; do lean -j1 -DwarningAsError=true "$m.lean"; done
# Independent numerical cross-check only. The Lean proofs don't trust this step.
if [ "${CHECK_CPP:-0}" = 1 ]; then
  c++ -O3 -std=c++20 final.cpp -o final
  ./final > rerun.log 2>&1
  diff <(grep -v '^Stage' final.log) <(grep -v '^Stage' rerun.log)
fi
