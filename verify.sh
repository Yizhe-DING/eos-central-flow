#!/usr/bin/env bash
# Build the Lean development and check the axioms of every recorded theorem.
set -euo pipefail
cd "$(dirname "$0")/lean"

lake exe cache get
lake build
lake build EoS.ChecksR5 EoS.R4CycleBranchChecks EoS.R4CycleChecks \
  EoS.R5BoundedConeChecks EoS.R5BoundedFermiChecks EoS.R5ConeChecks \
  EoS.R5FermiChecks EoS.R5FermiWitnessChecks

allowed=" propext Classical.choice Quot.sound "
total=0
for f in Checks ChecksR2 ChecksR3 ChecksR4 ChecksR5 R4CycleBranchChecks \
         R4CycleChecks R5BoundedConeChecks R5BoundedFermiChecks R5ConeChecks \
         R5FermiChecks R5FermiWitnessChecks; do
  out=$(lake env lean "EoS/$f.lean")
  n=0
  while IFS= read -r line; do
    case "$line" in
      *"depends on axioms: ["*)
        list=${line##*\[}
        list=${list%%\]*}
        for ax in ${list//,/ }; do
          if [[ "$allowed" != *" $ax "* ]]; then
            echo "FAIL EoS/$f.lean: $line" >&2
            exit 1
          fi
        done
        n=$((n + 1)) ;;
      *"does not depend on any axioms"*)
        n=$((n + 1)) ;;
    esac
  done <<< "$out"
  if (( n == 0 )); then
    echo "FAIL EoS/$f.lean printed no axiom report" >&2
    exit 1
  fi
  echo "PASS EoS/$f.lean ($n theorems)"
  total=$((total + n))
done
echo "All $total recorded theorems depend only on propext, Classical.choice and Quot.sound."
