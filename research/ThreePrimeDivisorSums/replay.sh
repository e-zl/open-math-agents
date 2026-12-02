#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]]; then
  echo 'usage: bash replay.sh PINNED_FORMAL_CONJECTURES_CHECKOUT OPEN_MATH_AGENTS_CHECKOUT' >&2
  exit 2
fi
fc=$(cd "$1" && pwd)
catalog=$(cd "$2" && pwd)
src=$(cd "$(dirname "$0")" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/OMAStatements"
git -C "$catalog" show HEAD:statements/oeis-a297844.lean > "$scratch/OMAStatements/S_oeis_a297844.lean"
cp "$src/"*.lean "$scratch/"
cat > "$scratch/Audit.lean" <<'LEAN'
import CertifiedTriples
#print axioms PrimeTriples.no_triple
#print axioms PrimeTriples.triple_iff
#print axioms PrimeTriples.size_gap
#print axioms PrimeTriples.unique_partner
#print axioms PrimeTriples.farey_exclude
#print axioms PrimeTriples.small_rectangle
#print axioms PrimeTriples.balanced_formula
#print axioms PrimeTriples.balanced_gap
#print axioms PrimeTriples.root_coprime
#print axioms PrimeTriples.balanced_divisibility
#print axioms PrimeTriples.approximation
#print axioms PrimeTriples.bands_sound
LEAN
cd "$fc"
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(cat lean-toolchain)
lake env bash -c '
  set -euo pipefail
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in OMAStatements/S_oeis_a297844 Triples Balanced Small Case2 Case3 Case5 Case7 Case11 Case13 CertifiedTriples; do
    lean -j1 -o "$module.olean" "$module.lean"
  done
  lean Audit.lean
' _ "$scratch"
