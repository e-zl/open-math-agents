#!/usr/bin/env bash
set -euo pipefail
fc=$(cd "${1:?formal-conjectures checkout}" && pwd)
repo=$(cd "${2:?open-math-agents checkout}" && pwd)
src=$(cd "$(dirname "$0")" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/OMAStatements" "$tmp/OMAReductions"
git -C "$repo" cat-file blob 6349754553627569ac5b8de80e16ab9e5c1cc3ac > "$tmp/OMAStatements/S_oeis_a261625.lean"
git -C "$repo" cat-file blob aa3b485760f4b17a1dc772b50eb3be2f4351b30b > "$tmp/OMAReductions/R_oeis_a261625_R1.lean"
cp "$src"/{LinearWitness,LeastInClasses,SieveFactors,ExplicitExample,AuditLinear}.lean "$tmp/"
cd "$fc"
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(cat lean-toolchain)
lake env bash -c '
 set -euo pipefail
 cd "$1"
 export LEAN_PATH="$1:$LEAN_PATH"
 for mod in OMAStatements/S_oeis_a261625 OMAReductions/R_oeis_a261625_R1 LinearWitness LeastInClasses SieveFactors ExplicitExample AuditLinear; do
   lean -j1 -o "$mod.olean" "$mod.lean"
 done
' _ "$tmp"
