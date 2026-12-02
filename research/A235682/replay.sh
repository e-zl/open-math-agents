#!/usr/bin/env bash
set -euo pipefail
fc=$(cd "${1:?formal-conjectures checkout}" && pwd)
repo=$(cd "${2:?open-math-agents checkout}" && pwd)
extended=${3:-}
if [[ -n "$extended" && "$extended" != --extended ]]; then exit 2; fi
src=$(cd "$(dirname "$0")" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/OMAStatements" "$tmp/OMAReductions"
git -C "$repo" cat-file blob 7ddfe30a9577f42a2bc5f42acd8f3e3146d509cc > "$tmp/OMAStatements/S_oeis_a235682.lean"
git -C "$repo" cat-file blob bcb202515d4522f2b70633c7ca11bee257db7b7e > "$tmp/OMAReductions/R_oeis_a235682_R1.lean"
cp "$src"/{PrimeParameters,Residues,SmallSummands,Density,FiniteProof,AuditTotients}.lean "$tmp/"
if [[ "$extended" == --extended ]]; then
  cp "$src/ExtendedBase.lean" "$tmp/"
  python3 "$src/choose_witnesses.py" 50000 "$tmp/witnesses.txt" "$tmp/ranks.txt"
  python3 "$src/build_extended.py" "$tmp" "$tmp/witnesses.txt" "$tmp/ranks.txt"
fi
cd "$fc"
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(cat lean-toolchain)
lake env bash -c '
 set -euo pipefail
 cd "$1"
 export LEAN_PATH="$1:$LEAN_PATH"
 for mod in OMAStatements/S_oeis_a235682 OMAReductions/R_oeis_a235682_R1 PrimeParameters Residues SmallSummands Density FiniteProof AuditTotients; do
   lean -j1 -o "$mod.olean" "$mod.lean"
 done
 if [[ "$2" == --extended ]]; then
   for file in ExtendedBase.lean RankBlock*.lean Ranks.lean Cases*.lean CertifiedInterval.lean; do
     lean -j1 -o "${file%.lean}.olean" "$file"
   done
 fi
' _ "$tmp" "$extended"
