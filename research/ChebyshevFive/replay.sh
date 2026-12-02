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
revision=ff6b11eecadb06e8269de72c38c67026add8a669
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/OMAStatements" "$scratch/OMAReductions"
git -C "$catalog" show "$revision:statements/mse-2615963.lean" > "$scratch/OMAStatements/S_mse_2615963.lean"
git -C "$catalog" show "$revision:reductions/mse-2615963.R3.lean" > "$scratch/OMAReductions/R_mse_2615963_R3.lean"
git -C "$catalog" show "$revision:proofs/mse-2615963.R3.H1.lean" > "$scratch/FieldTrace.lean"
cp "$src/"*.lean "$scratch/"
mkdir -p "$scratch/cases"
python3 "$src/certify_cases.py" "$scratch/cases" --through 37 > "$scratch/cases.txt"
cmp "$src/CertifiedResidues.lean" "$scratch/cases/CertifiedResidues.lean"
cp "$scratch/cases/"*.lean "$scratch/"
cd "$fc"
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(cat lean-toolchain)
lake env bash -c '
  set -euo pipefail
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in OMAStatements/S_mse_2615963 OMAReductions/R_mse_2615963_R3 FieldTrace Completion PairDivisors FiveSmall LocalFive Original ResiduePairs ResidueFive SignBlocks CommonDivisor; do
    lean -j1 -o "$module.olean" "$module.lean"
  done
  for file in Checked*.lean; do
    lean -j1 -M16000 -o "${file%.lean}.olean" "$file"
  done
  lean -j1 -o Certificate.olean Certificate.lean
  while IFS= read -r module; do
    lean -j1 -M10500 -o "$module.olean" "$module.lean"
  done < cases.txt
  lean -j1 Audit.lean
' _ "$scratch"
