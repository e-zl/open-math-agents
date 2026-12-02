#!/usr/bin/env bash
set -euo pipefail
fc=$(cd "${1:?formal-conjectures checkout}" && pwd)
repo=$(cd "${2:?open-math-agents checkout}" && pwd)
source_dir=$(cd "$(dirname "$0")" && pwd)
extended=${3:-}
if [[ -n "$extended" && "$extended" != --extended ]]; then exit 2; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
mkdir -p "$tmp/OMAStatements" "$tmp/OMAReductions"
git -C "$repo" cat-file blob 57dbe45a8f988d0ae12899663d545e2261f4c622 > "$tmp/OMAStatements/S_oeis_a118201.lean"
cp "$source_dir"/{Prefix,Bounds,Records,LateVisits,Audit}.lean "$tmp/"
cp "$source_dir/Reduction.lean" "$tmp/OMAReductions/R_oeis_a118201_R1.lean"
python3 "$source_dir/certify.py" "$tmp/Certified155.lean" 28969 6000 155
if [[ "$extended" == --extended ]]; then
  cp "$source_dir"/{Quantitative,Heights,LowerCandidates,Peaks,FirstHits,AuditExtended,DifferenceProfile,CaptureBand,SkippedDistances,RecordSpacing,JumpChanges,ThreeStepHeight,TwoSidedProfile,VertexGaps,ExplicitGaps,AuditGaps}.lean "$tmp/"
  python3 "$source_dir/certify.py" "$tmp/Certified515.lean" 121128 1200 515
fi
cd "$fc"
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(cat lean-toolchain)
lake env bash -c '
  set -euo pipefail
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  for m in OMAStatements/S_oeis_a118201 OMAReductions/R_oeis_a118201_R1 Records LateVisits Prefix Bounds Certified155 Audit; do
    lean -j1 -o "$m.olean" "$m.lean"
  done
  if [[ "$2" == --extended ]]; then
    for m in Quantitative Heights Peaks LowerCandidates Certified515 FirstHits AuditExtended DifferenceProfile CaptureBand SkippedDistances RecordSpacing JumpChanges ThreeStepHeight TwoSidedProfile VertexGaps ExplicitGaps AuditGaps; do
      lean -j1 -o "$m.olean" "$m.lean"
    done
  fi
' _ "$tmp" "$extended"
