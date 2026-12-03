#!/usr/bin/env bash
set -eu
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$src/../.." && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir -p "$build/OMAReductions"
cp "$repo/reductions/OeisA105020.conjecture.R1.lean" "$build/OMAReductions/R_OeisA105020_conjecture_R1.lean"
lake build 'FormalConjectures.OEIS.«105020»'
lake env bash -eu -c '
  src=$1
  build=$2
  export LEAN_PATH="$build:${LEAN_PATH:-}"
  parent=OMAReductions/R_OeisA105020_conjecture_R1
  lean -R "$build" -o "$build/$parent.olean" "$build/$parent.lean"
  for module in GoldRows GoldCount PrimeClassCounts GoldAP; do
    lean -R "$src" -o "$build/$module.olean" "$src/$module.lean"
  done
' _ "$src" "$build"
