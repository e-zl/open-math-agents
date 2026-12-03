#!/usr/bin/env bash
set -eu
src=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
lake env bash -eu -c '
  src=$1
  build=$2
  export LEAN_PATH="$build:${LEAN_PATH:-}"
  for module in Books Dyadic Radix Rays FastTable FastRays Smooth210 SmoothClass; do
    lean -j2 -R "$src" -o "$build/$module.olean" "$src/$module.lean"
  done
' _ "$src" "$build"
