#!/usr/bin/env bash
# RevBayes (https://github.com/revbayes/revbayes) built from source at the commit below, the binary
# copied to the path given: install-revbayes.sh path/to/rb. The commit is on the development
# branch: the release 1.4.2 computes log n! by a truncated series (3e-6 off at three taxa), which
# the families with a factorial would need a tolerance for. Boost is linked statically, so the
# binary runs where Boost is not installed. Needs cmake, a C++ compiler and the Boost libraries.
set -euo pipefail

REVBAYES_COMMIT=3969edb45c44f997a55c61d99bae116ba18f71c3

dest=${1:?usage: install-revbayes.sh path/to/rb}
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
git init -q "$dir"
git -C "$dir" fetch -q --depth 1 https://github.com/revbayes/revbayes.git "$REVBAYES_COMMIT"
git -C "$dir" checkout -q FETCH_HEAD
(cd "$dir/projects/cmake" && ./build.sh -static_boost true -j "$(getconf _NPROCESSORS_ONLN)")
mkdir -p "$(dirname "$dest")"
cp "$dir/projects/cmake/build/rb" "$dest"
echo "built RevBayes at $REVBAYES_COMMIT: $dest"
