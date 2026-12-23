#!/usr/bin/env bash
# PopFunc (https://github.com/LinguaPhylo/PopFunc), the BEAST 3 package of population functions, is
# not on Maven Central: build its popfunc-beast module from source at the commit pinned in pom.xml and install
# it in the local Maven repository, where beast-check/pom.xml finds it as
# io.github.linguaphylo:popfunc-beast:0.1.0-SNAPSHOT.
set -euo pipefail

# the commit is the popfunc.commit property of pom.xml
POPFUNC_COMMIT=$(sed -n 's|.*<popfunc.commit>\(.*\)</popfunc.commit>.*|\1|p' "$(dirname "$0")/pom.xml")

dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
git init -q "$dir"
git -C "$dir" fetch -q --depth 1 https://github.com/LinguaPhylo/PopFunc.git "$POPFUNC_COMMIT"
git -C "$dir" checkout -q FETCH_HEAD
mvn -q -f "$dir/pom.xml" -pl popfunc-beast -am install -DskipTests
echo "installed popfunc-beast from PopFunc $POPFUNC_COMMIT"
