#!/usr/bin/env bash
# The tree prior given the taxa and their ages (conditionOnFossilAges of SABirthDeathModel) and the
# law of the taxa (SABirthDeathTaxaModel) are in CompEvol/sampled-ancestors#31 and in no release: build
# sampled-ancestors from that pull request, at the commit pinned in pom.xml, and install it in the
# local Maven repository as io.github.compevol:sampled-ancestors:3.0.0-SNAPSHOT, which the check
# takes with -Dsampled-ancestors.version=3.0.0-SNAPSHOT.
set -euo pipefail

# the commit is the sampled-ancestors.pr.commit property of pom.xml
COMMIT=$(sed -n 's|.*<sampled-ancestors.pr.commit>\(.*\)</sampled-ancestors.pr.commit>.*|\1|p' "$(dirname "$0")/pom.xml")

dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
git init -q "$dir"
git -C "$dir" fetch -q --depth 1 https://github.com/CompEvol/sampled-ancestors.git "$COMMIT"
git -C "$dir" checkout -q FETCH_HEAD
mvn -q -f "$dir/pom.xml" install -DskipTests
echo "installed sampled-ancestors from CompEvol/sampled-ancestors $COMMIT"
