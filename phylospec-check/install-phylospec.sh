#!/usr/bin/env bash
# PhyloSpec (https://github.com/CODEPhylo/phylospec) is not on Maven Central: build its BEAST 3
# integration from source at the commit pinned in pom.xml and install it in the local Maven
# repository, where phylospec-check/pom.xml finds it as org.phylospec:phylospec-beast3:0.0.1-SNAPSHOT.
set -euo pipefail

# the commit is the phylospec.commit property of pom.xml
PHYLOSPEC_COMMIT=$(sed -n 's|.*<phylospec.commit>\(.*\)</phylospec.commit>.*|\1|p' "$(dirname "$0")/pom.xml")

dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
git init -q "$dir"
git -C "$dir" fetch -q --depth 1 https://github.com/CODEPhylo/phylospec.git "$PHYLOSPEC_COMMIT"
git -C "$dir" checkout -q FETCH_HEAD
# the format check of the build does not run on every JDK, and is not what is built here
mvn -q -f "$dir/pom.xml" -pl integrations/beast3/java -am install -DskipTests -Dspotless.check.skip=true
echo "installed phylospec-beast3 from PhyloSpec $PHYLOSPEC_COMMIT"
