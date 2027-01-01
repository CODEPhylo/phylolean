#!/usr/bin/env bash
# PhyloSpec (https://github.com/CODEPhylo/phylospec) is not on Maven Central: build its BEAST 3
# integration and its PopFunc integration from source at the commit pinned in pom.xml and install
# them in the local Maven repository, where phylospec-check/pom.xml finds them as
# org.phylospec:phylospec-beast3 and org.phylospec:phylospec-beast3-popfunc, 0.0.1-SNAPSHOT. The
# PopFunc integration is built against io.github.linguaphylo:popfunc-beast, which
# beast-check/install-popfunc.sh installs.
set -euo pipefail

# the commit is the phylospec.commit property of pom.xml
PHYLOSPEC_COMMIT=$(sed -n 's|.*<phylospec.commit>\(.*\)</phylospec.commit>.*|\1|p' "$(dirname "$0")/pom.xml")

dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
git init -q "$dir"
git -C "$dir" fetch -q --depth 1 https://github.com/CODEPhylo/phylospec.git "$PHYLOSPEC_COMMIT"
git -C "$dir" checkout -q FETCH_HEAD
# the formatter of the build does not run on every JDK, and is not what is built here
mvn -q -f "$dir/pom.xml" -Ppopfunc -pl integrations/beast3/popfunc -am install -Dmaven.test.skip=true -Dspotless.skip=true
echo "installed phylospec-beast3 and phylospec-beast3-popfunc from PhyloSpec $PHYLOSPEC_COMMIT"
