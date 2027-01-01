#!/usr/bin/env bash
# PhyloSpec (https://github.com/CODEPhylo/phylospec) is not on Maven Central: build its integration
# of an engine from source at the commit pinned in pom.xml and install it in the local Maven
# repository, where phylospec-check/pom.xml finds it at 0.0.1-SNAPSHOT.
#
#   install-phylospec.sh           BEAST 3: org.phylospec:phylospec-beast3 and phylospec-beast3-popfunc,
#                                  the second built against io.github.linguaphylo:popfunc-beast, which
#                                  beast-check/install-popfunc.sh installs
#   install-phylospec.sh beastx    BEAST X: org.phylospec:phylospec-beastx, built against the beast.jar
#                                  of the BEAST X release PhyloSpec names, which is installed as
#                                  dr:beast-mcmc when it is not in the repository
set -euo pipefail

engine=${1:-beast3}
# the commit is the phylospec.commit property of pom.xml
PHYLOSPEC_COMMIT=$(sed -n 's|.*<phylospec.commit>\(.*\)</phylospec.commit>.*|\1|p' "$(dirname "$0")/pom.xml")
# the digest of lib/beast.jar in BEAST_X_v10.5.0.tgz, the release PhyloSpec builds with at that commit
BEASTX_JAR_SHA256=df11dea1d7118ff1570ad687621912b776fb683c5023333f3dbf2bc762ee136d

dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
git init -q "$dir/phylospec"
git -C "$dir/phylospec" fetch -q --depth 1 https://github.com/CODEPhylo/phylospec.git "$PHYLOSPEC_COMMIT"
git -C "$dir/phylospec" checkout -q FETCH_HEAD
# the tests are not built (one of the PopFunc integration does not compile at every commit), and
# the formatter of the build does not run on every JDK and is not what is built here
flags="-Dmaven.test.skip=true -Dspotless.skip=true"
case "$engine" in
beast3)
    mvn -q -f "$dir/phylospec/pom.xml" -Ppopfunc -pl integrations/beast3/popfunc -am install $flags
    echo "installed phylospec-beast3 and phylospec-beast3-popfunc from PhyloSpec $PHYLOSPEC_COMMIT"
    ;;
beastx)
    version=$(sed -n 's|^BEAST_MCMC_VERSION="\(.*\)"|\1|p' "$dir/phylospec/integrations/beastx/install-beast-mcmc.sh")
    if [ ! -f "$HOME/.m2/repository/dr/beast-mcmc/$version/beast-mcmc-$version.jar" ]; then
        curl -fsSL -o "$dir/beastx.tgz" \
            "https://github.com/beast-dev/beast-mcmc/releases/download/v$version/BEAST_X_v$version.tgz"
        tar -xzf "$dir/beastx.tgz" -C "$dir" "BEASTv$version/lib/beast.jar"
        jar="$dir/BEASTv$version/lib/beast.jar"
        if command -v sha256sum > /dev/null; then sum=$(sha256sum "$jar"); else sum=$(shasum -a 256 "$jar"); fi
        if [ "${sum%% *}" != "$BEASTX_JAR_SHA256" ]; then
            echo "beast.jar of BEAST X $version has the digest ${sum%% *}, not $BEASTX_JAR_SHA256" >&2
            exit 1
        fi
        mvn -q install:install-file -Dfile="$jar" -DgroupId=dr -DartifactId=beast-mcmc \
            -Dversion="$version" -Dpackaging=jar
    fi
    mvn -q -f "$dir/phylospec/pom.xml" -pl integrations/beastx/java -am install $flags
    echo "installed phylospec-beastx from PhyloSpec $PHYLOSPEC_COMMIT, with BEAST X $version"
    ;;
*)
    echo "usage: install-phylospec.sh [beast3|beastx]" >&2
    exit 2
    ;;
esac
