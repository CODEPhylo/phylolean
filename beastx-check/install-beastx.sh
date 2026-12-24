#!/usr/bin/env bash
# BEAST X (https://github.com/beast-dev/beast-mcmc) is not on Maven Central: take beast.jar from the
# release whose version is the beastx.version property of pom.xml, check it against the digest
# below, and install it in the local Maven repository, where beastx-check/pom.xml finds it as
# dr:beast-mcmc. Does nothing if that version is already installed.
set -euo pipefail

# sha256 of lib/beast.jar in the release
BEASTX_JAR_SHA256=ae5cd0609f397a2d4b251fcb397e7ac525c49dcc22c066c7141448a1a1bd1526

version=$(sed -n 's|.*<beastx.version>\(.*\)</beastx.version>.*|\1|p' "$(dirname "$0")/pom.xml")
if [ -f "$HOME/.m2/repository/dr/beast-mcmc/$version/beast-mcmc-$version.jar" ]; then
    echo "BEAST X $version is already in the local Maven repository"
    exit 0
fi

dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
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
echo "installed beast.jar of BEAST X $version"
