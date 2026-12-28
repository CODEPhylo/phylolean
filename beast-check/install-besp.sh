#!/usr/bin/env bash
# BESP (https://github.com/laduplessis/besp), the Bayesian epoch sampling skyline of Parag, du Plessis
# and Pybus (2020), is a BEAST 2.6 package and is not on Maven Central. Its port to BEAST 2.7
# (https://github.com/walterxie/besp, an open pull request on the original) compiles unchanged
# against BEAST 3: build it from source at the commit pinned in pom.xml and install it in the local
# Maven repository, where beast-check/pom.xml finds it as phylolean.local:besp:<besp.version>.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
prop() { sed -n "s|.*<$1>\(.*\)</$1>.*|\1|p" "$here/pom.xml" | head -1; }
BESP_COMMIT=$(prop besp.commit)

dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
git init -q "$dir"
git -C "$dir" fetch -q --depth 1 https://github.com/walterxie/besp.git "$BESP_COMMIT"
git -C "$dir" checkout -q FETCH_HEAD
cat > "$dir/pom.xml" <<POM
<project xmlns="http://maven.apache.org/POM/4.0.0">
  <modelVersion>4.0.0</modelVersion>
  <groupId>phylolean.local</groupId>
  <artifactId>besp</artifactId>
  <version>$(prop besp.version)</version>
  <properties>
    <maven.compiler.release>$(prop maven.compiler.release)</maven.compiler.release>
    <project.build.sourceEncoding>UTF-8</project.build.sourceEncoding>
  </properties>
  <dependencies>
    <dependency>
      <groupId>io.github.compevol</groupId>
      <artifactId>beast-base</artifactId>
      <version>$(prop beast.version)</version>
      <scope>provided</scope>
    </dependency>
  </dependencies>
  <build><sourceDirectory>src</sourceDirectory></build>
</project>
POM
mvn -q -f "$dir/pom.xml" install -DskipTests
echo "installed besp from walterxie/besp $BESP_COMMIT"
