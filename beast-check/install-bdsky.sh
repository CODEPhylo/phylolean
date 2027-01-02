#!/usr/bin/env bash
# BDSKY (https://github.com/BEAST2-Dev/bdsky), the birth-death skyline of Stadler et al. (2013), with
# sampled ancestors (Gavryushkina et al. 2014), is a BEAST 2.7 package and is not on Maven Central.
# Its density, BirthDeathSkylineModel, compiles unchanged against BEAST 3: build that class from
# source at the commit pinned in pom.xml and install it in the local Maven repository, where
# beast-check/pom.xml finds it as phylolean.local:bdsky:<bdsky.version>. The rest of the package (its
# BEAUti panels and plots) is not built.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
prop() { sed -n "s|.*<$1>\(.*\)</$1>.*|\1|p" "$here/pom.xml" | head -1; }
BDSKY_COMMIT=$(prop bdsky.commit)

dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
git init -q "$dir"
git -C "$dir" fetch -q --depth 1 https://github.com/BEAST2-Dev/bdsky.git "$BDSKY_COMMIT"
git -C "$dir" checkout -q FETCH_HEAD
cat > "$dir/pom.xml" <<POM
<project xmlns="http://maven.apache.org/POM/4.0.0">
  <modelVersion>4.0.0</modelVersion>
  <groupId>phylolean.local</groupId>
  <artifactId>bdsky</artifactId>
  <version>$(prop bdsky.version)</version>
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
  <build>
    <sourceDirectory>src</sourceDirectory>
    <plugins>
      <plugin>
        <groupId>org.apache.maven.plugins</groupId>
        <artifactId>maven-compiler-plugin</artifactId>
        <configuration>
          <includes><include>bdsky/evolution/speciation/BirthDeathSkylineModel.java</include></includes>
        </configuration>
      </plugin>
    </plugins>
  </build>
</project>
POM
mvn -q -f "$dir/pom.xml" install -DskipTests
echo "installed bdsky from BEAST2-Dev/bdsky $BDSKY_COMMIT"
