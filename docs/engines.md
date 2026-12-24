# Engines against the reference densities

The [Engines](https://codephylo.github.io/phylolean/engines.html) page of the site is the table of
tree priors by engine: for each prior and each of BEAST 3, BEAST X and RevBayes, whether the engine
agrees with the reference, differs by a constant in the number of taxa, differs, or gives no value.
It is written by `scripts/render-site.py --engines` from the JSON reports of the three checks below
(`--json`). The three reports are made by every build, each check run with `--strict`: the build
fails when a family of cases leaves its recorded state in any of the three engines.

## BEAST 3 against the reference densities

`beast-check/` is a Maven project that depends on BEAST 3 from Maven Central
(`io.github.compevol:beast-base`, version `2.8.0-rc5`; Java 25) and on PopFunc
([LinguaPhylo/PopFunc](https://github.com/LinguaPhylo/PopFunc)), the BEAST 3 package of population
functions, which is not on Maven Central and is built from source at the commit pinned in
`beast-check/install-popfunc.sh`, and on sampled-ancestors
([CompEvol/sampled-ancestors](https://github.com/CompEvol/sampled-ancestors), version `2.3.0-beta2`
from Maven Central) for the fossilized birth-death prior. It evaluates BEAST's tree priors on the trees of the reference
suite and reports each log-density with its difference from the oriented and the unoriented
reference:

    lake exe phylospec-ref > ref.json
    beast-check/install-popfunc.sh
    mvn -q -f beast-check/pom.xml compile exec:java -Dexec.args="$PWD/ref.json --strict"

A family of cases agrees with a reference when every difference is below `1e-9`, and differs by a
constant when the difference depends only on the number of taxa. With `--strict` the check fails
when a family leaves the state recorded in `BeastCheck.java`, so a change in BEAST or in a
reference is noticed. A constant is compared with its formula at the six sizes of the suite, 3, 4, 5,
10, 30 and 100 taxa, to `1e-9`:

| Constant over the oriented reference | n = 3 | 4 | 5 | 10 | 30 | 100 |
|---|---|---|---|---|---|---|
| `log (n-1)!` | 0.693147 | 1.791759 | 3.178054 | 12.801827 | 71.257039 | 359.134205 |
| `log (n! (n-1))` | 2.484907 | 4.276666 | 6.173786 | 17.301637 | 78.025532 | 368.334495 |
| `log n!` | 1.791759 | 3.178054 | 4.787492 | 15.104413 | 74.658236 | 363.739376 |
| `log n! + (n-1) log 2` | 3.178054 | 5.257495 | 7.560080 | 21.342737 | 94.759505 | 432.360946 |

With BEAST 2.8.0-rc5:

| PhyloSpec | BEAST 3 | Result |
|---|---|---|
| `Coalescent(populationSize, taxa)`, taxa at the present or dated | `Coalescent` with `ConstantPopulation` | agrees with the unoriented reference |
| `Coalescent(exponentialPopulationFunction(populationSize, growthRate), taxa)`, `growthRate ≥ 0` | `Coalescent` with `ExponentialGrowth` | agrees with the unoriented reference |
| the same, `growthRate < 0` | `Coalescent` with `ExponentialGrowth` | **differs**: BEAST is the unoriented reference plus `log Z`, `Z` the probability that the coalescent completes. BEAST does not divide by `Z`, which depends on the parameters and the sampling ages, so its density integrates to `Z < 1` |
| `Coalescent(exponentialPopulationFunction(populationSize, growthRate), taxa)` | PopFunc `ExponentialGrowth` | as `ExponentialGrowth` of `beast-base`: agrees at `growthRate ≥ 0`, the unoriented reference plus `log Z` at `growthRate < 0` |
| Expansion: the same with `ancestralPopulationSize` | PopFunc `ExponentialGrowth` with `NA` | agrees with the unoriented reference |
| `Coalescent(logisticPopulationFunction(…), taxa)`, `growthRate ≥ 0` | PopFunc `LogisticGrowth` | agrees with the unoriented reference, to `1e-8`: see below |
| exponential plateau: `Coalescent(expansionPopulationFunction(…), taxa)`, with or without `ancestralPopulationSize` | PopFunc `ExpansionGrowth` | agrees with the unoriented reference |
| `SkylineCoalescent(populationSizes, groupSizes, taxa)` | `BayesianSkyline` | agrees with the unoriented reference |
| `Yule(birthRate, taxa)` | `YuleModel` | differs by a constant: BEAST is the oriented reference plus `log (n-1)!` |
| `BirthDeath(birthRate, deathRate, samplingProbability, taxa)`, `deathRate < birthRate` | `BirthDeathGernhard08Model` | differs by a constant: BEAST is the oriented reference plus `log (n-1)!` |
| `BirthDeath(…, rootAge)` | `BirthDeathGernhard08Model`, `conditionalOnRoot` | differs by a constant: BEAST is the oriented reference, the density of the heights below the root age, plus `log (n! (n-1))` |
| `BirthDeath(…, taxa)` and `BirthDeath(…, rootAge)` | `BirthDeathGernhard08Model` with `type="labeled"` | agrees with the unoriented reference |
| fossilized birth-death given the taxa and their ages, given the origin | `SABirthDeathModel` with `origin`, and `conditionOnSampling` or `conditionOnRhoSampling` | differs by a constant, once the density of the sampling ages is taken off: BEAST is the unoriented reference plus `log n!` plus the log-density of the ages given a sample (a sample at the present with `conditionOnRhoSampling`) |
| the same, given the root age | `SABirthDeathModel` with `conditionOnRoot` | the same, the ages given a sample on each side of the root |

**The total masses differ, which matters for averaging over tree priors.** The oriented reference
integrates to 1 over labelled oriented trees, so `exp(BEAST - oriented)` is the total mass of
BEAST's density there: `2^(n-1)` for the coalescent priors and for `BirthDeathGernhard08Model` with `type="labeled"`,
`(n-1)!` for `YuleModel` (which has no `type`) and for `BirthDeathGernhard08Model` with its default
`type="unscaled"`, and `2^(n-1) Z` for exponential growth at a negative rate. (Over
unoriented trees each is divided by `2^(n-1)`; the ratios are the same.) A prior with total mass
`c` has its marginal likelihood multiplied by `c`, so a comparison or an average of `YuleModel`
against a coalescent prior in BEAST carries a factor `(n-1)! / 2^(n-1)` in favour of Yule that is
not evidence: `1.5` at 5 taxa, about `e^290` at 100 (CompEvol/beast3#408). Sampling under one prior with a fixed number of
taxa is unaffected. The priors conditioned on the root age are laws on a different space (the
heights below a given root) and are not comparable with the others as they stand.

**`SABirthDeathModel` is a density of the tree and the sampling ages jointly**, given survival,
where the reference is the law of the tree given the ages. The two differ by the density of the
ages, which depends on the rates and the ages but not on the tree, and by `n!`: on every tree of
the suite, with and without sampled ancestors, BEAST's value less that density is the unoriented
reference plus `log n!` to a relative `1e-14`. So trees with and without sampled ancestors are weighted as in
the reference (BEAST has the `2` of each branching, and a sampled ancestor has none). With the
taxa and their ages fixed, the density is not normalised over the trees the sampler visits: its
mass depends on the rates, as it must when the ages are treated as data.

**`LogisticGrowth` integrates numerically.** PopFunc's logistic function computes the integral of `1/N`
by Gauss-Legendre quadrature, to the absolute accuracy `1e-8`, where its other functions compared
here have a closed form. The error is multiplied by the number of pairs of lineages: the log-density
differs from the reference by less than `1e-14` on 3 to 5 taxa, `8e-11` on 30 dated taxa and
`2.5e-9` on 100. The check allows `1e-8` for this family and `1e-9` for every other; the others
agree to `1e-12` on 100 taxa.

Not compared, for want of a class in `beast-base`, PopFunc or sampled-ancestors: `BirthDeath` with
`deathRate ≥ birthRate` (BEAST's `birthDiffRate` is positive), the logistic function at a negative
growth rate (PopFunc's `b` is non-negative), the skyline with change times, and the fossilized
birth-death prior with the origin integrated out, PhyloSpec's `FossilizedBirthDeath` without a root
age, or given the numbers of extant and fossil taxa (the released `SABirthDeathModel` is given an
origin or conditions on the root).

## BEAST X against the reference densities

`beastx-check/` does the same for BEAST X (`beast-dev/beast-mcmc`), version 10.6.0. BEAST X is not
on Maven Central, so its `beast.jar` (in `lib/` of the release) is first put in the local Maven
repository, by a script that downloads the release named in `beastx-check/pom.xml` and checks the
digest of the jar:

    beastx-check/install-beastx.sh
    mvn -q -f beastx-check/pom.xml compile exec:java -Dexec.args="$PWD/ref.json --strict"

The classes are constructed directly, without XML. With BEAST X 10.6.0:

| PhyloSpec | BEAST X | Result |
|---|---|---|
| `Coalescent(populationSize, taxa)`, taxa at the present or dated | `CoalescentLikelihood` with `ConstantPopulationModel` | agrees with the unoriented reference |
| `Coalescent(exponentialPopulationFunction(populationSize, growthRate), taxa)`, `growthRate ≥ 0` | `ExponentialGrowthModel` | agrees with the unoriented reference |
| the same, `growthRate < 0` | `ExponentialGrowthModel` | **differs**, as in BEAST 3: the unoriented reference plus `log Z` |
| Expansion: the same with `ancestralPopulationSize` below `populationSize` | `ExpansionModel` | agrees with the unoriented reference |
| `Coalescent(logisticPopulationFunction(…), taxa)`, every growth rate | `LogisticGrowthModel` | agrees with the unoriented reference |
| exponential plateau: `Coalescent(expansionPopulationFunction(populationSize, growthRate, transitionAge), taxa)` | `ExponentialConstantModel` | **differs**: `dr.evolution.coalescent.ExpConstant` extends `ExponentialGrowth` and inherits its `getIntegral`, `(e^{r b} - e^{r a}) / (r N0)`, so on the plateau the integral of `1/N` is that of the exponential. It agrees with the reference only on trees with fewer than two lineages during the plateau; the difference is 0.21 on 3 taxa at the present and 16.7 on 100 (beast-dev/beast-mcmc#1323, reported on 10.5.0 and still present in 10.6.0) |
| `SkylineCoalescent(populationSizes, groupSizes, taxa)` | `BayesianSkylineLikelihood`, stepwise | agrees with the unoriented reference |
| `SkylineCoalescent(populationSizes, changeTimes, taxa)`, taxa at the present or dated | `PiecewisePopulationModel` | agrees with the unoriented reference, except on a tree with a coalescence exactly at a change time, where BEAST X takes the size on the younger side and the reference the size on the older side (a convention on a set of probability 0) |
| `Yule(birthRate, taxa)` | `Gernhard08BirthDeathModel` as the `yuleModel` element builds it (`UNSCALED`) | differs by a constant: the oriented reference plus `log (n-1)!` |
| `BirthDeath(…, taxa)`, `deathRate < birthRate` | `Gernhard08BirthDeathModel`, `UNSCALED` (the default of the XML element `Gernhard08BirthDeathModel`) | differs by a constant: the oriented reference plus `log (n-1)!` |
| `BirthDeath(…, rootAge)`, complete sampling | `Gernhard08BirthDeathModel`, `conditionalOnRoot`, `UNSCALED` | differs by a constant: the oriented reference plus `log (n! (n-1))` |
| `Yule` and `BirthDeath`, with `taxa` or `rootAge` | `Gernhard08BirthDeathModel`, `LABELED` | agrees with the unoriented reference |
| fossilized birth-death given the taxa and their ages, given the origin, on trees with no sampled ancestor | `EpisodicBirthDeathSamplingModel` at treatment probability `0`, with and without conditioning on a sample | differs by a constant, once the density of the sampling ages is taken off: the oriented reference plus `log n!` |

So BEAST X and BEAST 3 have the same constants: total mass `2^(n-1)` over labelled oriented trees
for the coalescent priors and for `LABELED`, `(n-1)!` for Yule and birth-death at their defaults.
`ExpConstant`'s integral is the same in BEAST 1.10.4, BEAST X 10.5.0 and 10.6.0 and the `main` branch
of `beast-mcmc` (at `de480d736`), and `ConstExponential` and `ExponentialSawtooth` inherit it in the
same way (read in the source; 10.5.0 and 10.6.0 were run, and `ExpConstant` only).

**10.5.0 and 10.6.0 give the same values** on every case of the suite compared, to the 15 decimals
printed, so every family is in the same state in both. The birth-death classes were renamed between
the two (beast-dev/beast-mcmc commits `245d76359` and `cdf228fb0`):

| BEAST X 10.5.0 | BEAST X 10.6.0 |
|---|---|
| `dr.evomodel.speciation.BirthDeathGernhard08Model` | `dr.evomodel.speciation.Gernhard08BirthDeathModel` |
| `dr.evomodel.speciation.NewBirthDeathSerialSamplingModel` | `dr.evomodel.birthdeath.EpisodicBirthDeathSamplingModel` |
| `dr.evomodel.speciation.EfficientSpeciationLikelihood` | `dr.evomodel.birthdeath.EfficientBirthDeathLikelihood` |

The XML element of the first was renamed with it, from `birthDeathModel` to
`Gernhard08BirthDeathModel`, with no synonym: 10.6.0 stops on a file of 10.5.0 that has
`birthDeathModel` ("Object with idref=birthDeath has not been parsed", on
`testBirthDeathModel_10taxa.xml` of its own examples), and reads it once the element is renamed.
The elements `yuleModel` and `newBirthDeathSerialSampling` keep their names.

Not compared: `BirthDeath` with `deathRate ≥ birthRate`; `BirthDeath(…, rootAge)` with
`samplingProbability < 1` (refused by BEAST X); Expansion with the ancestral size above the present
size; the exponential plateau with an ancestral size (`ConstExpConstModel` is a different function);
the skyline with a single size and no change time (`PiecewisePopulationModel` fails without an epoch);
the fossilized birth-death prior on a tree with a sampled ancestor, or given the root age
(`EpisodicBirthDeathSamplingModel` has every sample a tip and is given an origin).

`EpisodicBirthDeathSamplingModel` (through `EfficientBirthDeathLikelihood`) is the product of the
rates along the tree, a density of the tree and the sampling ages jointly with neither the `2` of
each branching nor the `1/n!` of the labellings: on the suite's six trees with fossil tips and no
sampled ancestor (3 to 100 taxa), its value less the log-density of the ages is the oriented
reference plus `log n!`. BEAST 3's `SABirthDeathModel` has the `2`s and is the unoriented reference
plus `log n!`; BEAST X's `Gernhard08BirthDeathModel` at its default is the oriented reference plus
`log (n-1)!`.
The check puts tips within `1e-12` of age 0 at 0: `NewickImporter` leaves contemporaneous tips at
heights that differ in the last bit, and on such a tree `CoalescentLikelihood` returns `-Infinity` for
any size that is not constant, because the integral of `1/N` over an interval of length `2e-16`
rounds to 0.

## RevBayes against the reference densities

`revbayes-check/check.py` does the same for RevBayes, given a built `rb`:

    python3 revbayes-check/check.py ref.json path/to/rb --strict

It writes a Rev script for each case (`x ~ dn…`, `x.clamp(tree)`, `x.lnProbability()`), with the
output precision set to 17 digits. With a development build of RevBayes (it reports
`1.5.0-preview`; `revbayes` at `3969edb45`, the head of `development`, 193 commits after `v1.4.2`):

| PhyloSpec | RevBayes | Result |
|---|---|---|
| `Coalescent(populationSize, taxa)`, taxa at the present or dated | `dnCoalescent` | agrees with the unoriented reference |
| `Coalescent(exponentialPopulationFunction(populationSize, growthRate), taxa)`, `growthRate ≥ 0` | `dnCoalescentDemography` with `dfExponential` | agrees with the unoriented reference |
| the same, `growthRate < 0` | the same | **differs**, as in BEAST: the unoriented reference plus `log Z` |
| exponential plateau: `Coalescent(expansionPopulationFunction(populationSize, growthRate, transitionAge), taxa)` | `dnCoalescentDemography` with `dfConstant` then `dfExponential` | agrees with the unoriented reference |
| `SkylineCoalescent(populationSizes, groupSizes, taxa)` | `dnCoalescentSkyline`, `method="events"` | agrees with the unoriented reference |
| `SkylineCoalescent(populationSizes, changeTimes, taxa)`, taxa at the present or dated | `dnCoalescentSkyline`, `method="specified"` | agrees with the unoriented reference, except on a tree with a coalescence exactly at a change time, where RevBayes, like BEAST X, takes the size on the younger side |
| `BirthDeath(…, rootAge)`, `deathRate` below or above `birthRate`, any sampling probability | `dnBDP(rootAge)`, `condition="nTaxa"` | agrees with the unoriented reference |
| the same | `dnBDP(rootAge)`, `condition="survival"` | agrees with the unoriented reference times the probability of `n` taxa given that both lineages at the root have sampled descendants |
| the same | `dnBDP(rootAge)`, `condition="time"` (the default) | agrees with the unoriented reference times the probability of `n` taxa |
| fossilized birth-death given the taxa and their ages, given the origin or the root age | `dnFBDP(originAge)` or `dnFBDP(rootAge)`, `condition="time"` | agrees with the unoriented reference times the density of the sampling ages |
| the same | `dnFBDP`, `condition="sampling"` | agrees with the unoriented reference times the density of the sampling ages given a sample (on each side of the root, with `rootAge`) |
| the same | `dnFBDP`, `condition="survival"` | **differs** unless `rho = 1`: the reference times the density of the ages given a sample at the present, times `rho` for each lineage at the start (revbayes/revbayes#1190) |

So RevBayes's densities are on labelled unoriented trees throughout, birth-death included. With
`condition="time"` or `"survival"` the density is that of the tree and of its number of taxa, which
is the reference times `(n-1) (1-u)^2 u^(n-2)` (and `(1-p0)^2` without the survival condition),
`u` and `p0` the usual functions of the rates, the sampling probability and the root age.

`dnFBDP` is a density of the tree and the sampling ages jointly, on labelled unoriented trees, the
`1/n!` of the labellings included: with `condition="time"` and `"sampling"` it is the reference
times the density of the ages to a relative `1e-14`, on trees with and without sampled ancestors. With
`condition="survival"` it divides by `pSurvival(age, 0) = (1 - E(age)) / (1 - E(0))`, and
`1 - E(0)` is `rho`: the probability of a sample at the present, divided by `rho`. The density is
then `rho` times the one conditioned on a sample at the present with `originAge`, and `rho^2` times
it with `rootAge` (differences of `log 0.7` and `2 log 0.7` at `rho = 0.7`, none at `rho = 1`); it
integrates to `rho` or `rho^2`, so a sampler that moves `rho` is affected.

Two cases give no value, in every one of 20 seeds:

- `dnBDP` with `mu = lambda` stops with "Unexpected number of taxa … in tree simulation": the tree
  drawn to initialise the node cannot be simulated (revbayes/revbayes#1188).
- `dnCoalescentDemography` with a single demographic function and dated taxa stops with "Vector index
  out of range: 0 of 0". The same size given as two pieces with a change point is evaluated, and
  agrees (revbayes/revbayes#1189).

Not compared: `Yule` and `BirthDeath` without a root age (`dnBDP` is given a root age or an origin),
Expansion and the logistic function (RevBayes has constant, exponential and linear demographic
functions), the exponential plateau with an ancestral size, and the fossilized birth-death prior
with the origin integrated out (`dnFBDP` is given an origin or a root age). `dfExponential` is defined between
its two ages only, so the exponential is given up to age 100. A case is tried with several seeds
because `x ~ dn…` draws a tree first, and that draw can fail. At a negative growth rate it completes with
probability `Z` only, about `e^-8` on 100 taxa: there the tree is drawn at a constant size, and the
sizes are set to those of the case once the reference tree is clamped. Each state holds at every
size of the suite, 3 to 100 taxa.

The build makes the binary by `revbayes-check/install-revbayes.sh path/to/rb`, from source at the
commit pinned in the script, and keeps it between builds. The release 1.4.2 is not used: it gives
`log n!` by a truncated series, so that the seven families of `dnBDP` and `dnFBDP` with a root age
or an origin are off the reference by a constant in `n`, `3.0e-6` at three taxa, `7.4e-7` at four,
`2.5e-7` at five, `7.9e-9` at ten, `3.3e-11` at thirty and none at a hundred (about `1/(1260 n⁵)`);
its other 19 families have the states of the development build.

