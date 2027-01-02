# Engines against the reference densities

Under the [Engines](https://codephylo.github.io/phylolean/engines.html) page of the site, the page of
[tree priors by engine](https://codephylo.github.io/phylolean/tree-priors.html) is the table of
tree priors by engine: for each prior and each of BEAST 3, BEAST X and RevBayes, the engine's density
as a multiple of the reference (the reference itself, the reference over `2^(n-1)`, or another
constant in the number of taxa), or that it differs, or gives no value. The reference is the density
on labelled unoriented trees, the trees a sampler's tree moves sample (see
[below](#the-trees-the-tree-moves-sample)), and integrates to one over them.
It is written by `scripts/render-site.py --engines` from the JSON reports of the three checks below
(`--json`).

A report is of one **configuration** of an engine: the engine at one version with its packages at
given versions or commits. An engine can have several, given to `--engines` in order; reports with the
same `engine` are its configurations, and all but the first have a name (`configuration`), whether
they are released (`released`) and a link (`link`). The table by engine has one column for an engine,
its first configuration, and says in a cell where another configuration has another verdict or
compares a prior the first does not. Each engine has a page of its own (`beast3.html`, `beastx.html`,
`revbayes.html`) with every family of cases, the notes of the check and what is not compared, a
column for each configuration, and first the families on which the configurations differ. BEAST 3 has
two: the packages as released, and sampled-ancestors built from
[CompEvol/sampled-ancestors#38](https://github.com/CompEvol/sampled-ancestors/pull/38) at the commit
pinned in `beast-check/pom.xml` (`--fossil-laws`). A configuration whose pins do not change is
computed once, its report kept under the hash of the files the check reads; when a release supersedes
a configuration, its report is dropped from `--engines`.

A family of a report has the name of its prior and of the engine's class (`family`), a `qualifier`
where it is a restriction of the cases of a prior, such as `deathRate = birthRate`, and the
`tolerance` it is held to; the report has the tolerance of the check, and a cell of the table gives a
family's where it is another. The render fails when two families of an engine have the same label in
a row and different verdicts. A family gives **no value** when the engine stops with an error, or
returns NaN or an infinity, on every case: the three checks count a value that is not finite as no
value, and a family with a value on some of its cases only is in no recorded state.

The reports are made by every build, each check run with `--strict`: the build
fails when a family of cases leaves its recorded state in any of the three engines. **The number an engine returns is compared with the reference as it is**: nothing is taken off it
and nothing is put on the reference. The engine is given the inputs that state the PhyloSpec
distribution, and is the reference, a constant in the number of taxa times it, or differs. Where an
engine has no input that gives the law (it conditions on sampled descendants where the law is given
the number of taxa, or gives the density of the tree and the sampling ages jointly where the law is
given the ages) its nearest density is compared and differs, and the notes say what it is a density
of. One thing is checked of a family that differs: at a negative growth rate, where all three engines
are the reference plus `log Z`, `Z` being the `logNormaliser` of the case, the build fails when the
difference is another; and the families of [rates by epoch](#rates-constant-within-epochs) that
differ by an amount known in closed form are held to it in the same way. It fails too when a
comparison is lost: when the engine throws an exception on a case, or when a family recorded in a
check has no case compared. The exceptions are named in the check with their reason and listed in
its report: in `BeastCheck`, the families of `conditionOnFossilAges` and of
`SABirthDeathTaxaModel` while the released sampled-ancestors does not have them.

## BEAST 3 against the reference densities

`beast-check/` is a Maven project that depends on BEAST 3 from Maven Central
(`io.github.compevol:beast-base`, version `2.8.0-rc5`; Java 25) and on PopFunc
([LinguaPhylo/PopFunc](https://github.com/LinguaPhylo/PopFunc)), the BEAST 3 package of population
functions, which is not on Maven Central and is built from source at the commit pinned in
`beast-check/install-popfunc.sh`, and on sampled-ancestors
([CompEvol/sampled-ancestors](https://github.com/CompEvol/sampled-ancestors), version `2.3.0-beta2`
from Maven Central) for the fossilized birth-death prior. It evaluates BEAST's tree priors on the trees of the reference
suite and reports each log-density with its difference from the reference and from the log-density on
oriented trees, which is the reference less `(n-1) log 2`:

    lake exe phylospec-ref > ref.json
    beast-check/install-popfunc.sh
    mvn -q -f beast-check/pom.xml compile exec:java -Dexec.args="$PWD/ref.json --strict"

A family of cases is the reference, or the reference over `2^(n-1)`, when every difference is below `1e-9`,
and the reference times another constant when the difference depends only on the number of taxa. With `--strict` the check fails
when a family leaves the state recorded in `BeastCheck.java`, so a change in BEAST or in the
reference is noticed. A constant is compared with its formula at the sizes of the suite, 2 to 6, 8,
10, 30 and 100 taxa, to `1e-9`; at six of them:

| Log of the constant over the reference | n = 3 | 4 | 5 | 10 | 30 | 100 |
|---|---|---|---|---|---|---|
| `(n-1) log 2`, taken off for the density on oriented trees | 1.386294 | 2.079442 | 2.772589 | 6.238325 | 20.101268 | 68.621571 |
| `log (n-1)! - (n-1) log 2` | -0.693147 | -0.287682 | 0.405465 | 6.563503 | 51.155771 | 290.512634 |
| `log (n! (n-1)) - (n-1) log 2` | 1.098612 | 2.197225 | 3.401197 | 11.063313 | 57.924264 | 299.712925 |
| `log n! - (n-1) log 2` | 0.405465 | 1.098612 | 2.014903 | 8.866088 | 54.556968 | 295.117805 |
| `log n!` | 1.791759 | 3.178054 | 4.787492 | 15.104413 | 74.658236 | 363.739376 |

With BEAST 2.8.0-rc5:

| PhyloSpec | BEAST 3 | Result |
|---|---|---|
| `Coalescent(populationSize, taxa)`, taxa at the present or dated | `Coalescent` with `ConstantPopulation` | the reference |
| `Coalescent(exponentialPopulationFunction(populationSize, growthRate), taxa)`, `growthRate ≥ 0` | `Coalescent` with `ExponentialGrowth` | the reference |
| the same, `growthRate < 0` | `Coalescent` with `ExponentialGrowth` | **differs**: BEAST is the reference plus `log Z`, `Z` the probability that the coalescent completes. BEAST does not divide by `Z`, which depends on the parameters and the sampling ages, so its density integrates to `Z < 1`, and the posterior is wrong when the growth rate or the size is sampled: see below |
| `Coalescent(exponentialPopulationFunction(populationSize, growthRate), taxa)` | PopFunc `ExponentialGrowth` | as `ExponentialGrowth` of `beast-base`: the reference at `growthRate ≥ 0`, the reference plus `log Z` at `growthRate < 0` |
| Expansion: the same with `ancestralPopulationSize` | PopFunc `ExponentialGrowth` with `NA` | the reference |
| `Coalescent(logisticPopulationFunction(…), taxa)`, `growthRate ≥ 0` | PopFunc `LogisticGrowth` | the reference, to `1e-8`: see below |
| exponential plateau: `Coalescent(expansionPopulationFunction(…), taxa)`, with or without `ancestralPopulationSize` | PopFunc `ExpansionGrowth` | the reference |
| `SkylineCoalescent(populationSizes, groupSizes, taxa)` | `BayesianSkyline` | the reference |
| `Yule(birthRate, taxa)` | `YuleModel` | differs by a constant: BEAST is the reference plus `log (n-1)! - (n-1) log 2` |
| `BirthDeath(birthRate, deathRate, samplingProbability, taxa)`, `deathRate < birthRate` | `BirthDeathGernhard08Model` | differs by a constant: BEAST is the reference plus `log (n-1)! - (n-1) log 2` |
| `BirthDeath(…, rootAge)` | `BirthDeathGernhard08Model`, `conditionalOnRoot` | differs by a constant: BEAST is the reference, the density of the heights below the root age, plus `log (n! (n-1)) - (n-1) log 2` |
| `BirthDeath(…, taxa)` and `BirthDeath(…, rootAge)` | `BirthDeathGernhard08Model` with `type="labeled"` | the reference |
| fossilized birth-death given the taxa and their ages, given the origin | `SABirthDeathModel` with `origin`, and `conditionOnSampling` or `conditionOnRhoSampling` | **differs**: BEAST's is the density of the tree and the sampling ages jointly, given a sample (a sample at the present with `conditionOnRhoSampling`) |
| the same, given the root age | `SABirthDeathModel` with `conditionOnRoot` | the same, the ages given a sample on each side of the root |
| the tree and the taxa jointly, given the origin and a sample: the fossilized birth-death prior times the law of the taxa | `SABirthDeathModel` with `origin` and `conditionOnSampling` | differs by a constant: BEAST is the reference plus `log n!`, the number of labellings of the taxa |
| the same, given the root age and a sample on each side of the root | `SABirthDeathModel` with `conditionOnRoot` and `conditionOnSampling` | the same constant |
| the tree and its number of tips jointly, given the origin and a sampled tip: the birth-death prior given the origin and the number of taxa times the law of that number | BDMM-Prime `BirthDeathMigrationDistribution` with the origin as `processLength` | the reference: on the 54 cases whose rates differ with its analytical solution, and on the 12 at `deathRate = birthRate` with its numerical one, to `1e-6` (the largest difference is `4.3e-7`) |
| the tree and its number of tips jointly, given the root age and a sampled tip on each side of the root: the birth-death prior given the root age and the number of taxa times the law of that number | BDMM-Prime `BirthDeathMigrationDistribution` with `conditionOnRoot` | the reference: on the 54 cases whose rates differ with its analytical solution, and on the 12 at `deathRate = birthRate` with its numerical one, to `1e-6` (the largest difference is `3.6e-7`) |
| the same | `SABirthDeathModel` with `conditionOnRoot`, `conditionOnSampling`, at `samplingRate = 0` | the reference times `n!` on the 54 cases whose rates differ; `NaN` on the 12 at `deathRate = birthRate` |
| the tree, the number of taxa and their ages jointly: the coalescent prior at a constant size times the Poisson taxa law with the intensity `β N`, at the window set to the span of the taxa | BESP `bsp.distributions.BESP` (walterxie/besp at `c4553f8`, built from source), one size and one sampling intensity | the reference times `n!`, on 10 cases. The window is read off the taxa, so the value is the density of no generative law of the taxa (below); it takes no window, and is not compared on a window that ends after the oldest taxon |
| the same | `SABirthDeathModel` with `origin` and `conditionOnSampling`, `samplingRate = 0` | differs by a constant on the 54 cases whose rates differ: BEAST is the reference plus `log n!`, as at a positive sampling rate; **differs** on the 12 at `deathRate = birthRate`, where it gives `NaN` |

**The total masses differ, which matters for averaging over tree priors.** The reference
integrates to 1 over labelled unoriented trees, so `exp(BEAST - reference)` is the total mass of
BEAST's density there: `1` for the coalescent priors and for `BirthDeathGernhard08Model` with `type="labeled"`,
`(n-1)! / 2^(n-1)` for `YuleModel` (which has no `type`) and for `BirthDeathGernhard08Model` with its default
`type="unscaled"`, and `Z` for exponential growth at a negative rate. A prior with total mass
`c` has its marginal likelihood multiplied by `c`, so a comparison or an average of `YuleModel`
against a coalescent prior in BEAST carries a factor `(n-1)! / 2^(n-1)` in favour of Yule that is
not evidence: `1.5` at 5 taxa, about `e^290` at 100 (CompEvol/beast3#408). Sampling under one prior with a fixed number of
taxa is unaffected. The priors conditioned on the root age are laws on a different space (the
heights below a given root) and are not comparable with the others as they stand.

**At a negative growth rate the engines sample the wrong posterior.** `Z` is not a constant: it
depends on the growth rate, the population size and the sampling ages. The reference is the law of
the tree given that the sample has a common ancestor, which a sample of sequences always has, the
density divided by `Z`; BEAST's density has mass one at a rate of zero or above and mass `Z` below.
When the growth rate or the population size is sampled, the posterior is multiplied by `Z` on the
negative side and not on the other, so a chain that crosses zero gives too little weight to negative
rates, the less the more negative the rate. Only with every parameter of the population size fixed is
sampling unaffected. The same holds of BEAST X and RevBayes, which do not divide by `Z` either.

**`SABirthDeathModel` is a density of the tree and the sampling ages jointly**, given survival,
where the reference is the law of the tree given the ages: another law, and the released
`SABirthDeathModel` differs from the reference on every case, by an amount that depends on the rates
and the ages. With the
taxa and their ages fixed, the density is not normalised over the trees the sampler visits: its
mass depends on the rates, as it must when the ages are treated as data.

**The birth-death density given the origin is a prior times a law of the number of taxa.** With no
sampling through time every taxon is at the present, and the law of the taxa is the law of their
number given the origin and a sampled tip (`bdTaxaOriginLaw`): the law of the process given a
sampled tip is it composed with the birth-death prior given the origin and the number of taxa
(`lintegral_bdSampleOriginLaw`), for every rate, `deathRate ≥ birthRate` included. The 84 cases
`phylolean.BirthDeathGivenOrigin` have the log-density of that prior as `logDensity` and the log of
the probability of the number of taxa as `logTaxaDensity`, and an engine's density given the origin
and survival is compared with their sum. BDMM-Prime is that sum; `SABirthDeathModel` at
`samplingRate = 0` is it plus `log n!` and gives `NaN` at `deathRate = birthRate`.

**Given the root age it is the same.** Two lineages at the root age, a sampled tip on each side:
the law of the number of taxa, at least two, given that event (`bdTaxaRootAgeLaw`) has the mass
`(n - 1) (W'(R)/λ)² W(R)^(n-2) / (1 - p₀(R))²` at `n` taxa (`bdTaxaRootAgeLaw_singleton`), and the
law of the process given the event is it composed with the birth-death prior given the root age
and the number of taxa (`lintegral_bdSampleRootAgeLaw`), for every rate. The 84 cases of
`BirthDeath` with a root age have the log of that mass as `logTaxaDensity`. BDMM-Prime with
`conditionOnRoot`, which differs from the prior alone, is the sum; `SABirthDeathModel` with
`conditionOnRoot` and `conditionOnSampling` at `samplingRate = 0` is it plus `log n!` and gives
`NaN` at `deathRate = birthRate`; RevBayes' `dnBDP` with `condition="survival"` and `dnFBDP` with
`psi = 0` and `condition="sampling"` are the sum where the rates differ and give no value at
`mu = lambda`. BEAST X has no density given the root age and survival: its
`EpisodicBirthDeathSamplingModel` is given an origin, and its `Gernhard08BirthDeathModel` with
`conditionalOnRoot` is given the number of taxa.

**The likelihoods of the sampling times are the density of no generative law of the taxa.**
BEAST X's `BNPRSamplingLikelihood` (preferential sampling, Karcher et al. 2016, 2020) and BEAST 2's
BESP (the epoch sampling skyline, Parag et al. 2020) give, for the ages of the taxa, the sum of the
log of the sampling intensity `s` over the tips less its integral from the youngest tip to the
oldest. That is the formula of the density of the Poisson taxa law (`poissonTaxaLaw`),
`e^{-L}/n! · ∏ s(tᵢ)`, with the window set to the span of the taxa and without the `1/n!` of the
labellings: each engine is that reference times `n!` on every case, 27 and four with a tip at a
change time for `BNPRSamplingLikelihood`, 10 for BESP with the coalescent prior of the tree.

A window that ends at the oldest taxon is read off the taxa after they are sampled, and no
generative law can have it: the oldest sampling time is not known before the taxa are drawn. The
same holds at the young end, where the engines put the youngest tip at age `0` and start the
integral there. There are two generative laws of the taxa, and the engines' value is the density
of neither:

| Generative law | Given | The engines' value over its density, beyond `n!` |
|---|---|---|
| the Poisson taxa law on a window `[0, T]` (`poissonTaxaLaw`) | the window | `exp (∫ s from the oldest taxon to T)`: the engines lack the factor for no sampling after the oldest taxon |
| the arrivals taxa law (`arrivalsTaxaLaw`): the taxa after the youngest the first arrivals of a Poisson process running back in time | the number of taxa | `s` at the youngest taxon (`logPoissonTaxa_eq_logArrivalsTaxa`) |

Each factor depends on the parameters that are sampled. Neither engine takes a window, and the 31
cases of the Poisson taxa law on a window one half longer than the span of the taxa are not
compared with either; no engine claims the arrivals taxa law, and none is compared with it. BESP
is compared at one size and one intensity; its sizes and intensities change at events of the
tree, and the cases with a skyline are not compared with it. `BNPRSamplingLikelihood` integrates
by the midpoint rule on the epochs it is given, here those of the skyline, where the rule is
exact.

**It is the tree prior times a law of the taxa.** The law of the process given a sample, on the
number of taxa, their ages and the tree, is the law of the taxa composed with the law of the tree
given the taxa and their ages, proved given the origin and given the root age
(`BirthDeath/Forward/FBDTaxaOrigin`, `FBDTaxaRoot`). Each reference case given the origin or the
root age has the log-density of its taxa under that law, `logTaxaDensity`, and
`SABirthDeathModel` with `conditionOnSampling` is compared with `logDensity + logTaxaDensity`: it is
that plus `log n!` on every case, 44 given the origin and 36 given the root age. The reference has
the taxa labelled uniformly at random and `n!` is the number of labellings, so BEAST's value is the
density of the tree and the ages with the labels given. With `conditionOnRhoSampling` the event is
a sample at the present, whose law of the taxa is not proved here, and it is not compared with the
product.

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

**The tree prior and the law of the taxa, from the pull request.** CompEvol/sampled-ancestors#38,
which no release has, gives the model as two densities: the tree prior given the taxa and their
ages, `SABirthDeathModel` with `conditionOnFossilAges`, and the law of the taxa,
`SABirthDeathTaxaModel`, each with the origin integrated out, an origin or the root age. It is
version 3.0.0 of the package, and has the fixes of CompEvol/sampled-ancestors#32 and #34 too: the
density of the tree on named taxa, over `n!`, the extant-sample conditioning with removal, and a
value at `deathRate = birthRate` with no sampling through time.
Every build installs sampled-ancestors from that pull request, at the commit pinned in
`beast-check/pom.xml` (`beast-check/install-sampled-ancestors-pr.sh`), and runs the check again
with it:

    beast-check/install-sampled-ancestors-pr.sh
    mvn -q -f beast-check/pom.xml -Dsampled-ancestors.version=3.0.0-SNAPSHOT compile exec:java -Dexec.args="ref.json --strict --fossil-laws"

At `da2b1a886`, version 3.0.0, every family of `SABirthDeathModel` and `SABirthDeathTaxaModel` but those of another
law is the reference, to `1e-9`, on every case of the suite, on 3 to 100 taxa and five sets of
rates:

- the tree prior, `conditionOnFossilAges`, on 44, 44 and 36 cases, and on 66 and 66 with no sampling
  through time, where it is `BirthDeath` given the taxa or the root age, at `deathRate = birthRate`
  too;
- the law of the taxa, `SABirthDeathTaxaModel`, against the `logTaxaDensity` of the case, on 44 cases
  given the origin and 36 given the root age, and on 66 and 66 with no sampling through time;
- the two added, with the origin integrated out, against the law given the numbers of extant and
  fossil taxa, on 44 cases: the one comparison of that law outside the library;
- the tree and the taxa jointly, `conditionOnSampling`, on 44 and 36 cases, and on 66 and 66 with no
  sampling through time, where the released version is the reference plus `log n!` and gives `NaN`
  on the 12 and 12 cases at `deathRate = birthRate`.

The check reads from the classes which of these the sampled-ancestors it runs has, and expects the
states of that version. The normalisers are implemented there again, in Java; the code is by the authors of
this library, from the same derivation, so it checks the programs and not the derivation. `--fossil-laws` fails the run when `conditionOnFossilAges` or `SABirthDeathTaxaModel` is missing.

**BirthDeath at a death rate above the birth rate, by the same run.** `BirthDeathGernhard08Model`
takes the difference of the rates, which must be positive, and their ratio; `SABirthDeathModel` takes
the birth and death rates themselves. With `conditionOnFossilAges` and a sampling rate of zero it is
the birth-death prior, conditioned on the taxa or on the root age as well, and it is compared with
`BirthDeath` on every case whose rates differ: the reference on 54 cases without a root age and 54
with one, to `1e-9`, the 18 of each at a death rate above the birth rate to `3e-13`. At a death rate
equal to the birth rate it gives an infinite value.

**BirthDeath with a root age, by BDMM-Prime.** BDMM-Prime (`io.github.tgvaughan:bdmm-prime`, from
Maven Central at the version in `beast-check/pom.xml`) takes the birth and death rates themselves
too, with a root age or an origin. Its `BirthDeathMigrationDistribution` with `conditionOnRoot`, one
type and every tip at the present is the density given the root age and sampled descendants on both
sides of the root, and it has no input that conditions on the number of taxa: it **differs** from
the reference on the 54 cases whose rates differ, with its analytical solution, and on the 12 at a
death rate equal to the birth rate, where that solution refuses and its numerical one is compared.

No engine is the reference for `BirthDeath` at a death rate equal to the birth rate, with a root age
or without one: 24 cases.

## The trees the tree moves sample

On the site this is a page under Engines,
[the trees a sampler samples](https://codephylo.github.io/phylolean/sampled-trees.html), written by
`scripts/render-site.py --sampling` from the reports of the three checks below.

An engine stores a first and a second child at each node, so a labelled tree on `n` taxa has
`2^(n-1)` stored forms. Were they equally frequent under its tree moves, the stored trees would be
the space sampled and the density to integrate to one would be the one on oriented trees. They are
not, in any of the three engines, each run on the Yule prior alone with tree moves of its own:

| Engine | On three taxa, the cherry is the first child of the root | Frequency of a stored tree over that of its topology, times `2^(n-1)`, on three taxa |
|---|---|---|
| BEAST 3 | 88.8% of the time | 0.22 to 1.78 |
| BEAST X | 59.6% | 0.81 to 1.19 |
| RevBayes | 91.7% | 0.16 to 1.84 |

Equally frequent orientations would give 50% and 1. In each engine every topology has its exact
frequency.

### BEAST 3

`SamplingCheck`, in `beast-check/`, runs BEAST's MCMC on a tree prior alone, with the tree operators
and weights of the BEAUti templates and fixed seeds, and counts the stored trees visited:

    mvn -q -f beast-check/pom.xml compile exec:java -Dexec.mainClass=phylolean.SamplingCheck -Dexec.args="--strict"

With BEAST 2.8.0-rc5 and sampled-ancestors 2.3.0-beta2, 20 million steps a run:

| Yule, taxa | Topologies | Largest difference of a topology's frequency from its exact value | Stored trees visited | Frequency of a stored tree over that of its topology, times `2^(n-1)` |
|---|---|---|---|---|
| 3 | 3 | 0.00054 | 12 of 12 | 0.22 to 1.78 |
| 4 | 15 | 0.00039 | 120 of 120 | 0.30 to 2.17 |
| 5 | 105 | 0.00020 | 1680 of 1680 | 0.21 to 2.72 |

The topologies have their exact frequencies, `2^(n-1) / (n! ∏ m(v))` with `m(v)` the number of
nodes at and below the node `v`. The stored forms of a topology do not have equal ones: on three
taxa the cherry is the left child of the root 89% of the time. `TreeOperator.replace` removes a
child and appends the replacement, so a subtree that a move prunes and attaches again becomes the
right child. Run alone on three taxa (once, by hand, under the constant coalescent; not part of
the check), narrow or wide `Exchange` reach 6 of the 12 stored trees, and `WilsonBalding` or
`BactrianSubtreeScale` leave the starting orientation and do not return to it; on two taxa the
two children are never swapped.

With the operators of the sampled-ancestors template, on the fossilized birth-death prior given the
origin, three taxa at the ages 0, 1 and 2 and the rates fixed, the frequency of each of the eight
topologies (a sampled ancestor being part of the topology) is the integral of `SABirthDeathModel`'s
density over the heights, the tree taken unoriented, to 0.0007. By the number `k` of sampled
ancestors:

| `k` | Sampled | From the density on unoriented trees | From that density × `2^-k` | From that density × `2^k` |
|---|---|---|---|---|
| 0 | 0.0621 | 0.0621 | 0.1576 | 0.0204 |
| 1 | 0.3879 | 0.3886 | 0.4935 | 0.2559 |
| 2 | 0.5501 | 0.5494 | 0.3488 | 0.7236 |

So the moves are correct on labelled unoriented trees and on those only: a tree prior has to
integrate to one over them, and the reference is the density there. A model that tells the two
children of a node apart needs its orientation in the state, with moves of its own; it is compared
with a tree prior through the prior's density on oriented trees, the reference over `2^(n-1)`
(`Spec/Oriented.lean`). With `--strict` the check fails when a frequency leaves its exact value,
when a stored tree is not visited, or when the stored forms become equally frequent.

### BEAST X

`BeastXSamplingCheck`, in `beastx-check/`, does the same with BEAST X's MCMC on the Yule prior
(`Gernhard08BirthDeathModel` with a birth rate alone), with `SubtreeSlideOperator` (weight 30),
narrow and wide `ExchangeOperator` (30 and 3), `WilsonBalding` (3), a `ScaleOperator` on the root
height (3) and a `UniformOperator` on the internal node heights (30), the weights BEAUti writes:

    mvn -q -f beastx-check/pom.xml compile exec:java -Dexec.mainClass=phylolean.BeastXSamplingCheck -Dexec.args="--strict"

With BEAST X 10.6.0, 20 million steps a run:

| Yule, taxa | Topologies | Largest difference of a topology's frequency from its exact value | Stored trees visited | Frequency of a stored tree over that of its topology, times `2^(n-1)` | The furthest from 1, in standard errors |
|---|---|---|---|---|---|
| 3 | 3 | 0.00057 | 12 of 12 | 0.81 to 1.19 | 62.5 |
| 4 | 15 | 0.00031 | 120 of 120 | 0.93 to 1.07 | 8.4 |
| 5 | 105 | 0.00028 | 1680 of 1680 | 0.85 to 1.15 | 4.4 |

The stored forms are nearer to equally frequent than in BEAST 3, and not equally: on three taxa
each stored tree with the cherry first has the frequency 0.099 and each with the cherry second
0.067, to 0.0003. On five taxa the 1680 stored trees have shares within 0.85 to 1.15, which 20
million steps do not tell from equal; the check holds BEAST X to unequal frequencies (a share more
than six standard errors from equal) on three and four taxa, and to the exact frequencies of the
topologies and every stored tree visited on all three.

### RevBayes

`revbayes-check/SamplingCheck.java`, a single Java source file, writes a Rev script for the Yule
prior given the root age (`dnBDP` with `mu = 0`), with `mvNarrow` (weight 15), `mvNNI` (15),
`mvFNPR` (3), `mvNodeTimeSlideUniform` (30) and `mvSubtreeScale` (3), one move an iteration, runs
`rb` on it and counts the stored trees that `mnFile` writes, children in their stored order:

    java revbayes-check/SamplingCheck.java ~/revbayes/rb --strict

With RevBayes at `3969edb45`, 5 million steps a run:

| Yule, taxa | Topologies | Largest difference of a topology's frequency from its exact value | Stored trees visited | Frequency of a stored tree over that of its topology, times `2^(n-1)` | The furthest from 1, in standard errors |
|---|---|---|---|---|---|
| 3 | 3 | 0.00038 | 12 of 12 | 0.16 to 1.84 | 457.8 |
| 4 | 15 | 0.00065 | 120 of 120 | 0.07 to 2.70 | 241.6 |
| 5 | 105 | 0.00059 | 1680 of 1680 | 0.01 to 4.02 | 175.8 |

As in BEAST 3 the cherry of a tree on three taxa is the first child of the root about nine times in
ten, and on five taxa the least frequent stored form of a topology has less than a hundredth of an
equal share. Given the root age the topologies have the same exact frequencies as without.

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
| `Coalescent(populationSize, taxa)`, taxa at the present or dated | `CoalescentLikelihood` with `ConstantPopulationModel` | the reference |
| `Coalescent(exponentialPopulationFunction(populationSize, growthRate), taxa)`, `growthRate ≥ 0` | `ExponentialGrowthModel` | the reference |
| the same, `growthRate < 0` | `ExponentialGrowthModel` | **differs**, as in BEAST 3: the reference plus `log Z` |
| Expansion: the same with `ancestralPopulationSize` below `populationSize` | `ExpansionModel` | the reference |
| `Coalescent(logisticPopulationFunction(…), taxa)`, every growth rate | `LogisticGrowthModel` | the reference |
| exponential plateau: `Coalescent(expansionPopulationFunction(populationSize, growthRate, transitionAge), taxa)` | `ExponentialConstantModel` | **differs**: `dr.evolution.coalescent.ExpConstant` extends `ExponentialGrowth` and inherits its `getIntegral`, `(e^{r b} - e^{r a}) / (r N0)`, so on the plateau the integral of `1/N` is that of the exponential. It is the reference only on trees with fewer than two lineages during the plateau; the difference is 0.21 on 3 taxa at the present and 16.7 on 100 (beast-dev/beast-mcmc#1323, reported on 10.5.0 and still present in 10.6.0) |
| `SkylineCoalescent(populationSizes, groupSizes, taxa)` | `BayesianSkylineLikelihood`, stepwise | the reference; on a tree of two taxa at the present it throws an `ArrayIndexOutOfBoundsException` and gives no value, which the check records (`THROWS`) and holds it to |
| `SkylineCoalescent(populationSizes, changeTimes, taxa)`, taxa at the present or dated | `PiecewisePopulationModel` | the reference, except on a tree with a coalescence exactly at a change time, where BEAST X takes the size on the younger side and the reference the size on the older side (a convention on a set of probability 0) |
| `Yule(birthRate, taxa)` | `Gernhard08BirthDeathModel` as the `yuleModel` element builds it (`UNSCALED`) | differs by a constant: the reference plus `log (n-1)! - (n-1) log 2` |
| `BirthDeath(…, taxa)`, `deathRate < birthRate` | `Gernhard08BirthDeathModel`, `UNSCALED` (the default of the XML element `Gernhard08BirthDeathModel`) | differs by a constant: the reference plus `log (n-1)! - (n-1) log 2` |
| `BirthDeath(…, rootAge)`, complete sampling | `Gernhard08BirthDeathModel`, `conditionalOnRoot`, `UNSCALED` | differs by a constant: the reference plus `log (n! (n-1)) - (n-1) log 2` |
| `Yule` and `BirthDeath`, with `taxa` or `rootAge` | `Gernhard08BirthDeathModel`, `LABELED` | the reference |
| fossilized birth-death given the taxa and their ages, given the origin | `EpisodicBirthDeathSamplingModel` at treatment probability `0`, with and without conditioning on a sample | **differs**: BEAST X's gives no density of a sampled ancestor; on the trees with none it is the density of the tree and the sampling ages jointly |
| the tree and the taxa jointly, given the origin and a sample: the fossilized birth-death prior times the law of the taxa | `EpisodicBirthDeathSamplingModel` at treatment probability `0`, conditioned on a sample | **differs**: on the 18 trees with no sampled ancestor it is the reference plus `log n! - (n-1) log 2`, and on the 26 with one it gives no density of the ancestor |
| the tree and its number of tips jointly, given the origin and a sampled tip: the birth-death prior given the origin and the number of taxa times the law of that number | `EpisodicBirthDeathSamplingModel` with no sampling through time, conditioned on a sample | differs by a constant on the 54 cases whose rates differ: the reference plus `log n! - (n-1) log 2`, the density of the oriented tree without the `1/n!` of the labellings, as on the fossilized trees with no sampled ancestor; **differs** on the 12 at `deathRate = birthRate`, where it gives `NaN` |
| the number of taxa and their ages: the Poisson taxa law with the preferential-sampling intensity `e^{β₀} N(t)^{β₁}` on a skyline, at the window set to the span of the taxa | `BNPRSamplingLikelihood` | the reference times `n!`, on 27 cases; on the four with a tip at a change time it takes the size on the younger side, the reference the older. The window is read off the taxa, so the value is the density of no generative law of the taxa (above); it takes no window, and is not compared on a window that ends after the oldest taxon |

So BEAST X and BEAST 3 have the same constants: total mass `1` over labelled unoriented trees
for the coalescent priors and for `LABELED`, `(n-1)! / 2^(n-1)` for Yule and birth-death at their defaults.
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
the fossilized birth-death prior given the root age or with the origin integrated out
(`EpisodicBirthDeathSamplingModel` is given an origin).

**`EpisodicBirthDeathSamplingModel` gives no density of a sampled ancestor.** The class (through
`EfficientBirthDeathLikelihood`) describes itself as "a birth-death model with serial sampling
through time and sampled ancestors" and cites Gavryushkina et al. 2014, and at treatment
probability `0` that model is the fossilized birth-death process. Its implementation has every
sample a tip. On a tree with a branch of length zero it returns the value of the tree with a short
branch there, to `1e-3` in the log, where the density of a sampled ancestor is lower by the log of
the birth rate times the probability of no sampled descendant. Under the fossilized birth-death
distribution the trees with sampled ancestors have positive probability, so a density that is wrong
on all of them is not the density of that distribution: the family differs. It is compared on every
case given the origin, the trees with sampled ancestors included. On the trees with none its value
is the density of the tree and the sampling ages jointly, as BEAST 3's is.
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
| `Coalescent(populationSize, taxa)`, taxa at the present or dated | `dnCoalescent` | the reference |
| `Coalescent(exponentialPopulationFunction(populationSize, growthRate), taxa)`, `growthRate ≥ 0` | `dnCoalescentDemography` with `dfExponential` | the reference |
| the same, `growthRate < 0` | the same | **differs**, as in BEAST: the reference plus `log Z` |
| exponential plateau: `Coalescent(expansionPopulationFunction(populationSize, growthRate, transitionAge), taxa)` | `dnCoalescentDemography` with `dfConstant` then `dfExponential` | the reference |
| `SkylineCoalescent(populationSizes, groupSizes, taxa)` | `dnCoalescentSkyline`, `method="events"` | the reference |
| `SkylineCoalescent(populationSizes, changeTimes, taxa)`, taxa at the present or dated | `dnCoalescentSkyline`, `method="specified"` | the reference, except on a tree with a coalescence exactly at a change time, where RevBayes, like BEAST X, takes the size on the younger side |
| `BirthDeath(…, rootAge)`, `deathRate` below or above `birthRate`, any sampling probability | `dnBDP(rootAge)`, `condition="nTaxa"` | the reference |
| the same | `dnBDP(rootAge)`, `condition="survival"` | **differs**: the density given the root age and sampled descendants on both sides of the root, not given the number of taxa |
| the same | `dnBDP(rootAge)`, `condition="time"` (the default) | **differs**: the density given the root age alone |
| fossilized birth-death given the taxa and their ages, given the origin or the root age | `dnFBDP(originAge)` or `dnFBDP(rootAge)`, `condition="time"` | **differs**: the density of the tree and the sampling ages jointly |
| the same | `dnFBDP`, `condition="sampling"` | **differs**: the same, given a sample (on each side of the root, with `rootAge`) |
| the same | `dnFBDP`, `condition="survival"` | **differs**: the same, given a sample at the present; it divides by the probability of one over `rho` (revbayes/revbayes#1190) |
| the tree and the taxa jointly, given the origin and a sample, or the root age and a sample on each side of the root: the fossilized birth-death prior times the law of the taxa | `dnFBDP(originAge)` or `dnFBDP(rootAge)`, `condition="sampling"` | the reference |
| the tree and its number of tips jointly, given the origin and a sampled tip: the birth-death prior given the origin and the number of taxa times the law of that number | `dnFBDP(originAge)` with `psi = 0`, `condition="sampling"` (`dnBDP` takes a root age and no origin) | the reference on the 54 cases whose rates differ; no value on the 12 at `mu = lambda`, where it prints `nan` |
| the tree and its number of tips jointly, given the root age and a sampled tip on each side of the root: the birth-death prior given the root age and the number of taxa times the law of that number | `dnBDP(rootAge)`, `condition="survival"` | the reference on the 54 cases whose rates differ; no value on the 12 at `mu = lambda`, where it refuses the tree |
| the same | `dnFBDP(rootAge)` with `psi = 0`, `condition="sampling"` | the reference on the 54 cases whose rates differ; no value on the 12 at `mu = lambda`, where it prints `nan` |

RevBayes is the reference in every family in which it computes the law: its densities are on
labelled unoriented trees, `dnBDP` with `condition="nTaxa"` included. With `condition="time"`, the
default, or `"survival"`, `dnBDP` is the density of the tree and of its number of taxa, another law
than the one given the number of taxa, and differs by an amount that depends on the rates and the
root age.

`dnFBDP` is a density of the tree and the sampling ages jointly, where the reference is the law of
the tree given the ages, and differs under each of its conditions. Against the density of the tree and
the taxa jointly, the tree prior times the law of the taxa given a sample (`logDensity +
logTaxaDensity` of the case), `dnFBDP` with `condition="sampling"` is the reference on every case,
44 given the origin and 36 given the root age: it has the taxa labelled, where BEAST 3's
`SABirthDeathModel` is `n!` times that. With `condition="survival"` it
divides by `pSurvival(age, 0) = (1 - E(age)) / (1 - E(0))`, and `1 - E(0)` is `rho`: the probability
of a sample at the present, divided by `rho`, so that density integrates to `rho` with `originAge`
and `rho^2` with `rootAge`, and a sampler that moves `rho` is affected.

Two cases give no value: RevBayes stops with an error.

- `dnBDP` with `mu = lambda` stops with "Unexpected number of taxa … in tree simulation": the tree
  drawn to initialise the node cannot be simulated (revbayes/revbayes#1188). On two taxa the tree is
  drawn and the density printed is `nan`, which the check counts as no value.
- `dnCoalescentDemography` with a single demographic function and dated taxa stops with "Vector index
  out of range: 0 of 0". The same size given as two pieces with a change point is evaluated, and
  agrees (revbayes/revbayes#1189).

Not compared: `Yule` and `BirthDeath` without a root age (`dnBDP` is given a root age or an origin),
Expansion and the logistic function (RevBayes has constant, exponential and linear demographic
functions), the exponential plateau with an ancestral size, and the fossilized birth-death prior
with the origin integrated out (`dnFBDP` is given an origin or a root age). `dfExponential` is defined between
its two ages only, so the exponential is given up to age 100. `x ~ dn…` draws a tree before the reference tree is clamped. At a negative growth rate that draw completes with
probability `Z` only, about `e^-8` on 100 taxa: there the tree is drawn at a constant size, and the
sizes are set to those of the case once the reference tree is clamped. Each state holds at every
size of the suite, 3 to 100 taxa.

The build makes the binary by `revbayes-check/install-revbayes.sh path/to/rb`, from source at the
commit pinned in the script, and keeps it between builds. The release 1.4.2 is not used: it gives
`log n!` by a truncated series, so that the six families of `dnBDP` and `dnFBDP` that are the
reference with the development build are off it by a constant in `n`, `3.0e-6` at three taxa,
`7.4e-7` at four, `2.5e-7` at five, `7.9e-9` at ten, `3.3e-11` at thirty and none at a hundred
(about `1/(1260 n⁵)`); its other 28 families have the states of the development build.

## Rates constant within epochs

The birth-death and the fossilized birth-death priors with rates constant within epochs are compared
on the 211 cases given the origin or the root age: 85 and 66 fossilized, on 3 to 100 taxa, and 30 and
30 with the taxa all at the present and no sampling through time, on 2 to 8. An engine that gives the
density of the tree and the taxa jointly is compared with the prior times the law of the taxa,
`logDensity + logTaxaDensity` of the case, as at constant rates, and its value is compared as it is.

**The law of the taxa with rates by epoch is proved**, for the fossilized process in
`BirthDeath/Forward/EpochTaxaLaw` (`epochFbdTaxaOriginLaw`, `epochFbdTaxaRootLaw`) and with the taxa
all at the present in `BirthDeath/Forward/EpochBDTaxaLaw` (`epochBdTaxaOriginLaw`,
`epochBdTaxaRootAgeLaw`): given the origin and a sample, or the root age and a sample on each side of
the root, it is a probability measure, and the law of the tree and the taxa jointly is it composed with
the prior given the taxa and is a probability measure too (`lintegral_epochFbdSampleOriginLaw`,
`isProbabilityMeasure_epochFbdSampleOriginLaw`, …). The taxa are labelled uniformly at random.

Against the prior times the law of the taxa, given a sample:

| Engine | Cases | Result |
|---|---|---|
| RevBayes `dnFBDP` with a `timeline`, `condition="sampling"` | fossilized, origin 85, root age 66 | the reference |
| RevBayes `dnFBDP` at `psi = 0` with a `timeline`, `condition="sampling"` | taxa at the present, origin 24, root age 24 | the reference; no value on the 6 and 6 with `mu = lambda` in an epoch |
| RevBayes `dnEpisodicBirthDeath`, `condition="survival"` | taxa at the present, root age 24 | the reference; no value on the 6 with `mu = lambda` in an epoch |
| BEAST 3, BDMM-Prime, analytical solution | fossilized, origin 83, root age 64 | the reference; **differs** on the 2 and 2 with a sampled ancestor at a change time, where it leaves out a factor (tgvaughan/BDMM-Prime#28) |
| the same | taxa at the present, origin 24, root age 24 | the reference; no value on the 6 and 6 with `deathRate = birthRate` in an epoch |
| BEAST 3, BDMM-Prime, numerical solution | fossilized, at most 10 taxa, origin 61, root age 50; taxa at the present, 30 and 30 | the reference, to `1e-6` |
| the same | fossilized, 30 and 100 taxa, origin 24, root age 16 | **differs** by up to `5.2e-6`, an error of integration that grows with the number of taxa, the input `relTolerance` not being used along the branches (tgvaughan/BDMM-Prime#29) |
| BEAST 3, BDSKY | fossilized, origin 76, root age 46 | differs by a constant: BEAST is the reference plus `log n!` |
| the same | taxa at the present, origin 16, root age 18 | differs by a constant: BEAST is the reference plus `log n! - (n-1) log 2`; no value on the 6 and 6 with `deathRate = birthRate` in an epoch |
| the same | a change time above the origin or the root age, 7 and 18 fossilized, 6 and 6 at the present; a sampled ancestor at a change time, 2 and 2; a branching at a change time, 2 | **differs** by a factor that depends on the rates (BEAST2-Dev/bdsky#36, #37, #38) |
| BEAST X `EpisodicBirthDeathSamplingModel`, conditioned on a sample | taxa at the present, origin 24 | differs by a constant: BEAST X is the reference plus `log n! - (n-1) log 2`; no value on the 6 with `deathRate = birthRate` in an epoch |
| the same | fossilized, origin 85 | **differs**: it gives no density of a sampled ancestor, as at constant rates; on the trees with none, and no change time between the root and the origin or at a node, it is the reference plus `log n! - (n-1) log 2`. With a change time between the root and the origin, 14 cases, it conditions on a sample with a wrong probability (beast-dev/beast-mcmc#1332) |

The reference and the constant families without another tolerance are within `1e-12` of the reference, or of it
plus the constant, at every size. Against the prior alone, `dnEpisodicBirthDeath` with
`condition="nTaxa"` is the reference on the same 24 cases given the root age. BEAST X has no density
given the root age, and no engine is given the cases with the origin integrated out.

**Under another condition the law of the taxa is not proved**, and an engine differs from the
reference it is compared with:

- not conditioned on a sample, BDMM-Prime and BDSKY with `conditionOnSurvival=false` and
  `EpisodicBirthDeathSamplingModel` are compared with the prior times the law of the taxa given a
  sample, and differ from it by `log (1 - p₀(T))`, `p₀(T)` the probability of no sample from the origin,
  besides the constants of the table and its factors at a sampled ancestor or a change time;
- `dnFBDP` with `condition="time"` or `"survival"` and `dnEpisodicBirthDeath` with `condition="time"`
  are compared with the prior alone, as `dnFBDP` and `dnBDP` are at constant rates. With
  `mu = lambda` in an epoch `dnFBDP` with `condition="survival"` has no value, the sampling rate
  positive or not (revbayes/revbayes#1192).

The `flow` engine of BDMM-Prime, which the check does not use and `engine="auto"` chooses only with
several types, is off with a change time above the origin (tgvaughan/BDMM-Prime#30).

These amounts, and the factors at a change time and at a sampled ancestor in the table, are computed in
the checks from the functions of the process by epoch and are not values of the suite; the checks
hold every case to them. With the taxa all at the present a sample is a sample at the present, and
`dnFBDP` with `condition="survival"` is the prior times the law of the number of taxa, times `rho`
given the origin and `rho^2` given the root age (revbayes/revbayes#1190). Each check holds the density
of the taxa given a sample that its own functions give to `logTaxaDensity`, to `1e-9`, on every case by
epoch on which it evaluates the engine, and fails otherwise.



## Diversified sampling

The birth-death prior under diversified sampling (`bdDivPrior`, `bdDivRootPrior`, `bdDivTaxaPrior`,
`BirthDeath/Diversified`; Höhna et al. 2011) is the law of the tree of `n` taxa that are one from
each of the clades of the `n - 1` oldest branchings of the tree of all `m` extant species: the image
of the prior with every species sampled on `m` taxa, and a probability measure on the labelled
unoriented trees of the `n`. Its 126 cases given the root age, with `m` from `n` to `10 n`, are
given to RevBayes' `dnBDP` with `samplingStrategy="diversified"` and `rho = n / m`, which takes
`m = round(n / rho)`:

| `condition` | Cases | Result |
|---|---|---|
| `nTaxa` | `m = n`, 18 | the reference |
| `nTaxa` | `m > n`, 72 | **differs**: the reference less the log of the probability of `n` taxa given the root age under independent sampling with probability `n / m` |
| `time` | 90 | **differs**: the reference plus the log of the probability of `n` taxa with every species sampled, less `log C(m-2, n-2)` |
| `survival` | 90 | **differs**: as `time`, less the log of the probability of survival under independent sampling with probability `n / m` |
| each | `mu = lambda`, 18 | no value |
| each | `mu` near `lambda`, 18 | the same amounts, with a loss of digits held below a bound |

With two taxa and the root age given the tree is the root age and the density given the number of
taxa is 1, and `dnBDP` with `condition="nTaxa"` gives `-0.400` at `rho = 0.5`: its terms for the
condition are those of independent sampling with probability `rho`, where under diversified
sampling every species is in the tree of the `m`. The amounts are computed in the check and are not
values of the suite. The cases given the origin and with neither are given to no engine.

## The engines through PhyloSpec against the reference densities

The checks above construct the classes of an engine by hand, so the step from a PhyloSpec
distribution to the inputs of an engine is this project's and not PhyloSpec's. `phylospec-check`
gives an engine each case as a PhyloSpec script, so that the classes and their inputs are
PhyloSpec's choice: BEAST 3 through PhyloSpec's BEAST 3 integration and its integration of PopFunc,
and BEAST X through its BEAST X integration. A script states the taxa and the prior of a sampled
tree:

    Tree source = fromNewick("((A:1.0,B:1.0):0.5,C:1.5);")
    Taxa taxa = taxa(tree=source)
    Tree tree ~ Yule(birthRate=2.0, taxa=taxa)

The script is tiled into the objects of the engine, the sampled tree is set to the tree of the case,
and the density PhyloSpec attached to the tree is compared with the reference as the engine returns
it. PhyloSpec is not on Maven Central: its integrations are built from source at the commit pinned
in `phylospec-check/pom.xml`, without their tests (a test of the PopFunc integration does not
compile at that commit), the BEAST 3 ones against PopFunc at the commit pinned in
`beast-check/pom.xml`, the BEAST X one against the `beast.jar` of the BEAST X release PhyloSpec
names:

    lake exe phylospec-ref > ref.json
    beast-check/install-popfunc.sh
    phylospec-check/install-phylospec.sh
    mvn -q -f phylospec-check/pom.xml compile exec:java -Dexec.args="$PWD/ref.json --strict"
    phylospec-check/install-phylospec.sh beastx
    mvn -q -f phylospec-check/pom.xml -Dengine=beastx compile exec:java -Dexec.args="$PWD/ref.json --strict"

The two engines have their own classpaths and build directories, and share
`PhyloSpecCheck`, which is of no engine. An engine is the version PhyloSpec builds with, BEAST 3
2.8.0-beta7 and BEAST X 10.5.0, where the check of BEAST X by hand runs 10.6.0;
`-Dbeast.version=…` and `-Dbeastx.version=…` run another. Both are run by every build with
`--strict`, and their reports (`--json`) are given to `scripts/render-site.py --through`: the site
has a page for each under [Engines](https://codephylo.github.io/phylolean/engines.html), as an
engine has, with a script of each family, the class PhyloSpec built and the message of a refusal,
and they have no column in the table by engine.

Every tree prior of PhyloSpec in the reference suite is given, 719 cases; a family is one prior,
with a restriction of its cases where the engine or its tiles treat them apart, and the taxa at one
age or dated. A family has no value when PhyloSpec refuses its script on every case, and the build
fails when a family leaves its recorded state, when a family has a value on some of its cases only,
or when a recorded family has no case. With PhyloSpec at `14063f6e`, BEAST 3 in 31 families:

| Family | Through PhyloSpec, BEAST 3 2.8.0-beta7 |
|---|---|
| `Yule(birthRate, taxa)`, 36 cases | reference × `(n-1)!/2^(n-1)` |
| `BirthDeath(…, taxa)`, `birthRate > deathRate > 0`, 24 cases | reference × `(n-1)!/2^(n-1)` |
| `BirthDeath(…, rootAge)`, `birthRate > deathRate > 0`, 24 cases | reference × `n! (n-1)/2^(n-1)` |
| `BirthDeath` at `deathRate = 0`, `deathRate = birthRate` and `deathRate > birthRate`, with and without a root age, 84 cases | no value: the tile requires `birthRate > deathRate > 0` |
| `Coalescent(populationSize, taxa)`, tips at one age and dated, 68 cases | the reference |
| `Coalescent(exponentialPopulationFunction)`, `growthRate ≥ 0`, 56 cases | the reference |
| `Coalescent(exponentialPopulationFunction)`, `growthRate < 0`, 45 cases | the reference plus `log Z`, held to it |
| the exponential from an ancestral size, 56 cases | the reference, through the PopFunc integration |
| the exponential plateau, with and without an ancestral size, 79 cases | the reference, through the PopFunc integration |
| `Coalescent(logisticPopulationFunction)`, 68 cases | no value: the PopFunc integration has a tile for PopFunc's own `logisticPopulationFunction` and none for the one of PhyloSpec's core library |
| `SkylineCoalescent(populationSizes, groupSizes)`, 43 cases | the reference |
| `SkylineCoalescent(populationSizes, changeTimes)`, 45 cases | the reference |
| the same with one size and no change time, 11 cases | no value: an empty vector of change times is refused by the type check |
| `FossilizedBirthDeath`, with a root age and with the origin integrated out, 80 cases | no value: the BEAST 3 integration has no tile |

Where PhyloSpec gives a value it is the value of the class constructed by hand. `Yule` and
`BirthDeath` are at the density with the default tree type, where `BirthDeathGernhard08Model` with
`type="labeled"` is the reference (CODEPhylo/phylospec#227); on a build of CompEvol/beast3#409, which
makes `labeled` the default, the tiles as they are give the reference. The 154 cases of
`phylolean.BirthDeathGivenOrigin`, `phylolean.FossilizedBirthDeathGivenOrigin` and
`phylolean.FossilizedBirthDeathGivenTaxa` are laws of the library with no name in PhyloSpec, and no
script states them.

The scripts that are refused are reported to PhyloSpec: the logistic function, `FossilizedBirthDeath`
and `BirthDeath` outside `birthRate > deathRate > 0` in CODEPhylo/phylospec#233, and the empty
vector of change times in CODEPhylo/phylospec#234. They are refused at PhyloSpec's main (`a7f1bf67`)
as at the pinned commit.

BEAST X in 39 families, the model built by `PhyloSpecRunner.buildState`, the first step of
PhyloSpec's `run` for BEAST X:

| Family | Through PhyloSpec, BEAST X 10.5.0 |
|---|---|
| `Yule(birthRate, taxa)`, 36 cases | reference × `(n-1)!/2^(n-1)`: the tile builds `BirthDeathGernhard08Model` as `UNSCALED` (CODEPhylo/phylospec#227) |
| `BirthDeath(…, taxa)`, `birthRate > deathRate > 0`, 24 cases | the reference: the tiles build it as `LABELED` |
| `BirthDeath(…, rootAge)`, `birthRate > deathRate > 0`, `samplingProbability = 1`, 12 cases | the reference |
| `BirthDeath(…, rootAge)` with `samplingProbability < 1`, 12 cases | no value: refused, as BEAST X refuses it |
| `BirthDeath` at `deathRate = 0`, `deathRate = birthRate` and `deathRate > birthRate`, 84 cases | no value: the tiles require `birthRate > deathRate > 0` |
| `Coalescent(populationSize, taxa)`, 68 cases | the reference |
| `Coalescent(exponentialPopulationFunction)`, `growthRate ≥ 0`, 56 cases | the reference |
| `Coalescent(exponentialPopulationFunction)`, `growthRate < 0`, 39 cases | the reference plus `log Z`, held to it |
| the same where the coalescent completes with probability below 0.001, 6 cases | no value: the starting tree is drawn from the coalescent, and the simulator gives up |
| the exponential from an ancestral size, 56 cases | no value: the tile refuses `ancestralPopulationSize` |
| `Coalescent(logisticPopulationFunction)`, 68 cases | the reference, with a population model of PhyloSpec's own |
| the exponential plateau, 79 cases | no value: no tile |
| `SkylineCoalescent(populationSizes, groupSizes)`, 41 cases | the reference |
| the same on two taxa at the present, 2 cases | no value: `BayesianSkylineLikelihood` throws as it is constructed |
| `SkylineCoalescent(populationSizes, changeTimes)`, 43 cases | the reference |
| the same with a coalescence at a change time, 2 cases | differs: BEAST X takes the size on the younger side |
| the same with one size and no change time, 11 cases | no value: refused by the type check |
| `FossilizedBirthDeath`, 80 cases | no value: the tile refuses it, the model of BEAST X being conditioned on an origin |

Where PhyloSpec gives a value it is again the value of the class constructed by hand, and the
logistic function, which BEAST X has as `LogisticGrowthModel`, is the reference with PhyloSpec's
`BeastXLogisticPopulationModel`. Dated taxa are listed with their ages
(`[taxon(name="A", age=0.0), …]`): `taxa(tree=source)` puts the taxa of a tree at age 0 in the
BEAST X integration (CODEPhylo/phylospec#235), so that the model would be one of taxa at the
present. Which cases fail at the starting tree is a matter of the seed, which the check fixes; they
are told apart by the probability that the coalescent completes. The refusals of the BEAST X
integration that the core library does not call for are reported in CODEPhylo/phylospec#236.

Not done: for BEAST 3 the model is built as PhyloSpec's tests build it and not by the code of its
`run` command (CODEPhylo/phylospec#226 proposes a command that prints these densities).

## Likelihoods against the reference

The likelihood of an alignment given a tree, PhyloSpec's `PhyloCTMC`, is compared apart from the
tree priors, on a page of its own under Engines,
[likelihoods by engine](https://codephylo.github.io/phylolean/likelihoods.html) (`scripts/render-site.py --likelihood`). The
reference is the log-likelihood of `lake exe phylospec-ref`, computed by `lik` with `hkyP` or
`f81P`, which is proved to be the likelihood of the library (`likelihood_hky_eq`,
`likelihood_f81_eq`). A likelihood is on no tree space and has no constant in the number of taxa: an
engine is the reference or it is not.

The cases are on trees of three, four and five taxa with an alignment of six sites, 24 in all, of
the rate matrices whose transition probabilities are proved in closed form:

| Rate matrix | Cases | Proved by |
|---|---|---|
| PhyloSpec's `jc69()` | one on each tree | `transition_normalize_hky` at `kappa = 1` and equal frequencies |
| PhyloSpec's `k80(kappa)` | `kappa` 2 and 0.5 | `transition_normalize_hky` at equal frequencies |
| PhyloSpec's `hky(kappa, baseFrequencies)` | `kappa` 2 at `(0.1, 0.2, 0.3, 0.4)`, 0.3 at `(0.4, 0.1, 0.2, 0.3)`, 8 at `(0.05, 0.6, 0.05, 0.3)` | `transition_normalize_hky`, from the Tamura-Nei transition probabilities `transition_tn93` |
| the equal-input (F81) matrix `mu (Pi - I)` | equal frequencies and `(0.1, 0.2, 0.3, 0.4)` | `transition_f81` |

The first three are scaled to one expected substitution per unit of time, as each engine scales a
rate matrix, and an engine is given its own model of that name where it has one. The equal-input
matrix is at any `mu`, so an engine is given the matrix and the rate `mu (1 - sum pi^2)`. The general
time-reversible matrix and the amino acid matrices have no closed form for their transition
probabilities, so they have no reference value and are not compared.

| Engine | Check | Likelihood | `jc69()` | `k80(kappa)` | `hky(kappa, baseFrequencies)` | F81 | Result |
|---|---|---|---|---|---|---|---|
| BEAST 3 | `beast-check`, `phylolean.LikelihoodCheck` | `TreeLikelihood`, its likelihood core in Java | `JukesCantor` | `HKY` with equal frequencies | `HKY` | `HKY` at `kappa = 1` | the reference, to `7e-15` |
| BEAST 3 | the same | the same in the BEAGLE library | the same | the same | the same | the same | the reference, to `1.1e-14` |
| BEAST X | `beastx-check`, `phylolean.BeastXLikelihoodCheck` | `TreeDataLikelihood`, in the BEAGLE library | `HKY` at `kappa = 1` with equal frequencies | `HKY` with equal frequencies | `HKY` | `HKY` at `kappa = 1` | the reference, to `2.8e-9` |
| RevBayes | `revbayes-check/LikelihoodCheck.java` | `dnPhyloCTMC` | `fnJC` | `fnK80` | `fnHKY` | `fnF81` | the reference, to `7e-15` |

BEAST 3, both ways, and RevBayes are held to `1e-9`. BEAST X is held to `1e-8`: on some rate
matrices the transition probabilities of its HKY are within `4e-11` of the closed form, where on the
others they are within `1e-16`, and the log-likelihood of the six sites is then within `2.8e-9` of
the reference. They are the matrices of equal frequencies, and of the cases here `kappa = 8` at
`(0.05, 0.6, 0.05, 0.3)`; on the other cases BEAST X agrees to `1e-14`. With `--strict` a check
fails when a family is outside its tolerance, when a case throws or has no value, when a family has
no case, and, in BEAST 3, when the BEAGLE library is not found.
