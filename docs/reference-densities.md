# Reference densities for engine tests

`lake exe phylospec-ref` (`PhyloSpecRef.lean`) prints, as JSON, reference log-densities on trees of
2 to 8, 10, 30 and 100 taxa (`PhyloCTMC` on 3, 4 and 5) for `Yule(birthRate, taxa)`, `Coalescent(populationSize, taxa)`,
`Coalescent(exponentialPopulationFunction(populationSize, growthRate), taxa)` at every growth rate
(at a negative rate the coalescent need not complete and the density is divided by the probability
`Z` that it does, which is enclosed and not given exactly: see below), Expansion (the same
with an `ancestralPopulationSize` at a growth rate `≥ 0`, exponential growth from an ancestral
size as in GENIE and BEAST X), `logisticPopulationFunction`, `expansionPopulationFunction`
(exponential growth, then a plateau) at a growth rate `≥ 0`,
`SkylineCoalescent(populationSizes, groupSizes, taxa)` (the classic skyline),
`SkylineCoalescent(populationSizes, changeTimes, taxa)`,
`BirthDeath(…, taxa)` (a case with death rate above birth rate included), the heights
below the root under `BirthDeath(…, rootAge)`, and `PhyloCTMC(tree, qMatrix)` with the equal-input
rate matrix and with PhyloSpec's `jc69()`, `k80(kappa)` and `hky(kappa, baseFrequencies)`, each with the binding (`binding`) and the theorem of `Exec/DensityCorrect.lean` that
makes it the log of the binding's density; the navigator shows them as worked examples. For the
tree priors each case has two numbers. `logDensity` is the reference log-density: the log of the
density on labelled unoriented trees, the space a tree prior is stated on, the space of the binding
and of the formula its theorem derives. `logDensityOriented` is the log-density of the same law on
labelled oriented trees, its orientation uniform, which is the density of `orientedBinding`
(`Spec/Oriented.lean`): the reference less `(n - 1) log 2`. The
coalescent cases include trees with serially sampled tips, the sampling ages read off the branch
lengths (`logCoalescentDated`, `coalescent_dated_dens_eq` in `Exec/DatedCorrect.lean`; the
population functions in `Exec/PopCorrect.lean`; the density
is proved positive on every such tree, `Coalescent/Support.lean`). A one-epoch skyline and
exponential growth at rate `0` give the values of `Coalescent` at that size. Rounding, the Newick reader and
the parsing of sequences are not verified.

**The trees and the arguments.** 612 cases are on trees of two to eight taxa, written out in
`PhyloSpecRef.lean`: three, four and five taxa, two taxa, a ladder on six and a balanced tree on
eight, each with its tips at the present, the first four also with dated tips, and six taxa of which
three have the same age (`tied6`). Each family has there values of its arguments that are ordinary
and values near the boundaries of its domain or where a formula may lose accuracy: birth rates and
population sizes of `0.01` and of `50` or `100`, a death rate of `0.999` times the birth rate, equal
to it and fifteen times it, a sampling probability of `0.01`, growth rates of `±0.0001`, `6`, `8` and
`-3`, sizes in a skyline that differ by a factor of thousands, a change time above the root, and for
the fossilized birth-death laws rates with `lambda = mu + psi`, a small `psi`, and `mu > lambda`.
201 are on trees of 10, 30 and 100 taxa, two trees at each size for the laws without fossils, for
each family of tree priors with one or two sets of parameters. The large trees are grown from the present back in time by a fixed rule (`grownTree`),
each choice a term of the sequence `x ↦ 48271 x mod (2³¹ - 1)`: with `k` lineages the next event is
about `1 / k` further back, and it is a sample or the joining of two lineages. Every height is a
multiple of `1/1024`, so the branch lengths are exact decimals whose sums are exact in floating
point: no two nodes, and no two fossils, are closer than `1/1024`, and every sample at the present
is at age `0`. `n10`, `n30`, `n100` have every tip at the present; `dated…` half of the tips sampled
later (`n…b` and `dated…b` are second trees, from other seeds, the latter with two thirds sampled later); `fossil…` three in ten taxa fossil tips; `sa…` four in ten taxa fossils, tips and sampled
ancestors; `saRoot…` the same with the root a sampled ancestor. The cases are computed by programs proved over the real
numbers; what is not proved is their rounding in floating point and the reading of the trees, and
for these the cross-check is the engines, which read the same trees and compute the same cases in
their own arithmetic ([engines.md](engines.md)). `BirthDeath` at a death rate above the birth rate is computed
with a root age by RevBayes, and with and without one by sampled-ancestors built from its pull
request, whose model takes the two rates as they are; at a death rate equal to the birth rate no
engine computes it; at a negative growth rate the engines compute the density without its
normaliser `Z`; and the normalisers of the fossilized birth-death laws are computed by
sampled-ancestors built from its pull request only. `scripts/check-phylospec-display.py` evaluates the formula
displayed for each binding, as it is written, on the same cases; on 25 of them (a population size of
`0.01` on eight taxa, growth rates of `-0.0001`, `6` and `8`) the formula has a term outside the range
of floating point, and the script lists those as not evaluated.

**Exponential growth at a negative rate.** The population was ever larger back in time, the coalescent
completes with a probability `Z < 1`, and the density is divided by it. The program
(`logExponentialCoalescentNegS`, `Exec/CompletionStable.lean`) carries the law of the number of
lineages forward by uniformisation, an infinite series of nonnegative terms, and adds up a bound on
all that it leaves out.

- **Proved: an enclosure**, where the other programs have an equality. Over the real numbers the
  program returns `(l, e)` with `e^l ≤ Z ≤ e^l + e^e`, for any number of tips at any ages
  (`completionBounds_encloses`, `logCompletionNeg_encloses` in `Exec/CompletionStableCorrect.lean`),
  so the log-density of the binding is in `[v - e^{e - l}, v]`, `v` the value printed
  (`exponentialCoalescent_dens_mem_of_neg`). The command prints `l` and `e - l`; the program lowers
  what it leaves out until `e^{e - l} < 1e-15`. That it gets there is not proved: the gap printed
  is the guarantee.
- **Trees of any size**: nothing cancels or underflows. Rounding is not verified: against exact
  arithmetic `log Z` agrees to `2e-13` with up to 1000 tips at the present and up to 60 tips at up to
  19 later ages, for `log Z` from `-0.3` to `-390`. `Z` takes 0.2 to 0.4 seconds with 1000 tips at the
  present and 3 to 12 with 10000; with dated tips, up to 4 seconds with 1000.
- `Exec/Completion.lean` has `Z` exactly over the real numbers, from a closed form with coefficients
  of alternating sign (`exponentialCoalescent_dens_eq_of_neg`); over floating point its relative
  error is about `1e-14 / Z`. The two agree to `3e-15` on the trees of three to five taxa.
- A case at a negative growth rate has `logNormaliser`, the log of `Z` from the first of these
  programs, so that `logDensity + logNormaliser` is the log of the density that is not divided by
  `Z`: what BEAST 3, BEAST X and RevBayes give there, and the engine checks hold them to it.

**Fossilized birth-death.** The suite has sampled-ancestor trees, a sampled ancestor written as a
leaf on a branch of length zero, with the fossilized birth-death prior given the taxa and their
sampling ages, without removal: the law a sampler targets when the dated taxa are fixed and it
moves the topology, the branching times and which fossils are sampled ancestors. It comes in three
forms: given the origin (`saPrior`), given the root age (`saRootPrior`, the kernel `fbdGivenAges`),
and with the origin integrated out (`fbdAgesLaw`, the binding `fbdGivenAgesTaxa`). The last two are
PhyloSpec's `FossilizedBirthDeath`, with and without `rootAge`; PhyloSpec has no argument for the
origin, and the first has the `distribution` `phylolean.FossilizedBirthDeathGivenOrigin`. Each case also has
`logNormaliser`, the log of the mass of the labelled unoriented trees with those ages, so that
`logDensity + logNormaliser` is the log of the product of the tree's factors, of which an engine's
density of the tree and the ages jointly is made. A case given the origin or the root age has
`logTaxaDensity` too: the log-density of the taxa of the tree, their number and their ages, under
the law of the taxa given a sample, or given the root age and a sample on each side of the root
(`fbdTaxaOriginLaw`, `fbdTaxaRootLaw`; `taxaBinding` and `taxaTheorem` name the law and the theorem
for the value). The taxa are labelled uniformly at random, and the value is
`log (2^(n-1)/n!) + logNormaliser - log (1 - p₀(T))`, or with `2 log g(R) - 2 log (1 - p₀(R))`
given the root age. `logDensity + logTaxaDensity` is the log-density of the tree and the taxa
jointly, the law of the process given a sample, which is the law of the taxa composed with the law
of the tree given the taxa and their ages (`lintegral_fbdSampleOriginLaw`,
`lintegral_fbdSampleRootLaw`): the reference for an engine's density of the tree and the ages
jointly.

The birth-death prior given the origin and the number of taxa (`bdPrior`, the binding
`birthDeathOrigin`) is not a PhyloSpec distribution, whose `BirthDeath` is given the taxa alone or
the root age: its 84 cases have the `distribution` `phylolean.BirthDeathGivenOrigin`, the origin
`1.5` times the height of the tree, and `logBDOriginS` is proved to be its log-density
(`birthDeathOriginS_dens_eq`). Each has `logTaxaDensity`, the log of the probability of the number
of taxa of the tree given the origin and a sampled tip, `log (W'(T) W(T)^(n-1) / b / (1 - p₀(T)))`
with Kendall's `p₀`, from `logBDTaxaOriginS`, proved to be the mass of `bdTaxaOriginLaw` there
(`bdTaxaOriginS_eq`, `bdTaxaOriginLaw_singleton`). `logDensity + logTaxaDensity` is the log-density
of the tree and its number of tips jointly, given the origin and a sampled tip
(`lintegral_bdSampleOriginLaw`): the reference for an engine's birth-death density given the origin
and survival.

The programs with `S` in their names are written so as to keep their digits for every birth and
death rate, a death rate near the birth rate included, where `(exp((b - d) t) - 1) / (b - d)` of the
programs without it loses them (`Exec/BDStable.lean`); the suite has cases with such rates.

The 84 cases of `BirthDeath` with a root age have `logTaxaDensity` too: the log of the probability
of the number of taxa of the tree given the root age and a sampled tip on each side of the root,
`log ((n - 1) (W'(R)/b)² W(R)^(n-2) / (1 - p₀(R))²)`, from `logBDTaxaRootS`, proved to be the mass
of `bdTaxaRootAgeLaw` there (`bdTaxaRootS_eq`, `bdTaxaRootAgeLaw_singleton`). `logDensity +
logTaxaDensity` is the log-density of the tree and its number of tips jointly given that event
(`lintegral_bdSampleRootAgeLaw`): the reference for an engine's birth-death density given the root
age and survival.

The cases with rates constant within epochs have `logTaxaDensity` likewise when they are given the
origin or the root age: the 85 of `phylolean.FossilizedBirthDeathEpochsGivenOrigin` and the 66 of
`phylolean.FossilizedBirthDeathEpochsGivenRootAge`, the log-density of the number of taxa and their
ages (`epochFbdTaxaOriginLaw`, `epochFbdTaxaRootLaw`), and the 30 each of
`phylolean.BirthDeathEpochsGivenOrigin` and `phylolean.BirthDeathEpochsGivenRootAge`, the log of the
probability of the number of taxa (`epochBdTaxaOriginLaw`, `epochBdTaxaRootAgeLaw`). The programs are
those of `Exec/EpochTaxaLaw.lean`, proved to be the densities of these laws
(`Exec/EpochTaxaLawCorrect.lean`). The laws are proved to be probability measures, and the joint
density of the tree and the taxa, `logDensity + logTaxaDensity`, to have integral 1 over the taxa and
the labelled unoriented trees (`isProbabilityMeasure_epochFbdSampleOriginLaw`, …). The proof is from
the density and not from a process with rates by epoch, which the library does not construct; with the
same rates in every epoch the laws are those of the process with constant rates.

The birth-death prior under diversified sampling (Höhna et al. 2011) has `extantSpecies` species at
the present, `m`, of which the `n` taxa are one from each of the clades that the `n - 1` oldest
branchings cut. It is not in PhyloSpec: its 378 cases have the `distribution`
`phylolean.BirthDeathDiversified`, given `m` and the taxa alone (`bdDivTaxaPrior`),
`phylolean.BirthDeathDiversifiedGivenRootAge` (`bdDivRootPrior`) and
`phylolean.BirthDeathDiversifiedGivenOrigin` (`bdDivPrior`), the origin `1.5` times the height of the
tree, 126 each: on nine trees with every tip at the present, of two to eight, 10, 30 and 100 taxa,
with `m` equal to `n`, `n + 1`, `2n` and `10n`, and with no death, a death rate below the birth rate,
near it, equal to it and above it. `m` is an argument, and not a sampling fraction read off the data.
Given the origin `T`, with `W = 1 - 1/F` for every species sampled and `x₀` the lowest node height, the
density is `(m-1)! 2^(n-1) / ((m-n)! n! (n-1)!) ∏_j W'(x_j)/W(T) (W(x₀)/W(T))^(m-n)`. The programs
(`Exec/Diversified.lean`) are proved to be the log-densities (`bdDivTaxaDens_eq`, `bdDivRootDens_eq`,
`bdDivDens_eq`), and the laws to be those of the sampled tree, so probability measures
(`BirthDeath/Diversified.lean`). With `m = n` they are the birth-death priors at sampling probability
`1`. Rounding is not verified: against 50-digit arithmetic the values agree to `1e-12`.

The arrivals taxa law (`arrivalsTaxaLaw`) is a law of the ages of the taxa and not of the tree: the
youngest taxon at its age, the others the first arrivals after it of a Poisson process running
back in time, the taxa labelled uniformly at random. Its 67 cases have the `distribution`
`phylolean.PreferentialArrivalsTaxa`, with the intensity `e^{beta0} N(t)^{beta1}`, `N` the skyline
of `populationSizes` and `changeTimes`, and the ages of the tips of the tree as `taxa`. `logDensity`
is `-log n! + ∑ log s(tᵢ) over the taxa but the youngest - ∫ s from the youngest age to the oldest`,
from `logPreferentialArrivals`, proved to be the density of the law (`preferentialArrivals_eq`,
`lintegral_arrivalsLaw`). No engine claims this law, and none is compared with it.

The Poisson taxa law on a window (`poissonTaxaLaw`) is a law of the number of taxa and their ages:
a Poisson process of sampling ages on `[0, window]`, the taxa labelled uniformly at random. Its 62
cases have the `distribution` `phylolean.PreferentialPoissonTaxa`, on the trees with dated taxa,
with the same intensity and arguments and a `window`: the age of the oldest taxon, and one half
longer. `logDensity` is `-∫ s over the window - log n! + ∑ log s(tᵢ)` over all the taxa, from
`logPreferentialPoisson`, proved to be the density of the law (`preferentialPoisson_eq`,
`sampMass_rate`, `lintegral_poissonTaxaPart`). It is the reference for an engine's likelihood of
the sampling times under a coalescent. The engines take no window: they are compared on the cases
whose window ends at the oldest taxon, where the reference is the formula at a window read off the
taxa and not the density of a generative law, and on the longer window they are not compared.

The Poisson taxa law given a taxon at the origin (`poissonOriginLaw`) has the youngest taxon at the
age `0` and the others a Poisson process on `[0, window]`: a generative law with the youngest
taxon at `0` and the population size needed on the window only. Its cases have the `distribution`
`phylolean.PreferentialPoissonOriginTaxa` and the same arguments: on the trees with dated taxa at
the window that ends at the oldest taxon and at one half longer, and on the trees with every taxon
at the present at the window `1`. `logDensity` is that of the Poisson taxa law without the
intensity at the youngest taxon, from `logPreferentialPoissonOrigin`, proved to be the density of
the law (`preferentialPoissonOrigin_eq`, `lintegral_poissonOriginPart`). At the window that ends at
the oldest taxon it is the density of the arrivals taxa law
(`logPoissonOriginTaxa_eq_logArrivalsTaxa`). No engine claims this law, and none is compared with
it.

- **Proved, all three**: over the real numbers the program's value is the density of the law with
  respect to its reference measure on labelled unoriented sampled-ancestor trees, at the tree the
  Newick string stands for (`fbdOriginAgesS_eq`, `fbdRootAgesS_eq`, `fbdAgesS_eq`, `fbdGivenAgesTaxa_dens_eq` in
  `Exec/FBDStableTreeCorrect.lean`), for positive rates, `0 < ρ ≤ 1`, distinct node heights,
  distinct fossil ages and a sample at the present. At tied fossil ages, of probability 0 under the
  process, the programs give the limit from distinct ages, which keeps the trees with two sampled
  ancestors of one age; the library's law there gives them no mass, and no theorem covers a tie. Given the origin and with the origin
  integrated out the reference measure is `saRef d`. Given the root age `R` the law has the root
  at `R` and no density against `saRef d`: its reference measure is `saRootRef d R`, the trees
  with the root at `R` and Lebesgue measure on the heights below it
  (`saRootMeasure_eq_withDensity`, `saRootPrior_eq_withDensity` in
  `BirthDeath/SampledAncestorsRootRef.lean`). The normaliser is a value of a polynomial of the
  ages built by a recursion, and the program's value is the mass (`fbdOriginNorm_eq`,
  `fbdRootNorm_eq`, `fbdAgesNorm_eq` in `Exec/FBDCorrect.lean`); the product of the tree's factors
  is the library's density at the tree (`saDens_eq`, `saRootTreeDens_eq`, `fbdAgesDens_eq` in
  `Exec/FBDTreeCorrect.lean`).
- **Trees of any size**: the polynomial is expanded about the point where its value is wanted and
  kept by the logs of its coefficients, all positive, so nothing cancels or overflows
  (`Exec/FBDStable.lean`); over the real numbers these programs have the values of those of
  `Exec/FBD.lean`, which keep the coefficients about `0` and lose every digit beyond about twenty
  taxa (`Exec/FBDStableCorrect.lean`). Rounding is not verified: against the same recursion in
  60-digit arithmetic the programs agree to `1e-10` on trees of up to 2000 taxa, in two seconds.
- **Checked numerically, all three**: `scripts/check-phylospec-display.py` evaluates the density and the normaliser displayed
  for the bindings, the recursion of `Ψ` in exact arithmetic, and agrees to `1e-9`; sampled-ancestors
  built from its pull request is the reference on every case ([engines.md](engines.md)).

The last cases are the same trees under the law **given the numbers of extant and fossil taxa, the
fossil ages random** and the origin integrated out (`fbdGivenTaxaLaw`), without removal: a density in
the tree and the fossil ages jointly, for an analysis whose data include the fossil ages. PhyloSpec
has no signature for it, and the `distribution` is `phylolean.FossilizedBirthDeathGivenTaxa`, with the
labels of the extant and of the fossil taxa as arguments. Here `logNormaliser` is
`log (k! m! Z_{k,m} / 2^{n-1})`, for `k` fossils and `m` extant samples, the integral over the fossil
ages of the masses above; `Z_{k,m} = ∫₀^∞ P_T(k fossils, m extant samples) dT`.

- **Proved**: over the real numbers the program's value is the density of the law
  (`lintegral_fbdGivenTaxaLaw_dens`, `fbdTaxaDens_eq` in `Exec/FBDTaxaCountTreeCorrect.lean`) against
  `δ₀ + Leb` on each age and `saRef d` on the trees, for positive rates, `0 < ρ ≤ 1`, two or more taxa,
  distinct node heights and a sample at the present. The normaliser is proved for every removal
  probability (`logFossNorm_eq` in `Exec/FBDTaxaCountCorrect.lean`), for `λ, ψ > 0`, `μ ≥ 0`,
  `0 < ρ ≤ 1` and `m ≥ 1`.
- **Large numbers of taxa**: `Z_{k,m}` is the coefficient of `z^k` in `β(z)^m / (λ m)`
  (`tsum_fbdFossNorm`), and the coefficients come from two recurrences whose terms are all
  nonnegative, proved so (`coeff_extSeries_nonneg`, `coeff_tSeries_nonneg`), kept by their logs
  (`Exec/FBDTaxaCount.lean`), so nothing cancels or overflows; the cost is `O(k²)`. Rounding is not
  verified: against the power series in decimal arithmetic of more than `3k` digits, at ten sets of
  rates, the program agrees to `1e-11` in `log Z_{k,m}` for `k, m` up to `1000`, in a tenth of a
  second.
- **Checked numerically**: `SABirthDeathModel(conditionOnFossilAges)` plus `SABirthDeathTaxaModel` of
  CompEvol/sampled-ancestors#38, the tree prior and the law of the fossil ages, built from the pull
  request, gives the reference on every case, up to 100 taxa; the released version that CI compares
  has neither.

Single cases (refused, with the reason, when the tree does not meet the theorem's hypotheses:
repeated tips, a child not below its parent, two nodes at one height; `yule`, `birthDeath` and
`birthDeathRootAge` also refuse tips that are not at the present):

    lake exe phylospec-ref yule 0.5 "((A:1.0,B:1.0):0.5,C:1.5);"         # the reference, and the log-density on oriented trees
    lake exe phylospec-ref coalescent 0.7 "((A:1.0,B:0.5):0.5,C:1.0);"   # tips at ages 0, 0.5, 0.5
    lake exe phylospec-ref exponentialCoalescent 1.3 0.4 "((A:1.0,B:0.5):0.5,C:1.0);"   # size at the present, growth rate (negative: the enclosure of Z is printed too)
    lake exe phylospec-ref expansionCoalescent 1.3 0.4 0.2 "((A:1.0,B:0.5):0.5,C:1.0);"   # size at the present, growth rate ≥ 0, ancestral size
    lake exe phylospec-ref logisticCoalescent 0.6 1.7 0.9 "((A:1.0,B:0.5):0.5,C:1.0);"   # inflection age, carrying capacity, growth rate
    lake exe phylospec-ref exponentialPlateauCoalescent 1.1 0.7 0.5 "((A:1.0,B:0.5):0.5,C:1.0);"   # plateau size, growth rate ≥ 0, transition age; an ancestral size may follow
    lake exe phylospec-ref classicSkylineCoalescent 0.9,0.4 1,1 "((A:1.0,B:0.5):0.5,C:1.0);"   # population sizes, group sizes (summing to n - 1)
    lake exe phylospec-ref skylineCoalescent 0.9,0.4,1.6 0.35,1.1 "((A:1.0,B:0.5):0.5,C:1.0);"   # sizes, change times
    lake exe phylospec-ref birthDeath 2 0.5 0.5 "((A:1.0,B:1.0):0.5,C:1.5);"   # birth, death, sampling probability
    lake exe phylospec-ref f81 1.3333333333333333 0.25,0.25,0.25,0.25 "((A:1,B:1):0.5,C:1.5);" A=ACGT,B=ACGA,C=TCGA
    lake exe phylospec-ref hky 2 0.1,0.2,0.3,0.4 "((A:1,B:1):0.5,C:1.5);" A=ACGT,B=ACGA,C=TCGA   # kappa, frequencies of A, C, G, T
    lake exe phylospec-ref fbdOriginAges 1.5 0.5 0.4 0.7 2.5 "((A:0.6,B:0.0):0.9,C:1.5);"   # speciation, extinction, sampling rate, sampling probability, origin; B a sampled ancestor of A
    lake exe phylospec-ref fbdRootAges 1.5 0.5 0.4 0.7 "((A:0.6,B:0.0):0.9,C:1.5);"         # PhyloSpec's FossilizedBirthDeath with a root age: given the root age, the height of the root
    lake exe phylospec-ref fbdAges 1.5 0.5 0.4 0.7 "((A:0.6,B:0.0):0.9,C:1.5);"             # PhyloSpec's FossilizedBirthDeath without a root age: the origin integrated out
    lake exe phylospec-ref fbdTaxa 1.5 0.5 0.4 0.7 "((A:0.6,B:0.0):0.9,C:1.5);"             # given the numbers of extant and fossil taxa, the fossil ages random
    lake exe phylospec-ref fbdTaxaNorm 1.5 0.5 0.4 0.7 0 1000 1000                         # log Z_{k,m}: the rates, the removal probability, k fossils, m extant samples

The equal-input matrix is the library's `μ (Π - I)`, not normalised: Jukes-Cantor at one expected
substitution per unit time is `μ = 4/3` with uniform `π`. `hky` is PhyloSpec's
`hky(kappa, baseFrequencies)`, scaled to one expected substitution per unit of time; with equal
frequencies it is `k80(kappa)`, and with `κ = 1` besides `jc69()`, whose value is that of `f81` at
`μ = 4/3`.

