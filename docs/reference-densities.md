# Reference densities for engine tests

`lake exe phylospec-ref` (`PhyloSpecRef.lean`) prints, as JSON, reference log-densities on three,
four and five taxa for `Yule(birthRate, taxa)`, `Coalescent(populationSize, taxa)`,
`Coalescent(exponentialPopulationFunction(populationSize, growthRate), taxa)` at every growth rate
(at a negative rate the coalescent need not complete and the density is divided by the probability
`Z` that it does; that reference is **for small trees only**: `Z` is computed in floating point with
a relative error of about `1e-14 / Z`, and the command refuses when `Z < 1e-6`), Expansion (the same
with an `ancestralPopulationSize` at a growth rate `≥ 0`, exponential growth from an ancestral
size as in GENIE and BEAST X), `logisticPopulationFunction`, `expansionPopulationFunction`
(exponential growth, then a plateau) at a growth rate `≥ 0`,
`SkylineCoalescent(populationSizes, groupSizes, taxa)` (the classic skyline),
`SkylineCoalescent(populationSizes, changeTimes, taxa)`,
`BirthDeath(…, taxa)` (a case with death rate above birth rate included), the heights
below the root under `BirthDeath(…, rootAge)`, and `PhyloCTMC(tree, qMatrix)` with the equal-input
rate matrix, each with the binding (`binding`) and the theorem of `Exec/DensityCorrect.lean` that
makes it the log of the binding's density; the navigator shows them as worked examples. For the
tree priors each case has two numbers: `logDensity`, on labelled unoriented trees, the space of
the binding, and `logDensityOriented`, on labelled oriented trees, the space a tree prior is stated
on, which is `logDensity - (n - 1) log 2` and the density of `orientedBinding`
(`Spec/Oriented.lean`). The
coalescent cases include trees with serially sampled tips, the sampling ages read off the branch
lengths (`logCoalescentDated`, `coalescent_dated_dens_eq` in `Exec/DatedCorrect.lean`; the
population functions in `Exec/PopCorrect.lean`; the density
is proved positive on every such tree, `Coalescent/Support.lean`). A one-epoch skyline and
exponential growth at rate `0` give the values of `Coalescent` at that size. Rounding, the Newick reader and
the parsing of sequences are not verified.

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
density of the tree and the ages jointly is made.

- **Proved, all three**: over the real numbers the program's value is the density of the law with
  respect to its reference measure on labelled unoriented sampled-ancestor trees, at the tree the
  Newick string stands for (`fbdOriginAgesS_eq`, `fbdRootAgesS_eq`, `fbdAgesS_eq`, `fbdGivenAgesTaxa_dens_eq` in
  `Exec/FBDStableTreeCorrect.lean`), for positive rates, `0 < ρ ≤ 1`, distinct node heights,
  distinct fossil ages and a sample at the present. Given the origin and with the origin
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
- **Checked numerically, all three**: `scripts/fbd_ages_check.py` recomputes every case, with the
  normaliser from an equation over the number of lineages instead of the recursion, and agrees to
  `1e-12`; `scripts/check-phylospec-display.py` evaluates the density and the normaliser displayed
  for the bindings, the recursion of `Ψ` in exact arithmetic, and agrees to `1e-9`; BEAST 3 and
  RevBayes give the same product to `1e-15`, given the origin or the root age (below).

Single cases (refused, with the reason, when the tree does not meet the theorem's hypotheses:
repeated tips, a child not below its parent, two nodes at one height; `yule`, `birthDeath` and
`birthDeathRootAge` also refuse tips that are not at the present):

    lake exe phylospec-ref yule 0.5 "((A:1.0,B:1.0):0.5,C:1.5);"         # oriented and unoriented
    lake exe phylospec-ref coalescent 0.7 "((A:1.0,B:0.5):0.5,C:1.0);"   # tips at ages 0, 0.5, 0.5
    lake exe phylospec-ref exponentialCoalescent 1.3 0.4 "((A:1.0,B:0.5):0.5,C:1.0);"   # size at the present, growth rate (negative: small trees only, see below)
    lake exe phylospec-ref expansionCoalescent 1.3 0.4 0.2 "((A:1.0,B:0.5):0.5,C:1.0);"   # size at the present, growth rate ≥ 0, ancestral size
    lake exe phylospec-ref logisticCoalescent 0.6 1.7 0.9 "((A:1.0,B:0.5):0.5,C:1.0);"   # inflection age, carrying capacity, growth rate
    lake exe phylospec-ref exponentialPlateauCoalescent 1.1 0.7 0.5 "((A:1.0,B:0.5):0.5,C:1.0);"   # plateau size, growth rate ≥ 0, transition age; an ancestral size may follow
    lake exe phylospec-ref classicSkylineCoalescent 0.9,0.4 1,1 "((A:1.0,B:0.5):0.5,C:1.0);"   # population sizes, group sizes (summing to n - 1)
    lake exe phylospec-ref skylineCoalescent 0.9,0.4,1.6 0.35,1.1 "((A:1.0,B:0.5):0.5,C:1.0);"   # sizes, change times
    lake exe phylospec-ref birthDeath 2 0.5 0.5 "((A:1.0,B:1.0):0.5,C:1.5);"   # birth, death, sampling probability
    lake exe phylospec-ref f81 1.3333333333333333 0.25,0.25,0.25,0.25 "((A:1,B:1):0.5,C:1.5);" A=ACGT,B=ACGA,C=TCGA
    lake exe phylospec-ref fbdOriginAges 1.5 0.5 0.4 0.7 2.5 "((A:0.6,B:0.0):0.9,C:1.5);"   # speciation, extinction, sampling rate, sampling probability, origin; B a sampled ancestor of A
    lake exe phylospec-ref fbdRootAges 1.5 0.5 0.4 0.7 "((A:0.6,B:0.0):0.9,C:1.5);"         # PhyloSpec's FossilizedBirthDeath with a root age: given the root age, the height of the root
    lake exe phylospec-ref fbdAges 1.5 0.5 0.4 0.7 "((A:0.6,B:0.0):0.9,C:1.5);"             # PhyloSpec's FossilizedBirthDeath without a root age: the origin integrated out

The equal-input matrix is the library's `μ (Π - I)`, not normalised: Jukes-Cantor at one expected
substitution per unit time is `μ = 4/3` with uniform `π`.

