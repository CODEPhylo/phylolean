# The definitions

Every theorem of the library follows from the library's definitions, with no `sorry`, by Lean's
logic and the axioms `propext`, `Classical.choice` and `Quot.sound` alone; CI checks this for every
declaration, private and compiler-generated ones included. That is a statement about the proofs, not about the definitions. Nearly all of the
definitions are this project's own, about 1,370 beside more than 4,000 theorems, and no proof
checker can say that the thing called a fossilized birth-death prior is the one in the literature.
A person has to read that. This page lists what to read.

It is far less than 1,370. Most definitions are steps of a proof, and an error in one makes a
theorem fail. The ones listed are those where an error could pass unnoticed, and those that head a
chain of theorems, so that reading the head covers the chain. The last section lists the
[known weaknesses](#known-weaknesses): what rests on reading alone.

**What comes from Mathlib**, and has been reviewed by its community: measures, Lebesgue measure,
counting and product measures, Markov kernels and their composition, densities, conditional
probability, the exponential of a matrix, the order isomorphisms of $\mathbb{R}$, and the laws
named in [Scalar and vector distributions](definitions-substitution.md#scalar-and-vector-distributions). **What does not**:
every tree, every space of trees, its σ-algebra and its reference measure, every tree prior, every
substitution model and the likelihood.

> **Reading the Lean.** `μ.withDensity f` is the measure $A \mapsto \int_A f \, d\mu$.
> `μ.map g` is the image of $\mu$ under $g$, $A \mapsto \mu(g^{-1}A)$. `{x // P x}` is the type of
> the $x$ with the property $P$, each carried with its proof. `noncomputable def` is an ordinary
> definition that Lean cannot run, as with anything about real numbers. `ℝ≥0∞` is $[0, \infty]$,
> `ENNReal.ofReal x` is $\max(x, 0)$ in it, and `∫⁻` is the integral of such functions. Division by
> zero is $0$, so a formula outside its domain has a value, and hypotheses such as `0 < θ` matter.
> `ι` is the finite set of taxa, $n$ its number of elements.

Each table, on this page and on those below, has what the Lean says, in ordinary notation and written from the Lean; what to
compare it with; and what holds it in place. "Project" means a choice of this library,
to be judged as such. A citation names where the literature has the object, as recorded beside the
Lean; an equation number is as cited there. A name links to its source.

## The pages

| Page | What it has |
|---|---|
| This page | What a distribution is, the programs, what is not covered, where the engines differ from the law, and the known weaknesses of every page |
| [Tree priors](definitions-tree-priors.md) | Trees, reference measures and the reference log-density, and the bindings of the tree priors |
| [The coalescent](definitions-coalescent.md) | The process, its law on trees, the population functions and the classic skyline |
| [Birth-death processes](definitions-birth-death.md) | The forward process, the sampled-ancestor and fossilized birth-death laws, and the priors on extant taxa |
| [Substitution models and other distributions](definitions-substitution.md) | Rate matrices and the likelihood, rates, traits, and the scalar and vector distributions |

## What a distribution is

| Definition | What it says | Compare with | Held by |
|---|---|---|---|
| [`PSDistribution`](../PhyloLean/Spec/Distribution.lean) | A family of laws on $T$ indexed by arguments $a$: one s-finite reference measure $\nu$ that does not depend on $a$; a density $f(a, x)$, finite and jointly measurable; and a proof that $\int f(a, x)\,\nu(dx) = 1$ for every $a$ | Project | Reading. The proof of normalisation is a field, so no binding exists without it |
| [`PSDistribution.law`](../PhyloLean/Spec/Distribution.lean) | The law at $a$: $\nu$ with the density $f(a, \cdot)$ | Project | Each binding has a theorem that states its law; for half of them it holds by definition (weakness 19) |
| [`Model.law`](../PhyloLean/Spec/Model.lean) | The joint law of a model: the kernels of its statements composed in order | Project | [`Model.law_eq_withDensity`](../PhyloLean/Spec/Model.lean): it is the product of the densities against the product of the reference measures |

A law whose support moves with an argument (a tree prior given the root age) has no density against
a fixed $\nu$. It is bound as a Markov kernel, Mathlib's `Kernel` with every measure a probability.

**Domains are types.** [`PositiveReal`](../PhyloLean/Spec/Distribution.lean), [`NonNegativeReal`](../PhyloLean/Spec/Distribution.lean), [`PosProbability`](../PhyloLean/Spec/Bindings.lean) (which is
$(0, 1]$), [`Turnover`](../PhyloLean/Spec/Bindings.lean) ($[0, 1)$) and [`Simplex`](../PhyloLean/Spec/Discrete.lean) are the subsets they name. [`QMatrix`](../PhyloLean/Spec/Bindings.lean) is a pair
$(Q, \pi)$: rows of $Q$ summing to $0$, nonnegative off the diagonal, $\pi \ge 0$, $\sum \pi = 1$,
$\pi Q = 0$. [`FullTree`](../PhyloLean/Spec/Bindings.lean) is a time-tree with every taxon as a tip. [`FBDArgs`](../PhyloLean/Spec/Bindings.lean) has the root age
above every taxon, and no taxon at age $0$ when $\rho = 0$. A domain that is too narrow makes a theorem
weaker than it looks, and no proof notices; the [navigator](https://codephylo.github.io/phylolean/navigator.html) lists
every difference from PhyloSpec's types, with its reason.

## The programs

The reference densities come from programs in `Exec/`. A program is not part of what has to be
trusted where a theorem says that its value, over the real numbers, is the density of a binding or of
another law of the library:

| Program | Theorem |
|---|---|
| coalescent, tips at the present or dated | [`coalescent_dens_eq`](../PhyloLean/Exec/DensityCorrect.lean), [`coalescent_dated_dens_eq`](../PhyloLean/Exec/DatedCorrect.lean) |
| population functions and skylines | [`exponentialCoalescent_dens_eq`](../PhyloLean/Exec/PopCorrect.lean), [`skylineCoalescent_dens_eq`](../PhyloLean/Exec/PopCorrect.lean), [`classicSkylineCoalescent_dens_eq`](../PhyloLean/Exec/PopCorrect.lean) and the others in `Exec/PopCorrect.lean` |
| exponential growth at a negative rate | an enclosure: [`exponentialCoalescent_dens_mem_of_neg`](../PhyloLean/Exec/CompletionStableCorrect.lean), [`completionBounds_encloses`](../PhyloLean/Exec/CompletionStableCorrect.lean) |
| Yule and birth-death given $n$ | [`yule_dens_eq`](../PhyloLean/Exec/DensityCorrect.lean), [`birthDeathTaxa_dens_eq`](../PhyloLean/Exec/DensityCorrect.lean) |
| fossilized birth-death given the ages | [`fbdOriginAgesS_eq`](../PhyloLean/Exec/FBDStableTreeCorrect.lean), [`fbdRootAgesS_eq`](../PhyloLean/Exec/FBDStableTreeCorrect.lean), [`fbdGivenAgesTaxa_dens_eq`](../PhyloLean/Exec/FBDStableTreeCorrect.lean) |
| fossilized birth-death given the numbers of extant and fossil taxa | [`fbdTaxaDens_eq`](../PhyloLean/Exec/FBDTaxaCountTreeCorrect.lean), the density being that of [`lintegral_fbdGivenTaxaLaw_dens`](../PhyloLean/Exec/FBDTaxaCountTreeCorrect.lean); its normaliser, [`logFossNorm_eq`](../PhyloLean/Exec/FBDTaxaCountCorrect.lean) |
| likelihood, equal-input model | [`likelihood_f81_eq`](../PhyloLean/Exec/DensityCorrect.lean) |
| likelihood, HKY85 scaled to one expected substitution per unit of time, with K80 and Jukes–Cantor as its cases | [`likelihood_hky_eq`](../PhyloLean/Exec/DensityCorrect.lean) |

The guarantee for exponential growth at a negative rate is of another kind. The density is divided by
the probability $Z$ that the coalescent completes, and the program,
[`logExponentialCoalescentNegS`](../PhyloLean/Exec/CompletionStable.lean), sums part of an infinite series: it returns $v$ and
$\delta$, and the theorem says that the log-density is in $[v - e^\delta, v]$, not that it is $v$. How small
$e^\delta$ is has to be read from the value returned; no theorem bounds it. The program with an equality,
[`exponentialCoalescent_dens_eq_of_neg`](../PhyloLean/Exec/CompletionCorrect.lean), is accurate in floating point for small trees only.

No theorem covers rounding in floating point, the Newick reader and the parsing of
sequences. See [reference densities](reference-densities.md).

## Not covered

- **The multispecies coalescent as a PhyloSpec distribution.** The law of a gene tree in a species tree ([`mscTree`](../PhyloLean/MultiSpecies/GeneTree.lean)) is proved to be a density on tree space for a well-formed species tree
  ([`mscTree_eq_withDensity`](../PhyloLean/MultiSpecies/TreeDensity.lean)), and has a reference program ([`logMSC`](../PhyloLean/Exec/MSC.lean), [`mscDens_eq`](../PhyloLean/Exec/MSCCorrect.lean)). PhyloSpec has no component for it, so no binding uses it, and no engine check of the build compares it. Its other anchors are
  [`msc_threeSpecies`](../PhyloLean/MultiSpecies/ThreeSpecies.lean), the classical $1 - \frac{2}{3}e^{-t}$, and [`msc_leaf_univ`](../PhyloLean/MultiSpecies/Model.lean).
- **Coalescent point processes** ([`cppTree`](../PhyloLean/PointProcess/Basic.lean)). Studied for themselves; no prior is defined by them.
- **Tree moves** ([`NNI`](../PhyloLean/TreeTopology/NNI.lean), [`RNNI`](../PhyloLean/TreeTopology/RNNI.lean) and the rest). They are about the space of
  trees, not a law on it: a wrong definition there would not change any density above. Markov chain
  Monte Carlo, how to sample a law, is not in the library.

## Where the engines differ from the law

One difference from the engines is not a choice of this library. Where the cumulative intensity
$\int du / N(u)$ is bounded (exponential growth at a negative rate is the case compared), the
lineages coalesce with probability $Z < 1$ only, and $Z$ depends on the parameters of the size and on
the sampling ages. [`coalescentCond`](../PhyloLean/Coalescent/PopulationDensity.lean) divides by it: the law of the tree given that the sample has a
common ancestor, which a sample of sequences always has, and the limit of the coalescent conditioned
to finish by $T$ ([`tendsto_coalescentCond`](../PhyloLean/Coalescent/PopulationDensity.lean)). BEAST 3, BEAST X and RevBayes do not divide. Their density has
mass one where the intensity is unbounded and mass $Z$ where it is bounded, so when the growth rate or
the size is sampled the posterior is multiplied by $Z$ on one side of the boundary and not on the
other: a chain that crosses a growth rate of zero samples the wrong posterior, the more so the more
negative the rate. The page of [tree priors by engine](https://codephylo.github.io/phylolean/tree-priors.html) has the
comparison.

## Known weaknesses

What a reviewer should press on. No definition is known to be wrong.

**A claim with no theorem.**

1. *Traits.* [`phyloBM`](../PhyloLean/Spec/PhyloBM.lean) and [`phyloOU`](../PhyloLean/Spec/PhyloOU.lean) are defined by their means and covariances. No theorem
   derives them from a diffusion along the branches. A script compares them with Gaussian pruning.
   The variance given to `PhyloOU` is read as the rate $\sigma^2$ of the diffusion, not as the
   stationary variance $\sigma^2/2\alpha$.

**Held by reading alone.**

2. *The split between [`saRef`](../PhyloLean/BirthDeath/SampledAncestors.lean) and [`saDens`](../PhyloLean/BirthDeath/SampledAncestors.lean).* The forward process fixes their product. Doubling the
   reference measure on trees with one sampled ancestor and halving the density there would change
   no law. It would change the printed density of such a tree, and that is what engines are compared
   on. BEAST 3 and RevBayes use the same split. The factor $\psi(1-r)/2$, where the literature for oriented trees
   has $\psi(1-r)$, is part of it.
3. *The order of nucleotides and of GTR's six rates; argument order in the bindings.* A wrong order
   would contradict only the theorems that restate it. Scripts recompute the matrices, from formulas also written in this
   project.
4. *The amino acid tables and the genetic code* are data. They are PAML's; BEAST's LG
   agrees with them, its WAG and JTT do not (CODEPhylo/phylospec#221).
5. *No engine has been compared for anything but tree priors.* The likelihood, site and branch
   rates, clocks and traits are checked by theorems and by this project's own scripts. The fossilized
   birth-death prior with the origin integrated out has been compared with no released engine:
   every build compares it with `SABirthDeathModel(conditionOnFossilAges)` of
   CompEvol/sampled-ancestors#38, built from the pull request at a pinned commit, and it is the
   reference. The same holds of the law given the numbers of extant and fossil taxa, which
   is that option plus `SABirthDeathTaxaModel`, the law of the fossil ages. That code is by the authors of this library,
   from the same derivation, with the normalisers implemented again in Java: it checks the
   programs and not the derivation.
6. *HKY and K80 are defined twice.* [`hky`](../PhyloLean/Substitution/GTR.lean) and [`k80`](../PhyloLean/Substitution/GTR.lean) carry the theorems about nested
   models; the bindings use [`hkyQM`](../PhyloLean/Spec/SubstitutionModels.lean) and [`k80QM`](../PhyloLean/Spec/SubstitutionModels.lean), through [`revQ`](../PhyloLean/Spec/SubstitutionModels.lean). The second is the
   first scaled to mean rate $1$ ([`hkyQM_eq_hky`](../PhyloLean/Spec/SubstitutionModels.lean), [`k80QM_eq_k80`](../PhyloLean/Spec/SubstitutionModels.lean)), so reading one covers the other;
   what is left to reading is the order of the nucleotides, as in item 3.

**Choices that are not the only possible ones.**

7. *The improper uniform origin* in [`fbdAgesLaw`](../PhyloLean/BirthDeath/Forward/FBDGivenAges.lean), [`fbdGivenTaxaLaw`](../PhyloLean/BirthDeath/Forward/FBDGivenTaxa.lean), [`bdTaxaPrior`](../PhyloLean/BirthDeath/BDTaxa.lean) and [`yuleTaxaPrior`](../PhyloLean/BirthDeath/YuleTaxa.lean). The
    results are proper, but another prior on the origin gives another law, and PhyloSpec does not
    name one.
8. *Conditioning on the ages.* `FossilizedBirthDeath` is a law of the tree given the ages of the
    fossils, not of the tree and the ages. Its normaliser depends on the rates. Engines, by default, give the
    joint density, so the two differ by a function of the rates.
9. *The order of the branch rates*, [`cladeIndex`](../PhyloLean/Substitution/BranchRates.lean), needs an order on the taxa, and PhyloSpec fixes
    none. With independent and identically distributed rates it makes no difference.
10. *Labels are uniform* over the samples, extant and fossil together.

**Where a reader may stumble.**

11. *Dummy heights.* In a [`SATree`](../PhyloLean/BirthDeath/SampledAncestors.lean) the tip of a sampled ancestor is at $s_a - 1$, which may be
    negative, and means nothing. The type also contains pairs that are no tree at all; the measures give them
    mass zero, and [`SATree.IsLegal`](../PhyloLean/BirthDeath/OrientedSA.lean) says which are meant. A
    `TimeTree` may have only some of the taxa as tips; the priors charge only those with all of them.
    Node heights are distinct, so at tied fossil ages, which have probability $0$ under the process, the trees with two
    sampled ancestors of one age get no mass: the fossilized birth-death laws are specified for distinct fossil ages,
    and at a tie the library's law is a convention, not the limit of its neighbours. The reference programs and BEAST
    evaluate the recursion there, which gives the limit; no theorem covers a tie.
12. *Factors of two.* Bindings, their formulas and the reference log-density are on unoriented trees. Engines store
    oriented ones, where the same law with its orientation uniform has the density over $2^{n-1}$; their tree moves sample the unoriented trees. In the oriented space a sampled ancestor may be on either side, a convention of storage: in the
    forward process ([`Planar.sa`](../PhyloLean/BirthDeath/Forward/ProcessSA.lean)) it is always on the left.
13. *Missing constants.* [`saDens`](../PhyloLean/BirthDeath/SampledAncestors.lean) leaves out $2^{n-1}$, and [`bdsG`](../PhyloLean/BirthDeath/SamplingFunctions.lean) has $g(0) = 1/4$ with the $4$ in
    [`saTip`](../PhyloLean/BirthDeath/SampledAncestors.lean). They cancel in every normalised law. Do not read `saDens` as a density of anything by itself.
14. *Values outside the domain.* [`treeOfGen`](../PhyloLean/Coalescent/TreeLaw.lean) returns a one-tip tree for a matrix that is not a tree's;
    [`vecRates`](../PhyloLean/Substitution/BranchRates.lean) and [`skySize`](../PhyloLean/Spec/ClassicSkyline.lean) return $1$ past the end; a law with a normaliser of $0$ or $\infty$ would be the zero measure.
    Theorems exclude each where it would matter: [`ae_treePrior`](../PhyloLean/Coalescent/TreeLaw.lean), [`isProbabilityMeasure_saPrior`](../PhyloLean/BirthDeath/SampledAncestors.lean),
    [`fbdAgesNorm_pos`](../PhyloLean/BirthDeath/Forward/FBDGivenAges.lean).
    At $\lambda = \mu$, $\psi = 0$, $c_1 = 0$ and [`bdsG`](../PhyloLean/BirthDeath/SamplingFunctions.lean) is the constant $1/4$ ([`bdsG_self`](../PhyloLean/BirthDeath/Forward/ExtantOnly.lean)), so [`bdsPrior`](../PhyloLean/BirthDeath/Sampling.lean) is not
    the law of the process there; [`bdPrior`](../PhyloLean/BirthDeath/Prior.lean) is, from Kendall's functions [`bdP0`](../PhyloLean/BirthDeath/Forward/ExtantOnly.lean) and [`bdG`](../PhyloLean/BirthDeath/Forward/ExtantOnly.lean).
15. *Time and age.* Heights and ages increase into the past. Growth rates are forward in time, so
    $g > 0$ gives a size that decreases with age.
16. *Names.* PhyloSpec's `expansionPopulationFunction` is a plateau, [`SizeFun.exponentialPlateau`](../PhyloLean/Coalescent/PopulationFunction.lean); Expansion as BEAST X
    has it is [`SizeFun.exponentialAsym`](../PhyloLean/Coalescent/PopulationFunction.lean). [`jukesCantor`](../PhyloLean/Substitution/Models.lean) is not scaled to rate one; [`jc69QM`](../PhyloLean/Spec/SubstitutionModels.lean) is.

**Stated, and less than it may seem.**

17. *The substitution process is given by its transition probabilities.* [`chainPMF`](../PhyloLean/Substitution/TreeChain.lean), the law of
    the states at the vertices of a tree, is the product of the entries of $e^{tQ}$ along the branches.
    No jump process with the rates $Q$ is constructed, and no theorem derives $e^{tQ}$ from one. What is
    proved is that pruning computes the sum over the states at the internal vertices.
18. *A law given the ages is given for almost every vector of ages.* The theorems that make a law the
    conditional law of the forward process given the sampling ages or the root age
    ([`lintegral_bdsrLabelled_eq_saPrior`](../PhyloLean/BirthDeath/Forward/LabelledSA.lean) and those like it) are identities between integrals over the
    ages. They determine the conditional law outside a set of ages of measure zero, not at each vector
    of ages; the law at each is the one defined, by its density.
19. *Half of the theorems that state the law of a binding hold by definition.* Of the 71 theorems
    tagged as the law of a binding, 36 are proved by `rfl`: the binding is defined as that law. What
    carries the content is the theorem about the law itself, on the page of its family: that it is the
    law of a process, or that its density has mass one.
