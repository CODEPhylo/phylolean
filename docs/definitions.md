# The definitions to check

Every theorem of the library follows from the library's definitions, with no `sorry`, by Lean's
logic and the axioms `propext`, `Classical.choice` and `Quot.sound` alone; CI checks this for every
declaration. That is a statement about the proofs, not about the definitions. Nearly all of the
definitions are this project's own, about 1,370 beside more than 4,000 theorems, and no proof
checker can say that the thing called a fossilized birth-death prior is the one in the literature.
A person has to read that. This page lists what to read.

It is far less than 1,370. Most definitions are steps of a proof, and an error in one makes a
theorem fail. The ones below are those where an error could pass unnoticed, and those that head a
chain of theorems, so that reading the head covers the chain. The last section lists the
[known soft spots](#known-soft-spots): what rests on reading alone.

**What comes from Mathlib**, and has been reviewed by its community: measures, Lebesgue measure,
counting and product measures, Markov kernels and their composition, densities, conditional
probability, the exponential of a matrix, the order isomorphisms of $\mathbb{R}$, and the laws
named in [Scalar and vector distributions](#scalar-and-vector-distributions). **What does not**:
every tree, every space of trees, its σ-algebra and its reference measure, every tree prior, every
substitution model and the likelihood.

> **Reading the Lean.** `μ.withDensity f` is the measure $A \mapsto \int_A f \, d\mu$.
> `μ.map g` is the image of $\mu$ under $g$, $A \mapsto \mu(g^{-1}A)$. `{x // P x}` is the type of
> the $x$ with the property $P$, each carried with its proof. `noncomputable def` is an ordinary
> definition that Lean cannot run, as with anything about real numbers. `ℝ≥0∞` is $[0, \infty]$,
> `ENNReal.ofReal x` is $\max(x, 0)$ in it, and `∫⁻` is the integral of such functions. Division by
> zero is $0$, so a formula outside its domain has a value, and hypotheses such as `0 < θ` matter.
> `ι` is the finite set of taxa, $n$ its number of elements.

Each table has what the Lean says, in ordinary notation and written from the Lean; what to
compare it with; and what would break if it were wrong. "Project" means a choice of this library,
to be judged as such. A citation names where the literature has the object, as recorded beside the
Lean; an equation number is as cited there. A name links to its source.

## What a distribution is

| Definition | What it says | Compare with | Held by |
|---|---|---|---|
| [`PSDistribution`](../PhyloLean/Spec/Distribution.lean) | A family of laws on $T$ indexed by arguments $a$: one s-finite reference measure $\nu$ that does not depend on $a$; a density $f(a, x)$, finite and jointly measurable; and a proof that $\int f(a, x)\,\nu(dx) = 1$ for every $a$ | Project | Reading. The proof of normalisation is a field, so no binding exists without it |
| [`PSDistribution.law`](../PhyloLean/Spec/Distribution.lean) | The law at $a$: $\nu$ with the density $f(a, \cdot)$ | Project | Each binding has a theorem that states its law |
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

## Trees

Heights run into the past. The spaces, their sizes and the constants between them are on the
[tree spaces](https://codephylo.github.io/phylolean/tree-spaces.html) page.

| Definition | What it says | Compare with | Held by |
|---|---|---|---|
| [`OrientedTimeTree`](../PhyloLean/TimeTree/Oriented.lean), [`OrientedTimeTree.WellFormed`](../PhyloLean/TimeTree/Oriented.lean) | A tip with its label and age, or a node with a height, a left and a right tree. Well formed: the two sides share no label, and each is strictly below the node | Project | Reading; short |
| [`OrientedTimeTree.Iso`](../PhyloLean/TimeTree/Oriented.lean), [`TimeTree`](../PhyloLean/TimeTree/Basic.lean) | Two trees are isomorphic when one is the other with children swapped at some nodes. A time-tree is an isomorphism class of well-formed trees: labelled, unoriented | Project | [`ncard_isoClasses`](../PhyloLean/TimeTree/OrientedCount.lean): $n!\,(n-1)!/2^{n-1}$ ranked classes, the classical count |
| [`TimeTree.toGen`](../PhyloLean/TimeTree/Basic.lean) | The matrix of a tree: ages of the tips on the diagonal, height of the common ancestor of $a$ and $b$ off it | Project | [`TimeTree.ext_toGen`](../PhyloLean/TimeTree/Basic.lean): tips and matrix determine the tree. [`exists_timeTree_iff`](../PhyloLean/Coalescent/TreeOfGen.lean): which matrices occur |
| [`TimeTree.instMeasurableSpace`](../PhyloLean/Coalescent/TreeLaw.lean) | The σ-algebra on trees: the one that makes the set of tips and the matrix measurable | Project | Reading. Every event about labels, heights and ranked trees is in it |
| [`RankedTree`](../PhyloLean/TimeTree/Ranked.lean), [`RankedTrees`](../PhyloLean/Coalescent/TreeDensity.lean), [`TimeTree.toRanked`](../PhyloLean/TimeTree/Ranked.lean) | A tree with its internal nodes ranked $0, \dots, n-2$ from the tips to the root, unoriented; those on all the taxa; the ranking of a tree with distinct heights | [Edwards 1970](../references.bib#edwards1970): labelled histories | [`ncard_rankedClusters`](../PhyloLean/TimeTree/OrientedCount.lean): the same count |
| [`SATree`](../PhyloLean/BirthDeath/SampledAncestors.lean) | A sampled-ancestor tree: a pair $(A, t)$, $A$ the taxa that are sampled ancestors, $t$ a time-tree on all the taxa. The parent of the tip $a \in A$ is the sampled ancestor, at the age of $a$; the tip itself hangs at a dummy height one below | [Gavryushkina et al. 2014](../references.bib#gavryushkina2014), who use an edge of length zero | [`OrientedSATree.range_forget`](../PhyloLean/BirthDeath/OrientedSA.lean) and [`OrientedSATree.forget_eq_forget_iff`](../PhyloLean/BirthDeath/OrientedSA.lean): the legal pairs are the zero-length-edge trees up to swapping children |
| [`OrientedSATree`](../PhyloLean/BirthDeath/OrientedSA.lean), [`OrientedSATree.forget`](../PhyloLean/BirthDeath/OrientedSA.lean) | The space a sampler stores: labelled oriented trees on all the taxa, a sampled ancestor written as a leaf at the height of its parent; and the map that forgets left and right | [Gavryushkina et al. 2014](../references.bib#gavryushkina2014) | [`OrientedSATree.ncard_fibre`](../PhyloLean/BirthDeath/OrientedSA.lean): each tree has $2^{n-1}$ orientations, nodes of sampled ancestors included |

The word topology is used for [`TreeTopology`](../PhyloLean/TreeTopology/Basic.lean), the set of clusters of a rooted binary tree. No
tree prior here is a law on topologies alone.

## Reference measures

"Integrates to one" means one over these. The ages $s$ of the taxa are given, not random.

| Definition | What it says | Compare with | Held by |
|---|---|---|---|
| [`refMeasure`](../PhyloLean/Coalescent/TreeDensity.lean) | On time-trees with tips at the ages $s$: for each labelled ranked tree, Lebesgue measure $dx_0 \cdots dx_{n-2}$ on the node heights in order of rank, where they are valid for $s$; summed over ranked trees. Taken on unoriented trees, with no factor for symmetry | Project; the convention of BEAST's coalescent priors | [`treePrior_eq_withDensity`](../PhyloLean/Coalescent/TreeDensity.lean): against it, the coalescent, built from exponential clocks without it, has the textbook density. A wrong factor would show there. [`ae_sampledAt_refMeasure`](../PhyloLean/Coalescent/Support.lean): its trees have tips at $s$ |
| [`saRef`](../PhyloLean/BirthDeath/SampledAncestors.lean) | On sampled-ancestor trees: for each set $A$ and each ranked tree that can carry it ([`FitsAncestors`](../PhyloLean/BirthDeath/SampledAncestors.lean)), the point mass at $s_a$ for the height of the parent of $a \in A$ and Lebesgue measure for every other height; summed over $A$ and ranked trees. The pieces have $n - 1 - \lvert A \rvert$ dimensions | Project | [`saFiberRef_empty`](../PhyloLean/BirthDeath/SampledAncestors.lean): for $A = \varnothing$ it is `refMeasure`. For other $A$ only its product with the density is held: see [soft spots](#known-soft-spots) |
| [`saRootRef`](../PhyloLean/BirthDeath/SampledAncestorsRootRef.lean) | The same with the root at $R$: the root is a branching, never a sampled ancestor, and the measure is on the heights below it | Project | [`saRootPrior_eq_withDensity`](../PhyloLean/BirthDeath/SampledAncestorsRootRef.lean) and the forward derivation below, as for `saRef` |
| [`orientedSARef`](../PhyloLean/BirthDeath/OrientedSARef.lean), [`orientLaw`](../PhyloLean/BirthDeath/OrientedSARef.lean) | On oriented trees: the sum over the $2^{n-1}$ orientations of the image of `saRef`; and a law with its orientation drawn uniformly | Project | [`orientLaw_withDensity`](../PhyloLean/BirthDeath/OrientedSARef.lean): densities are divided by $2^{n-1}$. [`OrientedSATree.map_forget_orientLaw`](../PhyloLean/BirthDeath/OrientedSARef.lean): forgetting the orientation gives the law back |
| [`bdsTipRef`](../PhyloLean/BirthDeath/Forward/Labelled.lean) | For a random sampling age: $\delta_0$ plus Lebesgue measure on $(0, \infty)$ | Project; $\rho$ and $\psi$ enter as weights | [`bdsrLaw_labelled`](../PhyloLean/BirthDeath/Forward/LabelledSA.lean) |

Alignments have the counting measure, probability vectors Lebesgue measure on all coordinates but
the last ([`simplexRef`](../PhyloLean/Spec/Vector.lean)), so a Dirichlet density here is the usual one.

**The reference log-density.** The tree densities on this page are on unoriented trees, where the
process gives them and the literature writes them. The reference log-density of a tree prior, here
and on every page of the site, is the log of its density on labelled oriented trees, the trees a
sampler stores: the density on this page over $2^{n-1}$, which integrates to one against
`orientedSARef` ([`PSDistribution.oriented`](../PhyloLean/Spec/Oriented.lean),
[`PSDistribution.oriented_dens`](../PhyloLean/Spec/Oriented.lean)). Where this page says that an engine gives a
density written here, the engine's value is $2^{n-1}$ times the reference; the
[engines](https://codephylo.github.io/phylolean/engines.html) page has each engine as a multiple of it.

## The coalescent

| Definition | What it says | Compare with | Held by |
|---|---|---|---|
| [`clocks`](../PhyloLean/Probability/Clocks.lean), [`ring`](../PhyloLean/Probability/Clocks.lean) | Independent exponential variables of mean one; a clock started at $a$ with the variable $x$ rings at $\Lambda^{-1}(\Lambda(a) + x)$ | [Griffiths and Tavaré 1994](../references.bib#griffiths1994) | [`ring_constRate`](../PhyloLean/Probability/Clocks.lean): at constant size $\theta$ it rings at $a + \theta x$ |
| [`firstPair`](../PhyloLean/Coalescent/Genealogy.lean), [`step`](../PhyloLean/Coalescent/Genealogy.lean), [`run`](../PhyloLean/Coalescent/Genealogy.lean) | From a set of lineages, every pair has a clock, started when both are present; the first to ring merges; repeat with fresh clocks | [Kingman 1982a](../references.bib#kingman1982a); [Rodrigo and Felsenstein 1999](../references.bib#rodrigo1999) for dated tips | The next row. Also [`samplingConsistency`](../PhyloLean/Coalescent/SamplingConsistency.lean): removing a taxon leaves the coalescent of the rest |
| [`treePrior`](../PhyloLean/Coalescent/TreeLaw.lean) | The law of the tree after $n - 1$ such steps from the taxa at the ages $s$. Two lineages merge at the rate $\Lambda'(t)$, which is $1/N(t)$, not $2/N(t)$ | [Kingman 1982a](../references.bib#kingman1982a); [Drummond et al. 2002](../references.bib#drummond2002) | [`treePrior_map_ranked_waits`](../PhyloLean/Coalescent/Kingman.lean), Kingman's theorem: ranked tree uniform, waits independent exponential with rates $\binom{k}{2}/\theta$. [`treePrior_eq_withDensity`](../PhyloLean/Coalescent/TreeDensity.lean) with [`treeDens_eq_intervals`](../PhyloLean/Spec/Display.lean): the density is $\theta^{-(n-1)} \exp(-\frac{1}{\theta}\sum_i \binom{k_i}{2}(\tau_{i+1} - \tau_i))$. BEAST 3, BEAST X and RevBayes give this density |
| [`SizeFun`](../PhyloLean/Coalescent/PopulationFunction.lean), [`SizeFun.intensity`](../PhyloLean/Coalescent/PopulationFunction.lean) | A population size $N(u)$ at ages $u \ge 0$: measurable, bounded away from $0$ on bounded intervals, continuous but for countably many ages. Its intensity is $\int_0^t du/N(u)$ | [Griffiths and Tavaré 1994](../references.bib#griffiths1994); [Griffiths and Tavaré 1998](../references.bib#griffiths1998), eq. (2.1) | [`treePrior_eq_withDensity_pop`](../PhyloLean/Coalescent/PopulationDensity.lean): the density in terms of $N$ and its intensity |
| [`coalescentCond`](../PhyloLean/Coalescent/PopulationDensity.lean) | The law bound for a size $N$: the density divided by its mass $Z$, the probability that all lineages coalesce. $Z = 1$ unless the intensity is bounded | Project where $Z < 1$; else the coalescent | [`tendsto_coalescentCond`](../PhyloLean/Coalescent/PopulationDensity.lean): it is the limit of the coalescent conditioned to finish by $T$. [`coalescentCond_eq_treePrior`](../PhyloLean/Coalescent/PopulationDensity.lean): nothing changes when $Z = 1$. [`popNorm_eq_one_iff`](../PhyloLean/Coalescent/PopulationRecursion.lean) |

**The population functions** are one formula each. Only reading, and agreement with engines, says that they
are the intended ones; the compound function has been compared with no engine. With $u$ the age:

| Definition | $N(u)$ |
|---|---|
| [`SizeFun.exponential`](../PhyloLean/Coalescent/PopulationFunction.lean) | $N_0 e^{-g u}$ |
| [`SizeFun.exponentialAsym`](../PhyloLean/Coalescent/PopulationFunction.lean) | $N_A + (N_0 - N_A) e^{-g u}$: Expansion in GENIE and BEAST X |
| [`SizeFun.exponentialPlateau`](../PhyloLean/Coalescent/PopulationFunction.lean), [`SizeFun.exponentialPlateauAsym`](../PhyloLean/Coalescent/PopulationFunction.lean) | $N_C e^{-g \max(u - x, 0)}$, and the same from an ancestral size: PhyloSpec's `expansionPopulationFunction` |
| [`SizeFun.logistic`](../PhyloLean/Coalescent/PopulationFunction.lean) | $K / (1 + e^{g (u - t_{50})})$ |
| [`SizeFun.skyline`](../PhyloLean/Coalescent/PopulationFunction.lean) | $\theta_j$ on the epoch $c_{j-1} \le u < c_j$ |
| [`SizeFun.compound`](../PhyloLean/Coalescent/PopulationFunction.lean) | the $j$-th function on the $j$-th epoch, evaluated at the age $u$ itself, not at the time since $c_{j-1}$ |

**The classic skyline** changes size at coalescences, not at times, so it is a process of its own:
[`skyTreePrior`](../PhyloLean/Coalescent/Skyline.lean), with the size of the $c$-th coalescence from [`skyGroup`](../PhyloLean/Spec/ClassicSkyline.lean). Compare with
[Drummond et al. 2005](../references.bib#drummond2005). Held by [`skyTreePrior_eq_withDensity`](../PhyloLean/Coalescent/Skyline.lean), and BEAST 3, BEAST X and RevBayes give the same density.

## Birth-death processes

Here the chain is long and its head is short. The laws below are normalisations of written
densities, and **a normalised density integrates to one whatever formula it started from**. What
says that they are the right densities is that each is derived from the forward process. Read that
first.

| Definition | What it says | Compare with | Held by |
|---|---|---|---|
| [`bdsPresent`](../PhyloLean/BirthDeath/Forward/Process.lean) | At the present a lineage is sampled with probability $\rho$ | [Stadler 2010](../references.bib#stadler2010) | Reading |
| [`bdsrEvent`](../PhyloLean/BirthDeath/Forward/ProcessSA.lean) | An event at height $y$ is a birth, two independent copies of the process joined at $y$, with probability $\lambda/(\lambda+\mu+\psi)$; a death; a sampling that ends the lineage, in proportion $\psi r$; or a sampling after which it goes on, in proportion $\psi(1-r)$ | [Stadler 2010](../references.bib#stadler2010); [Gavryushkina et al. 2014](../references.bib#gavryushkina2014) for $r$ | Reading; at $r = 1$, [`bdsrLaw_one`](../PhyloLean/BirthDeath/Forward/ProcessSA.lean) |
| [`bdsrStep`](../PhyloLean/BirthDeath/Forward/ProcessSA.lean) | From height $h$, wait an exponential time of rate $\lambda + \mu + \psi$; an event if that is before the present, else [`bdsPresent`](../PhyloLean/BirthDeath/Forward/Process.lean) | [Stadler 2010](../references.bib#stadler2010) | Reading |
| [`bdsrLaw`](../PhyloLean/BirthDeath/Forward/ProcessSA.lean) | The reconstructed tree of a lineage started at $h$: the limit of the process cut off after $N$ generations. Unsampled sides are dropped ([`Planar.join`](../PhyloLean/BirthDeath/Forward/Planar.lean)) | [Harris 1963](../references.bib#harris1963) for non-explosion | [`bdsrTrunc_deficit`](../PhyloLean/BirthDeath/Forward/ProcessSA.lean): nothing is lost in the limit. [`bdsrExt_eq_bdsP0`](../PhyloLean/BirthDeath/Forward/SampleCountSA.lean): the probability of no sample is $p_0$ |
| [`bdsrLabelled`](../PhyloLean/BirthDeath/Forward/LabelledSA.lean) | On $n$ samples, the sampling ages and the sampled-ancestor tree, the $n$ labels assigned uniformly at random | [Gavryushkina et al. 2014](../references.bib#gavryushkina2014) | [`bdsrLabelled_univ`](../PhyloLean/BirthDeath/Forward/LabelledSA.lean); the choice of uniform labels is read |

**The functions.** [`bdsC1`](../PhyloLean/BirthDeath/SamplingFunctions.lean), [`bdsC2`](../PhyloLean/BirthDeath/SamplingFunctions.lean) and [`bdsP0`](../PhyloLean/BirthDeath/SamplingFunctions.lean) are $c_1 = \sqrt{(\lambda-\mu-\psi)^2 + 4\lambda\psi}$,
$c_2 = -(\lambda-\mu-2\lambda\rho-\psi)/c_1$ and $p_0(t)$ of [Stadler 2010](../references.bib#stadler2010). [`bdsG`](../PhyloLean/BirthDeath/SamplingFunctions.lean) is $g = 1/B^2$ with
$B(t) = e^{-c_1 t/2}(1 - c_2) + e^{c_1 t/2}(1 + c_2)$: the reciprocal of her $q$, so $g(0) = 1/4$ and
$p_1 = 4\rho g$. They need no comparison with a formula, being held by theorems: [`hasDerivAt_bdsP0`](../PhyloLean/BirthDeath/SamplingFunctions.lean) and
[`hasDerivAt_bdsG`](../PhyloLean/BirthDeath/SamplingFunctions.lean) prove their differential equations and [`bdsrExt_eq_bdsP0`](../PhyloLean/BirthDeath/Forward/SampleCountSA.lean) derives $p_0$ from the process.

**The densities and laws.**

| Definition | What it says | Compare with | Held by |
|---|---|---|---|
| [`saDens`](../PhyloLean/BirthDeath/SampledAncestors.lean), from [`saTip`](../PhyloLean/BirthDeath/SampledAncestors.lean), [`saTaxa`](../PhyloLean/BirthDeath/SampledAncestors.lean), [`saHeights`](../PhyloLean/BirthDeath/SampledAncestors.lean) | Given the origin $T$ and the ages $s$: $g(T) \prod_j \lambda g(x_j) \prod_{i \notin A} w(s_i) \prod_{a \in A} \psi(1-r)/2$, over branchings $j$, tips $i$ and sampled ancestors $a$, with $w(0) = 4\rho$ and $w(s) = \psi(r + (1-r)p_0(s))/g(s)$; $0$ unless every height is below $T$. A constant $2^{n-1}$ is left out | [Gavryushkina et al. 2014](../references.bib#gavryushkina2014), eq. (1); [Stadler 2010](../references.bib#stadler2010) | [`bdsrLaw_labelled`](../PhyloLean/BirthDeath/Forward/LabelledSA.lean): $2^{n-1}/n!$ times it is the density of the forward process, for $\lambda, \psi > 0$. BEAST 3 (up to $n!$) and RevBayes give this density, once the density of the ages is taken off |
| [`saPrior`](../PhyloLean/BirthDeath/SampledAncestors.lean) | Given the taxa, their ages and the origin: `saDens` normalised | [Gavryushkina et al. 2014](../references.bib#gavryushkina2014) | [`lintegral_bdsrLabelled_eq_saPrior`](../PhyloLean/BirthDeath/Forward/LabelledSA.lean): the conditional law of the tree given the ages |
| [`saRootPrior`](../PhyloLean/BirthDeath/SampledAncestorsRootAge.lean) | The same given the root age $R$ | [Gavryushkina et al. 2014](../references.bib#gavryushkina2014); [Heath et al. 2014](../references.bib#heath2014) | [`lintegral_bdsrRootLabelled_eq_saRootPrior`](../PhyloLean/BirthDeath/Forward/RootBridgeSA.lean): the conditional law for two lineages started at $R$ ([`bdsrRootLabelled`](../PhyloLean/BirthDeath/Forward/RootBridgeSA.lean)), both with samples. BEAST 3 and RevBayes give it in the same sense |
| [`fbdAgesDens`](../PhyloLean/BirthDeath/Forward/FBDGivenAges.lean), [`fbdAgesLaw`](../PhyloLean/BirthDeath/Forward/FBDGivenAges.lean) | The origin integrated out: $\int_0^\infty$ `saDens` $dT$ over the origins above every age, normalised. The prior on the origin is uniform on $(0, \infty)$, improper | Project; [Gernhard 2008](../references.bib#gernhard2008) does this for extant taxa | [`lintegral_fbdGivenTaxaLaw_ages`](../PhyloLean/BirthDeath/Forward/FBDGivenAges.lean): the conditional law, given the ages, of the forward process with that origin. No engine compared |
| [`fbdGivenTaxaLaw`](../PhyloLean/BirthDeath/Forward/FBDGivenTaxa.lean), from [`fbdTaxaMass`](../PhyloLean/BirthDeath/Forward/FBDTaxaMass.lean) | Given the extant taxa and the fossil taxa, the ages of the fossils random: the forward process from an origin uniform on $(0, \infty)$, the samples labelled uniformly at random, restricted to the trees in which these taxa are the extant ones, normalised | Project | Defined from the forward process. [`lintegral_fbdGivenTaxaLaw_ages`](../PhyloLean/BirthDeath/Forward/FBDGivenAges.lean): given the ages it is `fbdAgesLaw`. [`lintegral_fbdGivenTaxaLaw_tail`](../PhyloLean/BirthDeath/Forward/FBDGivenTaxa.lean): its density. Not a PhyloSpec binding |

**Extant taxa only.** The classical priors are written down with independent node heights, and tied to the process
by the theorems on the right.

| Definition | What it says | Compare with | Held by |
|---|---|---|---|
| [`bdPrior`](../PhyloLean/BirthDeath/Prior.lean), from [`bdF`](../PhyloLean/BirthDeath/Prior.lean), [`bdDepth`](../PhyloLean/BirthDeath/Prior.lean), [`iidPrior`](../PhyloLean/BirthDeath/IidHeights.lean) | Given $n$ and the origin $T$: ranked tree uniform, node heights independent with the density $\propto F'(x)/F(x)^2$ on $(0, T)$, $F(t) = 1 + \rho\lambda\int_0^t e^{(\lambda-\mu)u}du$ | [Yang and Rannala 1997](../references.bib#yang1997); [Gernhard 2008](../references.bib#gernhard2008); [Lambert and Stadler 2013](../references.bib#lambert2013); for $\lambda = \mu$, [Aldous and Popovic 2005](../references.bib#aldous2005) | [`bdPrior_eq_bdsLabelled`](../PhyloLean/BirthDeath/Forward/ExtantOnly.lean): it is the law of the labelled tree of the forward process at $\psi = 0$, given $T$ and $n$, for all rates, from the solution of the backward equations of [Kendall 1948](../references.bib#kendall1948) ([`edgeSolution_bd`](../PhyloLean/BirthDeath/Forward/ExtantOnly.lean)), $\lambda = \mu$ included. [`bdsLaw_count_psi_zero`](../PhyloLean/BirthDeath/Forward/ExtantOnly.lean): the probability of $n$ |
| [`bdRootPrior`](../PhyloLean/BirthDeath/RootAge.lean) | Given the root age $R$: the root at $R$, the $n - 2$ other heights as above on $(0, R)$ | [Gernhard 2008](../references.bib#gernhard2008); [Yang and Rannala 1997](../references.bib#yang1997) | [`bdPrior_eq_bind`](../PhyloLean/BirthDeath/RootAge.lean): it is `bdPrior` given its root height. RevBayes gives this density, as does BEAST with its `labeled` type; BEAST by default is off it by a constant in $n$ |
| [`yuleTaxaPrior`](../PhyloLean/BirthDeath/YuleTaxa.lean), [`bdTaxaPrior`](../PhyloLean/BirthDeath/BDTaxa.lean) | Given $n$ alone: a root height with the density [`bdRootReal`](../PhyloLean/BirthDeath/BDTaxa.lean), then `bdRootPrior` | [Gernhard 2008](../references.bib#gernhard2008); for $\lambda = \mu$, [Aldous and Popovic 2005](../references.bib#aldous2005) | [`bdTaxaPrior_eq_withDensity`](../PhyloLean/BirthDeath/BDTaxa.lean), [`bdTaxaPrior_yule`](../PhyloLean/BirthDeath/BDTaxa.lean), and BEAST for $\mu < \lambda$, exactly with its `labeled` type; for $\mu \ge \lambda$ no engine was compared. [`lintegral_bdTaxaPrior_origin`](../PhyloLean/BirthDeath/Forward/BDTaxaOrigin.lean), [`lintegral_yuleTaxaPrior_origin`](../PhyloLean/BirthDeath/Forward/BDTaxaOrigin.lean): for $n \ge 2$ it is the forward process given $n$, the origin uniform on $(0, \infty)$ and integrated out |

## Substitution models and the likelihood

| Definition | What it says | Compare with | Held by |
|---|---|---|---|
| [`IsRateMatrix`](../PhyloLean/Substitution/RateMatrix.lean), [`transition`](../PhyloLean/Substitution/RateMatrix.lean) | Nonnegative off the diagonal, rows summing to $0$; $P(t) = e^{tQ}$, Mathlib's exponential | [Norris 1997](../references.bib#norris1997) | [`isRateMatrix_iff`](../PhyloLean/Substitution/RateMatrix.lean): these are exactly the $Q$ with every $P(t)$ stochastic |
| [`OrientedTimeTree.partialLik`](../PhyloLean/Substitution/Likelihood.lean), [`OrientedTimeTree.likelihood`](../PhyloLean/Substitution/Likelihood.lean) | Felsenstein's pruning, with branch lengths the differences of heights, and the root state drawn from $\pi$ | [Felsenstein 1981](../references.bib#felsenstein1981) | [`chainPMF_map_leafState`](../PhyloLean/Substitution/TreeChain.lean): it is the law of the tip states of the chain on the tree ([`chainPMF`](../PhyloLean/Substitution/TreeChain.lean)). For F81, checked by brute force |
| [`phyloCTMC`](../PhyloLean/Spec/Bindings.lean) | Independent sites; the probability of an alignment is the product of its site likelihoods | [Felsenstein 1981](../references.bib#felsenstein1981) | [`sum_seqLik`](../PhyloLean/Substitution/Posterior.lean): they sum to one over alignments |
| [`revQ`](../PhyloLean/Spec/SubstitutionModels.lean) | $Q_{ij} = R_{ij}\pi_j/\beta$ for $i \ne j$, $\beta$ such that the mean rate $-\sum \pi_i Q_{ii}$ is $1$ | [Tavaré 1986](../references.bib#tavare1986) | [`revQ_stationary`](../PhyloLean/Spec/SubstitutionModels.lean), [`meanRate_revQ`](../PhyloLean/Spec/SubstitutionModels.lean) |
| [`hkyExch`](../PhyloLean/Spec/SubstitutionModels.lean), [`gtrExch`](../PhyloLean/Spec/SubstitutionModels.lean), [`onesExch`](../PhyloLean/Spec/SubstitutionModels.lean) | States $0, 1, 2, 3$ are A, C, G, T. $\kappa$ for A↔G and C↔T; six rates in the order AC, AG, AT, CG, CT, GT; all ones for JC69 and F81 | [Hasegawa et al. 1985](../references.bib#hasegawa1985); [Kimura 1980](../references.bib#kimura1980); [Tavaré 1986](../references.bib#tavare1986) | Reading. The order of the letters is invisible to every theorem |
| [`mkQ`](../PhyloLean/Spec/SubstitutionModels.lean) | $r/(K-1)$ off the diagonal | [Lewis 2001](../references.bib#lewis2001) | [`meanRate_mkQ`](../PhyloLean/Spec/SubstitutionModels.lean) |
| [`gyExch`](../PhyloLean/Spec/Codon.lean), [`universalCode`](../PhyloLean/Spec/Codon.lean) | For codons one change apart, $\kappa$ if a transition times $\omega$ if the amino acid changes; else $0$ | [Goldman and Yang 1994](../references.bib#goldman1994) | Reading; the code is checked against NCBI's table |
| [`wagExchTable`](../PhyloLean/Spec/AminoAcid.lean), [`jttExchTable`](../PhyloLean/Spec/AminoAcid.lean), [`lgExchTable`](../PhyloLean/Spec/AminoAcid.lean), [`pamlIndex`](../PhyloLean/Spec/AminoAcid.lean) | PAML's tables as integers, and the reordering to A, C, D, …, Y | [Whelan and Goldman 2001](../references.bib#whelan2001); [Jones et al. 1992](../references.bib#jones1992); [Le and Gascuel 2008](../references.bib#le2008) | Reading: data, generated from PAML's files |

**Rates.** A site rate multiplies every branch length at its site ([`ratesLik`](../PhyloLean/Substitution/SiteRateLaw.lean)). The discretised
gamma [`gammaRates`](../PhyloLean/Substitution/DiscreteGamma.lean) has $K$ equal classes, each with its **mean** as its rate, not its median
([Yang 1994](../references.bib#yang1994)); with invariant sites [`gammaInvRates`](../PhyloLean/Substitution/SiteRateLaw.lean) divides the others by $1 - p$. Both have mean one:
[`isRateMixture_gammaRates`](../PhyloLean/Substitution/DiscreteGamma.lean), [`isRateMixture_gammaInv`](../PhyloLean/Substitution/SiteRateLaw.lean). A branch rate multiplies the length of the branch above a clade
([`TimeTree.rateLik`](../PhyloLean/Substitution/BranchRates.lean)); [`cladeIndex`](../PhyloLean/Substitution/BranchRates.lean) and [`vecRates`](../PhyloLean/Substitution/BranchRates.lean) say which entry of the vector goes with which clade, by size and
then colexicographically in the order of the taxa.

**Traits.** [`bmCovMat`](../PhyloLean/Spec/PhyloBM.lean) is the length of the path from the root that two tips share, each branch
times its rate ([Felsenstein 1973b](../references.bib#felsenstein1973b)); [`ouCovMat`](../PhyloLean/Spec/PhyloOU.lean), [`ouMean`](../PhyloLean/Spec/PhyloOU.lean) and [`ouStatCovMat`](../PhyloLean/Spec/PhyloOU.lean) are the
Ornstein–Uhlenbeck moments ([Hansen 1997](../references.bib#hansen1997); [Butler and King 2004](../references.bib#butler2004)). [`phyloBM`](../PhyloLean/Spec/PhyloBM.lean) and [`phyloOU`](../PhyloLean/Spec/PhyloOU.lean) are the
normal laws with these moments.

## Scalar and vector distributions

Mathlib's own densities, restricted to the domain: [`normal`](../PhyloLean/Spec/Continuous.lean), [`gammaDist`](../PhyloLean/Spec/Continuous.lean) (shape and **rate**),
[`exponential`](../PhyloLean/Spec/Continuous.lean) (rate), [`betaDist`](../PhyloLean/Spec/Continuous.lean), [`cauchy`](../PhyloLean/Spec/Continuous.lean), [`poisson`](../PhyloLean/Spec/Discrete.lean), [`binomialDist`](../PhyloLean/Spec/Discrete.lean) and [`geometric`](../PhyloLean/Spec/Discrete.lean) (failures before the first
success). Written here, with normalisation proved here: [`logNormal`](../PhyloLean/Spec/Continuous.lean), [`uniform`](../PhyloLean/Spec/Continuous.lean), [`bernoulli`](../PhyloLean/Spec/Discrete.lean),
[`categorical`](../PhyloLean/Spec/Discrete.lean) (values from $1$), [`discreteUniform`](../PhyloLean/Spec/Discrete.lean), [`multinomialDist`](../PhyloLean/Spec/Discrete.lean), [`multivariateNormal`](../PhyloLean/Spec/Vector.lean)
([`mvnPDFReal`](../PhyloLean/Spec/Vector.lean)) and [`dirichlet`](../PhyloLean/Spec/Vector.lean) ([`dirichletPDFReal`](../PhyloLean/Spec/Vector.lean)), with truncation, offsets, mixtures and
independent copies. For these, compare the density in the navigator with a textbook, and check the
parametrisation: the standard deviation, not the variance; the rate, not the scale.

## The bindings

A binding attaches a PhyloSpec name to one of the laws above. Reading one is checking three
things: that the arguments go where their names say, since every rate is a real number and Lean
cannot tell $\lambda$ from $\mu$; that the domains are right; and **which law it is**. The last is where a
reader is most likely to disagree:

| PhyloSpec | Binding | Law |
|---|---|---|
| `Coalescent` | [`coalescent`](../PhyloLean/Spec/Bindings.lean), [`exponentialCoalescent`](../PhyloLean/Spec/PopulationFunctions.lean), … | `treePrior`, `coalescentCond`; ages given |
| `Yule`, `BirthDeath` with `taxa` | [`yule`](../PhyloLean/Spec/Bindings.lean), [`birthDeathTaxa`](../PhyloLean/Spec/Bindings.lean) | given $n$, origin integrated out |
| `Yule`, `BirthDeath` with `rootAge` | [`yuleRootAge`](../PhyloLean/Spec/Bindings.lean), [`birthDeathRootAge`](../PhyloLean/Spec/Bindings.lean) | given $n$ and the root age |
| `FossilizedBirthDeath` with `rootAge` | [`fbdGivenAges`](../PhyloLean/Spec/Bindings.lean) | `saRootPrior` at $r = 0$, given the taxa **and their ages** |
| `FossilizedBirthDeath` with `taxa` | [`fbdGivenAgesTaxa`](../PhyloLean/Spec/Bindings.lean) | `fbdAgesLaw` at $r = 0$, the same, with an extant taxon |

The [navigator](https://codephylo.github.io/phylolean/navigator.html) shows each binding with its
argument types, its law and its density, the formula generated from the statement of a proved
theorem. [`ofDivTurnover`](../PhyloLean/Spec/Bindings.lean) is $\lambda = d/(1-\varepsilon)$, $\mu = \varepsilon\lambda$
([`ofDivTurnover_spec`](../PhyloLean/Spec/Bindings.lean)).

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

The guarantee for exponential growth at a negative rate is of another kind. The density is divided by
the probability $Z$ that the coalescent completes, and the program,
[`logExponentialCoalescentNegS`](../PhyloLean/Exec/CompletionStable.lean), sums part of an infinite series: it returns $v$ and
$\delta$, and the theorem says that the log-density is in $[v - e^\delta, v]$, not that it is $v$. How small
$e^\delta$ is has to be read from the value returned; no theorem bounds it. The program with an equality,
[`exponentialCoalescent_dens_eq_of_neg`](../PhyloLean/Exec/CompletionCorrect.lean), is accurate in floating point for small trees only.

No theorem covers rounding in floating point, the Newick reader and the parsing of
sequences. See [reference densities](reference-densities.md).

## Not covered

- **The multispecies coalescent** ([`SpeciesTree`](../PhyloLean/MultiSpecies/Model.lean), [`msc`](../PhyloLean/MultiSpecies/Model.lean)). No binding uses it and
  no engine was compared. The type does not require the species tree to be well formed. Its anchors are
  [`msc_threeSpecies`](../PhyloLean/MultiSpecies/ThreeSpecies.lean), the classical $1 - \frac{2}{3}e^{-t}$, and [`msc_leaf_univ`](../PhyloLean/MultiSpecies/Model.lean).
- **Coalescent point processes** ([`cppTree`](../PhyloLean/PointProcess/Basic.lean)). Studied for themselves; no prior is defined by them.
- **Tree moves and Markov chain Monte Carlo** ([`stepKernel`](../PhyloLean/CoalescentSPR/Kernel.lean), [`NNI`](../PhyloLean/TreeTopology/NNI.lean), [`RNNI`](../PhyloLean/TreeTopology/RNNI.lean) and the rest). They say how to
  sample a law, not what it is: a wrong definition there would not change any density above.

## Known soft spots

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
   `SABirthDeathModel(conditionOnFossilAges)` of CompEvol/sampled-ancestors#31, built from its branch,
   agrees with it, and the check takes it up when that option is released. The same holds of the law
   given the numbers of extant and fossil taxa and `SABirthDeathModel(conditionOnExtantAndFossilCounts)`.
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
9. *Conditioning on coalescence.* For a bounded intensity, [`coalescentCond`](../PhyloLean/Coalescent/PopulationDensity.lean) divides by $Z < 1$; BEAST
    and RevBayes do not.
10. *The order of the branch rates*, [`cladeIndex`](../PhyloLean/Substitution/BranchRates.lean), needs an order on the taxa, and PhyloSpec fixes
    none. With independent and identically distributed rates it makes no difference.
11. *Labels are uniform* over the samples, extant and fossil together.

**Where a reader may stumble.**

12. *Dummy heights.* In a [`SATree`](../PhyloLean/BirthDeath/SampledAncestors.lean) the tip of a sampled ancestor is at $s_a - 1$, which may be
    negative, and means nothing. The type also contains pairs that are no tree at all; the measures give them
    mass zero, and [`SATree.IsLegal`](../PhyloLean/BirthDeath/OrientedSA.lean) says which are meant. A
    `TimeTree` may have only some of the taxa as tips; the priors charge only those with all of them.
    Node heights are distinct, so at tied fossil ages, which have probability $0$ under the process, the trees with two
    sampled ancestors of one age get no mass: the fossilized birth-death laws are specified for distinct fossil ages,
    and at a tie the library's law is a convention, not the limit of its neighbours. The reference programs and BEAST
    evaluate the recursion there, which gives the limit; no theorem covers a tie.
13. *Factors of two.* Bindings and their formulas are on unoriented trees; samplers store oriented ones, and the
    reference log-density is on those. The densities differ by $2^{n-1}$. In the oriented space a sampled ancestor may be on either side, a convention of storage: in the
    forward process ([`Planar.sa`](../PhyloLean/BirthDeath/Forward/ProcessSA.lean)) it is always on the left.
14. *Missing constants.* [`saDens`](../PhyloLean/BirthDeath/SampledAncestors.lean) leaves out $2^{n-1}$, and [`bdsG`](../PhyloLean/BirthDeath/SamplingFunctions.lean) has $g(0) = 1/4$ with the $4$ in
    [`saTip`](../PhyloLean/BirthDeath/SampledAncestors.lean). They cancel in every normalised law. Do not read `saDens` as a density of anything by itself.
15. *Values outside the domain.* [`treeOfGen`](../PhyloLean/Coalescent/TreeLaw.lean) returns a one-tip tree for a matrix that is not a tree's;
    [`vecRates`](../PhyloLean/Substitution/BranchRates.lean) and [`skySize`](../PhyloLean/Spec/ClassicSkyline.lean) return $1$ past the end; a law with a normaliser of $0$ or $\infty$ would be the zero measure.
    Theorems exclude each where it would matter: [`ae_treePrior`](../PhyloLean/Coalescent/TreeLaw.lean), [`isProbabilityMeasure_saPrior`](../PhyloLean/BirthDeath/SampledAncestors.lean),
    [`fbdAgesNorm_pos`](../PhyloLean/BirthDeath/Forward/FBDGivenAges.lean).
    At $\lambda = \mu$, $\psi = 0$, $c_1 = 0$ and [`bdsG`](../PhyloLean/BirthDeath/SamplingFunctions.lean) is the constant $1/4$ ([`bdsG_self`](../PhyloLean/BirthDeath/Forward/ExtantOnly.lean)), so [`bdsPrior`](../PhyloLean/BirthDeath/Sampling.lean) is not
    the law of the process there; [`bdPrior`](../PhyloLean/BirthDeath/Prior.lean) is, from Kendall's functions [`bdP0`](../PhyloLean/BirthDeath/Forward/ExtantOnly.lean) and [`bdG`](../PhyloLean/BirthDeath/Forward/ExtantOnly.lean).
16. *Time and age.* Heights and ages increase into the past. Growth rates are forward in time, so
    $g > 0$ gives a size that decreases with age.
17. *Names.* PhyloSpec's `expansionPopulationFunction` is a plateau, [`SizeFun.exponentialPlateau`](../PhyloLean/Coalescent/PopulationFunction.lean); Expansion as BEAST X
    has it is [`SizeFun.exponentialAsym`](../PhyloLean/Coalescent/PopulationFunction.lean). [`jukesCantor`](../PhyloLean/Substitution/Models.lean) is not scaled to rate one; [`jc69QM`](../PhyloLean/Spec/SubstitutionModels.lean) is.
