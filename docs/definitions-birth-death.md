# Birth-death processes: the definitions to check

The definitions behind the birth-death tree priors: the forward process with sampling through time,
the functions of its density, the sampled-ancestor and fossilized birth-death laws, and the
classical priors on extant taxa. The trees, the reference measures and the bindings are on the
[tree priors](definitions-tree-priors.md) page.
[The definitions to check](definitions.md) says how to read the tables and the Lean, and has the
[known soft spots](definitions.md#known-soft-spots) of every page.

## The forward process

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

## Soft spots of this page

Of the [known soft spots](definitions.md#known-soft-spots), items 2, 5, 7, 8, 11, 12, 14 and 15 are
about the definitions of this page.
