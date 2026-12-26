# Tree priors: the definitions

The definitions common to the tree priors: the trees, the measures a density is taken against, the
reference log-density, and the bindings that attach PhyloSpec's names to the laws. The processes
are on pages of their own: [the coalescent](definitions-coalescent.md) and
[birth-death processes](definitions-birth-death.md).
[The definitions](definitions.md) page says how to read the tables and the Lean, and has the
[known weaknesses](definitions.md#known-weaknesses) of every page.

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
| [`OrientedSATree`](../PhyloLean/BirthDeath/OrientedSA.lean), [`OrientedSATree.forget`](../PhyloLean/BirthDeath/OrientedSA.lean) | The trees an engine stores, and the space of a model that tells the two children of a node apart: labelled oriented trees on all the taxa, a sampled ancestor written as a leaf at the height of its parent; and the map that forgets left and right | [Gavryushkina et al. 2014](../references.bib#gavryushkina2014) | [`OrientedSATree.ncard_fibre`](../PhyloLean/BirthDeath/OrientedSA.lean): each tree has $2^{n-1}$ orientations, nodes of sampled ancestors included |

The word topology is used for [`TreeTopology`](../PhyloLean/TreeTopology/Basic.lean), the set of clusters of a rooted binary tree. No
tree prior here is a law on topologies alone.

## Reference measures

"Integrates to one" means one over these. The ages $s$ of the taxa are given, not random.

| Definition | What it says | Compare with | Held by |
|---|---|---|---|
| [`refMeasure`](../PhyloLean/Coalescent/TreeDensity.lean) | On time-trees with tips at the ages $s$: for each labelled ranked tree, Lebesgue measure $dx_0 \cdots dx_{n-2}$ on the node heights in order of rank, where they are valid for $s$; summed over ranked trees. Taken on unoriented trees, with no factor for symmetry | Project; the convention of BEAST's coalescent priors | [`treePrior_eq_withDensity`](../PhyloLean/Coalescent/TreeDensity.lean): against it, the coalescent, built from exponential clocks without it, has the textbook density. A wrong factor would show there. [`ae_sampledAt_refMeasure`](../PhyloLean/Coalescent/Support.lean): its trees have tips at $s$ |
| [`saRef`](../PhyloLean/BirthDeath/SampledAncestors.lean) | On sampled-ancestor trees: for each set $A$ and each ranked tree that can carry it ([`FitsAncestors`](../PhyloLean/BirthDeath/SampledAncestors.lean)), the point mass at $s_a$ for the height of the parent of $a \in A$ and Lebesgue measure for every other height; summed over $A$ and ranked trees. The pieces have $n - 1 - \lvert A \rvert$ dimensions | Project | [`saFiberRef_empty`](../PhyloLean/BirthDeath/SampledAncestors.lean): for $A = \varnothing$ it is `refMeasure`. For other $A$ only its product with the density is held: see [weaknesses](definitions.md#known-weaknesses) |
| [`saRootRef`](../PhyloLean/BirthDeath/SampledAncestorsRootRef.lean) | The same with the root at $R$: the root is a branching, never a sampled ancestor, and the measure is on the heights below it | Project | [`saRootPrior_eq_withDensity`](../PhyloLean/BirthDeath/SampledAncestorsRootRef.lean) and the forward derivation on the [birth-death](definitions-birth-death.md) page, as for `saRef` |
| [`orientedSARef`](../PhyloLean/BirthDeath/OrientedSARef.lean), [`orientLaw`](../PhyloLean/BirthDeath/OrientedSARef.lean) | On oriented trees: the sum over the $2^{n-1}$ orientations of the image of `saRef`; and a law with its orientation drawn uniformly | Project | [`orientLaw_withDensity`](../PhyloLean/BirthDeath/OrientedSARef.lean): densities are divided by $2^{n-1}$. [`OrientedSATree.map_forget_orientLaw`](../PhyloLean/BirthDeath/OrientedSARef.lean): forgetting the orientation gives the law back |
| [`bdsTipRef`](../PhyloLean/BirthDeath/Forward/Labelled.lean) | For a random sampling age: $\delta_0$ plus Lebesgue measure on $(0, \infty)$ | Project; $\rho$ and $\psi$ enter as weights | [`bdsrLaw_labelled`](../PhyloLean/BirthDeath/Forward/LabelledSA.lean) |

**The reference log-density.** The tree densities on this page are on unoriented trees, where the
process gives them and the literature writes them. The reference log-density of a tree prior, here
and on every page of the site, is the log of that density, which integrates to one over labelled
unoriented trees: the trees a sampler's tree moves sample, the stored left and right of a node not
being sampled uniformly. On labelled oriented trees the same law with its orientation uniform has
the density on this page over $2^{n-1}$, which integrates to one against
`orientedSARef` ([`PSDistribution.oriented`](../PhyloLean/Spec/Oriented.lean),
[`PSDistribution.oriented_dens`](../PhyloLean/Spec/Oriented.lean)): the form to compare with a model that tells the
two children of a node apart. Where this page says that an engine gives a
density written here, the engine's value is the reference; the
[tree priors by engine](https://codephylo.github.io/phylolean/tree-priors.html) page has each engine as a multiple of it.

## The bindings

A binding attaches a PhyloSpec name to one of the laws of the [coalescent](definitions-coalescent.md) and
[birth-death](definitions-birth-death.md) pages. Reading one is checking three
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

## Weaknesses of this page

Of the [known weaknesses](definitions.md#known-weaknesses), items 2, 7, 8, 11, 12, 14, 15 and 19 are
about the definitions of this page.
