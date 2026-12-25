# The coalescent: the definitions

The definitions behind the coalescent tree priors: the process built from exponential clocks, its
law on trees, the population functions, and the classic skyline. The trees, the reference measure
and the bindings are on the [tree priors](definitions-tree-priors.md) page.
[The definitions](definitions.md) page says how to read the tables and the Lean, and has the
[known weaknesses](definitions.md#known-weaknesses) of every page.

## The process and its law

| Definition | What it says | Compare with | Held by |
|---|---|---|---|
| [`clocks`](../PhyloLean/Probability/Clocks.lean), [`ring`](../PhyloLean/Probability/Clocks.lean) | Independent exponential variables of mean one; a clock started at $a$ with the variable $x$ rings at $\Lambda^{-1}(\Lambda(a) + x)$ | [Griffiths and Tavaré 1994](../references.bib#griffiths1994) | [`ring_constRate`](../PhyloLean/Probability/Clocks.lean): at constant size $\theta$ it rings at $a + \theta x$ |
| [`firstPair`](../PhyloLean/Coalescent/Genealogy.lean), [`step`](../PhyloLean/Coalescent/Genealogy.lean), [`run`](../PhyloLean/Coalescent/Genealogy.lean) | From a set of lineages, every pair has a clock, started when both are present; the first to ring merges; repeat with fresh clocks | [Kingman 1982a](../references.bib#kingman1982a); [Rodrigo and Felsenstein 1999](../references.bib#rodrigo1999) for dated tips | The next row. Also [`samplingConsistency`](../PhyloLean/Coalescent/SamplingConsistency.lean): removing a taxon leaves the coalescent of the rest |
| [`treePrior`](../PhyloLean/Coalescent/TreeLaw.lean) | The law of the tree after $n - 1$ such steps from the taxa at the ages $s$. Two lineages merge at the rate $\Lambda'(t)$, which is $1/N(t)$, not $2/N(t)$ | [Kingman 1982a](../references.bib#kingman1982a); [Drummond et al. 2002](../references.bib#drummond2002) | [`treePrior_map_ranked_waits`](../PhyloLean/Coalescent/Kingman.lean), Kingman's theorem: ranked tree uniform, waits independent exponential with rates $\binom{k}{2}/\theta$. [`treePrior_eq_withDensity`](../PhyloLean/Coalescent/TreeDensity.lean) with [`treeDens_eq_intervals`](../PhyloLean/Spec/Display.lean): the density is $\theta^{-(n-1)} \exp(-\frac{1}{\theta}\sum_i \binom{k_i}{2}(\tau_{i+1} - \tau_i))$. BEAST 3, BEAST X and RevBayes give this density |
| [`SizeFun`](../PhyloLean/Coalescent/PopulationFunction.lean), [`SizeFun.intensity`](../PhyloLean/Coalescent/PopulationFunction.lean) | A population size $N(u)$ at ages $u \ge 0$: measurable, bounded away from $0$ on bounded intervals, continuous but for countably many ages. Its intensity is $\int_0^t du/N(u)$ | [Griffiths and Tavaré 1994](../references.bib#griffiths1994); [Griffiths and Tavaré 1998](../references.bib#griffiths1998), eq. (2.1) | [`treePrior_eq_withDensity_pop`](../PhyloLean/Coalescent/PopulationDensity.lean): the density in terms of $N$ and its intensity |
| [`coalescentCond`](../PhyloLean/Coalescent/PopulationDensity.lean) | The law bound for a size $N$: the density divided by its mass $Z$, the probability that all lineages coalesce. $Z = 1$ unless the intensity is bounded | The coalescent given that all lineages coalesce; where $Z < 1$ no engine compared divides by it | [`tendsto_coalescentCond`](../PhyloLean/Coalescent/PopulationDensity.lean): it is the limit of the coalescent conditioned to finish by $T$. [`coalescentCond_eq_treePrior`](../PhyloLean/Coalescent/PopulationDensity.lean): nothing changes when $Z = 1$. [`popNorm_eq_one_iff`](../PhyloLean/Coalescent/PopulationRecursion.lean) |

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

## Weaknesses of this page

Of the [known weaknesses](definitions.md#known-weaknesses), items 14, 15 and 16 are about the
definitions of this page. The division by $Z$ in [`coalescentCond`](../PhyloLean/Coalescent/PopulationDensity.lean), which no engine compared makes, is
not among them: see [where the engines differ from the law](definitions.md#where-the-engines-differ-from-the-law).
