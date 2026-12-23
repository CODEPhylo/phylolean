# References

Where the classical results proved in this library were first stated or proved. Each row names
the Lean statement and the original source; a later source is added where it gives the form proved
here (for instance with dated tips, or on general state spaces). Results with no row here are not
classical, or are the formal scaffolding (measurability, reference measures, kernels in the
parameters) that the literature leaves implicit.

The proofs here are not transcriptions of the originals. Where the statement differs from the
source (a more general time change, sampling times, a measure-theoretic setting), the note says so.

## Combinatorics of trees

| Result | Lean | Source | Note |
|---|---|---|---|
| `(2n - 3)!!` rooted binary topologies on `n` labelled tips | `TreeTopology.card_topologiesOn` | Schröder 1870; Cavalli-Sforza and Edwards 1967a, 1967b; Felsenstein 1978 | proved by grafting a new tip beside one of the `2n - 1` clusters, the usual induction |
| `n!(n - 1)!/2^(n - 1)` ranked trees (labelled histories) on `n` tips | `TimeTree/Ranked` | Edwards 1970; Harding 1971 | |
| each ranked tree has `2^(n - 1)` orientations; `n!(n - 1)!` oriented ranked trees | `TimeTree/OrientedCount` | Harding 1971 | |
| a rooted tree is its set of clusters, a laminar family (hierarchy) with `2n - 1` members | `TreeTopology/Basic`, `Coalescent/Laminar` | Buneman 1971; Semple and Steel 2003 | |
| a time-tree is determined by its matrix of coalescence heights, an ultrametric | `TimeTree/Basic`, `PointProcess.cppGen` | Johnson 1967; Semple and Steel 2003 | ultrametrics and hierarchies |
| the Robinson–Foulds distance is a metric | `rf_self`, `rf_comm`, `rf_eq_zero_iff`, `rf_triangle` | Robinson and Foulds 1981 | rooted (cluster) version |
| NNI connects all topologies on the same tips | `TreeTopology/NNI` | Robinson 1971; Li, Tromp and Zhang 1996 | Robinson's result is for unrooted trees; the rooted moves here are rotations and swaps |
| SPR moves and the distances they induce | `TreeTopology/SPR` | Allen and Steel 2001; Bordewich and Semple 2005 | |
| any two rooted topologies on `n` tips are at SPR distance at most `n - 2` | `spr_diameter` | Allen and Steel 2001 | by removing a tip of a cherry of the target; the better bound below about 430 tips |
| an agreement forest with `m` parts besides the root part gives at most `m` rooted SPRs | `AF.within_spr_of_isAF` | Bordewich and Semple 2005; Atkins and McDiarmid 2019 | the induction of Atkins and McDiarmid's Lemma 2.2: merge into the root part the part whose lowest common ancestor in the target is highest |
| the rooted SPR diameter is `n - Θ(√n)`; at most `n - √n/(6√3)` moves | `spr_diameter_sqrt` | Ding, Grünewald and Humphries 2011; Atkins and McDiarmid 2019 | the explicit constant of Atkins and McDiarmid (pieces of each tree, a matching of pairs of tips sharing a piece in both); only the upper bound |
| two rooted topologies on `n` tips are at NNI distance at most `n ⌈log₂ n⌉ + 3n` | `nni_diameter_log` | Li, Tromp and Zhang 1996 | their `n log₂ n + O(n)` is for unrooted trees; here rooted, by a balanced tree and merge sort of caterpillars; only the upper bound |
| the number of rankings of a rooted topology is `(n - 1)!` over the product of the hook lengths | `card_rankedTree_topology` | Knuth 1973; Steel 2016 | the hook-length formula for the linear extensions of a rooted tree, applied to its interior vertices |
| the ranked NNI (RNNI) graph on ranked trees is connected | `RankedTree.rnni_connected` | Gavryushkin, Whidden and Matsen 2018 | connected by interchanges alone, without rank swaps |
| time-trees with the uniform metric on their matrices; the topology is locally constant | `TimeTreeOn`, `TimeTreeOn.isLocallyConstant_topology` | Gavryushkin and Drummond 2016 | a plain metric, not the geodesic geometry of t-space, in which trees of different topologies are glued along faces where heights meet |

## Markov chains and Monte Carlo

| Result | Lean | Source | Note |
|---|---|---|---|
| the Metropolis–Hastings kernel is reversible with respect to its target | `isReversible_mhKernel` | Metropolis et al. 1953; Hastings 1970; Tierney 1998 | Tierney gives the general state space form proved here |
| a proposal in detailed balance with the target (Gibbs, heat bath) is always accepted | `mhMove_eq_of_detailedBalance` | Geman and Geman 1984; Chib and Greenberg 1995 | |
| mixtures and cycles of kernels that leave `π` invariant leave it invariant; mixtures of reversible kernels are reversible | `isReversible_mixKernel`, `invariant_mixKernel`, `invariant_comp` | Tierney 1994 | |
| a proposal reversible with respect to the prior, accepted with the likelihood ratio, is reversible with respect to the posterior | `isReversible_lrKernel`, `isReversible_lrKernel_posterior` | Tierney 1998; Cotter et al. 2013 | |
| reversibility makes the transition operator self-adjoint in `L²(π)` | `integral_mul_kernelOp_comm` | Kelly 1979 | standard |
| Dirichlet form identity; a Poincaré inequality gives `L²` contraction and a mixing time from a warm start | `dirichletForm_eq`, `l2_contraction`, `tv_law`, `mixing_time_law` | Diaconis and Stroock 1991; Lovász and Simonovits 1993; Levin and Peres 2017 | textbook form; the warm start bound in terms of the density `M` |
| memorylessness of exponential clocks; the first of several independent clocks | `Probability/Clocks`, `Probability/FirstRing` | Norris 1997 | standard |

## Substitution models and the likelihood

| Result | Lean | Source | Note |
|---|---|---|---|
| a rate matrix generates a stochastic semigroup `exp(tQ)`, and every such semigroup arises so | `transition_mem_rowStochastic`, `isRateMatrix_iff` | Norris 1997 | finite state spaces |
| detailed balance gives a stationary distribution; stationarity and reversibility read off `P t` | `stationary_of_detailedBalance`, `Substitution/Stationary` | Kelly 1979 | |
| Jukes–Cantor model and its transition probabilities | `jukesCantor`, `transition_jukesCantor` | Jukes and Cantor 1969 | on any number of states |
| Kimura's two-parameter model | `k80` | Kimura 1980 | |
| equal-input model (F81) and its transition probabilities | `f81`, `transition_f81` | Felsenstein 1981 | |
| HKY model | `hky` | Hasegawa, Kishino and Yano 1985 | |
| Tamura–Nei model | `tn93` | Tamura and Nei 1993 | |
| general time-reversible model | `gtr` | Lanave et al. 1984; Tavaré 1986 | |
| the likelihood is the sum over labellings of the interior vertices, computed by pruning; it is the law of the tip states under the substitution process on the tree | `partialLik_eq_sum`, `likelihood_eq_sum`, `chainPMF_map_leafState` | Felsenstein 1973a; Felsenstein 1981 | |
| the pulley principle: under reversibility the likelihood does not depend on the position of the root | `pulley`, `blLik_eq_of_reroot`, `likelihood_eq_of_reroot` | Felsenstein 1981 | |
| a molecular clock makes the root identifiable | `clockCherry_lik_strictAnti` | Felsenstein 1981; Huelsenbeck, Bollback and Levine 2002 | the statement here (F81, two dated tips) is a particular case |
| gamma-distributed rates across sites, discretised into `K` equal-probability classes with their means as rates | `Substitution/DiscreteGamma` | Yang 1994 | |
| a proportion of invariant sites combined with gamma rates | `IsRateMixture.withInvariant` | Gu, Fu and Li 1995 | |
| the Mk model: `K` states, every change at the same rate | `mkQ`, `phyloCTMCMk` | Lewis 2001 | scaled to the expected rate `rate`, as in PhyloSpec's BEAST X tests |
| the codon model: single-nucleotide changes between sense codons at `κ^{ts} ω^{ns} π_j` | `phyloCTMCGY94` (`Spec/Codon`) | Goldman and Yang 1994 | the M0 form, with the 61 codon frequencies free and the rate matrix scaled to one expected substitution per unit time, as in BEAST |
| the empirical amino-acid models WAG, JTT and LG | `phyloCTMCWAG`, `phyloCTMCJTT`, `phyloCTMCLG` and their `Model` forms (`Spec/AminoAcid`) | Whelan and Goldman 2001; Jones, Taylor and Thornton 1992; Le and Gascuel 2008 | the tables are PAML's; BEAST's WAG and JTT tables differ (CODEPhylo/phylospec#221) |
| branch rates multiply the durations of the branches; the uncorrelated relaxed clock, rates independent and identically distributed across branches | `rateLik` (`Substitution/BranchRates`), `relaxedClock` (`Spec/Combinators`) | Thorne, Kishino and Painter 1998; Drummond, Ho, Phillips and Rambaut 2006 | Thorne et al. for rates times durations (their rates are autocorrelated); Drummond et al. for independent rates, lognormal here; a branch is named by its clade, so the law does not depend on an order of the branches |

## The coalescent

| Result | Lean | Source | Note |
|---|---|---|---|
| the coalescent: each pair of lineages merges at rate `1/N` | `Coalescent/Prior`, `treePrior` | Kingman 1982a; Kingman 1982b | |
| sampling consistency: removing a lineage leaves the coalescent of the rest | `Coalescent/SamplingConsistency` | Kingman 1982a | |
| the ranked tree and the waiting times are independent, the ranked tree uniform and the waits independent exponentials | `treePrior_map_ranked_waits`, `indepFun_ranked_waits` (`Coalescent/Kingman`) | Kingman 1982a, Theorem 1 (p. 237) | for a constant size and every tip sampled at one time; Kingman states it for the jump chain and the death process of the `n`-coalescent, here it is a theorem about the process built from independent clocks on the pairs |
| every history has probability `∏ 1/C(n - j, 2)`; the coalescent is uniform on ranked trees | `Coalescent/HistoryLaw`, `Coalescent/RankedLaw` | Kingman 1982a; Tavaré 1984 | |
| the density of the coalescent, `∏ (1/θ) exp(-C(k, 2) Δt / θ)` | `Coalescent/Density`, `Coalescent/DensityTree`, `stepDens_eq_lineages` | Kingman 1982a; Tavaré 1984 | |
| the coalescent with dated tips and its density | `treePrior`, `treePrior_eq_withDensity` | Rodrigo and Felsenstein 1999; Drummond et al. 2002 | |
| a varying population size as a time change `Λ = ∫ 1/N`, and the density `Λ'(σ) exp(-…)` | `Coalescent/VaryingDensity`, `treePrior_eq_withDensity_var`, `treePrior_eq_map` | Kingman 1982b (p. 31); Slatkin and Hudson 1991; Griffiths and Tavaré 1994; Griffiths and Tavaré 1998, eq. (2.1) | Kingman's is a remark at the end of his Section 2, in discrete generations: each generation takes the time `1/N`. Griffiths and Tavaré (1998), eq. (2.1), state the time change for the number of lineages, `A_n^ν(t) = A_n(∫₀ᵗ ν(u) du)`; here it is for the whole tree, with dated tips (`treePrior_eq_map`) |
| the transition probabilities of the number of lineages in closed form, `Σ_i a_{k,i} e^{-C(i,2) Δ}` | `deathTrans_eq_deathFormula` (`Coalescent/PopulationForward`) | Tavaré 1984, eq. (6.1), p. 132; Griffiths and Tavaré 1998, eq. (2.2) | Griffiths and Tavaré give it through the intensity, for any size. Here the coefficients come from a recursion (`deathCoef`) and the proof is one integral; that they are Tavaré's coefficients is checked in exact arithmetic (`scripts/check-death-formula.py`), not proved |
| the classic Bayesian skyline: the population size piecewise constant, changing at given numbers of coalescences | `skyTreePrior`, `skyTreePrior_eq_withDensity`, `classicSkylineCoalescent` | Pybus, Rambaut and Harvey 2000; Strimmer and Pybus 2001; Drummond, Rambaut, Shapiro and Pybus 2005 | Pybus et al. for the skyline plot, a size per coalescent interval; Strimmer and Pybus for grouping the intervals; Drummond et al. for the grouped sizes as a prior. The density is proved here, with dated tips |
| the parametric population functions | `exponential`, `exponentialAsym`, `logistic`, `exponentialPlateau`, `exponentialPlateauAsym` (`Coalescent/PopulationFunction`) | Slatkin and Hudson 1991; Pybus and Rambaut 2002 | Slatkin and Hudson for exponential growth. Logistic and expansion growth, three parameters each, are among the models of the program GENIE (Pybus and Rambaut 2002, Fig. 1a); the paper defers their formulas to the GENIE manual, and they are read here from the R port genieR (Xiang and Frost, `R/loglik.R`). Expansion is exponential growth from an ancestral size, `N₀(α + (1 - α) e^{-r u})`, as in BEAST X's `Expansion`: here `exponentialAsym` with `N_A = α N₀`. Logistic growth is `N₀(1 + c)/(1 + c e^{r u})`: here `logistic t₅₀ K g`, the same curve with `K = N₀(1 + c)` and `c = e^{-g t₅₀}`. PhyloSpec's `expansionPopulationFunction` is another function despite its name, growth until `transitionAge` and a constant size since (here `exponentialPlateau`, `exponentialPlateauAsym`, named for that history); without an ancestral size it is GENIE's piecewise logistic growth (`plog` in genieR). Pybus, Rambaut and Harvey (2000, p. 1430) fit only the constant size and exponential growth; their logistic growth is a simulated scenario (Fig. 1d) with no formula |
| the coalescent with a varying size reaches a common ancestor with probability one when the intensity `Λ(∞) = ∫₀^∞ du / N(u)` diverges | `PopFun` (`Coalescent/PopulationFunction`), `popNorm_popFun` | Griffiths and Tavaré 1994 (p. 404, where `Λ(∞) = ∞` is assumed for this reason); Griffiths and Tavaré 1998 (p. 279, the same assumption, for the ancestors of the whole population) | both assume the divergence and treat no bounded intensity. For a sample taken at one time the converse follows from Griffiths and Tavaré (1998), eq. (2.2), the law of the number of ancestors at time `t` for any size, by letting `t → ∞` with `Λ(∞) < ∞`, though neither paper writes it down. Added here: tips sampled at different times, where with two or more tips the probability of completion is below `1` exactly when the intensity is bounded (`popNorm_lt_one`, `popNorm_eq_one_iff`), and the size is then read as the coalescent conditioned on completion (`coalescentCond`, `Coalescent/PopulationDensity`), not as a defective law |
| the conditional coalescent rearrangement: prune a subtree and reattach it to the rest of the genealogy by the coalescent | `reattach` (`Coalescent/Genealogy`); its topology is one SPR from the topology before (`HTree.spr_topology_reattach`) | Beerli and Felsenstein 1999 | accepting its proposals by the likelihood ratio alone relies on the move being reversible with respect to the coalescent; that heat-bath invariance and reversibility (`CoalescentSPR`) are used there without a general statement, and are stated and proved here for dated tips and any population size history. Its precursor, Kuhner, Yamato and Felsenstein 1995, redraws by a conditional coalescent only a local neighbourhood (a node, its parent and their three children, kept within the parent's ancestor), not a pruned subtree reattached anywhere |

## Coalescent point processes

| Result | Lean | Source | Note |
|---|---|---|---|
| the coalescent point process: tips meet at the largest of the depths between them | `PointProcess.cppGen` | Popovic 2004; Aldous and Popovic 2005; Lambert 2010 | |
| with iid depths the ranked tree of the ordered process is uniform, and the node depths are iid with the depth density | `cppLaw_ranked`, `cppLaw_ranked_rankHeights` | Aldous and Popovic 2005; Lambert and Stadler 2013 | |
| relabelled uniformly, its ranked tree has the coalescent's law, uniform on ranked trees | `cppLabelled_ranked` | Aldous 2001; Lambert and Stadler 2013 | |

## Multispecies coalescent

| Result | Lean | Source | Note |
|---|---|---|---|
| the coalescent within a branch, stopped at its top | `MultiSpecies/Stopped`, `lintegral_coalUntil_eq` | Tavaré 1984; Takahata 1989 | |
| the multispecies coalescent, with branch-specific population sizes and several loci | `msc`, `mscLoci` | Pamilo and Nei 1988; Rannala and Yang 2003 | |
| three species, one gene each: the gene tree matches the species tree with probability `1 - (2/3) e^{-t}` | `msc_threeSpecies` | Hudson 1983; Pamilo and Nei 1988 | here for any population sizes outside the internal branch |

## Birth–death processes

| Result | Lean | Source | Note |
|---|---|---|---|
| the Yule process | `yulePrior` | Yule 1925 | |
| the reconstructed process of a birth–death process | `BirthDeath/Forward` | Nee, May and Harvey 1994 | |
| the linear birth–death process does not explode | `bdsTrunc_deficit` | Harris 1963 | |
| the probability of no sampled descendant, `p₀` | `bdsExt_eq_bdsP0` | Kendall 1948; Stadler 2010 | Kendall for the birth–death process, Stadler with sampling through time |
| conditioned on the number of tips and the origin, node heights are iid with the node depth density, the ranked tree uniform | `bdPrior`, `bdDepth`, `bdPrior_ranked` | Thompson 1975; Yang and Rannala 1997; Gernhard 2008; Lambert and Stadler 2013 | Thompson for Yule; the form of the density follows Lambert and Stadler |
| incomplete sampling at the present, probability `ρ` | `bdPrior` | Yang and Rannala 1997; Stadler 2009 | |
| conditioned on the number of tips only: the origin integrated out under the improper uniform prior, giving the density `n!/R · (W∞ - W(R))/W∞ⁿ · ∏_j F'(x_j)/F(x_j)²`, `W = 1 - 1/F` (for Yule, `n!/R · e^{-bR} ∏_j b e^{-b x_j}`) | `yuleTaxaPrior`, `bdTaxaPrior`, `yule`, `birthDeathTaxa` | Gernhard 2008 | Gernhard for the improper uniform prior on the origin; the closed form is derived here, as a root height followed by the prior given the root age, for every `b > 0`, `d ≥ 0`, `ρ ∈ (0, 1]`, including `d > b`, where `1/F(∞) > 0` and `W∞ < 1` |
| the birth–death–sampling model: `p₀`, `g` and the density of the tree with sampling through time | `bdsLaw_tree`, `bdsMeasure`, `hasDerivAt_bdsP0`, `hasDerivAt_bdsG` | Stadler 2010; Stadler et al. 2012 | derived here from the forward process; Stadler et al. (2012) is the tree prior in BEAST |
| sampling with removal probability `r`, sampled ancestors: factor `ψ (1 - r)` per ancestor, `ψ (r + (1 - r) p₀) / p₁` per fossil tip, for oriented trees; a sampled ancestor has no orientation, so `ψ (1 - r) / 2` per ancestor for labelled trees, as in Gavryushkina et al. (2014), eq. (1), where the factor `2` is on the `m - 1` bifurcations only and the ancestors carry `ψ (1 - r)`; the zero-length-edge representation of sampled-ancestor trees | `bdsrLaw_tree`, `bdsrLaw_labelled`, `saDens`, `SATree`, `saPrior`, `saRootPrior`, `fbdGivenAges` | Stadler 2010; Gavryushkina, Welch, Stadler and Drummond 2014 | derived here from the forward process with removal probability `r` |
| the fossilized birth–death law of the tree conditioned on the root age: two lineages at the root age `R`, a random number of samples, conditioned on a sample on each side of the root, normaliser `(1 - p₀(R))²`, or on an extant sample on each side, normaliser `(1 - p̂₀(R))²` with `p̂₀` the probability of no sample at the present (extinction with death rate `μ + r ψ` and sampling `ρ`) | `fbdRootLaw`, `fbdRootExtantLaw`, `lintegral_fbdRootLaw`, `lintegral_bdsrRootLabelled`, `bdsrPHat0`, `bdsrExtantNone_eq_bdsrPHat0` | Gavryushkina, Welch, Stadler and Drummond 2014, eq. (3) | derived here from the forward process; the paper's `λ` of the root is in both its density and its normaliser, and is in neither here; the paper states `p̂₀` at `r = 0`, where it does not depend on `ψ` |
| the fossilized birth–death law conditioned on the root age and the number of samples `n` (PhyloSpec's `FossilizedBirthDeath`): the density of eq. (3) for `n` samples, over the probability of `n` samples with both sides of the root sampled, the coefficient of `zⁿ` in `(G(z, R) - p₀(R))²`, `G(z, R) = p₀(R; λ, μ + r ψ z, ψ (1 - z), ρ (1 - z))` the generating function of the number of samples of one lineage; it is the law above conditioned on `n`, and given the sampling ages the tree has the law `saRootPrior` | `fbdLaw`, `fbdTreeLaw`, `fbdNorm`, `fbdNorm_eq_of_hasSum`, `fbdNorm_eq_sum`, `lintegral_fbdLaw`, `fbdRootLaw_cond`, `fbdLaw_eq_compProd`, `fossilizedBirthDeath` | Gavryushkina, Welch, Stadler and Drummond 2014, eq. (3), for the density; Stadler 2010 for `p₀` | the density is derived here from the forward process; the conditioning on `n` at a fixed root age and its normaliser are not in the papers cited: the generating function and its coefficient are derived here (the thinning argument of `SampleCountPgf`) |
| the fossilized birth–death law conditioned on the taxa (PhyloSpec's `FossilizedBirthDeath` with the fossil ages as data, CODEPhylo/phylospec#207): the extant labels fixed, the fossil ages and which fossils are sampled ancestors random, the origin integrated out; exchangeable in the labels, mass `Z_{k,m}/C(n, m)`, finite and positive, a probability measure with its density | `fbdGivenTaxaLaw`, `fbdTaxaMass_taxaSet_map`, `fbdGivenTaxaPiece_univ_eq`, `bdsrLaw_countExt_pos`, `isProbabilityMeasure_fbdGivenTaxaLaw'`, `lintegral_fbdGivenTaxaLaw_tail` | Gavryushkina, Welch, Stadler and Drummond 2014, for the density; Gernhard 2008, for the origin integrated out under the improper uniform prior | derived here: the conditioning on the extant and fossil taxa is not in the papers cited |
| the joint generating function of the numbers of fossils `K` and extant samples `M` of one lineage: `E[z^K y^M] = p₀` at the rates `(λ, μ + r ψ z, ψ (1 - z))` and present sampling `ρ (1 - y)` | `bdsrFossPgf_eq_fossilPgf`, `fossilPgf` | Stadler 2010, for `p₀` | derived here from the forward process (first-step equation and Riccati uniqueness), as `SampleCountPgf` for the total count |
| the normaliser conditioned on the taxa, origin integrated out: `∑_k Z_{k,m} z^k = β(z)^m/(λ m)`, `β = 2λρ/(c₁(z)(1 + c₂(z)))`, for `0 ≤ z < 1` | `tsum_fbdFossNorm`, `tsum_tsum_fbdFossNorm`, `fossilBeta` | | derived here |
| the law conditioned on the taxa given the origin `T` (mass `P_T(K = k, M = m)/C(n, m)`) or the root age `R` (the two-sided convolution), with closed forms `∑_k z^k P_T(K = k, M = m) = b u^(m-1)` and `∑_k z^k Z_{k,m}(R) = b u^(m-2)(2(a - p₀(R))u + (m - 1)b)` | `fbdOriginTaxaLaw`, `fbdRootTaxaLaw`, `isProbabilityMeasure_fbdOriginTaxaLaw`, `isProbabilityMeasure_fbdRootTaxaLaw'`, `bdsP0_sub_eq_pgf`, `tsum_fossil_countExt`, `tsum_fbdRootTaxaNorm` | Gavryushkina, Welch, Stadler and Drummond 2014, eq. (3), for the root-age density | derived here: the generating function is fractional linear in the extant variable |
| the law conditioned on the taxa and the fossil ages (PhyloSpec's `FossilizedBirthDeath` with the ages conditioned on), in all three forms, finite and positive, and the factorisation: the law conditioned on the taxa is `p(ages)` times the law conditioned on the taxa and ages | `fbdAgesLaw`, `fbdOriginAgesLaw`, `fbdRootAgesLaw`, `fbdAgesNorm_pos`, `lintegral_fbdGivenTaxaLaw_ages`, `lintegral_fbdOriginTaxaLaw_ages`, `lintegral_fbdRootTaxaLaw_ages` | Gavryushkina, Welch, Stadler and Drummond 2014, for the density given the sampling times | derived here: given the origin and the root age these are the existing `saPrior` and `saRootPrior`; the origin-integrated law and the factorisation are new |
| the normaliser of the fossilized birth–death law conditioned on the taxa and the fossil ages: summed over the sampled-ancestor trees with the ages fixed, the density integrates to an `O(k²)` polynomial recursion over the `k` fossils, given the origin, given the root age, or with the origin integrated out | `fbdOriginAgesNorm_eq_rec`, `fbdRootAgesNorm_eq_rec`, `fbdAgesNorm_eq_rec`, `agesPoly` | Gavryushkina, Welch and Drummond 2013, eq. (2) | the paper counts fully ranked trees with sampled ancestors, at each sampling time some lineages carrying a sampled ancestor; the recursion here is its time-weighted form, each fossil its own sampling time and each bifurcation weighted by the density, derived and proved here |

## Continuous traits

| Result | Lean | Source | Note |
|---|---|---|---|
| Brownian motion on a tree: the tips are multivariate normal, with covariance the length of the path from the root they share | `phyloBM` (`Spec/PhyloBM`), `posDef_bmCovMat` | Felsenstein 1973b; Felsenstein 1985 | the covariance is shown positive definite for two or more tips, from its quadratic form as a sum over the branches |
| the Ornstein–Uhlenbeck process on a tree: selection towards an optimum | `phyloOU`, `phyloOUStationary` (`Spec/PhyloOU`), `posDef_ouCovMat` | Hansen 1997; Butler and King 2004 | one optimum, the root given or drawn from the stationary law |

## Bibliography

- Aldous, D. and Popovic, L. (2005). A critical branching process model for biodiversity. *Advances in Applied Probability* 37, 1094–1115.
- Aldous, D. J. (2001). Stochastic models and descriptive statistics for phylogenetic trees, from Yule to today. *Statistical Science* 16, 23–34.
- Allen, B. L. and Steel, M. (2001). Subtree transfer operations and their induced metrics on evolutionary trees. *Annals of Combinatorics* 5, 1–15.
- Atkins, R. and McDiarmid, C. (2019). Extremal distances for subtree transfer operations in binary trees. *Annals of Combinatorics* 23, 1–26.
- Beerli, P. and Felsenstein, J. (1999). Maximum-likelihood estimation of migration rates and effective population numbers in two populations using a coalescent approach. *Genetics* 152, 763–773.
- Bordewich, M. and Semple, C. (2005). On the computational complexity of the rooted subtree prune and regraft distance. *Annals of Combinatorics* 8, 409–423.
- Buneman, P. (1971). The recovery of trees from measures of dissimilarity. In Hodson, F. R., Kendall, D. G. and Tautu, P. (eds.), *Mathematics in the Archaeological and Historical Sciences*, Edinburgh University Press, 387–395.
- Butler, M. A. and King, A. A. (2004). Phylogenetic comparative analysis: a modeling approach for adaptive evolution. *American Naturalist* 164, 683–695.
- Cavalli-Sforza, L. L. and Edwards, A. W. F. (1967a). Phylogenetic analysis: models and estimation procedures. *American Journal of Human Genetics* 19, 233–257.
- Cavalli-Sforza, L. L. and Edwards, A. W. F. (1967b). Phylogenetic analysis: models and estimation procedures. *Evolution* 21, 550–570.
- Chib, S. and Greenberg, E. (1995). Understanding the Metropolis–Hastings algorithm. *The American Statistician* 49, 327–335.
- Cotter, S. L., Roberts, G. O., Stuart, A. M. and White, D. (2013). MCMC methods for functions: modifying old algorithms to make them faster. *Statistical Science* 28, 424–446.
- Diaconis, P. and Stroock, D. (1991). Geometric bounds for eigenvalues of Markov chains. *Annals of Applied Probability* 1, 36–61.
- Ding, Y., Grünewald, S. and Humphries, P. J. (2011). On agreement forests. *Journal of Combinatorial Theory A* 118, 2059–2065.
- Drummond, A. J., Nicholls, G. K., Rodrigo, A. G. and Solomon, W. (2002). Estimating mutation parameters, population history and genealogy simultaneously from temporally spaced sequence data. *Genetics* 161, 1307–1320.
- Drummond, A. J., Rambaut, A., Shapiro, B. and Pybus, O. G. (2005). Bayesian coalescent inference of past population dynamics from molecular sequences. *Molecular Biology and Evolution* 22, 1185–1192.
- Drummond, A. J., Ho, S. Y. W., Phillips, M. J. and Rambaut, A. (2006). Relaxed phylogenetics and dating with confidence. *PLoS Biology* 4(5), e88.
- Edwards, A. W. F. (1970). Estimation of the branch points of a branching diffusion process. *Journal of the Royal Statistical Society B* 32, 155–164.
- Felsenstein, J. (1973a). Maximum likelihood and minimum-steps methods for estimating evolutionary trees from data on discrete characters. *Systematic Zoology* 22, 240–249.
- Felsenstein, J. (1973b). Maximum-likelihood estimation of evolutionary trees from continuous characters. *American Journal of Human Genetics* 25, 471–492.
- Felsenstein, J. (1978). The number of evolutionary trees. *Systematic Zoology* 27, 27–33.
- Felsenstein, J. (1981). Evolutionary trees from DNA sequences: a maximum likelihood approach. *Journal of Molecular Evolution* 17, 368–376.
- Felsenstein, J. (1985). Phylogenies and the comparative method. *American Naturalist* 125, 1–15.
- Gavryushkin, A. and Drummond, A. J. (2016). The space of ultrametric phylogenetic trees. *Journal of Theoretical Biology* 403, 197–208.
- Gavryushkin, A., Whidden, C. and Matsen, F. A. (2018). The combinatorics of discrete time-trees: theory and open problems. *Journal of Mathematical Biology* 76, 1101–1121.
- Gavryushkina, A., Welch, D. and Drummond, A. J. (2013). Recursive algorithms for phylogenetic tree counting. *Algorithms for Molecular Biology* 8, 26.
- Gavryushkina, A., Welch, D., Stadler, T. and Drummond, A. J. (2014). Bayesian inference of sampled ancestor trees for epidemiology and fossil calibration. *PLoS Computational Biology* 10(12), e1003919.
- Geman, S. and Geman, D. (1984). Stochastic relaxation, Gibbs distributions, and the Bayesian restoration of images. *IEEE Transactions on Pattern Analysis and Machine Intelligence* 6, 721–741.
- Gernhard, T. (2008). The conditioned reconstructed process. *Journal of Theoretical Biology* 253, 769–778.
- Goldman, N. and Yang, Z. (1994). A codon-based model of nucleotide substitution for protein-coding DNA sequences. *Molecular Biology and Evolution* 11, 725–736.
- Griffiths, R. C. and Tavaré, S. (1994). Sampling theory for neutral alleles in a varying environment. *Philosophical Transactions of the Royal Society B* 344, 403–410.
- Griffiths, R. C. and Tavaré, S. (1998). The age of a mutation in a general coalescent tree. *Communications in Statistics. Stochastic Models* 14, 273–295.
- Gu, X., Fu, Y.-X. and Li, W.-H. (1995). Maximum likelihood estimation of the heterogeneity of substitution rate among nucleotide sites. *Molecular Biology and Evolution* 12, 546–557.
- Hansen, T. F. (1997). Stabilizing selection and the comparative analysis of adaptation. *Evolution* 51, 1341–1351.
- Harding, E. F. (1971). The probabilities of rooted tree-shapes generated by random bifurcation. *Advances in Applied Probability* 3, 44–77.
- Harris, T. E. (1963). *The Theory of Branching Processes*. Springer.
- Hasegawa, M., Kishino, H. and Yano, T. (1985). Dating of the human–ape splitting by a molecular clock of mitochondrial DNA. *Journal of Molecular Evolution* 22, 160–174.
- Hastings, W. K. (1970). Monte Carlo sampling methods using Markov chains and their applications. *Biometrika* 57, 97–109.
- Hudson, R. R. (1983). Testing the constant-rate neutral allele model with protein sequence data. *Evolution* 37, 203–217.
- Huelsenbeck, J. P., Bollback, J. P. and Levine, A. M. (2002). Inferring the root of a phylogenetic tree. *Systematic Biology* 51, 32–43.
- Johnson, S. C. (1967). Hierarchical clustering schemes. *Psychometrika* 32, 241–254.
- Jones, D. T., Taylor, W. R. and Thornton, J. M. (1992). The rapid generation of mutation data matrices from protein sequences. *Computer Applications in the Biosciences* 8, 275–282.
- Jukes, T. H. and Cantor, C. R. (1969). Evolution of protein molecules. In Munro, H. N. (ed.), *Mammalian Protein Metabolism*, Academic Press, 21–132.
- Kelly, F. P. (1979). *Reversibility and Stochastic Networks*. Wiley.
- Kendall, D. G. (1948). On the generalized "birth-and-death" process. *Annals of Mathematical Statistics* 19, 1–15.
- Kimura, M. (1980). A simple method for estimating evolutionary rates of base substitutions through comparative studies of nucleotide sequences. *Journal of Molecular Evolution* 16, 111–120.
- Kingman, J. F. C. (1982a). The coalescent. *Stochastic Processes and their Applications* 13, 235–248.
- Kingman, J. F. C. (1982b). On the genealogy of large populations. *Journal of Applied Probability* 19A, 27–43.
- Knuth, D. E. (1973). *The Art of Computer Programming, Volume 3: Sorting and Searching*. Addison-Wesley.
- Kuhner, M. K., Yamato, J. and Felsenstein, J. (1995). Estimating effective population size and mutation rate from sequence data using Metropolis–Hastings sampling. *Genetics* 140, 1421–1430.
- Lambert, A. (2010). The contour of splitting trees is a Lévy process. *Annals of Probability* 38, 348–395.
- Lambert, A. and Stadler, T. (2013). Birth–death models and coalescent point processes: the shape and probability of reconstructed phylogenies. *Theoretical Population Biology* 90, 113–128.
- Lanave, C., Preparata, G., Saccone, C. and Serio, G. (1984). A new method for calculating evolutionary substitution rates. *Journal of Molecular Evolution* 20, 86–93.
- Le, S. Q. and Gascuel, O. (2008). An improved general amino acid replacement matrix. *Molecular Biology and Evolution* 25, 1307–1320.
- Levin, D. A. and Peres, Y. (2017). *Markov Chains and Mixing Times*, 2nd edition, with contributions by E. L. Wilmer. American Mathematical Society.
- Lewis, P. O. (2001). A likelihood approach to estimating phylogeny from discrete morphological character data. *Systematic Biology* 50, 913–925.
- Li, M., Tromp, J. and Zhang, L. (1996). On the nearest neighbour interchange distance between evolutionary trees. *Journal of Theoretical Biology* 182, 463–467.
- Lovász, L. and Simonovits, M. (1993). Random walks in a convex body and an improved volume algorithm. *Random Structures and Algorithms* 4, 359–412.
- Metropolis, N., Rosenbluth, A. W., Rosenbluth, M. N., Teller, A. H. and Teller, E. (1953). Equation of state calculations by fast computing machines. *Journal of Chemical Physics* 21, 1087–1092.
- Nee, S., May, R. M. and Harvey, P. H. (1994). The reconstructed evolutionary process. *Philosophical Transactions of the Royal Society B* 344, 305–311.
- Norris, J. R. (1997). *Markov Chains*. Cambridge University Press.
- Pamilo, P. and Nei, M. (1988). Relationships between gene trees and species trees. *Molecular Biology and Evolution* 5, 568–583.
- Popovic, L. (2004). Asymptotic genealogy of a critical branching process. *Annals of Applied Probability* 14, 2120–2148.
- Pybus, O. G. and Rambaut, A. (2002). GENIE: estimating demographic history from molecular phylogenies. *Bioinformatics* 18, 1404–1405.
- Pybus, O. G., Rambaut, A. and Harvey, P. H. (2000). An integrated framework for the inference of viral population history from reconstructed genealogies. *Genetics* 155, 1429–1437.
- Rannala, B. and Yang, Z. (2003). Bayes estimation of species divergence times and ancestral population sizes using DNA sequences from multiple loci. *Genetics* 164, 1645–1656.
- Robinson, D. F. (1971). Comparison of labeled trees with valency three. *Journal of Combinatorial Theory B* 11, 105–119.
- Robinson, D. F. and Foulds, L. R. (1981). Comparison of phylogenetic trees. *Mathematical Biosciences* 53, 131–147.
- Rodrigo, A. G. and Felsenstein, J. (1999). Coalescent approaches to HIV population genetics. In Crandall, K. A. (ed.), *The Evolution of HIV*, Johns Hopkins University Press.
- Schröder, E. (1870). Vier combinatorische Probleme. *Zeitschrift für Mathematik und Physik* 15, 361–376.
- Semple, C. and Steel, M. (2003). *Phylogenetics*. Oxford University Press.
- Slatkin, M. and Hudson, R. R. (1991). Pairwise comparisons of mitochondrial DNA sequences in stable and exponentially growing populations. *Genetics* 129, 555–562.
- Stadler, T. (2009). On incomplete sampling under birth–death models and connections to the sampling-based coalescent. *Journal of Theoretical Biology* 261, 58–66.
- Stadler, T. (2010). Sampling-through-time in birth–death trees. *Journal of Theoretical Biology* 267, 396–404.
- Stadler, T., Kouyos, R., von Wyl, V., Yerly, S., Böni, J., Bürgisser, P., Klimkait, T., Joos, B., Rieder, P., Xie, D., Günthard, H. F., Drummond, A. J. and Bonhoeffer, S. (2012). Estimating the basic reproductive number from viral sequence data. *Molecular Biology and Evolution* 29, 347–357.
- Steel, M. (2016). *Phylogeny: Discrete and Random Processes in Evolution*. SIAM.
- Strimmer, K. and Pybus, O. G. (2001). Exploring the demographic history of DNA sequences using the generalized skyline plot. *Molecular Biology and Evolution* 18, 2298–2305.
- Takahata, N. (1989). Gene genealogy in three related populations: consistency probability between gene and population trees. *Genetics* 122, 957–966.
- Tamura, K. and Nei, M. (1993). Estimation of the number of nucleotide substitutions in the control region of mitochondrial DNA in humans and chimpanzees. *Molecular Biology and Evolution* 10, 512–526.
- Tavaré, S. (1984). Line-of-descent and genealogical processes, and their applications in population genetics models. *Theoretical Population Biology* 26, 119–164.
- Tavaré, S. (1986). Some probabilistic and statistical problems in the analysis of DNA sequences. *Lectures on Mathematics in the Life Sciences* 17, 57–86.
- Thorne, J. L., Kishino, H. and Painter, I. S. (1998). Estimating the rate of evolution of the rate of molecular evolution. *Molecular Biology and Evolution* 15, 1647–1657.
- Thompson, E. A. (1975). *Human Evolutionary Trees*. Cambridge University Press.
- Tierney, L. (1994). Markov chains for exploring posterior distributions. *Annals of Statistics* 22, 1701–1728.
- Tierney, L. (1998). A note on Metropolis–Hastings kernels for general state spaces. *Annals of Applied Probability* 8, 1–9.
- Whelan, S. and Goldman, N. (2001). A general empirical model of protein evolution derived from multiple protein families using a maximum-likelihood approach. *Molecular Biology and Evolution* 18, 691–699.
- Xiang, F. and Frost, S. genieR: inference of demographic history from phylogeny, R package version 0.1.0. https://github.com/xiangfstats/GenieR
- Yang, Z. (1994). Maximum likelihood phylogenetic estimation from DNA sequences with variable rates over sites: approximate methods. *Journal of Molecular Evolution* 39, 306–314.
- Yang, Z. and Rannala, B. (1997). Bayesian phylogenetic inference using DNA sequences: a Markov chain Monte Carlo method. *Molecular Biology and Evolution* 14, 717–724.
- Yule, G. U. (1925). A mathematical theory of evolution, based on the conclusions of Dr. J. C. Willis, F.R.S. *Philosophical Transactions of the Royal Society B* 213, 21–87.
