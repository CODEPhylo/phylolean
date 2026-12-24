# Substitution models and other distributions: the definitions to check

The definitions behind the likelihood: rate matrices, Felsenstein's pruning, site and branch rates
and continuous traits; and the scalar and vector distributions.
[The definitions to check](definitions.md) says how to read the tables and the Lean, and has the
[known soft spots](definitions.md#known-soft-spots) of every page. The tree priors are on pages of their own, from [tree priors](definitions-tree-priors.md).

## Substitution models and the likelihood

Alignments have the counting measure, probability vectors Lebesgue measure on all coordinates but
the last ([`simplexRef`](../PhyloLean/Spec/Vector.lean)), so a Dirichlet density here is the usual one.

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

## Soft spots of this page

Of the [known soft spots](definitions.md#known-soft-spots), items 1, 3, 4, 5, 6, 10 and 17 are
about the definitions of this page.
