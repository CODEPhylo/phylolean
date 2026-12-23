import PhyloLean.Cites
import PhyloLean.Substitution.Posterior
import PhyloLean.Probability.LikelihoodRatio

/-!
# Sampling the posterior with a move that is reversible for the prior

A move on tree space that is reversible with respect to the prior, followed by acceptance with
the likelihood ratio, is reversible with respect to the posterior, and so leaves it invariant.
The proposal needs no density: only reversibility for the prior. This is how a heat-bath move
for the coalescent becomes a sampler of the phylogenetic posterior.

| Theorem | Statement |
|---|---|
| `isReversible_lrKernel_posterior` | for any prior `μ` and likelihood `lik` with `lik x` finite, `lrKernel Q (lik x)` is reversible with respect to `posterior μ lik x` |
| `invariant_lrKernel_posterior` | so the posterior is invariant |
| `isReversible_lrKernel_seqLik` | **the case of Felsenstein's likelihood of an alignment** |
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

section General

variable {X D : Type*} [MeasurableSpace X]

/-- **Propose from a move reversible for the prior, accept with the likelihood ratio: the kernel
is reversible with respect to the posterior.** -/
@[cites tierney1998 cotter2013
  "a proposal reversible with respect to the prior, accepted with the likelihood ratio, is \
  reversible with respect to the posterior"
  with PhyloLean.isReversible_lrKernel]
theorem isReversible_lrKernel_posterior {Q : Kernel X X} [IsMarkovKernel Q] {μ : Measure X}
    [IsFiniteMeasure μ] (hQ : Q.IsReversible μ) {lik : D → X → ℝ≥0∞} {x : D}
    (hm : Measurable (lik x)) (hfin : ∀ t, lik x t ≠ ∞) :
    (lrKernel Q (lik x)).IsReversible (posterior μ lik x) :=
  isReversible_smul (isReversible_lrKernel hQ hm hfin) _

/-- **The posterior is invariant.** -/
theorem invariant_lrKernel_posterior {Q : Kernel X X} [IsMarkovKernel Q] {μ : Measure X}
    [IsFiniteMeasure μ] (hQ : Q.IsReversible μ) {lik : D → X → ℝ≥0∞} {x : D}
    (hm : Measurable (lik x)) (hfin : ∀ t, lik x t ≠ ∞) :
    (lrKernel Q (lik x)).Invariant (posterior μ lik x) :=
  haveI := isMarkovKernel_lrKernel (Q := Q) hm
  (isReversible_lrKernel_posterior hQ hm hfin).invariant

end General

section Phylo

variable {S : Type*} [Fintype S] [DecidableEq S] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Felsenstein's likelihood.** A move on time-trees reversible for any finite prior `μ`, with
acceptance by the ratio of the likelihoods of the alignment `x`, is reversible with respect to the
posterior given `x`. -/
theorem isReversible_lrKernel_seqLik {m : ℕ} {Q : Kernel (TimeTree ι) (TimeTree ι)}
    [IsMarkovKernel Q] {μ : Measure (TimeTree ι)} [IsFiniteMeasure μ] (hQ : Q.IsReversible μ)
    (R : Matrix S S ℝ) (π : S → ℝ) (x : Fin m → ι → S) :
    (lrKernel Q (seqLik R π x)).IsReversible (posterior μ (seqLik R π) x) :=
  isReversible_lrKernel_posterior hQ (measurable_seqLik R π x) fun _ => ENNReal.ofReal_ne_top

end Phylo

end PhyloLean
