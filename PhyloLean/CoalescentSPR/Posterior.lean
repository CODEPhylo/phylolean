import PhyloLean.CoalescentSPR.Reversible
import PhyloLean.Substitution.PosteriorChain

/-!
# The coalescent SPR as a proposal for the phylogenetic posterior

Propose by the coalescent subtree prune and regraft and accept with the ratio of the likelihoods of
an alignment: this is how Beerli and Felsenstein (1999) use the move. Because the move is reversible
with respect to the coalescent with dated tips (`isReversible_stepKernel`), the general result
`isReversible_lrKernel_posterior` (`Substitution/PosteriorChain.lean`) makes the operator reversible
with respect to the posterior given the alignment, so the posterior is invariant. The proposal needs
no density.

| Theorem | Statement |
|---|---|
| `isReversible_posterior` | **the operator is reversible with respect to the posterior** |
| `invariant_posterior` | **so the posterior is invariant** |

The likelihood is Felsenstein's likelihood `seqLik R π x` of the alignment `x` on the time-tree of
the matrix of coalescence heights, for any substitution model `R` and root distribution `π`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PhyloLean.CoalescentSPR

open PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {S : Type*} [Fintype S] [DecidableEq S]

/-- The likelihood of the alignment `x` at a matrix of coalescence heights: Felsenstein's
likelihood on its time-tree. -/
noncomputable def genLik {m : ℕ} (R : Matrix S S ℝ) (π : S → ℝ) (x : Fin m → ι → S) (G : Gen ι) :
    ℝ≥0∞ :=
  seqLik R π x (treeOfGen G)

theorem measurable_genLik {m : ℕ} (R : Matrix S S ℝ) (π : S → ℝ) (x : Fin m → ι → S) :
    Measurable (genLik R π x) :=
  (measurable_seqLik R π x).comp measurable_treeOfGen

variable (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ)

/-- **The coalescent subtree prune and regraft with acceptance by the likelihood ratio is reversible
with respect to the phylogenetic posterior.** -/
theorem isReversible_posterior (hn : 2 ≤ Fintype.card ι) {m : ℕ} (R : Matrix S S ℝ)
    (π : S → ℝ) (x : Fin m → ι → S) :
    haveI := isMarkovKernel_stepKernel Λ t₀ hn
    (lrKernel (stepKernel Λ t₀) (genLik R π x)).IsReversible
      (posterior (prior Λ s t₀) (genLik R π) x) :=
  haveI := isMarkovKernel_stepKernel Λ t₀ hn
  isReversible_lrKernel_posterior (isReversible_stepKernel Λ s t₀ hn) (measurable_genLik R π x)
    fun _ => ENNReal.ofReal_ne_top

/-- **The phylogenetic posterior is invariant for the operator.** -/
theorem invariant_posterior (hn : 2 ≤ Fintype.card ι) {m : ℕ} (R : Matrix S S ℝ)
    (π : S → ℝ) (x : Fin m → ι → S) :
    haveI := isMarkovKernel_stepKernel Λ t₀ hn
    (lrKernel (stepKernel Λ t₀) (genLik R π x)).Invariant
      (posterior (prior Λ s t₀) (genLik R π) x) :=
  haveI := isMarkovKernel_stepKernel Λ t₀ hn
  invariant_lrKernel_posterior (isReversible_stepKernel Λ s t₀ hn) (measurable_genLik R π x)
    fun _ => ENNReal.ofReal_ne_top

end PhyloLean.CoalescentSPR
