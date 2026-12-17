import PhyloLean.CoalescentSPR.Reversible
import PhyloLean.CoalescentSPR.Exact

/-!
# The kernel is a uniform choice of subtree followed by reattachment

A time-tree drawn from the prior has exactly `2n - 2` non-root subtrees, so the kernel never
stays put for want of a subtree: it chooses one of the `2n - 2` subtrees uniformly and reattaches
it. The same holds at every step of the chain from any start with a density against the prior.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean.CoalescentSPR

open PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
theorem sum_ind_eq_card (G : Gen ι) : ∑ B ∈ properSets ι, ind B G
    = (((properSets ι).filter fun B => IsCluster Finset.univ G B).card : ℝ) := by
  unfold ind
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

open Classical in
theorem stay_eq_zero (hn : 2 ≤ Fintype.card ι) {G : Gen ι}
    (h : ((properSets ι).filter fun B => IsCluster Finset.univ G B).card
      = 2 * Fintype.card ι - 2) : stay G = 0 := by
  have hc : (2 * (Fintype.card ι : ℝ) - 2) ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  unfold stay slotProb
  rw [sum_ind_eq_card, h, Nat.cast_sub (by omega)]
  push_cast
  rw [one_div, inv_mul_cancel₀ hc, sub_self]

/-- With all `2n - 2` subtrees present, the kernel picks one of them uniformly and reattaches
it. -/
theorem stepKernel_of_stay {Λ : ℝ ≃o ℝ} {t₀ : ℝ} {G : Gen ι} (h : stay G = 0) :
    stepKernel Λ t₀ G = ENNReal.ofReal (slotProb ι) • ∑ B ∈ properSets ι, moveMeasure Λ t₀ B G := by
  rw [stepKernel_apply]
  unfold stepMeasure
  rw [h]
  simp

section

variable (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ)

/-- Under the prior the kernel is, almost surely, the uniform choice of one of the `2n - 2`
subtrees followed by its reattachment. -/
theorem ae_stepKernel_eq (hn : 2 ≤ Fintype.card ι) :
    ∀ᵐ G ∂prior Λ s t₀, stepKernel Λ t₀ G
      = ENNReal.ofReal (slotProb ι) • ∑ B ∈ properSets ι, moveMeasure Λ t₀ B G := by
  classical
  filter_upwards [ae_card_clusters_eq Λ s t₀ (by omega)] with G hG
  exact stepKernel_of_stay (stay_eq_zero hn hG)

/-- The same at every step of the chain started from a density against the prior. -/
theorem ae_law_stepKernel_eq (hn : 2 ≤ Fintype.card ι) {ρ : Gen ι → ℝ} (hρ : BM ρ)
    (h0 : ∀ G, 0 ≤ ρ G) (k : ℕ) :
    ∀ᵐ G ∂law (stepKernel Λ t₀) ((prior Λ s t₀).withDensity fun G => ENNReal.ofReal (ρ G)) k,
      stepKernel Λ t₀ G
        = ENNReal.ofReal (slotProb ι) • ∑ B ∈ properSets ι, moveMeasure Λ t₀ B G := by
  rw [law_withDensity Λ s t₀ hn hρ h0 k]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_stepKernel_eq Λ s t₀ hn)

end

end PhyloLean.CoalescentSPR
