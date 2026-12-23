import PhyloLean.Cites
import PhyloLean.Probability.MarkovChain
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Mixtures and cycles of kernels

A sampler usually has several moves: at each step it picks the move `i` with probability `w i`
(a mixture, `mixKernel w P`), or it applies the moves one after the other (a cycle, Mathlib's
composition `P ∘ₖ Q`). A mixture of reversible kernels is reversible, and a mixture of kernels that
leave `π` invariant leaves `π` invariant; a cycle of kernels that leave `π` invariant leaves `π`
invariant (`Kernel.Invariant.comp`, Mathlib), though it is not reversible in general.

| Object | Meaning |
|---|---|
| `mixKernel w P` | `x ↦ ∑' i, w i • P i x`, for countably many kernels `P i` and weights `w i` |

| Theorem | Statement |
|---|---|
| `mixKernel_apply` | `mixKernel w P x A = ∑' i, w i * P i x A` |
| `isMarkovKernel_mixKernel` | a mixture of Markov kernels with weights summing to `1` is a Markov kernel |
| `isReversible_mixKernel` | **a mixture of reversible kernels is reversible** |
| `invariant_mixKernel` | **a mixture of kernels that leave `π` invariant leaves `π` invariant** |
| `invariant_comp` | a cycle of kernels that leave `π` invariant leaves `π` invariant |
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Countable ι]

/-- The mixture of the kernels `P i` with weights `w i`: the move `i` is chosen with probability
`w i`. -/
noncomputable def mixKernel (w : ι → ℝ≥0∞) (P : ι → Kernel X X) [∀ i, IsSFiniteKernel (P i)] :
    Kernel X X :=
  Kernel.sum fun i => (P i).withDensity fun _ _ => w i

variable {w : ι → ℝ≥0∞} {P : ι → Kernel X X}

theorem mixKernel_apply [∀ i, IsSFiniteKernel (P i)] (x : X) {A : Set X} (hA : MeasurableSet A) :
    mixKernel w P x A = ∑' i, w i * P i x A := by
  rw [mixKernel, Kernel.sum_apply' _ _ hA]
  refine tsum_congr fun i => ?_
  rw [Kernel.withDensity_apply _ measurable_const, withDensity_const, Measure.smul_apply,
    smul_eq_mul]

/-- **A mixture of Markov kernels is a Markov kernel** when the weights sum to `1`. -/
theorem isMarkovKernel_mixKernel [∀ i, IsMarkovKernel (P i)] (hw : ∑' i, w i = 1) :
    IsMarkovKernel (mixKernel w P) :=
  ⟨fun x => ⟨by simp_rw [mixKernel_apply x MeasurableSet.univ, measure_univ, mul_one, hw]⟩⟩

/-- **A mixture of reversible kernels is reversible.** -/
theorem isReversible_mixKernel [∀ i, IsSFiniteKernel (P i)] {π : Measure X}
    (h : ∀ i, (P i).IsReversible π) : (mixKernel w P).IsReversible π := by
  intro A B hA hB
  have e : ∀ {A B : Set X}, MeasurableSet B →
      ∫⁻ x in A, mixKernel w P x B ∂π = ∑' i, w i * ∫⁻ x in A, P i x B ∂π := by
    intro A B hB
    simp_rw [mixKernel_apply _ hB]
    rw [lintegral_tsum fun i => ((Kernel.measurable_coe _ hB).const_mul _).aemeasurable]
    exact tsum_congr fun i => lintegral_const_mul _ (Kernel.measurable_coe _ hB)
  rw [e hB, e hA]
  exact tsum_congr fun i => by rw [h i hA hB]

/-- **A mixture of kernels that leave `π` invariant leaves `π` invariant**, when the weights sum
to `1`. -/
theorem invariant_mixKernel [∀ i, IsSFiniteKernel (P i)] {π : Measure X} (hw : ∑' i, w i = 1)
    (h : ∀ i, (P i).Invariant π) : (mixKernel w P).Invariant π := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp_rw [mixKernel_apply _ hA]
  rw [lintegral_tsum fun i => ((Kernel.measurable_coe _ hA).const_mul _).aemeasurable]
  have hi : ∀ i, ∫⁻ x, w i * P i x A ∂π = w i * π A := fun i => by
    rw [lintegral_const_mul _ (Kernel.measurable_coe _ hA), ← Measure.bind_apply hA
      (Kernel.aemeasurable _), (h i).def]
  simp_rw [hi]
  rw [ENNReal.tsum_mul_right, hw, one_mul]

/-- **A cycle of kernels that leave `π` invariant leaves `π` invariant.** -/
@[cites tierney1994
  "mixtures and cycles of kernels that leave `π` invariant leave it invariant; mixtures of \
  reversible kernels are reversible"
  with PhyloLean.isReversible_mixKernel PhyloLean.invariant_mixKernel]
theorem invariant_comp {Q R : Kernel X X} {π : Measure X} (hQ : Q.Invariant π)
    (hR : R.Invariant π) : (Q ∘ₖ R).Invariant π :=
  hQ.comp hR

end PhyloLean
