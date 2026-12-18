import PhyloLean.Probability.MarkovChain
import Mathlib.Probability.Kernel.WithDensity

/-!
# Metropolis–Hastings with a proposal reversible for the prior

The moves on tree space have no density against a reference measure, so the Metropolis–Hastings
kernel of `MetropolisHastings.lean` does not apply to them. What they have instead is
reversibility with respect to the prior `μ`. For a target `μ.withDensity L` (prior times
likelihood), propose `y` from `Q x` and accept it with probability `min (1, L y / L x)`: the
likelihood ratio, with no proposal densities. The kernel is reversible with respect to the target,
because `L x * min (1, L y / L x) = min (L x, L y)` is symmetric and the proposal flow `μ ⊗ₘ Q` is
symmetric. Reversibility is unchanged by a constant factor on the measure, so the kernel is also
reversible with respect to the normalised posterior.

From a state with `L x = 0` every proposal is accepted (the division gives `∞`).

| Object | Meaning |
|---|---|
| `accProb L x y` | `min (1, L y / L x)` |
| `lrStay Q L x` | the probability of rejecting: `1 - ∫ accProb L x y d(Q x)(y)` |
| `lrKernel Q L` | the kernel: propose from `Q`, accept with `accProb L` |

| Theorem | Statement |
|---|---|
| `mul_accProb` | `L x * accProb L x y = min (L x) (L y)` |
| `lrKernel_apply` | `lrKernel Q L x B = ∫ y in B, accProb L x y d(Q x) + lrStay Q L x * 1_B x` |
| `isMarkovKernel_lrKernel` | **it is a Markov kernel** |
| `isReversible_lrKernel` | **for `Q` reversible with respect to `μ`, it is reversible with respect to `μ.withDensity L`** |
| `isReversible_smul` | reversibility with respect to `π` gives it with respect to `c • π` |
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {X : Type*} [MeasurableSpace X]

/-- The acceptance probability `min (1, L y / L x)`. -/
noncomputable def accProb (L : X → ℝ≥0∞) (x y : X) : ℝ≥0∞ := min 1 (L y / L x)

theorem accProb_le_one (L : X → ℝ≥0∞) (x y : X) : accProb L x y ≤ 1 := min_le_left _ _

/-- **The accepted flow is symmetric**: `L x * accProb L x y = min (L x) (L y)`. -/
theorem mul_accProb {L : X → ℝ≥0∞} (hL : ∀ x, L x ≠ ∞) (x y : X) :
    L x * accProb L x y = min (L x) (L y) := by
  unfold accProb
  by_cases h0 : L x = 0
  · simp [h0]
  · rw [mul_min, mul_one, ENNReal.mul_div_cancel h0 (hL x)]

theorem measurable_accProb {L : X → ℝ≥0∞} (hL : Measurable L) :
    Measurable (Function.uncurry (accProb L)) :=
  measurable_const.min ((hL.comp measurable_snd).div (hL.comp measurable_fst))

/-- The probability of rejecting the proposal from `x`. -/
noncomputable def lrStay (Q : Kernel X X) (L : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  1 - ∫⁻ y, accProb L x y ∂Q x

theorem measurable_lrStay (Q : Kernel X X) [IsSFiniteKernel Q] {L : X → ℝ≥0∞}
    (hL : Measurable L) : Measurable (lrStay Q L) :=
  measurable_const.sub ((measurable_accProb hL).lintegral_kernel_prod_right' (κ := Q))

/-- **Metropolis–Hastings with the likelihood ratio**: propose from `Q`, accept with probability
`min (1, L y / L x)`, otherwise stay. -/
noncomputable def lrKernel (Q : Kernel X X) [IsSFiniteKernel Q] (L : X → ℝ≥0∞) : Kernel X X :=
  Q.withDensity (accProb L) + Kernel.id.withDensity fun x _ => lrStay Q L x

variable {Q : Kernel X X} {L : X → ℝ≥0∞}

theorem lrKernel_apply [IsSFiniteKernel Q] (hL : Measurable L) (x : X) {B : Set X}
    (hB : MeasurableSet B) :
    lrKernel Q L x B = ∫⁻ y in B, accProb L x y ∂Q x + lrStay Q L x * B.indicator 1 x := by
  have hs : Measurable (Function.uncurry fun (x : X) (_ : X) => lrStay Q L x) :=
    (measurable_lrStay Q hL).comp measurable_fst
  rw [lrKernel, Kernel.add_apply, Measure.add_apply,
    Kernel.withDensity_apply' _ (measurable_accProb hL) _ B,
    Kernel.withDensity_apply' _ hs _ B, Kernel.id_apply, setLIntegral_const,
    Measure.dirac_apply' _ hB]

/-- **The kernel is a Markov kernel.** -/
theorem isMarkovKernel_lrKernel [IsMarkovKernel Q] (hL : Measurable L) :
    IsMarkovKernel (lrKernel Q L) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [lrKernel_apply hL x MeasurableSet.univ, Measure.restrict_univ, Set.indicator_univ,
    Pi.one_apply, mul_one, lrStay]
  have hle : ∫⁻ y, accProb L x y ∂Q x ≤ 1 := by
    calc ∫⁻ y, accProb L x y ∂Q x ≤ ∫⁻ _y, 1 ∂Q x := lintegral_mono fun y => accProb_le_one L x y
      _ = 1 := by simp
  exact add_tsub_cancel_of_le hle

/-- **For a proposal reversible with respect to `μ`, the kernel is reversible with respect to
`μ.withDensity L`.** -/
theorem isReversible_lrKernel [IsMarkovKernel Q] {μ : Measure X} [IsFiniteMeasure μ]
    (hQ : Q.IsReversible μ) (hL : Measurable L) (hLt : ∀ x, L x ≠ ∞) :
    (lrKernel Q L).IsReversible (μ.withDensity L) := by
  intro A B hA hB
  have ha := measurable_accProb hL
  have hh : Measurable fun z : X × X => min (L z.1) (L z.2) :=
    (hL.comp measurable_fst).min (hL.comp measurable_snd)
  -- the flow from `A` to `B`, against `μ ⊗ₘ Q`
  have flow : ∀ {A B : Set X}, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, lrKernel Q L x B ∂μ.withDensity L
        = ∫⁻ z in A ×ˢ B, min (L z.1) (L z.2) ∂(μ ⊗ₘ Q)
          + ∫⁻ x, (A ∩ B).indicator (fun x => L x * lrStay Q L x) x ∂μ := by
    intro A B hA hB
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hL (Kernel.measurable_coe _ hB) hA]
    simp_rw [Pi.mul_apply, lrKernel_apply hL _ hB, mul_add]
    have h1 : Measurable fun x => L x * ∫⁻ y in B, accProb L x y ∂Q x :=
      hL.mul (ha.lintegral_kernel_prod_right' (κ := Q.restrict hB))
    rw [lintegral_add_left h1, Measure.setLIntegral_compProd hh hA hB]
    congr 1
    · refine lintegral_congr fun x => ?_
      have hm : Measurable fun y => accProb L x y :=
        (measurable_const.min ((hL.comp measurable_id).div measurable_const))
      rw [← lintegral_const_mul (L x) hm]
      exact lintegral_congr fun y => mul_accProb hLt x y
    · rw [← lintegral_indicator hA]
      refine lintegral_congr fun x => ?_
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB, Set.indicator]
  rw [flow hA hB, flow hB hA, Set.inter_comm]
  congr 1
  conv_lhs => rw [← isReversible_map_swap hQ]
  rw [setLIntegral_map (hA.prod hB) hh measurable_swap, Set.preimage_swap_prod]
  exact lintegral_congr fun z => min_comm _ _

/-- Reversibility is unchanged by a constant factor on the measure. -/
theorem isReversible_smul {P : Kernel X X} {π : Measure X} (h : P.IsReversible π) (c : ℝ≥0∞) :
    P.IsReversible (c • π) := by
  intro A B hA hB
  rw [Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure,
    lintegral_smul_measure, h hA hB]

end PhyloLean
