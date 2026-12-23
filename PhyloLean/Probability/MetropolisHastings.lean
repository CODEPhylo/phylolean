import PhyloLean.Cites
import PhyloLean.Probability.MarkovChain

/-!
# The Metropolis–Hastings kernel

A target `π = ν.withDensity p` and a proposal with density `q x y` against the same reference
measure `ν`. From `x` a state `y` is proposed from `q x` and accepted with probability
`min (1, p y q y x / (p x q x y))`; otherwise the chain stays at `x`. The part of the kernel that
moves has density `mhMove p q x y = min (q x y) (p y q y x / p x)` against `ν`, and the chain stays at
`x` with the rest of the probability. Since `p x * mhMove p q x y = min (p x q x y, p y q y x)` is
symmetric in `x` and `y`, the kernel is reversible with respect to `π`. A proposal that already
satisfies detailed balance with `p`, such as a draw from a conditional law of `π` (a Gibbs or
heat-bath step), is always accepted.

From a state with `p x = 0` every proposal is accepted (the division gives `∞`), which is the usual
convention and does not affect reversibility.

| Object | Meaning |
|---|---|
| `mhMove p q x y` | the density of the moves from `x`: `min (q x y) (p y q y x / p x)` |
| `mhStay ν p q x` | the probability of staying at `x`: `1 - ∫ mhMove p q x y dν(y)` |
| `mhKernel ν p q` | the Metropolis–Hastings kernel |

| Theorem | Statement |
|---|---|
| `mul_mhMove` | `p x * mhMove p q x y = min (p x * q x y) (p y * q y x)` |
| `isMarkovKernel_mhKernel` | **the kernel is a Markov kernel** when every `q x` is a probability density |
| `isReversible_mhKernel` | **the kernel is reversible with respect to `ν.withDensity p`** |
| `invariant_mhKernel` | so `ν.withDensity p` is invariant |
| `mhMove_eq_of_detailedBalance` | a proposal in detailed balance with `p` is always accepted |
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {X : Type*} [MeasurableSpace X]

/-- The density of the moves of the Metropolis–Hastings kernel: the proposal density times the
acceptance probability, `min (q x y) (p y q y x / p x)`. -/
noncomputable def mhMove (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  min (q x y) (p y * q y x / p x)

theorem mhMove_le (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x y : X) : mhMove p q x y ≤ q x y :=
  min_le_left _ _

/-- **The flow from `x` to `y` is symmetric**: `p x * mhMove p q x y = min (p x q x y) (p y q y x)`. -/
theorem mul_mhMove {p : X → ℝ≥0∞} (hp : ∀ x, p x ≠ ∞) (q : X → X → ℝ≥0∞) (x y : X) :
    p x * mhMove p q x y = min (p x * q x y) (p y * q y x) := by
  unfold mhMove
  by_cases h0 : p x = 0
  · simp [h0]
  · rw [mul_min, ENNReal.mul_div_cancel h0 (hp x)]

theorem mul_mhMove_comm {p : X → ℝ≥0∞} (hp : ∀ x, p x ≠ ∞) (q : X → X → ℝ≥0∞) (x y : X) :
    p x * mhMove p q x y = p y * mhMove p q y x := by
  rw [mul_mhMove hp, mul_mhMove hp, min_comm]

/-- **A proposal in detailed balance with `p` is always accepted.** -/
@[cites geman1984 chib1995
  "a proposal in detailed balance with the target (Gibbs, heat bath) is always accepted"]
theorem mhMove_eq_of_detailedBalance {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞} {x y : X}
    (hx : p x ≠ 0) (hpx : p x ≠ ∞) (h : p x * q x y = p y * q y x) : mhMove p q x y = q x y := by
  unfold mhMove
  rw [← h, mul_comm, ENNReal.mul_div_cancel_right hx hpx, min_self]

theorem measurable_mhMove {p : X → ℝ≥0∞} (hp : Measurable p) {q : X → X → ℝ≥0∞}
    (hq : Measurable (Function.uncurry q)) : Measurable (Function.uncurry (mhMove p q)) := by
  have hqs : Measurable fun z : X × X => q z.2 z.1 := hq.comp measurable_swap
  exact hq.min (((hp.comp measurable_snd).mul hqs).div (hp.comp measurable_fst))

/-- The probability of staying put: the proposal is rejected. -/
noncomputable def mhStay (ν : Measure X) (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  1 - ∫⁻ y, mhMove p q x y ∂ν

/-- The law of the next state from `x`. -/
noncomputable def mhMeasure (ν : Measure X) (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x : X) :
    Measure X :=
  ν.withDensity (mhMove p q x) + mhStay ν p q x • Measure.dirac x

variable {ν : Measure X} [SFinite ν] {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞}

theorem mhMeasure_apply {A : Set X} (hA : MeasurableSet A) (x : X) :
    mhMeasure ν p q x A = ∫⁻ y in A, mhMove p q x y ∂ν + mhStay ν p q x * A.indicator 1 x := by
  unfold mhMeasure
  rw [Measure.add_apply, withDensity_apply _ hA, Measure.smul_apply, Measure.dirac_apply' _ hA,
    smul_eq_mul]

theorem measurable_mhStay (hp : Measurable p) (hq : Measurable (Function.uncurry q)) :
    Measurable (mhStay ν p q) :=
  measurable_const.sub (measurable_mhMove hp hq).lintegral_prod_right'

theorem measurable_mhMeasure_apply (hp : Measurable p) (hq : Measurable (Function.uncurry q))
    {A : Set X} (hA : MeasurableSet A) : Measurable fun x => mhMeasure ν p q x A := by
  simp_rw [mhMeasure_apply hA]
  exact (Measurable.lintegral_prod_right' (ν := ν.restrict A) (measurable_mhMove hp hq)).add
    ((measurable_mhStay (ν := ν) hp hq).mul (measurable_one.indicator hA))

/-- **The Metropolis–Hastings kernel.** -/
noncomputable def mhKernel (ν : Measure X) [SFinite ν] (p : X → ℝ≥0∞) (hp : Measurable p)
    (q : X → X → ℝ≥0∞) (hq : Measurable (Function.uncurry q)) : Kernel X X where
  toFun := mhMeasure ν p q
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hA =>
    measurable_mhMeasure_apply hp hq hA

variable (hp : Measurable p) (hq : Measurable (Function.uncurry q))

theorem mhKernel_apply (x : X) : mhKernel ν p hp q hq x = mhMeasure ν p q x := rfl

/-- **The Metropolis–Hastings kernel is a Markov kernel** when every proposal is a probability
density against `ν`. -/
theorem isMarkovKernel_mhKernel (hq1 : ∀ x, ∫⁻ y, q x y ∂ν = 1) :
    IsMarkovKernel (mhKernel ν p hp q hq) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [mhKernel_apply, mhMeasure_apply MeasurableSet.univ, Measure.restrict_univ,
    Set.indicator_univ, Pi.one_apply, mul_one, mhStay]
  have hle : ∫⁻ y, mhMove p q x y ∂ν ≤ 1 :=
    (lintegral_mono fun y => mhMove_le p q x y).trans (hq1 x).le
  exact add_tsub_cancel_of_le hle

/-- **The Metropolis–Hastings kernel is reversible with respect to `ν.withDensity p`.** -/
@[cites metropolis1953 hastings1970 tierney1998
  "the Metropolis–Hastings kernel is reversible with respect to its target"
  "Tierney gives the general state space form proved here"]
theorem isReversible_mhKernel (hpt : ∀ x, p x ≠ ∞) :
    (mhKernel ν p hp q hq).IsReversible (ν.withDensity p) := by
  intro A B hA hB
  have hm := measurable_mhMove (p := p) hp hq
  -- the flow written against `ν`
  have flow : ∀ {A B : Set X}, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, mhKernel ν p hp q hq x B ∂ν.withDensity p
        = ∫⁻ x in A, ∫⁻ y in B, p x * mhMove p q x y ∂ν ∂ν
          + ∫⁻ x, (A ∩ B).indicator (fun x => p x * mhStay ν p q x) x ∂ν := by
    intro A B hA hB
    have hmeas : Measurable fun x => mhKernel ν p hp q hq x B :=
      Kernel.measurable_coe _ hB
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hp hmeas hA]
    simp_rw [Pi.mul_apply, mhKernel_apply, mhMeasure_apply hB, mul_add]
    have h1 : Measurable fun x => p x * ∫⁻ y in B, mhMove p q x y ∂ν :=
      hp.mul hm.lintegral_prod_right'
    rw [lintegral_add_left h1]
    congr 1
    · refine lintegral_congr fun x => ?_
      have hmx : Measurable (mhMove p q x) := hm.comp measurable_prodMk_left
      rw [lintegral_const_mul _ hmx]
    · rw [← lintegral_indicator hA]
      refine lintegral_congr fun x => ?_
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB, Set.indicator]
  rw [flow hA hB, flow hB hA, Set.inter_comm]
  congr 1
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun y => lintegral_congr fun x => ?_
    exact mul_mhMove_comm hpt q x y
  · exact ((hp.comp measurable_fst).mul hm).aemeasurable

/-- **`ν.withDensity p` is invariant** for the Metropolis–Hastings kernel. -/
theorem invariant_mhKernel (hq1 : ∀ x, ∫⁻ y, q x y ∂ν = 1) (hpt : ∀ x, p x ≠ ∞) :
    (mhKernel ν p hp q hq).Invariant (ν.withDensity p) :=
  haveI := isMarkovKernel_mhKernel hp hq hq1
  (isReversible_mhKernel hp hq hpt).invariant

end PhyloLean
