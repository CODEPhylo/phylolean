import PhyloLean.Cites
import PhyloLean.Probability.Contraction
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Markov chains on a measurable space

A Markov kernel `P` on a measurable space `X` moves a state `x` to a state drawn from `P x`. A
probability measure `π` is invariant when `π.bind P = π` (`Kernel.Invariant`, Mathlib), and `P` is
reversible with respect to `π` when the flow from `A` to `B` equals the flow from `B` to `A`
(`Kernel.IsReversible`, Mathlib). This file turns these into statements about the operator
`f ↦ (x ↦ ∫ f d(P x))` on bounded measurable functions and about the law of the chain.

| Object | Meaning |
|---|---|
| `BddMeas f` | `f` is measurable and bounded |
| `kernelOp P f x` | `∫ y, f y ∂P x`, the one-step conditional expectation |
| `law P μ k` | the law of the chain after `k` steps from the initial law `μ` |

| Theorem | Statement |
|---|---|
| `BddMeas.op` | the operator keeps bounded measurable functions |
| `kernelOp_add`, `kernelOp_smul`, `kernelOp_const`, `kernelOp_nonneg` | it is linear, fixes constants and is positive |
| `Kernel.IsReversible.map_swap` | **reversibility is the symmetry of `π ⊗ₘ P`** |
| `Kernel.IsReversible.integral_mul_kernelOp` | **reversibility makes the operator self-adjoint**: `∫ g (P f) dπ = ∫ f (P g) dπ` |
| `Kernel.Invariant.integral_kernelOp` | **an invariant law is preserved in mean**: `∫ P f dπ = ∫ f dπ` |
| `law_withDensity` | **for a reversible kernel the law after `k` steps from the density `ρ` against `π` has density `P^k ρ`** |
| `abs_withDensity_sub_le` | the probability of an event under a density `g` differs from its `π`-probability by at most `½ ∫ |g - 1| dπ` |
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {X : Type*} [MeasurableSpace X]

/-! ### Bounded measurable functions -/

/-- Bounded and measurable. -/
def BddMeas (f : X → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C

namespace BddMeas

variable {f g : X → ℝ}

theorem integrable (h : BddMeas f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hm, C, hC⟩ := h
  exact Integrable.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)

theorem memLp (h : BddMeas f) (μ : Measure X) [IsFiniteMeasure μ] : MemLp f 2 μ := by
  obtain ⟨hm, C, hC⟩ := h
  exact MemLp.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)

theorem const (c : ℝ) : BddMeas fun _ : X => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem add (hf : BddMeas f) (hg : BddMeas g) : BddMeas fun x => f x + g x := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', D, hD⟩ := hg
  exact ⟨hm.add hm', C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem sub (hf : BddMeas f) (hg : BddMeas g) : BddMeas fun x => f x - g x := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', D, hD⟩ := hg
  exact ⟨hm.sub hm', C + D, fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

theorem mul (hf : BddMeas f) (hg : BddMeas g) : BddMeas fun x => f x * g x := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', D, hD⟩ := hg
  refine ⟨hm.mul hm', C * D, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem const_mul (c : ℝ) (hf : BddMeas f) : BddMeas fun x => c * f x := (const c).mul hf

theorem indicator {A : Set X} (hA : MeasurableSet A) : BddMeas (A.indicator fun _ => (1 : ℝ)) :=
  ⟨measurable_const.indicator hA, 1, fun x => by by_cases h : x ∈ A <;> simp [h]⟩

end BddMeas

/-! ### The operator of a kernel -/

/-- The one-step conditional expectation: `(P f) x = ∫ f d(P x)`. -/
noncomputable def kernelOp (P : Kernel X X) (f : X → ℝ) (x : X) : ℝ := ∫ y, f y ∂P x

variable {P : Kernel X X}

theorem measurable_kernelOp [IsSFiniteKernel P] {f : X → ℝ} (hf : Measurable f) :
    Measurable (kernelOp P f) :=
  ((hf.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := P)).measurable

theorem abs_kernelOp_le [IsMarkovKernel P] {f : X → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : X) :
    |kernelOp P f x| ≤ C := by
  unfold kernelOp
  have h := norm_integral_le_of_norm_le_const (μ := P x) (f := f) (C := C)
    (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC y)
  simpa [Real.norm_eq_abs] using h

theorem BddMeas.op [IsMarkovKernel P] {f : X → ℝ} (hf : BddMeas f) :
    BddMeas (kernelOp P f) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact ⟨measurable_kernelOp hm, C, abs_kernelOp_le hC⟩

theorem BddMeas.iterate [IsMarkovKernel P] {f : X → ℝ} (hf : BddMeas f) (k : ℕ) :
    BddMeas ((PhyloLean.kernelOp P)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.op

theorem kernelOp_add [IsMarkovKernel P] {f g : X → ℝ} (hf : BddMeas f) (hg : BddMeas g) :
    kernelOp P (fun x => f x + g x) = fun x => kernelOp P f x + kernelOp P g x := by
  funext x
  exact integral_add (hf.integrable _) (hg.integrable _)

theorem kernelOp_smul (c : ℝ) (f : X → ℝ) :
    kernelOp P (fun x => c * f x) = fun x => c * kernelOp P f x := by
  funext x
  exact integral_const_mul c _

theorem kernelOp_const [IsMarkovKernel P] (c : ℝ) : kernelOp P (fun _ => c) = fun _ => c := by
  funext x
  simp [kernelOp]

theorem kernelOp_nonneg {f : X → ℝ} (h0 : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ kernelOp P f x :=
  integral_nonneg h0

theorem iterate_kernelOp_nonneg [IsMarkovKernel P] {f : X → ℝ} (h0 : ∀ x, 0 ≤ f x) (k : ℕ)
    (x : X) : 0 ≤ (kernelOp P)^[k] f x := by
  induction k generalizing x with
  | zero => exact h0 x
  | succ k ih => rw [Function.iterate_succ_apply']; exact kernelOp_nonneg ih x

theorem kernelOp_indicator [IsMarkovKernel P] {A : Set X} (hA : MeasurableSet A) (x : X) :
    P x A = ENNReal.ofReal (kernelOp P (A.indicator fun _ => (1 : ℝ)) x) := by
  unfold kernelOp
  change P x A = ENNReal.ofReal (∫ y, A.indicator 1 y ∂P x)
  rw [integral_indicator_one hA, ofReal_measureReal]

theorem iterate_kernelOp_sub_const [IsMarkovKernel P] {ρ : X → ℝ} (hρ : BddMeas ρ) (c : ℝ)
    (k : ℕ) : (kernelOp P)^[k] (fun x => ρ x - c) = fun x => (kernelOp P)^[k] ρ x - c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have h1 : (fun x => (kernelOp P)^[k] ρ x - c)
        = fun x => (kernelOp P)^[k] ρ x + (fun _ => -c) x := by
      funext x; simp [sub_eq_add_neg]
    rw [h1, kernelOp_add (hρ.iterate k) (BddMeas.const _), kernelOp_const]
    funext x; simp [sub_eq_add_neg]

theorem BddMeas.comp_snd {f : X → ℝ} (hf : BddMeas f) : BddMeas fun z : X × X => f z.2 := by
  obtain ⟨hm, C, hC⟩ := hf
  exact ⟨hm.comp measurable_snd, C, fun z => hC z.2⟩

theorem BddMeas.comp_fst {f : X → ℝ} (hf : BddMeas f) : BddMeas fun z : X × X => f z.1 := by
  obtain ⟨hm, C, hC⟩ := hf
  exact ⟨hm.comp measurable_fst, C, fun z => hC z.1⟩

/-! ### Invariance and reversibility -/

variable {π : Measure X}

/-- **An invariant law is preserved in mean**: `∫ P f dπ = ∫ f dπ`. -/
theorem integral_kernelOp_of_invariant [IsMarkovKernel P] [IsFiniteMeasure π] (h : P.Invariant π)
    {f : X → ℝ} (hf : BddMeas f) : ∫ x, kernelOp P f x ∂π = ∫ x, f x ∂π := by
  have hi : Integrable (fun z : X × X => f z.2) (π ⊗ₘ P) := hf.comp_snd.integrable _
  conv_rhs => rw [← h.def, ← Measure.snd_compProd π P,
    Measure.snd, integral_map measurable_snd.aemeasurable hf.1.aestronglyMeasurable]
  exact (Measure.integral_compProd hi).symm

/-- **Reversibility is the symmetry of the joint law of two successive states**: `π ⊗ₘ P` is
unchanged by swapping the coordinates. -/
theorem isReversible_map_swap [IsMarkovKernel P] [IsFiniteMeasure π] (h : P.IsReversible π) :
    (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P := by
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
      Measure.compProd_apply_prod hB hA, Measure.compProd_apply_prod hA hB]
    exact (h hA hB).symm
  · rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ]

theorem integral_mul_kernelOp_eq [IsMarkovKernel P] [IsFiniteMeasure π] {u v : X → ℝ}
    (hu : BddMeas u) (hv : BddMeas v) :
    ∫ x, u x * kernelOp P v x ∂π = ∫ z, u z.1 * v z.2 ∂(π ⊗ₘ P) := by
  rw [Measure.integral_compProd ((hu.comp_fst.mul hv.comp_snd).integrable _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (integral_const_mul _ _).symm

/-- **A reversible kernel is self-adjoint** in `L²(π)`: `∫ g (P f) dπ = ∫ f (P g) dπ`. -/
@[cites kelly1979
  "reversibility makes the transition operator self-adjoint in `L²(π)`"
  "standard"]
theorem integral_mul_kernelOp_comm [IsMarkovKernel P] [IsFiniteMeasure π] (h : P.IsReversible π)
    {f g : X → ℝ} (hf : BddMeas f) (hg : BddMeas g) :
    ∫ x, g x * kernelOp P f x ∂π = ∫ x, f x * kernelOp P g x ∂π := by
  rw [integral_mul_kernelOp_eq hg hf, integral_mul_kernelOp_eq hf hg]
  conv_lhs => rw [← isReversible_map_swap h]
  rw [integral_map measurable_swap.aemeasurable (hg.comp_fst.mul hf.comp_snd).1.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

theorem integral_iterate_kernelOp [IsMarkovKernel P] [IsFiniteMeasure π] (h : P.Invariant π)
    {f : X → ℝ} (hf : BddMeas f) (k : ℕ) :
    ∫ x, (kernelOp P)^[k] f x ∂π = ∫ x, f x ∂π := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', integral_kernelOp_of_invariant h (hf.iterate k), ih]

/-! ### The law of the chain -/

/-- The law of the chain after `k` steps from the initial law `μ`. -/
noncomputable def law (P : Kernel X X) (μ : Measure X) : ℕ → Measure X
  | 0 => μ
  | k + 1 => (law P μ k).bind P

/-- **One step of a reversible chain takes the density `ρ` against `π` to the density `P ρ`.** -/
theorem bind_withDensity [IsMarkovKernel P] [IsFiniteMeasure π] (h : P.IsReversible π)
    {ρ : X → ℝ} (hρ : BddMeas ρ) (h0 : ∀ x, 0 ≤ ρ x) :
    (π.withDensity fun x => ENNReal.ofReal (ρ x)).bind P
      = π.withDensity fun x => ENNReal.ofReal (kernelOp P ρ x) := by
  ext A hA
  have hP0 := kernelOp_nonneg (P := P) h0
  have hI0 := kernelOp_nonneg (P := P) (f := A.indicator fun _ => (1 : ℝ)) (fun x => by
    by_cases hx : x ∈ A <;> simp [hx])
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), withDensity_apply _ hA,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable fun x => ENNReal.ofReal (ρ x) from ENNReal.measurable_ofReal.comp hρ.1)
      (Kernel.measurable_coe _ hA)]
  have hl : ∀ x, ((fun x => ENNReal.ofReal (ρ x)) * fun x => P x A) x
      = ENNReal.ofReal (ρ x * kernelOp P (A.indicator fun _ => (1 : ℝ)) x) := by
    intro x
    rw [Pi.mul_apply, kernelOp_indicator hA x, ENNReal.ofReal_mul (h0 x)]
  simp_rw [hl]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((hρ.mul (BddMeas.indicator hA).op).integrable _)
      (Eventually.of_forall fun x => mul_nonneg (h0 x) (hI0 x)),
    integral_mul_kernelOp_comm h (BddMeas.indicator hA) hρ,
    ← ofReal_integral_eq_lintegral_ofReal (hρ.op.integrable _).restrict
      (Eventually.of_forall hP0),
    ← integral_indicator hA]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

/-- **The law after `k` steps of a reversible chain from the density `ρ` against `π` has density
`P^k ρ`.** -/
theorem law_withDensity [IsMarkovKernel P] [IsFiniteMeasure π] (h : P.IsReversible π)
    {ρ : X → ℝ} (hρ : BddMeas ρ) (h0 : ∀ x, 0 ≤ ρ x) (k : ℕ) :
    law P (π.withDensity fun x => ENNReal.ofReal (ρ x)) k
      = π.withDensity fun x => ENNReal.ofReal ((kernelOp P)^[k] ρ x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [law, ih, bind_withDensity h (hρ.iterate k) (iterate_kernelOp_nonneg h0 k)]
    simp_rw [Function.iterate_succ_apply']

/-- The probability of an event under a law with density `g` against a probability measure `μ`
differs from its `μ`-probability by at most half the `L¹` distance of `g` from `1`. -/
theorem abs_withDensity_sub_le (μ : Measure X) [IsProbabilityMeasure μ] {g : X → ℝ}
    (hg : BddMeas g) (h0 : ∀ x, 0 ≤ g x) (h1 : ∫ x, g x ∂μ = 1) {A : Set X}
    (hA : MeasurableSet A) :
    |(μ.withDensity fun x => ENNReal.ofReal (g x)).real A - μ.real A|
      ≤ 1 / 2 * ∫ x, |g x - 1| ∂μ := by
  have hh : BddMeas fun x => g x - 1 := hg.sub (BddMeas.const 1)
  have hi := hh.integrable μ
  have hia : Integrable (fun x => |g x - 1|) μ := hi.abs
  have e1 : (μ.withDensity fun x => ENNReal.ofReal (g x)).real A = ∫ x in A, g x ∂μ := by
    rw [Measure.real, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal (hg.integrable μ).restrict
        (Eventually.of_forall h0),
      ENNReal.toReal_ofReal (integral_nonneg h0)]
  have e2 : μ.real A = ∫ x in A, (1 : ℝ) ∂μ := by simp
  have e3 : ∫ x in A, g x ∂μ - ∫ x in A, (1 : ℝ) ∂μ = ∫ x in A, (g x - 1) ∂μ :=
    (integral_sub (hg.integrable μ).restrict (integrable_const _)).symm
  have hsum : ∫ x in A, (g x - 1) ∂μ + ∫ x in Aᶜ, (g x - 1) ∂μ = 0 := by
    rw [integral_add_compl hA hi, integral_sub (hg.integrable μ) (integrable_const _), h1]
    simp
  have habs : ∫ x in A, |g x - 1| ∂μ + ∫ x in Aᶜ, |g x - 1| ∂μ = ∫ x, |g x - 1| ∂μ :=
    integral_add_compl hA hia
  have b1 : |∫ x in A, (g x - 1) ∂μ| ≤ ∫ x in A, |g x - 1| ∂μ := abs_integral_le_integral_abs
  have b2 : |∫ x in Aᶜ, (g x - 1) ∂μ| ≤ ∫ x in Aᶜ, |g x - 1| ∂μ := abs_integral_le_integral_abs
  rw [e1, e2, e3]
  have e4 : ∫ x in Aᶜ, (g x - 1) ∂μ = -∫ x in A, (g x - 1) ∂μ := by linarith
  rw [e4, abs_neg] at b2
  linarith

end PhyloLean
