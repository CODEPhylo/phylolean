import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# From a Poincaré inequality to contraction and a mixing time

The abstract half of a mixing argument; `Probability/MarkovMixing.lean` applies it to Markov
kernels and gives the number of steps (`mixing_time_bound_of_le`).

* `contraction_step`, `contraction_pow`: a symmetric positive semidefinite operator that satisfies a
  Poincaré inequality with constant `c` on an invariant subspace contracts the norm by `1 - 1/c`
  per step there. No spectral theory is used, only the Cauchy-Schwarz inequality for the form
  `(f, g) ↦ ⟨f, P g⟩`.
* `integral_abs_le_sqrt`, `integral_sub_one_sq_le`: the two facts that turn the `L²` contraction into
  a total variation bound from a start with density at most `M`.
-/

open MeasureTheory

namespace PhyloLean

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Cauchy-Schwarz for a symmetric positive semidefinite bilinear form. -/
theorem semi_inner_mul_le (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ x y, q x y = q y x)
    (hpos : ∀ x, 0 ≤ q x x) (x y : V) : q x y * q x y ≤ q x x * q y y := by
  have h : ∀ t : ℝ, 0 ≤ q y y * (t * t) + 2 * q x y * t + q x x := by
    intro t
    have := hpos (x + t • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [hsymm y x] at this
    nlinarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith

/-- One step: `‖P f‖² ≤ (1 - 1/c)² ‖f‖²` on the invariant subspace where the Poincaré inequality
`‖f‖² ≤ c (‖f‖² - ⟨f, P f⟩)` holds. -/
theorem contraction_step (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (P : V →ₗ[ℝ] V)
    (hBsymm : ∀ f g, B f g = B g f) (hBpos : ∀ f, 0 ≤ B f f)
    (hPsymm : ∀ f g, B (P f) g = B f (P g)) (hPpos : ∀ f, 0 ≤ B f (P f))
    (W : Submodule ℝ V) (hW : ∀ f ∈ W, P f ∈ W)
    {c : ℝ} (hc : 1 ≤ c) (hpoinc : ∀ f ∈ W, B f f ≤ c * (B f f - B f (P f)))
    (f : V) (hf : f ∈ W) : B (P f) (P f) ≤ (1 - 1 / c) ^ 2 * B f f := by
  have hc0 : 0 < c := by linarith
  set r : ℝ := 1 - 1 / c with hr
  have hr0 : 0 ≤ r := by
    rw [hr, sub_nonneg, div_le_one hc0]; exact hc
  -- the Poincaré inequality as a bound on `⟨g, P g⟩`
  have hq : ∀ g ∈ W, B g (P g) ≤ r * B g g := by
    intro g hg
    have h1 := hpoinc g hg
    have : B g (P g) ≤ B g g - B g g / c := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hc0]
      linarith
    calc B g (P g) ≤ B g g - B g g / c := this
      _ = r * B g g := by rw [hr]; ring
  -- Cauchy-Schwarz for the form `(x, y) ↦ ⟨x, P y⟩`
  let q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := B.compl₂ P
  have hqsymm : ∀ x y, q x y = q y x := by
    intro x y
    simp only [q, LinearMap.compl₂_apply]
    rw [← hPsymm x y, hBsymm]
  have hqpos : ∀ x, 0 ≤ q x x := fun x => by simpa [q] using hPpos x
  have hcs := semi_inner_mul_le q hqsymm hqpos (P f) f
  simp only [q, LinearMap.compl₂_apply] at hcs
  set N : ℝ := B (P f) (P f) with hN
  have hN0 : 0 ≤ N := hBpos _
  have h1 : B (P f) (P (P f)) ≤ r * N := hq (P f) (hW f hf)
  have h2 : B f (P f) ≤ r * B f f := hq f hf
  have h3 : 0 ≤ B f (P f) := hPpos f
  have h4 : 0 ≤ B (P f) (P (P f)) := hPpos _
  have h5 : 0 ≤ B f f := hBpos f
  -- `N² ≤ (r N) (r ‖f‖²)`
  have h6 : N * N ≤ (r * N) * (r * B f f) :=
    hcs.trans (mul_le_mul h1 h2 h3 (mul_nonneg hr0 hN0))
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : N * N ≤ (r ^ 2 * B f f) * N := by nlinarith
    exact le_of_mul_le_mul_right this hpos

/-- `k` steps: `‖P^k f‖² ≤ (1 - 1/c)^(2k) ‖f‖²`. -/
theorem contraction_pow (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (P : V →ₗ[ℝ] V)
    (hBsymm : ∀ f g, B f g = B g f) (hBpos : ∀ f, 0 ≤ B f f)
    (hPsymm : ∀ f g, B (P f) g = B f (P g)) (hPpos : ∀ f, 0 ≤ B f (P f))
    (W : Submodule ℝ V) (hW : ∀ f ∈ W, P f ∈ W)
    {c : ℝ} (hc : 1 ≤ c) (hpoinc : ∀ f ∈ W, B f f ≤ c * (B f f - B f (P f)))
    (f : V) (hf : f ∈ W) (k : ℕ) :
    B ((P ^ k) f) ((P ^ k) f) ≤ ((1 - 1 / c) ^ 2) ^ k * B f f := by
  have hmem : ∀ k : ℕ, (P ^ k) f ∈ W := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [pow_succ']
      change P ((P ^ k) f) ∈ W
      exact hW _ ih
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change B (P ((P ^ k) f)) (P ((P ^ k) f)) ≤ _
    calc B (P ((P ^ k) f)) (P ((P ^ k) f))
        ≤ (1 - 1 / c) ^ 2 * B ((P ^ k) f) ((P ^ k) f) :=
          contraction_step B P hBsymm hBpos hPsymm hPpos W hW hc hpoinc _ (hmem k)
      _ ≤ (1 - 1 / c) ^ 2 * (((1 - 1 / c) ^ 2) ^ k * B f f) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ((1 - 1 / c) ^ 2) ^ (k + 1) * B f f := by ring

end Abstract

section WarmStart

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- `‖g‖₁ ≤ ‖g‖₂` on a probability space. -/
theorem integral_abs_le_sqrt {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    ∫ ω, |g ω| ∂μ ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hint : Integrable g μ := hg.integrable one_le_two
  have hsq : Integrable (fun ω => g ω ^ 2) μ := hg.integrable_sq
  apply Real.le_sqrt_of_sq_le
  -- `(∫ |g|)² ≤ ∫ g²` because `∫ (|g| - m)² ≥ 0` with `m = ∫ |g|`
  set m : ℝ := ∫ ω, |g ω| ∂μ with hm
  have habs : Integrable (fun ω => |g ω|) μ := hint.abs
  have h0 : 0 ≤ ∫ ω, (|g ω| - m) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hexp : ∫ ω, (|g ω| - m) ^ 2 ∂μ = ∫ ω, g ω ^ 2 ∂μ - m ^ 2 := by
    have : (fun ω => (|g ω| - m) ^ 2) = fun ω => g ω ^ 2 - 2 * m * |g ω| + m ^ 2 := by
      funext ω; rw [sub_sq, sq_abs]; ring
    have hc1 : ∫ _ω : Ω, m ^ 2 ∂μ = m ^ 2 := by simp
    rw [this, integral_add (f := fun ω => g ω ^ 2 - 2 * m * |g ω|) (g := fun _ => m ^ 2)
        (hsq.sub (habs.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω => g ω ^ 2) (g := fun ω => 2 * m * |g ω|) hsq (habs.const_mul _),
      integral_const_mul, hc1, ← hm]
    ring
  linarith

/-- A density bounded by `M` is within `√(M - 1)` of `1` in `L²`. -/
theorem integral_sub_one_sq_le {ρ : Ω → ℝ} {M : ℝ} (hρ : Integrable ρ μ)
    (h0 : ∀ᵐ ω ∂μ, 0 ≤ ρ ω) (hM : ∀ᵐ ω ∂μ, ρ ω ≤ M) (h1 : ∫ ω, ρ ω ∂μ = 1) :
    ∫ ω, (ρ ω - 1) ^ 2 ∂μ ≤ M - 1 := by
  have hle : ∀ᵐ ω ∂μ, (ρ ω - 1) ^ 2 ≤ (M - 2) * ρ ω + 1 := by
    filter_upwards [h0, hM] with ω a b
    nlinarith [mul_nonneg a (sub_nonneg.2 b)]
  have hint : Integrable (fun ω => (M - 2) * ρ ω + 1) μ :=
    (hρ.const_mul _).add (integrable_const _)
  calc ∫ ω, (ρ ω - 1) ^ 2 ∂μ ≤ ∫ ω, ((M - 2) * ρ ω + 1) ∂μ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _) hint hle
    _ = M - 1 := by
        have hc1 : ∫ _ω : Ω, (1 : ℝ) ∂μ = 1 := by simp
        rw [integral_add (f := fun ω => (M - 2) * ρ ω) (g := fun _ => (1 : ℝ))
          (hρ.const_mul _) (integrable_const _), integral_const_mul, h1, hc1]
        ring

end WarmStart

end PhyloLean
