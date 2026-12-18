import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# The functions of the birth-death-sampling model

The birth-death process with birth rate `λ`, death rate `μ`, sampling through time at rate `ψ`
(a sampled lineage is removed) and sampling probability `ρ` at the present (Stadler 2010). Time is
measured as height, backwards from the present at `0`. Two functions describe a lineage alive at
height `t`:

* `p₀ t`, the probability that it has no sampled descendant, solves
  `p₀' = μ - (λ + μ + ψ) p₀ + λ p₀²` with `p₀ 0 = 1 - ρ`;
* the probability that it has exactly one sampled descendant, sampled at the present, solves the
  linear equation `p₁' = -(λ + μ + ψ) p₁ + 2 λ p₀ p₁` with `p₁ 0 = ρ`.

The probability of the history of one edge of a reconstructed tree, from height `top` down to
height `bot`, with no other sampled descendant, is `p₁ top / p₁ bot`, and it is unchanged when
`p₁` is multiplied by a constant. The tree density uses `g = p₁ / (4 ρ)`, which solves the same
linear equation with `g 0 = 1/4` and does not depend on `ρ` in its normalisation, so it is also
right for `ρ = 0`.

Stadler's closed form is `g = 1 / B²` with

  `B t = e^{-c₁ t / 2} (1 - c₂) + e^{c₁ t / 2} (1 + c₂)`,
  `c₁ = √((λ - μ - ψ)² + 4 λ ψ)`, `c₂ = -(λ - μ - 2 λ ρ - ψ) / c₁`,

and `p₀ = (λ + μ + ψ - 2 B' / B) / (2 λ)`. This file proves that these solve the two equations
with the right initial values, and that `B` is positive at every height when `c₁ > 0` and
`c₂ > -1`, which hold for `λ > 0`, `ρ ≥ 0` and `ψ > 0`, and also for `ψ = 0`, `ρ > 0`.

| Object | Meaning |
|---|---|
| `bdsC1`, `bdsC2` | the constants `c₁`, `c₂` |
| `bdsB`, `bdsB'` | `B` and its derivative |
| `bdsP0` | `p₀`, the probability of no sampled descendant |
| `bdsG` | `g = 1 / B²`, the probability of a single sampled descendant up to a constant |

| Theorem | Statement |
|---|---|
| `bdsC1_sq` | `c₁² = (λ + μ + ψ)² - 4 λ μ` |
| `hasDerivAt_bdsP0`, `bdsP0_zero` | **`p₀' = μ - (λ + μ + ψ) p₀ + λ p₀²`, `p₀ 0 = 1 - ρ`** |
| `hasDerivAt_bdsG`, `bdsG_zero` | **`g' = -(λ + μ + ψ) g + 2 λ p₀ g`, `g 0 = 1/4`** |
| `bdsB_pos`, `bdsG_pos` | `B t > 0` and `g t > 0` at every height `t ≥ 0` |
| `bdsC1_pos`, `bdsC2_gt` | `c₁ > 0`, `c₂ > -1` for `λ > 0`, `ρ ≥ 0`, `ψ > 0` |
-/

open Real

namespace PhyloLean

variable (lam mu psi rho : ℝ)

/-- `c₁ = √((λ - μ - ψ)² + 4 λ ψ)`. -/
noncomputable def bdsC1 : ℝ := Real.sqrt ((lam - mu - psi) ^ 2 + 4 * lam * psi)

/-- `c₂ = -(λ - μ - 2 λ ρ - ψ) / c₁`. -/
noncomputable def bdsC2 : ℝ := -(lam - mu - 2 * lam * rho - psi) / bdsC1 lam mu psi

/-- `B t = e^{-c₁ t / 2} (1 - c₂) + e^{c₁ t / 2} (1 + c₂)`. -/
noncomputable def bdsB (t : ℝ) : ℝ :=
  exp (-(bdsC1 lam mu psi * t / 2)) * (1 - bdsC2 lam mu psi rho)
    + exp (bdsC1 lam mu psi * t / 2) * (1 + bdsC2 lam mu psi rho)

/-- The derivative of `B`. -/
noncomputable def bdsB' (t : ℝ) : ℝ :=
  bdsC1 lam mu psi / 2 * (exp (bdsC1 lam mu psi * t / 2) * (1 + bdsC2 lam mu psi rho)
    - exp (-(bdsC1 lam mu psi * t / 2)) * (1 - bdsC2 lam mu psi rho))

/-- `p₀ = (λ + μ + ψ - 2 B' / B) / (2 λ)`: the probability that a lineage at height `t` has no
sampled descendant. -/
noncomputable def bdsP0 (t : ℝ) : ℝ :=
  (lam + mu + psi - 2 * (bdsB' lam mu psi rho t / bdsB lam mu psi rho t)) / (2 * lam)

/-- `g = 1 / B²`: the probability that a lineage at height `t` has exactly one sampled
descendant, sampled at the present, up to a constant factor. -/
noncomputable def bdsG (t : ℝ) : ℝ := 1 / bdsB lam mu psi rho t ^ 2

variable {lam mu psi rho}

theorem bdsC1_sq (h : 0 ≤ lam * psi) :
    bdsC1 lam mu psi ^ 2 = (lam + mu + psi) ^ 2 - 4 * lam * mu := by
  unfold bdsC1
  rw [Real.sq_sqrt (by nlinarith [sq_nonneg (lam - mu - psi)])]
  ring

theorem hasDerivAt_exp_mul (k t : ℝ) : HasDerivAt (fun t => exp (k * t)) (exp (k * t) * k) t := by
  have := ((hasDerivAt_id' t).const_mul k).exp
  rwa [mul_one] at this

theorem bdsB_eq : bdsB lam mu psi rho = fun t =>
    exp (-(bdsC1 lam mu psi / 2) * t) * (1 - bdsC2 lam mu psi rho)
      + exp (bdsC1 lam mu psi / 2 * t) * (1 + bdsC2 lam mu psi rho) := by
  funext t; unfold bdsB; ring_nf

theorem bdsB'_eq : bdsB' lam mu psi rho = fun t =>
    bdsC1 lam mu psi / 2 * (exp (bdsC1 lam mu psi / 2 * t) * (1 + bdsC2 lam mu psi rho)
      - exp (-(bdsC1 lam mu psi / 2) * t) * (1 - bdsC2 lam mu psi rho)) := by
  funext t; unfold bdsB'; ring_nf

theorem hasDerivAt_bdsB (t : ℝ) :
    HasDerivAt (bdsB lam mu psi rho) (bdsB' lam mu psi rho t) t := by
  rw [bdsB_eq, bdsB'_eq]
  refine (((hasDerivAt_exp_mul _ t).mul_const _).add
    ((hasDerivAt_exp_mul _ t).mul_const _)).congr_deriv ?_
  ring

theorem hasDerivAt_bdsB' (t : ℝ) :
    HasDerivAt (bdsB' lam mu psi rho) (bdsC1 lam mu psi ^ 2 / 4 * bdsB lam mu psi rho t) t := by
  rw [bdsB_eq, bdsB'_eq]
  refine ((((hasDerivAt_exp_mul _ t).mul_const _).sub
    ((hasDerivAt_exp_mul _ t).mul_const _)).const_mul _).congr_deriv ?_
  ring

theorem bdsB_zero : bdsB lam mu psi rho 0 = 2 := by
  simp [bdsB]; ring

theorem bdsB'_zero : bdsB' lam mu psi rho 0 = bdsC1 lam mu psi * bdsC2 lam mu psi rho := by
  simp [bdsB']; ring

/-- **The equation for `p₀`.** -/
theorem hasDerivAt_bdsP0 (h : 0 ≤ lam * psi) (hl : lam ≠ 0) {t : ℝ}
    (hB : bdsB lam mu psi rho t ≠ 0) :
    HasDerivAt (bdsP0 lam mu psi rho)
      (mu - (lam + mu + psi) * bdsP0 lam mu psi rho t + lam * bdsP0 lam mu psi rho t ^ 2) t := by
  have hc := bdsC1_sq (mu := mu) h
  have hu := (hasDerivAt_bdsB' (lam := lam) (mu := mu) (psi := psi) (rho := rho) t).div
    (hasDerivAt_bdsB t) hB
  have := ((hu.const_mul 2).const_sub (lam + mu + psi)).div_const (2 * lam)
  refine this.congr_deriv ?_
  unfold bdsP0
  field_simp
  linear_combination (-4 * bdsB lam mu psi rho t ^ 2) * hc

theorem bdsP0_zero (hl : lam ≠ 0) (hc1 : bdsC1 lam mu psi ≠ 0) :
    bdsP0 lam mu psi rho 0 = 1 - rho := by
  unfold bdsP0
  rw [bdsB_zero, bdsB'_zero, bdsC2]
  field_simp
  ring

/-- **The equation for `g`.** -/
theorem hasDerivAt_bdsG (hl : lam ≠ 0) {t : ℝ} (hB : bdsB lam mu psi rho t ≠ 0) :
    HasDerivAt (bdsG lam mu psi rho)
      (-(lam + mu + psi) * bdsG lam mu psi rho t
        + 2 * lam * bdsP0 lam mu psi rho t * bdsG lam mu psi rho t) t := by
  have h := ((hasDerivAt_bdsB (lam := lam) (mu := mu) (psi := psi) (rho := rho) t).pow 2).inv
    (pow_ne_zero 2 hB)
  have e : bdsG lam mu psi rho = fun t => (bdsB lam mu psi rho t ^ 2)⁻¹ := by
    funext t; simp [bdsG]
  rw [e]
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  unfold bdsP0
  field_simp
  push_cast
  ring

theorem bdsG_zero : bdsG lam mu psi rho 0 = 1 / 4 := by
  rw [bdsG, bdsB_zero]; norm_num

/-- **`B` is positive at every height** when `c₁ > 0` and `c₂ > -1`. -/
theorem bdsB_pos (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {t : ℝ}
    (ht : 0 ≤ t) : 0 < bdsB lam mu psi rho t := by
  unfold bdsB
  set c := bdsC1 lam mu psi
  set d := bdsC2 lam mu psi rho
  have e1 : exp (-(c * t / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have e2 : 1 ≤ exp (c * t / 2) := Real.one_le_exp (by positivity)
  have p1 := Real.exp_pos (-(c * t / 2))
  by_cases hd : d ≤ 1
  · nlinarith
  · nlinarith

theorem bdsG_pos (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {t : ℝ}
    (ht : 0 ≤ t) : 0 < bdsG lam mu psi rho t := by
  unfold bdsG
  have := bdsB_pos hc1 hc2 ht
  positivity

theorem continuous_bdsB : Continuous (bdsB lam mu psi rho) := by
  unfold bdsB; fun_prop

theorem bdsC1_pos (hl : 0 < lam) (hp : 0 < psi) : 0 < bdsC1 lam mu psi :=
  Real.sqrt_pos.2 (by nlinarith [sq_nonneg (lam - mu - psi), mul_pos hl hp])

theorem bdsC2_gt (hl : 0 < lam) (hp : 0 < psi) (hr : 0 ≤ rho) : -1 < bdsC2 lam mu psi rho := by
  have hc := bdsC1_pos (mu := mu) hl hp
  have habs : |lam - mu - psi| < bdsC1 lam mu psi := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hl hp])
  have : lam - mu - 2 * lam * rho - psi < bdsC1 lam mu psi := by
    nlinarith [le_abs_self (lam - mu - psi), mul_nonneg hl.le hr]
  unfold bdsC2
  rw [lt_div_iff₀ hc]
  linarith

end PhyloLean
