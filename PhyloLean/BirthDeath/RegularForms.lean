import PhyloLean.BirthDeath.Forward.EpochAgesCPP
import PhyloLean.BirthDeath.Forward.BDTaxaOrigin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The closed forms of the birth-death-sampling model for every nonnegative sampling rate

Stadler's closed forms (`BirthDeath/SamplingFunctions`) contain `c₂ = … / c₁`, with
`c₁ = √((λ - μ - ψ)² + 4λψ)`. With serial sampling rate `ψ = 0`, `c₁ = |λ - μ|`, and at `λ = μ` they
are not the functions of the process (`bdsG_self`). Here the same functions are written so that
nothing degenerates. With

  `S(t) = sinh(c₁ t / 2) / c₁`, `S(t) = t / 2` at `c₁ = 0`,
  `κ = 2λρ - (λ - μ - ψ)`, `B(t) = cosh(c₁ t / 2) + κ S(t)`,

they are

  `p₀ = (λ + μ + ψ - 2 B'/B) / (2λ)`, `g = 1 / (4 B²)`,
  `∫₀ᵗ g = S / (2 B)`, `∫_t^∞ g = e^{-c₁ t / 2} / (2 (c₁ + κ) B)`.

`B` is half of `bdsB` where `c₁ ≠ 0`, and there these are `bdsP0`, `bdsG`, `agesU` and `bdsGTail`
(`regP0_eq_bdsP0`, …).

**What is needed of the rates.** `λ > 0`, `ψ ≥ 0` and `ρ ≥ 0` give `B > 0` at every `t ≥ 0`
(`regB_pos`), as `κ ≥ -c₁`: the equations, the initial values, `g > 0` and `∫₀ᵗ g` need no more. The
integral of `g` to infinity is finite when `c₁ + κ > 0` (`regCK_pos`): when `ρ > 0`, or `ψ > 0`, or
`λ < μ`. When `ρ = ψ = 0` and `λ ≥ μ` no lineage is ever sampled and `g` does not decay.

| Object | Meaning |
|---|---|
| `regS c t` | `sinh(c t / 2) / c`, `t / 2` at `c = 0` |
| `regK` | `κ = 2λρ - (λ - μ - ψ)` |
| `regB`, `regB'` | `B` and its derivative |
| `regP0`, `regG` | `p₀` and `g` |
| `regI`, `regU` | `∫₀ᵗ g` and `λ ∫₀ᵗ g` |
| `regGTail` | `∫_t^∞ g` |

| Theorem | Statement |
|---|---|
| `hasDerivAt_regP0`, `regP0_zero` | **the equation for `p₀`**, and `p₀(0) = 1 - ρ` |
| `hasDerivAt_regG`, `regG_zero` | **the equation for `g`**, and `g(0) = 1/4` |
| `hasDerivAt_regI`, `hasDerivAt_regGTail` | `regI' = g`, `regGTail' = -g` |
| `regB_pos`, `regG_pos` | `B > 0` and `g > 0` at every `t ≥ 0` |
| `regP0_mem_Icc` | `0 ≤ p₀ ≤ 1` for `μ ≥ 0`, `0 ≤ ρ ≤ 1` |
| `regP0_pos`, `regP0_lt_one` | `p₀ > 0` if `μ > 0` or `ρ < 1`; `p₀ < 1` if `ψ > 0` or `ρ > 0` |
| `tendsto_regGTail`, `regCK_pos` | the tail tends to `0`, and when it does |
| `regP0_eq_bdsP0`, `regG_eq_bdsG` | where `c₁ ≠ 0`, Stadler's forms |
| `regU_eq_agesU`, `regGTail_eq_bdsGTail` | the same |
| `regG_psi_zero`, `regP0_psi_zero` | **at `ψ = 0`, `bdG` and `bdP0`**, `λ = μ` included |
| `regU_psi_zero` | at `ψ = 0`, `4ρ u = bdW` |
| `regP0_restart`, `regG_restart` | the forms restarted at an age |
| `regI_restart`, `regGTail_restart` | the same |
-/

open Real MeasureTheory Set Filter Topology

namespace PhyloLean

/-! ### The two solutions of `f'' = c² f / 4` -/

/-- `sinh(c t / 2) / c`, and its limit `t / 2` at `c = 0`. -/
noncomputable def regS (c t : ℝ) : ℝ := if c = 0 then t / 2 else sinh (c * t / 2) / c

theorem regS_zero (c : ℝ) : regS c 0 = 0 := by simp [regS]

theorem mul_regS (c t : ℝ) : c * regS c t = sinh (c * t / 2) := by
  unfold regS
  split_ifs with h
  · simp [h]
  · field_simp

theorem hasDerivAt_half_mul (c t : ℝ) : HasDerivAt (fun t => c * t / 2) (c / 2) t := by
  have := ((hasDerivAt_id' t).const_mul c).div_const 2
  rwa [mul_one] at this

theorem hasDerivAt_regS (c t : ℝ) : HasDerivAt (regS c) (cosh (c * t / 2) / 2) t := by
  unfold regS
  split_ifs with h
  · subst h
    simpa using (hasDerivAt_id' t).div_const 2
  · refine ((hasDerivAt_half_mul c t).sinh.div_const c).congr_deriv ?_
    field_simp

theorem hasDerivAt_regC (c t : ℝ) :
    HasDerivAt (fun t => cosh (c * t / 2)) (c ^ 2 * regS c t / 2) t := by
  refine (hasDerivAt_half_mul c t).cosh.congr_deriv ?_
  rw [← mul_regS]; ring

theorem regC_sq_sub (c t : ℝ) : cosh (c * t / 2) ^ 2 - c ^ 2 * regS c t ^ 2 = 1 := by
  rw [← mul_pow, mul_regS, cosh_sq_sub_sinh_sq]

theorem regC_add (c a s : ℝ) : cosh (c * (a + s) / 2)
    = cosh (c * a / 2) * cosh (c * s / 2) + c ^ 2 * regS c a * regS c s := by
  rw [show c * (a + s) / 2 = c * a / 2 + c * s / 2 by ring, cosh_add, ← mul_regS, ← mul_regS]
  ring

theorem regS_add (c a s : ℝ) :
    regS c (a + s) = regS c a * cosh (c * s / 2) + cosh (c * a / 2) * regS c s := by
  by_cases h : c = 0
  · subst h; simp [regS]; ring
  · refine mul_left_cancel₀ h ?_
    have e1 := mul_regS c a
    have e2 := mul_regS c s
    rw [mul_regS, show c * (a + s) / 2 = c * a / 2 + c * s / 2 by ring, sinh_add, ← e1, ← e2]
    ring

theorem regS_nonneg {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) : 0 ≤ regS c t := by
  unfold regS
  split_ifs
  · positivity
  · exact div_nonneg (sinh_nonneg_iff.2 (by positivity)) hc

theorem regS_pos {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t) : 0 < regS c t := by
  unfold regS
  split_ifs with h
  · positivity
  · have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm h)
    exact div_pos (sinh_pos_iff.2 (by positivity)) hc'

/-- `cosh(c t / 2) - c S(t) = e^{-c t / 2}`. -/
theorem regC_sub (c t : ℝ) : cosh (c * t / 2) - c * regS c t = exp (-(c * t / 2)) := by
  rw [mul_regS, cosh_sub_sinh]

/-- `cosh(c t / 2) + c S(t) = e^{c t / 2}`. -/
theorem regC_add_self (c t : ℝ) : cosh (c * t / 2) + c * regS c t = exp (c * t / 2) := by
  rw [mul_regS, cosh_add_sinh]

theorem measurable_regS : Measurable fun q : ℝ × ℝ => regS q.1 q.2 := by
  unfold regS
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) (by fun_prop) ?_
  exact (measurable_sinh.comp (by fun_prop)).div measurable_fst

/-! ### The functions -/

variable (lam mu psi rho : ℝ)

/-- `κ = 2λρ - (λ - μ - ψ)`. -/
noncomputable def regK : ℝ := 2 * lam * rho - (lam - mu - psi)

/-- `B(t) = cosh(c₁ t / 2) + κ S(t)`, half of `bdsB` where `c₁ ≠ 0`. -/
noncomputable def regB (t : ℝ) : ℝ :=
  cosh (bdsC1 lam mu psi * t / 2) + regK lam mu psi rho * regS (bdsC1 lam mu psi) t

/-- The derivative of `B`. -/
noncomputable def regB' (t : ℝ) : ℝ :=
  (bdsC1 lam mu psi ^ 2 * regS (bdsC1 lam mu psi) t
    + regK lam mu psi rho * cosh (bdsC1 lam mu psi * t / 2)) / 2

/-- `p₀`, the probability that a lineage at height `t` has no sampled descendant. -/
noncomputable def regP0 (t : ℝ) : ℝ :=
  (lam + mu + psi - 2 * (regB' lam mu psi rho t / regB lam mu psi rho t)) / (2 * lam)

/-- `g`, the probability of exactly one sampled descendant, sampled at the present, up to a constant
factor: `g(0) = 1/4`. -/
noncomputable def regG (t : ℝ) : ℝ := 1 / (4 * regB lam mu psi rho t ^ 2)

/-- `∫₀ᵗ g`. -/
noncomputable def regI (t : ℝ) : ℝ :=
  regS (bdsC1 lam mu psi) t / (2 * regB lam mu psi rho t)

/-- `u(t) = λ ∫₀ᵗ g`. -/
noncomputable def regU (t : ℝ) : ℝ := lam * regI lam mu psi rho t

/-- `∫_t^∞ g`, for `c₁ + κ > 0`. -/
noncomputable def regGTail (t : ℝ) : ℝ :=
  exp (-(bdsC1 lam mu psi * t / 2))
    / (2 * (bdsC1 lam mu psi + regK lam mu psi rho) * regB lam mu psi rho t)

variable {lam mu psi rho}

theorem hasDerivAt_regB (t : ℝ) :
    HasDerivAt (regB lam mu psi rho) (regB' lam mu psi rho t) t := by
  refine ((hasDerivAt_regC _ t).add ((hasDerivAt_regS _ t).const_mul _)).congr_deriv ?_
  unfold regB'; ring

theorem hasDerivAt_regB' (t : ℝ) : HasDerivAt (regB' lam mu psi rho)
    (bdsC1 lam mu psi ^ 2 / 4 * regB lam mu psi rho t) t := by
  refine ((((hasDerivAt_regS _ t).const_mul _).add
    ((hasDerivAt_regC _ t).const_mul _)).div_const 2).congr_deriv ?_
  unfold regB; ring

theorem regB_zero : regB lam mu psi rho 0 = 1 := by simp [regB, regS_zero]

theorem regB'_zero : regB' lam mu psi rho 0 = regK lam mu psi rho / 2 := by
  simp [regB', regS_zero]

theorem regP0_zero (hl : lam ≠ 0) : regP0 lam mu psi rho 0 = 1 - rho := by
  rw [regP0, regB_zero, regB'_zero, regK]
  field_simp
  ring

theorem regG_zero : regG lam mu psi rho 0 = 1 / 4 := by rw [regG, regB_zero]; norm_num

theorem regI_zero : regI lam mu psi rho 0 = 0 := by rw [regI, regS_zero, zero_div]

theorem regU_zero : regU lam mu psi rho 0 = 0 := by rw [regU, regI_zero, mul_zero]

theorem regGTail_zero : regGTail lam mu psi rho 0
    = 1 / (2 * (bdsC1 lam mu psi + regK lam mu psi rho)) := by
  rw [regGTail, regB_zero]; simp

/-- **The equation for `p₀`.** -/
theorem hasDerivAt_regP0 (h : 0 ≤ lam * psi) (hl : lam ≠ 0) {t : ℝ}
    (hB : regB lam mu psi rho t ≠ 0) :
    HasDerivAt (regP0 lam mu psi rho)
      (mu - (lam + mu + psi) * regP0 lam mu psi rho t + lam * regP0 lam mu psi rho t ^ 2) t := by
  have hc := bdsC1_sq (mu := mu) h
  have hu := (hasDerivAt_regB' (lam := lam) (mu := mu) (psi := psi) (rho := rho) t).div
    (hasDerivAt_regB t) hB
  refine (((hu.const_mul 2).const_sub (lam + mu + psi)).div_const (2 * lam)).congr_deriv ?_
  unfold regP0
  field_simp
  linear_combination (-4 * regB lam mu psi rho t ^ 2) * hc

/-- **The equation for `g`.** -/
theorem hasDerivAt_regG (hl : lam ≠ 0) {t : ℝ} (hB : regB lam mu psi rho t ≠ 0) :
    HasDerivAt (regG lam mu psi rho)
      (-(lam + mu + psi) * regG lam mu psi rho t
        + 2 * lam * regP0 lam mu psi rho t * regG lam mu psi rho t) t := by
  have h := (((hasDerivAt_regB (lam := lam) (mu := mu) (psi := psi) (rho := rho) t).fun_pow
    2).const_mul 4).fun_inv (mul_ne_zero four_ne_zero (pow_ne_zero 2 hB))
  have e : regG lam mu psi rho = fun t => (4 * regB lam mu psi rho t ^ 2)⁻¹ := by
    funext t; simp [regG]
  rw [e]
  refine h.congr_deriv ?_
  simp only
  unfold regP0
  field_simp
  push_cast
  ring

/-- **`regI` is an antiderivative of `g`.** -/
theorem hasDerivAt_regI {t : ℝ} (hB : regB lam mu psi rho t ≠ 0) :
    HasDerivAt (regI lam mu psi rho) (regG lam mu psi rho t) t := by
  refine ((hasDerivAt_regS _ t).fun_div ((hasDerivAt_regB t).const_mul 2)
    (mul_ne_zero two_ne_zero hB)).congr_deriv ?_
  have h := regC_sq_sub (bdsC1 lam mu psi) t
  rw [regG, div_eq_div_iff (by positivity) (by positivity)]
  have e : regB lam mu psi rho t = cosh (bdsC1 lam mu psi * t / 2)
    + regK lam mu psi rho * regS (bdsC1 lam mu psi) t := rfl
  have h2 : cosh (bdsC1 lam mu psi * t / 2) / 2 * (2 * regB lam mu psi rho t)
      - regS (bdsC1 lam mu psi) t * (2 * regB' lam mu psi rho t) = 1 := by
    rw [e, regB', ← h]; ring
  rw [h2]; ring

theorem hasDerivAt_regU {t : ℝ} (hB : regB lam mu psi rho t ≠ 0) :
    HasDerivAt (regU lam mu psi rho) (lam * regG lam mu psi rho t) t :=
  (hasDerivAt_regI hB).const_mul lam

/-! ### Positivity -/

theorem bdsC1_nonneg : 0 ≤ bdsC1 lam mu psi := Real.sqrt_nonneg _

theorem abs_le_bdsC1 (h : 0 ≤ lam * psi) : |lam - mu - psi| ≤ bdsC1 lam mu psi := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- `c₁ + κ ≥ 2λρ`. -/
theorem le_regCK (h : 0 ≤ lam * psi) :
    2 * lam * rho ≤ bdsC1 lam mu psi + regK lam mu psi rho := by
  have := (le_abs_self _).trans (abs_le_bdsC1 (mu := mu) h)
  unfold regK; linarith

theorem regCK_nonneg (hl : 0 ≤ lam) (hp : 0 ≤ psi) (hr : 0 ≤ rho) :
    0 ≤ bdsC1 lam mu psi + regK lam mu psi rho :=
  (by positivity : 0 ≤ 2 * lam * rho).trans (le_regCK (mul_nonneg hl hp))

/-- **`c₁ + κ > 0`** when lineages are sampled at the present or through time, or die faster than
they branch: then `∫_t^∞ g` is finite. -/
theorem regCK_pos (hl : 0 < lam) (hp : 0 ≤ psi) (hr : 0 ≤ rho)
    (h : 0 < rho ∨ 0 < psi ∨ lam < mu) : 0 < bdsC1 lam mu psi + regK lam mu psi rho := by
  have h0 := mul_nonneg hl.le hp
  rcases h with h | h | h
  · exact (by positivity : 0 < 2 * lam * rho).trans_le (le_regCK h0)
  · have h1 : |lam - mu - psi| < bdsC1 lam mu psi := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hl h])
    have := (le_abs_self _).trans_lt h1
    have : 0 ≤ 2 * lam * rho := by positivity
    unfold regK; linarith
  · have := bdsC1_nonneg (lam := lam) (mu := mu) (psi := psi)
    have : 0 ≤ 2 * lam * rho := by positivity
    unfold regK; linarith

/-- `B = e^{-c₁ t / 2} + (c₁ + κ) S`. -/
theorem regB_eq_add (t : ℝ) : regB lam mu psi rho t = exp (-(bdsC1 lam mu psi * t / 2))
    + (bdsC1 lam mu psi + regK lam mu psi rho) * regS (bdsC1 lam mu psi) t := by
  rw [← regC_sub, regB]; ring

/-- **`B` is positive at every height**, for `λ, ψ, ρ ≥ 0`. -/
theorem regB_pos (hl : 0 ≤ lam) (hp : 0 ≤ psi) (hr : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t) :
    0 < regB lam mu psi rho t := by
  rw [regB_eq_add]
  exact add_pos_of_pos_of_nonneg (exp_pos _)
    (mul_nonneg (regCK_nonneg hl hp hr) (regS_nonneg bdsC1_nonneg ht))

theorem regG_pos (hl : 0 ≤ lam) (hp : 0 ≤ psi) (hr : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t) :
    0 < regG lam mu psi rho t := by
  have := regB_pos (mu := mu) hl hp hr ht
  unfold regG; positivity

theorem regI_nonneg (hl : 0 ≤ lam) (hp : 0 ≤ psi) (hr : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ regI lam mu psi rho t := by
  have := regB_pos (mu := mu) hl hp hr ht
  have := regS_nonneg (bdsC1_nonneg (lam := lam) (mu := mu) (psi := psi)) ht
  unfold regI; positivity

/-- `1 - p₀ = (ρ cosh(c₁ t / 2) + (2ψ + ρ (λ - μ - ψ)) S) / B`. -/
theorem one_sub_regP0 (h : 0 ≤ lam * psi) (hl : lam ≠ 0) {t : ℝ}
    (hB : regB lam mu psi rho t ≠ 0) :
    1 - regP0 lam mu psi rho t = (rho * cosh (bdsC1 lam mu psi * t / 2)
      + (2 * psi + rho * (lam - mu - psi)) * regS (bdsC1 lam mu psi) t)
        / regB lam mu psi rho t := by
  have hc := bdsC1_sq (mu := mu) h
  rw [eq_div_iff hB, regP0]
  have e : regB' lam mu psi rho t / regB lam mu psi rho t * regB lam mu psi rho t
      = regB' lam mu psi rho t := div_mul_cancel₀ _ hB
  have e2 : (1 - (lam + mu + psi - 2 * (regB' lam mu psi rho t / regB lam mu psi rho t))
      / (2 * lam)) * regB lam mu psi rho t
      = ((lam - mu - psi) * regB lam mu psi rho t + 2 * regB' lam mu psi rho t) / (2 * lam) := by
    rw [← e]; field_simp; ring
  rw [e2, div_eq_iff (by simpa using hl), regB, regB', hc, regK]
  ring

/-- `p₀ = ((1 - ρ) cosh(c₁ t / 2) + (2μ - (1 - ρ) (λ + μ + ψ)) S) / B`. -/
theorem regP0_eq_div (h : 0 ≤ lam * psi) (hl : lam ≠ 0) {t : ℝ}
    (hB : regB lam mu psi rho t ≠ 0) :
    regP0 lam mu psi rho t = ((1 - rho) * cosh (bdsC1 lam mu psi * t / 2)
      + (2 * mu - (1 - rho) * (lam + mu + psi)) * regS (bdsC1 lam mu psi) t)
        / regB lam mu psi rho t := by
  have h1 := one_sub_regP0 h hl hB
  rw [eq_div_iff hB] at h1 ⊢
  have e : regB lam mu psi rho t = cosh (bdsC1 lam mu psi * t / 2)
    + regK lam mu psi rho * regS (bdsC1 lam mu psi) t := rfl
  have h2 := h1
  rw [sub_mul, one_mul] at h2
  have h3 : regP0 lam mu psi rho t * regB lam mu psi rho t = regB lam mu psi rho t
      - (rho * cosh (bdsC1 lam mu psi * t / 2)
      + (2 * psi + rho * (lam - mu - psi)) * regS (bdsC1 lam mu psi) t) := by linarith
  rw [h3, e, regK]
  ring

section Bounds

variable (hl : 0 < lam) (hm : 0 ≤ mu) (hp : 0 ≤ psi)
include hl hp

/-- `(1 - p₀) B ≥ ρ e^{-c₁ t / 2} + 2ψ S`. -/
private theorem le_sampled_mul (hr : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t) :
    rho * exp (-(bdsC1 lam mu psi * t / 2)) + 2 * psi * regS (bdsC1 lam mu psi) t
      ≤ (1 - regP0 lam mu psi rho t) * regB lam mu psi rho t := by
  have h0 := mul_nonneg hl.le hp
  have hB := (regB_pos (mu := mu) hl.le hp hr ht).ne'
  have h1 := (neg_abs_le _).trans' (neg_le_neg (abs_le_bdsC1 (mu := mu) h0))
  have hS := regS_nonneg (bdsC1_nonneg (lam := lam) (mu := mu) (psi := psi)) ht
  rw [one_sub_regP0 h0 hl.ne' hB, div_mul_cancel₀ _ hB, ← regC_sub]
  nlinarith [mul_nonneg (mul_nonneg hr hS)
    (by linarith : 0 ≤ lam - mu - psi + bdsC1 lam mu psi)]

theorem regP0_le_one (hr : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t) : regP0 lam mu psi rho t ≤ 1 := by
  have h1 := le_sampled_mul (mu := mu) hl hp hr ht
  have hB := regB_pos (mu := mu) hl.le hp hr ht
  have hS := regS_nonneg (bdsC1_nonneg (lam := lam) (mu := mu) (psi := psi)) ht
  have h2 : 0 ≤ (1 - regP0 lam mu psi rho t) * regB lam mu psi rho t :=
    (add_nonneg (mul_nonneg hr (exp_pos _).le) (by positivity)).trans h1
  linarith [nonneg_of_mul_nonneg_left h2 hB]

/-- **`p₀ < 1`** when lineages are sampled at the present, or through time and `t > 0`. -/
theorem regP0_lt_one (hr : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t) (h : 0 < rho ∨ 0 < psi ∧ 0 < t) :
    regP0 lam mu psi rho t < 1 := by
  have h1 := le_sampled_mul (mu := mu) hl hp hr ht
  have hB := regB_pos (mu := mu) hl.le hp hr ht
  have hS := regS_nonneg (bdsC1_nonneg (lam := lam) (mu := mu) (psi := psi)) ht
  have h2 : 0 < (1 - regP0 lam mu psi rho t) * regB lam mu psi rho t := by
    refine lt_of_lt_of_le ?_ h1
    rcases h with h | ⟨h, ht'⟩
    · exact add_pos_of_pos_of_nonneg (mul_pos h (exp_pos _)) (by positivity)
    · have := regS_pos (bdsC1_nonneg (lam := lam) (mu := mu) (psi := psi)) ht'
      exact add_pos_of_nonneg_of_pos (mul_nonneg hr (exp_pos _).le) (by positivity)
  linarith [pos_of_mul_pos_left h2 hB.le]

include hm

/-- `p₀ B ≥ (1 - ρ) e^{-c₁ t / 2} + 2μρ S`. -/
private theorem le_p0_mul (hr : 0 ≤ rho) (hr1 : rho ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (1 - rho) * exp (-(bdsC1 lam mu psi * t / 2)) + 2 * mu * rho * regS (bdsC1 lam mu psi) t
      ≤ regP0 lam mu psi rho t * regB lam mu psi rho t := by
  have h0 := mul_nonneg hl.le hp
  have hB := (regB_pos (mu := mu) hl.le hp hr ht).ne'
  have hS := regS_nonneg (bdsC1_nonneg (lam := lam) (mu := mu) (psi := psi)) ht
  have h1 : lam - mu + psi ≤ bdsC1 lam mu psi :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hm hp])
  rw [regP0_eq_div h0 hl.ne' hB, div_mul_cancel₀ _ hB, ← regC_sub]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hr1) hS)
    (by linarith : 0 ≤ bdsC1 lam mu psi - (lam - mu + psi))]

theorem regP0_nonneg (hr : 0 ≤ rho) (hr1 : rho ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ regP0 lam mu psi rho t := by
  have h1 := le_p0_mul hl hm hp hr hr1 ht
  have hB := regB_pos (mu := mu) hl.le hp hr ht
  have hS := regS_nonneg (bdsC1_nonneg (lam := lam) (mu := mu) (psi := psi)) ht
  have h2 : 0 ≤ regP0 lam mu psi rho t * regB lam mu psi rho t :=
    (add_nonneg (mul_nonneg (sub_nonneg.2 hr1) (exp_pos _).le) (by positivity)).trans h1
  exact nonneg_of_mul_nonneg_left h2 hB

/-- **`p₀ > 0`** when a lineage at the present may be missed, or lineages die and `t > 0`. -/
theorem regP0_pos (hr : 0 ≤ rho) (hr1 : rho ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (h : rho < 1 ∨ 0 < mu ∧ 0 < t) : 0 < regP0 lam mu psi rho t := by
  have h1 := le_p0_mul hl hm hp hr hr1 ht
  have hB := regB_pos (mu := mu) hl.le hp hr ht
  have hS := regS_nonneg (bdsC1_nonneg (lam := lam) (mu := mu) (psi := psi)) ht
  have h2 : 0 < regP0 lam mu psi rho t * regB lam mu psi rho t := by
    refine lt_of_lt_of_le ?_ h1
    rcases hr1.lt_or_eq with h' | h'
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h') (exp_pos _)) (by positivity)
    · obtain ⟨hm', ht'⟩ := h.resolve_left (by rw [h']; exact lt_irrefl _)
      have := regS_pos (bdsC1_nonneg (lam := lam) (mu := mu) (psi := psi)) ht'
      rw [h', sub_self, zero_mul, zero_add]
      positivity
  exact pos_of_mul_pos_left h2 hB.le

theorem regP0_mem_Icc (hr : 0 ≤ rho) (hr1 : rho ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    regP0 lam mu psi rho t ∈ Icc (0 : ℝ) 1 :=
  ⟨regP0_nonneg hl hm hp hr hr1 ht, regP0_le_one hl hp hr ht⟩

end Bounds

/-! ### The tail -/

/-- `∫₀ᵗ g + ∫_t^∞ g = ∫₀^∞ g`. -/
theorem regI_add_regGTail (hck : bdsC1 lam mu psi + regK lam mu psi rho ≠ 0) {t : ℝ}
    (hB : regB lam mu psi rho t ≠ 0) :
    regI lam mu psi rho t + regGTail lam mu psi rho t = regGTail lam mu psi rho 0 := by
  have h := regB_eq_add (lam := lam) (mu := mu) (psi := psi) (rho := rho) t
  rw [regGTail_zero, regI, regGTail]
  generalize bdsC1 lam mu psi + regK lam mu psi rho = b at *
  rw [div_add_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity)
    (by positivity)]
  linear_combination (-4 * b * regB lam mu psi rho t) * h

theorem hasDerivAt_regGTail (hck : bdsC1 lam mu psi + regK lam mu psi rho ≠ 0) (hl : 0 ≤ lam)
    (hp : 0 ≤ psi) (hr : 0 ≤ rho) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (regGTail lam mu psi rho) (-regG lam mu psi rho t) t := by
  have h := (hasDerivAt_regI (regB_pos (mu := mu) hl hp hr ht.le).ne').const_sub
    (regGTail lam mu psi rho 0)
  refine h.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun s hs => ?_)
  have := regI_add_regGTail hck (regB_pos (mu := mu) hl hp hr (le_of_lt hs)).ne'
  simp only
  linarith

/-- **The tail tends to `0`.** -/
theorem tendsto_regGTail (hck : 0 < bdsC1 lam mu psi + regK lam mu psi rho) :
    Tendsto (regGTail lam mu psi rho) atTop (𝓝 0) := by
  set b := bdsC1 lam mu psi + regK lam mu psi rho with hb
  have h1 : Tendsto (fun t : ℝ => 1 / (b ^ 2 * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun t ht => ?_)
    ((eventually_gt_atTop 0).mono fun t ht => ?_) h1
  · have hS := regS_nonneg (bdsC1_nonneg (lam := lam) (mu := mu) (psi := psi)) ht
    have : 0 < regB lam mu psi rho t := by
      rw [regB_eq_add, ← hb]; positivity
    unfold regGTail; rw [← hb]; positivity
  · have hc := bdsC1_nonneg (lam := lam) (mu := mu) (psi := psi)
    have hS : t / 2 ≤ regS (bdsC1 lam mu psi) t := by
      unfold regS
      split_ifs with h
      · exact le_rfl
      · have hc' : 0 < bdsC1 lam mu psi := lt_of_le_of_ne hc (Ne.symm h)
        rw [le_div_iff₀ hc']
        have := Real.self_le_sinh_iff.2 (by positivity : 0 ≤ bdsC1 lam mu psi * t / 2)
        linarith
    have hB : b * (t / 2) ≤ regB lam mu psi rho t := by
      rw [regB_eq_add, ← hb]
      have := mul_le_mul_of_nonneg_left hS hck.le
      linarith [exp_pos (-(bdsC1 lam mu psi * t / 2))]
    have hE : exp (-(bdsC1 lam mu psi * t / 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_nonneg hc ht.le; linarith)
    unfold regGTail
    rw [← hb]
    refine div_le_div₀ zero_le_one hE (by positivity) ?_
    calc b ^ 2 * t = 2 * b * (b * (t / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

/-- **`u` tends to `λ ∫₀^∞ g`.** -/
theorem tendsto_regI (hck : 0 < bdsC1 lam mu psi + regK lam mu psi rho) :
    Tendsto (regI lam mu psi rho) atTop (𝓝 (regGTail lam mu psi rho 0)) := by
  have h := (tendsto_regGTail hck).const_sub (regGTail lam mu psi rho 0)
  rw [sub_zero] at h
  refine h.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  have hS := regS_nonneg (bdsC1_nonneg (lam := lam) (mu := mu) (psi := psi)) ht
  have hB : 0 < regB lam mu psi rho t := by
    rw [regB_eq_add]; positivity
  linarith [regI_add_regGTail hck.ne' hB.ne']

/-! ### Measurability -/

section Measurable

variable {Φ : Type*} [MeasurableSpace Φ] {L M P Q f : Φ → ℝ} (hL : Measurable L)
  (hM : Measurable M) (hP : Measurable P) (hQ : Measurable Q) (hf : Measurable f)
include hL hM hP

theorem measurable_bdsC1_comp : Measurable fun x => bdsC1 (L x) (M x) (P x) := by
  unfold bdsC1; fun_prop

include hQ

theorem measurable_regK_comp : Measurable fun x => regK (L x) (M x) (P x) (Q x) := by
  unfold regK; fun_prop

include hf

theorem measurable_regB_comp : Measurable fun x => regB (L x) (M x) (P x) (Q x) (f x) := by
  have hc := measurable_bdsC1_comp hL hM hP
  exact (measurable_cosh.comp ((hc.mul hf).div_const 2)).add
    ((measurable_regK_comp hL hM hP hQ).mul (measurable_regS.comp (hc.prodMk hf)))

theorem measurable_regP0_comp : Measurable fun x => regP0 (L x) (M x) (P x) (Q x) (f x) := by
  have hc := measurable_bdsC1_comp hL hM hP
  have hB' : Measurable fun x => regB' (L x) (M x) (P x) (Q x) (f x) :=
    (((hc.pow_const 2).mul (measurable_regS.comp (hc.prodMk hf))).add
      ((measurable_regK_comp hL hM hP hQ).mul
        (measurable_cosh.comp ((hc.mul hf).div_const 2)))).div_const 2
  exact (((hL.add hM).add hP).sub ((hB'.div (measurable_regB_comp hL hM hP hQ hf)).const_mul
    2)).div (hL.const_mul 2)

theorem measurable_regG_comp : Measurable fun x => regG (L x) (M x) (P x) (Q x) (f x) :=
  measurable_const.div (((measurable_regB_comp hL hM hP hQ hf).pow_const 2).const_mul 4)

theorem measurable_regI_comp : Measurable fun x => regI (L x) (M x) (P x) (Q x) (f x) :=
  (measurable_regS.comp ((measurable_bdsC1_comp hL hM hP).prodMk hf)).div
    ((measurable_regB_comp hL hM hP hQ hf).const_mul 2)

theorem measurable_regGTail_comp :
    Measurable fun x => regGTail (L x) (M x) (P x) (Q x) (f x) := by
  have hc := measurable_bdsC1_comp hL hM hP
  exact (measurable_exp.comp ((hc.mul hf).div_const 2).neg).div
    (((hc.add (measurable_regK_comp hL hM hP hQ)).const_mul 2).mul
      (measurable_regB_comp hL hM hP hQ hf))

end Measurable

/-! ### Stadler's forms -/

section Bds

variable (hc : bdsC1 lam mu psi ≠ 0)
include hc

theorem bdsB_eq_regB (t : ℝ) : bdsB lam mu psi rho t = 2 * regB lam mu psi rho t := by
  unfold bdsB regB bdsC2 regS
  rw [ite_eq_right hc, cosh_eq, sinh_eq, regK]
  field_simp
  ring

theorem bdsB'_eq_regB' (t : ℝ) : bdsB' lam mu psi rho t = 2 * regB' lam mu psi rho t := by
  unfold bdsB' regB' bdsC2 regS
  rw [ite_eq_right hc, cosh_eq, sinh_eq, regK]
  field_simp
  ring

theorem regP0_eq_bdsP0 (t : ℝ) : regP0 lam mu psi rho t = bdsP0 lam mu psi rho t := by
  rw [regP0, bdsP0, bdsB_eq_regB hc, bdsB'_eq_regB' hc, mul_div_mul_left _ _ two_ne_zero]

theorem regG_eq_bdsG (t : ℝ) : regG lam mu psi rho t = bdsG lam mu psi rho t := by
  rw [regG, bdsG, bdsB_eq_regB hc]; ring

theorem regGTail_eq_bdsGTail (t : ℝ) :
    regGTail lam mu psi rho t = bdsGTail lam mu psi rho t := by
  have e1 : bdsC1 lam mu psi * (1 + bdsC2 lam mu psi rho)
      = bdsC1 lam mu psi + regK lam mu psi rho := by
    unfold bdsC2 regK; field_simp; ring
  have h := bdsB_eq_regB (rho := rho) hc t
  have hE := (exp_pos (bdsC1 lam mu psi * t / 2)).ne'
  have e2 : (1 - bdsC2 lam mu psi rho) + (1 + bdsC2 lam mu psi rho) * exp (bdsC1 lam mu psi * t)
      = exp (bdsC1 lam mu psi * t / 2) * (2 * regB lam mu psi rho t) := by
    rw [← h, bdsB, mul_add, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add, add_neg_cancel,
      exp_zero, add_halves]
    ring
  rw [bdsGTail, e1, e2, regGTail, exp_neg, inv_eq_one_div, div_div]
  congr 1
  ring

theorem regU_eq_agesU (hck : bdsC1 lam mu psi + regK lam mu psi rho ≠ 0) {t : ℝ}
    (hB : regB lam mu psi rho t ≠ 0) :
    regU lam mu psi rho t = agesU lam mu psi rho t := by
  rw [agesU, ← regGTail_eq_bdsGTail hc, ← regGTail_eq_bdsGTail hc, ← regI_add_regGTail hck hB,
    add_sub_cancel_right]
  rfl

end Bds

/-! ### No serial sampling: Kendall's functions -/

section PsiZero

variable {b d ρ : ℝ}

theorem regS_abs (r t : ℝ) : regS |r| t = regS r t := by
  rcases abs_choice r with h | h
  · rw [h]
  · rw [h]
    unfold regS
    by_cases h0 : r = 0
    · simp [h0]
    · rw [ite_eq_right h0, ite_eq_right (neg_ne_zero.2 h0), show -r * t / 2 = -(r * t / 2) by ring,
        sinh_neg,
        neg_div_neg_eq]

theorem regC_abs (r t : ℝ) : cosh (|r| * t / 2) = cosh (r * t / 2) := by
  rcases abs_choice r with h | h
  · rw [h]
  · rw [h, show -r * t / 2 = -(r * t / 2) by ring, cosh_neg]

theorem bdsC1_psi_zero (b d : ℝ) : bdsC1 b d 0 = |b - d| := by
  rw [bdsC1, mul_zero, add_zero, sub_zero, Real.sqrt_sq_eq_abs]

theorem two_mul_exp_mul_regS (b d ρ t : ℝ) :
    2 * ρ * b * (exp ((b - d) * t / 2) * regS (b - d) t) = bdF b d ρ t - 1 := by
  by_cases h : b = d
  · subst h
    rw [bdF_self]; simp [regS]; ring
  · have h0 := sub_ne_zero.2 h
    rw [bdF_eq h, regS, ite_eq_right h0, sinh_eq]
    have e1 : exp ((b - d) * t) = exp ((b - d) * t / 2) * exp ((b - d) * t / 2) := by
      rw [← exp_add, add_halves]
    have e2 : exp ((b - d) * t / 2) * exp (-((b - d) * t / 2)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    rw [e1]
    field_simp
    linear_combination (-ρ * b) * e2

/-- At `ψ = 0`, `e^{(b - d) t / 2} B = F`. -/
theorem exp_mul_regB_psi_zero (b d ρ t : ℝ) :
    exp ((b - d) * t / 2) * regB b d 0 ρ t = bdF b d ρ t := by
  have h := two_mul_exp_mul_regS b d ρ t
  have h2 := regC_sub (b - d) t
  have e2 : exp ((b - d) * t / 2) * exp (-((b - d) * t / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [regB, bdsC1_psi_zero, regC_abs, regS_abs, regK]
  rw [← h2] at e2
  linear_combination h + e2

/-- **At `ψ = 0`, `g` is Kendall's `bdG`**, `λ = μ` included. -/
theorem regG_psi_zero (b d ρ t : ℝ) : regG b d 0 ρ t = bdG b d ρ t := by
  have hE := (exp_pos ((b - d) * t / 2)).ne'
  rw [regG, bdG, ← exp_mul_regB_psi_zero b d ρ t, show (b - d) * t
    = (b - d) * t / 2 + (b - d) * t / 2 by ring, exp_add, add_halves]
  by_cases hB : regB b d 0 ρ t = 0
  · simp [hB]
  · field_simp

/-- **At `ψ = 0`, `p₀` is Kendall's `bdP0`**, `λ = μ` included. -/
theorem regP0_psi_zero (hb : 0 < b) (hρ : 0 ≤ ρ) {t : ℝ} (ht : 0 ≤ t) :
    regP0 b d 0 ρ t = bdP0 b d ρ t := by
  have hB := (regB_pos (mu := d) hb.le le_rfl hρ ht).ne'
  have hE := (exp_pos ((b - d) * t / 2)).ne'
  have h := one_sub_regP0 (mu := d) (psi := 0) (rho := ρ) (by simp) hb.ne' hB
  have h3 := regC_add_self (b - d) t
  rw [bdsC1_psi_zero, regC_abs, regS_abs] at h
  have h4 : 1 - regP0 b d 0 ρ t = ρ * exp ((b - d) * t) / bdF b d ρ t := by
    rw [h, ← exp_mul_regB_psi_zero b d ρ t, show (b - d) * t
      = (b - d) * t / 2 + (b - d) * t / 2 by ring, exp_add, add_halves]
    rw [show ρ * cosh ((b - d) * t / 2) + (2 * 0 + ρ * (b - d - 0)) * regS (b - d) t
      = ρ * exp ((b - d) * t / 2) by rw [← h3]; ring]
    field_simp
  rw [bdP0]; linarith

/-- **At `ψ = 0`, `4ρ u = W = 1 - 1/F`.** -/
theorem regU_psi_zero (hb : 0 ≤ b) (hρ : 0 ≤ ρ) {t : ℝ} (ht : 0 ≤ t) :
    4 * ρ * regU b d 0 ρ t = bdW b d ρ t := by
  have hB := (regB_pos (mu := d) hb le_rfl hρ ht).ne'
  have hE := (exp_pos ((b - d) * t / 2)).ne'
  have h := two_mul_exp_mul_regS b d ρ t
  have hF := exp_mul_regB_psi_zero b d ρ t
  have hF0 : bdF b d ρ t ≠ 0 := by rw [← hF]; exact mul_ne_zero hE hB
  have h2 : bdW b d ρ t = (bdF b d ρ t - 1) / bdF b d ρ t := by rw [bdW]; field_simp
  rw [h2, ← h, ← hF, regU, regI, bdsC1_psi_zero, regS_abs]
  field_simp
  ring

end PsiZero

/-! ### The forms restarted at an age -/

section Restart

variable {l m p r : ℝ} {a : ℝ}

/-- `I(d) - I(s) = S(d - s) / (2 B(s) B(d))`: the integral over an interval, without
cancellation. -/
theorem regI_sub (s d : ℝ) (hs : regB l m p r s ≠ 0) (hd : regB l m p r d ≠ 0) :
    regI l m p r d - regI l m p r s
      = regS (bdsC1 l m p) (d - s) / (2 * (regB l m p r s * regB l m p r d)) := by
  have h1 := regS_add (bdsC1 l m p) s (d - s)
  have h2 := regC_add (bdsC1 l m p) s (d - s)
  have h3 := regC_sq_sub (bdsC1 l m p) s
  rw [add_sub_cancel] at h1 h2
  have key : regS (bdsC1 l m p) d * regB l m p r s - regS (bdsC1 l m p) s * regB l m p r d
      = regS (bdsC1 l m p) (d - s) := by
    unfold regB
    rw [h1, h2]
    linear_combination (regS (bdsC1 l m p) (d - s)) * h3
  rw [← key, regI, regI]
  field_simp

variable (hl : l ≠ 0) (hB : regB l m p r a ≠ 0)
include hl hB

/-- `κ` restarted: `κ_{1 - p₀(a)} = 2 B'(a) / B(a)`. -/
theorem regK_restart : regK l m p (1 - regP0 l m p r a) * regB l m p r a = 2 * regB' l m p r a := by
  rw [regK, regP0]
  field_simp
  ring

theorem regB_restart (s : ℝ) :
    regB l m p (1 - regP0 l m p r a) s * regB l m p r a = regB l m p r (a + s) := by
  have h := regK_restart (r := r) hl hB
  have e : regB l m p r a = cosh (bdsC1 l m p * a / 2) + regK l m p r * regS (bdsC1 l m p) a := rfl
  have e' : regB' l m p r a = (bdsC1 l m p ^ 2 * regS (bdsC1 l m p) a
    + regK l m p r * cosh (bdsC1 l m p * a / 2)) / 2 := rfl
  rw [show regB l m p r (a + s) = cosh (bdsC1 l m p * (a + s) / 2)
      + regK l m p r * regS (bdsC1 l m p) (a + s) from rfl, regC_add, regS_add,
    show regB l m p (1 - regP0 l m p r a) s = cosh (bdsC1 l m p * s / 2)
      + regK l m p (1 - regP0 l m p r a) * regS (bdsC1 l m p) s from rfl]
  linear_combination regS (bdsC1 l m p) s * h + cosh (bdsC1 l m p * s / 2) * e
    + 2 * regS (bdsC1 l m p) s * e'

theorem regB'_restart (s : ℝ) :
    regB' l m p (1 - regP0 l m p r a) s * regB l m p r a = regB' l m p r (a + s) := by
  have h := regK_restart (r := r) hl hB
  have e : regB l m p r a = cosh (bdsC1 l m p * a / 2) + regK l m p r * regS (bdsC1 l m p) a := rfl
  have e' : regB' l m p r a = (bdsC1 l m p ^ 2 * regS (bdsC1 l m p) a
    + regK l m p r * cosh (bdsC1 l m p * a / 2)) / 2 := rfl
  rw [show regB' l m p r (a + s) = (bdsC1 l m p ^ 2 * regS (bdsC1 l m p) (a + s)
      + regK l m p r * cosh (bdsC1 l m p * (a + s) / 2)) / 2 from rfl, regC_add, regS_add,
    show regB' l m p (1 - regP0 l m p r a) s = (bdsC1 l m p ^ 2 * regS (bdsC1 l m p) s
      + regK l m p (1 - regP0 l m p r a) * cosh (bdsC1 l m p * s / 2)) / 2 from rfl]
  linear_combination cosh (bdsC1 l m p * s / 2) / 2 * h
    + bdsC1 l m p ^ 2 * regS (bdsC1 l m p) s / 2 * e + cosh (bdsC1 l m p * s / 2) * e'

private theorem regB_restart_eq (s : ℝ) :
    regB l m p (1 - regP0 l m p r a) s = regB l m p r (a + s) / regB l m p r a :=
  (eq_div_iff hB).2 (regB_restart hl hB s)

/-- **`p₀` restarted** from the sampling probability `1 - p₀(a)`. -/
theorem regP0_restart (s : ℝ) :
    regP0 l m p (1 - regP0 l m p r a) s = regP0 l m p r (a + s) := by
  have h2 : regB' l m p (1 - regP0 l m p r a) s = regB' l m p r (a + s) / regB l m p r a :=
    (eq_div_iff hB).2 (regB'_restart hl hB s)
  have h3 : regB' l m p (1 - regP0 l m p r a) s / regB l m p (1 - regP0 l m p r a) s
      = regB' l m p r (a + s) / regB l m p r (a + s) := by
    rw [h2, regB_restart_eq hl hB, div_div_div_cancel_right₀ hB]
  rw [show regP0 l m p (1 - regP0 l m p r a) s = (l + m + p - 2 * (regB' l m p
    (1 - regP0 l m p r a) s / regB l m p (1 - regP0 l m p r a) s)) / (2 * l) from rfl, h3]
  rfl

/-- **`g` restarted**: `4 g(a)` times the restarted `g` is `g(a + s)`. -/
theorem regG_restart (s : ℝ) :
    4 * (regG l m p r a * regG l m p (1 - regP0 l m p r a) s) = regG l m p r (a + s) := by
  unfold regG
  rw [regB_restart_eq hl hB, div_pow]
  by_cases h : regB l m p r (a + s) = 0
  · simp [h]
  · field_simp

/-- **`∫ g` restarted.** -/
theorem regI_restart {s : ℝ} (hBs : regB l m p r (a + s) ≠ 0) :
    regI l m p r a + 4 * (regG l m p r a * regI l m p (1 - regP0 l m p r a) s)
      = regI l m p r (a + s) := by
  have h := regI_sub a (a + s) hB hBs
  rw [add_sub_cancel_left] at h
  have e : regI l m p (1 - regP0 l m p r a) s
      = regS (bdsC1 l m p) s / (2 * (regB l m p r (a + s) / regB l m p r a)) := by
    rw [regI, regB_restart_eq hl hB]
  rw [sub_eq_iff_eq_add'.1 h, regG, e]
  field_simp

/-- **The tail restarted.** -/
theorem regGTail_restart (s : ℝ) :
    4 * (regG l m p r a * regGTail l m p (1 - regP0 l m p r a) s) = regGTail l m p r (a + s) := by
  have h := regK_restart (r := r) hl hB
  have h1 : bdsC1 l m p + regK l m p (1 - regP0 l m p r a)
      = (bdsC1 l m p + regK l m p r) * exp (bdsC1 l m p * a / 2) / regB l m p r a := by
    rw [eq_div_iff hB, add_mul, h, ← regC_add_self, regB, regB']; ring
  have h2 : exp (-(bdsC1 l m p * (a + s) / 2))
      = exp (-(bdsC1 l m p * a / 2)) * exp (-(bdsC1 l m p * s / 2)) := by
    rw [← exp_add]; ring_nf
  have h3 := (exp_pos (bdsC1 l m p * a / 2)).ne'
  rw [regGTail, regGTail, regG, h1, regB_restart_eq hl hB, h2, exp_neg (bdsC1 l m p * a / 2)]
  by_cases hb : bdsC1 l m p + regK l m p r = 0
  · simp [hb]
  by_cases h4 : regB l m p r (a + s) = 0
  · simp [h4]
  field_simp

end Restart

end PhyloLean
