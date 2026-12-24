import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import PhyloLean.Exec.FBDStableCorrect
import PhyloLean.Exec.FBDTaxaCount
import PhyloLean.BirthDeath.Forward.FossilCountNorm

/-!
# The program for the normaliser given the numbers of extant and fossil taxa is correct

Over `ℝ`, `logFossNorm` of `Exec/FBDTaxaCount` is `log Z_{k,m}`, the log of the library's
`fbdFossNorm`, for every removal probability (`logFossNorm_eq`). The same code runs over `Float`
in `lake exe phylospec-ref`; rounding is not covered.

**From the generating function to its coefficients.** `tsum_fbdFossNorm` gives
`∑_k Z_{k,m} z^k = β(z)^m / (λ m)` for `z ∈ [0, 1)`. Two power series that converge absolutely on
`[0, 1/2)` to the same function are equal (`SeriesEval.unique`, from
`eq_zero_of_tsum_mul_pow_eq_zero`: nothing is assumed at negative arguments), and such series add
and multiply as their values do. So with `B = λ ∑_k Z_{k,1} X^k`, whose values are `β`:

* `λ m ∑_k Z_{k,m} X^k = B^m` in `ℝ⟦X⟧` (`fossNormSeries_eq`);
* the quadratic satisfied by `D = 2λρ/β` on the interval holds of `B` (`betaSeries_quad`).

The rest is algebra in `ℝ⟦X⟧`. With `2λρ B⁻¹ = D₀ - 2A₁X - 2λ e` (`extSeries` is `e = E - E₀`),
the quadratic is `c₁ e = λ e² + A₁ X e + (ψ r + A₁ E₀) X` (`extSeries_quad`), whose coefficients
are the first recurrence of the program (`coeff_extSeries_succ`); and `B / β(0) = (1 - T)⁻¹`
(`gSeries_mul`), so that `F = (1 - T)^{-m}` has `(1 - T) F' = m T' F`, the second
(`coeff_gSeries_pow`).

**Signs.** Every coefficient of `E - E₀` and of `T` is nonnegative (`coeff_extSeries_nonneg`,
`coeff_tSeries_nonneg`), for `λ, ψ, ρ > 0`, `μ ≥ 0` and `0 ≤ r ≤ 1`: the program takes logs of
positive numbers and adds, and no value is clamped. Those of `E - E₀` are all positive from the
first on when `ψ r + A₁ E₀ > 0` (`exp_logExtNext`), and all `0` when it is `0`
(`coeff_extSeries_eq_zero`), the case the program takes apart.

| Theorem | Statement |
|---|---|
| `SeriesEval.unique` | the values on `(0, 1/2)` determine a power series |
| `extSeries_quad` | the quadratic of `E - E₀` in `ℝ⟦X⟧` |
| `coeff_extSeries_succ`, `coeff_gSeries_pow` | the two recurrences |
| `coeff_extSeries_nonneg`, `coeff_tSeries_nonneg` | the coefficients are nonnegative |
| `exp_logExtNext`, `logT_logTCoefs`, `exp_logPowNext` | the arrays of the program hold the logs of the coefficients |
| `logFossNorm_eq` | **`exp (logFossNorm λ μ ψ ρ r k m) = Z_{k,m}`**, `m ≥ 1` |

Hypotheses of `logFossNorm_eq`: those of `tsum_fbdFossNorm`, `λ, ψ, ρ > 0` and `BdsrParams`
(`μ ≥ 0`, `ρ ≤ 1`, `0 ≤ r ≤ 1`).
-/

open PowerSeries MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### Power series and their values on `[0, 1/2)` -/

/-- The power series `f` converges absolutely on `[0, 1/2)`, to `g`. -/
def SeriesEval (f : ℝ⟦X⟧) (g : ℝ → ℝ) : Prop :=
  ∀ z, 0 ≤ z → z < 1 / 2 →
    Summable (fun n => ‖coeff n f * z ^ n‖) ∧ ∑' n, coeff n f * z ^ n = g z

namespace SeriesEval

variable {f f₁ f₂ : ℝ⟦X⟧} {g g₁ g₂ : ℝ → ℝ}

theorem C (a : ℝ) : SeriesEval (PowerSeries.C a) fun _ => a := by
  intro z _ _
  have h : ∀ n, n ≠ 0 → coeff n (PowerSeries.C a) * z ^ n = 0 := fun n hn => by
    simp [coeff_C, hn]
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn => ?_, ?_⟩
  · rw [h n (by simpa using hn), norm_zero]
  · rw [tsum_eq_single 0 h]; simp

theorem X : SeriesEval PowerSeries.X fun z => z := by
  intro z _ _
  have h : ∀ n, n ≠ 1 → coeff n (PowerSeries.X : ℝ⟦X⟧) * z ^ n = 0 := fun n hn => by
    simp [coeff_X, hn]
  refine ⟨summable_of_ne_finset_zero (s := {1}) fun n hn => ?_, ?_⟩
  · rw [h n (by simpa using hn), norm_zero]
  · rw [tsum_eq_single 1 h]; simp

theorem add (h₁ : SeriesEval f₁ g₁) (h₂ : SeriesEval f₂ g₂) :
    SeriesEval (f₁ + f₂) fun z => g₁ z + g₂ z := by
  intro z h0 h1
  obtain ⟨s₁, e₁⟩ := h₁ z h0 h1
  obtain ⟨s₂, e₂⟩ := h₂ z h0 h1
  have e : ∀ n, coeff n (f₁ + f₂) * z ^ n = coeff n f₁ * z ^ n + coeff n f₂ * z ^ n := fun n => by
    rw [map_add, add_mul]
  simp only [e]
  exact ⟨(s₁.of_norm.add s₂.of_norm).norm, by
    rw [s₁.of_norm.tsum_add s₂.of_norm, e₁, e₂]⟩

theorem mul (h₁ : SeriesEval f₁ g₁) (h₂ : SeriesEval f₂ g₂) :
    SeriesEval (f₁ * f₂) fun z => g₁ z * g₂ z := by
  intro z h0 h1
  obtain ⟨s₁, e₁⟩ := h₁ z h0 h1
  obtain ⟨s₂, e₂⟩ := h₂ z h0 h1
  have e : ∀ n, coeff n (f₁ * f₂) * z ^ n
      = ∑ kl ∈ Finset.antidiagonal n, (coeff kl.1 f₁ * z ^ kl.1) * (coeff kl.2 f₂ * z ^ kl.2) :=
    fun n => by
      rw [coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [← Finset.mem_antidiagonal.1 hkl, pow_add]
      ring
  have h3 := summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun n => coeff n f₁ * z ^ n)
    (g := fun n => coeff n f₂ * z ^ n) s₁ s₂
  have h4 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n => coeff n f₁ * z ^ n) (g := fun n => coeff n f₂ * z ^ n) s₁ s₂
  rw [e₁, e₂] at h4
  exact ⟨h3.congr fun n => by rw [e n], (tsum_congr e).trans h4.symm⟩

theorem pow (h : SeriesEval f g) (n : ℕ) : SeriesEval (f ^ n) fun z => g z ^ n := by
  induction n with
  | zero => simpa using C 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem congr (h : SeriesEval f g₁) (e : ∀ z, 0 ≤ z → z < 1 / 2 → g₁ z = g₂ z) :
    SeriesEval f g₂ := fun z h0 h1 => ⟨(h z h0 h1).1, (h z h0 h1).2.trans (e z h0 h1)⟩

/-- **The values on `(0, 1/2)` determine the series.** -/
theorem unique (h₁ : SeriesEval f₁ g) (h₂ : SeriesEval f₂ g) : f₁ = f₂ := by
  obtain ⟨s₁, -⟩ := h₁ (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨s₂, -⟩ := h₂ (1 / 4) (by norm_num) (by norm_num)
  set c : ℕ → ℝ := fun n => (coeff n f₁ - coeff n f₂) * (1 / 4) ^ n with hc
  have hs : Summable fun n => ‖c n‖ := by
    have := (s₁.of_norm.sub s₂.of_norm).norm
    simpa only [hc, sub_mul] using this
  have hb : ∀ n, |c n| ≤ ∑' n, ‖c n‖ := fun n => hs.le_tsum n fun _ _ => norm_nonneg _
  have h0 := eq_zero_of_tsum_mul_pow_eq_zero hb fun y hy0 hy1 => by
    obtain ⟨t₁, e₁⟩ := h₁ (y / 4) (by linarith) (by linarith)
    obtain ⟨t₂, e₂⟩ := h₂ (y / 4) (by linarith) (by linarith)
    have e : ∀ n, c n * y ^ n = coeff n f₁ * (y / 4) ^ n - coeff n f₂ * (y / 4) ^ n := fun n => by
      simp only [hc, div_pow, one_div, inv_pow]; ring
    simp only [e]
    rw [t₁.of_norm.tsum_sub t₂.of_norm, e₁, e₂, sub_self]
  ext n
  have := h0 n
  simp only [hc, mul_eq_zero, sub_eq_zero] at this
  exact this.resolve_right (by positivity)

/-- The constant term is the value at `0`. -/
theorem coeff_zero (h : SeriesEval f g) : coeff 0 f = g 0 := by
  rw [← (h 0 le_rfl (by norm_num)).2, tsum_eq_single 0 fun n hn => by simp [hn]]
  simp

end SeriesEval

variable {lam mu psi rho r : ℝ}

/-! ### `β` as a power series -/

section Beta

variable (hp : BdsrParams lam mu psi rho r)

/-- The series `∑_k Z_{k,m} X^k`. -/
noncomputable def fossNormSeries (m : ℕ) : ℝ⟦X⟧ := PowerSeries.mk fun k => (fbdFossNorm hp k m).toReal

theorem fossNormSeries_eval (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) (m : ℕ) :
    SeriesEval (fossNormSeries hp (m + 1))
      fun z => fossilBeta lam mu psi rho r z ^ (m + 1) / (lam * (m + 1)) := by
  intro z h0 h1
  have hz1 : z < 1 := by linarith
  have h := tsum_fbdFossNorm hp hl hpsi hrho h0 hz1 m
  have hβ := fossilBeta_nonneg (mu := mu) (r := r) hl hpsi hrho.le hz1
  have hs := hasSum_toReal_pow (c := fun k => fbdFossNorm hp k (m + 1)) h0
    (by rw [h]; exact ENNReal.ofReal_ne_top)
  rw [h, ENNReal.toReal_ofReal (by positivity)] at hs
  simp only [fossNormSeries, coeff_mk]
  exact ⟨hs.summable.norm, hs.tsum_eq⟩

/-- `β` as a power series, `λ ∑_k Z_{k,1} X^k`. -/
noncomputable def betaSeries : ℝ⟦X⟧ := PowerSeries.C lam * fossNormSeries hp 1

theorem betaSeries_eval (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) :
    SeriesEval (betaSeries hp) (fossilBeta lam mu psi rho r) := by
  refine ((SeriesEval.C lam).mul (fossNormSeries_eval hp hl hpsi hrho 0)).congr fun z _ _ => ?_
  simp only [zero_add, pow_one, Nat.cast_zero, mul_one]
  field_simp

/-- **`λ m ∑_k Z_{k,m} X^k = β^m`** as power series. -/
theorem fossNormSeries_eq (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) (m : ℕ) :
    PowerSeries.C (lam * (m + 1)) * fossNormSeries hp (m + 1) = betaSeries hp ^ (m + 1) := by
  refine SeriesEval.unique
    ((SeriesEval.C (lam * (m + 1))).mul (fossNormSeries_eval hp hl hpsi hrho m))
    (((betaSeries_eval hp hl hpsi hrho).pow (m + 1)).congr fun z _ _ => ?_)
  have : (0 : ℝ) < m + 1 := by positivity
  field_simp

omit hp in
/-- `D² + 2 (L - 2λρ) D + (L - 2λρ)² = L² + 4λψ (1 - z)`, `L = λ - μ - ψ + ψ (1 - r) z`. -/
theorem fossilD_sq (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz1 : z < 1) :
    (fossilD lam mu psi rho r z + (lam - mu - psi + psi * (1 - r) * z - 2 * lam * rho)) ^ 2
      = (lam - mu - psi + psi * (1 - r) * z) ^ 2 + 4 * lam * psi * (1 - z) := by
  have hn : 0 ≤ (lam - (mu + r * psi * z) - psi * (1 - z)) ^ 2 + 4 * lam * (psi * (1 - z)) := by
    have := mul_nonneg hl.le (mul_nonneg hpsi.le (by linarith : 0 ≤ 1 - z))
    nlinarith [sq_nonneg (lam - (mu + r * psi * z) - psi * (1 - z))]
  have h := Real.sq_sqrt hn
  have e : fossilD lam mu psi rho r z + (lam - mu - psi + psi * (1 - r) * z - 2 * lam * rho)
      = √((lam - (mu + r * psi * z) - psi * (1 - z)) ^ 2 + 4 * lam * (psi * (1 - z))) := by
    simp only [fossilD, bdsC1]; ring
  rw [e, h]; ring

/-- The quadratic of `β`. -/
theorem betaSeries_quad (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) :
    (PowerSeries.C (2 * lam * rho) + betaSeries hp *
        (PowerSeries.C (lam - mu - psi - 2 * lam * rho) + PowerSeries.C (psi * (1 - r)) * X)) ^ 2
      = betaSeries hp ^ 2 * ((PowerSeries.C (lam - mu - psi) + PowerSeries.C (psi * (1 - r)) * X) ^ 2
          + PowerSeries.C (4 * lam * psi) * (PowerSeries.C 1 + PowerSeries.C (-1) * X)) := by
  have hB := betaSeries_eval hp hl hpsi hrho
  have hX := SeriesEval.X
  refine SeriesEval.unique
    (((SeriesEval.C (2 * lam * rho)).add (hB.mul
      ((SeriesEval.C (lam - mu - psi - 2 * lam * rho)).add
        ((SeriesEval.C (psi * (1 - r))).mul hX)))).pow 2)
    (((hB.pow 2).mul ((((SeriesEval.C (lam - mu - psi)).add
        ((SeriesEval.C (psi * (1 - r))).mul hX)).pow 2).add
      ((SeriesEval.C (4 * lam * psi)).mul ((SeriesEval.C 1).add ((SeriesEval.C (-1)).mul hX))))).congr
      fun z _ h1 => ?_)
  have hz1 : z < 1 := by linarith
  have hD := fossilD_pos (mu := mu) (r := r) hl hpsi hrho.le hz1
  have h := fossilD_sq (mu := mu) (rho := rho) (r := r) hl hpsi hz1
  have hβ : fossilBeta lam mu psi rho r z * fossilD lam mu psi rho r z = 2 * lam * rho :=
    div_mul_cancel₀ _ hD.ne'
  linear_combination -(fossilBeta lam mu psi rho r z) ^ 2 * h
    + (2 * lam * rho + fossilBeta lam mu psi rho r z * fossilD lam mu psi rho r z
      + 2 * fossilBeta lam mu psi rho r z
        * (lam - mu - psi + psi * (1 - r) * z - 2 * lam * rho)) * hβ
end Beta

namespace HTree

/-! ### The constants of the program -/

theorem fossE0_eq (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) :
    fossE0 lam mu psi = (lam + mu + psi - bdsC1 lam mu psi) / (2 * lam) := by
  have hc := bdsC1_pos (mu := mu) hl hpsi
  have hsq : bdsC1 lam mu psi ^ 2 = (lam - mu - psi) ^ 2 + 4 * lam * psi :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (lam - mu - psi), mul_pos hl hpsi])
  show ((2 : ℕ) : ℝ) * mu / (lam + mu + psi + fbdC1 lam mu psi) = _
  rw [fbdC1_eq hl hpsi, div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  linear_combination hsq

theorem fossE0_nonneg (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) : 0 ≤ fossE0 lam mu psi := by
  have hc := bdsC1_pos (mu := mu) hl hpsi
  show 0 ≤ ((2 : ℕ) : ℝ) * mu / (lam + mu + psi + fbdC1 lam mu psi)
  rw [fbdC1_eq hl hpsi]
  positivity

theorem fossE1c_nonneg (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ fossE1c lam mu psi r :=
  add_nonneg (mul_nonneg hpsi.le hr0)
    (mul_nonneg (mul_nonneg hpsi.le (by linarith)) (fossE0_nonneg hl hmu hpsi))

/-- `D₀ = D(0)`. -/
theorem fossD0_eq (hl : 0 < lam) (hpsi : 0 < psi) :
    fossD0 lam mu psi rho = fossilD lam mu psi rho r 0 := by
  have hc := bdsC1_pos (mu := mu) hl hpsi
  have hsq : bdsC1 lam mu psi ^ 2 = (lam - mu - psi) ^ 2 + 4 * lam * psi :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (lam - mu - psi), mul_pos hl hpsi])
  have hD : fossilD lam mu psi rho r 0
      = bdsC1 lam mu psi - (lam - mu - psi) + 2 * lam * rho := by
    simp only [fossilD, mul_zero, add_zero, sub_zero, mul_one]; ring
  rw [hD]
  show (if decide (0 ≤ lam - mu - psi) = true then
      ((4 : ℕ) : ℝ) * lam * psi / (fbdC1 lam mu psi + (lam - mu - psi))
    else fbdC1 lam mu psi - (lam - mu - psi)) + ((2 : ℕ) : ℝ) * lam * rho = _
  rw [fbdC1_eq hl hpsi]
  push_cast
  congr 1
  split_ifs with h
  · have h' : 0 ≤ lam - mu - psi := by simpa using h
    rw [div_eq_iff (by positivity)]
    linear_combination -hsq
  · rfl

theorem fossD0_pos (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) : 0 < fossD0 lam mu psi rho := by
  rw [fossD0_eq (r := 0) hl hpsi]; exact fossilD_pos hl hpsi hrho one_pos

/-! ### The series of the program -/

section Series

variable (hp : BdsrParams lam mu psi rho r)

/-- `D` as a power series, `2λρ / β`. -/
noncomputable def dSeries : ℝ⟦X⟧ := PowerSeries.C (2 * lam * rho) * (betaSeries hp)⁻¹

/-- `E - E₀` as a power series: `D = D₀ - 2 A₁ X - 2λ (E - E₀)`. -/
noncomputable def extSeries : ℝ⟦X⟧ :=
  PowerSeries.C (2 * lam)⁻¹ * (PowerSeries.C (fossD0 lam mu psi rho) - dSeries hp
    - PowerSeries.C (2 * (psi * (1 - r))) * X)

/-- `T` as a power series: `D = D₀ (1 - T)`. -/
noncomputable def tSeries : ℝ⟦X⟧ :=
  PowerSeries.C (fossD0 lam mu psi rho)⁻¹ * (PowerSeries.C (2 * (psi * (1 - r))) * X
    + PowerSeries.C (2 * lam) * extSeries hp)

/-- `1 / (1 - T)` as a power series, `β / β(0)`. -/
noncomputable def gSeries : ℝ⟦X⟧ :=
  PowerSeries.C (fossD0 lam mu psi rho / (2 * lam * rho)) * betaSeries hp

theorem coeff_zero_betaSeries (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) :
    constantCoeff (betaSeries hp) = 2 * lam * rho / fossD0 lam mu psi rho := by
  rw [← coeff_zero_eq_constantCoeff_apply, (betaSeries_eval hp hl hpsi hrho).coeff_zero, fossilBeta,
    fossD0_eq (r := r) hl hpsi]

theorem betaSeries_mul_dSeries (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) :
    betaSeries hp * dSeries hp = PowerSeries.C (2 * lam * rho) := by
  have hD := fossD0_pos (mu := mu) hl hpsi hrho.le
  have h0 : constantCoeff (betaSeries hp) ≠ 0 := by
    rw [coeff_zero_betaSeries hp hl hpsi hrho]; positivity
  rw [dSeries, mul_left_comm, PowerSeries.mul_inv_cancel _ h0, mul_one]

theorem dSeries_eq (hl : 0 < lam) :
    dSeries hp = PowerSeries.C (fossD0 lam mu psi rho) - PowerSeries.C (2 * (psi * (1 - r))) * X
      - PowerSeries.C (2 * lam) * extSeries hp := by
  have h : (PowerSeries.C (2 * lam) : ℝ⟦X⟧) * PowerSeries.C (2 * lam)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (by positivity), map_one]
  rw [extSeries]
  linear_combination (PowerSeries.C (fossD0 lam mu psi rho) - dSeries hp
    - PowerSeries.C (2 * (psi * (1 - r))) * X) * h

theorem constantCoeff_extSeries (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) :
    constantCoeff (extSeries hp) = 0 := by
  have hD := fossD0_pos (mu := mu) hl hpsi hrho.le
  have h := congrArg constantCoeff (betaSeries_mul_dSeries hp hl hpsi hrho)
  rw [map_mul, coeff_zero_betaSeries hp hl hpsi hrho, constantCoeff_C] at h
  have h' : constantCoeff (dSeries hp) = fossD0 lam mu psi rho := by
    have h2 : 2 * lam * rho ≠ 0 := by positivity
    field_simp at h
    exact h
  simp [extSeries, h']

/-- **`c₁ e = λ e² + A₁ X e + (ψ r + A₁ E₀) X`**, `e = E - E₀`. -/
theorem extSeries_quad (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho) :
    PowerSeries.C (bdsC1 lam mu psi) * extSeries hp
      = PowerSeries.C lam * extSeries hp ^ 2
        + PowerSeries.C (psi * (1 - r)) * X * extSeries hp
        + PowerSeries.C (fossE1c lam mu psi r) * X := by
  have hsq : bdsC1 lam mu psi ^ 2 = (lam - mu - psi) ^ 2 + 4 * lam * psi :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (lam - mu - psi), mul_pos hl hpsi])
  have hD := fossD0_pos (mu := mu) hl hpsi hrho.le
  have hB0 : betaSeries hp ≠ 0 := fun h => by
    have := coeff_zero_betaSeries hp hl hpsi hrho
    rw [h, map_zero] at this
    have h2 : 0 < 2 * lam * rho / fossD0 lam mu psi rho := by positivity
    exact h2.ne this
  have hBD := betaSeries_mul_dSeries hp hl hpsi hrho
  have hQ := betaSeries_quad hp hl hpsi hrho
  rw [← hBD] at hQ
  have hQ' : (dSeries hp + (PowerSeries.C (lam - mu - psi - 2 * lam * rho)
        + PowerSeries.C (psi * (1 - r)) * X)) ^ 2
      = (PowerSeries.C (lam - mu - psi) + PowerSeries.C (psi * (1 - r)) * X) ^ 2
          + PowerSeries.C (4 * lam * psi) * (PowerSeries.C 1 + PowerSeries.C (-1) * X) :=
    mul_left_cancel₀ (pow_ne_zero 2 hB0) (by rw [← hQ]; ring)
  have hd0 : fossD0 lam mu psi rho = bdsC1 lam mu psi - (lam - mu - psi) + 2 * lam * rho := by
    rw [fossD0_eq (r := 0) hl hpsi]
    simp only [fossilD, mul_zero, add_zero, sub_zero, mul_one]; ring
  have hb : 4 * lam * fossE1c lam mu psi r
      = 4 * lam * psi - 2 * (psi * (1 - r)) * (bdsC1 lam mu psi + (lam - mu - psi)) := by
    show 4 * lam * (psi * r + psi * (1 - r) * fossE0 lam mu psi) = _
    rw [fossE0_eq hl hmu hpsi]; field_simp; ring
  rw [dSeries_eq hp hl, hd0] at hQ'
  have hsqC := congrArg (PowerSeries.C (R := ℝ)) hsq
  have hbC := congrArg (PowerSeries.C (R := ℝ)) hb
  have h4 : (PowerSeries.C (4 * lam) : ℝ⟦X⟧) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ PowerSeries.C_injective]; positivity
  refine mul_left_cancel₀ h4 ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, map_one] at hQ' hsqC hbC ⊢
  linear_combination -hQ' + hsqC - X * hbC

/-- The recurrence of the coefficients of `E - E₀`. -/
theorem coeff_extSeries_succ (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (n : ℕ) :
    bdsC1 lam mu psi * coeff (n + 1) (extSeries hp)
      = lam * ∑ i ∈ Finset.range n, coeff (i + 1) (extSeries hp) * coeff (n - i) (extSeries hp)
        + psi * (1 - r) * coeff n (extSeries hp)
        + if n = 0 then fossE1c lam mu psi r else 0 := by
  have h0 : coeff 0 (extSeries hp) = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_extSeries hp hl hpsi hrho]
  have h := congrArg (coeff (n + 1)) (extSeries_quad hp hl hmu hpsi hrho)
  rw [map_add, map_add, coeff_C_mul, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
    coeff_C_mul, coeff_X, sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (extSeries hp) * coeff j (extSeries hp)), Finset.sum_range_succ,
    Finset.sum_range_succ', Nat.sub_self, h0, mul_zero, zero_mul, add_zero, add_zero] at h
  rw [h]
  congr 1
  · congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right]
  · by_cases hn : n = 0 <;> simp [hn]

/-- The coefficients of `T`. -/
theorem coeff_tSeries_succ (n : ℕ) :
    coeff (n + 1) (tSeries hp) = ((if n = 0 then 2 * (psi * (1 - r)) else 0)
      + 2 * lam * coeff (n + 1) (extSeries hp)) / fossD0 lam mu psi rho := by
  rw [tSeries, coeff_C_mul, map_add, coeff_C_mul, coeff_C_mul, coeff_X, div_eq_inv_mul]
  by_cases hn : n = 0 <;> simp [hn]

theorem coeff_tSeries_zero (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) :
    coeff 0 (tSeries hp) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [tSeries, constantCoeff_extSeries hp hl hpsi hrho]

/-- `(1 - T) · (1 / (1 - T)) = 1`. -/
theorem gSeries_mul (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) :
    gSeries hp * (1 - tSeries hp) = 1 := by
  have hD := fossD0_pos (mu := mu) hl hpsi hrho.le
  have hBD := betaSeries_mul_dSeries hp hl hpsi hrho
  have h1 : (PowerSeries.C (fossD0 lam mu psi rho / (2 * lam * rho)) : ℝ⟦X⟧)
      * PowerSeries.C (2 * lam * rho) = PowerSeries.C (fossD0 lam mu psi rho) := by
    rw [← map_mul, div_mul_cancel₀ _ (by positivity)]
  have h2 : (PowerSeries.C (fossD0 lam mu psi rho) : ℝ⟦X⟧)
      * PowerSeries.C (fossD0 lam mu psi rho)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hD.ne', map_one]
  have hd : dSeries hp = PowerSeries.C (fossD0 lam mu psi rho) * (1 - tSeries hp) := by
    rw [dSeries_eq hp hl, tSeries]
    linear_combination (PowerSeries.C (2 * (psi * (1 - r))) * X
      + PowerSeries.C (2 * lam) * extSeries hp) * h2
  refine mul_left_cancel₀ (a := (PowerSeries.C (fossD0 lam mu psi rho) : ℝ⟦X⟧)) ?_ ?_
  · rw [Ne, map_eq_zero_iff _ PowerSeries.C_injective]; exact hD.ne'
  · rw [mul_one, gSeries]
    rw [hd] at hBD
    linear_combination PowerSeries.C (fossD0 lam mu psi rho / (2 * lam * rho)) * hBD + h1

/-- **The recurrence of the power**: `X F' = m (X T') F + T (X F')`, `F = (1 - T)^{-m}`. -/
theorem coeff_gSeries_pow (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) (m n : ℕ) :
    ((n : ℕ) : ℝ) * coeff n (gSeries hp ^ m)
      = ∑ i ∈ Finset.range n, ((m * (i + 1) + (n - 1 - i) : ℕ) : ℝ)
          * coeff (i + 1) (tSeries hp) * coeff (n - 1 - i) (gSeries hp ^ m) := by
  set G := gSeries hp
  set T := tSeries hp
  have hG : G * (1 - T) = 1 := gSeries_mul hp hl hpsi hrho
  have hdG : (1 - T) * d⁄dX G = G * d⁄dX T := by
    have h := congrArg (fun A : ℝ⟦X⟧ => d⁄dX A) hG
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination h
  have hF : (1 - T) * d⁄dX (G ^ m) = (m : ℝ⟦X⟧) * G ^ m * d⁄dX T := by
    rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel]
      linear_combination ((m + 1 : ℕ) : ℝ⟦X⟧) * G ^ m * hdG
  have hc : ∀ (A : ℝ⟦X⟧) (k : ℕ), coeff k (X * d⁄dX A) = (k : ℝ) * coeff k A := by
    intro A k
    rcases k with _ | k
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have hE : X * d⁄dX (G ^ m)
      = PowerSeries.C (m : ℝ) * ((X * d⁄dX T) * G ^ m)
        + T * (X * d⁄dX (G ^ m)) := by
    rw [map_natCast]
    linear_combination X * hF
  have h := congrArg (coeff n) hE
  rw [hc, map_add, coeff_C_mul, coeff_mul, coeff_mul] at h
  rw [h, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [hc]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (m : ℝ) * ((i : ℝ) * coeff i T * coeff j (G ^ m))
      + coeff i T * ((j : ℝ) * coeff j (G ^ m))), Finset.sum_range_succ']
  have h0 : coeff 0 T = 0 := coeff_tSeries_zero hp hl hpsi hrho
  simp only [h0, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show n - (i + 1) = n - 1 - i by omega]
  push_cast
  ring

end Series

/-! ### The arrays of the program -/

theorem size_buildLogs (next : Array ℝ → ℝ) (n : ℕ) : (buildLogs next n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [buildLogs, ih]

theorem getD_buildLogs (next : Array ℝ → ℝ) {i n : ℕ} (h : i < n) :
    (buildLogs next n).getD i 0 = next (buildLogs next i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs := size_buildLogs next n
    simp only [buildLogs, Array.getD_eq_getD_getElem?, Array.getElem?_push, hs]
    rcases Nat.lt_or_ge i n with h' | h'
    · rw [ite_eq_right (by omega), ← Array.getD_eq_getD_getElem?, ih h']
    · obtain rfl : i = n := by omega
      simp

section Program

variable (hp : BdsrParams lam mu psi rho r)

theorem sum_map_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- **The logs of the coefficients of `E - E₀`**, when `ψ r + A₁ E₀ > 0`: they are positive. -/
theorem exp_logExtNext (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hr1 : r ≤ 1) (hb : 0 < fossE1c lam mu psi r) (n : ℕ) :
    Real.exp (logExtNext lam mu psi r (buildLogs (logExtNext lam mu psi r) n))
      = coeff (n + 1) (extSeries hp) := by
  have hc := bdsC1_pos (mu := mu) hl hpsi
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hrec := coeff_extSeries_succ hp hl hmu hpsi hrho n
  set a := buildLogs (logExtNext lam mu psi r) n with ha
  have hs : a.size = n := size_buildLogs _ n
  have hget : ∀ i < n, Real.exp (a.getD i 0) = coeff (i + 1) (extSeries hp) := fun i hi => by
    rw [ha, getD_buildLogs _ hi, ih i hi]
  have hA : 0 ≤ psi * (1 - r) := mul_nonneg hpsi.le (by linarith)
  rw [← mul_right_inj' hc.ne', hrec]
  show bdsC1 lam mu psi * Real.exp ((if a.size = 0 then Real.log (fossE1c lam mu psi r)
    else logSumExp (((List.range a.size).map fun i =>
        Real.log lam + a.getD i 0 + a.getD (a.size - 1 - i) 0)
      ++ (if decide (psi * (1 - r) ≤ 0) = true then []
        else [Real.log (psi * (1 - r)) + a.getD (a.size - 1) 0])))
      - Real.log (fbdC1 lam mu psi)) = _
  rw [fbdC1_eq hl hpsi, Real.exp_sub, Real.exp_log hc, mul_div_cancel₀ _ hc.ne', hs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : coeff 0 (extSeries hp) = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_extSeries hp hl hpsi hrho]
    simp [h0, Real.exp_log hb]
  · rw [ite_eq_right hn.ne', ite_eq_right hn.ne', add_zero, exp_logSumExp (by simp; omega), List.map_append,
      List.sum_append, List.map_map, sum_map_range, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      simp only [Function.comp_apply]
      rw [Real.exp_add, Real.exp_add, Real.exp_log hl, hget i hi, hget _ (by omega),
        show n - 1 - i + 1 = n - i by omega]
      ring
    · split_ifs with h
      · have : psi * (1 - r) = 0 := le_antisymm (by simpa using h) hA
        simp [this]
      · have hA' : 0 < psi * (1 - r) := by simpa using h
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [Real.exp_add, Real.exp_log hA', hget _ (by omega), show n - 1 + 1 = n by omega]

/-- Every coefficient of `E - E₀` is nonnegative. -/
theorem coeff_extSeries_nonneg (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) : 0 ≤ coeff n (extSeries hp) := by
  have hc := bdsC1_pos (mu := mu) hl hpsi
  have hA : 0 ≤ psi * (1 - r) := mul_nonneg hpsi.le (by linarith)
  have hb := fossE1c_nonneg hl hmu hpsi hr0 hr1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_extSeries hp hl hpsi hrho]
  · refine nonneg_of_mul_nonneg_right ?_ hc
    rw [coeff_extSeries_succ hp hl hmu hpsi hrho n]
    refine add_nonneg (add_nonneg (mul_nonneg hl.le (Finset.sum_nonneg fun i hi => ?_))
      (mul_nonneg hA (ih n (by omega)))) (by split_ifs <;> [exact hb; exact le_rfl])
    have := Finset.mem_range.1 hi
    exact mul_nonneg (ih _ (by omega)) (ih _ (by omega))

/-- **Every coefficient of `T` is nonnegative.** -/
theorem coeff_tSeries_nonneg (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) : 0 ≤ coeff n (tSeries hp) := by
  rcases n with _ | n
  · rw [coeff_tSeries_zero hp hl hpsi hrho]
  · rw [coeff_tSeries_succ]
    have hA : 0 ≤ psi * (1 - r) := mul_nonneg hpsi.le (by linarith)
    have := coeff_extSeries_nonneg hp hl hmu hpsi hrho hr0 hr1 (n + 1)
    have := fossD0_pos (mu := mu) hl hpsi hrho.le
    split_ifs <;> positivity

/-- With no removal and no extinction `E` is constant. -/
theorem coeff_extSeries_eq_zero (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hb : fossE1c lam mu psi r = 0) (n : ℕ) : coeff n (extSeries hp) = 0 := by
  have hc := bdsC1_pos (mu := mu) hl hpsi
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_extSeries hp hl hpsi hrho]
  · have h := coeff_extSeries_succ hp hl hmu hpsi hrho n
    rw [ih n (by omega), hb, Finset.sum_eq_zero fun i hi => by
      rw [ih (i + 1) (by have := Finset.mem_range.1 hi; omega), zero_mul]] at h
    simpa [hc.ne'] using h

/-- The array `t` holds the logs of the first coefficients of `T` from that of `X`, those past
its end up to the order `k` being `0`. -/
structure LogT (k : ℕ) (t : Array ℝ) : Prop where
  size_pos : 0 < k → 0 < t.size
  exp_getD : ∀ i < t.size, Real.exp (t.getD i 0) = coeff (i + 1) (tSeries hp)
  eq_zero : ∀ i, t.size ≤ i → i < k → coeff (i + 1) (tSeries hp) = 0

theorem logT_logTCoefs (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) : LogT hp k (logTCoefs lam mu psi rho r k) := by
  have hc := bdsC1_pos (mu := mu) hl hpsi
  have hD := fossD0_pos (mu := mu) hl hpsi hrho.le
  have hA : 0 ≤ psi * (1 - r) := mul_nonneg hpsi.le (by linarith)
  have hb0 := fossE1c_nonneg hl hmu hpsi hr0 hr1
  by_cases hb : fossE1c lam mu psi r ≤ 0
  · have hb' := le_antisymm hb hb0
    have he := coeff_extSeries_eq_zero hp hl hmu hpsi hrho hb'
    have hA' : 0 < psi * (1 - r) := by
      have h1 : psi * r = 0 := by
        have h2 : psi * r + psi * (1 - r) * fossE0 lam mu psi = 0 := hb'
        have := mul_nonneg hpsi.le hr0
        have := mul_nonneg hA (fossE0_nonneg hl hmu hpsi)
        linarith
      nlinarith
    have ht : logTCoefs lam mu psi rho r k
        = #[Real.log (((2 : ℕ) : ℝ) * (psi * (1 - r))) - Real.log (fossD0 lam mu psi rho)] :=
      ite_eq_left (decide_eq_true hb)
    rw [ht]
    refine ⟨fun _ => by simp, fun i hi => ?_, fun i hi _ => ?_⟩
    · obtain rfl : i = 0 := by simpa using hi
      rw [coeff_tSeries_succ, he]
      simp [Real.exp_sub, Real.exp_log hD, Real.exp_log
        (mul_pos two_pos hA')]
    · rw [coeff_tSeries_succ, he, ite_eq_right (by simp at hi; omega)]; simp
  · push Not at hb
    set e := logExtCoefs lam mu psi r k with hedef
    have he : ∀ i < k, Real.exp (e.getD i 0) = coeff (i + 1) (extSeries hp) := fun i hi => by
      rw [hedef, logExtCoefs, getD_buildLogs _ hi, exp_logExtNext hp hl hmu hpsi hrho hr1 hb]
    have ht : logTCoefs lam mu psi rho r k = ((List.range k).map fun i =>
      (if i = 0 then Real.log (((2 : ℕ) : ℝ) * (psi * (1 - r))
            + ((2 : ℕ) : ℝ) * lam * (fossE1c lam mu psi r / fbdC1 lam mu psi))
        else Real.log (((2 : ℕ) : ℝ) * lam) + e.getD i 0)
          - Real.log (fossD0 lam mu psi rho)).toArray :=
      ite_eq_right (by show ¬decide _ = true; simpa using hb)
    have hs : (logTCoefs lam mu psi rho r k).size = k := by rw [ht]; simp
    refine ⟨fun h => by rwa [hs], fun i hi => ?_, fun i hi hi' => by omega⟩
    rw [hs] at hi
    have hget : (logTCoefs lam mu psi rho r k).getD i 0
        = (if i = 0 then Real.log (((2 : ℕ) : ℝ) * (psi * (1 - r))
            + ((2 : ℕ) : ℝ) * lam * (fossE1c lam mu psi r / fbdC1 lam mu psi))
        else Real.log (((2 : ℕ) : ℝ) * lam) + e.getD i 0)
          - Real.log (fossD0 lam mu psi rho) := by
      rw [ht]
      simp [Array.getD_eq_getD_getElem?, List.getElem?_range hi]
    rw [hget, Real.exp_sub, Real.exp_log hD, coeff_tSeries_succ]
    congr 1
    split_ifs with h
    · subst h
      have h1 := coeff_extSeries_succ hp hl hmu hpsi hrho 0
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_extSeries hp hl hpsi hrho] at h1
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, ↓reduceIte] at h1
      rw [fbdC1_eq hl hpsi, Real.exp_log (by positivity), ← h1]
      push_cast
      field_simp
    · rw [Real.exp_add, Real.exp_log (by positivity), he i hi]
      push_cast
      ring

/-- **The logs of the coefficients of `(1 - T)^{-m}`.** -/
theorem exp_logPowNext (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {k m : ℕ} (hm : 1 ≤ m)
    {t : Array ℝ} (ht : LogT hp k t) {n : ℕ} (hn : n ≤ k) :
    Real.exp (logPowNext t m (buildLogs (logPowNext t m) n)) = coeff n (gSeries hp ^ m) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  set a := buildLogs (logPowNext t m) n with ha
  have hs : a.size = n := size_buildLogs _ n
  have hget : ∀ i < n, Real.exp (a.getD i 0) = coeff i (gSeries hp ^ m) := fun i hi => by
    rw [ha, getD_buildLogs _ hi, ih i hi (by omega)]
  show Real.exp (if a.size = 0 then 0 else logSumExp ((List.range (min a.size t.size)).map fun i =>
      Real.log ((m * (i + 1) + (a.size - 1 - i) : ℕ) : ℝ) + t.getD i 0
        + a.getD (a.size - 1 - i) 0) - Real.log ((a.size : ℕ) : ℝ)) = _
  rw [hs]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have h1 : constantCoeff (gSeries hp) = 1 := by
      have h := congrArg constantCoeff (gSeries_mul hp hl hpsi hrho)
      have h0 := coeff_tSeries_zero hp hl hpsi hrho
      rw [coeff_zero_eq_constantCoeff_apply] at h0
      simpa [h0] using h
    simp [coeff_zero_eq_constantCoeff_apply, h1]
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hts := ht.size_pos (by omega)
    rw [ite_eq_right hn0.ne', Real.exp_sub, Real.exp_log hnR, div_eq_iff hnR.ne', mul_comm,
      coeff_gSeries_pow hp hl hpsi hrho,
      exp_logSumExp (by rw [Ne, List.map_eq_nil_iff, List.range_eq_nil]; omega), List.map_map, sum_map_range]
    rw [← Finset.sum_subset (Finset.range_mono (min_le_left n t.size)) fun i hi hi' => ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      simp only [Function.comp_apply]
      have hpos : 0 < m * (i + 1) + (n - 1 - i) :=
        Nat.add_pos_left (Nat.mul_pos hm (Nat.succ_pos i)) _
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by exact_mod_cast hpos),
        ht.exp_getD i (by omega), hget _ (by omega)]
    · rw [Finset.mem_range] at hi hi'
      rw [ht.eq_zero i (by omega) (by omega)]; simp

theorem fbdFossNorm_ne_top (hl : 0 < lam) (hrho : 0 < rho) (k m : ℕ) :
    fbdFossNorm hp k (m + 1) ≠ ∞ := by
  refine ne_top_of_le_ne_top (fbdExtNorm_ne_top hp hl hrho m) ?_
  exact setLIntegral_mono' measurableSet_Ioi fun T _ => measure_mono Set.inter_subset_right

/-- **`logFossNorm` is `log Z_{k,m}`**, for `λ, ψ, ρ > 0`, `m ≥ 1` and every removal probability:
`exp (logFossNorm λ μ ψ ρ r k m) = ∫₀^∞ P_T(k fossils, m extant samples) dT`. -/
theorem logFossNorm_eq (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    ENNReal.ofReal (Real.exp (logFossNorm lam mu psi rho r k m)) = fbdFossNorm hp k m := by
  have hD := fossD0_pos (mu := mu) hl hpsi hrho.le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : 0 < 2 * lam * rho := by positivity
  rw [← ENNReal.ofReal_toReal (a := fbdFossNorm hp k m) (by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm; exact fbdFossNorm_ne_top hp hl hrho k j)]
  congr 1
  have hE : logFossNorm lam mu psi rho r k m
      = (m : ℝ) * (Real.log (2 * lam * rho) - Real.log (fossD0 lam mu psi rho))
        + (logPowCoefs (logTCoefs lam mu psi rho r k) m k).getD k 0 - Real.log (lam * m) := by
    show ((m : ℕ) : ℝ) * (Real.log (((2 : ℕ) : ℝ) * lam * rho) - _) + _ - _ = _
    push_cast; rfl
  have hF : Real.exp ((logPowCoefs (logTCoefs lam mu psi rho r k) m k).getD k 0)
      = coeff k (gSeries hp ^ m) := by
    rw [logPowCoefs, getD_buildLogs _ (Nat.lt_succ_self k)]
    exact exp_logPowNext hp hl hpsi hrho hm
      (logT_logTCoefs hp hl hp.mu_nonneg hpsi hrho hp.r_nonneg hp.r_le_one k) le_rfl
  have hS : lam * m * (fbdFossNorm hp k m).toReal = coeff k (betaSeries hp ^ m) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [← fossNormSeries_eq hp hl hpsi hrho j, coeff_C_mul, fossNormSeries, coeff_mk]
    push_cast; ring
  rw [hE, Real.exp_sub, Real.exp_add, hF, Real.exp_log (by positivity), ← Real.log_div hK.ne' hD.ne',
    ← Real.log_pow, Real.exp_log (by positivity), div_eq_iff (by positivity), mul_comm _ (lam * _),
    hS, gSeries, mul_pow, ← map_pow, coeff_C_mul, ← mul_assoc, ← mul_pow,
    div_mul_div_cancel₀ hD.ne', div_self hK.ne', one_pow, one_mul]

end Program

end HTree

end PhyloLean
