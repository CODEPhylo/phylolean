import PhyloLean.BirthDeath.SamplingFunctions
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The probability of no sample, integrated over the origin

The probability `p₀(T; λ, μ, ψ, ρ)` that a lineage at height `T` leaves no sample (`bdsP0`) at two
values `ρ₀`, `ρ₁` of the sampling probability and the same `λ, μ, ψ`. Since
`p₀ = (λ + μ + ψ - 2 B'/B) / (2 λ)` and the two share `c₁`,
`p₀(ρ₁) - p₀(ρ₀) = (B₀'/B₀ - B₁'/B₁) / λ`, the derivative of `(log B₀ - log B₁) / λ`, which is `0`
at `T = 0` (`B(0) = 2`) and tends to `log ((1 + c₂(ρ₀)) / (1 + c₂(ρ₁))) / λ`
(`B(T) e^{-c₁ T / 2} → 1 + c₂`). So

  **`∫₀^∞ (p₀(T; ρ₁) - p₀(T; ρ₀)) dT = log ((1 + c₂(ρ₀)) / (1 + c₂(ρ₁))) / λ`**.

At the substituted parameters of the generating function of the numbers of fossils and of extant
samples (`FossilCountPgf`) this is the origin integral under the improper uniform prior, from which
the normaliser of the law conditioned on those numbers is computed (`FossilCountNorm`).

| Theorem | Statement |
|---|---|
| `bdsP0_sub_bdsP0` | `p₀(ρ₁) - p₀(ρ₀) = (B₀'/B₀ - B₁'/B₁) / λ` at the same `λ, μ, ψ` |
| `bdsB_div_bdsB` | `B₀ / B₁` with the factor `e^{c₁ t / 2}` cancelled |
| `tendsto_log_bdsB_sub` | `log B₀ - log B₁ → log ((1 + c₂(ρ₀)) / (1 + c₂(ρ₁)))` |
| `integral_bdsP0_sub` | **the integral**, when the difference is non-negative |
-/

open MeasureTheory Set Real Filter Topology

namespace PhyloLean

variable {lam mu psi : ℝ}

/-! ### Two values of `ρ` at the same `λ, μ, ψ` -/

section TwoRho

variable {rho₀ rho₁ : ℝ}

/-- `p₀(ρ₁) - p₀(ρ₀) = (B₀'/B₀ - B₁'/B₁) / λ`. -/
theorem bdsP0_sub_bdsP0 (hl : lam ≠ 0) {t : ℝ} (h1 : bdsB lam mu psi rho₁ t ≠ 0)
    (h0 : bdsB lam mu psi rho₀ t ≠ 0) :
    bdsP0 lam mu psi rho₁ t - bdsP0 lam mu psi rho₀ t
      = (bdsB' lam mu psi rho₀ t / bdsB lam mu psi rho₀ t
          - bdsB' lam mu psi rho₁ t / bdsB lam mu psi rho₁ t) / lam := by
  unfold bdsP0
  field_simp
  ring

/-- `B₀ / B₁` with the factor `e^{c₁ t / 2}` cancelled. -/
theorem bdsB_div_bdsB (t : ℝ) :
    bdsB lam mu psi rho₀ t / bdsB lam mu psi rho₁ t
      = ((1 - bdsC2 lam mu psi rho₀) * exp (-(bdsC1 lam mu psi * t)) + (1 + bdsC2 lam mu psi rho₀))
        / ((1 - bdsC2 lam mu psi rho₁) * exp (-(bdsC1 lam mu psi * t))
          + (1 + bdsC2 lam mu psi rho₁)) := by
  have he : exp (bdsC1 lam mu psi * t / 2) ≠ 0 := (exp_pos _).ne'
  have key : ∀ d : ℝ, exp (-(bdsC1 lam mu psi * t / 2)) * (1 - d)
      + exp (bdsC1 lam mu psi * t / 2) * (1 + d)
      = exp (bdsC1 lam mu psi * t / 2) * ((1 - d) * exp (-(bdsC1 lam mu psi * t)) + (1 + d)) := by
    intro d
    have : exp (bdsC1 lam mu psi * t / 2) * exp (-(bdsC1 lam mu psi * t))
        = exp (-(bdsC1 lam mu psi * t / 2)) := by rw [← exp_add]; ring_nf
    linear_combination (d - 1) * this
  unfold bdsB
  rw [key, key, mul_div_mul_left _ _ he]

/-- **`log B₀ - log B₁ → log ((1 + c₂(ρ₀)) / (1 + c₂(ρ₁)))`**. -/
theorem tendsto_log_bdsB_sub (hc1 : 0 < bdsC1 lam mu psi) (hc0 : -1 < bdsC2 lam mu psi rho₀)
    (hc1' : -1 < bdsC2 lam mu psi rho₁) :
    Tendsto (fun t => log (bdsB lam mu psi rho₀ t) - log (bdsB lam mu psi rho₁ t)) atTop
      (𝓝 (log ((1 + bdsC2 lam mu psi rho₀) / (1 + bdsC2 lam mu psi rho₁)))) := by
  set c := bdsC1 lam mu psi
  set d₀ := bdsC2 lam mu psi rho₀
  set d₁ := bdsC2 lam mu psi rho₁
  have hE : Tendsto (fun t => exp (-(c * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc1)
  have hq : Tendsto (fun t => ((1 - d₀) * exp (-(c * t)) + (1 + d₀))
      / ((1 - d₁) * exp (-(c * t)) + (1 + d₁))) atTop (𝓝 ((1 + d₀) / (1 + d₁))) := by
    have := ((hE.const_mul (1 - d₀)).add_const (1 + d₀)).div
      ((hE.const_mul (1 - d₁)).add_const (1 + d₁)) (by linarith)
    simp only [mul_zero, zero_add] at this
    exact this
  have hd0 : 0 < 1 + d₀ := by linarith
  have hd1 : 0 < 1 + d₁ := by linarith
  have hl := ((continuousAt_log (div_pos hd0 hd1).ne').tendsto).comp hq
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hB0 := bdsB_pos hc1 hc0 ht
  have hB1 := bdsB_pos hc1 hc1' ht
  rw [Function.comp_apply, ← log_div hB0.ne' hB1.ne', bdsB_div_bdsB]

/-- **The integral of `p₀(ρ₁) - p₀(ρ₀)` over the heights**, when it is non-negative:
`log ((1 + c₂(ρ₀)) / (1 + c₂(ρ₁))) / λ`. -/
theorem integral_bdsP0_sub (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc0 : -1 < bdsC2 lam mu psi rho₀) (hc1' : -1 < bdsC2 lam mu psi rho₁)
    (hnn : ∀ t, 0 < t → 0 ≤ bdsP0 lam mu psi rho₁ t - bdsP0 lam mu psi rho₀ t) :
    IntegrableOn (fun t => bdsP0 lam mu psi rho₁ t - bdsP0 lam mu psi rho₀ t) (Ioi 0) ∧
    ∫ t in Ioi 0, (bdsP0 lam mu psi rho₁ t - bdsP0 lam mu psi rho₀ t)
      = log ((1 + bdsC2 lam mu psi rho₀) / (1 + bdsC2 lam mu psi rho₁)) / lam := by
  set F : ℝ → ℝ := fun t => (log (bdsB lam mu psi rho₀ t) - log (bdsB lam mu psi rho₁ t)) / lam
  have hF : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F (bdsP0 lam mu psi rho₁ t - bdsP0 lam mu psi rho₀ t) t := by
    intro t ht
    have hB0 := bdsB_pos hc1 hc0 (mem_Ici.1 ht)
    have hB1 := bdsB_pos hc1 hc1' (mem_Ici.1 ht)
    rw [bdsP0_sub_bdsP0 hl.ne' hB1.ne' hB0.ne']
    exact (((hasDerivAt_bdsB t).log hB0.ne').sub ((hasDerivAt_bdsB t).log hB1.ne')).div_const lam
  have hT : Tendsto F atTop
      (𝓝 (log ((1 + bdsC2 lam mu psi rho₀) / (1 + bdsC2 lam mu psi rho₁)) / lam)) :=
    (tendsto_log_bdsB_sub hc1 hc0 hc1').div_const lam
  have hF0 : F 0 = 0 := by simp [F, bdsB_zero]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hF (fun t ht => hnn t ht) hT, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hF (fun t ht => hnn t ht) hT, hF0, sub_zero]

end TwoRho

end PhyloLean
