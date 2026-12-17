import PhyloLean.BirthDeath.SamplingFunctions

/-!
# The generating function of the number of samples, with removal probability `r`

In the birth-death-sampling model with removal probability `r` (a lineage sampled through time is
removed with probability `r`; `r = 0` is the fossilized birth-death model, `r = 1` the model with
removal of `BirthDeath/Forward`), let `N` be the number of samples left by one lineage starting at
height `t` and `G(z, t) = E[z^N]`. The backward equation of `G` in the height is

  `∂G/∂t = λ G² - (λ + μ + ψ) G + μ + ψ z (r + (1 - r) G)`,   `G(z, 0) = 1 - ρ + ρ z`:

a sampling at rate `ψ` contributes `z`, and then the lineage is removed (probability `r`) or
continues (probability `1 - r`, factor `G`). This is the equation of `p₀` with the
**substituted parameters**

  `(λ, μ + r ψ z, ψ (1 - z), ρ (1 - z))`:

the constant term is `μ + r ψ z`, the linear coefficient `-(λ + μ + ψ) + (1 - r) ψ z
= -(λ + (μ + r ψ z) + ψ (1 - z))`. So **`G(z, t) = p₀(t; λ, μ + r ψ z, ψ (1 - z), ρ (1 - z))`**.
The probabilistic reading is thinning: mark each sample with probability `1 - z`; then `E[z^N]` is
the probability of no marked sample; the marked samples are a sampling process with rates
`ψ (1 - z)` and `ρ (1 - z)`, and an unmarked sampling through time is a death with probability `r`
and nothing otherwise.

This file proves the analytic half: the closed form solves the `r`-general equation with the right
initial value (`hasDerivAt_sampleCountPgf`, `sampleCountPgf_zero`). For `r = 1` the forward
process gives `E[z^N]` = this closed form (`bdsPgf_eq_bdsP0` in `BirthDeath/Forward/SampleCount`).
For `r = 0` the same argument needs a forward process without removal (sampled ancestors), which
is not yet formalised: its first step at a sampling event is "a sampled ancestor, then the process
continues from the same height", so its law is a fixed point in which a sampling event returns an
outcome with one more sample and the continuing lineage's outcome, and the first-step equation of
`E[z^N]` is the integral form of the equation above.

| Object | Meaning |
|---|---|
| `sampleCountPgf lam mu psi rho r z t` | **`p₀(t; λ, μ + r ψ z, ψ (1 - z), ρ (1 - z))`, the generating function of the number of samples** |

| Theorem | Statement |
|---|---|
| `hasDerivAt_sampleCountPgf` | **`G' = λ G² - (λ + μ + ψ) G + μ + ψ z (r + (1 - r) G)`** |
| `sampleCountPgf_zero` | **`G(z, 0) = 1 - ρ + ρ z`** |
| `sampleCountPgf_B_pos` | the closed form is defined at every height `t ≥ 0` for `λ > 0`, `ψ > 0`, `z < 1`, `ρ ≥ 0` |
-/

namespace PhyloLean

/-- **The generating function `E[z^N]` of the number of samples**, with removal probability `r`:
`p₀(t; λ, μ + r ψ z, ψ (1 - z), ρ (1 - z))`. -/
noncomputable def sampleCountPgf (lam mu psi rho r z t : ℝ) : ℝ :=
  bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) (rho * (1 - z)) t

variable {lam mu psi rho r z : ℝ}

/-- **The backward equation of the generating function**, with removal probability `r`:
`G' = λ G² - (λ + μ + ψ) G + μ + ψ z (r + (1 - r) G)`, wherever the closed form is defined. -/
theorem hasDerivAt_sampleCountPgf (h : 0 ≤ lam * (psi * (1 - z))) (hl : lam ≠ 0) {t : ℝ}
    (hB : bdsB lam (mu + r * psi * z) (psi * (1 - z)) (rho * (1 - z)) t ≠ 0) :
    HasDerivAt (sampleCountPgf lam mu psi rho r z)
      (lam * sampleCountPgf lam mu psi rho r z t ^ 2
        - (lam + mu + psi) * sampleCountPgf lam mu psi rho r z t
        + mu + psi * z * (r + (1 - r) * sampleCountPgf lam mu psi rho r z t)) t := by
  have := hasDerivAt_bdsP0 (mu := mu + r * psi * z) h hl hB
  unfold sampleCountPgf
  refine this.congr_deriv ?_
  ring

/-- **The initial value**: `G(z, 0) = 1 - ρ + ρ z`. -/
theorem sampleCountPgf_zero (hl : lam ≠ 0)
    (hc1 : bdsC1 lam (mu + r * psi * z) (psi * (1 - z)) ≠ 0) :
    sampleCountPgf lam mu psi rho r z 0 = 1 - rho + rho * z := by
  unfold sampleCountPgf
  rw [bdsP0_zero hl hc1]
  ring

/-- The closed form is defined at every height `t ≥ 0` for `λ > 0`, `ψ > 0`, `z < 1`, `ρ ≥ 0`. -/
theorem sampleCountPgf_B_pos (hl : 0 < lam) (hpsi : 0 < psi) (hz1 : z < 1) (hrho : 0 ≤ rho)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < bdsB lam (mu + r * psi * z) (psi * (1 - z)) (rho * (1 - z)) t := by
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  exact bdsB_pos (bdsC1_pos hl hpsi') (bdsC2_gt hl hpsi' (mul_nonneg hrho (by linarith))) ht

/-- At `r = 1` the generating function has the substituted parameters of the removal model,
`(λ, μ + ψ z, ψ (1 - z), ρ (1 - z))`. -/
theorem sampleCountPgf_one :
    sampleCountPgf lam mu psi rho 1 z = bdsP0 lam (mu + psi * z) (psi * (1 - z)) (rho * (1 - z)) := by
  unfold sampleCountPgf
  rw [one_mul]

end PhyloLean
