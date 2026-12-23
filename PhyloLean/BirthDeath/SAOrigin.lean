import PhyloLean.BirthDeath.SamplingFunctions
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The origin of the birth-death-sampling model, integrated out

In the density of a sampled tree given the origin `T` (Stadler 2010; `saDens` for sampled-ancestor
trees), the origin enters only through the factor `g T = 1 / B(T)²` of the edge above the root and
through the requirement that every height lie below `T`. Under the improper uniform prior on the
origin (Gernhard 2008, as for `birthDeathTaxa`), integrating the origin out therefore replaces that
factor by its tail integral from the root height `h`:

  `∫_h^∞ g T dT = 1 / (c₁ (1 + c₂) ((1 - c₂) + (1 + c₂) e^{c₁ h}))`,

from the antiderivative `-1 / (c₁ b (a + b e^{c₁ T}))`, `a = 1 - c₂`, `b = 1 + c₂`, since
`e^{c₁ T / 2} B(T) = a + b e^{c₁ T}`. At `ψ = 0` it is proportional to
`1 / (λ ρ e^{r h} + r - λ ρ)`, Gernhard's integrated origin factor. It is the
origin factor of the fossilized birth-death laws without a root age (`Forward/FBDTaxaDensity`,
`Forward/FBDGivenAges`).

| Object | Meaning |
|---|---|
| `bdsGTail h` | `∫_h^∞ g`, the origin factor integrated over origins above `h` |

| Theorem | Statement |
|---|---|
| `bdsB_mul_exp` | `e^{c₁ T / 2} B(T) = (1 - c₂) + (1 + c₂) e^{c₁ T}` |
| `hasDerivAt_bdsGTail` | `-bdsGTail` is an antiderivative of `g` |
| `tendsto_bdsGTail` | `bdsGTail h → 0` as `h → ∞` |
| `integral_bdsG_Ioi` | **`∫_h^∞ g = bdsGTail h`** for `h ≥ 0` |
| `integrableOn_bdsG_Ioi` | `g` is integrable on `(h, ∞)` |
| `lintegral_bdsG_Ioi` | the same as a lower Lebesgue integral of `ofReal g` |
-/

open Real MeasureTheory Set Filter Topology

namespace PhyloLean

variable (lam mu psi rho : ℝ)

/-- **The origin factor integrated over the origins above `h`**:
`1 / (c₁ (1 + c₂) ((1 - c₂) + (1 + c₂) e^{c₁ h}))`. -/
noncomputable def bdsGTail (h : ℝ) : ℝ :=
  1 / (bdsC1 lam mu psi * (1 + bdsC2 lam mu psi rho) *
    ((1 - bdsC2 lam mu psi rho) + (1 + bdsC2 lam mu psi rho) * exp (bdsC1 lam mu psi * h)))

variable {lam mu psi rho}

theorem bdsB_mul_exp (t : ℝ) :
    exp (bdsC1 lam mu psi * t / 2) * bdsB lam mu psi rho t
      = (1 - bdsC2 lam mu psi rho) + (1 + bdsC2 lam mu psi rho) * exp (bdsC1 lam mu psi * t) := by
  unfold bdsB
  have h1 : exp (bdsC1 lam mu psi * t / 2) * exp (-(bdsC1 lam mu psi * t / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : exp (bdsC1 lam mu psi * t / 2) * exp (bdsC1 lam mu psi * t / 2)
      = exp (bdsC1 lam mu psi * t) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination (1 - bdsC2 lam mu psi rho) * h1 + (1 + bdsC2 lam mu psi rho) * h2

/-- The denominator `a + b e^{c₁ t}` is positive at every height. -/
theorem bdsGTail_den_pos (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {t : ℝ}
    (ht : 0 ≤ t) :
    0 < (1 - bdsC2 lam mu psi rho) + (1 + bdsC2 lam mu psi rho) * exp (bdsC1 lam mu psi * t) := by
  rw [← bdsB_mul_exp]
  exact mul_pos (Real.exp_pos _) (bdsB_pos hc1 hc2 ht)

theorem bdsGTail_pos (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {h : ℝ}
    (hh : 0 ≤ h) : 0 < bdsGTail lam mu psi rho h := by
  have := bdsGTail_den_pos hc1 hc2 hh
  have : 0 < 1 + bdsC2 lam mu psi rho := by linarith
  unfold bdsGTail
  positivity

/-- **`-bdsGTail` is an antiderivative of `g = 1 / B²`** at every height. -/
theorem hasDerivAt_bdsGTail (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t => -bdsGTail lam mu psi rho t) (bdsG lam mu psi rho t) t := by
  set c := bdsC1 lam mu psi
  set d := bdsC2 lam mu psi rho
  have hb : 0 < 1 + d := by linarith
  have hD := bdsGTail_den_pos hc1 hc2 ht
  have hB := bdsB_pos hc1 hc2 ht
  have hE := bdsB_mul_exp (lam := lam) (mu := mu) (psi := psi) (rho := rho) t
  have hden : HasDerivAt (fun t => c * (1 + d) * ((1 - d) + (1 + d) * exp (c * t)))
      (c * (1 + d) * ((1 + d) * (exp (c * t) * c))) t :=
    (((hasDerivAt_exp_mul c t).const_mul (1 + d)).const_add (1 - d)).const_mul (c * (1 + d))
  have hne : c * (1 + d) * ((1 - d) + (1 + d) * exp (c * t)) ≠ 0 := by positivity
  have := (hden.inv hne).neg
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · -- `e^{c t} / (a + b e^{c t})² = 1 / B²`, from `e^{c t / 2} B = a + b e^{c t}`
    have hsq : exp (c * t) = exp (c * t / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    unfold bdsG
    rw [← hE, hsq]
    field_simp
    simp only [c]
    ring_nf
  · simp [bdsGTail, c, d, one_div]

theorem tendsto_bdsGTail (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) :
    Tendsto (bdsGTail lam mu psi rho) atTop (𝓝 0) := by
  set c := bdsC1 lam mu psi
  set d := bdsC2 lam mu psi rho
  have hb : 0 < 1 + d := by linarith
  have h1 : Tendsto (fun t => exp (c * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc1)
  have h2 : Tendsto (fun t => c * (1 + d) * ((1 - d) + (1 + d) * exp (c * t))) atTop atTop :=
    (tendsto_atTop_add_const_left _ _ (h1.const_mul_atTop hb)).const_mul_atTop (by positivity)
  exact h2.inv_tendsto_atTop.congr fun t => by simp [bdsGTail, c, d, one_div]

/-- **The origin integrated out**: `∫_h^∞ g = bdsGTail h` for `h ≥ 0`. -/
theorem integral_bdsG_Ioi (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {h : ℝ}
    (hh : 0 ≤ h) : ∫ t in Ioi h, bdsG lam mu psi rho t = bdsGTail lam mu psi rho h := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _ ht => hasDerivAt_bdsGTail hc1 hc2 (hh.trans (mem_Ici.1 ht)))
    (fun _ ht => (bdsG_pos hc1 hc2 (hh.trans (mem_Ioi.1 ht).le)).le)
    ((tendsto_bdsGTail hc1 hc2).neg)]
  simp

theorem integrableOn_bdsG_Ioi (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho)
    {h : ℝ} (hh : 0 ≤ h) : IntegrableOn (bdsG lam mu psi rho) (Ioi h) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _ ht => hasDerivAt_bdsGTail hc1 hc2 (hh.trans (mem_Ici.1 ht)))
    (fun _ ht => (bdsG_pos hc1 hc2 (hh.trans (mem_Ioi.1 ht).le)).le)
    ((tendsto_bdsGTail hc1 hc2).neg)

theorem lintegral_bdsG_Ioi (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {h : ℝ}
    (hh : 0 ≤ h) :
    ∫⁻ t in Ioi h, ENNReal.ofReal (bdsG lam mu psi rho t)
      = ENNReal.ofReal (bdsGTail lam mu psi rho h) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_bdsG_Ioi hc1 hc2 hh)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
      (bdsG_pos hc1 hc2 (hh.trans (mem_Ioi.1 ht).le)).le)),
    integral_bdsG_Ioi hc1 hc2 hh]

end PhyloLean
