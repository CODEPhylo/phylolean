import PhyloLean.BirthDeath.Forward.ExtantSA

/-!
# The number of samples with no sample at the present, with removal probability `r`

Let `N` be the number of samples left by a lineage at height `h` of the birth-death-sampling
process with removal probability `r` (`ProcessSA`), and `G₀(z, h) = E[z^N; no sample at the
present]`. The weight `z^N 1{no extant sample}` is multiplicative over a birth
(`Planar.join_mem_noExtant`), contributes `z` at a sampling before the present, and `0` at a sample
at the present. So `G₀` has the first-step equation of `G(z, h) = E[z^N]` (`bdsrPgf_eq`) with the
initial value `1 - ρ` in place of `1 - ρ + ρ z`:

  `G₀(h) = (1 - ρ) e^{-R h} + ∫₀ʰ e^{-R (h - y)} (λ G₀² + ψ (1 - r) z G₀ + μ + r ψ z) dy`,

and by the uniqueness of bounded solutions (`eq_of_eq_integral_riccati`)

  **`G₀(z, h) = p₀(h; λ, μ + r ψ z, ψ (1 - z), ρ)`**

(`bdsrPgfNoExt_eq_bdsP0`): the thinning of `sampleCountPgf` marks every sample at the present, and a
sample through time with probability `1 - z`. With `G` it gives `E[z^N; some sample at the present]
= G - G₀`, the generating function of the numbers of samples of the fossilized birth-death process
conditioned on an extant sample, whose integral over the origin is the normaliser of
the law conditioned on the number of taxa (`FBDTaxaNorm`, #39).

| Object | Meaning |
|---|---|
| `Planar.noExtWeight c a` | `c ^ count · 1{no tip at the present}` |
| `bdsrPgfNoExtE hp z h`, `bdsrPgfNoExt hp z h` | **`E[z^N; no sample at the present]`** |

| Theorem | Statement |
|---|---|
| `Planar.noExtWeight_join`, `Planar.noExtWeight_sa` | multiplicative at a birth; `c ·` at a sampled ancestor before the present |
| `bdsrPgfNoExtE_eq`, `bdsrPgfNoExt_eq` | the first-step equation |
| `bdsrPgfNoExt_eq_bdsP0` | **`G₀(z, h) = p₀(h; λ, μ + r ψ z, ψ (1 - z), ρ)`** |
| `bdsrPgfE_eq_add_noExt` | `E[z^N] = E[z^N; some sample at the present] + G₀` |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace Planar

/-- The weight `c ^ count · 1{no tip at the present}`. -/
noncomputable def noExtWeight (c : ℝ≥0∞) (a : Planar) : ℝ≥0∞ :=
  c ^ a.count * noExtant.indicator 1 a

theorem measurable_noExtWeight (c : ℝ≥0∞) : Measurable (noExtWeight c) :=
  (measurable_pow_count c).mul (measurable_const.indicator measurableSet_noExtant)

@[simp] theorem noExtWeight_empty (c : ℝ≥0∞) : noExtWeight c empty = 1 := by
  simp [noExtWeight, empty_mem_noExtant]

theorem noExtWeight_tip (c : ℝ≥0∞) {y : ℝ} (hy : y ≠ 0) : noExtWeight c (tip y) = c := by
  simp [noExtWeight, tip_mem_noExtant.2 hy]

@[simp] theorem noExtWeight_tip_zero (c : ℝ≥0∞) : noExtWeight c (tip 0) = 0 := by
  have : tip 0 ∉ noExtant := fun h => tip_mem_noExtant.1 h rfl
  simp [noExtWeight, this]

/-- **The weight is multiplicative at a birth.** -/
theorem noExtWeight_join (c : ℝ≥0∞) (y : ℝ) (a b : Planar) :
    noExtWeight c (join y a b) = noExtWeight c a * noExtWeight c b := by
  unfold noExtWeight
  rw [count_join, pow_add]
  by_cases ha : a ∈ noExtant <;> by_cases hb : b ∈ noExtant <;>
    simp [indicator, join_mem_noExtant, ha, hb]

theorem noExtWeight_sa (c : ℝ≥0∞) {y : ℝ} (hy : y ≠ 0) (a : Planar) :
    noExtWeight c (sa y a) = c * noExtWeight c a := by
  rw [sa, noExtWeight_join, noExtWeight_tip c hy]

end Planar

variable {lam mu psi rho r : ℝ}

theorem lintegral_noExtWeight_birth (K : Kernel ℝ Planar) [IsFiniteKernel K] (c : ℝ≥0∞) (y : ℝ) :
    ∫⁻ a, Planar.noExtWeight c a ∂bdsBirth K y = (∫⁻ a, Planar.noExtWeight c a ∂K y) ^ 2 := by
  rw [bdsBirth_eq_map, lintegral_map (Planar.measurable_noExtWeight c)
    (Planar.measurable_join_right y)]
  simp_rw [Planar.noExtWeight_join]
  rw [lintegral_prod_mul (Planar.measurable_noExtWeight c).aemeasurable
    (Planar.measurable_noExtWeight c).aemeasurable, sq]

theorem lintegral_noExtWeight_sample (K : Kernel ℝ Planar) [IsFiniteKernel K] (c : ℝ≥0∞) {y : ℝ}
    (hy : y ≠ 0) :
    ∫⁻ a, Planar.noExtWeight c a ∂bdsrSample K y = c * ∫⁻ a, Planar.noExtWeight c a ∂K y := by
  rw [bdsrSample_eq_map, lintegral_map (Planar.measurable_noExtWeight c)
    (Planar.measurable_sa_right y)]
  simp_rw [Planar.noExtWeight_sa c hy]
  rw [lintegral_const_mul _ (Planar.measurable_noExtWeight c)]

variable (hp : BdsrParams lam mu psi rho r)

/-- **`E[z^N; no sample at the present]`** for a lineage at height `h`, in `ℝ≥0∞`. -/
noncomputable def bdsrPgfNoExtE (z h : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, Planar.noExtWeight (ENNReal.ofReal z) a ∂bdsrLaw hp h

/-- The first step for `G₀`. -/
theorem bdsrPgfNoExtE_eq (z h : ℝ) :
    bdsrPgfNoExtE hp z h = ∫⁻ u, (if u < h then
        ENNReal.ofReal (lam / bdsRate lam mu psi) * bdsrPgfNoExtE hp z (h - u) ^ 2 +
          ENNReal.ofReal (mu / bdsRate lam mu psi) +
          ENNReal.ofReal (psi * r / bdsRate lam mu psi) * ENNReal.ofReal z +
          ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) *
            (ENNReal.ofReal z * bdsrPgfNoExtE hp z (h - u))
      else ENNReal.ofReal (1 - rho))
      ∂expMeasure (bdsRate lam mu psi) := by
  unfold bdsrPgfNoExtE
  conv_lhs => rw [← bdsrStep_bdsrLaw hp]
  rw [lintegral_bdsrStep _ h (Planar.measurable_noExtWeight _)]
  refine lintegral_congr fun u => ?_
  split_ifs with hu
  · have hy : h - u ≠ 0 := (sub_pos.2 hu).ne'
    rw [lintegral_bdsrEvent, lintegral_noExtWeight_birth, lintegral_noExtWeight_sample _ _ hy]
    simp only [Planar.noExtWeight_empty, Planar.noExtWeight_tip _ hy, mul_one]
  · simp [bdsPresent, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]

/-- **`E[z^N; no sample at the present]`**, as a real number. -/
noncomputable def bdsrPgfNoExt (z h : ℝ) : ℝ := (bdsrPgfNoExtE hp z h).toReal

theorem bdsrPgfNoExtE_le_pgfE (z h : ℝ) : bdsrPgfNoExtE hp z h ≤ bdsrPgfE hp z h := by
  refine lintegral_mono fun a => ?_
  unfold Planar.noExtWeight
  calc ENNReal.ofReal z ^ a.count * Planar.noExtant.indicator 1 a
      ≤ ENNReal.ofReal z ^ a.count * 1 := by
        gcongr; exact indicator_le_self' (fun _ _ => zero_le_one) a |>.trans (by simp)
    _ = _ := mul_one _

theorem bdsrPgfNoExtE_le_one {z : ℝ} (hz1 : z ≤ 1) (h : ℝ) : bdsrPgfNoExtE hp z h ≤ 1 :=
  (bdsrPgfNoExtE_le_pgfE hp z h).trans (bdsrPgfE_le_one hp hz1 h)

theorem ofReal_bdsrPgfNoExt {z : ℝ} (hz1 : z ≤ 1) (h : ℝ) :
    ENNReal.ofReal (bdsrPgfNoExt hp z h) = bdsrPgfNoExtE hp z h :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsrPgfNoExtE_le_one hp hz1 h))

theorem bdsrPgfNoExt_nonneg (z h : ℝ) : 0 ≤ bdsrPgfNoExt hp z h := ENNReal.toReal_nonneg

theorem bdsrPgfNoExt_le_one {z : ℝ} (hz1 : z ≤ 1) (h : ℝ) : bdsrPgfNoExt hp z h ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact bdsrPgfNoExtE_le_one hp hz1 h)

theorem measurable_bdsrPgfNoExt (z : ℝ) : Measurable (bdsrPgfNoExt hp z) :=
  (Measurable.lintegral_kernel (κ := bdsrLaw hp)
    (Planar.measurable_noExtWeight _)).ennreal_toReal

/-- **The first-step equation of `G₀`**, with total rate `R = λ + μ + ψ`:
`G₀(h) = (1 - ρ) e^{-R h} + ∫₀ʰ e^{-R (h - y)} (λ G₀² + ψ (1 - r) z G₀ + μ + r ψ z) dy`. -/
theorem bdsrPgfNoExt_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {h : ℝ} (hh : 0 ≤ h) :
    bdsrPgfNoExt hp z h = (1 - rho) * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, exp (-(bdsRate lam mu psi * (h - y))) *
        (lam * bdsrPgfNoExt hp z y ^ 2 + psi * (1 - r) * z * bdsrPgfNoExt hp z y
          + (mu + r * psi * z)) := by
  have hR := hp.rate_pos
  have e := bdsrPgfNoExtE_eq hp z h
  set R := bdsRate lam mu psi with hR_def
  have hr0 := hp.r_nonneg
  have hr1 : 0 ≤ 1 - r := sub_nonneg.2 hp.r_le_one
  have hl := div_nonneg hp.lam_nonneg hR.le
  have hm := div_nonneg hp.mu_nonneg hR.le
  have hs := div_nonneg (mul_nonneg hp.psi_nonneg hr0) hR.le
  have hs' := div_nonneg (mul_nonneg hp.psi_nonneg hr1) hR.le
  set f : ℝ → ℝ := fun x => lam / R * x ^ 2 + mu / R + psi * r / R * z + psi * (1 - r) / R * (z * x)
    with hf
  have h1 : 0 ≤ 1 - rho := sub_nonneg.2 hp.rho_le_one
  have hpt : ∀ u, (if u < h then
        ENNReal.ofReal (lam / R) * bdsrPgfNoExtE hp z (h - u) ^ 2 + ENNReal.ofReal (mu / R) +
          ENNReal.ofReal (psi * r / R) * ENNReal.ofReal z +
          ENNReal.ofReal (psi * (1 - r) / R) * (ENNReal.ofReal z * bdsrPgfNoExtE hp z (h - u))
      else ENNReal.ofReal (1 - rho))
      = (if u < h then ENNReal.ofReal (f (bdsrPgfNoExt hp z (h - u)))
          else ENNReal.ofReal (1 - rho)) := by
    intro u
    have hG := bdsrPgfNoExt_nonneg hp z (h - u)
    split_ifs
    · rw [← ofReal_bdsrPgfNoExt hp hz1, ← ENNReal.ofReal_pow hG, ← ENNReal.ofReal_mul hl,
        ← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_mul hz0, ← ENNReal.ofReal_mul hs',
        ← ENNReal.ofReal_add (by positivity) hm, ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    · rfl
  simp_rw [hpt] at e
  have hf0 : ∀ y, 0 ≤ f (bdsrPgfNoExt hp z y) := fun y => by
    have := bdsrPgfNoExt_nonneg hp z y; simp only [hf]; positivity
  rw [lintegral_firstStep (M := lam / R + mu / R + psi * r / R * z + psi * (1 - r) / R * z)
    hR hh (by
      simp only [hf]
      exact ((((measurable_bdsrPgfNoExt hp z).pow_const 2).const_mul _).add_const _).add_const _
        |>.add ((measurable_bdsrPgfNoExt hp z).const_mul _ |>.const_mul _)) hf0
    (fun y _ => by
      simp only [hf]
      have := bdsrPgfNoExt_nonneg hp z y; have := bdsrPgfNoExt_le_one hp hz1 y
      have hsq : bdsrPgfNoExt hp z y ^ 2 ≤ 1 := pow_le_one₀ (by assumption) (by assumption)
      have hzx : z * bdsrPgfNoExt hp z y ≤ z := mul_le_of_le_one_right hz0 (by assumption)
      gcongr
      · calc lam / R * bdsrPgfNoExt hp z y ^ 2 ≤ lam / R * 1 := by gcongr
          _ = lam / R := mul_one _) h1] at e
  rw [bdsrPgfNoExt, e, ENNReal.toReal_ofReal (add_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hh fun y _ => by have := hf0 y; positivity))]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [hf]
  field_simp
  ring

/-- **`E[z^N; no sample at the present]` is `p₀` at the substituted parameters**
`(λ, μ + r ψ z, ψ (1 - z), ρ)`: the thinning of `sampleCountPgf` that marks every sample at the
present. For `λ > 0`, `ψ > 0`, `z ∈ [0, 1)` and `h ≥ 0`. -/
theorem bdsrPgfNoExt_eq_bdsP0 (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) {h : ℝ} (hh : 0 ≤ h) :
    bdsrPgfNoExt hp z h = bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) rho h := by
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  have hc1 : bdsC1 lam (mu + r * psi * z) (psi * (1 - z)) ≠ 0 := (bdsC1_pos hl hpsi').ne'
  have h0 := bdsP0_zero (mu := mu + r * psi * z) (rho := rho) hl.ne' hc1
  refine eq_of_eq_integral_riccati (P := bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) rho)
    (R := bdsRate lam mu psi) (a := lam)
    (b := psi * (1 - r) * z) (c := mu + r * psi * z) (B := 1) hp.rate_pos.le
    measurable_bdsP0 (fun y hy => ?_) (measurable_bdsrPgfNoExt hp z)
    (fun y => by
      rw [abs_of_nonneg (bdsrPgfNoExt_nonneg hp z y)]; exact bdsrPgfNoExt_le_one hp hz1.le y)
    (fun h hh => ?_) hh
  · refine (hasDerivAt_bdsP0 (mul_nonneg hl.le hpsi'.le) hl.ne'
      (bdsB_pos (bdsC1_pos hl hpsi') (bdsC2_gt hl hpsi' hp.rho_nonneg) hy).ne').congr_deriv ?_
    unfold bdsRate
    ring
  · rw [h0]
    exact bdsrPgfNoExt_eq hp hz0 hz1.le hh

/-- `E[z^N] = E[z^N; some sample at the present] + E[z^N; no sample at the present]`. -/
theorem bdsrPgfE_eq_add_noExt (z h : ℝ) :
    bdsrPgfE hp z h = ∫⁻ a in Planar.noExtantᶜ, ENNReal.ofReal z ^ a.count ∂bdsrLaw hp h
      + bdsrPgfNoExtE hp z h := by
  unfold bdsrPgfE bdsrPgfNoExtE Planar.noExtWeight
  rw [← lintegral_add_compl _ Planar.measurableSet_noExtant, add_comm]
  congr 1
  rw [← lintegral_indicator Planar.measurableSet_noExtant]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ Planar.noExtant <;> simp [ha]

end PhyloLean
