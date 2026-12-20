import PhyloLean.BirthDeath.Forward.SampleCountSA

/-!
# The number of extant samples, with removal probability `r`

Let `M` be the number of samples at the present left by a lineage at height `h` of the
birth-death-sampling process with removal probability `r` (`ProcessSA`), and `G(y, h) = E[y^M]`.
Sampling through time leaves `M` unchanged, except that a sampling with removal ends the lineage,
like a death. So `y^M` is multiplicative at a birth, `1` at a death or a sampling with removal, and
unchanged at a sampling without removal, and `G` has the first-step equation

  `G(h) = (1 - ρ + ρ y) e^{-R h} + ∫₀ʰ e^{-R (h - s)} (λ G² + ψ (1 - r) G + μ + r ψ) ds`,

`R = λ + μ + ψ`: the equation of `p₀` for a birth-death process with rates `λ` and `μ' = μ + r ψ`,
no sampling through time, and sampling probability `ρ (1 - y)`. Its solution, by the uniqueness of
bounded solutions (`eq_of_eq_integral_riccati`), is

  **`G(y, h) = 1 - ρ (1 - y) e^{δ h} / (1 + λ ρ (1 - y) φ(h))`**, `δ = λ - μ'`,
  `φ(h) = ∫₀ʰ e^{δ s} ds`

(`bdsrExtPgf_eq_extantPgf`), for every `λ, μ, ψ ≥ 0`, `r ∈ [0, 1]`, `ρ ∈ [0, 1]` and `y ∈ [0, 1]`:
`φ` covers the critical case `δ = 0` (`φ(h) = h`) with no case split. This is the generating
function of the number of extant samples of the fossilized birth-death process, whose fossils stay
random; conditioning on it is `FossilizedBirthDeath` as proposed in #40.

| Object | Meaning |
|---|---|
| `Planar.extantCount a` | the number of tips at height `0` |
| `bdsrExtPgfE hp y h`, `bdsrExtPgf hp y h` | **`E[y^M]`** |
| `extPhi δ h` | `φ(h) = ∫₀ʰ e^{δ s} ds` |
| `extantPgf lam mu' rho y h` | `1 - ρ (1 - y) e^{δ h} / (1 + λ ρ (1 - y) φ(h))` |

| Theorem | Statement |
|---|---|
| `Planar.extantCount_join`, `Planar.extantCount_sa` | additive at a birth; unchanged at a sampled ancestor before the present |
| `bdsrExtPgfE_eq`, `bdsrExtPgf_eq` | the first-step equation |
| `hasDerivAt_extantPgf` | `G' = λ G² - (λ + μ') G + μ'` |
| `bdsrExtPgf_eq_extantPgf` | **the closed form** |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace Planar

/-- The number of tips at height `0`: the samples at the present. -/
noncomputable def extantCount (a : Planar) : ℕ :=
  ∑ i ∈ Finset.range a.count, if a.2.1 i = 0 then 1 else 0

theorem measurable_extantCount : Measurable extantCount := by
  unfold extantCount
  refine measurable_from_prod_countable_right fun n => ?_
  refine measurable_to_countable' fun k => ?_
  have : ∀ i, MeasurableSet {x : (ℕ → ℝ) × (ℕ → ℝ) | x.1 i = 0} := fun i =>
    (measurableSet_singleton 0).preimage ((measurable_pi_apply i).comp measurable_fst)
  have hm : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) =>
      ∑ i ∈ Finset.range n, (if x.1 i = 0 then 1 else 0 : ℕ) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (this i) measurable_const measurable_const
  exact hm (measurableSet_singleton k)

@[simp] theorem extantCount_empty : extantCount empty = 0 := by simp [extantCount, empty]

theorem extantCount_tip (y : ℝ) : extantCount (tip y) = if y = 0 then 1 else 0 := by
  simp only [extantCount, tip, count, Finset.sum_range_one, ite_true]

/-- **The number of extant samples is additive at a birth.** -/
theorem extantCount_join (y : ℝ) (a b : Planar) :
    extantCount (join y a b) = extantCount a + extantCount b := by
  unfold join
  by_cases ha : a.1 = 0
  · simp [ha, extantCount]
  by_cases hb : b.1 = 0
  · simp [ha, hb, extantCount]
  simp only [ha, hb, ite_false, extantCount]
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [Finset.mem_range.1 hi]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp

theorem extantCount_sa {y : ℝ} (hy : y ≠ 0) (a : Planar) : extantCount (sa y a) = extantCount a := by
  rw [sa, extantCount_join, extantCount_tip]; simp [hy]

/-- The weight `c ^ M`. -/
theorem measurable_pow_extantCount (c : ℝ≥0∞) : Measurable fun a : Planar => c ^ extantCount a :=
  (measurable_from_nat (f := fun n : ℕ => c ^ n)).comp measurable_extantCount

end Planar

variable {lam mu psi rho r : ℝ}

theorem lintegral_pow_extantCount_birth (K : Kernel ℝ Planar) [IsFiniteKernel K] (c : ℝ≥0∞)
    (y : ℝ) :
    ∫⁻ a, c ^ Planar.extantCount a ∂bdsBirth K y = (∫⁻ a, c ^ Planar.extantCount a ∂K y) ^ 2 := by
  rw [bdsBirth_eq_map, lintegral_map (Planar.measurable_pow_extantCount c)
    (Planar.measurable_join_right y)]
  simp_rw [Planar.extantCount_join, pow_add]
  rw [lintegral_prod_mul (Planar.measurable_pow_extantCount c).aemeasurable
    (Planar.measurable_pow_extantCount c).aemeasurable, sq]

theorem lintegral_pow_extantCount_sample (K : Kernel ℝ Planar) [IsFiniteKernel K] (c : ℝ≥0∞)
    {y : ℝ} (hy : y ≠ 0) :
    ∫⁻ a, c ^ Planar.extantCount a ∂bdsrSample K y = ∫⁻ a, c ^ Planar.extantCount a ∂K y := by
  rw [bdsrSample_eq_map, lintegral_map (Planar.measurable_pow_extantCount c)
    (Planar.measurable_sa_right y)]
  simp_rw [Planar.extantCount_sa hy]

variable (hp : BdsrParams lam mu psi rho r)

/-- **`E[y^M]`**, `M` the number of extant samples left by a lineage at height `h`, in `ℝ≥0∞`. -/
noncomputable def bdsrExtPgfE (y h : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal y ^ Planar.extantCount a ∂bdsrLaw hp h

/-- The first step for `E[y^M]`. -/
theorem bdsrExtPgfE_eq (y h : ℝ) :
    bdsrExtPgfE hp y h = ∫⁻ u, (if u < h then
        ENNReal.ofReal (lam / bdsRate lam mu psi) * bdsrExtPgfE hp y (h - u) ^ 2 +
          ENNReal.ofReal (mu / bdsRate lam mu psi) +
          ENNReal.ofReal (psi * r / bdsRate lam mu psi) +
          ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) * bdsrExtPgfE hp y (h - u)
      else ENNReal.ofReal rho * ENNReal.ofReal y + ENNReal.ofReal (1 - rho))
      ∂expMeasure (bdsRate lam mu psi) := by
  unfold bdsrExtPgfE
  conv_lhs => rw [← bdsrStep_bdsrLaw hp]
  rw [lintegral_bdsrStep _ h (Planar.measurable_pow_extantCount _)]
  refine lintegral_congr fun u => ?_
  split_ifs with hu
  · have hy : h - u ≠ 0 := (sub_pos.2 hu).ne'
    rw [lintegral_bdsrEvent, lintegral_pow_extantCount_birth,
      lintegral_pow_extantCount_sample _ _ hy]
    simp only [Planar.extantCount_empty, Planar.extantCount_tip, hy, ite_false, pow_zero, mul_one]
  · simp [bdsPresent, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      Planar.extantCount_tip]

/-- **`E[y^M]`**, as a real number. -/
noncomputable def bdsrExtPgf (y h : ℝ) : ℝ := (bdsrExtPgfE hp y h).toReal

theorem bdsrExtPgfE_le_one {y : ℝ} (hy1 : y ≤ 1) (h : ℝ) : bdsrExtPgfE hp y h ≤ 1 := by
  calc bdsrExtPgfE hp y h ≤ ∫⁻ _, 1 ∂bdsrLaw hp h :=
        lintegral_mono fun a => pow_le_one₀ bot_le (ENNReal.ofReal_le_one.2 hy1)
    _ = 1 := by simp

theorem ofReal_bdsrExtPgf {y : ℝ} (hy1 : y ≤ 1) (h : ℝ) :
    ENNReal.ofReal (bdsrExtPgf hp y h) = bdsrExtPgfE hp y h :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsrExtPgfE_le_one hp hy1 h))

theorem bdsrExtPgf_nonneg (y h : ℝ) : 0 ≤ bdsrExtPgf hp y h := ENNReal.toReal_nonneg

theorem bdsrExtPgf_le_one {y : ℝ} (hy1 : y ≤ 1) (h : ℝ) : bdsrExtPgf hp y h ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact bdsrExtPgfE_le_one hp hy1 h)

theorem measurable_bdsrExtPgf (y : ℝ) : Measurable (bdsrExtPgf hp y) :=
  (Measurable.lintegral_kernel (κ := bdsrLaw hp)
    (Planar.measurable_pow_extantCount _)).ennreal_toReal

/-- **The first-step equation of `E[y^M]`**, with total rate `R = λ + μ + ψ`:
`G(h) = (1 - ρ + ρ y) e^{-R h} + ∫₀ʰ e^{-R (h - s)} (λ G² + ψ (1 - r) G + μ + r ψ) ds`. -/
theorem bdsrExtPgf_eq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {h : ℝ} (hh : 0 ≤ h) :
    bdsrExtPgf hp y h = (1 - rho + rho * y) * exp (-(bdsRate lam mu psi * h)) +
      ∫ s in (0 : ℝ)..h, exp (-(bdsRate lam mu psi * (h - s))) *
        (lam * bdsrExtPgf hp y s ^ 2 + psi * (1 - r) * bdsrExtPgf hp y s + (mu + r * psi)) := by
  have hR := hp.rate_pos
  have e := bdsrExtPgfE_eq hp y h
  set R := bdsRate lam mu psi with hR_def
  have hr0 := hp.r_nonneg
  have hr1 : 0 ≤ 1 - r := sub_nonneg.2 hp.r_le_one
  have hl := div_nonneg hp.lam_nonneg hR.le
  have hm := div_nonneg hp.mu_nonneg hR.le
  have hs := div_nonneg (mul_nonneg hp.psi_nonneg hr0) hR.le
  have hs' := div_nonneg (mul_nonneg hp.psi_nonneg hr1) hR.le
  set f : ℝ → ℝ := fun x => lam / R * x ^ 2 + mu / R + psi * r / R + psi * (1 - r) / R * x
    with hf
  have h1 : 0 ≤ 1 - rho + rho * y := by
    have := hp.rho_le_one; have := hp.rho_nonneg; nlinarith
  have hpt : ∀ u, (if u < h then
        ENNReal.ofReal (lam / R) * bdsrExtPgfE hp y (h - u) ^ 2 + ENNReal.ofReal (mu / R) +
          ENNReal.ofReal (psi * r / R) +
          ENNReal.ofReal (psi * (1 - r) / R) * bdsrExtPgfE hp y (h - u)
      else ENNReal.ofReal rho * ENNReal.ofReal y + ENNReal.ofReal (1 - rho))
      = (if u < h then ENNReal.ofReal (f (bdsrExtPgf hp y (h - u)))
          else ENNReal.ofReal (1 - rho + rho * y)) := by
    intro u
    have hG := bdsrExtPgf_nonneg hp y (h - u)
    split_ifs
    · rw [← ofReal_bdsrExtPgf hp hy1, ← ENNReal.ofReal_pow hG, ← ENNReal.ofReal_mul hl,
        ← ENNReal.ofReal_mul hs',
        ← ENNReal.ofReal_add (by positivity) hm, ← ENNReal.ofReal_add (by positivity) hs,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    · rw [← ENNReal.ofReal_mul hp.rho_nonneg, ← ENNReal.ofReal_add (mul_nonneg hp.rho_nonneg hy0)
        (by linarith [hp.rho_le_one])]
      congr 1
      ring
  simp_rw [hpt] at e
  have hf0 : ∀ s, 0 ≤ f (bdsrExtPgf hp y s) := fun s => by
    have := bdsrExtPgf_nonneg hp y s; simp only [hf]; positivity
  rw [lintegral_firstStep (M := lam / R + mu / R + psi * r / R + psi * (1 - r) / R)
    hR hh (by
      simp only [hf]
      exact ((((measurable_bdsrExtPgf hp y).pow_const 2).const_mul _).add_const _).add_const _
        |>.add ((measurable_bdsrExtPgf hp y).const_mul _)) hf0
    (fun s _ => by
      simp only [hf]
      have := bdsrExtPgf_nonneg hp y s; have := bdsrExtPgf_le_one hp hy1 s
      have hsq : bdsrExtPgf hp y s ^ 2 ≤ 1 := pow_le_one₀ (by assumption) (by assumption)
      gcongr
      · calc lam / R * bdsrExtPgf hp y s ^ 2 ≤ lam / R * 1 := by gcongr
          _ = lam / R := mul_one _
      · calc psi * (1 - r) / R * bdsrExtPgf hp y s ≤ psi * (1 - r) / R * 1 := by gcongr
          _ = psi * (1 - r) / R := mul_one _) h1] at e
  rw [bdsrExtPgf, e, ENNReal.toReal_ofReal (add_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hh fun s _ => by have := hf0 s; positivity))]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [hf]
  field_simp
  ring

/-! ### The closed form -/

/-- `φ(h) = ∫₀ʰ e^{δ s} ds`: `(e^{δ h} - 1)/δ`, and `h` at `δ = 0`. -/
noncomputable def extPhi (δ h : ℝ) : ℝ := ∫ s in (0 : ℝ)..h, exp (δ * s)

theorem hasDerivAt_extPhi (δ h : ℝ) : HasDerivAt (extPhi δ) (exp (δ * h)) h := by
  have hc : Continuous fun s => exp (δ * s) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem extPhi_nonneg (δ : ℝ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ extPhi δ h :=
  intervalIntegral.integral_nonneg hh fun _ _ => (exp_pos _).le

@[simp] theorem extPhi_zero (δ : ℝ) : extPhi δ 0 = 0 := by simp [extPhi]

theorem continuous_extPhi (δ : ℝ) : Continuous (extPhi δ) :=
  continuous_iff_continuousAt.2 fun h => (hasDerivAt_extPhi δ h).continuousAt

/-- **The generating function of the number of extant samples**, closed form:
`1 - ρ (1 - y) e^{δ h} / (1 + λ ρ (1 - y) φ(h))`, `δ = λ - μ'`; `p₀` of a birth-death process with
rates `λ`, `μ'` and sampling probability `ρ (1 - y)`, in a form valid at `δ = 0`. -/
noncomputable def extantPgf (lam mu' rho y h : ℝ) : ℝ :=
  1 - rho * (1 - y) * exp ((lam - mu') * h) / (1 + lam * rho * (1 - y) * extPhi (lam - mu') h)

theorem extantPgf_zero (lam mu' rho y : ℝ) : extantPgf lam mu' rho y 0 = 1 - rho + rho * y := by
  simp [extantPgf]; ring

theorem measurable_extantPgf (lam mu' rho y : ℝ) : Measurable (extantPgf lam mu' rho y) := by
  unfold extantPgf
  have := continuous_extPhi (lam - mu')
  fun_prop

/-- **`G' = λ G² - (λ + μ') G + μ'`**, where the denominator is positive. -/
theorem hasDerivAt_extantPgf {lam mu' rho y h : ℝ}
    (hD : 1 + lam * rho * (1 - y) * extPhi (lam - mu') h ≠ 0) :
    HasDerivAt (extantPgf lam mu' rho y)
      (lam * extantPgf lam mu' rho y h ^ 2 - (lam + mu') * extantPgf lam mu' rho y h + mu') h := by
  have hE : HasDerivAt (fun t => rho * (1 - y) * exp ((lam - mu') * t))
      (rho * (1 - y) * (exp ((lam - mu') * h) * (lam - mu'))) h := by
    have := ((hasDerivAt_id h).const_mul (lam - mu')).exp.const_mul (rho * (1 - y))
    simpa using this
  have hDd : HasDerivAt (fun t => 1 + lam * rho * (1 - y) * extPhi (lam - mu') t)
      (lam * rho * (1 - y) * exp ((lam - mu') * h)) h := by
    simpa using ((hasDerivAt_extPhi (lam - mu') h).const_mul (lam * rho * (1 - y))).const_add 1
  have hq := (hE.div hDd hD).const_sub 1
  unfold extantPgf
  convert hq using 1
  field_simp
  ring

/-- **`E[y^M]` in closed form**: `1 - ρ (1 - y) e^{δ h} / (1 + λ ρ (1 - y) φ(h))`, `δ = λ - μ - r ψ`,
for every admissible rate and `y ∈ [0, 1]`, `h ≥ 0`. -/
theorem bdsrExtPgf_eq_extantPgf {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {h : ℝ} (hh : 0 ≤ h) :
    bdsrExtPgf hp y h = extantPgf lam (mu + r * psi) rho y h := by
  have ha : 0 ≤ rho * (1 - y) := mul_nonneg hp.rho_nonneg (by linarith)
  refine eq_of_eq_integral_riccati (P := extantPgf lam (mu + r * psi) rho y)
    (R := bdsRate lam mu psi) (a := lam)
    (b := psi * (1 - r)) (c := mu + r * psi) (B := 1) hp.rate_pos.le
    (measurable_extantPgf _ _ _ _) (fun s hs => ?_) (measurable_bdsrExtPgf hp y)
    (fun s => by
      rw [abs_of_nonneg (bdsrExtPgf_nonneg hp y s)]; exact bdsrExtPgf_le_one hp hy1 s)
    (fun h hh => ?_) hh
  · have hD : 1 + lam * rho * (1 - y) * extPhi (lam - (mu + r * psi)) s ≠ 0 := by
      have := extPhi_nonneg (lam - (mu + r * psi)) hs
      have := hp.lam_nonneg
      have : 0 ≤ lam * rho * (1 - y) * extPhi (lam - (mu + r * psi)) s := by
        rw [mul_assoc lam]; positivity
      linarith
    refine (hasDerivAt_extantPgf hD).congr_deriv ?_
    unfold bdsRate
    ring
  · rw [extantPgf_zero]
    exact bdsrExtPgf_eq hp hy0 hy1 hh

end PhyloLean
