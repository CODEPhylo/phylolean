import PhyloLean.Cites
import PhyloLean.BirthDeath.Forward.Process
import PhyloLean.BirthDeath.SamplingFunctions
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# The probability of no sampled descendant

The probability `p h` that the process started from one lineage at height `h` leaves no sampled
tip satisfies, by the first step (`bdsStep_bdsLaw`),

  `p h = (1 - ρ) e^{-r h} + ∫₀ʰ e^{-r (h - y)} (λ p(y)² + μ) dy`,

since a birth leaves no sampled tip exactly when neither daughter does. Stadler's closed form
`bdsP0` satisfies the same equation, by its differential equation `p₀' = μ - r p₀ + λ p₀²` and
`p₀ 0 = 1 - ρ`. The equation has one bounded solution (an iteration in the style of Gronwall),
so **`p = bdsP0`**: the closed form is the probability of the forward process.

| Object | Meaning |
|---|---|
| `Planar.noSample` | the outcomes with no tip |
| `bdsExt hp h` | the probability that a lineage at height `h` has no sampled descendant |

| Theorem | Statement |
|---|---|
| `bdsExt_eq` | the integral equation of the first step |
| `bdsP0_eq_integral` | the closed form satisfies it |
| `eq_zero_of_abs_le_integral` | a bounded `d` with `|d h| ≤ K ∫₀ʰ |d|` is zero |
| `eq_bdsP0_of_eq_integral` | a measurable solution with values in `[0, 1]` of the equation is `bdsP0` |
| `bdsExt_eq_bdsP0` | **the probability of no sampled descendant is `bdsP0`** |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace Planar

/-- The outcomes with no tip. -/
def noSample : Set Planar := {a | a.count = 0}

theorem measurableSet_noSample : MeasurableSet noSample :=
  measurable_fst (Set.to_countable {k : ℕ | k = 0}).measurableSet

theorem join_preimage_noSample (y : ℝ) :
    (fun z : Planar × Planar => join y z.1 z.2) ⁻¹' noSample = noSample ×ˢ noSample := by
  ext z; simp [noSample, count_join]

theorem empty_mem_noSample : empty ∈ noSample := rfl

theorem tip_notMem_noSample (y : ℝ) : tip y ∉ noSample := by simp [noSample]

end Planar

variable {lam mu psi rho : ℝ} (hp : BdsParams lam mu psi rho)

/-- The probability that a lineage at height `h` has no sampled descendant, in `ℝ≥0∞`. -/
noncomputable def bdsExtE (h : ℝ) : ℝ≥0∞ := bdsLaw hp h Planar.noSample

/-- The first step for no sampled descendant. -/
theorem bdsExtE_eq (h : ℝ) :
    bdsExtE hp h = ∫⁻ u, (if u < h then
        ENNReal.ofReal (lam / bdsRate lam mu psi) * bdsExtE hp (h - u) ^ 2 +
          ENNReal.ofReal (mu / bdsRate lam mu psi)
      else ENNReal.ofReal (1 - rho)) ∂expMeasure (bdsRate lam mu psi) := by
  unfold bdsExtE
  conv_lhs => rw [← bdsStep_bdsLaw hp]
  rw [bdsStep_apply _ h Planar.measurableSet_noSample]
  refine lintegral_congr fun u => ?_
  split_ifs
  · rw [bdsEvent_apply, bdsBirth_apply _ _ Planar.measurableSet_noSample,
      Planar.join_preimage_noSample, Measure.prod_prod,
      Measure.dirac_apply_of_mem Planar.empty_mem_noSample,
      Measure.dirac_apply' _ Planar.measurableSet_noSample,
      indicator_of_notMem (Planar.tip_notMem_noSample _)]
    ring
  · simp [bdsPresent, Measure.dirac_apply' _ Planar.measurableSet_noSample,
      Planar.tip_notMem_noSample, Planar.empty_mem_noSample]

/-! ### The first step in real numbers -/

theorem expMeasure_Ici {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h) :
    expMeasure r (Ici h) = ENNReal.ofReal (exp (-(r * h))) := by
  have := isProbabilityMeasure_expMeasure hr
  have hIio : expMeasure r (Iio h) = ENNReal.ofReal (1 - exp (-(r * h))) := by
    rw [show expMeasure r = volume.withDensity (exponentialPDF r) from rfl,
      withDensity_apply _ measurableSet_Iio, setLIntegral_congr Iio_ae_eq_Iic,
      lintegral_exponentialPDF_eq_antiDeriv hr, ite_eq_left_iff.2 fun h' => absurd hh h']
  have he : exp (-(r * h)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, hIio, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by linarith), sub_sub_cancel]

theorem expMeasure_Iio_pos {R T : ℝ} (hR : 0 < R) (hT : 0 < T) : 0 < expMeasure R (Iio T) := by
  have := isProbabilityMeasure_expMeasure hR
  rw [← compl_Ici, prob_compl_eq_one_sub measurableSet_Ici, expMeasure_Ici hR hT.le,
    tsub_pos_iff_lt, ENNReal.ofReal_lt_one]
  exact Real.exp_lt_one_iff.2 (by nlinarith)

/-- **The first step in real numbers**: for a non-negative bounded `f`,
`∫ (if u < h then f (h - u) else C) dν = C e^{-r h} + ∫₀ʰ r e^{-r (h - y)} f y dy`. -/
theorem lintegral_firstStep {r h M C : ℝ} (hr : 0 < r) (hh : 0 ≤ h) {f : ℝ → ℝ}
    (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) (hfM : ∀ y ∈ Icc 0 h, f y ≤ M) (hC : 0 ≤ C) :
    ∫⁻ u, (if u < h then ENNReal.ofReal (f (h - u)) else ENNReal.ofReal C) ∂expMeasure r
      = ENNReal.ofReal (C * exp (-(r * h)) +
          ∫ y in (0 : ℝ)..h, r * exp (-(r * (h - y))) * f y) := by
  have hfm : Measurable fun u => ENNReal.ofReal (f (h - u)) :=
    (hf.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have hsplit : ∀ u, (if u < h then ENNReal.ofReal (f (h - u)) else ENNReal.ofReal C)
      = (Iio h).indicator (fun u => ENNReal.ofReal (f (h - u))) u
        + (Ici h).indicator (fun _ => ENNReal.ofReal C) u := by
    intro u
    by_cases hu : u < h
    · simp [hu]
    · simp [hu, indicator_of_mem (show u ∈ Ici h from not_lt.1 hu)]
  simp_rw [hsplit]
  rw [lintegral_add_left (hfm.indicator measurableSet_Iio),
    lintegral_indicator_const measurableSet_Ici, expMeasure_Ici hr hh]
  -- the part before the present
  have hg : Measurable fun u => r * exp (-(r * u)) * f (h - u) := by fun_prop
  have hint : IntegrableOn (fun u => r * exp (-(r * u)) * f (h - u)) (Ioc 0 h) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top hg.aestronglyMeasurable (r * M) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
    have hu' : h - u ∈ Icc 0 h := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have he : exp (-(r * u)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hu.1])
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hf0 (h - u); positivity)]
    calc r * exp (-(r * u)) * f (h - u) ≤ r * 1 * M := by
          gcongr
          · exact hf0 _
          · exact hfM _ hu'
      _ = r * M := by ring
  have hpart : ∫⁻ u, (Iio h).indicator (fun u => ENNReal.ofReal (f (h - u))) u ∂expMeasure r
      = ENNReal.ofReal (∫ u in (0 : ℝ)..h, r * exp (-(r * u)) * f (h - u)) := by
    have hpdf : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
    rw [show expMeasure r = volume.withDensity (exponentialPDF r) from rfl,
      lintegral_withDensity_eq_lintegral_mul _ hpdf (hfm.indicator measurableSet_Iio),
      intervalIntegral.integral_of_le hh,
      ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc
        fun u hu => by have := hf0 (h - u); have := hu.1; positivity),
      ← setLIntegral_congr Ico_ae_eq_Ioc, ← lintegral_indicator measurableSet_Ico]
    refine lintegral_congr fun u => ?_
    simp only [Pi.mul_apply]
    by_cases hu : u ∈ Ico 0 h
    · rw [indicator_of_mem hu, indicator_of_mem (mem_Iio.2 hu.2), exponentialPDF_of_nonneg hu.1,
        ← ENNReal.ofReal_mul (by have := hu.1; positivity)]
    · rw [indicator_of_notMem hu]
      by_cases h0 : 0 ≤ u
      · rw [indicator_of_notMem (fun h' => hu ⟨h0, h'⟩), mul_zero]
      · rw [exponentialPDF_of_neg (not_le.1 h0), zero_mul]
  have hsub : ∫ u in (0 : ℝ)..h, r * exp (-(r * u)) * f (h - u)
      = ∫ y in (0 : ℝ)..h, r * exp (-(r * (h - y))) * f y := by
    have := intervalIntegral.integral_comp_sub_left
      (fun y => r * exp (-(r * (h - y))) * f y) (a := 0) (b := h) h
    simp only [sub_sub_cancel, sub_self, sub_zero] at this
    exact this
  have hI0 : 0 ≤ ∫ y in (0 : ℝ)..h, r * exp (-(r * (h - y))) * f y :=
    intervalIntegral.integral_nonneg hh fun y _ => by have := hf0 y; positivity
  rw [hpart, hsub, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add hI0 (by positivity), add_comm]

/-! ### The equation for the process -/

/-- **The probability that a lineage at height `h` has no sampled descendant.** -/
noncomputable def bdsExt (h : ℝ) : ℝ := (bdsExtE hp h).toReal

theorem bdsExtE_le_one (h : ℝ) : bdsExtE hp h ≤ 1 := prob_le_one

theorem ofReal_bdsExt (h : ℝ) : ENNReal.ofReal (bdsExt hp h) = bdsExtE hp h :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsExtE_le_one hp h))

theorem bdsExt_nonneg (h : ℝ) : 0 ≤ bdsExt hp h := ENNReal.toReal_nonneg

theorem bdsExt_le_one (h : ℝ) : bdsExt hp h ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact bdsExtE_le_one hp h)

theorem measurable_bdsExt : Measurable (bdsExt hp) :=
  ((bdsLaw hp).measurable_coe Planar.measurableSet_noSample).ennreal_toReal

/-- The integrand of the equation: `λ/r p² + μ/r`. -/
noncomputable def extRhs (lam mu psi : ℝ) (p : ℝ) : ℝ :=
  lam / bdsRate lam mu psi * p ^ 2 + mu / bdsRate lam mu psi

include hp in
theorem extRhs_nonneg {p : ℝ} : 0 ≤ extRhs lam mu psi p := by
  have := hp.rate_pos; have := hp.lam_nonneg; have := hp.mu_nonneg
  unfold extRhs; positivity

/-- **The first-step equation for no sampled descendant.** -/
theorem bdsExt_eq {h : ℝ} (hh : 0 ≤ h) :
    bdsExt hp h = (1 - rho) * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        extRhs lam mu psi (bdsExt hp y) := by
  have hr := hp.rate_pos
  have h1 : 0 ≤ 1 - rho := by linarith [hp.rho_le_one]
  have e := bdsExtE_eq hp h
  have hpt : ∀ u, (if u < h then ENNReal.ofReal (lam / bdsRate lam mu psi) * bdsExtE hp (h - u) ^ 2 +
        ENNReal.ofReal (mu / bdsRate lam mu psi) else ENNReal.ofReal (1 - rho))
      = (if u < h then ENNReal.ofReal (extRhs lam mu psi (bdsExt hp (h - u)))
          else ENNReal.ofReal (1 - rho)) := by
    intro u
    split_ifs
    · rw [extRhs, ENNReal.ofReal_add (by have := hp.lam_nonneg; positivity)
          (div_nonneg hp.mu_nonneg hr.le), ENNReal.ofReal_mul (div_nonneg hp.lam_nonneg hr.le),
        ENNReal.ofReal_pow (bdsExt_nonneg hp _), ofReal_bdsExt]
    · rfl
  simp_rw [hpt] at e
  rw [lintegral_firstStep (M := extRhs lam mu psi 1) hr hh
    (by unfold extRhs; exact ((measurable_bdsExt hp).pow_const 2).const_mul _ |>.add_const _)
    (fun y => extRhs_nonneg hp) (fun y _ => by
      unfold extRhs
      gcongr <;> first
        | exact div_nonneg hp.lam_nonneg hr.le
        | exact bdsExt_le_one hp y
        | exact bdsExt_nonneg hp y) h1] at e
  rw [bdsExt, e, ENNReal.toReal_ofReal (add_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hh fun y _ => by
      have := extRhs_nonneg hp (p := bdsExt hp y); positivity))]

/-! ### The closed form satisfies the same equation -/

include hp in
theorem continuousOn_bdsP0 (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) : ContinuousOn (bdsP0 lam mu psi rho) (Ici 0) :=
  fun _ hy => (hasDerivAt_bdsP0 (mul_nonneg hl.le hp.psi_nonneg) hl.ne'
    (bdsB_pos hc1 hc2 hy).ne').continuousAt.continuousWithinAt

omit hp in
theorem measurable_bdsP0 : Measurable (bdsP0 lam mu psi rho) := by
  unfold bdsP0 bdsB' bdsB; fun_prop

include hp in
/-- **Stadler's `p₀` satisfies the first-step equation**, by its differential equation. -/
theorem bdsP0_eq_integral (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {h : ℝ} (hh : 0 ≤ h) :
    bdsP0 lam mu psi rho h = (1 - rho) * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        extRhs lam mu psi (bdsP0 lam mu psi rho y) := by
  set r := bdsRate lam mu psi with hr_def
  set P := bdsP0 lam mu psi rho
  have hlp : 0 ≤ lam * psi := mul_nonneg hl.le hp.psi_nonneg
  have hd : ∀ y ∈ uIcc 0 h, HasDerivAt P (mu - r * P y + lam * P y ^ 2) y := fun y hy =>
    hasDerivAt_bdsP0 hlp hl.ne' (bdsB_pos hc1 hc2 (by rw [uIcc_of_le hh] at hy; exact hy.1)).ne'
  have hF : ∀ y ∈ uIcc 0 h, HasDerivAt (fun y => exp (-(r * (h - y))) * P y)
      (r * exp (-(r * (h - y))) * extRhs lam mu psi (P y)) y := by
    intro y hy
    have he : HasDerivAt (fun y => exp (-(r * (h - y)))) (exp (-(r * (h - y))) * r) y := by
      have := ((((hasDerivAt_id y).const_sub h).const_mul r).neg).exp
      simpa using this
    convert he.mul (hd y hy) using 1
    have hr0 : r ≠ 0 := hp.rate_pos.ne'
    unfold extRhs
    rw [← hr_def]
    field_simp
    ring
  have hcont : ContinuousOn P (uIcc 0 h) := (continuousOn_bdsP0 hp hl hc1 hc2).mono fun y hy => by
    rw [uIcc_of_le hh] at hy; exact hy.1
  have hint : IntervalIntegrable (fun y => r * exp (-(r * (h - y))) * extRhs lam mu psi (P y))
      volume 0 h := by
    refine ContinuousOn.intervalIntegrable ?_
    unfold extRhs
    exact (continuousOn_const.mul (by fun_prop)).mul
      ((continuousOn_const.mul (hcont.pow 2)).add continuousOn_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint,
    show P 0 = 1 - rho from bdsP0_zero hl.ne' hc1.ne']
  simp only [sub_self, mul_zero, neg_zero, exp_zero, one_mul, sub_zero]
  ring

/-! ### Uniqueness -/

omit hp in
theorem intervalIntegrable_of_bound {d : ℝ → ℝ} (hd : Measurable d) {C h : ℝ} (hh : 0 ≤ h)
    (hC : ∀ y ∈ Icc 0 h, |d y| ≤ C) : IntervalIntegrable d volume 0 h := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
  exact IntegrableOn.of_bound measure_Ioc_lt_top hd.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => hC y (Ioc_subset_Icc_self hy))

omit hp in
/-- **A Gronwall-type uniqueness**: a bounded integrable `d` with `|d h| ≤ K ∫₀ʰ |d|` on
`[0, H]` is zero there. -/
theorem eq_zero_of_abs_le_integral {d : ℝ → ℝ} {H K C : ℝ}
    (hd : ∀ h ∈ Icc 0 H, IntervalIntegrable d volume 0 h) (hK : 0 ≤ K)
    (hC : ∀ y ∈ Icc 0 H, |d y| ≤ C)
    (hle : ∀ h ∈ Icc 0 H, |d h| ≤ K * ∫ y in (0 : ℝ)..h, |d y|) :
    ∀ h ∈ Icc 0 H, d h = 0 := by
  have hn : ∀ n : ℕ, ∀ h ∈ Icc 0 H, |d h| ≤ C * (K * h) ^ n / n.factorial := by
    intro n
    induction n with
    | zero => intro h hh; simpa using hC h hh
    | succ n ih =>
      intro h hh
      have hsub : ∀ y ∈ Icc 0 h, y ∈ Icc 0 H := fun y hy => ⟨hy.1, hy.2.trans hh.2⟩
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC h hh)
      refine (hle h hh).trans ?_
      have hmono : ∫ y in (0 : ℝ)..h, |d y| ≤ ∫ y in (0 : ℝ)..h, C * (K * y) ^ n / n.factorial :=
        intervalIntegral.integral_mono_on hh.1
          (hd h hh).abs
          (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop)
          fun y hy => ih y (hsub y hy)
      have hcalc : ∫ y in (0 : ℝ)..h, C * (K * y) ^ n / n.factorial
          = C * K ^ n * h ^ (n + 1) / (n + 1) / n.factorial := by
        simp_rw [mul_pow, div_eq_mul_inv]
        rw [intervalIntegral.integral_mul_const, show (fun y => C * (K ^ n * y ^ n))
          = fun y => C * K ^ n * y ^ n by funext y; ring, intervalIntegral.integral_const_mul,
          integral_pow]
        ring
      calc K * ∫ y in (0 : ℝ)..h, |d y| ≤ K * (C * K ^ n * h ^ (n + 1) / (n + 1) / n.factorial) := by
            rw [← hcalc]; exact mul_le_mul_of_nonneg_left hmono hK
        _ = C * (K * h) ^ (n + 1) / (n + 1).factorial := by
            push_cast [Nat.factorial_succ]
            field_simp
            ring
  intro h hh
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC h hh)
  have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop (K * h)).const_mul C
  rw [mul_zero] at ht
  have : |d h| ≤ 0 := ge_of_tendsto' ht fun n => by rw [← mul_div_assoc]; exact hn n h hh
  exact abs_nonpos_iff.1 this

/-! ### The closed form is the probability of the process -/

omit hp in
theorem measurable_extRhs_comp {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun y => extRhs lam mu psi (f y) := by
  unfold extRhs; exact ((hf.pow_const 2).const_mul _).add_const _

omit hp in
theorem measurable_kernel_mul {r h : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun y => r * exp (-(r * (h - y))) * f y :=
  (measurable_const.mul (by fun_prop : Measurable fun y => exp (-(r * (h - y))))).mul hf

include hp in
/-- **Uniqueness for the first-step equation of `p₀`**: a measurable `p` with values in `[0, 1]`
that satisfies `p h = (1 - ρ) e^{-r h} + ∫₀ʰ r e^{-r (h - y)} (λ/r p(y)² + μ/r) dy` for `h ≥ 0` is
Stadler's `p₀`. -/
theorem eq_bdsP0_of_eq_integral (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {p : ℝ → ℝ} (hpm : Measurable p) (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∀ y, p y ≤ 1)
    (hpeq : ∀ h, 0 ≤ h → p h = (1 - rho) * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        extRhs lam mu psi (p y))
    {H : ℝ} (hH : 0 ≤ H) : p H = bdsP0 lam mu psi rho H := by
  set r := bdsRate lam mu psi with hr_def
  have hr := hp.rate_pos
  set P := bdsP0 lam mu psi rho
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_bdsP0 hp hl hc1 hc2).mono (fun y (hy : y ∈ Icc 0 H) => hy.1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hH⟩)
  set d := fun y => p y - P y
  have hdm : Measurable d := hpm.sub measurable_bdsP0
  have hdC : ∀ y ∈ Icc 0 H, |d y| ≤ 1 + M := fun y hy => by
    have h1 := hp0 y; have h2 := hp1 y
    have h3 := hM y hy; rw [Real.norm_eq_abs] at h3
    calc |d y| ≤ |p y| + |P y| := abs_sub _ _
      _ ≤ 1 + M := by rw [abs_of_nonneg h1]; linarith
  have key : ∀ h ∈ Icc 0 H, |d h| ≤ lam * (1 + M) * ∫ y in (0 : ℝ)..h, |d y| := by
    intro h hh
    have hsub : ∀ y ∈ Icc 0 h, y ∈ Icc 0 H := fun y hy => ⟨hy.1, hy.2.trans hh.2⟩
    have hPc : ContinuousOn P (Icc 0 h) :=
      (continuousOn_bdsP0 hp hl hc1 hc2).mono fun y hy => hy.1
    have hi1 : IntervalIntegrable (fun y => r * exp (-(r * (h - y))) * extRhs lam mu psi (p y))
        volume 0 h := by
      refine intervalIntegrable_of_bound (C := r * extRhs lam mu psi 1)
        (measurable_kernel_mul (measurable_extRhs_comp hpm)) hh.1 fun y hy => ?_
      have he : exp (-(r * (h - y))) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hy.2])
      have h0 := extRhs_nonneg hp (p := p y)
      have hle : extRhs lam mu psi (p y) ≤ extRhs lam mu psi 1 := by
        unfold extRhs
        gcongr <;> first
          | exact hp1 y
          | exact hp0 y
      rw [abs_of_nonneg (by positivity)]
      calc r * exp (-(r * (h - y))) * extRhs lam mu psi (p y) ≤ r * 1 * extRhs lam mu psi 1 := by
            gcongr
        _ = _ := by ring
    have hi2 : IntervalIntegrable (fun y => r * exp (-(r * (h - y))) * extRhs lam mu psi (P y))
        volume 0 h := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hh.1]
      unfold extRhs
      exact (continuousOn_const.mul (by fun_prop)).mul
        ((continuousOn_const.mul (hPc.pow 2)).add continuousOn_const)
    have hdh : d h = ∫ y in (0 : ℝ)..h, lam * exp (-(r * (h - y))) * (p y + P y) * d y := by
      show p h - bdsP0 lam mu psi rho h = _
      rw [hpeq h hh.1, bdsP0_eq_integral hp hl hc1 hc2 hh.1, ← hr_def, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [extRhs, ← hr_def, d]
      have hr0 : r ≠ 0 := hr.ne'
      field_simp
      ring
    have hpt : ∀ y ∈ Icc 0 h, |lam * exp (-(r * (h - y))) * (p y + P y) * d y|
        ≤ lam * (1 + M) * |d y| := by
      intro y hy
      have he : exp (-(r * (h - y))) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hy.2])
      have hpP : |p y + P y| ≤ 1 + M := by
        have h3 := hM y (hsub y hy); rw [Real.norm_eq_abs] at h3
        calc |p y + P y| ≤ |p y| + |P y| := abs_add_le _ _
          _ ≤ 1 + M := by
            rw [abs_of_nonneg (hp0 y)]; linarith [hp1 y]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hl, abs_of_pos (exp_pos _)]
      calc lam * exp (-(r * (h - y))) * |p y + P y| * |d y| ≤ lam * 1 * (1 + M) * |d y| := by
            gcongr
        _ = _ := by ring
    rw [hdh]
    refine (intervalIntegral.abs_integral_le_integral_abs hh.1).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hh.1 ?_ ?_ hpt
    · refine (intervalIntegrable_of_bound (C := lam * (1 + M) * (1 + M))
        (((measurable_const.mul (by fun_prop : Measurable fun y => exp (-(r * (h - y))))).mul
          (hpm.add measurable_bdsP0)).mul hdm) hh.1 fun y hy => ?_).abs
      exact (hpt y hy).trans (mul_le_mul_of_nonneg_left (hdC y (hsub y hy))
        (by have := hl.le; positivity))
    · exact (intervalIntegrable_of_bound hdm.abs hh.1 fun y hy => by
        rw [abs_abs]; exact hdC y (hsub y hy)).const_mul _
  have := eq_zero_of_abs_le_integral (fun h hh => intervalIntegrable_of_bound hdm hh.1
    fun y hy => hdC y ⟨hy.1, hy.2.trans hh.2⟩) (by have := hl.le; positivity) hdC key H ⟨hH, le_rfl⟩
  exact sub_eq_zero.1 this

/-- **The probability that a lineage at height `h` has no sampled descendant is Stadler's
`p₀ h`.** -/
@[cites kendall1948 stadler2010
  "the probability of no sampled descendant, `p₀`"
  "Kendall for the birth–death process, Stadler with sampling through time"]
theorem bdsExt_eq_bdsP0 (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {H : ℝ} (hH : 0 ≤ H) :
    bdsExt hp H = bdsP0 lam mu psi rho H :=
  eq_bdsP0_of_eq_integral hp hl hc1 hc2 (measurable_bdsExt hp) (bdsExt_nonneg hp) (bdsExt_le_one hp)
    (fun _ hh => bdsExt_eq hp hh) hH

end PhyloLean
