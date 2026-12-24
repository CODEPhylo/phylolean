import PhyloLean.Cites
import PhyloLean.BirthDeath.Forward.Process
import PhyloLean.BirthDeath.SamplingFunctions
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# The probability of no sampled descendant

The probability `p h` that the process started from one lineage at height `h` leaves no sampled
tip satisfies, by the first step (`bdsStep_bdsLaw`),

  `p h = (1 - ρ) e^{-r h} + ∫₀ʰ e^{-r (h - y)} (λ p(y)² + μ) dy`,

since a birth leaves no sampled tip exactly when neither daughter does. A solution of
`p₀' = μ - r p₀ + λ p₀²` with `p₀ 0 = 1 - ρ` satisfies the same equation, a Riccati equation in
integral form, which has one bounded solution (an iteration in the style of Gronwall): so `p = p₀`
(`EdgeSolution.bdsExt_eq`). This holds for any solution of the equations (`EdgeSolution`).
Stadler's closed form `bdsP0` is one when `c₁ > 0`, so **`p = bdsP0`**; Kendall's, for `ψ = 0` and
all rates, `λ = μ` included, is in `ExtantOnly`.

| Object | Meaning |
|---|---|
| `Planar.noSample` | the outcomes with no tip |
| `bdsExt hp h` | the probability that a lineage at height `h` has no sampled descendant |
| `EdgeSolution λ μ ψ ρ p₀ g` | `p₀` and `g` solve the backward equations, with their values at `0` |

| Theorem | Statement |
|---|---|
| `bdsExt_eq` | the integral equation of the first step |
| `eq_zero_of_abs_le_integral` | a bounded `d` with `|d h| ≤ K ∫₀ʰ |d|` is zero |
| `integral_riccati` | a solution of `P' = a P² + (b - R) P + c` satisfies the integral form |
| `eq_of_eq_integral_riccati` | **a bounded measurable solution of the integral form is that solution** |
| `EdgeSolution.bdsExt_eq` | **the probability of no sampled descendant is `p₀`**, for any solution |
| `edgeSolution_bds` | Stadler's closed forms are a solution, for `c₁ > 0`, `c₂ > -1` |
| `bdsP0_eq_integral` | so they satisfy the first-step equation |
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

/-! ### A Riccati equation in integral form has one bounded solution -/

/-- **A solution of a Riccati equation satisfies its integral form**: if `P' = a P² + (b - R) P + c`
on `[0, ∞)`, then `P h = P 0 e^{-R h} + ∫₀ʰ e^{-R (h - y)} (a P² + b P + c) dy`. -/
theorem integral_riccati {R a b c : ℝ} {P : ℝ → ℝ}
    (hP : ∀ y, 0 ≤ y → HasDerivAt P (a * P y ^ 2 + (b - R) * P y + c) y) {h : ℝ} (hh : 0 ≤ h) :
    P h = P 0 * exp (-(R * h)) +
      ∫ y in (0 : ℝ)..h, exp (-(R * (h - y))) * (a * P y ^ 2 + b * P y + c) := by
  have hmem : ∀ y ∈ uIcc 0 h, 0 ≤ y := fun y hy => by rw [uIcc_of_le hh] at hy; exact hy.1
  have hF : ∀ y ∈ uIcc 0 h, HasDerivAt (fun y => exp (-(R * (h - y))) * P y)
      (exp (-(R * (h - y))) * (a * P y ^ 2 + b * P y + c)) y := by
    intro y hy
    have he : HasDerivAt (fun y => exp (-(R * (h - y)))) (exp (-(R * (h - y))) * R) y := by
      have := ((((hasDerivAt_id y).const_sub h).const_mul R).neg).exp
      simpa using this
    convert he.mul (hP y (hmem y hy)) using 1
    ring
  have hcont : ContinuousOn P (uIcc 0 h) := fun y hy =>
    (hP y (hmem y hy)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun y => exp (-(R * (h - y))) * (a * P y ^ 2 + b * P y + c))
      volume 0 h := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (by fun_prop : Continuous fun y => exp (-(R * (h - y)))).continuousOn.mul
      (((continuousOn_const.mul (hcont.pow 2)).add (continuousOn_const.mul hcont)).add
        continuousOn_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [sub_self, mul_zero, neg_zero, exp_zero, one_mul, sub_zero]
  ring

/-- **Uniqueness for the integral form of a Riccati equation**: let `P` be measurable with
`P' = a P² + (b - R) P + c` on `[0, ∞)`, `R ≥ 0`. A bounded measurable `p` with
`p h = P 0 e^{-R h} + ∫₀ʰ e^{-R (h - y)} (a p² + b p + c) dy` for `h ≥ 0` is `P` on `[0, ∞)`. -/
theorem eq_of_eq_integral_riccati {R a b c B : ℝ} (hR : 0 ≤ R) {P p : ℝ → ℝ}
    (hPm : Measurable P) (hP : ∀ y, 0 ≤ y → HasDerivAt P (a * P y ^ 2 + (b - R) * P y + c) y)
    (hpm : Measurable p) (hpB : ∀ y, |p y| ≤ B)
    (hpeq : ∀ h, 0 ≤ h → p h = P 0 * exp (-(R * h)) +
      ∫ y in (0 : ℝ)..h, exp (-(R * (h - y))) * (a * p y ^ 2 + b * p y + c))
    {H : ℝ} (hH : 0 ≤ H) : p H = P H := by
  have hPc : ContinuousOn P (Icc 0 H) := fun y hy =>
    (hP y hy.1).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hPc
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hpB 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hH⟩)
  set d := fun y => p y - P y
  have hdm : Measurable d := hpm.sub hPm
  have hPM : ∀ y ∈ Icc 0 H, |P y| ≤ M := fun y hy => by
    have := hM y hy; rwa [Real.norm_eq_abs] at this
  have hdC : ∀ y ∈ Icc 0 H, |d y| ≤ B + M := fun y hy =>
    (abs_sub _ _).trans (add_le_add (hpB y) (hPM y hy))
  set K := |a| * (B + M) + |b|
  have hK : 0 ≤ K := by positivity
  have he1 : ∀ {h y : ℝ}, y ≤ h → exp (-(R * (h - y))) ≤ 1 := fun hy =>
    exp_le_one_iff.2 (by nlinarith [sub_nonneg.2 hy])
  have key : ∀ h ∈ Icc 0 H, |d h| ≤ K * ∫ y in (0 : ℝ)..h, |d y| := by
    intro h hh
    have hsub : ∀ y ∈ Icc 0 h, y ∈ Icc 0 H := fun y hy => ⟨hy.1, hy.2.trans hh.2⟩
    have hm : ∀ {q : ℝ → ℝ}, Measurable q →
        Measurable fun y => exp (-(R * (h - y))) * (a * q y ^ 2 + b * q y + c) := fun hq =>
      (by fun_prop : Measurable fun y => exp (-(R * (h - y)))).mul
        (((hq.pow_const 2).const_mul a).add (hq.const_mul b) |>.add_const c)
    have hbd : ∀ {q : ℝ → ℝ} {D : ℝ}, (∀ y ∈ Icc 0 h, |q y| ≤ D) → ∀ y ∈ Icc 0 h,
        |exp (-(R * (h - y))) * (a * q y ^ 2 + b * q y + c)| ≤ |a| * D ^ 2 + |b| * D + |c| := by
      intro q D hq y hy
      have hD := (abs_nonneg _).trans (hq y hy)
      rw [abs_mul, abs_of_pos (exp_pos _)]
      calc exp (-(R * (h - y))) * |a * q y ^ 2 + b * q y + c|
          ≤ 1 * (|a| * D ^ 2 + |b| * D + |c|) := by
            gcongr
            · exact he1 hy.2
            · calc |a * q y ^ 2 + b * q y + c| ≤ |a * q y ^ 2| + |b * q y| + |c| :=
                    abs_add_three _ _ _
                _ = |a| * |q y| ^ 2 + |b| * |q y| + |c| := by
                    rw [abs_mul, abs_mul, abs_pow]
                _ ≤ |a| * D ^ 2 + |b| * D + |c| := by
                    gcongr <;> exact hq y hy
        _ = _ := one_mul _
    have hi1 := intervalIntegrable_of_bound (hm hpm) hh.1 (hbd (fun y _ => hpB y))
    have hi2 := intervalIntegrable_of_bound (hm hPm) hh.1 (hbd (fun y hy => hPM y (hsub y hy)))
    have hdh : d h = ∫ y in (0 : ℝ)..h, exp (-(R * (h - y))) * (a * (p y + P y) + b) * d y := by
      show p h - P h = _
      rw [hpeq h hh.1, integral_riccati hP hh.1, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [d]
      ring
    have hpt : ∀ y ∈ Icc 0 h, |exp (-(R * (h - y))) * (a * (p y + P y) + b) * d y| ≤ K * |d y| := by
      intro y hy
      rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
      have hab : |a * (p y + P y) + b| ≤ K :=
        calc |a * (p y + P y) + b| ≤ |a| * (|p y| + |P y|) + |b| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul]
              gcongr
              exact abs_add_le _ _
          _ ≤ K := by
              have := hpB y; have := hPM y (hsub y hy)
              show _ ≤ |a| * (B + M) + |b|
              gcongr
      calc exp (-(R * (h - y))) * |a * (p y + P y) + b| * |d y| ≤ 1 * K * |d y| := by
            gcongr
            exact he1 hy.2
        _ = _ := by ring
    rw [hdh]
    refine (intervalIntegral.abs_integral_le_integral_abs hh.1).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hh.1 ?_ ?_ hpt
    · refine (intervalIntegrable_of_bound (C := K * (B + M))
        (((by fun_prop : Measurable fun y => exp (-(R * (h - y)))).mul
          (((hpm.add hPm).const_mul a).add_const b)).mul hdm) hh.1 fun y hy => ?_).abs
      exact (hpt y hy).trans (mul_le_mul_of_nonneg_left (hdC y (hsub y hy)) hK)
    · exact (intervalIntegrable_of_bound hdm.abs hh.1 fun y hy => by
        rw [abs_abs]; exact hdC y (hsub y hy)).const_mul _
  have := eq_zero_of_abs_le_integral (fun h hh => intervalIntegrable_of_bound hdm hh.1
    fun y hy => hdC y ⟨hy.1, hy.2.trans hh.2⟩) hK hdC key H ⟨hH, le_rfl⟩
  exact sub_eq_zero.1 this

/-! ### The equations of `p₀` and `g` -/

/-- **The backward equations of the process**, on heights `t ≥ 0`: `p₀' = μ - r p₀ + λ p₀²` with
`p₀ 0 = 1 - ρ`, for the probability of no sampled descendant, and `g' = -r g + 2 λ p₀ g` with
`g 0 = 1/4`, for that of a single one up to a constant, `r = λ + μ + ψ`. The law of the
reconstructed tree is derived for any solution (`EdgeSolution.bdsExt_eq` here,
`EdgeSolution.bdsLaw_tree` in `Density`); the solutions in closed form are Stadler's
(`edgeSolution_bds`), which need `c₁ > 0`, and for `ψ = 0` Kendall's (`edgeSolution_bd` in
`ExtantOnly`), `λ = μ` included. -/
structure EdgeSolution (lam mu psi rho : ℝ) (p₀ g : ℝ → ℝ) : Prop where
  measurable_p₀ : Measurable p₀
  measurable_g : Measurable g
  p₀_zero : p₀ 0 = 1 - rho
  g_zero : g 0 = 1 / 4
  hasDerivAt_p₀ : ∀ t, 0 ≤ t →
    HasDerivAt p₀ (mu - (lam + mu + psi) * p₀ t + lam * p₀ t ^ 2) t
  hasDerivAt_g : ∀ t, 0 ≤ t →
    HasDerivAt g (-(lam + mu + psi) * g t + 2 * lam * p₀ t * g t) t
  g_pos : ∀ t, 0 ≤ t → 0 < g t

namespace EdgeSolution

variable {p₀ g : ℝ → ℝ} (sol : EdgeSolution lam mu psi rho p₀ g)
include sol

theorem continuousOn_p₀ : ContinuousOn p₀ (Ici 0) :=
  fun y hy => (sol.hasDerivAt_p₀ y hy).continuousAt.continuousWithinAt

theorem continuousOn_g : ContinuousOn g (Ici 0) :=
  fun y hy => (sol.hasDerivAt_g y hy).continuousAt.continuousWithinAt

theorem hasDerivAt_riccati (y : ℝ) (hy : 0 ≤ y) :
    HasDerivAt p₀ (lam * p₀ y ^ 2 + (0 - bdsRate lam mu psi) * p₀ y + mu) y :=
  (sol.hasDerivAt_p₀ y hy).congr_deriv (by unfold bdsRate; ring)

include hp in
/-- **A solution of the differential equation satisfies the first-step equation.** -/
theorem p₀_eq_integral {h : ℝ} (hh : 0 ≤ h) :
    p₀ h = (1 - rho) * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        extRhs lam mu psi (p₀ y) := by
  have hr0 := hp.rate_pos.ne'
  rw [integral_riccati sol.hasDerivAt_riccati hh, sol.p₀_zero]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [extRhs]
  field_simp
  ring

include hp in
/-- **Uniqueness for the first-step equation of `p₀`**: a measurable `p` with values in `[0, 1]`
that satisfies `p h = (1 - ρ) e^{-r h} + ∫₀ʰ r e^{-r (h - y)} (λ/r p(y)² + μ/r) dy` for `h ≥ 0` is
the solution of the differential equation. -/
theorem eq_of_eq_integral {p : ℝ → ℝ} (hpm : Measurable p) (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∀ y, p y ≤ 1)
    (hpeq : ∀ h, 0 ≤ h → p h = (1 - rho) * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        extRhs lam mu psi (p y))
    {H : ℝ} (hH : 0 ≤ H) : p H = p₀ H := by
  have hr0 := hp.rate_pos.ne'
  refine eq_of_eq_integral_riccati hp.rate_pos.le sol.measurable_p₀ sol.hasDerivAt_riccati hpm
    (B := 1) (fun y => by rw [abs_of_nonneg (hp0 y)]; exact hp1 y) (fun h hh => ?_) hH
  rw [hpeq h hh, sol.p₀_zero]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [extRhs]
  field_simp
  ring

/-- **The probability that a lineage at height `h` has no sampled descendant is `p₀ h`**, for any
solution of its differential equation. -/
theorem bdsExt_eq {H : ℝ} (hH : 0 ≤ H) : bdsExt hp H = p₀ H :=
  sol.eq_of_eq_integral hp (measurable_bdsExt hp) (bdsExt_nonneg hp) (bdsExt_le_one hp)
    (fun _ hh => PhyloLean.bdsExt_eq hp hh) hH

end EdgeSolution

/-! ### Stadler's closed form is the probability of the process -/

theorem measurable_bdsP0 : Measurable (bdsP0 lam mu psi rho) := by
  unfold bdsP0 bdsB' bdsB; fun_prop

theorem measurable_bdsG' : Measurable (bdsG lam mu psi rho) := by
  unfold bdsG bdsB; fun_prop

include hp in
/-- **Stadler's `p₀` and `g` solve the equations**, for `c₁ > 0` and `c₂ > -1`. -/
theorem edgeSolution_bds (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) :
    EdgeSolution lam mu psi rho (bdsP0 lam mu psi rho) (bdsG lam mu psi rho) where
  measurable_p₀ := measurable_bdsP0
  measurable_g := measurable_bdsG'
  p₀_zero := bdsP0_zero hl.ne' hc1.ne'
  g_zero := bdsG_zero
  hasDerivAt_p₀ _ ht :=
    hasDerivAt_bdsP0 (mul_nonneg hl.le hp.psi_nonneg) hl.ne' (bdsB_pos hc1 hc2 ht).ne'
  hasDerivAt_g _ ht := hasDerivAt_bdsG hl.ne' (bdsB_pos hc1 hc2 ht).ne'
  g_pos _ ht := bdsG_pos hc1 hc2 ht

include hp in
theorem continuousOn_bdsP0 (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) : ContinuousOn (bdsP0 lam mu psi rho) (Ici 0) :=
  (edgeSolution_bds hp hl hc1 hc2).continuousOn_p₀

include hp in
/-- **Stadler's `p₀` satisfies the first-step equation**, by its differential equation. -/
theorem bdsP0_eq_integral (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {h : ℝ} (hh : 0 ≤ h) :
    bdsP0 lam mu psi rho h = (1 - rho) * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        extRhs lam mu psi (bdsP0 lam mu psi rho y) :=
  (edgeSolution_bds hp hl hc1 hc2).p₀_eq_integral hp hh

include hp in
/-- **Uniqueness for the first-step equation of `p₀`**, with Stadler's closed form
(`EdgeSolution.eq_of_eq_integral`). -/
theorem eq_bdsP0_of_eq_integral (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {p : ℝ → ℝ} (hpm : Measurable p) (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∀ y, p y ≤ 1)
    (hpeq : ∀ h, 0 ≤ h → p h = (1 - rho) * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        extRhs lam mu psi (p y))
    {H : ℝ} (hH : 0 ≤ H) : p H = bdsP0 lam mu psi rho H :=
  (edgeSolution_bds hp hl hc1 hc2).eq_of_eq_integral hp hpm hp0 hp1 hpeq hH

/-- **The probability that a lineage at height `h` has no sampled descendant is Stadler's
`p₀ h`.** -/
@[cites kendall1948 stadler2010
  "the probability of no sampled descendant, `p₀`"
  "Kendall for the birth–death process, Stadler with sampling through time"]
theorem bdsExt_eq_bdsP0 (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {H : ℝ} (hH : 0 ≤ H) :
    bdsExt hp H = bdsP0 lam mu psi rho H :=
  (edgeSolution_bds hp hl hc1 hc2).bdsExt_eq hp hH

end PhyloLean
