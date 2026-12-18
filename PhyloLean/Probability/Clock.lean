import Mathlib.Probability.Distributions.Exponential
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# One exponential clock

Lemma G1 of the theorem note (`lem:clock` in the paper). Let `η` be exponential with mean one on a
probability space and let `φ` be square integrable. Put `Φ(t) = E[φ | η > t]`. Then
`E (φ - Φ(η))² = Var φ`.

The exponential law is given through its survival function, and `Φ(η ω)` is written
`exp (η ω) * ∫ ω' in {η ω < η ω'}, φ ω'`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

set_option linter.unusedSectionVars false

namespace PhyloLean

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Ω → ℝ}

/-- A survival function `exp (-t)` determines the exponential law with rate one. -/
theorem map_eq_expMeasure_of_survival (hη : Measurable η)
    (hsurv : ∀ t : ℝ, 0 ≤ t → μ {ω | t < η ω} = ENNReal.ofReal (Real.exp (-t))) :
    μ.map η = expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure one_pos
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_expMeasure_eq one_pos, cdf_eq_real, measureReal_def,
    Measure.map_apply hη measurableSet_Iic]
  have hcompl : η ⁻¹' Iic x = {ω | x < η ω}ᶜ := by ext ω; simp
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, hcompl, prob_compl_eq_one_sub (measurableSet_lt measurable_const hη),
      hsurv x hx, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le,
      ENNReal.toReal_ofReal, one_mul]
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · rw [ite_eq_right hx]
    have h0 : μ {ω | (0 : ℝ) < η ω}ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (measurableSet_lt measurable_const hη), hsurv 0 le_rfl]
      simp
    have : μ (η ⁻¹' Iic x) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) h0
      simp only [mem_preimage, mem_Iic] at hω
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
      linarith
    rw [this]; simp

/-- Under the exponential law, `η` is almost surely nonnegative. -/
theorem ae_nonneg_of_survival (hη : Measurable η)
    (hsurv : ∀ t : ℝ, 0 ≤ t → μ {ω | t < η ω} = ENNReal.ofReal (Real.exp (-t))) :
    ∀ᵐ ω ∂μ, 0 ≤ η ω := by
  have h0 : μ {ω | (0 : ℝ) < η ω}ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_lt measurable_const hη), hsurv 0 le_rfl]
    simp
  have : ∀ᵐ ω ∂μ, 0 < η ω := mem_ae_iff.mpr h0
  exact this.mono fun ω h => h.le

/-- The exponential law has no atoms. -/
theorem measure_eq_const_of_survival (hη : Measurable η)
    (hsurv : ∀ t : ℝ, 0 ≤ t → μ {ω | t < η ω} = ENNReal.ofReal (Real.exp (-t))) (a : ℝ) :
    μ {ω | η ω = a} = 0 := by
  have hlaw := map_eq_expMeasure_of_survival hη hsurv
  have h1 : μ (η ⁻¹' {a}) = (μ.map η) {a} :=
    (Measure.map_apply hη (measurableSet_singleton a)).symm
  have h2 : (expMeasure 1) {a} = 0 := by
    unfold expMeasure gammaMeasure
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  rw [show {ω | η ω = a} = η ⁻¹' {a} from rfl, h1, hlaw, h2]

theorem ae_ne_const_of_survival (hη : Measurable η)
    (hsurv : ∀ t : ℝ, 0 ≤ t → μ {ω | t < η ω} = ENNReal.ofReal (Real.exp (-t))) (a : ℝ) :
    ∀ᵐ ω ∂μ, η ω ≠ a := by
  rw [ae_iff]
  simpa using measure_eq_const_of_survival hη hsurv a

/-- `E[exp (2 η); η < m] = exp m - 1`. -/
theorem integral_exp_two_mul_indicator (hη : Measurable η)
    (hsurv : ∀ t : ℝ, 0 ≤ t → μ {ω | t < η ω} = ENNReal.ofReal (Real.exp (-t)))
    {m : ℝ} (hm : 0 ≤ m) :
    ∫ ω, (Iio m).indicator (fun x => Real.exp (2 * x)) (η ω) ∂μ = Real.exp m - 1 := by
  have hlaw := map_eq_expMeasure_of_survival hη hsurv
  have hmeas : Measurable ((Iio m).indicator fun x : ℝ => Real.exp (2 * x)) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).indicator measurableSet_Iio
  rw [← integral_map hη.aemeasurable hmeas.aestronglyMeasurable, hlaw]
  have hpdf : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hE : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  rw [hE, integral_withDensity_eq_integral_toReal_smul hpdf
    (ae_of_all _ fun x => by simp [exponentialPDF])]
  have hfun : (fun x : ℝ => (exponentialPDF 1 x).toReal •
      (Iio m).indicator (fun x => Real.exp (2 * x)) x) = (Ico 0 m).indicator Real.exp := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity)]
      by_cases hxm : x < m
      · rw [indicator_of_mem (show x ∈ Iio m from hxm),
          indicator_of_mem (show x ∈ Ico 0 m from ⟨hx, hxm⟩), smul_eq_mul,
          one_mul, one_mul, ← Real.exp_add]
        congr 1; ring
      · rw [indicator_of_notMem (show x ∉ Iio m from hxm),
          indicator_of_notMem (show x ∉ Ico 0 m from fun h => hxm h.2)]
        simp
    · rw [exponentialPDF_of_neg (not_le.mp hx),
        indicator_of_notMem (show x ∉ Ico 0 m from fun h => hx h.1)]
      simp
  rw [hfun, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hm, integral_exp, Real.exp_zero]

/-- `exp t * P(η > t) ≤ 1` for every real `t`. -/
theorem exp_mul_survival_le_one
    (hsurv : ∀ t : ℝ, 0 ≤ t → μ {ω | t < η ω} = ENNReal.ofReal (Real.exp (-t))) (t : ℝ) :
    Real.exp t * μ.real {ω | t < η ω} ≤ 1 := by
  by_cases ht : 0 ≤ t
  · rw [measureReal_def, hsurv t ht, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]
    simp
  · have h1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr (not_le.mp ht).le
    have h2 : μ.real {ω | t < η ω} ≤ 1 := measureReal_le_one
    calc Real.exp t * μ.real {ω | t < η ω} ≤ 1 * 1 :=
          mul_le_mul h1 h2 measureReal_nonneg zero_le_one
      _ = 1 := one_mul 1

end Law

section Bounded

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Ω → ℝ}

private lemma integrable_of_bdd {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) :
    Integrable f ν :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact h x)

private lemma integral_add_sub' {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g h : α → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν) :
    ∫ a, f a + g a - h a ∂ν = ∫ a, f a ∂ν + ∫ a, g a ∂ν - ∫ a, h a ∂ν := by
  rw [integral_sub (f := fun a => f a + g a) (hf.add hg) hh, integral_add hf hg]

private lemma integral_sub_add' {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g h : α → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν) :
    ∫ a, f a - g a + h a ∂ν = ∫ a, f a ∂ν - ∫ a, g a ∂ν + ∫ a, h a ∂ν := by
  rw [integral_add (f := fun a => f a - g a) (hf.sub hg) hh, integral_sub hf hg]

/-- The indicator of `η ω < η ω'`, as a real number. -/
noncomputable def chi (η : Ω → ℝ) (ω ω' : Ω) : ℝ := if η ω < η ω' then 1 else 0

lemma chi_nonneg (ω ω' : Ω) : 0 ≤ chi η ω ω' := by unfold chi; split_ifs <;> norm_num

lemma chi_le_one (ω ω' : Ω) : chi η ω ω' ≤ 1 := by unfold chi; split_ifs <;> norm_num

lemma abs_chi (ω ω' : Ω) : |chi η ω ω'| = chi η ω ω' := abs_of_nonneg (chi_nonneg ω ω')

lemma measurable_chi (hη : Measurable η) : Measurable (fun p : Ω × Ω => chi η p.1 p.2) :=
  Measurable.ite (measurableSet_lt (hη.comp measurable_fst) (hη.comp measurable_snd))
    measurable_const measurable_const

lemma measurable_chi_right (hη : Measurable η) (ω : Ω) : Measurable (fun ω' => chi η ω ω') :=
  (measurable_chi hη).comp measurable_prodMk_left

lemma measurable_chi_left (hη : Measurable η) (ω' : Ω) : Measurable (fun ω => chi η ω ω') :=
  (measurable_chi hη).comp measurable_prodMk_right

lemma integral_chi (hη : Measurable η) (ω : Ω) :
    ∫ ω', chi η ω ω' ∂μ = μ.real {ω' | η ω < η ω'} := by
  have : (fun ω' => chi η ω ω') = Set.indicator {ω' | η ω < η ω'} 1 := by
    funext ω'; simp [chi, Set.indicator_apply]
  rw [this, integral_indicator_one (measurableSet_lt measurable_const hη)]

lemma exp_mul_chi_le (k : ℝ) (hk : 0 ≤ k) (ω ω' : Ω) :
    Real.exp (k * η ω) * chi η ω ω' ≤ Real.exp (k * η ω') := by
  unfold chi
  split_ifs with h
  · rw [mul_one]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hk)
  · rw [mul_zero]; exact (Real.exp_pos _).le

/-- `Φ(η ω) = E[φ | η > η ω]`, written with the kernel `chi`. -/
noncomputable def clockPhi (μ : Measure Ω) (η : Ω → ℝ) (φ : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.exp (η ω) * ∫ ω', chi η ω ω' * φ ω' ∂μ

lemma clockPhi_eq_setIntegral (hη : Measurable η) (φ : Ω → ℝ) (ω : Ω) :
    clockPhi μ η φ ω = Real.exp (η ω) * ∫ ω' in {ω' | η ω < η ω'}, φ ω' ∂μ := by
  unfold clockPhi
  rw [← integral_indicator (measurableSet_lt measurable_const hη)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω' => ?_)
  simp [chi, Set.indicator_apply]

lemma measurable_clockPhi (hη : Measurable η) {φ : Ω → ℝ} (hφ : Measurable φ) :
    Measurable (clockPhi μ η φ) := by
  have h : StronglyMeasurable (fun p : Ω × Ω => chi η p.1 p.2 * φ p.2) :=
    ((measurable_chi hη).mul (hφ.comp measurable_snd)).stronglyMeasurable
  exact hη.exp.mul h.integral_prod_right.measurable

lemma abs_clockPhi_le (hη : Measurable η)
    (hsurv : ∀ t : ℝ, 0 ≤ t → μ {ω | t < η ω} = ENNReal.ofReal (Real.exp (-t)))
    {φ : Ω → ℝ} {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) (ω : Ω) :
    |clockPhi μ η φ ω| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ω)
  have hint : Integrable (fun ω' => C * chi η ω ω') μ :=
    integrable_of_bdd (measurable_const.mul (measurable_chi_right hη ω)) C fun ω' => by
      rw [abs_mul, abs_chi, abs_of_nonneg hC0]
      exact mul_le_of_le_one_right hC0 (chi_le_one _ _)
  have h1 : |∫ ω', chi η ω ω' * φ ω' ∂μ| ≤ C * ∫ ω', chi η ω ω' ∂μ := by
    calc |∫ ω', chi η ω ω' * φ ω' ∂μ| ≤ ∫ ω', |chi η ω ω' * φ ω'| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω', C * chi η ω ω' ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint
            (ae_of_all _ fun ω' => ?_)
          dsimp only
          rw [abs_mul, abs_chi, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC ω') (chi_nonneg _ _)
      _ = C * ∫ ω', chi η ω ω' ∂μ := integral_const_mul _ _
  unfold clockPhi
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (η ω) * |∫ ω', chi η ω ω' * φ ω' ∂μ|
      ≤ Real.exp (η ω) * (C * ∫ ω', chi η ω ω' ∂μ) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = C * (Real.exp (η ω) * ∫ ω', chi η ω ω' ∂μ) := by ring
    _ ≤ C * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        rw [integral_chi hη]; exact exp_mul_survival_le_one hsurv _
    _ = C := mul_one C

lemma integrable_kernel (hη : Measurable η)
    (hsurv : ∀ t : ℝ, 0 ≤ t → μ {ω | t < η ω} = ENNReal.ofReal (Real.exp (-t)))
    {a φ : Ω → ℝ} (ha : Measurable a) (hφ : Measurable φ) {C C' : ℝ}
    (hC : ∀ ω, |a ω| ≤ C) (hC' : ∀ ω, |φ ω| ≤ C') :
    Integrable (fun p : Ω × Ω => a p.1 * Real.exp (η p.1) * chi η p.1 p.2 * φ p.2)
      (μ.prod μ) := by
  have hmeas : Measurable
      (fun p : Ω × Ω => a p.1 * Real.exp (η p.1) * chi η p.1 p.2 * φ p.2) :=
    (((ha.comp measurable_fst).mul (hη.comp measurable_fst).exp).mul (measurable_chi hη)).mul
      (hφ.comp measurable_snd)
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun ω => ?_, ?_⟩
  · have h : Integrable (fun ω' => chi η ω ω' * φ ω') μ :=
      integrable_of_bdd ((measurable_chi_right hη ω).mul hφ) C' fun ω' => by
        rw [abs_mul, abs_chi]
        exact (mul_le_of_le_one_left (abs_nonneg _) (chi_le_one _ _)).trans (hC' ω')
    exact (h.const_mul (a ω * Real.exp (η ω))).congr (ae_of_all _ fun ω' => by
      dsimp only; ring)
  · refine (integrable_const (C * C')).mono' hmeas.aestronglyMeasurable.norm.integral_prod_right'
      (ae_of_all _ fun ω => ?_)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ω)
    have hC0' : 0 ≤ C' := (abs_nonneg _).trans (hC' ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hint : Integrable (fun ω' => C * C' * (Real.exp (η ω) * chi η ω ω')) μ :=
      ((integrable_of_bdd (measurable_chi_right hη ω) 1 fun ω' => by
        rw [abs_chi]; exact chi_le_one _ _).const_mul (Real.exp (η ω))).const_mul (C * C')
    calc ∫ ω', ‖a ω * Real.exp (η ω) * chi η ω ω' * φ ω'‖ ∂μ
        ≤ ∫ ω', C * C' * (Real.exp (η ω) * chi η ω ω') ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint
            (ae_of_all _ fun ω' => ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_chi]
          have h1 : |a ω| * Real.exp (η ω) ≤ C * Real.exp (η ω) :=
            mul_le_mul_of_nonneg_right (hC ω) (Real.exp_pos _).le
          have h2 : |a ω| * Real.exp (η ω) * chi η ω ω' ≤ C * Real.exp (η ω) * chi η ω ω' :=
            mul_le_mul_of_nonneg_right h1 (chi_nonneg _ _)
          have h3 : |a ω| * Real.exp (η ω) * chi η ω ω' * |φ ω'|
              ≤ C * Real.exp (η ω) * chi η ω ω' * C' :=
            mul_le_mul h2 (hC' ω') (abs_nonneg _)
              (mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) (chi_nonneg _ _))
          linarith
      _ = C * C' * (Real.exp (η ω) * ∫ ω', chi η ω ω' ∂μ) := by
          rw [integral_const_mul, integral_const_mul]
      _ ≤ C * C' * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0 hC0')
          rw [integral_chi hη]; exact exp_mul_survival_le_one hsurv _
      _ = C * C' := mul_one _

/-- The clock identity for bounded measurable functions. -/
theorem clock_bdd (hη : Measurable η)
    (hsurv : ∀ t : ℝ, 0 ≤ t → μ {ω | t < η ω} = ENNReal.ofReal (Real.exp (-t)))
    {φ : Ω → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) :
    ∫ ω, (φ ω - clockPhi μ η φ ω) ^ 2 ∂μ = ∫ ω, φ ω ^ 2 ∂μ - (∫ ω, φ ω ∂μ) ^ 2 := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = clockPhi μ η φ := ⟨_, rfl⟩
  rw [← hΦ]
  have hΦdef : ∀ ω, Φ ω = Real.exp (η ω) * ∫ ω', chi η ω ω' * φ ω' ∂μ := fun ω => by
    rw [hΦ]; rfl
  have hΦm : Measurable Φ := hΦ ▸ measurable_clockPhi hη hφ
  have hΦb : ∀ ω, |Φ ω| ≤ C := fun ω => by rw [hΦ]; exact abs_clockPhi_le hη hsurv hC ω
  have iφ : Integrable φ μ := integrable_of_bdd hφ C hC
  have iφ2 : Integrable (fun ω => φ ω ^ 2) μ :=
    integrable_of_bdd (hφ.pow_const 2) (C ^ 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2
  have iΦ2 : Integrable (fun ω => Φ ω ^ 2) μ :=
    integrable_of_bdd (hΦm.pow_const 2) (C ^ 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hΦb ω) 2
  have iφΦ : Integrable (fun ω => φ ω * Φ ω) μ :=
    integrable_of_bdd (hφ.mul hΦm) (C * C) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hC ω) (hΦb ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))
  have hFA := integrable_kernel hη hsurv hφ hφ hC hC
  have hFB := integrable_kernel hη hsurv hΦm hφ hΦb hC
  -- the cross term
  have hA1 : ∫ ω, φ ω * Φ ω ∂μ
      = ∫ ω, ∫ ω', φ ω * Real.exp (η ω) * chi η ω ω' * φ ω' ∂μ ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [hΦdef, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω' => by dsimp only; ring)
  have hswA := integral_integral_swap (μ := μ) (ν := μ)
    (f := fun ω ω' => φ ω * Real.exp (η ω) * chi η ω ω' * φ ω') hFA
  have hJ : ∀ ω', ∫ ω, φ ω * Real.exp (η ω) * chi η ω ω' * φ ω' ∂μ
      = φ ω' * ∫ ω, φ ω * Real.exp (η ω) * chi η ω ω' ∂μ := fun ω' => by
    rw [integral_mul_const, mul_comm]
  have hA2 : ∫ ω, φ ω * Φ ω ∂μ
      = ∫ ω', φ ω' * ∫ ω, φ ω * Real.exp (η ω) * chi η ω ω' ∂μ ∂μ := by
    rw [hA1, hswA]; exact integral_congr_ae (ae_of_all _ fun ω' => hJ ω')
  have iφJ : Integrable (fun ω' => φ ω' * ∫ ω, φ ω * Real.exp (η ω) * chi η ω ω' ∂μ) μ :=
    hFA.integral_prod_right.congr (ae_of_all _ fun ω' => hJ ω')
  -- the square of Φ
  have hB1 : ∫ ω, Φ ω ^ 2 ∂μ
      = ∫ ω, ∫ ω', Φ ω * Real.exp (η ω) * chi η ω ω' * φ ω' ∂μ ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    have : Φ ω ^ 2 = Φ ω * (Real.exp (η ω) * ∫ ω', chi η ω ω' * φ ω' ∂μ) := by
      rw [sq, ← hΦdef]
    rw [this, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω' => by dsimp only; ring)
  have hswB := integral_integral_swap (μ := μ) (ν := μ)
    (f := fun ω ω' => Φ ω * Real.exp (η ω) * chi η ω ω' * φ ω') hFB
  have hΨ : ∀ᵐ ω' ∂μ, ∫ ω, Φ ω * Real.exp (η ω) * chi η ω ω' ∂μ
      = (∫ ω, φ ω * Real.exp (η ω) * chi η ω ω' ∂μ) + Φ ω' - ∫ ω, φ ω ∂μ := by
    filter_upwards [ae_nonneg_of_survival hη hsurv] with ω' hω'
    have h1 : ∫ ω, Φ ω * Real.exp (η ω) * chi η ω ω' ∂μ
        = ∫ ω, ∫ ω'', Real.exp (2 * η ω) * chi η ω ω' * (chi η ω ω'' * φ ω'') ∂μ ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [integral_const_mul, hΦdef, two_mul, Real.exp_add]; ring
    have hmeasg : Measurable (fun p : Ω × Ω =>
        Real.exp (2 * η p.1) * chi η p.1 ω' * (chi η p.1 p.2 * φ p.2)) :=
      (((measurable_const.mul (hη.comp measurable_fst)).exp).mul
        ((measurable_chi_left hη ω').comp measurable_fst)).mul
        ((measurable_chi hη).mul (hφ.comp measurable_snd))
    have hg : Integrable (fun p : Ω × Ω =>
        Real.exp (2 * η p.1) * chi η p.1 ω' * (chi η p.1 p.2 * φ p.2)) (μ.prod μ) :=
      integrable_of_bdd hmeasg (Real.exp (2 * η ω') * C) fun p => by
        rw [abs_mul, abs_mul, abs_mul, abs_chi, abs_chi, abs_of_pos (Real.exp_pos _)]
        have h1 := exp_mul_chi_le (η := η) 2 zero_le_two p.1 ω'
        have h2 : chi η p.1 p.2 * |φ p.2| ≤ C :=
          (mul_le_of_le_one_left (abs_nonneg _) (chi_le_one _ _)).trans (hC _)
        exact mul_le_mul h1 h2 (mul_nonneg (chi_nonneg _ _) (abs_nonneg _)) (Real.exp_pos _).le
    have hsw := integral_integral_swap (μ := μ) (ν := μ)
      (f := fun ω ω'' => Real.exp (2 * η ω) * chi η ω ω' * (chi η ω ω'' * φ ω'')) hg
    have h3 : ∀ᵐ ω'' ∂μ, ∫ ω, Real.exp (2 * η ω) * chi η ω ω' * (chi η ω ω'' * φ ω'') ∂μ
        = φ ω'' * Real.exp (η ω'') * chi η ω'' ω'
          + Real.exp (η ω') * (chi η ω' ω'' * φ ω'') - φ ω'' := by
      filter_upwards [ae_nonneg_of_survival hη hsurv, ae_ne_const_of_survival hη hsurv (η ω')]
        with ω'' hω'' hne
      have hind : ∀ ω, Real.exp (2 * η ω) * chi η ω ω' * (chi η ω ω'' * φ ω'')
          = (Iio (min (η ω') (η ω''))).indicator (fun x => Real.exp (2 * x)) (η ω) * φ ω'' := by
        intro ω
        by_cases ha : η ω < η ω' <;> by_cases hb : η ω < η ω'' <;>
          simp [chi, ha, hb, lt_min_iff]
      simp_rw [hind]
      rw [integral_mul_const, integral_exp_two_mul_indicator hη hsurv (le_min hω' hω'')]
      rcases lt_or_gt_of_ne hne with h | h
      · have c1 : chi η ω'' ω' = 1 := by simp [chi, h]
        have c2 : chi η ω' ω'' = 0 := by simp [chi, not_lt.mpr h.le]
        rw [c1, c2, min_eq_right h.le]; ring
      · have c1 : chi η ω'' ω' = 0 := by simp [chi, not_lt.mpr h.le]
        have c2 : chi η ω' ω'' = 1 := by simp [chi, h]
        rw [c1, c2, min_eq_left h.le]; ring
    have i1 : Integrable (fun ω'' => φ ω'' * Real.exp (η ω'') * chi η ω'' ω') μ :=
      integrable_of_bdd ((hφ.mul hη.exp).mul (measurable_chi_left hη ω'))
        (C * Real.exp (η ω')) fun ω'' => by
        rw [mul_assoc, abs_mul, abs_mul, abs_chi, abs_of_pos (Real.exp_pos _)]
        have h := exp_mul_chi_le (η := η) 1 zero_le_one ω'' ω'
        simp only [one_mul] at h
        exact mul_le_mul (hC _) h (mul_nonneg (Real.exp_pos _).le (chi_nonneg _ _))
          ((abs_nonneg _).trans (hC ω''))
    have i2' : Integrable (fun ω'' => chi η ω' ω'' * φ ω'') μ :=
      integrable_of_bdd ((measurable_chi_right hη ω').mul hφ) C fun ω'' => by
        rw [abs_mul, abs_chi]
        exact (mul_le_of_le_one_left (abs_nonneg _) (chi_le_one _ _)).trans (hC _)
    have i2 : Integrable (fun ω'' => Real.exp (η ω') * (chi η ω' ω'' * φ ω'')) μ :=
      i2'.const_mul _
    rw [h1, hsw, integral_congr_ae h3, integral_add_sub' i1 i2 iφ, integral_const_mul, ← hΦdef]
  have hB2 : ∫ ω, Φ ω ^ 2 ∂μ
      = (∫ ω, φ ω * Φ ω ∂μ) + (∫ ω, φ ω * Φ ω ∂μ) - (∫ ω, φ ω ∂μ) ^ 2 := by
    rw [hB1, hswB]
    have h : ∀ᵐ ω' ∂μ, ∫ ω, Φ ω * Real.exp (η ω) * chi η ω ω' * φ ω' ∂μ
        = φ ω' * (∫ ω, φ ω * Real.exp (η ω) * chi η ω ω' ∂μ) + φ ω' * Φ ω'
          - (∫ ω, φ ω ∂μ) * φ ω' := by
      filter_upwards [hΨ] with ω' h
      rw [integral_mul_const, h]; ring
    rw [integral_congr_ae h, integral_add_sub' iφJ iφΦ (iφ.const_mul _), integral_const_mul,
      ← hA2]
    ring
  have hexp : ∀ ω, (φ ω - Φ ω) ^ 2 = φ ω ^ 2 - 2 * (φ ω * Φ ω) + Φ ω ^ 2 := fun ω => by ring
  simp_rw [hexp]
  rw [integral_sub_add' iφ2 (iφΦ.const_mul 2) iΦ2, integral_const_mul, hB2]
  ring

end Bounded

section General

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Ω → ℝ}

lemma integrable_chi_mul (hη : Measurable η) {φ : Ω → ℝ} (hφ : Integrable φ μ) (ω : Ω) :
    Integrable (fun ω' => chi η ω ω' * φ ω') μ :=
  hφ.mono ((measurable_chi_right hη ω).aestronglyMeasurable.mul hφ.1) (ae_of_all _ fun ω' => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_chi]
    exact mul_le_of_le_one_left (abs_nonneg _) (chi_le_one _ _))

lemma clockPhi_sub (hη : Measurable η) {φ ψ : Ω → ℝ} (hφ : Integrable φ μ)
    (hψ : Integrable ψ μ) (ω : Ω) :
    clockPhi μ η (fun ω => φ ω - ψ ω) ω = clockPhi μ η φ ω - clockPhi μ η ψ ω := by
  unfold clockPhi
  rw [← mul_sub, ← integral_sub (integrable_chi_mul hη hφ ω) (integrable_chi_mul hη hψ ω)]
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun ω' => by dsimp only; ring))

lemma clockPhi_congr_ae {φ ψ : Ω → ℝ} (h : φ =ᵐ[μ] ψ) (ω : Ω) :
    clockPhi μ η φ ω = clockPhi μ η ψ ω := by
  unfold clockPhi
  exact congrArg _ (integral_congr_ae (h.mono fun ω' h => by dsimp only; rw [h]))

/-- Truncation at level `k`. -/
noncomputable def trunc (g : Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ := if |g ω| ≤ k then g ω else 0

lemma measurable_trunc {g : Ω → ℝ} (hg : Measurable g) (k : ℕ) : Measurable (trunc g k) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hg) measurable_const) hg
    measurable_const

lemma abs_trunc_le (g : Ω → ℝ) (k : ℕ) (ω : Ω) : |trunc g k ω| ≤ k := by
  unfold trunc; split_ifs with h
  · exact h
  · simp

lemma abs_trunc_le_abs (g : Ω → ℝ) (k : ℕ) (ω : Ω) : |trunc g k ω| ≤ |g ω| := by
  unfold trunc; split_ifs with h
  · exact le_rfl
  · simp

lemma abs_sub_trunc_le_abs (g : Ω → ℝ) (k : ℕ) (ω : Ω) : |g ω - trunc g k ω| ≤ |g ω| := by
  unfold trunc; split_ifs with h
  · simp
  · simp

lemma tendsto_trunc (g : Ω → ℝ) (ω : Ω) :
    Tendsto (fun k => trunc g k ω) atTop (𝓝 (g ω)) := by
  apply tendsto_atTop_of_eventually_const (i₀ := ⌈|g ω|⌉₊)
  intro k hk
  have : |g ω| ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  simp [trunc, this]

private lemma sq_add_le (δ : ℝ) (hδ : 0 < δ) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 := by
  have h : (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 - (a + b) ^ 2 = (δ * a - b) ^ 2 / δ := by
    field_simp; ring
  have h2 : 0 ≤ (δ * a - b) ^ 2 / δ := by positivity
  linarith

/-- One half of the clock identity, for measurable square integrable functions:
`E (g - Φ(η))² ≤ E g²`. By truncation and Fatou's lemma. -/
theorem clock_le (hη : Measurable η)
    (hsurv : ∀ t : ℝ, 0 ≤ t → μ {ω | t < η ω} = ENNReal.ofReal (Real.exp (-t)))
    {g : Ω → ℝ} (hg : Measurable g) (hg2 : MemLp g 2 μ) :
    Integrable (fun ω => (g ω - clockPhi μ η g ω) ^ 2) μ ∧
      ∫ ω, (g ω - clockPhi μ η g ω) ^ 2 ∂μ ≤ ∫ ω, g ω ^ 2 ∂μ := by
  have ig : Integrable g μ := hg2.integrable one_le_two
  have ig2 : Integrable (fun ω => g ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg2
  have hΦlim : ∀ ω, Tendsto (fun k => clockPhi μ η (trunc g k) ω) atTop
      (𝓝 (clockPhi μ η g ω)) := by
    intro ω
    unfold clockPhi
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_of_dominated_convergence (fun ω' => |g ω'|)
      (fun k => ((measurable_chi_right hη ω).mul (measurable_trunc hg k)).aestronglyMeasurable)
      ig.abs (fun k => ae_of_all _ fun ω' => ?_)
      (ae_of_all _ fun ω' => (tendsto_trunc g ω').const_mul _)
    rw [Real.norm_eq_abs, abs_mul, abs_chi]
    exact (mul_le_of_le_one_left (abs_nonneg _) (chi_le_one _ _)).trans (abs_trunc_le_abs g k ω')
  have hTlim : ∀ ω, Tendsto
      (fun k => ENNReal.ofReal ((trunc g k ω - clockPhi μ η (trunc g k) ω) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal ((g ω - clockPhi μ η g ω) ^ 2))) := fun ω =>
    (ENNReal.continuous_ofReal.tendsto _).comp (((tendsto_trunc g ω).sub (hΦlim ω)).pow 2)
  have hmeasT : ∀ k, Measurable
      (fun ω => ENNReal.ofReal ((trunc g k ω - clockPhi μ η (trunc g k) ω) ^ 2)) := fun k =>
    (((measurable_trunc hg k).sub
      (measurable_clockPhi hη (measurable_trunc hg k))).pow_const 2).ennreal_ofReal
  have hk : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal ((trunc g k ω - clockPhi μ η (trunc g k) ω) ^ 2) ∂μ
        ≤ ENNReal.ofReal (∫ ω, g ω ^ 2 ∂μ) := by
    intro k
    have hb := clock_bdd hη hsurv (measurable_trunc hg k) (abs_trunc_le g k)
    have hint : Integrable (fun ω => (trunc g k ω - clockPhi μ η (trunc g k) ω) ^ 2) μ :=
      integrable_of_bdd (((measurable_trunc hg k).sub
        (measurable_clockPhi hη (measurable_trunc hg k))).pow_const 2) (((k : ℝ) + k) ^ 2)
        fun ω => by
          rw [abs_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          exact (abs_sub _ _).trans (add_le_add (abs_trunc_le g k ω)
            (abs_clockPhi_le hη hsurv (abs_trunc_le g k) ω))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => sq_nonneg _), hb]
    apply ENNReal.ofReal_le_ofReal
    have hi : Integrable (fun ω => trunc g k ω ^ 2) μ :=
      integrable_of_bdd ((measurable_trunc hg k).pow_const 2) ((k : ℝ) ^ 2) fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_trunc_le g k ω) 2
    have hmono : ∫ ω, trunc g k ω ^ 2 ∂μ ≤ ∫ ω, g ω ^ 2 ∂μ :=
      integral_mono hi ig2 fun ω => sq_le_sq.mpr (abs_trunc_le_abs g k ω)
    nlinarith [sq_nonneg (∫ ω, trunc g k ω ∂μ)]
  have hfatou : ∫⁻ ω, ENNReal.ofReal ((g ω - clockPhi μ η g ω) ^ 2) ∂μ
      ≤ ENNReal.ofReal (∫ ω, g ω ^ 2 ∂μ) := by
    calc ∫⁻ ω, ENNReal.ofReal ((g ω - clockPhi μ η g ω) ^ 2) ∂μ
        = ∫⁻ ω, liminf (fun k =>
            ENNReal.ofReal ((trunc g k ω - clockPhi μ η (trunc g k) ω) ^ 2)) atTop ∂μ :=
          lintegral_congr fun ω => (hTlim ω).liminf_eq.symm
      _ ≤ liminf (fun k =>
            ∫⁻ ω, ENNReal.ofReal ((trunc g k ω - clockPhi μ η (trunc g k) ω) ^ 2) ∂μ) atTop :=
          lintegral_liminf_le hmeasT
      _ ≤ ENNReal.ofReal (∫ ω, g ω ^ 2 ∂μ) :=
          le_trans liminf_le_limsup (limsup_le_of_le (h := Eventually.of_forall hk))
  have hmeas : Measurable (fun ω => (g ω - clockPhi μ η g ω) ^ 2) :=
    (hg.sub (measurable_clockPhi hη hg)).pow_const 2
  have hint : Integrable (fun ω => (g ω - clockPhi μ η g ω) ^ 2) μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => sq_nonneg _)] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ω => sq_nonneg _)).mp hfatou

/-- The clock identity for measurable square integrable functions. -/
theorem clock_meas (hη : Measurable η)
    (hsurv : ∀ t : ℝ, 0 ≤ t → μ {ω | t < η ω} = ENNReal.ofReal (Real.exp (-t)))
    {g : Ω → ℝ} (hg : Measurable g) (hg2 : MemLp g 2 μ) :
    ∫ ω, (g ω - clockPhi μ η g ω) ^ 2 ∂μ = ∫ ω, g ω ^ 2 ∂μ - (∫ ω, g ω ∂μ) ^ 2 := by
  have ig : Integrable g μ := hg2.integrable one_le_two
  have ig2 : Integrable (fun ω => g ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg2
  have htr2 : ∀ k, MemLp (trunc g k) 2 μ := fun k =>
    MemLp.of_bound (measurable_trunc hg k).aestronglyMeasurable k (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_trunc_le g k ω)
  have hψ2 : ∀ k, MemLp (fun ω => g ω - trunc g k ω) 2 μ := fun k => hg2.sub (htr2 k)
  have hTk := fun k => clock_le hη hsurv (measurable_trunc hg k) (htr2 k)
  have hTψ : ∀ k, Integrable (fun ω => ((g ω - trunc g k ω)
        - clockPhi μ η (fun ω => g ω - trunc g k ω) ω) ^ 2) μ ∧
      ∫ ω, ((g ω - trunc g k ω) - clockPhi μ η (fun ω => g ω - trunc g k ω) ω) ^ 2 ∂μ
        ≤ ∫ ω, (g ω - trunc g k ω) ^ 2 ∂μ := fun k =>
    clock_le hη hsurv (g := fun ω => g ω - trunc g k ω) (hg.sub (measurable_trunc hg k)) (hψ2 k)
  have hTg := clock_le hη hsurv hg hg2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ∫ ω, (g ω - clockPhi μ η g ω) ^ 2 ∂μ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∫ ω, g ω ^ 2 ∂μ - (∫ ω, g ω ∂μ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, ∀ k,
      y k = ∫ ω, (trunc g k ω - clockPhi μ η (trunc g k) ω) ^ 2 ∂μ := ⟨_, fun k => rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, ∀ k, z k = ∫ ω, ((g ω - trunc g k ω)
      - clockPhi μ η (fun ω => g ω - trunc g k ω) ω) ^ 2 ∂μ := ⟨_, fun k => rfl⟩
  rw [← hx, ← hV]
  have hdecomp : ∀ k ω, g ω - clockPhi μ η g ω
      = (trunc g k ω - clockPhi μ η (trunc g k) ω)
        + ((g ω - trunc g k ω) - clockPhi μ η (fun ω => g ω - trunc g k ω) ω) := by
    intro k ω
    rw [clockPhi_sub hη ig ((htr2 k).integrable one_le_two)]; ring
  have hx_le : ∀ δ > 0, ∀ k, x ≤ (1 + δ) * y k + (1 + 1 / δ) * z k := by
    intro δ hδ k
    have e : (1 + δ) * y k + (1 + 1 / δ) * z k
        = ∫ ω, ((1 + δ) * (trunc g k ω - clockPhi μ η (trunc g k) ω) ^ 2
          + (1 + 1 / δ) * ((g ω - trunc g k ω)
            - clockPhi μ η (fun ω => g ω - trunc g k ω) ω) ^ 2) ∂μ := by
      rw [integral_add ((hTk k).1.const_mul _) ((hTψ k).1.const_mul _), integral_const_mul,
        integral_const_mul, hy, hz]
    rw [e, hx]
    refine integral_mono hTg.1 (((hTk k).1.const_mul _).add ((hTψ k).1.const_mul _)) fun ω => ?_
    beta_reduce
    rw [hdecomp k ω]
    exact sq_add_le δ hδ _ _
  have hy_le : ∀ δ > 0, ∀ k, y k ≤ (1 + δ) * x + (1 + 1 / δ) * z k := by
    intro δ hδ k
    have e : (1 + δ) * x + (1 + 1 / δ) * z k
        = ∫ ω, ((1 + δ) * (g ω - clockPhi μ η g ω) ^ 2
          + (1 + 1 / δ) * ((g ω - trunc g k ω)
            - clockPhi μ η (fun ω => g ω - trunc g k ω) ω) ^ 2) ∂μ := by
      rw [integral_add (hTg.1.const_mul _) ((hTψ k).1.const_mul _), integral_const_mul,
        integral_const_mul, hx, hz]
    rw [e, hy]
    refine integral_mono (hTk k).1 ((hTg.1.const_mul _).add ((hTψ k).1.const_mul _)) fun ω => ?_
    beta_reduce
    rw [hdecomp k ω]
    have h := sq_add_le δ hδ
      ((trunc g k ω - clockPhi μ η (trunc g k) ω)
        + ((g ω - trunc g k ω) - clockPhi μ η (fun ω => g ω - trunc g k ω) ω))
      (-((g ω - trunc g k ω) - clockPhi μ η (fun ω => g ω - trunc g k ω) ω))
    rw [add_neg_cancel_right, neg_sq] at h
    exact h
  have hlim1 : Tendsto (fun k => ∫ ω, trunc g k ω ^ 2 ∂μ) atTop (𝓝 (∫ ω, g ω ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => g ω ^ 2)
      (fun k => ((measurable_trunc hg k).pow_const 2).aestronglyMeasurable) ig2
      (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => (tendsto_trunc g ω).pow 2)
    rw [Real.norm_eq_abs, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_trunc_le_abs g k ω) 2).trans (sq_abs _).le
  have hlim2 : Tendsto (fun k => ∫ ω, trunc g k ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => |g ω|)
      (fun k => (measurable_trunc hg k).aestronglyMeasurable) ig.abs
      (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => tendsto_trunc g ω)
    rw [Real.norm_eq_abs]; exact abs_trunc_le_abs g k ω
  have hylim : Tendsto y atTop (𝓝 V) := by
    have hy' : y = fun k => ∫ ω, trunc g k ω ^ 2 ∂μ - (∫ ω, trunc g k ω ∂μ) ^ 2 := by
      funext k
      rw [hy]; exact clock_bdd hη hsurv (measurable_trunc hg k) (abs_trunc_le g k)
    rw [hy', hV]
    exact hlim1.sub (hlim2.pow 2)
  have hlim3 : Tendsto (fun k => ∫ ω, (g ω - trunc g k ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun k ω => (g ω - trunc g k ω) ^ 2) (f := fun _ => (0 : ℝ)) (fun ω => g ω ^ 2)
      (fun k => ((hg.sub (measurable_trunc hg k)).pow_const 2).aestronglyMeasurable) ig2
      (fun k => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_trunc_le_abs g k ω) 2).trans
          (sq_abs _).le)
      (ae_of_all _ fun ω => by
        simpa using ((tendsto_const_nhds (x := g ω)).sub (tendsto_trunc g ω)).pow 2)
    simpa using h
  have hzlim : Tendsto z atTop (𝓝 0) :=
    squeeze_zero (fun k => by rw [hz]; exact integral_nonneg fun _ => sq_nonneg _)
      (fun k => by rw [hz]; exact (hTψ k).2) hlim3
  have hxV : ∀ δ > 0, x ≤ (1 + δ) * V := by
    intro δ hδ
    have ht : Tendsto (fun k => (1 + δ) * y k + (1 + 1 / δ) * z k) atTop
        (𝓝 ((1 + δ) * V + (1 + 1 / δ) * 0)) := (hylim.const_mul _).add (hzlim.const_mul _)
    have := ge_of_tendsto' ht (hx_le δ hδ)
    linarith
  have hVx : ∀ δ > 0, V ≤ (1 + δ) * x := by
    intro δ hδ
    have ht : Tendsto (fun k => (1 + δ) * x + (1 + 1 / δ) * z k) atTop
        (𝓝 ((1 + δ) * x + (1 + 1 / δ) * 0)) := tendsto_const_nhds.add (hzlim.const_mul _)
    have := le_of_tendsto_of_tendsto' hylim ht (hy_le δ hδ)
    linarith
  have hδ : ∀ c : ℝ, Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) * c) atTop
      (𝓝 ((1 + 0) * c)) := fun c =>
    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const c
  apply le_antisymm
  · have := ge_of_tendsto' (hδ V) (fun n => hxV _ (by positivity))
    linarith
  · have := ge_of_tendsto' (hδ x) (fun n => hVx _ (by positivity))
    linarith

/-- **One exponential clock.** Let `η` be exponential with mean one (given by its survival
function) on a probability space and let `φ` be square integrable. With
`Φ(t) = E[φ | η > t] = exp t * E[φ; η > t]`, the function `φ - Φ(η)` is square integrable and
`E (φ - Φ(η))² = E φ² - (E φ)²`. -/
theorem clock_identity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (η : Ω → ℝ) (hη : Measurable η)
    (hsurv : ∀ t : ℝ, 0 ≤ t → μ {ω | t < η ω} = ENNReal.ofReal (Real.exp (-t)))
    (φ : Ω → ℝ) (hφ : MemLp φ 2 μ) :
    MemLp (fun ω => φ ω - Real.exp (η ω) * ∫ ω' in {ω' | η ω < η ω'}, φ ω' ∂μ) 2 μ ∧
    ∫ ω, (φ ω - Real.exp (η ω) * ∫ ω' in {ω' | η ω < η ω'}, φ ω' ∂μ) ^ 2 ∂μ
      = ∫ ω, φ ω ^ 2 ∂μ - (∫ ω, φ ω ∂μ) ^ 2 := by
  have key : ∀ ω, Real.exp (η ω) * ∫ ω' in {ω' | η ω < η ω'}, φ ω' ∂μ = clockPhi μ η φ ω :=
    fun ω => (clockPhi_eq_setIntegral hη φ ω).symm
  simp_rw [key]
  obtain ⟨g, hg, hae⟩ : ∃ g : Ω → ℝ, Measurable g ∧ φ =ᵐ[μ] g :=
    ⟨hφ.aestronglyMeasurable.mk φ, hφ.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hφ.aestronglyMeasurable.ae_eq_mk⟩
  have hg2 : MemLp g 2 μ := MemLp.ae_eq hae hφ
  have hT : (fun ω => φ ω - clockPhi μ η φ ω) =ᵐ[μ] fun ω => g ω - clockPhi μ η g ω :=
    hae.mono fun ω h => by
      dsimp only
      rw [h, clockPhi_congr_ae hae ω]
  refine ⟨MemLp.ae_eq hT.symm ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq
      (hg.sub (measurable_clockPhi hη hg)).aestronglyMeasurable).mpr (clock_le hη hsurv hg hg2).1
  · have hT2 : ∫ ω, (φ ω - clockPhi μ η φ ω) ^ 2 ∂μ = ∫ ω, (g ω - clockPhi μ η g ω) ^ 2 ∂μ :=
      integral_congr_ae (hT.mono fun ω h => by dsimp only at h ⊢; rw [h])
    have h2 : ∫ ω, φ ω ^ 2 ∂μ = ∫ ω, g ω ^ 2 ∂μ :=
      integral_congr_ae (hae.mono fun ω h => by dsimp only; rw [h])
    rw [hT2, clock_meas hη hsurv hg hg2, h2, integral_congr_ae hae]

end General

end PhyloLean
