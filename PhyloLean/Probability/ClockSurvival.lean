import PhyloLean.Probability.Clock

/-!
# The clock identity for a random time with continuous survival function

`clock_identity_survival`: if `h` is a real random variable whose survival function
`S x = P(h > x)` is continuous, then for `φ` in `L²`

`E (φ - E[φ ; h' > h] / S(h))² = Var φ`.

It is deduced from `clock_identity` with the clock `η = -log S(h)`, which is exponential with
mean one (the probability integral transform).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

section Survival

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → ℝ)

/-- The survival function of `h`. -/
noncomputable def surv (x : ℝ) : ℝ := μ.real {ω | x < h ω}

theorem surv_nonneg (x : ℝ) : 0 ≤ surv μ h x := measureReal_nonneg

theorem surv_le_one (x : ℝ) : surv μ h x ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem surv_antitone {x y : ℝ} (hxy : x ≤ y) : surv μ h y ≤ surv μ h x :=
  measureReal_mono fun _ hω => lt_of_le_of_lt hxy hω

theorem ofReal_surv (x : ℝ) : ENNReal.ofReal (surv μ h x) = μ {ω | x < h ω} :=
  ENNReal.ofReal_toReal (measure_ne_top μ _)

variable {h}

theorem surv_eq_one_sub_cdf (hh : Measurable h) (x : ℝ) :
    surv μ h x = 1 - μ.real {ω | h ω ≤ x} := by
  have hm : MeasurableSet {ω | h ω ≤ x} := measurableSet_le hh measurable_const
  have : {ω | x < h ω} = {ω | h ω ≤ x}ᶜ := by
    ext ω; simp
  unfold surv
  rw [this, measureReal_compl hm, probReal_univ]

theorem exists_surv_lt (hh : Measurable h) {ε : ℝ} (hε : 0 < ε) : ∃ x, surv μ h x < ε := by
  have : IsProbabilityMeasure (μ.map h) :=
    ⟨by rw [Measure.map_apply hh MeasurableSet.univ]; simp⟩
  have ht := tendsto_cdf_atTop (μ.map h)
  obtain ⟨x, hx⟩ := ((tendsto_order.1 ht).1 (1 - ε) (by linarith)).exists
  refine ⟨x, ?_⟩
  rw [surv_eq_one_sub_cdf μ hh]
  rw [cdf_eq_real, map_measureReal_apply hh measurableSet_Iic] at hx
  have : h ⁻¹' Iic x = {ω | h ω ≤ x} := rfl
  rw [this] at hx
  linarith

theorem exists_surv_gt (hh : Measurable h) {ε : ℝ} (hε : 0 < ε) : ∃ x, 1 - ε < surv μ h x := by
  have : IsProbabilityMeasure (μ.map h) :=
    ⟨by rw [Measure.map_apply hh MeasurableSet.univ]; simp⟩
  have ht := tendsto_cdf_atBot (μ.map h)
  obtain ⟨x, hx⟩ := ((tendsto_order.1 ht).2 ε hε).exists
  refine ⟨x, ?_⟩
  rw [surv_eq_one_sub_cdf μ hh]
  rw [cdf_eq_real, map_measureReal_apply hh measurableSet_Iic] at hx
  have : h ⁻¹' Iic x = {ω | h ω ≤ x} := rfl
  rw [this] at hx
  linarith

/-- The probability integral transform: `P(S(h) < u) = u` for `u` in `(0, 1]`. -/
theorem measure_surv_lt (hh : Measurable h) (hcont : Continuous (surv μ h)) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) : μ {ω | surv μ h (h ω) < u} = ENNReal.ofReal u := by
  by_cases hall : ∀ x, surv μ h x < u
  · -- the survival function is below `u` everywhere, so `u = 1`
    have hu : u = 1 := by
      by_contra hne
      have hlt : u < 1 := lt_of_le_of_ne hu1 hne
      obtain ⟨x, hx⟩ := exists_surv_gt μ hh (ε := 1 - u) (by linarith)
      have := hall x
      linarith
    have : {ω | surv μ h (h ω) < u} = univ := by
      ext ω; simp [hall (h ω)]
    rw [this, hu]; simp
  · obtain ⟨x₀, hx₀⟩ := not_forall.1 hall
    have hx₀ : u ≤ surv μ h x₀ := not_lt.1 hx₀
    obtain ⟨x₁, hx₁⟩ := exists_surv_lt μ hh hu0
    set A : Set ℝ := {x | surv μ h x < u} with hA
    have hAne : A.Nonempty := ⟨x₁, hx₁⟩
    have hbdd : BddBelow A := by
      refine ⟨x₀, fun a ha => ?_⟩
      by_contra hlt
      have := surv_antitone μ h (not_le.1 hlt).le
      have ha' : surv μ h a < u := ha
      linarith
    set y : ℝ := sInf A with hy
    have hgt : ∀ x, y < x → surv μ h x < u := by
      intro x hx
      obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hAne hx
      have ha' : surv μ h a < u := ha
      exact (surv_antitone μ h hax.le).trans_lt ha'
    have hynot : ¬ surv μ h y < u := by
      intro hlt
      have hopen : IsOpen A := isOpen_lt hcont continuous_const
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen y hlt
      have hmem : y - ε / 2 ∈ A := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq]
        rw [abs_lt]; constructor <;> linarith
      have := csInf_le hbdd hmem
      linarith
    have hyle : surv μ h y ≤ u := by
      by_contra hlt
      have hlt : u < surv μ h y := not_le.1 hlt
      have hopen : IsOpen {x | u < surv μ h x} := isOpen_lt continuous_const hcont
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen y hlt
      have hmem : y + ε / 2 ∈ {x | u < surv μ h x} := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq]
        rw [abs_lt]; constructor <;> linarith
      have h1 : u < surv μ h (y + ε / 2) := hmem
      have h2 := hgt (y + ε / 2) (by linarith)
      linarith
    have hyu : surv μ h y = u := le_antisymm hyle (not_lt.1 hynot)
    have hset : {ω | surv μ h (h ω) < u} = {ω | y < h ω} := by
      ext ω
      constructor
      · intro hω
        have hω' : surv μ h (h ω) < u := hω
        by_contra hle
        have hle' : h ω ≤ y := not_lt.1 hle
        have := surv_antitone μ h hle'
        linarith
      · intro hω
        exact hgt _ hω
    rw [hset, ← ofReal_surv, hyu]

/-- The survival function is positive at `h`, almost surely. -/
theorem measure_surv_eq_zero (hh : Measurable h) (hcont : Continuous (surv μ h)) :
    μ {ω | surv μ h (h ω) = 0} = 0 := by
  set Z : Set Ω := {ω | surv μ h (h ω) = 0} with hZ
  have hle : ∀ u : ℝ, 0 < u → u ≤ 1 → μ.real Z ≤ u := by
    intro u hu0 hu1
    have hsub : Z ⊆ {ω | surv μ h (h ω) < u} := by
      intro ω hω
      have hω' : surv μ h (h ω) = 0 := hω
      show surv μ h (h ω) < u
      rw [hω']; exact hu0
    have := measure_mono (μ := μ) hsub
    rw [measure_surv_lt μ hh hcont hu0 hu1] at this
    exact ENNReal.toReal_le_of_le_ofReal hu0.le this
  have hc0 : μ.real Z = 0 := by
    by_contra hne
    have hpos : 0 < μ.real Z := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have := hle (min (μ.real Z / 2) 1) (lt_min (by linarith) one_pos) (min_le_right _ _)
    have h2 := min_le_left (μ.real Z / 2) 1
    linarith
  exact (measureReal_eq_zero_iff (measure_ne_top μ Z)).1 hc0

theorem measure_surv_window (hh : Measurable h) (hcont : Continuous (surv μ h)) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    μ {ω | 0 < surv μ h (h ω) ∧ surv μ h (h ω) < u} = ENNReal.ofReal u := by
  apply le_antisymm
  · rw [← measure_surv_lt μ hh hcont hu0 hu1]
    exact measure_mono fun ω hω => hω.2
  · rw [← measure_surv_lt μ hh hcont hu0 hu1]
    have hsub : {ω | surv μ h (h ω) < u} ⊆
        {ω | 0 < surv μ h (h ω) ∧ surv μ h (h ω) < u} ∪ {ω | surv μ h (h ω) = 0} := by
      intro ω hω
      have hω' : surv μ h (h ω) < u := hω
      rcases (surv_nonneg μ h (h ω)).eq_or_lt with h0 | hpos
      · right; exact h0.symm
      · left; exact ⟨hpos, hω'⟩
    calc μ {ω | surv μ h (h ω) < u}
        ≤ μ ({ω | 0 < surv μ h (h ω) ∧ surv μ h (h ω) < u} ∪ {ω | surv μ h (h ω) = 0}) :=
          measure_mono hsub
      _ ≤ μ {ω | 0 < surv μ h (h ω) ∧ surv μ h (h ω) < u} + μ {ω | surv μ h (h ω) = 0} :=
          measure_union_le _ _
      _ = μ {ω | 0 < surv μ h (h ω) ∧ surv μ h (h ω) < u} := by
          rw [measure_surv_eq_zero μ hh hcont, add_zero]

/-- The exponential clock of `h`: `-log S(h)`. -/
noncomputable def survClock (ω : Ω) : ℝ := -Real.log (surv μ h (h ω))

theorem survClock_set {t : ℝ} (ht : 0 ≤ t) :
    {ω | t < survClock μ (h := h) ω} =
      {ω | 0 < surv μ h (h ω) ∧ surv μ h (h ω) < Real.exp (-t)} := by
  ext ω
  have hs := surv_nonneg μ h (h ω)
  show t < -Real.log (surv μ h (h ω)) ↔ _
  constructor
  · intro hω
    have hne : surv μ h (h ω) ≠ 0 := by
      intro h0
      rw [h0, Real.log_zero] at hω
      linarith
    have hpos : 0 < surv μ h (h ω) := lt_of_le_of_ne hs (Ne.symm hne)
    refine ⟨hpos, ?_⟩
    rw [← Real.log_lt_iff_lt_exp hpos]
    linarith
  · rintro ⟨hpos, hlt⟩
    rw [← Real.log_lt_iff_lt_exp hpos] at hlt
    linarith

theorem survClock_survival (hh : Measurable h) (hcont : Continuous (surv μ h)) (t : ℝ)
    (ht : 0 ≤ t) : μ {ω | t < survClock μ (h := h) ω} = ENNReal.ofReal (Real.exp (-t)) := by
  rw [survClock_set μ ht]
  exact measure_surv_window μ hh hcont (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith))

theorem measurable_survClock (hh : Measurable h) (hcont : Continuous (surv μ h)) :
    Measurable (survClock μ (h := h)) :=
  (Real.measurable_log.comp (hcont.measurable.comp hh)).neg

end Survival

/-- The clock identity for a random time `h` with continuous survival function. -/
theorem clock_identity_survival {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (h : Ω → ℝ) (hh : Measurable h)
    (hcont : Continuous fun x : ℝ => μ.real {ω | x < h ω})
    (φ : Ω → ℝ) (hφ : MemLp φ 2 μ) :
    MemLp (fun ω => φ ω - (∫ ω' in {ω' | h ω < h ω'}, φ ω' ∂μ) / μ.real {ω' | h ω < h ω'}) 2 μ ∧
    ∫ ω, (φ ω - (∫ ω' in {ω' | h ω < h ω'}, φ ω' ∂μ) / μ.real {ω' | h ω < h ω'}) ^ 2 ∂μ
      = ∫ ω, φ ω ^ 2 ∂μ - (∫ ω, φ ω ∂μ) ^ 2 := by
  have hcont' : Continuous (surv μ h) := hcont
  have hη : Measurable (survClock μ (h := h)) := measurable_survClock μ hh hcont'
  obtain ⟨hmem, hint⟩ := clock_identity μ (survClock μ (h := h)) hη
    (survClock_survival μ hh hcont') φ hφ
  -- the two centring terms agree almost surely
  have key : ∀ᵐ ω ∂μ,
      φ ω - Real.exp (survClock μ (h := h) ω) *
          ∫ ω' in {ω' | survClock μ (h := h) ω < survClock μ (h := h) ω'}, φ ω' ∂μ
        = φ ω - (∫ ω' in {ω' | h ω < h ω'}, φ ω' ∂μ) / μ.real {ω' | h ω < h ω'} := by
    have hZ : ∀ᵐ ω ∂μ, ω ∉ {ω | surv μ h (h ω) = 0} :=
      compl_mem_ae_iff.2 (measure_surv_eq_zero μ hh hcont')
    filter_upwards [hZ] with ω hω
    have hne : surv μ h (h ω) ≠ 0 := hω
    have hpos : 0 < surv μ h (h ω) := lt_of_le_of_ne (surv_nonneg μ h _) (Ne.symm hne)
    have hle1 : surv μ h (h ω) ≤ 1 := surv_le_one μ h _
    have ht : 0 ≤ survClock μ (h := h) ω := by
      show 0 ≤ -Real.log (surv μ h (h ω))
      have := Real.log_nonpos hpos.le hle1
      linarith
    have hexp : Real.exp (-(survClock μ (h := h) ω)) = surv μ h (h ω) := by
      show Real.exp (-(-Real.log (surv μ h (h ω)))) = _
      rw [neg_neg, Real.exp_log hpos]
    have hexp' : Real.exp (survClock μ (h := h) ω) = (surv μ h (h ω))⁻¹ := by
      rw [← hexp, ← Real.exp_neg, neg_neg]
    -- the two events
    set A1 : Set Ω := {ω' | survClock μ (h := h) ω < survClock μ (h := h) ω'} with hA1
    set A2 : Set Ω := {ω' | h ω < h ω'} with hA2
    have hA1eq : A1 = {ω' | 0 < surv μ h (h ω') ∧ surv μ h (h ω') < surv μ h (h ω)} := by
      rw [hA1, survClock_set μ ht, hexp]
    have hsub : A1 ⊆ A2 := by
      intro ω' hω'
      rw [hA1eq] at hω'
      have hlt : surv μ h (h ω') < surv μ h (h ω) := hω'.2
      show h ω < h ω'
      by_contra hle
      have := surv_antitone μ h (not_lt.1 hle)
      linarith
    have hμ1 : μ A1 = ENNReal.ofReal (surv μ h (h ω)) := by
      rw [hA1eq]; exact measure_surv_window μ hh hcont' hpos hle1
    have hμ2 : μ A2 = ENNReal.ofReal (surv μ h (h ω)) := (ofReal_surv μ h (h ω)).symm
    have hmeas1 : MeasurableSet A1 := measurableSet_lt measurable_const hη
    have hae : A1 =ᵐ[μ] A2 :=
      ae_eq_of_subset_of_measure_ge hsub (by rw [hμ1, hμ2]) hmeas1.nullMeasurableSet
        (measure_ne_top μ _)
    have hintset : ∫ ω' in A1, φ ω' ∂μ = ∫ ω' in A2, φ ω' ∂μ := setIntegral_congr_set hae
    have hreal : μ.real A2 = surv μ h (h ω) := rfl
    rw [hintset, hexp', hreal]
    ring
  refine ⟨hmem.ae_eq key, ?_⟩
  rw [← hint]
  refine integral_congr_ae ?_
  filter_upwards [key] with ω hω
  rw [hω]

end PhyloLean
