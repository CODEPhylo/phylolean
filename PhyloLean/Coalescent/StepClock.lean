import PhyloLean.Coalescent.Restart
import PhyloLean.Probability.ClockSurvival

/-!
# The variance carried by one coalescence

`step_clock_identity`: for a function of the state after the first coalescence, the variance equals
the mean square of the difference between the function and its mean given that no coalescence has
happened up to that height. This is the contribution of one node in the lemma "variance as a sum
over nodes", and it is where the one-clock identity enters.
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local irreducible] step in
theorem measurable_step_clocks (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    Measurable (step Λ 𝒜 T t₀) := by
  have h0 : Measurable fun E : Sym2 (Finset ι) → ℝ =>
      ((T, t₀, E) : Gen ι × ℝ × (Sym2 (Finset ι) → ℝ)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  exact (measurable_step Λ 𝒜).comp h0

attribute [local irreducible] firstPair in
theorem measurable_firstPair_clocks (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    Measurable (firstPair Λ 𝒜 T t₀) := by
  have h0 : Measurable fun E : Sym2 (Finset ι) → ℝ =>
      ((T, t₀, E) : Gen ι × ℝ × (Sym2 (Finset ι) → ℝ)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  exact (measurable_firstPair Λ 𝒜).comp h0

open Classical in
/-- The hazard of a coalescence accumulated by height `x`: the total time, measured by `Λ`, for
which pairs of lineages have been present. -/
noncomputable def pairHazard (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ x : ℝ) : ℝ :=
  ∑ p ∈ Finset.univ.filter (IsPair 𝒜), max (Λ x - Λ (pairStart T t₀ p)) 0

theorem continuous_pairHazard (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    Continuous fun x => pairHazard Λ 𝒜 T t₀ x := by
  unfold pairHazard
  refine continuous_finsetSum _ fun p _ =>
    (Λ.continuous.sub continuous_const).max continuous_const

/-- Memorylessness at the first coalescence, as an identity of laws of the next state. -/
theorem step_restrict_map {Λ : ℝ ≃o ℝ} (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ x : ℝ)
    (hpair : ∃ p, IsPair 𝒜 p) :
    ((clocks (Sym2 (Finset ι))).restrict {E | x < (firstPair Λ 𝒜 T t₀ E).1}).map (step Λ 𝒜 T t₀)
      = ENNReal.ofReal (Real.exp (-pairHazard Λ 𝒜 T t₀ x))
        • (clocks (Sym2 (Finset ι))).map (step Λ 𝒜 T (max t₀ x)) := by
  have hm := measurable_step_clocks Λ 𝒜 T t₀
  have hm' := measurable_step_clocks Λ 𝒜 T (max t₀ x)
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), smul_apply,
    Measure.map_apply hm' hs]
  have key := lintegral_step_restart (Λ := Λ) 𝒜 T t₀ x hpair (G := s.indicator 1)
    (measurable_one.indicator hs)
  have hL : (fun E => {E | x < (firstPair Λ 𝒜 T t₀ E).1}.indicator
      (fun E => s.indicator (1 : Finset (Finset ι) × Gen ι × ℝ → ℝ≥0∞) (step Λ 𝒜 T t₀ E)) E)
      = (step Λ 𝒜 T t₀ ⁻¹' s ∩ {E | x < (firstPair Λ 𝒜 T t₀ E).1}).indicator 1 := by
    funext E
    by_cases h1 : x < (firstPair Λ 𝒜 T t₀ E).1 <;> by_cases h2 : step Λ 𝒜 T t₀ E ∈ s <;>
      simp [Set.indicator, h1, h2]
  have hR : (fun E => s.indicator (1 : Finset (Finset ι) × Gen ι × ℝ → ℝ≥0∞)
      (step Λ 𝒜 T (max t₀ x) E)) = (step Λ 𝒜 T (max t₀ x) ⁻¹' s).indicator 1 := by
    funext E
    by_cases h2 : step Λ 𝒜 T (max t₀ x) E ∈ s <;> simp [Set.indicator, h2]
  rw [hL, hR, lintegral_indicator_one ((hm hs).inter
      (measurableSet_lt measurable_const (measurable_firstPair_clocks Λ 𝒜 T t₀).fst)),
    lintegral_indicator_one (hm' hs)] at key
  rw [key]
  rfl

/-- The probability that nothing has merged by height `x`. -/
theorem clocks_firstPair_gt {Λ : ℝ ≃o ℝ} (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ x : ℝ)
    (hpair : ∃ p, IsPair 𝒜 p) :
    clocks (Sym2 (Finset ι)) {E | x < (firstPair Λ 𝒜 T t₀ E).1}
      = ENNReal.ofReal (Real.exp (-pairHazard Λ 𝒜 T t₀ x)) := by
  have h : ((clocks (Sym2 (Finset ι))).restrict {E | x < (firstPair Λ 𝒜 T t₀ E).1}).map
      (step Λ 𝒜 T t₀) Set.univ = (ENNReal.ofReal (Real.exp (-pairHazard Λ 𝒜 T t₀ x))
        • (clocks (Sym2 (Finset ι))).map (step Λ 𝒜 T (max t₀ x))) Set.univ := by
    rw [step_restrict_map 𝒜 T t₀ x hpair]
  rw [Measure.map_apply (measurable_step_clocks Λ 𝒜 T t₀) MeasurableSet.univ, smul_apply,
    Measure.map_apply (measurable_step_clocks Λ 𝒜 T (max t₀ x)) MeasurableSet.univ] at h
  simpa using h

/-- The variance carried by one coalescence. -/
theorem step_clock_identity {Λ : ℝ ≃o ℝ} (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (hpair : ∃ p, IsPair 𝒜 p) (ψ : Finset (Finset ι) × Gen ι × ℝ → ℝ) (hψ : Measurable ψ)
    (hL2 : MemLp (fun E => ψ (step Λ 𝒜 T t₀ E)) 2 (clocks (Sym2 (Finset ι)))) :
    ∫ E, (ψ (step Λ 𝒜 T t₀ E)
        - ∫ E', ψ (step Λ 𝒜 T (max t₀ (firstPair Λ 𝒜 T t₀ E).1) E') ∂clocks (Sym2 (Finset ι))) ^ 2
        ∂clocks (Sym2 (Finset ι))
      = ∫ E, ψ (step Λ 𝒜 T t₀ E) ^ 2 ∂clocks (Sym2 (Finset ι))
        - (∫ E, ψ (step Λ 𝒜 T t₀ E) ∂clocks (Sym2 (Finset ι))) ^ 2 := by
  set μ := clocks (Sym2 (Finset ι)) with hμ
  let h : (Sym2 (Finset ι) → ℝ) → ℝ := fun E => (firstPair Λ 𝒜 T t₀ E).1
  have hh : Measurable h := (measurable_firstPair_clocks Λ 𝒜 T t₀).fst
  have hsurv : ∀ x, μ.real {E | x < h E} = Real.exp (-pairHazard Λ 𝒜 T t₀ x) := by
    intro x
    rw [Measure.real, clocks_firstPair_gt 𝒜 T t₀ x hpair,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hcont : Continuous fun x : ℝ => μ.real {E | x < h E} := by
    have : (fun x : ℝ => μ.real {E | x < h E}) = fun x => Real.exp (-pairHazard Λ 𝒜 T t₀ x) :=
      funext hsurv
    rw [this]
    exact Real.continuous_exp.comp (continuous_pairHazard Λ 𝒜 T t₀).neg
  have main := (clock_identity_survival μ h hh hcont _ hL2).2
  rw [← main]
  refine integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
  -- the conditional mean given no coalescence up to the height reached is the restarted mean
  have hrestart : ∫ E' in {E' | h E < h E'}, ψ (step Λ 𝒜 T t₀ E') ∂μ
      = Real.exp (-pairHazard Λ 𝒜 T t₀ (h E))
        * ∫ E', ψ (step Λ 𝒜 T (max t₀ (h E)) E') ∂μ := by
    have e1 : ∫ E' in {E' | h E < h E'}, ψ (step Λ 𝒜 T t₀ E') ∂μ
        = ∫ y, ψ y ∂((μ.restrict {E' | h E < h E'}).map (step Λ 𝒜 T t₀)) :=
      (integral_map (measurable_step_clocks Λ 𝒜 T t₀).aemeasurable
        hψ.aestronglyMeasurable).symm
    rw [e1, step_restrict_map 𝒜 T t₀ (h E) hpair, integral_smul_measure,
      integral_map (measurable_step_clocks Λ 𝒜 T _).aemeasurable hψ.aestronglyMeasurable,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  simp only
  rw [hrestart, hsurv (h E), mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

end PhyloLean
