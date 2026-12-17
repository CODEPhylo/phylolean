import PhyloLean.Coalescent.AttachRestart
import PhyloLean.Probability.ClockSurvival

/-!
# The variance on a fibre

`attach_clock_identity`: for a function of the attachment point of a subtree, the variance equals the
mean square of the difference between the function and its mean over attachments above the current
height. This is the one-clock identity on a fibre of the heat-bath move.
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local irreducible] attachAlarm in
theorem measurable_attachAlarm_clocks (Λ : ℝ ≃o ℝ) (U : Finset ι) (R : Gen ι) (t : ℝ) :
    Measurable (attachAlarm Λ U R t) := by
  have h0 : Measurable fun E : Finset ι → ℝ => ((R, t, E) : Gen ι × ℝ × (Finset ι → ℝ)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  exact (measurable_attachAlarm Λ U).comp h0

/-- Memorylessness of the attachment point, as an identity of laws. -/
theorem attach_restrict_map {Λ : ℝ ≃o ℝ} (U : Finset ι) (hU : U.Nonempty) (R : Gen ι)
    (t x : ℝ) :
    ((clocks (Finset ι)).restrict {E | x < (attachAlarm Λ U R t E).1}).map (attachAlarm Λ U R t)
      = ENNReal.ofReal (Real.exp (-attachHazard Λ U R t x))
        • (clocks (Finset ι)).map (attachAlarm Λ U R (max t x)) := by
  have hm := measurable_attachAlarm_clocks Λ U R t
  have hm' := measurable_attachAlarm_clocks Λ U R (max t x)
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), smul_apply,
    Measure.map_apply hm' hs]
  have key := lintegral_attach_restart (Λ := Λ) U hU R t x (G := s.indicator 1)
    (measurable_one.indicator hs)
  have hL : (fun E => {E | x < (attachAlarm Λ U R t E).1}.indicator
      (fun E => s.indicator (1 : ℝ × Finset ι → ℝ≥0∞) (attachAlarm Λ U R t E)) E)
      = (attachAlarm Λ U R t ⁻¹' s ∩ {E | x < (attachAlarm Λ U R t E).1}).indicator 1 := by
    funext E
    by_cases h1 : x < (attachAlarm Λ U R t E).1 <;> by_cases h2 : attachAlarm Λ U R t E ∈ s <;>
      simp [Set.indicator, h1, h2]
  have hR : (fun E => s.indicator (1 : ℝ × Finset ι → ℝ≥0∞)
      (attachAlarm Λ U R (max t x) E)) = (attachAlarm Λ U R (max t x) ⁻¹' s).indicator 1 := by
    funext E
    by_cases h2 : attachAlarm Λ U R (max t x) E ∈ s <;> simp [Set.indicator, h2]
  rw [hL, hR, lintegral_indicator_one ((hm hs).inter
      (measurableSet_lt measurable_const hm.fst)), lintegral_indicator_one (hm' hs)] at key
  exact key

/-- The probability that the subtree has not attached by height `x`. -/
theorem clocks_attach_gt {Λ : ℝ ≃o ℝ} (U : Finset ι) (hU : U.Nonempty) (R : Gen ι)
    (t x : ℝ) :
    clocks (Finset ι) {E | x < (attachAlarm Λ U R t E).1}
      = ENNReal.ofReal (Real.exp (-attachHazard Λ U R t x)) := by
  have h : ((clocks (Finset ι)).restrict {E | x < (attachAlarm Λ U R t E).1}).map
      (attachAlarm Λ U R t) Set.univ = (ENNReal.ofReal (Real.exp (-attachHazard Λ U R t x))
        • (clocks (Finset ι)).map (attachAlarm Λ U R (max t x))) Set.univ := by
    rw [attach_restrict_map U hU R t x]
  rw [Measure.map_apply (measurable_attachAlarm_clocks Λ U R t) MeasurableSet.univ, smul_apply,
    Measure.map_apply (measurable_attachAlarm_clocks Λ U R (max t x)) MeasurableSet.univ] at h
  simpa using h

/-- The variance on a fibre. -/
theorem attach_clock_identity {Λ : ℝ ≃o ℝ} (U : Finset ι) (hU : U.Nonempty) (R : Gen ι)
    (t : ℝ) (ψ : ℝ × Finset ι → ℝ) (hψ : Measurable ψ)
    (hL2 : MemLp (fun E => ψ (attachAlarm Λ U R t E)) 2 (clocks (Finset ι))) :
    ∫ E, (ψ (attachAlarm Λ U R t E)
        - ∫ E', ψ (attachAlarm Λ U R (max t (attachAlarm Λ U R t E).1) E') ∂clocks (Finset ι)) ^ 2
        ∂clocks (Finset ι)
      = ∫ E, ψ (attachAlarm Λ U R t E) ^ 2 ∂clocks (Finset ι)
        - (∫ E, ψ (attachAlarm Λ U R t E) ∂clocks (Finset ι)) ^ 2 := by
  set μ := clocks (Finset ι) with hμ
  let h : (Finset ι → ℝ) → ℝ := fun E => (attachAlarm Λ U R t E).1
  have hh : Measurable h := (measurable_attachAlarm_clocks Λ U R t).fst
  have hsurv : ∀ x, μ.real {E | x < h E} = Real.exp (-attachHazard Λ U R t x) := by
    intro x
    rw [Measure.real, clocks_attach_gt U hU R t x, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hcont : Continuous fun x : ℝ => μ.real {E | x < h E} := by
    have : (fun x : ℝ => μ.real {E | x < h E}) = fun x => Real.exp (-attachHazard Λ U R t x) :=
      funext hsurv
    rw [this]
    exact Real.continuous_exp.comp (continuous_attachHazard Λ U R t).neg
  have main := (clock_identity_survival μ h hh hcont _ hL2).2
  rw [← main]
  refine integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
  have hrestart : ∫ E' in {E' | h E < h E'}, ψ (attachAlarm Λ U R t E') ∂μ
      = Real.exp (-attachHazard Λ U R t (h E))
        * ∫ E', ψ (attachAlarm Λ U R (max t (h E)) E') ∂μ := by
    have e1 : ∫ E' in {E' | h E < h E'}, ψ (attachAlarm Λ U R t E') ∂μ
        = ∫ y, ψ y ∂((μ.restrict {E' | h E < h E'}).map (attachAlarm Λ U R t)) :=
      (integral_map (measurable_attachAlarm_clocks Λ U R t).aemeasurable
        hψ.aestronglyMeasurable).symm
    rw [e1, attach_restrict_map U hU R t (h E), integral_smul_measure,
      integral_map (measurable_attachAlarm_clocks Λ U R _).aemeasurable hψ.aestronglyMeasurable,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  simp only
  rw [hrestart, hsurv (h E), mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

end PhyloLean
