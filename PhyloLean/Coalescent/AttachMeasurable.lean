import PhyloLean.Coalescent.Measurability

/-!
# Measurability of the attachment point
-/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem measurable_lineageRing (Λ : ℝ ≃o ℝ) (C : Finset ι) :
    Measurable fun x : Gen ι × ℝ × (Finset ι → ℝ) => lineageRing Λ x.1 x.2.1 x.2.2 C := by
  have h1 : Measurable fun x : Gen ι × ℝ × (Finset ι → ℝ) => birth x.1 C x.2.1 :=
    (measurable_birth C).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun x : Gen ι × ℝ × (Finset ι → ℝ) => x.2.2 C :=
    (measurable_pi_apply C).comp (measurable_snd.comp measurable_snd)
  exact Measurable.ring Λ h1 h2

theorem measurableSet_lineageOk (Λ : ℝ ≃o ℝ) (U C : Finset ι) :
    MeasurableSet {x : Gen ι × ℝ × (Finset ι → ℝ) | LineageOk Λ U x.1 x.2.1 x.2.2 C} := by
  have hU : MeasurableSet {x : Gen ι × ℝ × (Finset ι → ℝ) |
      Unmerged U x.1 C (lineageRing Λ x.1 x.2.1 x.2.2 C)} := by
    have : {x : Gen ι × ℝ × (Finset ι → ℝ) | Unmerged U x.1 C (lineageRing Λ x.1 x.2.1 x.2.2 C)}
        = ⋂ i ∈ C, ⋂ j ∈ U \ C,
          {x : Gen ι × ℝ × (Finset ι → ℝ) | lineageRing Λ x.1 x.2.1 x.2.2 C < x.1 i j} := by
      ext x
      simp only [Unmerged, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [this]
    refine MeasurableSet.biInter (Set.to_countable _) fun i _ =>
      MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
    exact measurableSet_lt (measurable_lineageRing Λ C)
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst))
  have : {x : Gen ι × ℝ × (Finset ι → ℝ) | LineageOk Λ U x.1 x.2.1 x.2.2 C}
      = {_x : Gen ι × ℝ × (Finset ι → ℝ) | C ⊆ U ∧ C.Nonempty} ∩
        {x | Unmerged U x.1 C (lineageRing Λ x.1 x.2.1 x.2.2 C)} := by
    ext x
    simp only [LineageOk, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
  rw [this]
  exact (MeasurableSet.const _).inter hU

/-- The attachment point is a measurable function of the genealogy, the starting height and the
clocks. -/
theorem measurable_attachAlarm (Λ : ℝ ≃o ℝ) (U : Finset ι) :
    Measurable fun x : Gen ι × ℝ × (Finset ι → ℝ) => attachAlarm Λ U x.1 x.2.1 x.2.2 := by
  unfold attachAlarm
  exact measurable_firstAlarm (X := Gen ι × ℝ × (Finset ι → ℝ)) (K := Finset ι)
    (ok := fun x C => LineageOk Λ U x.1 x.2.1 x.2.2 C)
    (τ := fun x C => lineageRing Λ x.1 x.2.1 x.2.2 C)
    (fun C => measurableSet_lineageOk Λ U C) (fun C => measurable_lineageRing Λ C) _ _

end PhyloLean
