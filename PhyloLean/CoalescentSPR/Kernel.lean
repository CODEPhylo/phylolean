import PhyloLean.CoalescentSPR.Chain
import Mathlib.Probability.Kernel.Basic

/-!
# The chain as a Markov kernel

`stepKernel Λ t₀` is the transition kernel of the coalescent subtree prune and regraft on time-trees:
each of the `2n - 2` slots has probability `1/(2n - 2)`; a slot that is a subtree is reattached by
the rule of the move. Integration against it is the operator `stepOp` of `Chain.lean`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean.CoalescentSPR

open PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability of each slot. -/
noncomputable def slotProb (ι : Type*) [Fintype ι] : ℝ := 1 / (2 * (Fintype.card ι : ℝ) - 2)

/-- The probability of staying put because the chosen slot is not a subtree. It is zero when the
time-tree has all `2n - 2` of its non-root subtrees. -/
noncomputable def stay (G : Gen ι) : ℝ := 1 - slotProb ι * ∑ B ∈ properSets ι, ind B G

open Classical in
/-- The law of the time-tree after the coalescent SPR move of `B`; the zero measure when `B` is not a
subtree. -/
noncomputable def moveMeasure (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (B : Finset ι) (G : Gen ι) : Measure (Gen ι) :=
  if IsCluster Finset.univ G B then
    (clocks (Finset ι)).map (reattach Λ Finset.univ B G (birth G B t₀))
  else 0

/-- The law of the next state from `G`. -/
noncomputable def stepMeasure (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (G : Gen ι) : Measure (Gen ι) :=
  ENNReal.ofReal (slotProb ι) • ∑ B ∈ properSets ι, moveMeasure Λ t₀ B G
    + ENNReal.ofReal (stay G) • Measure.dirac G

theorem slotProb_pos (hn : 2 ≤ Fintype.card ι) : 0 < slotProb ι := by
  have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  unfold slotProb
  exact one_div_pos.2 (by linarith)

theorem stay_nonneg (hn : 2 ≤ Fintype.card ι) (G : Gen ι) : 0 ≤ stay G := by
  have h := sum_ind_le (by omega) G
  have hc : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) - 2 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  unfold stay slotProb
  rw [sub_nonneg, one_div, inv_mul_le_iff₀ hc, mul_one]
  exact h

theorem measurable_stay : Measurable (stay (ι := ι)) := by
  unfold stay
  exact measurable_const.sub ((Finset.measurable_sum _ fun B _ => measurable_ind B).const_mul _)

attribute [local irreducible] reattach in
theorem measurable_reattach_birth (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (B : Finset ι) :
    Measurable fun q : Gen ι × (Finset ι → ℝ) =>
      reattach Λ Finset.univ B q.1 (birth q.1 B t₀) q.2 := by
  have h0 : Measurable fun q : Gen ι × (Finset ι → ℝ) =>
      ((q.1, birth q.1 B t₀, q.2) : Gen ι × ℝ × (Finset ι → ℝ)) := by
    have hb : Measurable fun q : Gen ι × (Finset ι → ℝ) => birth q.1 B t₀ := by
      have h1 : Measurable fun q : Gen ι × (Finset ι → ℝ) => ((q.1, t₀) : Gen ι × ℝ) :=
        measurable_fst.prodMk measurable_const
      exact (measurable_birth B).comp h1
    exact measurable_fst.prodMk (hb.prodMk measurable_snd)
  exact (measurable_reattach Λ Finset.univ B).comp h0

instance (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (B : Finset ι) (G : Gen ι) : IsFiniteMeasure (moveMeasure Λ t₀ B G) := by
  classical
  unfold moveMeasure
  split_ifs
  · exact ⟨by rw [Measure.map_apply (measurable_reattach_clocks Λ _ B G _) MeasurableSet.univ]
              simp⟩
  · infer_instance

open Classical in
theorem lintegral_moveMeasure (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (B : Finset ι) (G : Gen ι) {f : Gen ι → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂moveMeasure Λ t₀ B G = if IsCluster Finset.univ G B then
      ∫⁻ E, f (reattach Λ Finset.univ B G (birth G B t₀) E) ∂clocks (Finset ι) else 0 := by
  unfold moveMeasure
  split_ifs
  · exact lintegral_map hf (measurable_reattach_clocks Λ _ B G _)
  · exact lintegral_zero_measure _

theorem measurable_lintegral_moveMeasure (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (B : Finset ι) {f : Gen ι → ℝ≥0∞}
    (hf : Measurable f) : Measurable fun G => ∫⁻ x, f x ∂moveMeasure Λ t₀ B G := by
  classical
  simp_rw [lintegral_moveMeasure Λ t₀ B _ hf]
  exact Measurable.ite (measurableSet_isCluster _ B)
    (hf.comp (measurable_reattach_birth Λ t₀ B)).lintegral_prod_right' measurable_const

theorem lintegral_stepMeasure (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (G : Gen ι) {f : Gen ι → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂stepMeasure Λ t₀ G
      = ENNReal.ofReal (slotProb ι) * ∑ B ∈ properSets ι, ∫⁻ x, f x ∂moveMeasure Λ t₀ B G
        + ENNReal.ofReal (stay G) * f G := by
  unfold stepMeasure
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_finsetSum_measure,
    lintegral_smul_measure, lintegral_dirac' _ hf]
  simp [smul_eq_mul]

theorem measurable_lintegral_stepMeasure (Λ : ℝ ≃o ℝ) (t₀ : ℝ) {f : Gen ι → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun G => ∫⁻ x, f x ∂stepMeasure Λ t₀ G := by
  simp_rw [lintegral_stepMeasure Λ t₀ _ hf]
  exact ((Finset.measurable_sum _ fun B _ =>
    measurable_lintegral_moveMeasure Λ t₀ B hf).const_mul _).add
    ((ENNReal.measurable_ofReal.comp measurable_stay).mul hf)

/-- The transition kernel of the coalescent subtree prune and regraft. -/
noncomputable def stepKernel (Λ : ℝ ≃o ℝ) (t₀ : ℝ) : Kernel (Gen ι) (Gen ι) where
  toFun := stepMeasure Λ t₀
  measurable' := Measure.measurable_of_measurable_coe _ fun A hA => by
    have h := measurable_lintegral_stepMeasure (ι := ι) Λ t₀
      (measurable_const.indicator hA : Measurable (A.indicator fun _ => (1 : ℝ≥0∞)))
    simpa [lintegral_indicator hA] using h

theorem stepKernel_apply (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (G : Gen ι) : stepKernel Λ t₀ G = stepMeasure Λ t₀ G := rfl

open Classical in
theorem moveMeasure_univ (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (B : Finset ι) (G : Gen ι) :
    moveMeasure Λ t₀ B G Set.univ = ENNReal.ofReal (ind B G) := by
  unfold moveMeasure ind
  split_ifs
  · rw [Measure.map_apply (measurable_reattach_clocks Λ _ B G _) MeasurableSet.univ]; simp
  · simp

theorem stepMeasure_univ (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (hn : 2 ≤ Fintype.card ι) (G : Gen ι) :
    stepMeasure Λ t₀ G Set.univ = 1 := by
  have h := lintegral_stepMeasure Λ t₀ G (f := fun _ => 1) measurable_const
  simp only [lintegral_one, mul_one] at h
  rw [h]
  simp_rw [moveMeasure_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg fun B _ => ind_nonneg B G,
    ← ENNReal.ofReal_mul (slotProb_pos hn).le,
    ← ENNReal.ofReal_add (mul_nonneg (slotProb_pos hn).le
      (Finset.sum_nonneg fun B _ => ind_nonneg B G)) (stay_nonneg hn G)]
  unfold stay
  simp

theorem isMarkovKernel_stepKernel (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (hn : 2 ≤ Fintype.card ι) :
    IsMarkovKernel (stepKernel (ι := ι) Λ t₀) :=
  ⟨fun G => ⟨stepMeasure_univ Λ t₀ hn G⟩⟩

/-! ### Integration against the kernel is the operator -/

open Classical in
theorem integral_moveMeasure (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (B : Finset ι) (G : Gen ι) {f : Gen ι → ℝ} (hf : BM f) :
    ∫ x, f x ∂moveMeasure Λ t₀ B G = ind B G * kf Λ t₀ f B G := by
  unfold moveMeasure ind
  split_ifs
  · rw [integral_map (measurable_reattach_clocks Λ _ B G _).aemeasurable
      hf.1.aestronglyMeasurable, one_mul]
    rfl
  · simp

theorem integral_stepMeasure (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (hn : 2 ≤ Fintype.card ι) (G : Gen ι) {f : Gen ι → ℝ}
    (hf : BM f) : ∫ x, f x ∂stepMeasure Λ t₀ G = stepOp Λ t₀ f G := by
  have : IsProbabilityMeasure (stepMeasure Λ t₀ G) := ⟨stepMeasure_univ Λ t₀ hn G⟩
  have hi := hf.integrable (stepMeasure Λ t₀ G)
  unfold stepMeasure at hi ⊢
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure, integral_smul_measure,
    integral_smul_measure, integral_finsetSum_measure fun B _ => hf.integrable _,
    integral_dirac' _ _ hf.1.stronglyMeasurable,
    ENNReal.toReal_ofReal (slotProb_pos hn).le, ENNReal.toReal_ofReal (stay_nonneg hn G)]
  simp_rw [integral_moveMeasure Λ t₀ _ G hf]
  unfold stepOp stay slotProb
  simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem stepOp_nonneg (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (hn : 2 ≤ Fintype.card ι) {f : Gen ι → ℝ} (hf : BM f)
    (h0 : ∀ G, 0 ≤ f G) (G : Gen ι) : 0 ≤ stepOp Λ t₀ f G := by
  rw [← integral_stepMeasure Λ t₀ hn G hf]
  exact integral_nonneg h0

theorem BM.indicator {A : Set (Gen ι)} (hA : MeasurableSet A) :
    BM (A.indicator fun _ => (1 : ℝ)) :=
  ⟨measurable_const.indicator hA, 1, fun G => by
    by_cases h : G ∈ A <;> simp [h]⟩

theorem stepKernel_real (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (hn : 2 ≤ Fintype.card ι) (G : Gen ι) {A : Set (Gen ι)}
    (hA : MeasurableSet A) :
    stepKernel Λ t₀ G A = ENNReal.ofReal (stepOp Λ t₀ (A.indicator fun _ => (1 : ℝ)) G) := by
  have : IsProbabilityMeasure (stepMeasure Λ t₀ G) := ⟨stepMeasure_univ Λ t₀ hn G⟩
  rw [← integral_stepMeasure Λ t₀ hn G (BM.indicator hA), stepKernel_apply]
  have : ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂stepMeasure Λ t₀ G
      = (stepMeasure Λ t₀ G).real A := integral_indicator_one hA
  rw [this, ofReal_measureReal]

end PhyloLean.CoalescentSPR
