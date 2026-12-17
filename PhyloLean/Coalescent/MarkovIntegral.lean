import PhyloLean.Coalescent.Markov

/-!
# The Markov property for integrable functions
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Markov property at the first coalescence, for an integrable function. -/
theorem integral_coal_succ (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    {f : Gen ι → ℝ} (hf : Measurable f) (hint : Integrable f (coal Λ (k + 1) 𝒜 T t₀)) :
    ∫ G, f G ∂coal Λ (k + 1) 𝒜 T t₀ =
      ∫ E, ∫ G, f G ∂coal Λ k (step Λ 𝒜 T t₀ E).1 (step Λ 𝒜 T t₀ E).2.1 (step Λ 𝒜 T t₀ E).2.2
        ∂clocks (Sym2 (Finset ι)) := by
  unfold coal at hint ⊢
  have hrun := measurable_run_clocks Λ (k + 1) 𝒜 T t₀
  rw [integral_map hrun.aemeasurable hf.aestronglyMeasurable]
  rw [integrable_map_measure hf.aestronglyMeasurable hrun.aemeasurable] at hint
  let H : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) → ℝ := fun y =>
    f (run Λ k (step Λ 𝒜 T t₀ y.1).1 (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2)
  have hH : Measurable H := hf.comp (measurable_run_after_step Λ k 𝒜 T t₀)
  have mp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => clocks (Sym2 (Finset ι))) 0
  have hcomp : (f ∘ run Λ (k + 1) 𝒜 T t₀) =
      H ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Sym2 (Finset ι) → ℝ) 0) := by
    funext E; rfl
  have hintH : Integrable H ((clocks (Sym2 (Finset ι))).prod
      (Measure.pi fun _ : Fin k => clocks (Sym2 (Finset ι)))) := by
    rw [hcomp] at hint
    exact (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 hint
  have e1 : ∫ E, f (run Λ (k + 1) 𝒜 T t₀ E)
        ∂Measure.pi (fun _ : Fin (k + 1) => clocks (Sym2 (Finset ι)))
      = ∫ y, H y ∂((clocks (Sym2 (Finset ι))).prod
        (Measure.pi fun _ : Fin k => clocks (Sym2 (Finset ι)))) :=
    mp.integral_comp' (f := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (k + 1) => Sym2 (Finset ι) → ℝ) 0) H
  rw [e1, integral_prod _ hintH]
  refine integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
  simp only
  rw [integral_map (measurable_run_clocks _ _ _ _ _).aemeasurable hf.aestronglyMeasurable]

/-- A bounded measurable function is integrable for the coalescent from any state. -/
theorem integrable_coal_of_bounded (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    {f : Gen ι → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ G, |f G| ≤ C) :
    Integrable f (coal Λ k 𝒜 T t₀) :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun G => by
    simpa [Real.norm_eq_abs] using hC G)

end PhyloLean
