import PhyloLean.Coalescent.Measurability

/-!
# The Markov property of the construction

`lintegral_coal_succ`: the law after `k + 1` coalescences is the law of one coalescence followed by
`k` more from the state reached.
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local irreducible] step in
theorem measurable_run_after_step (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    Measurable fun y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) =>
      run Λ k (step Λ 𝒜 T t₀ y.1).1 (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2 := by
  have hst : Measurable fun y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) =>
      step Λ 𝒜 T t₀ y.1 := by
    have h0 : Measurable fun y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) =>
        ((T, t₀, y.1) : Gen ι × ℝ × (Sym2 (Finset ι) → ℝ)) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_fst)
    exact (measurable_step Λ 𝒜).comp h0
  have hg : ∀ 𝒜' : Finset (Finset ι),
      Measurable fun y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) =>
        run Λ k 𝒜' (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2 := fun 𝒜' =>
    (measurable_run Λ k 𝒜').comp (hst.snd.fst.prodMk (hst.snd.snd.prodMk measurable_snd))
  exact measurable_comp_discrete
    (g := fun 𝒜' (y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ)) =>
      run Λ k 𝒜' (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2) hg hst.fst

/-- The Markov property at the first coalescence. -/
theorem lintegral_coal_succ (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, F G ∂coal Λ (k + 1) 𝒜 T t₀ =
      ∫⁻ E, ∫⁻ G, F G ∂coal Λ k (step Λ 𝒜 T t₀ E).1 (step Λ 𝒜 T t₀ E).2.1 (step Λ 𝒜 T t₀ E).2.2
        ∂clocks (Sym2 (Finset ι)) := by
  unfold coal
  rw [lintegral_map hF (measurable_run_clocks _ _ _ _ _)]
  let H : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) → ℝ≥0∞ := fun y =>
    F (run Λ k (step Λ 𝒜 T t₀ y.1).1 (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2)
  have hH : Measurable H := hF.comp (measurable_run_after_step Λ k 𝒜 T t₀)
  have mp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => clocks (Sym2 (Finset ι))) 0
  have hrw : ∀ E : Fin (k + 1) → Sym2 (Finset ι) → ℝ, F (run Λ (k + 1) 𝒜 T t₀ E) =
      H (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Sym2 (Finset ι) → ℝ) 0 E) := by
    intro E
    rfl
  simp_rw [hrw]
  rw [mp.lintegral_comp hH, lintegral_prod _ hH.aemeasurable]
  refine lintegral_congr fun E => ?_
  rw [lintegral_map hF (measurable_run_clocks _ _ _ _ _)]

end PhyloLean
