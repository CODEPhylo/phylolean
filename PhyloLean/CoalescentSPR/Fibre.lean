import PhyloLean.Coalescent.Prior
import PhyloLean.Coalescent.MergeGraft
import PhyloLean.Coalescent.AttachClock
import PhyloLean.Coalescent.Consistency
import PhyloLean.Coalescent.SamplingConsistency

/-!
# Reattaching a subtree: the quantities and their measurability

The coalescent subtree prune and regraft, the conditional coalescent rearrangement of Beerli and
Felsenstein (1999), detaches the subtree with tip set `B` from a genealogy and attaches it again by
the coalescent's conditional law (`reattach`, `Coalescent/Genealogy.lean`). Under the coalescent
prior it is a heat-bath (Gibbs) update. This file collects what the move needs: its
measurability, the measurability of the event that `B` is a subtree, the height at which `B` joins
the rest, and the mean of a function over reattachments.

| Object | Meaning |
|---|---|
| `crossMin B G` | the height at which the subtree `B` joins the rest of `G` |
| `fibreMean Λ f B G x` | the mean of `f` over reattachments of `B` from height `x` on |
| `saturated 𝒜` | the proper nonempty sets of tips that are unions of blocks of `𝒜` |
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.CoalescentSPR

open PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The height at which the subtree with tip set `B` joins the rest. -/
noncomputable def crossMin (B : Finset ι) (G : Gen ι) : ℝ :=
  if h : (B ×ˢ Bᶜ).Nonempty then (B ×ˢ Bᶜ).inf' h fun p => G p.1 p.2 else 0

/-- The mean of `f` over reattachments of `B` from height `x` on. -/
noncomputable def fibreMean (Λ : ℝ ≃o ℝ) (f : Gen ι → ℝ) (B : Finset ι) (G : Gen ι) (x : ℝ) : ℝ :=
  ∫ E, f (reattach Λ Finset.univ B G x E) ∂clocks (Finset ι)

open Classical in
/-- The proper nonempty sets of tips that are unions of blocks. -/
noncomputable def saturated (𝒜 : Finset (Finset ι)) : Finset (Finset ι) :=
  (properSets ι).filter fun B => ∀ Z ∈ 𝒜, Z ⊆ B ∨ Disjoint Z B

attribute [local irreducible] reattach in
theorem measurable_reattach_clocks (Λ : ℝ ≃o ℝ) (U B : Finset ι) (G : Gen ι) (x : ℝ) :
    Measurable (reattach Λ U B G x) := by
  have h0 : Measurable fun E : Finset ι → ℝ => ((G, x, E) : Gen ι × ℝ × (Finset ι → ℝ)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  exact (measurable_reattach Λ U B).comp h0

theorem measurableSet_isCluster (U B : Finset ι) : MeasurableSet {G : Gen ι | IsCluster U G B} := by
  have : {G : Gen ι | IsCluster U G B}
      = ⋂ i ∈ B, ⋂ i' ∈ B, ⋂ k ∈ B, ⋂ j ∈ U \ B, {G : Gen ι | G i i' < G k j} := by
    ext G
    simp only [IsCluster, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [this]
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ =>
    MeasurableSet.biInter (Set.to_countable _) fun i' _ =>
    MeasurableSet.biInter (Set.to_countable _) fun k _ =>
    MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
  exact measurableSet_lt ((measurable_pi_apply i').comp (measurable_pi_apply i))
    ((measurable_pi_apply j).comp (measurable_pi_apply k))

theorem measurable_crossMin (B : Finset ι) : Measurable (crossMin B) := by
  unfold crossMin
  by_cases h : (B ×ˢ Bᶜ).Nonempty
  · simp only [h, dite_true]
    have : (fun G : Gen ι => (B ×ˢ Bᶜ).inf' h fun p => G p.1 p.2)
        = (B ×ˢ Bᶜ).inf' h fun p (G : Gen ι) => G p.1 p.2 := by
      funext G; rw [Finset.inf'_apply]
    rw [this]
    refine Finset.inf'_induction h _ (p := fun g : Gen ι → ℝ => Measurable g) ?_ ?_
    · intro f1 hf1 f2 hf2
      exact Measurable.inf hf1 hf2
    · intro q _
      exact (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
  · simp only [h, dite_false]; exact measurable_const

attribute [local irreducible] reattach in
theorem measurable_fibreMean (Λ : ℝ ≃o ℝ) {f : Gen ι → ℝ} (hf : Measurable f) (B : Finset ι) :
    Measurable fun p : Gen ι × ℝ => fibreMean Λ f B p.1 p.2 := by
  unfold fibreMean
  have h0 : Measurable fun q : (Gen ι × ℝ) × (Finset ι → ℝ) =>
      ((q.1.1, q.1.2, q.2) : Gen ι × ℝ × (Finset ι → ℝ)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h1 : Measurable fun q : (Gen ι × ℝ) × (Finset ι → ℝ) =>
      f (reattach Λ Finset.univ B q.1.1 q.1.2 q.2) :=
    hf.comp ((measurable_reattach Λ Finset.univ B).comp h0)
  exact (h1.stronglyMeasurable.integral_prod_right').measurable

/-- The mean over reattachments of a function bounded by `C` is bounded by `C`. -/
theorem abs_fibreMean_le (Λ : ℝ ≃o ℝ) {f : Gen ι → ℝ} {C : ℝ} (hC : ∀ G, |f G| ≤ C)
    (B : Finset ι) (G : Gen ι) (x : ℝ) : |fibreMean Λ f B G x| ≤ C := by
  unfold fibreMean
  have h := norm_integral_le_of_norm_le_const (μ := clocks (Finset ι))
    (f := fun E => f (reattach Λ Finset.univ B G x E))
    (Filter.Eventually.of_forall fun E => by simpa [Real.norm_eq_abs] using hC _)
  simpa [Real.norm_eq_abs] using h

end PhyloLean.CoalescentSPR
