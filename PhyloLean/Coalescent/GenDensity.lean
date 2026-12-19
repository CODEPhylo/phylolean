import PhyloLean.Coalescent.TreeDensity

/-!
# A density on tree space from a law on genealogies

`treePrior_eq_withDensity_of` proves that the coalescent's law on time-trees is `refMeasure s` with
the density `treeDensOf D s t₀`. Of the coalescent it uses three facts about the law of the matrix
of coalescence heights: almost every matrix is that of a time-tree on all the tips with distinct
node heights, its diagonal is the sampling times, and the heights along the history of each ranked
tree have the density `rankDensOf D`. This file proves the same conclusion for any law on matrices
with these three properties, so that processes other than a time change of the coalescent (the
classic skyline, `Coalescent/Skyline.lean`) get their density on tree space from their law on
matrices.

| Theorem | Statement |
|---|---|
| `map_treeOfGen_eq_withDensity` | a law `P` on matrices with the three properties has `P.map treeOfGen = (refMeasure s).withDensity (treeDensOf D s t₀)` |
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A density on tree space from a law on matrices.** If almost every matrix under `P` is that of
a time-tree on all the tips with distinct node heights and diagonal `s`, and the heights in order of
rank on each ranked tree `r` have the density `rankDensOf D s t₀ r`, then the law of the time-tree
is `refMeasure s` with the density `treeDensOf D s t₀`. -/
theorem map_treeOfGen_eq_withDensity [Nonempty ι] (P : Measure (Gen ι))
    {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hDm : ∀ (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)),
      Measurable fun y : Gen ι × ℝ × ℝ => D 𝒜 y.1 y.2.1 p y.2.2)
    (s : ι → ℝ) (t₀ : ℝ)
    (hT : ∀ᵐ G ∂P, ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧ t.DistinctHeights)
    (hdiag : ∀ᵐ G ∂P, ∀ i, G i i = s i)
    (hlaw : ∀ r : RankedTree ι, r.tips = Finset.univ →
      ∀ A : Set (Fin (Fintype.card ι - 1) → ℝ), MeasurableSet A →
        P {G | rankedOfGen G = some r ∧ rankHeights G (Fintype.card ι - 1) ∈ A}
          = ∫⁻ x in A, rankDensOf D s t₀ r x) :
    P.map treeOfGen = (refMeasure s).withDensity (treeDensOf D s t₀) := by
  -- the law of the matrix of the time-tree is `P`
  have hmap : (P.map treeOfGen).map TimeTree.toGen = P := by
    rw [Measure.map_map TimeTree.measurable_toGen measurable_treeOfGen]
    have h : (TimeTree.toGen ∘ treeOfGen : Gen ι → Gen ι) =ᵐ[P] id := by
      filter_upwards [hT] with G hG
      obtain ⟨t, ht, hG, -⟩ := hG
      exact toGen_treeOfGen ⟨t, ht, hG⟩
    rw [Measure.map_congr h, Measure.map_id]
  -- almost every time-tree has all the tips and distinct heights
  have hae : ∀ᵐ t ∂P.map treeOfGen, t.tips = Finset.univ ∧ t.DistinctHeights := by
    rw [ae_map_iff measurable_treeOfGen.aemeasurable TimeTree.measurableSet_distinctHeights]
    filter_upwards [hT] with G hG
    obtain ⟨t, ht, rfl, hd⟩ := hG
    rw [treeOfGen_toGen t ht]
    exact ⟨ht, hd⟩
  -- the diagonal of almost every time-tree is `s`
  have hdiag' : ∀ᵐ t ∂P.map treeOfGen, ∀ i, t.toGen i i = s i := by
    rw [← hmap] at hdiag
    exact ae_of_ae_map TimeTree.measurable_toGen.aemeasurable hdiag
  -- the heights on each ranked tree, under the law of the time-tree
  have hranked : ∀ (r : RankedTree ι), r.tips = Finset.univ →
      ∀ {A : Set (Fin (Fintype.card ι - 1) → ℝ)}, MeasurableSet A →
      P.map treeOfGen
          {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
            rankHeights t.toGen (Fintype.card ι - 1) ∈ A}
        = ∫⁻ x in A, rankDensOf D s t₀ r x := by
    intro r hr A hA
    have hm : MeasurableSet
        {G : Gen ι | rankedOfGen G = some r ∧ rankHeights G (Fintype.card ι - 1) ∈ A} :=
      (measurableSet_rankedOfGen_eq_some r).inter ((measurable_rankHeights _) hA)
    have e : {t : TimeTree ι | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
          rankHeights t.toGen (Fintype.card ι - 1) ∈ A}
        = {t : TimeTree ι | t.tips = Finset.univ}
          ∩ TimeTree.toGen ⁻¹' {G : Gen ι | rankedOfGen G = some r ∧
              rankHeights G (Fintype.card ι - 1) ∈ A} := by
      ext t
      constructor
      · rintro ⟨hd, ht, hrt, hA'⟩
        exact ⟨ht, by rw [rankedOfGen_eq t ht rfl hd, hrt], hA'⟩
      · rintro ⟨ht, h, hA'⟩
        obtain ⟨u, hd, hu, hG, hr'⟩ := rankedOfGen_eq_some_iff.1 h
        have hut : u = t := TimeTree.ext_toGen (hu.trans (Eq.symm ht)) fun a _ b _ => by rw [hG]
        subst hut
        exact ⟨hd, ht, hr', hA'⟩
    have hae' : ({t : TimeTree ι | t.tips = Finset.univ}
          ∩ TimeTree.toGen ⁻¹' {G : Gen ι | rankedOfGen G = some r ∧
              rankHeights G (Fintype.card ι - 1) ∈ A} : Set (TimeTree ι))
        =ᵐ[P.map treeOfGen] TimeTree.toGen ⁻¹' {G : Gen ι | rankedOfGen G = some r ∧
              rankHeights G (Fintype.card ι - 1) ∈ A} := by
      refine Filter.eventuallyEq_set.2 ?_
      filter_upwards [hae] with t ht
      exact ⟨fun h => h.2, fun h => ⟨ht.1, h⟩⟩
    rw [e, measure_congr hae', ← Measure.map_apply TimeTree.measurable_toGen hm, hmap]
    exact hlaw r hr A hA
  ext S hS
  -- the trees with each ranked tree
  set E : RankedTrees ι → Set (TimeTree ι) := fun r =>
    {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r.1} with hE
  have hEm : ∀ r, MeasurableSet (E r) := fun r => measurableSet_setOf_toRanked_eq r.1
  -- the heights of the trees in `S` with ranked tree `r`
  set A : RankedTrees ι → Set (Fin (Fintype.card ι - 1) → ℝ) := fun r =>
    validHeights s r.1 ∩ treeOfHeights s r.1 ⁻¹' S with hA
  have hAm : ∀ r, MeasurableSet (A r) := fun r =>
    (measurableSet_validHeights s r.1).inter (measurable_treeOfHeights s r.1 hS)
  -- the right side, ranked tree by ranked tree
  have hR : (refMeasure s).withDensity (treeDensOf D s t₀) S
      = ∑ r : RankedTrees ι, ∫⁻ x in A r, rankDensOf D s t₀ r.1 x := by
    rw [withDensity_apply _ hS, refMeasure, Measure.restrict_sum _ hS, lintegral_sum_measure,
      tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [setLIntegral_map hS (measurable_treeDensOf hDm s t₀) (measurable_treeOfHeights s r.1),
      Measure.restrict_restrict (measurable_treeOfHeights s r.1 hS), Set.inter_comm]
    exact setLIntegral_congr_fun (hAm r) fun x hx => treeDensOf_treeOfHeights D s t₀ r hx.1
  -- the left side, ranked tree by ranked tree
  have hdisj : Pairwise (Function.onFun Disjoint fun r => S ∩ E r) := by
    intro r r' hne
    refine Set.disjoint_left.2 fun t ⟨_, hd, _, hr⟩ ⟨_, hd', _, hr'⟩ => hne (Subtype.ext ?_)
    rw [← hr, ← hr']
  have hcover : S =ᵐ[P.map treeOfGen] ⋃ r, S ∩ E r := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hae] with t ⟨ht, hd⟩
    constructor
    · intro htS
      have hr : (t.toRanked hd).tips = Finset.univ := by rw [TimeTree.tips_toRanked, ht]
      exact Set.mem_iUnion.2 ⟨⟨t.toRanked hd, hr⟩, htS, hd, ht, rfl⟩
    · intro h
      obtain ⟨r, htS, -⟩ := Set.mem_iUnion.1 h
      exact htS
  have hL : ∀ r : RankedTrees ι, P.map treeOfGen (S ∩ E r)
      = ∫⁻ x in A r, rankDensOf D s t₀ r.1 x := by
    intro r
    rw [← hranked r.1 r.2 (hAm r)]
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [hdiag'] with t hdiag
    have hrec : ∀ (hd : t.DistinctHeights), t.tips = Finset.univ →
        genOf s (t.toRanked hd) (rankHeights t.toGen (Fintype.card ι - 1)) = t.toGen := by
      intro hd ht
      have e : s = fun i => t.toGen i i := funext fun i => (hdiag i).symm
      rw [e]
      exact genOf_rankHeights t ht hd
    constructor
    · rintro ⟨htS, hd, ht, hrt⟩
      refine ⟨hd, ht, hrt, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [← hrt, hrec hd ht]; exact rankedOfGen_eq t ht rfl hd
        · rw [← hrt, hrec hd ht]
      · show treeOfGen (genOf s r.1 _) ∈ S
        rw [← hrt, hrec hd ht, treeOfGen_toGen t ht]
        exact htS
    · rintro ⟨hd, ht, hrt, -, hS'⟩
      refine ⟨?_, hd, ht, hrt⟩
      have hS'' : treeOfGen (genOf s r.1 (rankHeights t.toGen (Fintype.card ι - 1))) ∈ S := hS'
      rwa [← hrt, hrec hd ht, treeOfGen_toGen t ht] at hS''
  rw [hR, measure_congr hcover, measure_iUnion hdisj fun r => hS.inter (hEm r), tsum_fintype]
  exact Finset.sum_congr rfl fun r _ => hL r

end PhyloLean
