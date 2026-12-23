import PhyloLean.Cites
import PhyloLean.Coalescent.RankedLaw
import PhyloLean.Coalescent.TreeOfGen

/-!
# Ranked trees under the law of the matrix

`prior Λ s t₀` is the law of the matrix of coalescence heights: the image of the clocks under the
run. With the measurable recipe of `TreeOfGen`, the statements of `RankedLaw` about the clocks
become statements about `prior`.

| Object | Meaning |
|---|---|
| `rankedOfGen_eq_some_iff`, `rankedOfGen_eq_none_iff` | when a matrix has the ranked tree `r`, and when it has none |
| `rankedClustersOfGen_of_rankedOfGen` | a matrix with ranked tree `r` has the ranked clusters of `r` |
| `ranked_uniform` | with contemporaneous tips, under `prior` each ranked tree has probability `2 ^ (n - 1) / (n! (n - 1)!)` |
| `ae_isTimeTree_prior` | for any sampling times, under `prior` the matrix is almost surely that of a time-tree on all the tips with distinct node heights |
| `measurableSet_rankedOfGen_eq_some`, `measurableSet_rankedOfGen_eq_none`, `measurable_rankedOfGen` | the ranked tree is a measurable function of the matrix |
| `map_rankedOfGen_some`, `map_rankedOfGen_none` | the law of the ranked tree under `prior`: uniform on the ranked trees with contemporaneous tips, and never undefined |

Ranked trees, with `none` for a matrix that has no ranked tree, carry the discrete σ-algebra.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ranked trees, with `none` for no tree, carry the discrete σ-algebra. -/
scoped instance instMeasurableSpaceOptionRanked : MeasurableSpace (Option (RankedTree ι)) := ⊤

/-! ### The ranked tree of a matrix -/

/-- A matrix has the ranked tree `r` exactly when it is the matrix of a time-tree on all the tips
with distinct node heights whose ranked tree is `r`. -/
theorem rankedOfGen_eq_some_iff {G : Gen ι} {r : RankedTree ι} :
    rankedOfGen G = some r ↔ ∃ t : TimeTree ι, ∃ hd : t.DistinctHeights,
      t.tips = Finset.univ ∧ t.toGen = G ∧ t.toRanked hd = r := by
  constructor
  · intro h
    unfold rankedOfGen at h
    split_ifs at h with hex
    rw [Option.some.injEq] at h
    exact ⟨Classical.choose hex, (Classical.choose_spec hex).2.2, (Classical.choose_spec hex).1,
      (Classical.choose_spec hex).2.1, h⟩
  · rintro ⟨t, hd, ht, hG, rfl⟩
    exact rankedOfGen_eq t ht hG hd

/-- A matrix has no ranked tree exactly when it is not the matrix of a time-tree on all the tips
with distinct node heights. -/
theorem rankedOfGen_eq_none_iff {G : Gen ι} :
    rankedOfGen G = none ↔
      ¬ ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧ t.DistinctHeights := by
  constructor
  · rintro h ⟨t, ht, hG, hd⟩
    rw [rankedOfGen_eq t ht hG hd] at h
    exact Option.some_ne_none _ h
  · intro h
    unfold rankedOfGen
    rw [dif_neg h]

/-- **A matrix with ranked tree `r` has the ranked clusters of `r`.** The set on the right of
`{G | rankedOfGen G = some r} ⊆ {G | rankedClustersOfGen G = r.rankedClusters}` is measurable. -/
theorem rankedClustersOfGen_of_rankedOfGen {G : Gen ι} {r : RankedTree ι}
    (h : rankedOfGen G = some r) : rankedClustersOfGen G = r.rankedClusters := by
  obtain ⟨t, hd, ht, rfl, rfl⟩ := rankedOfGen_eq_some_iff.1 h
  exact TimeTree.rankedClustersOfGen_toGen t ht hd

theorem setOf_rankedOfGen_subset (r : RankedTree ι) :
    {G : Gen ι | rankedOfGen G = some r} ⊆ {G : Gen ι | rankedClustersOfGen G = r.rankedClusters} :=
  fun _ h => rankedClustersOfGen_of_rankedOfGen h

/-- The matrices with given ranked clusters form a measurable set. -/
theorem measurableSet_rankedClustersOfGen_eq (R : Finset (Finset ι × ℕ)) :
    MeasurableSet {G : Gen ι | rankedClustersOfGen G = R} :=
  measurable_rankedClustersOfGen
    (MeasurableSpace.measurableSet_top (s := ({R} : Set (Finset (Finset ι × ℕ)))))

/-! ### Uniform on ranked trees, under the law of the matrix -/

section Law

variable {Λ : ℝ ≃o ℝ}

/-- **The coalescent with contemporaneous tips is uniform on ranked trees, under the law of the
matrix.** When all the tips are sampled at the same time, under `prior` the matrix has each ranked
tree on the tips with probability `2 ^ (n - 1) / (n! (n - 1)!)`, one over the number of ranked
trees. -/
@[cites kingman1982a tavare1984
  "every history has probability `∏ 1/C(n - j, 2)`; the coalescent is uniform on ranked trees"
  with PhyloLean.history_prob_prior]
theorem ranked_uniform {Λ : ℝ ≃o ℝ} (s : ι → ℝ) (t₀ : ℝ) (hs : ∀ i j, s i = s j)
    (hn : 1 ≤ Fintype.card ι) (r : RankedTree ι) (hr : r.tips = Finset.univ) :
    prior Λ s t₀ {G | rankedOfGen G = some r}
      = (((Fintype.card ι).factorial * (Fintype.card ι - 1).factorial
          / 2 ^ (Fintype.card ι - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  refine le_antisymm ?_ (le_prior_ranked s t₀ hs hn r hr)
  have hm := measurableSet_rankedClustersOfGen_eq (ι := ι) r.rankedClusters
  have hmap : prior Λ s t₀ {G : Gen ι | rankedClustersOfGen G = r.rankedClusters}
      = (Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι)))
          (run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ ⁻¹'
            {G : Gen ι | rankedClustersOfGen G = r.rankedClusters}) :=
    Measure.map_apply (measurable_run_clocks Λ _ _ _ t₀) hm
  have hae : (run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ ⁻¹'
        {G : Gen ι | rankedClustersOfGen G = r.rankedClusters})
      =ᵐ[Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι))]
        {E | rankedOfGen (run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E)
          = some r} := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_pos_pi (Fintype.card ι - 1) (Sym2 (Finset ι))] with E hE
    obtain ⟨t, ht, hG, hd, -⟩ := exists_timeTree_run s t₀ hn E hE
    have h1 := rankedOfGen_eq t ht hG hd
    have h2 := TimeTree.rankedClustersOfGen_toGen t ht hd
    rw [hG] at h2
    show rankedClustersOfGen (run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E)
        = r.rankedClusters
      ↔ rankedOfGen (run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E) = some r
    rw [h1, h2, Option.some.injEq]
    exact ⟨fun h => RankedTree.ext_rankedClusters (by rw [TimeTree.tips_toRanked, ht, hr]) h,
      fun h => by rw [h]⟩
  calc prior Λ s t₀ {G | rankedOfGen G = some r}
      ≤ prior Λ s t₀ {G : Gen ι | rankedClustersOfGen G = r.rankedClusters} :=
        measure_mono (setOf_rankedOfGen_subset r)
    _ = _ := hmap
    _ = _ := measure_congr hae
    _ = _ := ranked_uniform_clocks s t₀ hs hn r hr

/-- **Under the law of the matrix, the matrix is a time-tree.** For any sampling times, under
`prior` the matrix is almost surely the matrix of a time-tree on all the tips with distinct node
heights. -/
theorem ae_isTimeTree_prior {Λ : ℝ ≃o ℝ} (s : ι → ℝ) (t₀ : ℝ)
    (hn : 1 ≤ Fintype.card ι) :
    ∀ᵐ G ∂prior Λ s t₀,
      ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧ t.DistinctHeights :=
  (ae_map_iff (measurable_run_clocks Λ _ _ _ t₀).aemeasurable
    (measurableSet_setOf_isTimeTree_distinct (ι := ι))).2
    (ae_rankedOfGen_isSome_clocks s t₀ hn)

end Law

/-! ### The ranked tree is a measurable function of the matrix -/

/-- The matrices with ranked tree `r` form a measurable set. -/
theorem measurableSet_rankedOfGen_eq_some (r : RankedTree ι) :
    MeasurableSet {G : Gen ι | rankedOfGen G = some r} := by
  by_cases hr : r.tips = Finset.univ
  · have e : {G : Gen ι | rankedOfGen G = some r}
        = {G : Gen ι | ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧ t.DistinctHeights}
          ∩ {G : Gen ι | rankedClustersOfGen G = r.rankedClusters} := by
      ext G
      constructor
      · intro h
        obtain ⟨t, hd, ht, hG, -⟩ := rankedOfGen_eq_some_iff.1 h
        exact ⟨⟨t, ht, hG, hd⟩, rankedClustersOfGen_of_rankedOfGen h⟩
      · rintro ⟨⟨t, ht, hG, hd⟩, h⟩
        have h2 := TimeTree.rankedClustersOfGen_toGen t ht hd
        rw [hG] at h2
        refine rankedOfGen_eq_some_iff.2 ⟨t, hd, ht, hG, ?_⟩
        exact RankedTree.ext_rankedClusters (by rw [TimeTree.tips_toRanked, ht, hr])
          (h2.symm.trans h)
    rw [e]
    exact measurableSet_setOf_isTimeTree_distinct.inter (measurableSet_rankedClustersOfGen_eq _)
  · have e : {G : Gen ι | rankedOfGen G = some r} = ∅ := by
      ext G
      exact ⟨fun h => hr (tips_of_rankedOfGen h), fun h => h.elim⟩
    rw [e]
    exact MeasurableSet.empty

/-- The matrices with no ranked tree form a measurable set. -/
theorem measurableSet_rankedOfGen_eq_none :
    MeasurableSet {G : Gen ι | rankedOfGen G = none} := by
  have e : {G : Gen ι | rankedOfGen G = none}
      = {G : Gen ι | ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧
          t.DistinctHeights}ᶜ := by
    ext G; exact rankedOfGen_eq_none_iff
  rw [e]
  exact measurableSet_setOf_isTimeTree_distinct.compl

/-- There are finitely many ranked trees on all the tips. -/
theorem finite_rankedTree_tips_univ : {r : RankedTree ι | r.tips = Finset.univ}.Finite := by
  by_cases hn : 1 ≤ Fintype.card ι
  · have hcard := RankedTree.card_tips_univ (ι := ι) hn
    have hNpos : 0 < (Fintype.card ι).factorial * (Fintype.card ι - 1).factorial
        / 2 ^ (Fintype.card ι - 1) := by
      rw [← prod_choose_two hn]
      refine Finset.prod_pos fun j hj => Nat.choose_pos ?_
      have := Finset.mem_range.1 hj
      omega
    have hfin : Finite {t : RankedTree ι // t.tips = Finset.univ} :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact hNpos.ne')
    exact Set.finite_coe_iff.1 hfin
  · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by omega)
    have e : {r : RankedTree ι | r.tips = Finset.univ} = ∅ := by
      ext r
      refine ⟨fun h => ?_, fun h => h.elim⟩
      obtain ⟨i, -⟩ := RankedTree.tips_nonempty r
      exact (hempty.false i).elim
    rw [e]
    exact Set.finite_empty

/-- **The ranked tree is a measurable function of the matrix.** -/
theorem measurable_rankedOfGen : Measurable (rankedOfGen : Gen ι → Option (RankedTree ι)) := by
  intro A _
  have e : rankedOfGen ⁻¹' A
      = (⋃ r ∈ ({r : RankedTree ι | r.tips = Finset.univ} ∩ {r | some r ∈ A}),
          {G : Gen ι | rankedOfGen G = some r})
        ∪ ({G : Gen ι | rankedOfGen G = none} ∩ {G : Gen ι | none ∈ A}) := by
    ext G
    constructor
    · intro hG
      have hG' : rankedOfGen G ∈ A := hG
      cases h : rankedOfGen G with
      | none =>
        rw [h] at hG'
        exact Or.inr ⟨h, hG'⟩
      | some r =>
        rw [h] at hG'
        exact Or.inl (Set.mem_biUnion (x := r) ⟨tips_of_rankedOfGen h, hG'⟩ h)
    · rintro (hG | ⟨h, hA⟩)
      · obtain ⟨r, ⟨-, hrA⟩, h⟩ := Set.mem_iUnion₂.1 hG
        show rankedOfGen G ∈ A
        rw [show rankedOfGen G = some r from h]
        exact hrA
      · show rankedOfGen G ∈ A
        rw [show rankedOfGen G = none from h]
        exact hA
  rw [e]
  exact (MeasurableSet.biUnion
    ((finite_rankedTree_tips_univ.subset Set.inter_subset_left).countable)
    fun r _ => measurableSet_rankedOfGen_eq_some r).union
    (measurableSet_rankedOfGen_eq_none.inter (MeasurableSet.const _))

/-! ### The law of the ranked tree -/

/-- **The law of the ranked tree is uniform.** With contemporaneous tips, the image of `prior`
under `rankedOfGen` gives each ranked tree on the tips the mass `2 ^ (n - 1) / (n! (n - 1)!)`. -/
theorem map_rankedOfGen_some {Λ : ℝ ≃o ℝ} (s : ι → ℝ) (t₀ : ℝ) (hs : ∀ i j, s i = s j)
    (hn : 1 ≤ Fintype.card ι) (r : RankedTree ι) (hr : r.tips = Finset.univ) :
    (prior Λ s t₀).map rankedOfGen {some r}
      = (((Fintype.card ι).factorial * (Fintype.card ι - 1).factorial
          / 2 ^ (Fintype.card ι - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [Measure.map_apply measurable_rankedOfGen MeasurableSpace.measurableSet_top]
  exact ranked_uniform s t₀ hs hn r hr

/-- **The ranked tree is almost surely defined.** For any sampling times, the image of `prior`
under `rankedOfGen` gives no mass to `none`. -/
theorem map_rankedOfGen_none {Λ : ℝ ≃o ℝ} (s : ι → ℝ) (t₀ : ℝ)
    (hn : 1 ≤ Fintype.card ι) :
    (prior Λ s t₀).map (rankedOfGen : Gen ι → Option (RankedTree ι)) {none} = 0 := by
  rw [Measure.map_apply measurable_rankedOfGen MeasurableSpace.measurableSet_top]
  refine measure_mono_null ?_ (ae_iff.1 (ae_isTimeTree_prior s t₀ hn))
  intro G hG
  exact rankedOfGen_eq_none_iff.1 hG

end PhyloLean
