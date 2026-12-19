import PhyloLean.Coalescent.Intervals
import PhyloLean.Coalescent.TreeDensity
import PhyloLean.Coalescent.RankedLaw
import PhyloLean.Coalescent.PopulationDensity

/-!
# The coalescent density is positive on every tree with dated tips

A time-tree on all the tips with distinct node heights and nonnegative sampling ages has a positive
coalescent density when the sampling ages are its own: every pair of lineages that merges does so
after both exist. Along the history that builds its ranked tree, each coalescence is above the
sampling ages of the tips it joins and above the coalescence before it (`histOK_tree`), so no
factor of the density is zero.

| Theorem | Statement |
|---|---|
| `birth_lt_iff` | the birth of a block is below `c` when the start and every entry within it are |
| `histOK_of_bounds` | a history is admissible when each coalescence is above the previous one and above the sampling ages of the tips it joins |
| `strictMono_rankHeights_toGen` | with distinct node heights, the heights in order of rank increase |
| `histOK_tree` | along the history of its ranked tree, a time-tree's own heights are admissible for its own sampling ages |
| `rankDens_tree_ne_zero`, `treeDens_tree_ne_zero` | **the density of the coalescent at such a tree is not zero** |
| `SampledAt s t` | `t` is on all the tips, with distinct node heights, its tips sampled at the ages `s` |
| `treeDens_ne_zero_of_sampledAt`, `popDens_ne_zero_of_sampledAt` | **for nonnegative ages `s`, the density with constant size, and with any population size, is not zero at every tree sampled at `s`** |
| `ae_sampledAt_refMeasure` | **almost every tree of `refMeasure s` is sampled at `s`**, so those densities are positive almost everywhere (`ae_treeDens_ne_zero`, `ae_popDens_ne_zero`) |
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem birth_lt_iff (T : Gen ι) (X : Finset ι) (t c : ℝ) :
    birth T X t < c ↔ t < c ∧ ∀ i ∈ X, ∀ j ∈ X, T i j < c := by
  unfold birth
  rw [Finset.fold_max_lt]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, fun i hi j hj => h' (i, j) (by simp [hi, hj])⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, fun p hp => ?_⟩
    rw [Finset.mem_product] at hp
    exact h' _ hp.1 _ hp.2

/-- **A history is admissible when each coalescence is above the one before and above the sampling
ages of the tips it joins.** The state keeps the sampling ages `s` on the diagonal and has every
other entry within a block at most the current time `t₀`. -/
theorem histOK_of_bounds (s : ι → ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (L : List (Sym2 (Finset ι))) (x : Fin k → ℝ), Valid 𝒜 → IsHistory 𝒜 L → L.length = k →
    (∀ a, T a a = s a) → (∀ Z ∈ 𝒜, ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → T a b ≤ t₀) → StrictMono x →
    (∀ j, t₀ < x j) →
    (∀ (j : Fin k) (p : Sym2 (Finset ι)), L[(j : ℕ)]? = some p → ∀ a ∈ pairUnion p, s a < x j) →
    histOK k 𝒜 T t₀ L x
  | 0, _, _, _, _, _ => fun _ _ _ _ _ _ _ _ => trivial
  | _ + 1, _, _, _, [], _ => fun _ _ h => by simp at h
  | k + 1, 𝒜, T, t₀, p :: L, x => fun hV hH hlen hdiag hoff hmono ht hs => by
    induction p using Sym2.ind with
    | _ X Y =>
    obtain ⟨hP, hH'⟩ := hH
    obtain ⟨hXY, hX, hY⟩ := isPair_mk_iff.1 hP
    have hdXY := hV.disjoint X hX Y hY hXY
    have hs0 : ∀ a ∈ X ∪ Y, s a < x 0 := hs 0 s(X, Y) (by simp)
    have hlt : ∀ Z ∈ 𝒜, Z ⊆ X ∪ Y → birth T Z t₀ < x 0 := fun Z hZ hZs =>
      (birth_lt_iff T Z t₀ (x 0)).2 ⟨ht 0, fun a ha b hb => by
        by_cases hab : a = b
        · subst hab; rw [hdiag]; exact hs0 a (hZs ha)
        · exact (hoff Z hZ a ha b hb hab).trans_lt (ht 0)⟩
    refine ⟨?_, ?_⟩
    · rw [pairStart_mk]
      exact max_lt (hlt X hX Finset.subset_union_left) (hlt Y hY Finset.subset_union_right)
    · simp only [mergeState_mk, mergePair_mk] at hH' ⊢
      refine histOK_of_bounds s k _ _ _ L _ (hV.mergeBlocks hX hY hXY) hH'
        (by simpa using hlen) (fun a => ?_) (fun Z hZ a ha b hb hab => ?_)
        (fun i j hij => hmono (Fin.succ_lt_succ_iff.2 hij))
        (fun j => hmono (Fin.succ_pos j)) (fun j q hq a ha => hs j.succ q (by simpa using hq) a ha)
      · rw [mergeGen_of_not]
        · exact hdiag a
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Finset.disjoint_left.1 hdXY h1 h2
          · exact Finset.disjoint_left.1 hdXY h2 h1
      · by_cases hc : (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)
        · rw [mergeGen_of_cross hc]
        · rw [mergeGen_of_not hc]
          refine le_trans ?_ (ht 0).le
          rcases mem_mergeBlocks.1 hZ with rfl | ⟨hZ', -, -⟩
          · rcases Finset.mem_union.1 ha with haX | haY
            · rcases Finset.mem_union.1 hb with hbX | hbY
              · exact hoff X hX a haX b hbX hab
              · exact absurd (Or.inl ⟨haX, hbY⟩) hc
            · rcases Finset.mem_union.1 hb with hbX | hbY
              · exact absurd (Or.inr ⟨haY, hbX⟩) hc
              · exact hoff Y hY a haY b hbY hab
          · exact hoff Z hZ' a ha b hb hab

/-! ### Trees -/

section Tree

variable [Nonempty ι]

/-- **With distinct node heights, the heights in order of rank increase.** -/
theorem strictMono_rankHeights_toGen (t : TimeTree ι) (ht : t.tips = Finset.univ)
    (hd : t.DistinctHeights) : StrictMono (rankHeights t.toGen (Fintype.card ι - 1)) := by
  set G := t.toGen
  set r := t.toRanked hd
  have hdist : DistinctClusterHeights G := (TimeTree.distinctClusterHeights_toGen_iff t ht).2 hd
  have hR : rankedClustersOfGen G = r.rankedClusters := TimeTree.rankedClustersOfGen_toGen t ht hd
  obtain ⟨hL, hlen, hrL⟩ := historyOf_spec r (by rw [TimeTree.tips_toRanked]; exact ht)
  -- the vertex of each rank
  have hB : ∀ j : Fin (Fintype.card ι - 1), ∃ B, (B, (j : ℕ)) ∈ rankedClustersOfGen G := by
    intro j
    have hj : (j : ℕ) < (historyOf r).length := by rw [hlen]; exact j.isLt
    refine ⟨pairUnion (historyOf r)[(j : ℕ)], ?_⟩
    rw [hR, hrL]
    exact mem_clustersOfHistory.2 ⟨_, List.getElem?_eq_getElem hj, rfl⟩
  intro i j hij
  obtain ⟨B, hBi⟩ := hB i
  obtain ⟨B', hBj⟩ := hB j
  rw [show i = ⟨(i : ℕ), i.isLt⟩ from rfl, show j = ⟨(j : ℕ), j.isLt⟩ from rfl,
    rankHeights_apply_of_mem hdist i.isLt hBi, rankHeights_apply_of_mem hdist j.isLt hBj]
  obtain ⟨-, ei⟩ := mem_rankedClustersOfGen_iff.1 hBi
  obtain ⟨-, ej⟩ := mem_rankedClustersOfGen_iff.1 hBj
  by_contra hc
  have := rankOf_le_rankOf (G := G) (not_lt.1 hc)
  have hij' : (i : ℕ) < j := hij
  omega

/-- **Along the history of its ranked tree, a time-tree's own heights are admissible for its own
sampling ages**, when these are nonnegative. -/
theorem histOK_tree (t : TimeTree ι) (ht : t.tips = Finset.univ) (hd : t.DistinctHeights)
    (hs : ∀ a, 0 ≤ t.toGen a a) :
    histOK (Fintype.card ι - 1) (singletons ι) (startGen fun a => t.toGen a a) 0
      (historyOf (t.toRanked hd)) (rankHeights t.toGen (Fintype.card ι - 1)) := by
  set G := t.toGen
  set r := t.toRanked hd
  set s : ι → ℝ := fun a => G a a
  have htree : IsTreeGen Finset.univ G := (exists_timeTree_iff.1 ⟨t, ht, rfl⟩).2
  have hdist : DistinctClusterHeights G := (TimeTree.distinctClusterHeights_toGen_iff t ht).2 hd
  have hR : rankedClustersOfGen G = r.rankedClusters := TimeTree.rankedClustersOfGen_toGen t ht hd
  obtain ⟨hL, hlen, hrL⟩ := historyOf_spec r (by rw [TimeTree.tips_toRanked]; exact ht)
  -- each coalescence is above the sampling ages of the tips it joins
  have hsx : ∀ (j : Fin (Fintype.card ι - 1)) (p : Sym2 (Finset ι)),
      (historyOf r)[(j : ℕ)]? = some p → ∀ a ∈ pairUnion p, s a < rankHeights G _ j := by
    intro j p hp a ha
    have hmem : (pairUnion p, (j : ℕ)) ∈ rankedClustersOfGen G := by
      rw [hR, hrL]; exact mem_clustersOfHistory.2 ⟨p, hp, rfl⟩
    have hint := (mem_rankedClustersOfGen_iff.1 hmem).1
    have h2 : 1 < (pairUnion p).card := (Finset.mem_filter.1 hint).2
    obtain ⟨c, hc, hca⟩ := Finset.exists_mem_ne h2 a
    rw [show j = ⟨(j : ℕ), j.isLt⟩ from rfl, rankHeights_apply_of_mem hdist j.isLt hmem]
    exact (htree.2.1 a (Finset.mem_univ a) c (Finset.mem_univ c) hca.symm).trans_le
      (le_clusterHeight ha hc hca.symm)
  refine histOK_of_bounds s _ _ _ _ _ _ valid_singletons hL hlen (fun a => if_pos rfl)
    (fun Z hZ a ha b hb hab => ?_) (strictMono_rankHeights_toGen t ht hd) (fun j => ?_) hsx
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hZ
    exact absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab
  · have hj : (j : ℕ) < (historyOf r).length := by rw [hlen]; exact j.isLt
    set p := (historyOf r)[(j : ℕ)]
    have hp : (historyOf r)[(j : ℕ)]? = some p := List.getElem?_eq_getElem hj
    have hmem : (pairUnion p, (j : ℕ)) ∈ rankedClustersOfGen G := by
      rw [hR, hrL]; exact mem_clustersOfHistory.2 ⟨p, hp, rfl⟩
    have h2 : 1 < (pairUnion p).card :=
      (Finset.mem_filter.1 (mem_rankedClustersOfGen_iff.1 hmem).1).2
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < (pairUnion p).card)
    exact (hs a).trans_lt (hsx j p hp a ha)

/-- **The density of the ranked tree of a time-tree at its heights is not zero**, for its own
nonnegative sampling ages, from time `0`. -/
theorem rankDens_tree_ne_zero {θ : ℝ} (hθ : 0 < θ) (t : TimeTree ι) (ht : t.tips = Finset.univ)
    (hd : t.DistinctHeights) (hs : ∀ a, 0 ≤ t.toGen a a) :
    rankDens θ (fun a => t.toGen a a) 0 (t.toRanked hd)
      (rankHeights t.toGen (Fintype.card ι - 1)) ≠ 0 := by
  unfold rankDens
  rw [histDens_eq_histExp hθ _ _ _ _ _ _ (histOK_tree t ht hd hs)]
  exact ENNReal.ofReal_ne_zero_iff.2 (by positivity)

/-- **The coalescent density of a time-tree on all the tips with distinct node heights, for its own
nonnegative sampling ages, is not zero.** -/
theorem treeDens_tree_ne_zero {θ : ℝ} (hθ : 0 < θ) (t : TimeTree ι) (ht : t.tips = Finset.univ)
    (hd : t.DistinctHeights) (hs : ∀ a, 0 ≤ t.toGen a a) :
    treeDens θ (fun a => t.toGen a a) 0 t ≠ 0 := by
  classical
  have hr : (t.toRanked hd).tips = Finset.univ := by rw [TimeTree.tips_toRanked]; exact ht
  have he := rankedOfGen_eq t ht rfl hd
  unfold treeDens
  rw [Finset.sum_eq_single ⟨_, hr⟩]
  · rw [if_pos he]; exact rankDens_tree_ne_zero hθ t ht hd hs
  · intro r _ hne
    rw [if_neg]
    rw [he]
    intro h
    exact hne (Subtype.ext (Option.some_inj.1 h).symm)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `t` is a time-tree on all the tips, with distinct node heights, whose tips are sampled at the
ages `s`: the trees the reference measure `refMeasure s` is built from. -/
def SampledAt (s : ι → ℝ) (t : TimeTree ι) : Prop :=
  t.tips = Finset.univ ∧ t.DistinctHeights ∧ ∀ a, t.toGen a a = s a

/-- **The coalescent density with a constant size is not zero at any tree sampled at the
nonnegative ages `s`.** -/
theorem treeDens_ne_zero_of_sampledAt {θ : ℝ} (hθ : 0 < θ) {s : ι → ℝ} (hs : ∀ a, 0 ≤ s a)
    {t : TimeTree ι} (h : SampledAt s t) : treeDens θ s 0 t ≠ 0 := by
  obtain ⟨ht, hd, hst⟩ := h
  obtain rfl : s = fun a => t.toGen a a := funext fun a => (hst a).symm
  exact treeDens_tree_ne_zero hθ t ht hd hs

/-- **The coalescent density with the population size `f` is not zero at any tree sampled at the
nonnegative ages `s`.** -/
theorem popDens_ne_zero_of_sampledAt (f : SizeFun) {s : ι → ℝ} (hs : ∀ a, 0 ≤ s a)
    {t : TimeTree ι} (h : SampledAt s t) : popDens f s 0 t ≠ 0 := by
  classical
  obtain ⟨ht, hd, hst⟩ := h
  obtain rfl : s = fun a => t.toGen a a := funext fun a => (hst a).symm
  have hr : (t.toRanked hd).tips = Finset.univ := by rw [TimeTree.tips_toRanked]; exact ht
  have he := rankedOfGen_eq t ht rfl hd
  have hOK := histOK_tree t ht hd hs
  unfold popDens treeDensOf
  rw [Finset.sum_eq_single ⟨_, hr⟩]
  · rw [if_pos he]
    unfold rankDensOf
    rw [histDensOf_popStepDens_eq_histExp f _ _ _ _ _ _ le_rfl hOK]
    refine ENNReal.ofReal_ne_zero_iff.2 (mul_pos (Finset.prod_pos fun j _ => ?_) (Real.exp_pos _))
    exact inv_pos.2 (f.N_pos (histOK_lt _ _ _ _ _ _ hOK j).le)
  · intro r _ hne
    rw [if_neg]
    rw [he]
    intro h
    exact hne (Subtype.ext (Option.some_inj.1 h).symm)
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Almost every tree of the reference measure -/

/-- The trees sampled at `s` form a measurable set. -/
theorem measurableSet_sampledAt (s : ι → ℝ) : MeasurableSet {t : TimeTree ι | SampledAt s t} := by
  have e : {t : TimeTree ι | SampledAt s t}
      = {t : TimeTree ι | t.tips = Finset.univ ∧ t.DistinctHeights}
        ∩ ⋂ a, {t : TimeTree ι | t.toGen a a = s a} := by
    ext t
    simp only [SampledAt, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
  rw [e]
  exact TimeTree.measurableSet_distinctHeights.inter (MeasurableSet.iInter fun a =>
    measurableSet_eq_fun (TimeTree.measurable_toGen_apply a a) measurable_const)

/-- The tree rebuilt from valid heights is sampled at the ages it was rebuilt with. -/
theorem sampledAt_treeOfHeights (s : ι → ℝ) (r : RankedTree ι)
    {x : Fin (Fintype.card ι - 1) → ℝ} (hx : x ∈ validHeights s r) :
    SampledAt s (treeOfHeights s r x) := by
  obtain ⟨u, hd, hu, huG, -⟩ := rankedOfGen_eq_some_iff.1 hx.1
  have hG : (treeOfHeights s r x).toGen = genOf s r x := toGen_treeOfGen ⟨u, hu, huG⟩
  have hut : treeOfHeights s r x = u := by
    unfold treeOfHeights
    rw [← huG, treeOfGen_toGen u hu]
  refine ⟨by rw [hut]; exact hu, by rw [hut]; exact hd, fun a => ?_⟩
  rw [hG]
  simp [genOf]

/-- **Almost every tree of the reference measure `refMeasure s` is sampled at `s`**: on all the
tips, with distinct node heights, the tips at the ages `s`. With the positivity theorems, the
coalescent densities are positive `refMeasure s`-almost everywhere, so `SampledAt` describes
their support up to a null set. -/
theorem ae_sampledAt_refMeasure (s : ι → ℝ) : ∀ᵐ t ∂refMeasure s, SampledAt s t := by
  unfold refMeasure
  rw [Measure.ae_sum_iff]
  intro r
  rw [ae_map_iff (measurable_treeOfHeights s r.1).aemeasurable (measurableSet_sampledAt s),
    ae_restrict_iff' (measurableSet_validHeights s r.1)]
  exact Filter.Eventually.of_forall fun x hx => sampledAt_treeOfHeights s r.1 hx

/-- The constant-size coalescent density is positive `refMeasure s`-almost everywhere. -/
theorem ae_treeDens_ne_zero {θ : ℝ} (hθ : 0 < θ) {s : ι → ℝ} (hs : ∀ a, 0 ≤ s a) :
    ∀ᵐ t ∂refMeasure s, treeDens θ s 0 t ≠ 0 :=
  (ae_sampledAt_refMeasure s).mono fun _ h => treeDens_ne_zero_of_sampledAt hθ hs h

/-- The coalescent density with the population size `f` is positive `refMeasure s`-almost
everywhere. -/
theorem ae_popDens_ne_zero (f : SizeFun) {s : ι → ℝ} (hs : ∀ a, 0 ≤ s a) :
    ∀ᵐ t ∂refMeasure s, popDens f s 0 t ≠ 0 :=
  (ae_sampledAt_refMeasure s).mono fun _ h => popDens_ne_zero_of_sampledAt f hs h

end Tree

end PhyloLean
