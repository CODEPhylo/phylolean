import PhyloLean.Cites
import PhyloLean.Coalescent.RankHeights

/-!
# The coalescent as a density on tree space

A time-tree on all the tips is determined by its sampling times, its ranked tree and the heights
of its interior vertices in order of rank: two tips meet at the height of the vertex of smallest
rank above both. So tree space carries a reference measure, Lebesgue measure on the heights of each
ranked tree, and the coalescent has a density with respect to it.

| Object | Meaning |
|---|---|
| `mergeCluster G a b` | the tips that meet `a` no higher than `b` does: the vertex at which `a` and `b` meet |
| `mergeRank R a b` | the smallest rank of a vertex of the ranked clusters `R` above both `a` and `b` |
| `genOf d r x` | the matrix with sampling times `d`, ranked tree `r` and heights in order of rank `x` |
| `validHeights d r` | the heights for which `genOf d r x` is a tree with ranked tree `r` and heights `x` |
| `refMeasure d` | the reference measure on time-trees: the sum over the ranked trees `r` of Lebesgue measure on `validHeights d r`, carried to trees |
| `treeDens θ s t₀ t` | the density of the coalescent at the tree `t`: `rankDens θ s t₀ r` at its heights in order of rank, `r` its ranked tree |

| Theorem | Statement |
|---|---|
| `genOf_rankHeights` | a time-tree on all the tips is rebuilt from its sampling times, its ranked tree and its heights in order of rank |
| `treePrior_eq_withDensity` | **`treePrior Λ s t₀ = (refMeasure s).withDensity (treeDens θ s t₀)`, for a constant population size `θ`** |
| `treePrior_eq_withDensity_of` | the same with `treeDensOf D` for any step density `D` of `Λ` |
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rank of an interior vertex of a ranked tree is below the number of interior vertices. -/
theorem RankedTree.lt_of_mem_rankedClusters (r : RankedTree ι) {B : Finset ι} {k : ℕ}
    (hp : (B, k) ∈ r.rankedClusters) : k < r.leafCount - 1 := by
  have h : k ∈ r.ranks := by
    obtain ⟨o, ho, rfl⟩ := RankedTree.exists_rep r
    exact OrientedRankedTree.mem_ranks_of_mem_rankedClusters hp
  rw [RankedTree.ranks_eq, Finset.mem_range] at h
  exact h

/-! ### The vertex at which two tips meet -/

section Ultra

variable {G : Gen ι}

/-- The matrix of a tree is an ultrametric. -/
theorem IsTreeGen.le_max (h : IsTreeGen Finset.univ G) (a b c : ι) :
    G a c ≤ max (G a b) (G b c) := by
  have hdiag : ∀ x y, x ≠ y → G x x < G x y := fun x y hxy =>
    h.2.1 x (Finset.mem_univ x) y (Finset.mem_univ y) hxy
  by_cases hac : a = c
  · subst hac
    by_cases hba : b = a
    · subst hba; exact le_max_left _ _
    · exact le_max_of_le_left (hdiag a b (Ne.symm hba)).le
  by_cases hab : a = b
  · subst hab; exact le_max_right _ _
  by_cases hbc : b = c
  · subst hbc; exact le_max_left _ _
  rcases h.2.2 a (Finset.mem_univ a) b (Finset.mem_univ b) c (Finset.mem_univ c) hab hbc hac with
    ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
  · exact le_max_of_le_right h2.le
  · exact le_max_of_le_left h1.le
  · exact le_max_of_le_left h2.symm.le

/-- The tips that meet `a` no higher than `b` does: the vertex at which `a` and `b` meet. -/
noncomputable def mergeCluster (G : Gen ι) (a b : ι) : Finset ι :=
  univ.filter fun c => G a c ≤ G a b

theorem mem_mergeCluster {a b c : ι} : c ∈ mergeCluster G a b ↔ G a c ≤ G a b := by
  simp [mergeCluster]

theorem cluster_le_of_mem_mergeCluster (h : IsTreeGen Finset.univ G) {a b x y : ι}
    (hx : x ∈ mergeCluster G a b) (hy : y ∈ mergeCluster G a b) : G x y ≤ G a b := by
  have hle := h.le_max x a y
  rw [h.1 x (Finset.mem_univ x) a (Finset.mem_univ a)] at hle
  exact hle.trans (max_le (mem_mergeCluster.1 hx) (mem_mergeCluster.1 hy))

theorem mem_interiorClustersOfGen_mergeCluster (h : IsTreeGen Finset.univ G) {a b : ι}
    (hab : a ≠ b) : mergeCluster G a b ∈ interiorClustersOfGen G := by
  have ha : a ∈ mergeCluster G a b :=
    mem_mergeCluster.2 (h.2.1 a (Finset.mem_univ a) b (Finset.mem_univ b) hab).le
  have hb : b ∈ mergeCluster G a b := mem_mergeCluster.2 le_rfl
  refine Finset.mem_filter.2 ⟨mem_clustersOfGen.2 ⟨⟨a, ha⟩, ?_⟩,
    Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩⟩
  intro i hi i' hi' k hk j hj
  have hj' : G a b < G a j := lt_of_not_ge fun hle =>
    (Finset.mem_sdiff.1 hj).2 (mem_mergeCluster.2 hle)
  have h2 := h.le_max a k j
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd (h3.trans (mem_mergeCluster.1 hk)) (not_le.2 hj')
  · exact lt_of_le_of_lt (cluster_le_of_mem_mergeCluster h hi hi') (lt_of_lt_of_le hj' h3)

theorem clusterHeight_mergeCluster (h : IsTreeGen Finset.univ G) {a b : ι} (hab : a ≠ b) :
    clusterHeight G (mergeCluster G a b) = G a b :=
  clusterHeight_eq (fun _ hx _ hy _ => cluster_le_of_mem_mergeCluster h hx hy)
    ⟨a, mem_mergeCluster.2 (h.2.1 a (Finset.mem_univ a) b (Finset.mem_univ b) hab).le, b,
      mem_mergeCluster.2 le_rfl, hab, rfl⟩

/-- A set of tips is at least as high as any two of its tips meet. -/
theorem le_clusterHeight {B : Finset ι} {a b : ι} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    G a b ≤ clusterHeight G B := by
  have hmem : (a, b) ∈ B.offDiag := Finset.mem_offDiag.2 ⟨ha, hb, hab⟩
  rw [clusterHeight, dif_pos ⟨_, hmem⟩]
  exact Finset.le_sup' (fun p : ι × ι => G p.1 p.2) hmem

end Ultra

/-! ### Ranks -/

section Ranks

variable {G : Gen ι}

/-- The rank of a vertex: the number of vertices with at least two tips strictly lower. -/
noncomputable def rankOf (G : Gen ι) (B : Finset ι) : ℕ :=
  ((interiorClustersOfGen G).filter fun B' => clusterHeight G B' < clusterHeight G B).card

theorem mem_rankedClustersOfGen_iff {B : Finset ι} {j : ℕ} :
    (B, j) ∈ rankedClustersOfGen G ↔ B ∈ interiorClustersOfGen G ∧ j = rankOf G B := by
  unfold rankedClustersOfGen
  simp only [Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨B', hB', rfl, rfl⟩; exact ⟨hB', rfl⟩
  · rintro ⟨hB, rfl⟩; exact ⟨B, hB, rfl, rfl⟩

theorem rankOf_le_rankOf {B B' : Finset ι} (h : clusterHeight G B ≤ clusterHeight G B') :
    rankOf G B ≤ rankOf G B' :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hlt => lt_of_lt_of_le hlt h)

theorem rankOf_lt_rankOf {B B' : Finset ι} (hB : B ∈ interiorClustersOfGen G)
    (h : clusterHeight G B < clusterHeight G B') : rankOf G B < rankOf G B' := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (Finset.monotone_filter_right _ fun _ _ hlt => hlt.trans h) |>.2 ⟨B, ?_, ?_⟩)
  · exact Finset.mem_filter.2 ⟨hB, h⟩
  · intro hmem; exact lt_irrefl _ (Finset.mem_filter.1 hmem).2

/-- With distinct heights, a rank belongs to one vertex only. -/
theorem eq_of_rankOf_eq (hd : DistinctClusterHeights G) {B B' : Finset ι}
    (hB : B ∈ interiorClustersOfGen G) (hB' : B' ∈ interiorClustersOfGen G)
    (e : rankOf G B = rankOf G B') : B = B' := by
  rcases lt_trichotomy (clusterHeight G B) (clusterHeight G B') with h | h | h
  · exact absurd e (rankOf_lt_rankOf hB h).ne
  · exact hd B hB B' hB' h
  · exact absurd e (rankOf_lt_rankOf hB' h).ne'

/-- With distinct heights, the height of the vertex of rank `j` is entry `j` of the heights in
order of rank. -/
theorem rankHeights_apply_of_mem (hd : DistinctClusterHeights G) {k j : ℕ} (hj : j < k)
    {B : Finset ι} (hB : (B, j) ∈ rankedClustersOfGen G) :
    rankHeights G k ⟨j, hj⟩ = clusterHeight G B := by
  classical
  rw [rankHeights, Finset.sum_eq_single B]
  · rw [if_pos hB]
  · intro B' _ hne
    rw [if_neg]
    intro hB'
    obtain ⟨h1, e1⟩ := mem_rankedClustersOfGen_iff.1 hB
    obtain ⟨h2, e2⟩ := mem_rankedClustersOfGen_iff.1 hB'
    exact hne (eq_of_rankOf_eq hd h2 h1 (e2.symm.trans e1))
  · intro h; exact absurd (Finset.mem_univ _) h

end Ranks

/-! ### Rebuilding a tree from its ranked tree and its heights -/

/-- The ranks of the vertices of the ranked clusters `R` above both `a` and `b`. -/
def aboveRanks (R : Finset (Finset ι × ℕ)) (a b : ι) : Finset ℕ :=
  (R.filter fun p => a ∈ p.1 ∧ b ∈ p.1).image Prod.snd

theorem mem_aboveRanks {R : Finset (Finset ι × ℕ)} {a b : ι} {j : ℕ} :
    j ∈ aboveRanks R a b ↔ ∃ B, (B, j) ∈ R ∧ a ∈ B ∧ b ∈ B := by
  simp only [aboveRanks, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨B, j', ⟨h, ha, hb⟩, rfl⟩; exact ⟨B, h, ha, hb⟩
  · rintro ⟨B, h, ha, hb⟩; exact ⟨B, j, ⟨h, ha, hb⟩, rfl⟩

/-- The smallest rank of a vertex of the ranked clusters `R` above both `a` and `b`; `0` when
there is none. -/
noncomputable def mergeRank (R : Finset (Finset ι × ℕ)) (a b : ι) : ℕ :=
  if h : (aboveRanks R a b).Nonempty then (aboveRanks R a b).min' h else 0

/-- The matrix with sampling times `d`, ranked tree `r` and heights in order of rank `x`: two
different tips meet at the height of the vertex of smallest rank above both. -/
noncomputable def genOf (d : ι → ℝ) (r : RankedTree ι) (x : Fin (Fintype.card ι - 1) → ℝ) :
    Gen ι := fun a b =>
  if a = b then d a
  else if h : mergeRank r.rankedClusters a b < Fintype.card ι - 1 then
    x ⟨mergeRank r.rankedClusters a b, h⟩
  else 0

theorem measurable_genOf (d : ι → ℝ) (r : RankedTree ι) : Measurable (genOf d r) := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  unfold genOf
  by_cases hab : a = b
  · simp only [hab, if_true]; exact measurable_const
  · simp only [hab, if_false]
    by_cases hm : mergeRank r.rankedClusters a b < Fintype.card ι - 1
    · simp only [hm, dif_pos]; exact measurable_pi_apply _
    · simp only [hm, dif_neg, not_false_eq_true]; exact measurable_const

/-- **A time-tree on all the tips is rebuilt from its sampling times, its ranked tree and its
heights in order of rank.** -/
theorem genOf_rankHeights (t : TimeTree ι) (ht : t.tips = Finset.univ) (hd : t.DistinctHeights) :
    genOf (fun i => t.toGen i i) (t.toRanked hd) (rankHeights t.toGen (Fintype.card ι - 1))
      = t.toGen := by
  set G := t.toGen with hG
  set r := t.toRanked hd with hr
  have htree : IsTreeGen Finset.univ G := (exists_timeTree_iff.1 ⟨t, ht, rfl⟩).2
  have hdist : DistinctClusterHeights G := (TimeTree.distinctClusterHeights_toGen_iff t ht).2 hd
  have hR : rankedClustersOfGen G = r.rankedClusters := TimeTree.rankedClustersOfGen_toGen t ht hd
  have hleaf : r.leafCount = Fintype.card ι := by
    rw [← RankedTree.card_tips, hr, TimeTree.tips_toRanked, ht, Finset.card_univ]
  funext a b
  unfold genOf
  by_cases hab : a = b
  · rw [if_pos hab, hab]
  rw [if_neg hab]
  -- the vertex at which `a` and `b` meet, and its rank
  set B := mergeCluster G a b
  have hBi := mem_interiorClustersOfGen_mergeCluster htree hab
  have hBR : (B, rankOf G B) ∈ r.rankedClusters := by
    rw [← hR]; exact mem_rankedClustersOfGen_iff.2 ⟨hBi, rfl⟩
  have haB : a ∈ B :=
    mem_mergeCluster.2 (htree.2.1 a (Finset.mem_univ a) b (Finset.mem_univ b) hab).le
  have hbB : b ∈ B := mem_mergeCluster.2 le_rfl
  have hmemB : rankOf G B ∈ aboveRanks r.rankedClusters a b :=
    mem_aboveRanks.2 ⟨B, hBR, haB, hbB⟩
  have hne : (aboveRanks r.rankedClusters a b).Nonempty := ⟨_, hmemB⟩
  have hrank : mergeRank r.rankedClusters a b = rankOf G B := by
    unfold mergeRank
    rw [dif_pos hne]
    refine le_antisymm (Finset.min'_le _ _ hmemB) ?_
    obtain ⟨B', hpR, haB', hbB'⟩ := mem_aboveRanks.1 (Finset.min'_mem _ hne)
    generalize (aboveRanks r.rankedClusters a b).min' hne = m at hpR ⊢
    rw [← hR] at hpR
    obtain ⟨-, hj⟩ := mem_rankedClustersOfGen_iff.1 hpR
    rw [hj]
    refine rankOf_le_rankOf ?_
    rw [clusterHeight_mergeCluster htree hab]
    exact le_clusterHeight haB' hbB' hab
  have hlt : mergeRank r.rankedClusters a b < Fintype.card ι - 1 := by
    rw [hrank, ← hleaf]; exact r.lt_of_mem_rankedClusters hBR
  rw [dif_pos hlt]
  have hBR' : (B, mergeRank r.rankedClusters a b) ∈ rankedClustersOfGen G := by
    rw [hrank]; exact mem_rankedClustersOfGen_iff.2 ⟨hBi, rfl⟩
  rw [rankHeights_apply_of_mem hdist hlt hBR', clusterHeight_mergeCluster htree hab]

/-! ### The reference measure -/

/-- The heights for which `genOf d r x` is the matrix of a time-tree with ranked tree `r` and
heights in order of rank `x`. -/
def validHeights (d : ι → ℝ) (r : RankedTree ι) : Set (Fin (Fintype.card ι - 1) → ℝ) :=
  {x | rankedOfGen (genOf d r x) = some r ∧ rankHeights (genOf d r x) (Fintype.card ι - 1) = x}

theorem measurableSet_validHeights (d : ι → ℝ) (r : RankedTree ι) :
    MeasurableSet (validHeights d r) :=
  (measurable_genOf d r (measurableSet_rankedOfGen_eq_some r)).inter
    (measurableSet_eq_fun ((measurable_rankHeights _).comp (measurable_genOf d r)) measurable_id)

/-- The ranked trees on all the tips. -/
abbrev RankedTrees (ι : Type*) [Fintype ι] [DecidableEq ι] : Type _ :=
  {r : RankedTree ι // r.tips = Finset.univ}

instance : Finite (RankedTrees ι) := finite_rankedTree_tips_univ.to_subtype

noncomputable instance : Fintype (RankedTrees ι) := Fintype.ofFinite _

/-- The time-tree with sampling times `d`, ranked tree `r` and heights in order of rank `x`. -/
noncomputable def treeOfHeights [Nonempty ι] (d : ι → ℝ) (r : RankedTree ι)
    (x : Fin (Fintype.card ι - 1) → ℝ) : TimeTree ι :=
  treeOfGen (genOf d r x)

theorem measurable_treeOfHeights [Nonempty ι] (d : ι → ℝ) (r : RankedTree ι) :
    Measurable (treeOfHeights d r) :=
  measurable_treeOfGen.comp (measurable_genOf d r)

/-- The reference measure on time-trees with sampling times `d`: for each ranked tree on all the
tips, Lebesgue measure on the heights of its interior vertices in order of rank, carried to the
time-trees. -/
noncomputable def refMeasure [Nonempty ι] (d : ι → ℝ) : Measure (TimeTree ι) :=
  Measure.sum fun r : RankedTrees ι =>
    ((volume : Measure (Fin (Fintype.card ι - 1) → ℝ)).restrict (validHeights d r.1)).map
      (treeOfHeights d r.1)

open Classical in
/-- The density of the coalescent at the time-tree `t`: `rankDens θ s t₀ r` at the heights of its
interior vertices in order of rank, `r` its ranked tree; `0` when it has none. -/
noncomputable def treeDens (θ : ℝ) (s : ι → ℝ) (t₀ : ℝ) (t : TimeTree ι) : ℝ≥0∞ :=
  ∑ r : RankedTrees ι, if rankedOfGen t.toGen = some r.1 then
    rankDens θ s t₀ r.1 (rankHeights t.toGen (Fintype.card ι - 1)) else 0

theorem measurable_rankDens (θ : ℝ) (s : ι → ℝ) (t₀ : ℝ) (r : RankedTree ι) :
    Measurable (rankDens θ s t₀ r) :=
  (measurable_histDens θ _ _ _).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem measurable_treeDens (θ : ℝ) (s : ι → ℝ) (t₀ : ℝ) : Measurable (treeDens θ s t₀) := by
  refine Finset.measurable_sum _ fun r _ => Measurable.ite ?_ ?_ measurable_const
  · exact TimeTree.measurable_toGen (measurableSet_rankedOfGen_eq_some r.1)
  · exact (measurable_rankDens θ s t₀ r.1).comp
      ((measurable_rankHeights _).comp TimeTree.measurable_toGen)

/-- On the valid heights, the density at the rebuilt tree is `rankDens` at the heights. -/
theorem treeDens_treeOfHeights [Nonempty ι] (θ : ℝ) (s : ι → ℝ) (t₀ : ℝ) {d : ι → ℝ}
    (r : RankedTrees ι) {x : Fin (Fintype.card ι - 1) → ℝ} (hx : x ∈ validHeights d r.1) :
    treeDens θ s t₀ (treeOfHeights d r.1 x) = rankDens θ s t₀ r.1 x := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨u, hd, hu, huG, -⟩ := rankedOfGen_eq_some_iff.1 h1
  have hG : (treeOfHeights d r.1 x).toGen = genOf d r.1 x :=
    toGen_treeOfGen ⟨u, hu, huG⟩
  unfold treeDens
  rw [hG, Finset.sum_eq_single r]
  · rw [if_pos h1, h2]
  · intro r' _ hne
    rw [if_neg]
    intro h
    rw [h1, Option.some.injEq] at h
    exact hne (Subtype.ext h.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
/-- The density at the time-tree `t` for a step density `D`: `rankDensOf D s t₀ r` at the heights
of its interior vertices in order of rank, `r` its ranked tree; `0` when it has none. -/
noncomputable def treeDensOf (D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞) (s : ι → ℝ) (t₀ : ℝ)
    (t : TimeTree ι) : ℝ≥0∞ :=
  ∑ r : RankedTrees ι, if rankedOfGen t.toGen = some r.1 then
    rankDensOf D s t₀ r.1 (rankHeights t.toGen (Fintype.card ι - 1)) else 0

theorem treeDens_eq_treeDensOf (θ : ℝ) (s : ι → ℝ) (t₀ : ℝ) :
    treeDens θ s t₀ = treeDensOf (stepDens θ) s t₀ := by
  funext t
  unfold treeDens treeDensOf
  simp_rw [rankDens_eq_rankDensOf]

theorem measurable_rankDensOf {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hD : ∀ (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)),
      Measurable fun y : Gen ι × ℝ × ℝ => D 𝒜 y.1 y.2.1 p y.2.2)
    (s : ι → ℝ) (t₀ : ℝ) (r : RankedTree ι) : Measurable (rankDensOf D s t₀ r) :=
  (measurable_histDensOf hD _ _ _).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem measurable_treeDensOf {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hD : ∀ (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)),
      Measurable fun y : Gen ι × ℝ × ℝ => D 𝒜 y.1 y.2.1 p y.2.2)
    (s : ι → ℝ) (t₀ : ℝ) : Measurable (treeDensOf D s t₀) := by
  refine Finset.measurable_sum _ fun r _ => Measurable.ite ?_ ?_ measurable_const
  · exact TimeTree.measurable_toGen (measurableSet_rankedOfGen_eq_some r.1)
  · exact (measurable_rankDensOf hD s t₀ r.1).comp
      ((measurable_rankHeights _).comp TimeTree.measurable_toGen)

/-- On the valid heights, the density at the rebuilt tree is `rankDensOf D` at the heights. -/
theorem treeDensOf_treeOfHeights [Nonempty ι] (D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞) (s : ι → ℝ)
    (t₀ : ℝ) {d : ι → ℝ} (r : RankedTrees ι) {x : Fin (Fintype.card ι - 1) → ℝ}
    (hx : x ∈ validHeights d r.1) :
    treeDensOf D s t₀ (treeOfHeights d r.1 x) = rankDensOf D s t₀ r.1 x := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨u, hd, hu, huG, -⟩ := rankedOfGen_eq_some_iff.1 h1
  have hG : (treeOfHeights d r.1 x).toGen = genOf d r.1 x :=
    toGen_treeOfGen ⟨u, hu, huG⟩
  unfold treeDensOf
  rw [hG, Finset.sum_eq_single r]
  · rw [if_pos h1, h2]
  · intro r' _ hne
    rw [if_neg]
    intro h
    rw [h1, Option.some.injEq] at h
    exact hne (Subtype.ext h.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### The density -/

/-- Under `treePrior`, the sampling times are on the diagonal of the matrix. -/
theorem ae_toGen_diag_treePrior [Nonempty ι] {Λ : ℝ ≃o ℝ} (s : ι → ℝ) (t₀ : ℝ) :
    ∀ᵐ t ∂treePrior Λ s t₀, ∀ i, t.toGen i i = s i := by
  have hS : MeasurableSet {G : Gen ι | ∀ i, G i i = s i} :=
    measurableSet_forall_of_countable fun i =>
      measurableSet_eq_fun (measurable_entry i i) measurable_const
  have hprior : ∀ᵐ G ∂prior Λ s t₀, ∀ i, G i i = s i := by
    unfold prior coal
    rw [ae_map_iff (measurable_run_clocks Λ _ _ _ t₀).aemeasurable hS]
    refine Filter.Eventually.of_forall fun E i => ?_
    rw [run_apply_of_mem_block Λ _ _ _ t₀ E valid_singletons {i}
      (mem_singletons_iff.2 ⟨i, rfl⟩) i (Finset.mem_singleton_self i) i
      (Finset.mem_singleton_self i)]
    simp [startGen]
  rw [← map_toGen_treePrior (Λ := Λ) s t₀] at hprior
  exact ae_of_ae_map TimeTree.measurable_toGen.aemeasurable hprior

/-- **The coalescent is a density on tree space, for any step density.** If `D` is a step density
of the time change `Λ`, the law of the time-tree is the reference measure `refMeasure s` with the
density `treeDensOf D s t₀`. -/
theorem treePrior_eq_withDensity_of [Nonempty ι] {Λ : ℝ ≃o ℝ} {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hD : IsStepDens Λ D) (s : ι → ℝ) (t₀ : ℝ) :
    treePrior Λ s t₀ = (refMeasure s).withDensity (treeDensOf D s t₀) := by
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
    rw [setLIntegral_map hS (measurable_treeDensOf hD.2 s t₀) (measurable_treeOfHeights s r.1),
      Measure.restrict_restrict (measurable_treeOfHeights s r.1 hS), Set.inter_comm]
    exact setLIntegral_congr_fun (hAm r) fun x hx => treeDensOf_treeOfHeights D s t₀ r hx.1
  -- the left side, ranked tree by ranked tree
  have hdisj : Pairwise (Function.onFun Disjoint fun r => S ∩ E r) := by
    intro r r' hne
    refine Set.disjoint_left.2 fun t ⟨_, hd, _, hr⟩ ⟨_, hd', _, hr'⟩ => hne (Subtype.ext ?_)
    rw [← hr, ← hr']
  have hcover : S =ᵐ[treePrior Λ s t₀] ⋃ r, S ∩ E r := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_treePrior (Λ := Λ) s t₀] with t ⟨ht, hd⟩
    constructor
    · intro htS
      have hr : (t.toRanked hd).tips = Finset.univ := by rw [TimeTree.tips_toRanked, ht]
      exact Set.mem_iUnion.2 ⟨⟨t.toRanked hd, hr⟩, htS, hd, ht, rfl⟩
    · intro h
      obtain ⟨r, htS, -⟩ := Set.mem_iUnion.1 h
      exact htS
  have hL : ∀ r : RankedTrees ι, treePrior Λ s t₀ (S ∩ E r)
      = ∫⁻ x in A r, rankDensOf D s t₀ r.1 x := by
    intro r
    rw [← treePrior_ranked_rankHeights_of hD s t₀ r.1 r.2 (hAm r)]
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [ae_toGen_diag_treePrior (Λ := Λ) s t₀] with t hdiag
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

/-- **The coalescent is a density on tree space.** For a constant population size `θ`, the law of
the time-tree is the reference measure `refMeasure s` with the density `treeDens θ s t₀`. -/
@[cites rodrigo1999 drummond2002
  "the coalescent with dated tips and its density"
  with PhyloLean.treePrior]
theorem treePrior_eq_withDensity [Nonempty ι] {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ}
    (hΛ : IsConstRate Λ θ) (s : ι → ℝ) (t₀ : ℝ) :
    treePrior Λ s t₀ = (refMeasure s).withDensity (treeDens θ s t₀) := by
  rw [treeDens_eq_treeDensOf]
  exact treePrior_eq_withDensity_of (isStepDens_stepDens hθ hΛ) s t₀

end PhyloLean
