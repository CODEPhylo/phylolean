import PhyloLean.Coalescent.DensityTree

/-!
# The heights of a tree in order of rank

`heightsOf G k L` lists the heights in the matrix `G` along a history `L`. Here the heights are
read off the matrix alone: `rankHeights G k j` is the height of the interior vertex of rank `j`.
When `L` builds the ranked tree of `G` the two agree, so the density theorems of `DensityTree` can
be stated without a history. For dated tips the density itself depends on which pairs merge; it is
taken along `historyOf r`, a fixed history that builds the ranked tree `r`.

| Object | Meaning |
|---|---|
| `rankHeights G k` | entry `j` is the height of the interior vertex of rank `j` of the matrix `G` |
| `historyOf r` | a history that builds the ranked tree `r`, when `r` has all the tips |
| `rankDens θ s t₀ r` | the density of the heights in order of rank on the ranked tree `r`: `histDens` along `historyOf r` |

| Theorem | Statement |
|---|---|
| `measurable_rankHeights` | the heights in order of rank are a measurable function of the matrix |
| `rankHeights_eq_heightsOf` | they are `heightsOf G k L` for any history `L` that builds the ranked tree of `G` |
| `prior_ranked_rankHeights`, `treePrior_ranked_rankHeights` | under `prior` and `treePrior`, the probability of the ranked tree `r` with heights in order of rank in `A` is the integral over `A` of `rankDens θ s t₀ r`, for a constant population size `θ` |
| `treePrior_ranked_rankHeights_contemporaneous` | with contemporaneous tips the density is `contDens`, the same for every ranked tree |
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The heights in order of rank -/

open Classical in
/-- The heights of the interior vertices of the matrix `G` in order of rank: entry `j` is the
height of the vertex of rank `j`, and `0` when there is none. When `G` is the matrix of a ranked
tree there is exactly one vertex of each rank below the number of interior vertices. -/
noncomputable def rankHeights (G : Gen ι) (k : ℕ) : Fin k → ℝ := fun j =>
  ∑ B : Finset ι, if (B, (j : ℕ)) ∈ rankedClustersOfGen G then clusterHeight G B else 0

/-- **The heights in order of rank are a measurable function of the matrix.** -/
theorem measurable_rankHeights (k : ℕ) : Measurable fun G : Gen ι => rankHeights G k := by
  classical
  refine measurable_pi_iff.2 fun j => ?_
  refine Finset.measurable_sum _ fun B _ => ?_
  have hS : MeasurableSet {G : Gen ι | (B, (j : ℕ)) ∈ rankedClustersOfGen G} :=
    measurable_rankedClustersOfGen
      (MeasurableSpace.measurableSet_top (s := {R : Finset (Finset ι × ℕ) | (B, (j : ℕ)) ∈ R}))
  exact Measurable.ite hS (measurable_clusterHeight B) measurable_const

theorem mem_clustersOfHistory {L : List (Sym2 (Finset ι))} {B : Finset ι} {j : ℕ} :
    (B, j) ∈ clustersOfHistory L ↔ ∃ p, L[j]? = some p ∧ pairUnion p = B := by
  unfold clustersOfHistory
  simp only [List.mem_toFinset, List.mem_map, List.mem_zipIdx_iff_getElem?, Prod.mk.injEq,
    Prod.exists]
  constructor
  · rintro ⟨p, i, h, rfl, rfl⟩; exact ⟨p, h, rfl⟩
  · rintro ⟨p, h, rfl⟩; exact ⟨p, j, h, rfl, rfl⟩

/-- Entry `j` of `heightsOf G k L` is the height of the union of the `j`-th pair of `L`. -/
theorem heightsOf_apply (G : Gen ι) : ∀ (k : ℕ) (L : List (Sym2 (Finset ι))) (j : Fin k)
    (p : Sym2 (Finset ι)), L[(j : ℕ)]? = some p → heightsOf G k L j = clusterHeight G (pairUnion p)
  | 0, _, j, _, _ => j.elim0
  | k + 1, [], j, p, h => by simp at h
  | k + 1, q :: L, j, p, h => by
    revert h
    induction j using Fin.cases with
    | zero =>
      intro h
      simp only [heightsOf, Fin.cons_zero]
      simp only [Fin.val_zero, List.getElem?_cons_zero, Option.some.injEq] at h
      rw [h]
    | succ i =>
      intro h'
      simp only [heightsOf, Fin.cons_succ]
      simp only [Fin.val_succ, List.getElem?_cons_succ] at h'
      exact heightsOf_apply G k L i p h'

/-- **The heights in order of rank are the heights along any history that builds the ranked
tree.** -/
theorem rankHeights_eq_heightsOf {G : Gen ι} {L : List (Sym2 (Finset ι))} {k : ℕ}
    (hG : rankedClustersOfGen G = clustersOfHistory L) (hlen : L.length = k) :
    rankHeights G k = heightsOf G k L := by
  classical
  funext j
  have hj : (j : ℕ) < L.length := hlen ▸ j.isLt
  set p := L[(j : ℕ)] with hp
  have hsome : L[(j : ℕ)]? = some p := List.getElem?_eq_getElem hj
  rw [heightsOf_apply G k L j p hsome, rankHeights]
  simp only [hG]
  rw [Finset.sum_eq_single (pairUnion p)]
  · rw [if_pos (mem_clustersOfHistory.2 ⟨p, hsome, rfl⟩)]
  · intro B _ hB
    rw [if_neg]
    intro hmem
    obtain ⟨q, hq, rfl⟩ := mem_clustersOfHistory.1 hmem
    rw [hsome, Option.some.injEq] at hq
    exact hB (by rw [hq])
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A matrix with the ranked tree `r` has its heights in order of rank along any history that
builds `r`. -/
theorem rankHeights_eq_heightsOf_of_rankedOfGen {G : Gen ι} {r : RankedTree ι}
    (h : rankedOfGen G = some r) {L : List (Sym2 (Finset ι))}
    (hrL : r.rankedClusters = clustersOfHistory L) {k : ℕ} (hlen : L.length = k) :
    rankHeights G k = heightsOf G k L :=
  rankHeights_eq_heightsOf ((rankedClustersOfGen_of_rankedOfGen h).trans hrL) hlen

/-! ### A history for each ranked tree -/

open Classical in
/-- A history that builds the ranked tree `r`, when `r` has all the tips; the empty history
otherwise. -/
noncomputable def historyOf (r : RankedTree ι) : List (Sym2 (Finset ι)) :=
  if h : 1 ≤ Fintype.card ι ∧ r.tips = Finset.univ then
    Classical.choose (exists_history_of_ranked h.1 r h.2)
  else []

theorem historyOf_spec (r : RankedTree ι) (hr : r.tips = Finset.univ) :
    IsHistory (singletons ι) (historyOf r) ∧ (historyOf r).length = Fintype.card ι - 1 ∧
      r.rankedClusters = clustersOfHistory (historyOf r) := by
  have h : 1 ≤ Fintype.card ι ∧ r.tips = Finset.univ := ⟨by
    obtain ⟨x, -⟩ := r.tips_nonempty
    exact Fintype.card_pos_iff.2 ⟨x⟩, hr⟩
  unfold historyOf
  rw [dif_pos h]
  exact Classical.choose_spec (exists_history_of_ranked h.1 r h.2)

/-- The density of the heights in order of rank on the ranked tree `r`, for the coalescent with
sampling times `s` and floor `t₀` at constant population size `θ`: `histDens` along the history
`historyOf r`. -/
noncomputable def rankDens (θ : ℝ) (s : ι → ℝ) (t₀ : ℝ) (r : RankedTree ι) :
    (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞ :=
  histDens θ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ (historyOf r)

/-- The density of the heights in order of rank on the ranked tree `r`, for a step density `D`:
`histDensOf D` along the history `historyOf r`. -/
noncomputable def rankDensOf (D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞) (s : ι → ℝ) (t₀ : ℝ)
    (r : RankedTree ι) : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞ :=
  histDensOf D (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ (historyOf r)

theorem rankDens_eq_rankDensOf (θ : ℝ) (s : ι → ℝ) (t₀ : ℝ) (r : RankedTree ι) :
    rankDens θ s t₀ r = rankDensOf (stepDens θ) s t₀ r :=
  funext fun x => histDens_eq_histDensOf θ _ _ _ _ _ x

/-! ### The density without a history -/

theorem setOf_rankHeights_eq (r : RankedTree ι) (hr : r.tips = Finset.univ)
    (A : Set (Fin (Fintype.card ι - 1) → ℝ)) :
    {G : Gen ι | rankedOfGen G = some r ∧ rankHeights G (Fintype.card ι - 1) ∈ A}
      = {G : Gen ι | rankedOfGen G = some r ∧
          heightsOf G (Fintype.card ι - 1) (historyOf r) ∈ A} := by
  obtain ⟨-, hlen, hrL⟩ := historyOf_spec r hr
  ext G
  constructor
  · rintro ⟨h, hA⟩
    exact ⟨h, rankHeights_eq_heightsOf_of_rankedOfGen h hrL hlen ▸ hA⟩
  · rintro ⟨h, hA⟩
    exact ⟨h, (rankHeights_eq_heightsOf_of_rankedOfGen h hrL hlen).symm ▸ hA⟩

/-- **The density of the coalescent with dated tips, under the law of the matrix, for any step density** `D`: as `prior_ranked_rankHeights`, with `rankDensOf D`. -/
theorem prior_ranked_rankHeights_of {Λ : ℝ ≃o ℝ} {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞} (hD : IsStepDens Λ D)
    (s : ι → ℝ) (t₀ : ℝ) (r : RankedTree ι) (hr : r.tips = Finset.univ)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    prior Λ s t₀ {G | rankedOfGen G = some r ∧ rankHeights G (Fintype.card ι - 1) ∈ A}
      = ∫⁻ x in A, rankDensOf D s t₀ r x := by
  obtain ⟨hL, hlen, hrL⟩ := historyOf_spec r hr
  have hn : 1 ≤ Fintype.card ι := by
    have := r.tips_nonempty
    rw [hr] at this
    obtain ⟨x, -⟩ := this
    exact Fintype.card_pos_iff.2 ⟨x⟩
  rw [setOf_rankHeights_eq r hr A]
  exact prior_ranked_heights_of hD s t₀ hn r hr _ hL hlen hrL hA

/-- **The density of the coalescent with dated tips, under the law of the matrix**, for a constant
population size `θ`. The probability under `prior` that the matrix has the ranked tree `r` and that
the heights of its interior vertices, in order of rank, lie in `A`, is the integral over `A` of
`rankDens θ s t₀ r`. -/
theorem prior_ranked_rankHeights {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ θ)
    (s : ι → ℝ) (t₀ : ℝ) (r : RankedTree ι) (hr : r.tips = Finset.univ)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    prior Λ s t₀ {G | rankedOfGen G = some r ∧ rankHeights G (Fintype.card ι - 1) ∈ A}
      = ∫⁻ x in A, rankDens θ s t₀ r x := by
  rw [rankDens_eq_rankDensOf θ s t₀ r]
  exact prior_ranked_rankHeights_of (isStepDens_stepDens hθ hΛ) s t₀ r hr hA


/-- **The density of the coalescent with dated tips, on time-trees, for any step density** `D`: as `treePrior_ranked_rankHeights`, with `rankDensOf D`. -/
theorem treePrior_ranked_rankHeights_of [Nonempty ι] {Λ : ℝ ≃o ℝ} {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞} (hD : IsStepDens Λ D) (s : ι → ℝ) (t₀ : ℝ) (r : RankedTree ι) (hr : r.tips = Finset.univ)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    treePrior Λ s t₀
        {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
          rankHeights t.toGen (Fintype.card ι - 1) ∈ A}
      = ∫⁻ x in A, rankDensOf D s t₀ r x := by
  obtain ⟨hL, hlen, hrL⟩ := historyOf_spec r hr
  have e : {t : TimeTree ι | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
        rankHeights t.toGen (Fintype.card ι - 1) ∈ A}
      = {t : TimeTree ι | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
        heightsOf t.toGen (Fintype.card ι - 1) (historyOf r) ∈ A} := by
    ext t
    constructor
    · rintro ⟨hd, ht, hrt, hA'⟩
      have hG : rankedOfGen t.toGen = some r := by rw [rankedOfGen_eq t ht rfl hd, hrt]
      exact ⟨hd, ht, hrt, rankHeights_eq_heightsOf_of_rankedOfGen hG hrL hlen ▸ hA'⟩
    · rintro ⟨hd, ht, hrt, hA'⟩
      have hG : rankedOfGen t.toGen = some r := by rw [rankedOfGen_eq t ht rfl hd, hrt]
      exact ⟨hd, ht, hrt, (rankHeights_eq_heightsOf_of_rankedOfGen hG hrL hlen).symm ▸ hA'⟩
  rw [e]
  exact treePrior_ranked_heights_of hD s t₀ r hr _ hL hlen hrL hA

/-- **The density of the coalescent with dated tips, on time-trees**, for a constant population
size `θ`. The probability that a draw from `treePrior` has the ranked tree `r` and that the heights
of its interior vertices, in order of rank, lie in `A`, is the integral over `A` of
`rankDens θ s t₀ r`. -/
theorem treePrior_ranked_rankHeights [Nonempty ι] {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ θ) (s : ι → ℝ) (t₀ : ℝ) (r : RankedTree ι) (hr : r.tips = Finset.univ)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    treePrior Λ s t₀
        {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
          rankHeights t.toGen (Fintype.card ι - 1) ∈ A}
      = ∫⁻ x in A, rankDens θ s t₀ r x := by
  rw [rankDens_eq_rankDensOf θ s t₀ r]
  exact treePrior_ranked_rankHeights_of (isStepDens_stepDens hθ hΛ) s t₀ r hr hA


/-- **The density of the coalescent with contemporaneous tips, on time-trees**, for a constant
population size `θ`. When all the tips are sampled at the time `s₀`, the probability that a draw
from `treePrior` has the ranked tree `r` and that the heights of its interior vertices, in order of
rank, lie in `A`, is the integral over `A` of `contDens`: the density
`∏_j (1/θ) exp(-C(n - j, 2) (x j - x (j - 1)) / θ)`, with `x (-1) = max t₀ s₀`, is the same for
every ranked tree. -/
theorem treePrior_ranked_rankHeights_contemporaneous [Nonempty ι] {θ : ℝ} (hθ : 0 < θ)
    {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ θ) (s : ι → ℝ) (t₀ s₀ : ℝ) (hs : ∀ i, s i = s₀)
    (r : RankedTree ι) (hr : r.tips = Finset.univ)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    treePrior Λ s t₀
        {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
          rankHeights t.toGen (Fintype.card ι - 1) ∈ A}
      = ∫⁻ x in A, contDens θ (Fintype.card ι - 1) (max t₀ s₀) x := by
  rw [treePrior_ranked_rankHeights hθ hΛ s t₀ r hr hA]
  obtain ⟨hL, hlen, -⟩ := historyOf_spec r hr
  have hc : (singletons ι).card = Fintype.card ι - 1 + 1 := by
    rw [card_singletons_eq]
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    omega
  have hb : ∀ Z ∈ singletons ι, birth (startGen s) Z t₀ = max t₀ s₀ := by
    intro Z hZ
    obtain ⟨i, rfl⟩ := mem_singletons_iff.1 hZ
    rw [birth_startGen_singleton_eq, hs i]
  refine lintegral_congr fun x => ?_
  exact histDens_eq_contDens _ _ _ _ _ valid_singletons hc hb _ hL hlen x

end PhyloLean
