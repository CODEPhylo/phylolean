import PhyloLean.BirthDeath.Forward.FossilAgesChain
import PhyloLean.BirthDeath.Forward.FBDAgesWritten
import PhyloLean.Coalescent.RankedHistory

/-!
# The simulator of the fossilized birth-death tree given the origin, the taxa and their ages draws from the law

The simulator of `FossilAgesChain` goes back from the present: before each fossil it chooses the
number of lineages just younger than the fossil, makes the bifurcations at uniform times in
increasing order, each of a uniform pair of the lineages present, and makes the fossil a tip or a
sampled ancestor on a uniform lineage; after the last fossil it bifurcates down to one lineage at
the origin. Here the tree it draws is proved to have the law `fbdOriginAgesLaw`.

**The law of the tree drawn.** A run of the simulator is a set `A` of sampled ancestors, a
sequence of merges, each of two of the lineages present, and the heights of the merges in order.
The sequences of merges are the ranked trees on the taxa (`rankedHistoryEquiv`); the merges are of
lineages present when the heights are valid for the ranked tree (`validHeights`); the height of
the vertex of a sampled ancestor is its age, and the others have Lebesgue measure
(`saHeightMeasure`). The run has the density `fbdSimDens`: the probability density of its path
(`agesPathProb`, the product of the probabilities of the choices of the simulator), in the time
`u` of each bifurcation, `du = λ g(x) dx`. `fbdSimLaw` is the law of the tree of the run.

**The proof.** The path of a tree (`agesPathOf`) lists for each fossil, in order of age, the number
of lineages just younger than it, the taxa younger less the vertices below, and whether it is a
sampled ancestor. It is a path of the simulator (`agesPathFits_tree`): below a fossil age a tree
has fewer vertices than taxa (`nodesBelow_add_one_le_taxaBelow`), the vertices below an age being
merges of the taxa younger than it (`card_add_one_le_insideCount`). Its weight is the weight of
the tree (`agesPathWeight_tree`), so its probability density is the weight of the tree over
`G(0, m)` (`agesPathProb_tree`), the density of the law (`fbdOriginAgesNorm_eq_agesBack`).

**What is taken as the simulator.** The law of the run is given by its density, the product of
the probabilities of the choices. It is not built here from the uniform random numbers of an
implementation: that the times drawn uniform in `u` and sorted have the density `(j - l)! /
δ^{j-l}` on the increasing times, and that a path with the pairs and the lineages chosen is a run,
are read off the algorithm.

| Object | Meaning |
|---|---|
| `taxaBelow d s`, `nodesBelow x s` | the numbers of the taxa younger than `s` and of the vertices below `s` |
| `agesPathOf d x b L` | the path of a tree: for each fossil age, the number of lineages just younger less one, and whether a sampled ancestor |
| `simTimes T A τ x` | `∏ λ g(x_j)` over the bifurcations, on the heights increasing, positive and below the origin |
| `fbdSimDens T d A τ x` | the density of a run of the simulator |
| `fbdSimLaw T d` | **the law of the tree drawn by the simulator** |

| Theorem | Statement |
|---|---|
| `nodesBelow_add_one_le_taxaBelow` | below an age that some taxon is younger than, a tree has fewer vertices than taxa |
| `agesPathFits_tree` | **the path of a tree is a path of the simulator** |
| `agesPathWeight_tree` | **the weight of the path of a tree is the weight of the tree** |
| `agesPathProb_tree` | the probability density of the path of a tree is the weight of the tree over `G(0, m)` |
| `fbdSimLaw_eq` | **the tree drawn by the simulator has the law `fbdOriginAgesLaw`** |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The path of a tree -/

/-- The number of the taxa younger than the age `s`. -/
noncomputable def taxaBelow (d : ι → ℝ) (s : ℝ) : ℕ := (Finset.univ.filter fun i => d i < s).card

/-- The number of the vertices below the height `s`. -/
noncomputable def nodesBelow {k : ℕ} (x : Fin k → ℝ) (s : ℝ) : ℕ := (Finset.univ.filter fun j => x j < s).card

theorem nodesBelow_mono {k : ℕ} (x : Fin k → ℝ) {s s' : ℝ} (h : s ≤ s') :
    nodesBelow x s ≤ nodesBelow x s' :=
  Finset.card_le_card fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ j, (Finset.mem_filter.1 hj).2.trans_le h⟩

/-- A vertex at the height `s` is below `s' > s` and not below `s`. -/
theorem nodesBelow_succ_le {k : ℕ} (x : Fin k → ℝ) {s s' : ℝ} (h : s < s') {j : Fin k}
    (hj : x j = s) : nodesBelow x s + 1 ≤ nodesBelow x s' := by
  unfold nodesBelow
  have hnot : j ∉ Finset.univ.filter fun j => x j < s := by simp [hj]
  rw [← Finset.card_insert_of_notMem hnot]
  refine Finset.card_le_card fun i hi => ?_
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj ▸ h⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.trans h⟩

/-- **The path of a tree**: for each fossil age `s`, in order, the number of lineages just younger
than `s` (the taxa younger than `s` less the vertices below `s`), less one, and whether the fossil
is a sampled ancestor. -/
noncomputable def agesPathOf (d : ι → ℝ) {k : ℕ} (x : Fin k → ℝ) (b : ℝ → Bool) (L : List ℝ) :
    List (ℝ × ℕ × Bool) :=
  L.map fun s => (s, taxaBelow d s - nodesBelow x s - 1, b s)

theorem agesPathOf_map_fst (d : ι → ℝ) {k : ℕ} (x : Fin k → ℝ) (b : ℝ → Bool) (L : List ℝ) :
    (agesPathOf d x b L).map Prod.fst = L := by
  simp [agesPathOf, Function.comp_def]

/-- Between two fossil ages next to each other there is one taxon more. -/
theorem taxaBelow_le_succ {d : ι → ℝ} (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) {s s' : ℝ}
    (hs : s ≠ 0) (h : ∀ i, s ≤ d i → d i < s' → d i = s) :
    taxaBelow d s' ≤ taxaBelow d s + 1 := by
  unfold taxaBelow
  have hsub : (Finset.univ.filter fun i => d i < s')
      ⊆ (Finset.univ.filter fun i => d i < s) ∪ (Finset.univ.filter fun i => d i = s) := by
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    by_cases hlt : d i < s
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, h i (not_lt.1 hlt) hi'⟩)
  have h1 : (Finset.univ.filter fun i => d i = s).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj => by
      have hi' := (Finset.mem_filter.1 hi).2
      have hj' := (Finset.mem_filter.1 hj).2
      exact hinj i j (hi'.trans hj'.symm) (hi' ▸ hs)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- **The path of a tree is a path of the simulator**: its numbers of lineages fit, when below
each fossil age there are fewer vertices than taxa, and the vertex of a sampled ancestor is at its
age. -/
theorem agesPathFits_agesPathOf {d : ι → ℝ} (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) {k : ℕ}
    (x : Fin k → ℝ) (b : ℝ → Bool)
    (hb : ∀ s s', b s = true → s < s' → nodesBelow x s + 1 ≤ nodesBelow x s') :
    ∀ (L : List ℝ) (j : ℕ), L.Pairwise (· < ·) → (∀ s ∈ L, s ≠ 0) →
      (∀ s ∈ L, nodesBelow x s + 1 ≤ taxaBelow d s) →
      (∀ s ∈ L, ∀ i, s ≤ d i → d i ∈ L) →
      (∀ s, L.head? = some s → taxaBelow d s - nodesBelow x s ≤ j) → (L = [] → 1 ≤ j) →
      AgesPathFits (agesPathOf d x b L) j
  | [], j, _, _, _, _, _, hnil => hnil rfl
  | s :: L, j, hpw, h0, hstar, hinv, hhead, _ => by
    have hs := hstar s (List.mem_cons_self)
    have hj := hhead s rfl
    obtain ⟨hsL, hpwL⟩ := List.pairwise_cons.1 hpw
    refine ⟨by omega, ?_⟩
    refine agesPathFits_agesPathOf hinj x b hb L _ hpwL
      (fun s' hs' => h0 s' (List.mem_cons_of_mem _ hs'))
      (fun s' hs' => hstar s' (List.mem_cons_of_mem _ hs')) ?_ ?_ ?_
    · intro s' hs' i hi
      have hlt : s < s' := hsL s' hs'
      rcases List.mem_cons.1 (hinv s List.mem_cons_self i (hlt.le.trans hi)) with h | h
      · exact absurd (h ▸ hi) (not_le.2 hlt)
      · exact h
    · intro s' hs'
      obtain ⟨L', rfl⟩ : ∃ L', L = s' :: L' := by
        cases L with
        | nil => simp at hs'
        | cons _ L' => exact ⟨L', by simp at hs'; rw [hs']⟩
      have hlt : s < s' := hsL s' List.mem_cons_self
      have hs's := hstar s' (List.mem_cons_of_mem _ List.mem_cons_self)
      have hN : taxaBelow d s' ≤ taxaBelow d s + 1 := by
        refine taxaBelow_le_succ hinj (h0 s List.mem_cons_self) fun i hi hi' => ?_
        rcases List.mem_cons.1 (hinv s List.mem_cons_self i hi) with h | h
        · exact h
        · rcases List.mem_cons.1 h with h | h
          · exact absurd h hi'.ne
          · exact absurd ((List.pairwise_cons.1 hpwL).1 _ h) (not_lt.2 hi'.le)
      have hK := nodesBelow_mono x hlt.le
      cases hbs : b s with
      | true =>
        have := hb s s' hbs hlt
        simp only [ite_true]; omega
      | false => simp only [Bool.false_eq_true, ite_false]; omega
    · intro _
      split_ifs <;> omega

/-! ### Below a fossil age a tree has fewer vertices than taxa -/

theorem mergeRank_le {R : Finset (Finset ι × ℕ)} {a b : ι} {j : ℕ} {B : Finset ι}
    (h : (B, j) ∈ R) (ha : a ∈ B) (hb : b ∈ B) : mergeRank R a b ≤ j := by
  have hj : j ∈ aboveRanks R a b := mem_aboveRanks.2 ⟨B, h, ha, hb⟩
  unfold mergeRank
  rw [dif_pos ⟨j, hj⟩]
  exact Finset.min'_le _ _ hj

/-- **Below an age that some taxon is younger than, a tree has fewer vertices than taxa**: the
vertices below `s` are merges of the taxa younger than `s`. For heights valid for the ranked tree
and increasing, the vertex of each sampled ancestor at its age. -/
theorem nodesBelow_add_one_le_taxaBelow [Nonempty ι] {d : ι → ℝ} {A : Finset ι}
    {τ : RankedTree ι} (hτ : τ.tips = Finset.univ) (hfit : FitsAncestors τ A)
    {x : Fin (Fintype.card ι - 1) → ℝ} (hv : x ∈ validHeights (saTimes d A) τ)
    (hmono : StrictMono x) (hpin : ∀ i, ∀ hi : i ∈ A, x ⟨parentRank τ i, hfit.1 i hi⟩ = d i)
    {s : ℝ} (hex : ∃ i, d i < s) : nodesBelow x s + 1 ≤ taxaBelow d s := by
  classical
  obtain ⟨hL, hlen, hrL⟩ := historyOf_spec τ hτ
  set S : Finset ι := Finset.univ.filter fun i => d i < s with hS
  set J : Finset ℕ := (Finset.univ.filter fun j : Fin (Fintype.card ι - 1) => x j < s).image
    Fin.val with hJdef
  have hJcard : J.card = nodesBelow x s := Finset.card_image_of_injective _ Fin.val_injective
  have hG : rankedClustersOfGen (genOf (saTimes d A) τ x) = τ.rankedClusters :=
    rankedClustersOfGen_of_rankedOfGen hv.1
  have hJ : ∀ j ∈ J, ∃ p, (historyOf τ)[j]? = some p ∧ pairUnion p ⊆ S := by
    intro j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hj'
    have hxj : x j < s := (Finset.mem_filter.1 hj).2
    have hjlt : (j : ℕ) < (historyOf τ).length := by rw [hlen]; exact j.isLt
    refine ⟨(historyOf τ)[(j : ℕ)], List.getElem?_eq_getElem hjlt, fun i hi => ?_⟩
    have hmem : (pairUnion (historyOf τ)[(j : ℕ)], (j : ℕ)) ∈ τ.rankedClusters := by
      rw [hrL]
      exact mem_clustersOfHistory.2 ⟨_, List.getElem?_eq_getElem hjlt, rfl⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
    by_cases hiA : i ∈ A
    · have hle : parentRank τ i ≤ j := mergeRank_le hmem hi hi
      have : x ⟨parentRank τ i, hfit.1 i hiA⟩ ≤ x j := hmono.monotone (Fin.mk_le_of_le_val hle)
      rw [← hpin i hiA]
      exact this.trans_lt hxj
    · have hcard : 1 < (pairUnion (historyOf τ)[(j : ℕ)]).card := by
        have hmem' := hmem
        rw [← hG] at hmem'
        exact (Finset.mem_filter.1 (mem_rankedClustersOfGen_iff.1 hmem').1).2
      obtain ⟨b, hb, hbi⟩ := Finset.exists_mem_ne hcard i
      have hlt := lt_genOf_of_mem_validHeights hv (a := i) (b := b) (Ne.symm hbi)
      have hmr : mergeRank τ.rankedClusters i b ≤ j := mergeRank_le hmem hi hb
      have hmr' : mergeRank τ.rankedClusters i b < Fintype.card ι - 1 := lt_of_le_of_lt hmr j.isLt
      unfold genOf at hlt
      rw [if_neg (Ne.symm hbi), dif_pos hmr'] at hlt
      have hst : saTimes d A i = d i := by simp [saTimes, hiA]
      rw [hst] at hlt
      have : x ⟨mergeRank τ.rankedClusters i b, hmr'⟩ ≤ x j :=
        hmono.monotone (Fin.mk_le_of_le_val hmr)
      exact (hlt.trans_le this).trans hxj
  by_cases hne : J.Nonempty
  · have h := card_add_one_le_insideCount S (historyOf τ) (singletons ι) hL J hJ hne
    rw [insideCount_singletons, hJcard] at h
    exact h
  · have h0 : J.card = 0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hne)
    obtain ⟨i, hi⟩ := hex
    have : 0 < S.card := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    rw [hJcard] at h0
    show nodesBelow x s + 1 ≤ S.card
    omega

/-! ### The fossil ages -/

theorem mem_fossilAges [Nonempty ι] {d : ι → ℝ} {s : ℝ} :
    s ∈ fossilAges d ↔ ∃ i, d i ≠ 0 ∧ d i = s := by
  rw [fossilAges, Multiset.mem_sort, Multiset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, rfl⟩

theorem pairwise_fossilAges [Nonempty ι] {d : ι → ℝ}
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) : (fossilAges d).Pairwise (· < ·) := by
  have hnd : (fossilAges d).Nodup := by
    rw [← Multiset.coe_nodup, fossilAges, Multiset.sort_eq]
    refine Multiset.Nodup.map_on (fun i hi j hj hij => ?_) (Finset.nodup _)
    exact hinj i j hij (Finset.mem_filter.1 hi).2
  have hsorted : (fossilAges d).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  exact (hsorted.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

/-- The product over the fossil ages in order is the product over the fossils. -/
theorem prod_map_fossilAges [Nonempty ι] (d : ι → ℝ) (F : ℝ → ℝ) :
    ((fossilAges d).map F).prod = ∏ i ∈ Finset.univ.filter (fun i => d i ≠ 0), F (d i) := by
  have hcoe : ((fossilAges d : List ℝ) : Multiset ℝ)
      = (Finset.univ.filter fun i => d i ≠ 0).val.map d := by
    rw [fossilAges, Multiset.sort_eq]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, hcoe, Multiset.map_map]
  rfl

theorem agesStrict_of {T : ℝ} : ∀ (L : List ℝ) (a : ℝ), L.Pairwise (· < ·) →
    (∀ s ∈ L, a < s) → (∀ s ∈ L, s < T) → a < T → AgesStrict T L a
  | [], _, _, _, _, h => h
  | s :: L, _, hpw, ha, hT, _ =>
    ⟨ha s List.mem_cons_self, agesStrict_of L s (List.pairwise_cons.1 hpw).2
      (List.pairwise_cons.1 hpw).1 (fun s' hs' => hT s' (List.mem_cons_of_mem _ hs'))
      (hT s List.mem_cons_self)⟩

/-! ### The path of a tree is a path of the simulator, with the weight of the tree -/

/-- Whether the fossil of the age `s` is a sampled ancestor. -/
noncomputable def isAncestorAge (d : ι → ℝ) (A : Finset ι) (s : ℝ) : Bool :=
  decide (∃ a ∈ A, d a = s)

/-- **The path of a tree is a path of the simulator**: for ages `≥ 0`, the fossil ages distinct,
at least one sample at the present; heights valid for the ranked tree and increasing, the vertex
of each sampled ancestor at its age. -/
theorem agesPathFits_tree [Nonempty ι] {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) {A : Finset ι}
    {τ : RankedTree ι} (hτ : τ.tips = Finset.univ) (hfit : FitsAncestors τ A)
    {x : Fin (Fintype.card ι - 1) → ℝ} (hv : x ∈ validHeights (saTimes d A) τ)
    (hmono : StrictMono x) (hpin : ∀ i, ∀ hi : i ∈ A, x ⟨parentRank τ i, hfit.1 i hi⟩ = d i) :
    AgesPathFits (agesPathOf d x (isAncestorAge d A) (fossilAges d)) (extantNum d) := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i, d i = 0 := by
    have : 0 < (Finset.univ.filter fun i => d i = 0).card := hm
    obtain ⟨i, hi⟩ := Finset.card_pos.1 this
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  have hpw := pairwise_fossilAges hinj
  have hpos : ∀ s ∈ fossilAges d, 0 < s := fun s hs => by
    obtain ⟨i, hi, rfl⟩ := mem_fossilAges.1 hs
    exact lt_of_le_of_ne (hd0 i) (Ne.symm hi)
  refine agesPathFits_agesPathOf hinj x _ ?_ _ _ hpw (fun s hs => (hpos s hs).ne') ?_ ?_ ?_
    (fun _ => hm)
  · intro s s' hb hlt
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ A, d a = s := by simpa [isAncestorAge] using hb
    exact nodesBelow_succ_le x hlt (hpin a ha)
  · intro s hs
    exact nodesBelow_add_one_le_taxaBelow hτ hfit hv hmono hpin ⟨i0, hi0 ▸ hpos s hs⟩
  · intro s hs i hi
    exact mem_fossilAges.2 ⟨i, ((hpos s hs).trans_le hi).ne', rfl⟩
  · intro s hs
    have hle : taxaBelow d s ≤ extantNum d := by
      refine Finset.card_le_card fun i hi => ?_
      have hi' : d i < s := (Finset.mem_filter.1 hi).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
      by_contra hne
      have hmem : d i ∈ fossilAges d := mem_fossilAges.2 ⟨i, hne, rfl⟩
      obtain ⟨L, hL⟩ : ∃ L, fossilAges d = s :: L := by
        cases h : fossilAges d with
        | nil => rw [h] at hs; simp at hs
        | cons _ L => rw [h] at hs; simp at hs; exact ⟨L, by rw [hs]⟩
      rw [hL] at hmem hpw
      rcases List.mem_cons.1 hmem with h | h
      · exact absurd h hi'.ne
      · exact absurd ((List.pairwise_cons.1 hpw).1 _ h) (not_lt.2 hi'.le)
    omega

/-- The weight of a path as a product over its fossils: `2^{j-1}` times `ψ (1 - r)` for a sampled
ancestor and `2 w(s)` for a fossil tip. -/
theorem agesPathWeight_eq_prod : ∀ (P : List (ℝ × ℕ × Bool)) (j : ℕ), AgesPathFits P j →
    agesPathWeight lam mu psi rho r P j
      = 2 ^ (j - 1) * (P.map fun e => if e.2.2 then psi * (1 - r)
          else 2 * saTip lam mu psi rho r e.1).prod
  | [], j, _ => by simp [agesPathWeight]
  | (s, i, b) :: P, j, hf => by
    obtain ⟨hij, hfP⟩ := hf
    have ih := agesPathWeight_eq_prod P _ hfP
    cases b with
    | true =>
      simp only [ite_true] at ih hfP
      simp only [agesPathWeight, ite_true, ih, List.map_cons, List.prod_cons]
      rw [show j - 1 = (j - (i + 1)) + (i + 1 - 1) by omega, pow_add]
      ring
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ih hfP
      simp only [agesPathWeight, Bool.false_eq_true, ite_false, ih, List.map_cons, List.prod_cons]
      rw [show i + 2 - 1 = i + 1 by omega, show j - 1 = (j - (i + 1)) + i by omega, pow_add,
        pow_succ]
      ring

/-- **The weight of the path of a tree is the weight of the tree**, the sampled ancestors among
the fossils. -/
theorem agesPathWeight_tree [Nonempty ι] {d : ι → ℝ}
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) {A : Finset ι}
    (hA : ∀ a ∈ A, d a ≠ 0) {k : ℕ} (x : Fin k → ℝ)
    (hf : AgesPathFits (agesPathOf d x (isAncestorAge d A) (fossilAges d)) (extantNum d)) :
    agesPathWeight lam mu psi rho r (agesPathOf d x (isAncestorAge d A) (fossilAges d))
        (extantNum d)
      = agesTaxaWeight lam mu psi rho r d A := by
  classical
  rw [agesPathWeight_eq_prod _ _ hf, agesPathOf, List.map_map,
    show ((fun e : ℝ × ℕ × Bool => if e.2.2 = true then psi * (1 - r)
          else 2 * saTip lam mu psi rho r e.1) ∘ fun s =>
          (s, taxaBelow d s - nodesBelow x s - 1, isAncestorAge d A s))
        = fun s => if isAncestorAge d A s then psi * (1 - r)
          else 2 * saTip lam mu psi rho r s from rfl,
    prod_map_fossilAges d (fun s => if isAncestorAge d A s then psi * (1 - r)
      else 2 * saTip lam mu psi rho r s), agesTaxaWeight,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => d i ≠ 0)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => ¬ d i ≠ 0), (if i ∈ A then psi * (1 - r) / 2
      else if d i = 0 then 1 else saTip lam mu psi rho r (d i)) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have h0 : d i = 0 := not_not.1 (Finset.mem_filter.1 hi).2
    have hiA : i ∉ A := fun h => hA i h h0
    simp [hiA, h0]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i => d i ≠ 0), (if i ∈ A then psi * (1 - r) / 2
        else if d i = 0 then 1 else saTip lam mu psi rho r (d i))
      = (1 / 2) ^ (Finset.univ.filter fun i => d i ≠ 0).card
        * ∏ i ∈ Finset.univ.filter (fun i => d i ≠ 0),
            (if isAncestorAge d A (d i) then psi * (1 - r) else 2 * saTip lam mu psi rho r (d i)) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : d i ≠ 0 := (Finset.mem_filter.1 hi).2
    have hiff : isAncestorAge d A (d i) = true ↔ i ∈ A := by
      simp only [isAncestorAge, decide_eq_true_eq]
      constructor
      · rintro ⟨a, ha, he⟩
        exact hinj a i he (he ▸ hne) ▸ ha
      · exact fun h => ⟨i, h, rfl⟩
    by_cases hiA : i ∈ A
    · rw [if_pos hiA, if_pos (hiff.2 hiA)]; ring
    · rw [if_neg hiA, if_neg hne, if_neg (fun h => hiA (hiff.1 h))]; ring
  have hcard : Fintype.card ι
      = extantNum d + (Finset.univ.filter fun i => d i ≠ 0).card := by
    rw [extantNum, ← Finset.card_univ]
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => d i = 0)).symm
  rw [h1, h2, mul_one, hcard,
    show extantNum d + (Finset.univ.filter fun i => d i ≠ 0).card - 1
      = (extantNum d - 1) + (Finset.univ.filter fun i => d i ≠ 0).card by omega, pow_add]
  rw [show ((1 : ℝ) / 2) ^ (Finset.univ.filter fun i => d i ≠ 0).card
      = (2 ^ (Finset.univ.filter fun i => d i ≠ 0).card)⁻¹ by rw [one_div, inv_pow]]
  have h2k : (2 : ℝ) ^ (Finset.univ.filter fun i => d i ≠ 0).card ≠ 0 := by positivity
  field_simp

/-- **The probability density of the path of a tree is the weight of the tree over `G(0, m)`**. -/
theorem agesPathProb_tree [Nonempty ι] (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {T : ℝ} {d : ι → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) {A : Finset ι}
    (hA : ∀ a ∈ A, d a ≠ 0) {τ : RankedTree ι} (hτ : τ.tips = Finset.univ)
    (hfit : FitsAncestors τ A) {x : Fin (Fintype.card ι - 1) → ℝ}
    (hv : x ∈ validHeights (saTimes d A) τ) (hmono : StrictMono x)
    (hpin : ∀ i, ∀ hi : i ∈ A, x ⟨parentRank τ i, hfit.1 i hi⟩ = d i) :
    agesPathProb lam mu psi rho r (agesU lam mu psi rho T)
        (agesPathOf d x (isAncestorAge d A) (fossilAges d)) 0 (extantNum d)
      = agesTaxaWeight lam mu psi rho r d A
        / agesBack lam mu psi rho r (agesU lam mu psi rho T) (fossilAges d) 0 (extantNum d) := by
  have hf := agesPathFits_tree hd0 hinj hm hτ hfit hv hmono hpin
  have hT : 0 < T := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hd0 i).trans_lt (hdT i)
  have hstrict : AgesStrict T
      ((agesPathOf d x (isAncestorAge d A) (fossilAges d)).map Prod.fst) 0 := by
    rw [agesPathOf_map_fst]
    refine agesStrict_of _ _ (pairwise_fossilAges hinj) (fun s hs => ?_) (fun s hs => ?_) hT
    · obtain ⟨i, hi, rfl⟩ := mem_fossilAges.1 hs
      exact lt_of_le_of_ne (hd0 i) (Ne.symm hi)
    · obtain ⟨i, -, rfl⟩ := mem_fossilAges.1 hs
      exact hdT i
  have h := agesPathProb_eq_weight hp hl hpsi hrho hc (T := T) _ (a := 0) le_rfl hstrict hf
  rw [agesU_zero, agesPathOf_map_fst, agesPathWeight_tree hinj hm hA x hf] at h
  exact h

/-! ### The law of the tree drawn -/

variable (lam mu psi rho) in
/-- The density of the heights of the bifurcations of a run of the simulator: each bifurcation
uniform in the time `u`, `du = λ g(x) dx`, on the heights increasing, positive and below the
origin. -/
noncomputable def simTimes (T : ℝ) (A : Finset ι) (τ : RankedTree ι)
    (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  ({x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _).indicator
    (fun x => ∏ j : Fin (Fintype.card ι - 1), if j.val ∈ A.image (parentRank τ) then 1
      else ENNReal.ofReal (lam * bdsG lam mu psi rho (x j))) x

theorem saHeights_eq_simTimes (T : ℝ) (A : Finset ι) (τ : RankedTree ι)
    (x : Fin (Fintype.card ι - 1) → ℝ) :
    saHeights lam mu psi rho T A τ x
      = ENNReal.ofReal (bdsG lam mu psi rho T) * simTimes lam mu psi rho T A τ x := by
  unfold saHeights simTimes
  by_cases hx : x ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

variable (lam mu psi rho r) in
/-- **The density of a run of the simulator**: the run with the sampled ancestors `A`, the merges
of the ranked tree `τ` in order and the heights `x` has the probability density of its path
(`agesPathProb`: the probabilities of the choices of the simulator) in the time `u` of the
bifurcations, on the heights increasing, positive and below the origin. -/
noncomputable def fbdSimDens (T : ℝ) (d : ι → ℝ) (A : Finset ι) (τ : RankedTree ι)
    (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (agesPathProb lam mu psi rho r (agesU lam mu psi rho T)
      (agesPathOf d x (isAncestorAge d A) (fossilAges d)) 0 (extantNum d))
    * simTimes lam mu psi rho T A τ x

open Classical in
variable (lam mu psi rho r) in
/-- **The law of the tree drawn by the simulator** given the origin `T`, the taxa and their ages
`d`. A run of the simulator is a set `A` of sampled ancestors, a sequence of merges, each of two
of the lineages present (a ranked tree `τ` on the taxa, `rankedHistoryEquiv`, that carries `A`),
and the heights `x` of the merges in order: the height of the vertex of a sampled ancestor is its
age, the others have Lebesgue measure, and the merges are of lineages present (the heights are
valid for the ranked tree). The run has the density `fbdSimDens`, and the tree drawn is the tree
of the run. -/
noncomputable def fbdSimLaw [Nonempty ι] (T : ℝ) (d : ι → ℝ) : Measure (SATree ι) :=
  Measure.sum fun A : Finset ι => Measure.sum fun τ : RankedTrees ι =>
    if FitsAncestors τ.1 A then
      (((saHeightMeasure d A τ.1).restrict (validHeights (saTimes d A) τ.1)).withDensity
        (fbdSimDens lam mu psi rho r T d A τ.1)).map (saTreeOf d A τ.1)
    else 0

/-- **The tree drawn by the simulator has the law of the fossilized birth-death tree given the
origin, the taxa and their ages**, for `λ, ψ, ρ > 0` with `ρ < 1` or `μ + r ψ > 0`, ages in
`[0, T)`, the fossil ages distinct, at least one sample at the present. -/
theorem fbdSimLaw_eq [Nonempty ι] (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {T : ℝ} {d : ι → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    fbdSimLaw lam mu psi rho r T d = fbdOriginAgesLaw lam mu psi rho r T d := by
  classical
  have hT : 0 ≤ T := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hd0 i).trans (hdT i).le
  have hg : 0 < bdsG lam mu psi rho T :=
    bdsG_pos (bdsC1_pos (mu := mu) hl hpsi) (bdsC2_gt (mu := mu) hl hpsi hrho.le) hT
  have hG := agesBack_present_pos hp hl hpsi hrho hc hd0 hdT hinj hm
  set G := agesBack lam mu psi rho r (agesU lam mu psi rho T) (fossilAges d) 0 (extantNum d)
  have hZ : saMeasure lam mu psi rho r T d Set.univ
      = ENNReal.ofReal (bdsG lam mu psi rho T * ((4 * rho) ^ extantNum d * G)
          / 2 ^ (Fintype.card ι - 1)) :=
    fbdOriginAgesNorm_eq_agesBack hp hl hpsi hd0 hdT hinj hm
  have hZpos : 0 < bdsG lam mu psi rho T * ((4 * rho) ^ extantNum d * G)
      / 2 ^ (Fintype.card ι - 1) := by positivity
  ext S hS
  rw [fbdOriginAgesLaw, saPrior, smul_apply, smul_eq_mul, hZ, saMeasure_eq_sum,
    Measure.sum_apply _ hS, fbdSimLaw, Measure.sum_apply _ hS, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => ?_
  rw [Measure.map_apply measurable_prodMk_left hS,
    saFiber_apply d A (measurable_prodMk_left hS), Measure.sum_apply _ hS, tsum_fintype,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hfit : FitsAncestors τ.1 A
  swap
  · rw [if_neg hfit, if_neg hfit, mul_zero]; rfl
  rw [if_pos hfit, if_pos hfit, Measure.map_apply (measurable_saTreeOf d A τ.1) hS,
    withDensity_apply _ (measurable_saTreeOf d A τ.1 hS),
    Measure.restrict_restrict (measurable_saTreeOf d A τ.1 hS), Set.inter_comm,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hZpos).ne')]
  have hE : MeasurableSet (validHeights (saTimes d A) τ.1 ∩ saTreeOf d A τ.1 ⁻¹' S) :=
    (measurableSet_validHeights _ τ.1).inter (measurable_saTreeOf d A τ.1 hS)
  refine lintegral_congr_ae ((ae_restrict_iff' hE).2
    ((ae_saHeightMeasure_ancestor d hfit).mono fun x hpin hx => ?_))
  beta_reduce
  rw [saHeights_eq_simTimes, fbdSimDens]
  by_cases hx' : x ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _
  swap
  · simp only [simTimes, Set.indicator_of_notMem hx', mul_zero]
  have hA : ∀ a ∈ A, d a ≠ 0 := fun a ha => by
    rw [← hpin a ha]; exact (hx'.2.2 _).ne'
  rw [agesPathProb_tree hp hl hpsi hrho hc hd0 hdT hinj hm hA τ.2 hfit hx.1 hx'.2.1 hpin,
    saTaxa_eq_agesTaxaWeight hp hl hpsi hd0 hA, ← ENNReal.ofReal_inv_of_pos hZpos,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hZpos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hZpos.le) (by
      have := agesBack_nonneg hp hl hpsi (T := T) (fossilAges d) (a := 0) le_rfl
      unfold agesTaxaWeight
      refine mul_nonneg (div_nonneg (by positivity) (by positivity))
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_))
      split_ifs
      · exact div_nonneg (mul_nonneg hpsi.le (sub_nonneg.2 hp.r_le_one)) (by norm_num)
      · exact zero_le_one
      · exact saTip_nonneg hp hl hpsi (hd0 i)))]
  congr 2
  have h4 : (4 * rho) ^ extantNum d ≠ 0 := by positivity
  have hG' : agesBack lam mu psi rho r (agesU lam mu psi rho T) (fossilAges d) 0 (extantNum d)
      = G := rfl
  rw [hG']
  generalize agesTaxaWeight lam mu psi rho r d A = W
  generalize bdsG lam mu psi rho T = g at hg ⊢
  generalize (4 * rho) ^ extantNum d = q at h4 ⊢
  have hp2 : (2 : ℝ) ^ (Fintype.card ι - 1) ≠ 0 := by positivity
  generalize (2 : ℝ) ^ (Fintype.card ι - 1) = p2 at hp2 ⊢
  field_simp

end PhyloLean
