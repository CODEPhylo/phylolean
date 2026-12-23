import PhyloLean.Cites
import PhyloLean.PointProcess.Density
import PhyloLean.BirthDeath.Forward.Orient

/-!
# Coalescent point processes with relabelled tips

A coalescent point process draws its tips in a fixed left-to-right order, so its ranked trees are
only some of the ranked trees on the tips (`Ranked`). Label the tip at position `i` with `e i`.
Two tips meet at the largest depth between them, so the relabelled matrix is the matrix of the
oriented ranked tree with leaves `e 0, …, e n` and the depth at position `k` of rank `σ k`, for
depths in the order `σ` (`relabel_cppGen`). Its ranked tree is `rankedOfPair (e, σ)`. Each ranked
tree comes from `2 ^ n` such pairs, so with `e` uniformly random the ranked tree is uniform on all
`(n + 1)! n! / 2 ^ n` ranked trees, as under the coalescent. With `e` the identity, the ranked trees
are those whose clusters are intervals of tips.

| Object | Meaning |
|---|---|
| `relabel e G` | the matrix with the tip at position `i` labelled `e i` |
| `rankDepths σ H` | the depths in order of rank, for depths in the order `σ` |
| `cppLabelled n μ` | **the coalescent point process with its tips labelled uniformly at random** |
| `sortChildren o` | the tree with each pair of children ordered by their smallest tips |

| Theorem | Statement |
|---|---|
| `relabel_cppGen`, `rankedOfGen_relabel_cppGen` | the relabelled matrix has the ranked tree `rankedOfPair (e, σ)` |
| `cppLaw_relabel_ranked` | with the labelling `e`, a ranked tree has probability the number of `σ` giving it over `n!` |
| `cppLabelled_ranked` | **with the tips labelled uniformly at random, the ranked tree is uniform on all ranked trees** |
| `card_rankedTrees`, `cppLabelled_ranked_eq` | there are `(n + 1)! n! / 2 ^ n` ranked trees, so this is the law of the coalescent (`treePrior_ranked_uniform`) |
| `permRanked_eq` | the ranked trees of the process with tips in place are `rankedOfPair (id, σ)` |
| `exists_infix_of_mem_clusters` | every cluster is the set of a run of consecutive leaves |
| `exists_permRanked_iff` | **the ranked trees `permRanked σ` are exactly the ranked trees on all the tips whose clusters are intervals** |
-/

open MeasureTheory Finset
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace PointProcess

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-! ### Relabelling the tips -/

/-- The matrix with the tip at position `i` labelled `e i`. -/
def relabel (e : Fin (n + 1) ≃ ι) (G : Gen (Fin (n + 1))) : Gen ι :=
  fun a b => G (e.symm a) (e.symm b)

theorem measurable_relabel (e : Fin (n + 1) ≃ ι) : Measurable (relabel e) :=
  measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b =>
    (measurable_pi_apply (e.symm b)).comp (measurable_pi_apply (e.symm a))

/-- The depths in order of rank, for depths in the order `σ`, and `0` past the last. -/
noncomputable def rankDepths (σ : Equiv.Perm (Fin n)) (H : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then H (σ.symm ⟨k, h⟩) else 0

variable {H : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}

theorem strictMonoOn_rankDepths (hσ : OrderedAs σ H) :
    StrictMonoOn (rankDepths σ H) (Set.Iio n) := by
  intro k hk l hl hkl
  have hk' : k < n := hk
  have hl' : l < n := hl
  simp only [rankDepths, hk', hl', ↓reduceDIte]
  rw [hσ]
  simpa using hkl

/-- **The relabelled matrix of a coalescent point process is the matrix of the ranked tree of
its two orderings**: the order `e` of the tips from left to right and the order `σ` of the depths,
with the depths as heights in order of rank. -/
theorem relabel_cppGen (e : Fin (n + 1) ≃ ι) (hσ : OrderedAs σ H) (hpos : ∀ k, 0 < H k) :
    relabel e (cppGen H) = (OrientedRankedTree.withHeights (fun _ => 0) (rankDepths σ H)
      (OrientedRankedTree.ofPair (e, σ))).toGen := by
  set o := OrientedRankedTree.ofPair (e, σ)
  obtain ⟨hwf, hL, hK⟩ := OrientedRankedTree.ofPair_spec (e, σ)
  have hu := OrientedRankedTree.tips_ofPair (e, σ)
  funext a b
  by_cases hab : a = b
  · subst hab
    rw [relabel, cppGen_self, OrientedRankedTree.toGen_withHeights_self _ _ hwf
      (hu ▸ Finset.mem_univ a)]
  rw [OrientedRankedTree.toGen_withHeights _ _ hwf hab (hu ▸ Finset.mem_univ a)
    (hu ▸ Finset.mem_univ b), relabel]
  have key : ∀ a b : ι, (e.symm a : ℕ) < e.symm b →
      cppGen H (e.symm a) (e.symm b) = rankDepths σ H (OrientedRankedTree.mrcaRank a b o) := by
    intro a b hlt
    have ha : (OrientedRankedTree.leaves o)[(e.symm a : ℕ)]? = some a := by
      have := (e.symm a).isLt
      rw [hL, List.getElem?_ofFn]; simp; omega
    have hb : (OrientedRankedTree.leaves o)[(e.symm b : ℕ)]? = some b := by
      have := (e.symm b).isLt
      rw [hL, List.getElem?_ofFn]; simp; omega
    rw [OrientedRankedTree.mrcaRank_eq_sup hwf hlt ha hb, hK]
    set i := (e.symm a : ℕ)
    set j := (e.symm b : ℕ)
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (e.symm b).isLt
    have hlt' : ∀ k ∈ Finset.Ico i j, k < n := fun k hk => by
      have := (Finset.mem_Ico.1 hk).2; omega
    have hne : (Finset.Ico i j).Nonempty := ⟨i, Finset.mem_Ico.2 ⟨le_rfl, hlt⟩⟩
    have hget : ∀ k (hk : k < n), (List.ofFn fun k => ((e, σ).2 k : ℕ)).getD k 0
        = (σ ⟨k, hk⟩ : ℕ) := fun k hk => by
      simp [List.getD_eq_getElem?_getD, hk]
    obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.Ico i j)
      (fun k => (List.ofFn fun k => ((e, σ).2 k : ℕ)).getD k 0) hne
    have hsup : (Finset.Ico i j).sup (fun k => (List.ofFn fun k => ((e, σ).2 k : ℕ)).getD k 0)
        = (List.ofFn fun k => ((e, σ).2 k : ℕ)).getD k₀ 0 :=
      le_antisymm (Finset.sup_le hmax)
        (Finset.le_sup (f := fun k => (List.ofFn fun k => ((e, σ).2 k : ℕ)).getD k 0) hk₀)
    have hn₀ := hlt' k₀ hk₀
    rw [hsup, hget k₀ hn₀]
    simp only [rankDepths, (σ _).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    have hgap : ∀ k : Fin n, k ∈ gap (e.symm a) (e.symm b) ↔ (k : ℕ) ∈ Finset.Ico i j := by
      intro k
      simp only [mem_gap, Finset.mem_Ico]
      constructor <;> intro h <;> omega
    refine le_antisymm (cppGen_le (hpos _).le fun k hk => ?_)
      (le_cppGen ((hgap ⟨k₀, hn₀⟩).2 hk₀))
    have hk := (hgap k).1 hk
    have h1 := hmax k hk
    rw [hget k k.isLt, hget k₀ hn₀] at h1
    simp only [Fin.eta] at h1
    by_contra hc
    have h2 := (hσ ⟨k₀, hn₀⟩ k).1 (lt_of_not_ge hc)
    exact absurd (Fin.lt_def.1 h2) (not_lt.2 h1)
  rcases lt_or_gt_of_ne (show (e.symm a : ℕ) ≠ e.symm b from
    fun h => hab (e.symm.injective (Fin.ext h))) with hlt | hlt
  · exact key a b hlt
  · rw [cppGen_symm, OrientedRankedTree.mrcaRank_symm]; exact key b a hlt

/-- **The relabelled ranked tree of a coalescent point process**: for positive depths in the order
`σ`, with the tip at position `i` labelled `e i`, the ranked tree is `rankedOfPair (e, σ)`. -/
theorem rankedOfGen_relabel_cppGen (e : Fin (n + 1) ≃ ι) (hσ : OrderedAs σ H)
    (hpos : ∀ k, 0 < H k) :
    rankedOfGen (relabel e (cppGen H))
      = some (OrientedRankedTree.rankedOfPair (e, σ)) := by
  have hn := OrientedRankedTree.card_eq_of_equiv e
  have ho := OrientedRankedTree.isRanked_ofPair (e, σ)
  have hu := OrientedRankedTree.tips_ofPair (e, σ)
  have hr : (OrientedRankedTree.ofPair (e, σ)).ranks = Finset.range n := by
    rw [OrientedRankedTree.ranks_eq_range ho hu, hn, Nat.add_sub_cancel]
  rw [relabel_cppGen e hσ hpos]
  refine OrientedRankedTree.rankedOfGen_withHeights _ ho hu hr (strictMonoOn_rankDepths hσ)
    fun a b hab => ?_
  have hm := OrientedRankedTree.mrcaRank_mem_ranks ho.1 hab (hu ▸ Finset.mem_univ a)
    (hu ▸ Finset.mem_univ b)
  rw [hr, Finset.mem_range] at hm
  simp only [rankDepths, hm, ↓reduceDIte]
  exact hpos _

/-! ### The ranked trees whose clusters are intervals -/

/-- **The ranked trees of a coalescent point process, tips in place**: with the tips labelled by
their positions, the depths in the order `σ` give `rankedOfPair (id, σ)`. -/
theorem permRanked_eq (σ : Equiv.Perm (Fin n)) :
    permRanked σ = some (OrientedRankedTree.rankedOfPair (Equiv.refl (Fin (n + 1)), σ)) :=
  rankedOfGen_relabel_cppGen (Equiv.refl _) (orderedAs_permDepths σ) (permDepths_pos σ)

end PointProcess

namespace OrientedRankedTree

variable {ι : Type*} [DecidableEq ι]

/-- Every cluster of a tree is the set of a run of consecutive leaves. -/
theorem exists_infix_of_mem_clusters {o : OrientedRankedTree ι} {B : Finset ι}
    (hB : B ∈ o.clusters) : ∃ M, M <:+: leaves o ∧ B = M.toFinset := by
  induction o generalizing B with
  | leaf i =>
    simp only [clusters, Finset.mem_singleton] at hB
    exact ⟨[i], List.infix_refl _, by simp [hB]⟩
  | node k l r ihl ihr =>
    simp only [clusters, Finset.mem_insert, Finset.mem_union] at hB
    rcases hB with hB | hB | hB
    · refine ⟨leaves l ++ leaves r, List.infix_refl _, ?_⟩
      ext a; simp [hB, mem_leaves]
    · obtain ⟨M, hM, rfl⟩ := ihl hB
      exact ⟨M, hM.trans (List.prefix_append (leaves l) (leaves r)).isInfix, rfl⟩
    · obtain ⟨M, hM, rfl⟩ := ihr hB
      exact ⟨M, hM.trans (List.suffix_append (leaves l) (leaves r)).isInfix, rfl⟩

/-- A run of consecutive numbers is an interval. -/
theorem ordConnected_of_infix_finRange {m : ℕ} {M : List (Fin m)} (hM : M <:+: List.finRange m) :
    (↑M.toFinset : Set (Fin m)).OrdConnected := by
  obtain ⟨s, t, hst⟩ := hM
  have hpos : ∀ (p : ℕ) (hp : p < M.length), ((M[p] : Fin m) : ℕ) = s.length + p := by
    intro p hp
    have h1 : (s ++ M ++ t)[s.length + p]? = some M[p] := by
      rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp [List.getElem?_append_left hp, hp]
    rw [hst] at h1
    have hlt : s.length + p < m := by
      have := (List.getElem?_eq_some_iff.1 h1).1; simpa using this
    rw [List.getElem?_eq_getElem (by simpa using hlt), List.getElem_finRange] at h1
    simp only [Option.some.injEq] at h1
    rw [← h1]; rfl
  refine ⟨fun a ha c hc b hb => ?_⟩
  simp only [Finset.mem_coe, List.mem_toFinset] at ha hc ⊢
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hc
  have hp' := hpos p hp
  have hq' := hpos q hq
  have h1 : (M[p] : ℕ) ≤ b := hb.1
  have h2 : (b : ℕ) ≤ M[q] := hb.2
  have hu : (b : ℕ) - s.length < M.length := by omega
  have := hpos _ hu
  have hb' : M[(b : ℕ) - s.length] = b := Fin.ext (by omega)
  rw [← hb']
  exact List.getElem_mem hu

variable {m : ℕ}

/-- The tree with each pair of children ordered by their smallest tips. -/
def sortChildren : OrientedRankedTree (Fin m) → OrientedRankedTree (Fin m)
  | leaf i => leaf i
  | node k l r =>
      if (tips l).min' (tips_nonempty l) < (tips r).min' (tips_nonempty r) then
        node k (sortChildren l) (sortChildren r)
      else node k (sortChildren r) (sortChildren l)

theorem iso_sortChildren (o : OrientedRankedTree (Fin m)) : Iso o (sortChildren o) := by
  induction o with
  | leaf i => exact Iso.leaf i
  | node k l r ihl ihr =>
    unfold sortChildren
    split
    · exact Iso.node k ihl ihr
    · exact Iso.swap k ihl ihr

/-- With all its clusters intervals, a tree with its children ordered by their smallest tips reads
its leaves in increasing order. -/
theorem pairwise_leaves_sortChildren {o : OrientedRankedTree (Fin m)} (ho : o.WellFormed)
    (hc : ∀ B ∈ o.clusters, (↑B : Set (Fin m)).OrdConnected) :
    (leaves (sortChildren o)).Pairwise (· < ·) := by
  induction o with
  | leaf i => simp [sortChildren, leaves]
  | node k l r ihl ihr =>
    obtain ⟨hd, -, -, -, hl, hr⟩ := ho
    have hcl : ∀ B ∈ l.clusters, (↑B : Set (Fin m)).OrdConnected := fun B hB =>
      hc B (by simp [clusters, hB])
    have hcr : ∀ B ∈ r.clusters, (↑B : Set (Fin m)).OrdConnected := fun B hB =>
      hc B (by simp [clusters, hB])
    have htl := (iso_sortChildren l).tips_eq
    have htr := (iso_sortChildren r).tips_eq
    -- two disjoint intervals: the one with the smaller minimum lies wholly below
    have below : ∀ (A C : OrientedRankedTree (Fin m)), Disjoint (tips A) (tips C) →
        (↑(tips A) : Set (Fin m)).OrdConnected →
        (tips A).min' (tips_nonempty A) < (tips C).min' (tips_nonempty C) →
        ∀ x ∈ leaves (sortChildren A), ∀ y ∈ leaves (sortChildren C), x < y := by
      intro A C hAC hA hlt x hx y hy
      rw [mem_leaves, (iso_sortChildren A).tips_eq] at hx
      rw [mem_leaves, (iso_sortChildren C).tips_eq] at hy
      by_contra hxy
      have hmin := (tips C).min'_mem (tips_nonempty C)
      have hle : (tips C).min' (tips_nonempty C) ≤ x :=
        ((tips C).min'_le y hy).trans (not_lt.1 hxy)
      have hmem : (tips C).min' (tips_nonempty C) ∈ (↑(tips A) : Set (Fin m)) :=
        hA.out (Finset.min'_mem _ _) hx ⟨hlt.le, hle⟩
      exact Finset.disjoint_left.1 hAC hmem hmin
    have hlc : (↑(tips l) : Set (Fin m)).OrdConnected := hcl _ (tips_mem_clusters l)
    have hrc : (↑(tips r) : Set (Fin m)).OrdConnected := hcr _ (tips_mem_clusters r)
    unfold sortChildren
    split
    · rename_i hlt
      simp only [leaves]
      exact List.pairwise_append.2 ⟨ihl hl hcl, ihr hr hcr, below l r hd hlc hlt⟩
    · rename_i hlt
      have hne : (tips l).min' (tips_nonempty l) ≠ (tips r).min' (tips_nonempty r) := fun h =>
        Finset.disjoint_left.1 hd ((tips l).min'_mem _) (h ▸ (tips r).min'_mem _)
      have hgt := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
      simp only [leaves]
      exact List.pairwise_append.2 ⟨ihr hr hcr, ihl hl hcl, below r l hd.symm hrc hgt⟩

end OrientedRankedTree

namespace PointProcess

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- **The ranked trees of a coalescent point process are exactly the ranked trees on all the tips
whose clusters are all intervals of tips.** -/
theorem exists_permRanked_iff {r : RankedTree (Fin (n + 1))} :
    (∃ σ, permRanked σ = some r) ↔
      r.tips = Finset.univ ∧ ∀ B ∈ r.clusters, (↑B : Set (Fin (n + 1))).OrdConnected := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [permRanked_eq, Option.some.injEq] at hσ
    subst hσ
    obtain ⟨-, hL, -⟩ := OrientedRankedTree.ofPair_spec (Equiv.refl (Fin (n + 1)), σ)
    refine ⟨by rw [OrientedRankedTree.rankedOfPair, RankedTree.tips_mk,
      OrientedRankedTree.tips_ofPair], fun B hB => ?_⟩
    rw [OrientedRankedTree.rankedOfPair, RankedTree.clusters_mk] at hB
    obtain ⟨M, hM, rfl⟩ := OrientedRankedTree.exists_infix_of_mem_clusters hB
    have hid : List.ofFn (Equiv.refl (Fin (n + 1))) = List.finRange (n + 1) := List.ofFn_id _
    rw [hL, hid] at hM
    exact OrientedRankedTree.ordConnected_of_infix_finRange hM
  · rintro ⟨hu, hc⟩
    obtain ⟨o, ho, rfl⟩ := RankedTree.exists_rep r
    rw [RankedTree.tips_mk] at hu
    rw [RankedTree.clusters_mk] at hc
    set o' := OrientedRankedTree.sortChildren o
    have hiso := OrientedRankedTree.iso_sortChildren o
    have ho' := hiso.isRanked ho
    have hu' : o'.tips = Finset.univ := by rw [hiso.tips_eq, hu]
    have hsort := OrientedRankedTree.pairwise_leaves_sortChildren ho.1 hc
    have hleaves : OrientedRankedTree.leaves o' = List.finRange (n + 1) :=
      hsort.eq_of_mem_iff (List.pairwise_lt_finRange _) fun a => by
        rw [OrientedRankedTree.mem_leaves, show o.sortChildren.tips = Finset.univ from hu']
        simp [List.mem_finRange]
    obtain ⟨p, hp⟩ := OrientedRankedTree.exists_ofPair (n := n) (by simp) ho' hu'
    have h1 : p.1 = Equiv.refl _ := by
      have := (OrientedRankedTree.ofPair_spec p).2.1
      rw [hp, hleaves, ← List.ofFn_id] at this
      exact Equiv.ext fun i => (congrFun (List.ofFn_injective this) i).symm
    refine ⟨p.2, ?_⟩
    rw [permRanked_eq, Option.some.injEq, OrientedRankedTree.rankedOfPair]
    refine RankedTree.mk_eq_mk.2 ?_
    have : (Equiv.refl (Fin (n + 1)), p.2) = p := Prod.ext h1.symm rfl
    rw [this, hp]
    exact hiso.symm

/-! ### The law with relabelled tips -/

variable (n) in
/-- **The coalescent point process with its tips labelled uniformly at random**: the law of the
matrix on the tips `ι`, when the tips in positions `0, …, n` are given the labels `e 0, …, e n` for
a uniformly random bijection `e`. -/
noncomputable def cppLabelled (μ : Measure ℝ) : Measure (Gen ι) :=
  (((n + 1)! : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin (n + 1) ≃ ι, (cppLaw n μ).map (relabel e)

open Classical in
/-- Summing over the orders of the tips the number of orders of the depths with a given ranked
tree counts the pairs of orderings with that ranked tree. -/
theorem sum_card_filter_rankedOfPair (r : RankedTree ι) :
    ∑ e : Fin (n + 1) ≃ ι,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          OrientedRankedTree.rankedOfPair (e, σ) = r).card
      = (Finset.univ.filter fun p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n) =>
          OrientedRankedTree.rankedOfPair p = r).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

open Classical in
/-- With the tips labelled `e`, the ranked tree `r` has probability the number of orders `σ` of
the depths with `rankedOfPair (e, σ) = r`, over `n!`. -/
theorem cppLaw_relabel_ranked (hpos : ∀ᵐ x ∂μ, 0 < x) (e : Fin (n + 1) ≃ ι)
    (r : RankedTree ι) :
    (cppLaw n μ).map (relabel e) {G | rankedOfGen G = some r}
      = (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          OrientedRankedTree.rankedOfPair (e, σ) = r).card * ((n ! : ℕ) : ℝ≥0∞)⁻¹ := by
  set A := Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    OrientedRankedTree.rankedOfPair (e, σ) = r
  have hS := measurableSet_rankedOfGen_eq_some (ι := ι) r
  unfold cppLaw
  rw [Measure.map_apply (measurable_relabel e) hS,
    Measure.map_apply measurable_cppGen (measurable_relabel e hS)]
  have hU : cppGen ⁻¹' (relabel e ⁻¹' {G | rankedOfGen G = some r})
      =ᵐ[Measure.pi fun _ : Fin n => μ] ⋃ σ ∈ A, {H : Fin n → ℝ | OrderedAs σ H} := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_pos_injective μ hpos] with H ⟨hH, hinj⟩
    obtain ⟨τ, hτ⟩ := exists_orderedAs hinj
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, rankedOfGen_relabel_cppGen e hτ hH,
      Option.some.injEq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h; exact ⟨τ, by simp [A, h], hτ⟩
    · rintro ⟨σ, hσA, hσ⟩
      rw [orderedAs_unique hτ hσ]
      simpa [A] using hσA
  rw [measure_congr hU, measure_biUnion_finset
    (fun σ _ σ' _ hne => Set.disjoint_left.2 fun H h h' => hne (orderedAs_unique h h'))
    fun σ _ => measurableSet_orderedAs σ]
  simp only [measure_orderedAs μ, Finset.sum_const, nsmul_eq_mul]

/-- **The coalescent point process with its tips labelled uniformly at random is uniform on the
ranked trees**: every ranked tree on all the tips has probability one over the number of ranked
trees, which is `(n + 1)! n! / 2 ^ n`, the same law as the coalescent
(`treePrior_ranked_uniform`). -/
@[cites aldous2001 lambert2013
  "relabelled uniformly, its ranked tree has the coalescent's law, uniform on ranked trees"]
theorem cppLabelled_ranked (hn : Fintype.card ι = n + 1) (hpos : ∀ᵐ x ∂μ, 0 < x)
    (r : RankedTrees ι) :
    cppLabelled n μ {G : Gen ι | rankedOfGen G = some r.1}
      = ((Fintype.card (RankedTrees ι) : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [cppLabelled, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [cppLaw_relabel_ranked μ hpos]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_card_filter_rankedOfPair,
    OrientedRankedTree.card_rankedOfPair_eq hn r, smul_eq_mul]
  have hR := OrientedRankedTree.card_rankedTrees_mul hn
  refine (ENNReal.eq_inv_of_mul_eq_one_left ?_)
  have hf1 : (((n + 1)! : ℕ) : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
  have hf2 : ((n ! : ℕ) : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
  calc (((n + 1)! : ℕ) : ℝ≥0∞)⁻¹ * (((2 ^ n : ℕ) : ℝ≥0∞) * ((n ! : ℕ) : ℝ≥0∞)⁻¹) *
        ((Fintype.card (RankedTrees ι) : ℕ) : ℝ≥0∞)
      = (((n + 1)! : ℕ) : ℝ≥0∞)⁻¹ * ((n ! : ℕ) : ℝ≥0∞)⁻¹ *
          ((2 ^ n * Fintype.card (RankedTrees ι) : ℕ) : ℝ≥0∞) := by push_cast; ring
    _ = (((n + 1)! : ℕ) : ℝ≥0∞)⁻¹ * ((n ! : ℕ) : ℝ≥0∞)⁻¹ *
          ((((n + 1)! : ℕ) : ℝ≥0∞) * ((n ! : ℕ) : ℝ≥0∞)) := by rw [hR]; push_cast; ring
    _ = 1 := by
        rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel hf1 (by simp),
          ENNReal.inv_mul_cancel hf2 (by simp), one_mul]

/-- **The number of ranked trees on `n + 1` labelled tips is `(n + 1)! n! / 2 ^ n`.** -/
theorem card_rankedTrees (hn : Fintype.card ι = n + 1) :
    Fintype.card (RankedTrees ι) = (n + 1)! * n ! / 2 ^ n :=
  Nat.eq_div_of_mul_eq_right (by positivity) (OrientedRankedTree.card_rankedTrees_mul hn)

/-- **The same law as the coalescent**: with the tips labelled uniformly at random, every ranked
tree has the probability that `treePrior_ranked_uniform` gives under the coalescent. -/
theorem cppLabelled_ranked_eq (hpos : ∀ᵐ x ∂μ, 0 < x) (r : RankedTrees ι)
    (hn : Fintype.card ι = n + 1) :
    cppLabelled n μ {G : Gen ι | rankedOfGen G = some r.1}
      = (((Fintype.card ι).factorial * (Fintype.card ι - 1).factorial
          / 2 ^ (Fintype.card ι - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [cppLabelled_ranked μ hn hpos r, card_rankedTrees hn, hn, Nat.add_sub_cancel]

end PointProcess

end PhyloLean
