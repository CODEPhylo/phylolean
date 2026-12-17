import PhyloLean.TimeTree.Oriented

/-!
# Oriented ranked trees

The inductive representation of ranked trees, with a left and a right child at every vertex; a
ranked tree proper has unordered children, see `Ranked.lean`. A ranked tree is a rooted binary tree on labelled leaves whose interior vertices are totally
ordered compatibly with ancestry: a vertex comes after all its descendants. It is what is left of a
time-tree with distinct node heights when the heights are forgotten and only their order is kept,
and it records a coalescence history: which two lineages merged first, which second, and so on.

| Object | Meaning |
|---|---|
| `OrientedRankedTree ι` | a rooted binary tree with tips in `ι` and a rank at every interior vertex |
| `tips t`, `leafCount t`, `clusters t` | as for time-trees |
| `ranks t` | the set of ranks of the interior vertices |
| `rootRank t` | the rank of the root, `⊥` for a leaf |
| `rankedClusters t` | the tip set of every interior vertex, with its rank |
| `WellFormed t` | children have disjoint tips; ranks below a vertex are smaller than its rank and distinct |
| `IsRanked t` | well formed, and the ranks are exactly `0, 1, ..., n - 2` |
| `rankIn S x` | the number of elements of `S` strictly below `x` |
| `OrientedTimeTree.nodeHeights t` | the set of heights of the interior nodes of a time-tree |
| `OrientedTimeTree.DistinctHeights t` | the interior nodes of a time-tree have pairwise distinct heights |
| `OrientedTimeTree.nodeClusters t` | the tip set of every interior node of a time-tree, with its height |
| `OrientedTimeTree.toRanked t` | the ranked tree of a time-tree: each height is replaced by its rank |
| `OrientedTimeTree.mapHeights φ t` | the time-tree with `φ` applied to the height of every interior node |

Rank `0` is the first coalescence, the lowest interior vertex.

The main results:

| Theorem | Statement |
|---|---|
| `card_ranks`, `card_clusters` | a well-formed tree has `n - 1` ranks and `2n - 1` clusters |
| `clusters_laminar` | two clusters are nested or disjoint |
| `rank_lt_of_ssubset` | a cluster strictly inside another has the smaller rank |
| `rankedClusters_rank_inj` | a rank belongs to one interior vertex only |
| `exists_merge` | the cluster of rank `k` is the disjoint union of two blocks, each a single tip or a cluster of smaller rank |
| `OrientedTimeTree.distinctHeights_iff_card` | distinct heights means `n - 1` different heights |
| `OrientedTimeTree.isRanked_toRanked` | the ranked tree of a well-formed time-tree with distinct heights is ranked |
| `OrientedTimeTree.rankedClusters_toRanked`, `OrientedTimeTree.rank_lt_iff_height_lt` | the interior vertices are the same, and rank order is height order |
| `OrientedTimeTree.toRanked_mapHeights` | a strictly increasing change of heights does not change the ranked tree |
-/

open Finset

set_option linter.unusedSectionVars false

namespace PhyloLean

/-- A ranked tree with tips in `ι`: a leaf is a tip, a node has a rank and two children. -/
inductive OrientedRankedTree (ι : Type*)
  | leaf (i : ι)
  | node (k : ℕ) (l r : OrientedRankedTree ι)

namespace OrientedRankedTree

variable {ι : Type*} [DecidableEq ι]

/-- The tips of a tree. -/
def tips : OrientedRankedTree ι → Finset ι
  | leaf i => {i}
  | node _ l r => tips l ∪ tips r

/-- The number of leaves. -/
def leafCount : OrientedRankedTree ι → ℕ
  | leaf _ => 1
  | node _ l r => leafCount l + leafCount r

/-- The tip sets of all subtrees: the single tips, the interior vertices and the whole tree. -/
def clusters : OrientedRankedTree ι → Finset (Finset ι)
  | leaf i => {{i}}
  | node _ l r => insert (tips l ∪ tips r) (clusters l ∪ clusters r)

/-- The ranks of the interior vertices. -/
def ranks : OrientedRankedTree ι → Finset ℕ
  | leaf _ => ∅
  | node k l r => insert k (ranks l ∪ ranks r)

/-- The rank of the root. A leaf has no rank, and gets `⊥`, which is below every rank. -/
def rootRank : OrientedRankedTree ι → WithBot ℕ
  | leaf _ => ⊥
  | node k _ _ => k

/-- The tip set of every interior vertex, with its rank. -/
def rankedClusters : OrientedRankedTree ι → Finset (Finset ι × ℕ)
  | leaf _ => ∅
  | node k l r => insert (tips l ∪ tips r, k) (rankedClusters l ∪ rankedClusters r)

/-- A tree is well formed when, at every interior vertex, the two children have disjoint sets of
tips, every rank below the vertex is smaller than its own, and the two children share no rank. So
the ranks are distinct and increase towards the root. See `wellFormed_node_iff` for the same
condition stated with the ranks of the two children only. -/
def WellFormed : OrientedRankedTree ι → Prop
  | leaf _ => True
  | node k l r => Disjoint (tips l) (tips r) ∧ (∀ j ∈ ranks l, j < k) ∧ (∀ j ∈ ranks r, j < k) ∧
      Disjoint (ranks l) (ranks r) ∧ WellFormed l ∧ WellFormed r

/-- A ranked tree proper: well formed, with the ranks `0, 1, ..., n - 2` for `n` leaves. -/
def IsRanked (t : OrientedRankedTree ι) : Prop :=
  WellFormed t ∧ ranks t = Finset.range (leafCount t - 1)

/-! ### Tips and leaves -/

@[simp] theorem tips_leaf (i : ι) : tips (leaf i) = {i} := rfl

@[simp] theorem tips_node (k : ℕ) (l r : OrientedRankedTree ι) : tips (node k l r) = tips l ∪ tips r := rfl

theorem tips_nonempty (t : OrientedRankedTree ι) : (tips t).Nonempty := by
  induction t with
  | leaf i => exact Finset.singleton_nonempty i
  | node k l r ihl _ => exact ihl.mono Finset.subset_union_left

theorem leafCount_pos (t : OrientedRankedTree ι) : 0 < leafCount t := by
  induction t with
  | leaf i => exact Nat.one_pos
  | node k l r ihl _ => exact Nat.add_pos_left ihl _

/-- A well-formed tree has as many tips as leaves. -/
theorem card_tips {t : OrientedRankedTree ι} (ht : WellFormed t) : (tips t).card = leafCount t := by
  induction t with
  | leaf i => rfl
  | node k l r ihl ihr =>
    obtain ⟨hd, -, -, -, hl, hr⟩ := ht
    rw [tips_node, Finset.card_union_of_disjoint hd, ihl hl, ihr hr]
    rfl

/-! ### Clusters -/

/-- A cluster is a set of tips of the tree. -/
theorem subset_tips_of_mem_clusters {t : OrientedRankedTree ι} {B : Finset ι} (hB : B ∈ clusters t) :
    B ⊆ tips t := by
  induction t with
  | leaf i =>
    rw [clusters, Finset.mem_singleton] at hB
    rw [hB]; rfl
  | node k l r ihl ihr =>
    rw [clusters, Finset.mem_insert, Finset.mem_union] at hB
    rcases hB with rfl | hB | hB
    · rfl
    · exact (ihl hB).trans Finset.subset_union_left
    · exact (ihr hB).trans Finset.subset_union_right

/-- A cluster is not empty. -/
theorem nonempty_of_mem_clusters {t : OrientedRankedTree ι} {B : Finset ι} (hB : B ∈ clusters t) :
    B.Nonempty := by
  induction t with
  | leaf i =>
    rw [clusters, Finset.mem_singleton] at hB
    rw [hB]; exact Finset.singleton_nonempty i
  | node k l r ihl ihr =>
    rw [clusters, Finset.mem_insert, Finset.mem_union] at hB
    rcases hB with rfl | hB | hB
    · exact (tips_nonempty l).mono Finset.subset_union_left
    · exact ihl hB
    · exact ihr hB

/-- The whole tree is a cluster. -/
theorem tips_mem_clusters (t : OrientedRankedTree ι) : tips t ∈ clusters t := by
  cases t with
  | leaf i => exact Finset.mem_singleton_self _
  | node k l r => exact Finset.mem_insert_self _ _

/-- Two clusters of a well-formed tree are nested or disjoint. -/
theorem clusters_laminar {t : OrientedRankedTree ι} (ht : WellFormed t) {B B' : Finset ι}
    (hB : B ∈ clusters t) (hB' : B' ∈ clusters t) : B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B' := by
  induction t generalizing B B' with
  | leaf i =>
    rw [clusters, Finset.mem_singleton] at hB hB'
    rw [hB, hB']; exact Or.inl (Finset.Subset.refl _)
  | node k l r ihl ihr =>
    obtain ⟨hd, -, -, -, hl, hr⟩ := ht
    have hsub : ∀ {C : Finset ι}, C ∈ clusters (node k l r) → C ⊆ tips l ∪ tips r :=
      fun hC => subset_tips_of_mem_clusters hC
    have hB0 := hsub hB
    have hB'0 := hsub hB'
    rw [clusters, Finset.mem_insert, Finset.mem_union] at hB hB'
    rcases hB with rfl | hB | hB
    · exact Or.inr (Or.inl hB'0)
    · rcases hB' with rfl | hB' | hB'
      · exact Or.inl hB0
      · exact ihl hl hB hB'
      · exact Or.inr (Or.inr (Finset.disjoint_of_subset_left (subset_tips_of_mem_clusters hB)
          (Finset.disjoint_of_subset_right (subset_tips_of_mem_clusters hB') hd)))
    · rcases hB' with rfl | hB' | hB'
      · exact Or.inl hB0
      · exact Or.inr (Or.inr (Finset.disjoint_of_subset_left (subset_tips_of_mem_clusters hB)
          (Finset.disjoint_of_subset_right (subset_tips_of_mem_clusters hB') hd.symm)))
      · exact ihr hr hB hB'

/-- A well-formed tree with `n` leaves has `2n - 1` clusters. -/
theorem card_clusters {t : OrientedRankedTree ι} (ht : WellFormed t) :
    (clusters t).card = 2 * leafCount t - 1 := by
  induction t with
  | leaf i => rfl
  | node k l r ihl ihr =>
    obtain ⟨hd, -, -, -, hl, hr⟩ := ht
    have hdc : Disjoint (clusters l) (clusters r) := by
      rw [Finset.disjoint_left]
      intro B hBl hBr
      obtain ⟨x, hx⟩ := nonempty_of_mem_clusters hBl
      exact Finset.disjoint_left.1 hd (subset_tips_of_mem_clusters hBl hx)
        (subset_tips_of_mem_clusters hBr hx)
    have hnot : tips l ∪ tips r ∉ clusters l ∪ clusters r := by
      rw [Finset.mem_union]
      rintro (hm | hm)
      · obtain ⟨x, hx⟩ := tips_nonempty r
        exact Finset.disjoint_left.1 hd
          (subset_tips_of_mem_clusters hm (Finset.mem_union_right _ hx)) hx
      · obtain ⟨x, hx⟩ := tips_nonempty l
        exact Finset.disjoint_left.1 hd hx
          (subset_tips_of_mem_clusters hm (Finset.mem_union_left _ hx))
    rw [clusters, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdc, ihl hl,
      ihr hr]
    have h1 := leafCount_pos l
    have h2 := leafCount_pos r
    change 2 * leafCount l - 1 + (2 * leafCount r - 1) + 1 = 2 * (leafCount l + leafCount r) - 1
    omega

/-! ### Ranks -/

/-- A well-formed tree with `n` leaves has `n - 1` ranks, one for each interior vertex. -/
theorem card_ranks {t : OrientedRankedTree ι} (ht : WellFormed t) : (ranks t).card = leafCount t - 1 := by
  induction t with
  | leaf i => rfl
  | node k l r ihl ihr =>
    obtain ⟨-, hlk, hrk, hd, hl, hr⟩ := ht
    have hnot : k ∉ ranks l ∪ ranks r := by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact lt_irrefl _ (hlk k h)
      · exact lt_irrefl _ (hrk k h)
    rw [ranks, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hd, ihl hl, ihr hr]
    have h1 := leafCount_pos l
    have h2 := leafCount_pos r
    change leafCount l - 1 + (leafCount r - 1) + 1 = leafCount l + leafCount r - 1
    omega

/-- Every rank of a well-formed tree is at most the rank of its root. -/
theorem le_rootRank {t : OrientedRankedTree ι} (ht : WellFormed t) {j : ℕ} (hj : j ∈ ranks t) :
    (j : WithBot ℕ) ≤ rootRank t := by
  cases t with
  | leaf i => simp [ranks] at hj
  | node k l r =>
    obtain ⟨-, hlk, hrk, -, -, -⟩ := ht
    rw [ranks, Finset.mem_insert, Finset.mem_union] at hj
    have hjk : j ≤ k := by
      rcases hj with rfl | hj | hj
      · exact le_rfl
      · exact (hlk j hj).le
      · exact (hrk j hj).le
    change (j : WithBot ℕ) ≤ (k : WithBot ℕ)
    exact_mod_cast hjk

/-- The root of a tree that is not a single tip carries its own rank. -/
theorem rootRank_mem_ranks (k : ℕ) (l r : OrientedRankedTree ι) : k ∈ ranks (node k l r) := by
  rw [ranks]; exact Finset.mem_insert_self _ _

/-- Well-formedness of a node, stated with the ranks of the two children: each child is a tip or
has a smaller rank than the node. -/
theorem wellFormed_node_iff (k : ℕ) (l r : OrientedRankedTree ι) :
    WellFormed (node k l r) ↔ Disjoint (tips l) (tips r) ∧ rootRank l < k ∧ rootRank r < k ∧
      Disjoint (ranks l) (ranks r) ∧ WellFormed l ∧ WellFormed r := by
  have key : ∀ u : OrientedRankedTree ι, WellFormed u →
      ((∀ j ∈ ranks u, j < k) ↔ rootRank u < (k : WithBot ℕ)) := by
    intro u hu
    constructor
    · intro h
      cases u with
      | leaf i => exact WithBot.bot_lt_coe k
      | node j l' r' =>
        have hjk : j < k := h j (rootRank_mem_ranks j l' r')
        change (j : WithBot ℕ) < (k : WithBot ℕ)
        exact_mod_cast hjk
    · intro h j hj
      have := (le_rootRank hu hj).trans_lt h
      exact_mod_cast this
  constructor
  · rintro ⟨hd, hlk, hrk, hdr, hl, hr⟩
    exact ⟨hd, (key l hl).1 hlk, (key r hr).1 hrk, hdr, hl, hr⟩
  · rintro ⟨hd, hlk, hrk, hdr, hl, hr⟩
    exact ⟨hd, (key l hl).2 hlk, (key r hr).2 hrk, hdr, hl, hr⟩

/-- In a ranked tree every rank is below `n - 1`. -/
theorem IsRanked.rank_lt {t : OrientedRankedTree ι} (ht : IsRanked t) {j : ℕ} (hj : j ∈ ranks t) :
    j < leafCount t - 1 := by
  rw [ht.2] at hj
  exact Finset.mem_range.1 hj

/-! ### Interior vertices with their ranks -/

theorem mem_rankedClusters_left {k : ℕ} {l : OrientedRankedTree ι} (r : OrientedRankedTree ι)
    {p : Finset ι × ℕ} (hp : p ∈ rankedClusters l) : p ∈ rankedClusters (node k l r) := by
  rw [rankedClusters, Finset.mem_insert, Finset.mem_union]
  exact Or.inr (Or.inl hp)

theorem mem_rankedClusters_right {k : ℕ} (l : OrientedRankedTree ι) {r : OrientedRankedTree ι}
    {p : Finset ι × ℕ} (hp : p ∈ rankedClusters r) : p ∈ rankedClusters (node k l r) := by
  rw [rankedClusters, Finset.mem_insert, Finset.mem_union]
  exact Or.inr (Or.inr hp)

/-- The tip set of an interior vertex is a cluster. -/
theorem mem_clusters_of_mem_rankedClusters {t : OrientedRankedTree ι} {B : Finset ι} {k : ℕ}
    (hp : (B, k) ∈ rankedClusters t) : B ∈ clusters t := by
  induction t with
  | leaf i => simp [rankedClusters] at hp
  | node k0 l r ihl ihr =>
    rw [rankedClusters, Finset.mem_insert, Finset.mem_union] at hp
    rw [clusters, Finset.mem_insert, Finset.mem_union]
    rcases hp with hp | hp | hp
    · rw [Prod.mk.injEq] at hp
      exact Or.inl hp.1
    · exact Or.inr (Or.inl (ihl hp))
    · exact Or.inr (Or.inr (ihr hp))

/-- The rank of an interior vertex is a rank of the tree. -/
theorem mem_ranks_of_mem_rankedClusters {t : OrientedRankedTree ι} {B : Finset ι} {k : ℕ}
    (hp : (B, k) ∈ rankedClusters t) : k ∈ ranks t := by
  induction t with
  | leaf i => simp [rankedClusters] at hp
  | node k0 l r ihl ihr =>
    rw [rankedClusters, Finset.mem_insert, Finset.mem_union] at hp
    rw [ranks, Finset.mem_insert, Finset.mem_union]
    rcases hp with hp | hp | hp
    · rw [Prod.mk.injEq] at hp
      exact Or.inl hp.2
    · exact Or.inr (Or.inl (ihl hp))
    · exact Or.inr (Or.inr (ihr hp))

/-- Ranks increase towards the root: an interior vertex strictly inside another has the smaller
rank. -/
theorem rank_lt_of_ssubset {t : OrientedRankedTree ι} (ht : WellFormed t) {B B' : Finset ι} {k k' : ℕ}
    (hB : (B, k) ∈ rankedClusters t) (hB' : (B', k') ∈ rankedClusters t) (hss : B ⊂ B') :
    k < k' := by
  induction t with
  | leaf i => simp [rankedClusters] at hB
  | node k0 l r ihl ihr =>
    obtain ⟨hd, hlk, hrk, -, hl, hr⟩ := ht
    have hsub' : B' ⊆ tips l ∪ tips r :=
      subset_tips_of_mem_clusters (t := node k0 l r) (mem_clusters_of_mem_rankedClusters hB')
    rw [rankedClusters, Finset.mem_insert, Finset.mem_union] at hB hB'
    rcases hB with hB | hB | hB
    · rw [Prod.mk.injEq] at hB
      rw [hB.1] at hss
      exact absurd hsub' hss.2
    · rcases hB' with hB' | hB' | hB'
      · rw [Prod.mk.injEq] at hB'
        rw [hB'.2]
        exact hlk k (mem_ranks_of_mem_rankedClusters hB)
      · exact ihl hl hB hB'
      · exfalso
        obtain ⟨x, hx⟩ := nonempty_of_mem_clusters (mem_clusters_of_mem_rankedClusters hB)
        exact Finset.disjoint_left.1 hd
          (subset_tips_of_mem_clusters (mem_clusters_of_mem_rankedClusters hB) hx)
          (subset_tips_of_mem_clusters (mem_clusters_of_mem_rankedClusters hB') (hss.1 hx))
    · rcases hB' with hB' | hB' | hB'
      · rw [Prod.mk.injEq] at hB'
        rw [hB'.2]
        exact hrk k (mem_ranks_of_mem_rankedClusters hB)
      · exfalso
        obtain ⟨x, hx⟩ := nonempty_of_mem_clusters (mem_clusters_of_mem_rankedClusters hB)
        exact Finset.disjoint_left.1 hd
          (subset_tips_of_mem_clusters (mem_clusters_of_mem_rankedClusters hB') (hss.1 hx))
          (subset_tips_of_mem_clusters (mem_clusters_of_mem_rankedClusters hB) hx)
      · exact ihr hr hB hB'

/-- A rank belongs to one interior vertex only, so the coalescence history is a function of the
rank. -/
theorem rankedClusters_rank_inj {t : OrientedRankedTree ι} (ht : WellFormed t) {B B' : Finset ι} {k : ℕ}
    (hB : (B, k) ∈ rankedClusters t) (hB' : (B', k) ∈ rankedClusters t) : B = B' := by
  induction t with
  | leaf i => simp [rankedClusters] at hB
  | node k0 l r ihl ihr =>
    obtain ⟨-, hlk, hrk, hdr, hl, hr⟩ := ht
    rw [rankedClusters, Finset.mem_insert, Finset.mem_union] at hB hB'
    rcases hB with hB | hB | hB
    · rw [Prod.mk.injEq] at hB
      rcases hB' with hB' | hB' | hB'
      · rw [Prod.mk.injEq] at hB'
        rw [hB.1, hB'.1]
      · exact absurd (hlk k (mem_ranks_of_mem_rankedClusters hB')) (by rw [hB.2]; exact lt_irrefl _)
      · exact absurd (hrk k (mem_ranks_of_mem_rankedClusters hB')) (by rw [hB.2]; exact lt_irrefl _)
    · rcases hB' with hB' | hB' | hB'
      · rw [Prod.mk.injEq] at hB'
        exact absurd (hlk k (mem_ranks_of_mem_rankedClusters hB))
          (by rw [hB'.2]; exact lt_irrefl _)
      · exact ihl hl hB hB'
      · exact absurd (mem_ranks_of_mem_rankedClusters hB')
          (Finset.disjoint_left.1 hdr (mem_ranks_of_mem_rankedClusters hB))
    · rcases hB' with hB' | hB' | hB'
      · rw [Prod.mk.injEq] at hB'
        exact absurd (hrk k (mem_ranks_of_mem_rankedClusters hB))
          (by rw [hB'.2]; exact lt_irrefl _)
      · exact absurd (mem_ranks_of_mem_rankedClusters hB)
          (Finset.disjoint_left.1 hdr (mem_ranks_of_mem_rankedClusters hB'))
      · exact ihr hr hB hB'

/-! ### The coalescence history -/

/-- A tree is a single tip, or its root is an interior vertex with a rank. -/
theorem tips_block (u : OrientedRankedTree ι) :
    (∃ i, tips u = {i}) ∨ ∃ j ∈ ranks u, (tips u, j) ∈ rankedClusters u := by
  cases u with
  | leaf i => exact Or.inl ⟨i, rfl⟩
  | node j l r =>
    refine Or.inr ⟨j, rootRank_mem_ranks j l r, ?_⟩
    rw [rankedClusters]
    exact Finset.mem_insert_self _ _

/-- Each coalescence merges two blocks: the cluster of rank `k` is the disjoint union of two sets,
each of which is a single tip or a cluster of smaller rank. -/
theorem exists_merge {t : OrientedRankedTree ι} (ht : WellFormed t) {B : Finset ι} {k : ℕ}
    (hB : (B, k) ∈ rankedClusters t) :
    ∃ B₁ B₂, B = B₁ ∪ B₂ ∧ Disjoint B₁ B₂ ∧
      ((∃ i, B₁ = {i}) ∨ ∃ j < k, (B₁, j) ∈ rankedClusters t) ∧
      ((∃ i, B₂ = {i}) ∨ ∃ j < k, (B₂, j) ∈ rankedClusters t) := by
  induction t with
  | leaf i => simp [rankedClusters] at hB
  | node k0 l r ihl ihr =>
    obtain ⟨hd, hlk, hrk, -, hl, hr⟩ := ht
    rw [rankedClusters, Finset.mem_insert, Finset.mem_union] at hB
    rcases hB with hB | hB | hB
    · rw [Prod.mk.injEq] at hB
      refine ⟨tips l, tips r, hB.1, hd, ?_, ?_⟩
      · rcases tips_block l with h | ⟨j, hj, hm⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, by rw [hB.2]; exact hlk j hj, mem_rankedClusters_left r hm⟩
      · rcases tips_block r with h | ⟨j, hj, hm⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, by rw [hB.2]; exact hrk j hj, mem_rankedClusters_right l hm⟩
    · obtain ⟨B₁, B₂, e, d, h1, h2⟩ := ihl hl hB
      exact ⟨B₁, B₂, e, d,
        h1.imp id fun ⟨j, hj, hm⟩ => ⟨j, hj, mem_rankedClusters_left r hm⟩,
        h2.imp id fun ⟨j, hj, hm⟩ => ⟨j, hj, mem_rankedClusters_left r hm⟩⟩
    · obtain ⟨B₁, B₂, e, d, h1, h2⟩ := ihr hr hB
      exact ⟨B₁, B₂, e, d,
        h1.imp id fun ⟨j, hj, hm⟩ => ⟨j, hj, mem_rankedClusters_right l hm⟩,
        h2.imp id fun ⟨j, hj, hm⟩ => ⟨j, hj, mem_rankedClusters_right l hm⟩⟩

end OrientedRankedTree

/-! ### The rank of a number in a finite set -/

/-- The number of elements of `S` strictly below `x`: the rank of `x` in `S`, starting from `0`. -/
noncomputable def rankIn (S : Finset ℝ) (x : ℝ) : ℕ := (S.filter (· < x)).card

theorem rankIn_mono (S : Finset ℝ) {x y : ℝ} (h : x ≤ y) : rankIn S x ≤ rankIn S y :=
  Finset.card_le_card fun z hz => by
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans_le h⟩

theorem rankIn_lt_of_lt {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) (h : x < y) :
    rankIn S x < rankIn S y := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (fun z hz => by
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h⟩)]
  exact ⟨x, by rw [Finset.mem_filter]; exact ⟨hx, h⟩,
    by rw [Finset.mem_filter]; exact fun hh => lt_irrefl _ hh.2⟩

/-- On the set itself, rank order is the order of the numbers. -/
theorem rankIn_lt_iff {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) :
    rankIn S x < rankIn S y ↔ x < y :=
  ⟨fun h => by
    by_contra hn
    exact absurd (rankIn_mono S (not_lt.1 hn)) (not_le.2 h), rankIn_lt_of_lt hx⟩

theorem rankIn_injOn (S : Finset ℝ) : Set.InjOn (rankIn S) (S : Set ℝ) := by
  intro x hx y hy hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (rankIn_lt_of_lt (Finset.mem_coe.1 hx) h).ne
  · exact h
  · exact absurd hxy (rankIn_lt_of_lt (Finset.mem_coe.1 hy) h).ne'

theorem rankIn_lt_card {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) : rankIn S x < S.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, hx, lt_irrefl x⟩)

/-- The ranks of the elements of `S` are `0, 1, ..., |S| - 1`. -/
theorem image_rankIn (S : Finset ℝ) : S.image (rankIn S) = Finset.range S.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_range.2 (rankIn_lt_card hx)
  · rw [Finset.card_range, Finset.card_image_of_injOn (rankIn_injOn S)]

/-- A strictly increasing map does not change ranks. -/
theorem rankIn_image {φ : ℝ → ℝ} (hφ : StrictMono φ) (S : Finset ℝ) (x : ℝ) :
    rankIn (S.image φ) (φ x) = rankIn S x := by
  unfold rankIn
  have : (S.image φ).filter (· < φ x) = (S.filter (· < x)).image φ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      exact ⟨z, ⟨hz, hφ.lt_iff_lt.1 h⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, hφ.lt_iff_lt.2 h⟩
  rw [this, Finset.card_image_of_injective _ hφ.injective]

/-! ### From a time-tree to its ranked tree -/

namespace OrientedTimeTree

variable {ι : Type*} [DecidableEq ι]

/-- The heights of the interior nodes. -/
noncomputable def nodeHeights : OrientedTimeTree ι → Finset ℝ
  | leaf _ _ => ∅
  | node h l r => insert h (nodeHeights l ∪ nodeHeights r)

/-- The interior nodes have pairwise distinct heights: at every node, its height does not occur
below it, and the two children share no height. Equivalently there are `n - 1` different heights,
see `distinctHeights_iff_card`. -/
def DistinctHeights : OrientedTimeTree ι → Prop
  | leaf _ _ => True
  | node h l r => h ∉ nodeHeights l ∧ h ∉ nodeHeights r ∧
      Disjoint (nodeHeights l) (nodeHeights r) ∧ DistinctHeights l ∧ DistinctHeights r

/-- The tip set of every interior node, with its height. -/
noncomputable def nodeClusters : OrientedTimeTree ι → Finset (Finset ι × ℝ)
  | leaf _ _ => ∅
  | node h l r => insert (tips l ∪ tips r, h) (nodeClusters l ∪ nodeClusters r)

/-- The tree in which the height of every interior node is replaced by its rank in the set `S`. -/
noncomputable def rankWith (S : Finset ℝ) : OrientedTimeTree ι → OrientedRankedTree ι
  | leaf i _ => OrientedRankedTree.leaf i
  | node h l r => OrientedRankedTree.node (rankIn S h) (rankWith S l) (rankWith S r)

/-- The ranked tree of a time-tree: the height of every interior node is replaced by the number
of interior node heights of the whole tree strictly below it. The sampling times are forgotten. -/
noncomputable def toRanked (t : OrientedTimeTree ι) : OrientedRankedTree ι := rankWith (nodeHeights t) t

/-- The time-tree with `φ` applied to the height of every interior node. The sampling times at the
leaves are kept. -/
def mapHeights (φ : ℝ → ℝ) : OrientedTimeTree ι → OrientedTimeTree ι
  | leaf i t => leaf i t
  | node h l r => node (φ h) (mapHeights φ l) (mapHeights φ r)

/-! #### Heights of interior nodes -/

/-- In a well-formed tree no interior node is higher than the root. -/
theorem nodeHeights_le_height {t : OrientedTimeTree ι} (ht : WellFormed t) {x : ℝ}
    (hx : x ∈ nodeHeights t) : x ≤ height t := by
  induction t with
  | leaf i t => simp [nodeHeights] at hx
  | node h l r ihl ihr =>
    obtain ⟨-, hlh, hrh, hl, hr⟩ := ht
    rw [nodeHeights, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hx | hx
    · exact le_rfl
    · exact ((ihl hl hx).trans_lt hlh).le
    · exact ((ihr hr hx).trans_lt hrh).le

/-- A tree with `n` leaves has at most `n - 1` different node heights. -/
theorem card_nodeHeights_le (t : OrientedTimeTree ι) : (nodeHeights t).card ≤ leafCount t - 1 := by
  induction t with
  | leaf i t => simp [nodeHeights]
  | node h l r ihl ihr =>
    have h1 := leafCount_pos l
    have h2 := leafCount_pos r
    have hU := Finset.card_union_le (nodeHeights l) (nodeHeights r)
    have hI := Finset.card_insert_le h (nodeHeights l ∪ nodeHeights r)
    change (insert h (nodeHeights l ∪ nodeHeights r)).card ≤ leafCount l + leafCount r - 1
    omega

/-- With distinct heights there are `n - 1` different node heights. -/
theorem DistinctHeights.card {t : OrientedTimeTree ι} (hd : DistinctHeights t) :
    (nodeHeights t).card = leafCount t - 1 := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr =>
    obtain ⟨hnl, hnr, hdn, dl, dr⟩ := hd
    have hnot : h ∉ nodeHeights l ∪ nodeHeights r := by
      rw [Finset.mem_union]; exact fun hh => hh.elim hnl hnr
    rw [nodeHeights, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdn, ihl dl,
      ihr dr]
    have h1 := leafCount_pos l
    have h2 := leafCount_pos r
    change leafCount l - 1 + (leafCount r - 1) + 1 = leafCount l + leafCount r - 1
    omega

/-- The interior nodes have distinct heights exactly when there are `n - 1` different heights. -/
theorem distinctHeights_iff_card (t : OrientedTimeTree ι) :
    DistinctHeights t ↔ (nodeHeights t).card = leafCount t - 1 := by
  refine ⟨DistinctHeights.card, fun hc => ?_⟩
  induction t with
  | leaf i t => trivial
  | node h l r ihl ihr =>
    have h1 := leafCount_pos l
    have h2 := leafCount_pos r
    have hA := card_nodeHeights_le l
    have hB := card_nodeHeights_le r
    have hU := Finset.card_union_le (nodeHeights l) (nodeHeights r)
    have hI := Finset.card_insert_le h (nodeHeights l ∪ nodeHeights r)
    change (insert h (nodeHeights l ∪ nodeHeights r)).card = leafCount l + leafCount r - 1 at hc
    have eA : (nodeHeights l).card = leafCount l - 1 := by omega
    have eB : (nodeHeights r).card = leafCount r - 1 := by omega
    have eU : (nodeHeights l ∪ nodeHeights r).card
        = (nodeHeights l).card + (nodeHeights r).card := by omega
    have hnot : h ∉ nodeHeights l ∪ nodeHeights r := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hc
      omega
    rw [Finset.mem_union, not_or] at hnot
    exact ⟨hnot.1, hnot.2, Finset.card_union_eq_card_add_card.1 eU, ihl eA, ihr eB⟩

/-- The height of an interior node is one of the node heights. -/
theorem mem_nodeHeights_of_mem_nodeClusters {t : OrientedTimeTree ι} {B : Finset ι} {h : ℝ}
    (hp : (B, h) ∈ nodeClusters t) : h ∈ nodeHeights t := by
  induction t with
  | leaf i t => simp [nodeClusters] at hp
  | node h0 l r ihl ihr =>
    rw [nodeClusters, Finset.mem_insert, Finset.mem_union] at hp
    rw [nodeHeights, Finset.mem_insert, Finset.mem_union]
    rcases hp with hp | hp | hp
    · rw [Prod.mk.injEq] at hp
      exact Or.inl hp.2
    · exact Or.inr (Or.inl (ihl hp))
    · exact Or.inr (Or.inr (ihr hp))

/-! #### The ranked tree keeps the shape -/

@[simp] theorem tips_rankWith (S : Finset ℝ) (t : OrientedTimeTree ι) :
    OrientedRankedTree.tips (rankWith S t) = tips t := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr =>
    change OrientedRankedTree.tips (rankWith S l) ∪ OrientedRankedTree.tips (rankWith S r) = tips l ∪ tips r
    rw [ihl, ihr]

@[simp] theorem leafCount_rankWith (S : Finset ℝ) (t : OrientedTimeTree ι) :
    OrientedRankedTree.leafCount (rankWith S t) = leafCount t := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr =>
    change OrientedRankedTree.leafCount (rankWith S l) + OrientedRankedTree.leafCount (rankWith S r)
      = leafCount l + leafCount r
    rw [ihl, ihr]

@[simp] theorem clusters_rankWith (S : Finset ℝ) (t : OrientedTimeTree ι) :
    OrientedRankedTree.clusters (rankWith S t) = clusters t := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr =>
    change insert (OrientedRankedTree.tips (rankWith S l) ∪ OrientedRankedTree.tips (rankWith S r))
        (OrientedRankedTree.clusters (rankWith S l) ∪ OrientedRankedTree.clusters (rankWith S r))
      = insert (tips l ∪ tips r) (clusters l ∪ clusters r)
    rw [tips_rankWith, tips_rankWith, ihl, ihr]

theorem ranks_rankWith (S : Finset ℝ) (t : OrientedTimeTree ι) :
    OrientedRankedTree.ranks (rankWith S t) = (nodeHeights t).image (rankIn S) := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr =>
    change insert (rankIn S h) (OrientedRankedTree.ranks (rankWith S l) ∪ OrientedRankedTree.ranks (rankWith S r))
      = (insert h (nodeHeights l ∪ nodeHeights r)).image (rankIn S)
    rw [ihl, ihr, Finset.image_insert, Finset.image_union]

theorem rankedClusters_rankWith (S : Finset ℝ) (t : OrientedTimeTree ι) :
    OrientedRankedTree.rankedClusters (rankWith S t)
      = (nodeClusters t).image fun p => (p.1, rankIn S p.2) := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr =>
    change insert (OrientedRankedTree.tips (rankWith S l) ∪ OrientedRankedTree.tips (rankWith S r), rankIn S h)
        (OrientedRankedTree.rankedClusters (rankWith S l) ∪ OrientedRankedTree.rankedClusters (rankWith S r))
      = (insert (tips l ∪ tips r, h) (nodeClusters l ∪ nodeClusters r)).image
          fun p => (p.1, rankIn S p.2)
    rw [tips_rankWith, tips_rankWith, ihl, ihr, Finset.image_insert, Finset.image_union]

/-- The ranked tree has the same tips. -/
@[simp] theorem tips_toRanked (t : OrientedTimeTree ι) : OrientedRankedTree.tips (toRanked t) = tips t :=
  tips_rankWith _ t

/-- The ranked tree has the same number of leaves. -/
@[simp] theorem leafCount_toRanked (t : OrientedTimeTree ι) :
    OrientedRankedTree.leafCount (toRanked t) = leafCount t :=
  leafCount_rankWith _ t

/-- The ranked tree has the same clusters. -/
@[simp] theorem clusters_toRanked (t : OrientedTimeTree ι) :
    OrientedRankedTree.clusters (toRanked t) = clusters t :=
  clusters_rankWith _ t

/-- The interior vertices of the ranked tree are those of the time-tree, each height replaced by
its rank among the node heights. -/
theorem rankedClusters_toRanked (t : OrientedTimeTree ι) :
    OrientedRankedTree.rankedClusters (toRanked t)
      = (nodeClusters t).image fun p => (p.1, rankIn (nodeHeights t) p.2) :=
  rankedClusters_rankWith _ t

/-- Rank order is height order: for an interior node at height `h` and any other height `h'`, the
rank of `h` is below the rank of `h'` exactly when `h < h'`. -/
theorem rank_lt_iff_height_lt {t : OrientedTimeTree ι} {B : Finset ι} {h : ℝ}
    (hp : (B, h) ∈ nodeClusters t) (h' : ℝ) :
    rankIn (nodeHeights t) h < rankIn (nodeHeights t) h' ↔ h < h' :=
  rankIn_lt_iff (mem_nodeHeights_of_mem_nodeClusters hp)

/-! #### The ranked tree is ranked -/

theorem wellFormed_rankWith {S : Finset ℝ} {t : OrientedTimeTree ι} (ht : WellFormed t)
    (hd : DistinctHeights t) (hS : nodeHeights t ⊆ S) :
    OrientedRankedTree.WellFormed (rankWith S t) := by
  induction t with
  | leaf i t => trivial
  | node h l r ihl ihr =>
    obtain ⟨hdis, hlh, hrh, hl, hr⟩ := ht
    obtain ⟨-, -, hdn, dl, dr⟩ := hd
    have hSl : nodeHeights l ⊆ S := fun x hx => hS (by
      rw [nodeHeights, Finset.mem_insert, Finset.mem_union]; exact Or.inr (Or.inl hx))
    have hSr : nodeHeights r ⊆ S := fun x hx => hS (by
      rw [nodeHeights, Finset.mem_insert, Finset.mem_union]; exact Or.inr (Or.inr hx))
    have hhS : h ∈ S := hS (by rw [nodeHeights]; exact Finset.mem_insert_self _ _)
    change OrientedRankedTree.WellFormed (OrientedRankedTree.node (rankIn S h) (rankWith S l) (rankWith S r))
    refine ⟨?_, ?_, ?_, ?_, ihl hl dl hSl, ihr hr dr hSr⟩
    · rw [tips_rankWith, tips_rankWith]; exact hdis
    · intro j hj
      rw [ranks_rankWith, Finset.mem_image] at hj
      obtain ⟨x, hx, rfl⟩ := hj
      exact rankIn_lt_of_lt (hSl hx) ((nodeHeights_le_height hl hx).trans_lt hlh)
    · intro j hj
      rw [ranks_rankWith, Finset.mem_image] at hj
      obtain ⟨x, hx, rfl⟩ := hj
      exact rankIn_lt_of_lt (hSr hx) ((nodeHeights_le_height hr hx).trans_lt hrh)
    · rw [ranks_rankWith, ranks_rankWith, Finset.disjoint_left]
      intro j hj hj'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 hj'
      have e : y = x := rankIn_injOn S (Finset.mem_coe.2 (hSr hy)) (Finset.mem_coe.2 (hSl hx)) hxy
      rw [e] at hy
      exact Finset.disjoint_left.1 hdn hx hy

/-- The ranked tree of a well-formed time-tree with distinct node heights is a ranked tree: it is
well formed and its ranks are `0, 1, ..., n - 2`. -/
theorem isRanked_toRanked {t : OrientedTimeTree ι} (ht : WellFormed t) (hd : DistinctHeights t) :
    OrientedRankedTree.IsRanked (toRanked t) := by
  refine ⟨wellFormed_rankWith ht hd (Finset.Subset.refl _), ?_⟩
  unfold toRanked
  rw [ranks_rankWith, image_rankIn, leafCount_rankWith, hd.card]

/-! #### Only the order of the heights matters -/

theorem nodeHeights_mapHeights (φ : ℝ → ℝ) (t : OrientedTimeTree ι) :
    nodeHeights (mapHeights φ t) = (nodeHeights t).image φ := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr =>
    change insert (φ h) (nodeHeights (mapHeights φ l) ∪ nodeHeights (mapHeights φ r))
      = (insert h (nodeHeights l ∪ nodeHeights r)).image φ
    rw [ihl, ihr, Finset.image_insert, Finset.image_union]

theorem rankWith_mapHeights {φ : ℝ → ℝ} (hφ : StrictMono φ) (S : Finset ℝ) (t : OrientedTimeTree ι) :
    rankWith (S.image φ) (mapHeights φ t) = rankWith S t := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr =>
    change OrientedRankedTree.node (rankIn (S.image φ) (φ h)) (rankWith (S.image φ) (mapHeights φ l))
        (rankWith (S.image φ) (mapHeights φ r))
      = OrientedRankedTree.node (rankIn S h) (rankWith S l) (rankWith S r)
    rw [rankIn_image hφ, ihl, ihr]

/-- The ranked tree depends only on the order of the node heights: a strictly increasing change of
heights leaves it unchanged. -/
theorem toRanked_mapHeights {φ : ℝ → ℝ} (hφ : StrictMono φ) (t : OrientedTimeTree ι) :
    toRanked (mapHeights φ t) = toRanked t := by
  unfold toRanked
  rw [nodeHeights_mapHeights, rankWith_mapHeights hφ]

end OrientedTimeTree

end PhyloLean
