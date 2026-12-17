import PhyloLean.Coalescent.Genealogy

/-!
# Oriented time-trees

An oriented time-tree is a rooted binary tree whose leaves carry a tip and its sampling time and
whose internal nodes carry a height, with a left and a right child at every node. Heights are
measured into the past, so a node is higher than its children. This is the inductive
representation; a time-tree proper has unordered children and is the class of an oriented tree
under swaps of children, see `Basic.lean`. This file defines the type, relates it to the matrix
of coalescence heights `Gen ι` of `Genealogy.lean`, and shows that the matrix determines the tree
up to swaps of children (`iso_iff_toGen_eq`).

| Object | Meaning |
|---|---|
| `OrientedTimeTree ι` | a rooted binary tree with tips in `ι`, sampling times at the leaves, heights at the nodes |
| `tips t` | the set of tips of `t` |
| `height t` | the height of the root: the sampling time for a leaf |
| `leafCount t` | the number of leaves |
| `clusters t` | the tip sets of all subtrees of `t`, the single tips and the whole tree included |
| `WellFormed t` | at every node the two children have disjoint tips and are strictly lower |
| `toGen t` | the matrix of heights: sampling times on the diagonal, heights of common ancestors off it |

The main results, for a well-formed tree `t`:

| Theorem | Statement |
|---|---|
| `card_tips`, `card_clusters` | `t` has `leafCount t` tips and `2 * leafCount t - 1` clusters |
| `clusters_laminar` | two clusters are nested or disjoint |
| `toGen_symm`, `toGen_le_height` | the matrix is symmetric and bounded by the root height |
| `isCluster_iff_mem_clusters` | a nonempty set of tips is a cluster of the matrix exactly when it is a cluster of the tree |
| `clusters_eq_of_toGen_eq` | the matrix determines the clusters |
-/

open Finset

namespace PhyloLean

/-- A rooted binary time-tree with tips in `ι`: a leaf is a tip with its sampling time, a node has
a height and two children. -/
inductive OrientedTimeTree (ι : Type*)
  | leaf (i : ι) (t : ℝ)
  | node (h : ℝ) (l r : OrientedTimeTree ι)

namespace OrientedTimeTree

variable {ι : Type*} [DecidableEq ι]

/-- The tips of a tree. -/
def tips : OrientedTimeTree ι → Finset ι
  | leaf i _ => {i}
  | node _ l r => tips l ∪ tips r

/-- The height of the root: the sampling time for a leaf. -/
def height : OrientedTimeTree ι → ℝ
  | leaf _ t => t
  | node h _ _ => h

/-- The number of leaves. -/
def leafCount : OrientedTimeTree ι → ℕ
  | leaf _ _ => 1
  | node _ l r => leafCount l + leafCount r

/-- The tip sets of all subtrees: the single tips, the internal nodes and the whole tree. -/
def clusters : OrientedTimeTree ι → Finset (Finset ι)
  | leaf i _ => {{i}}
  | node _ l r => insert (tips l ∪ tips r) (clusters l ∪ clusters r)

/-- A tree is well formed when, at every node, the two children have disjoint sets of tips and
both are strictly lower than the node. In particular every tip is sampled strictly below its
parent. -/
def WellFormed : OrientedTimeTree ι → Prop
  | leaf _ _ => True
  | node h l r => Disjoint (tips l) (tips r) ∧ height l < h ∧ height r < h ∧
      WellFormed l ∧ WellFormed r

/-- The matrix of heights of a tree. For tips `a`, `b` of the tree, `toGen t a b` is the sampling
time of `a` when `a = b`, and otherwise the height of the most recent common ancestor of `a` and
`b`. Entries with an index that is not a tip of the tree are `0`. -/
noncomputable def toGen : OrientedTimeTree ι → Gen ι
  | leaf i t => fun a b => if a = i ∧ b = i then t else 0
  | node h l r => fun a b =>
      if a ∈ tips l ∧ b ∈ tips l then toGen l a b
      else if a ∈ tips r ∧ b ∈ tips r then toGen r a b
      else if (a ∈ tips l ∧ b ∈ tips r) ∨ (a ∈ tips r ∧ b ∈ tips l) then h
      else 0

/-! ### Tips and leaves -/

@[simp] theorem tips_leaf (i : ι) (t : ℝ) : tips (leaf i t) = {i} := rfl

@[simp] theorem tips_node (h : ℝ) (l r : OrientedTimeTree ι) : tips (node h l r) = tips l ∪ tips r := rfl

omit [DecidableEq ι] in
@[simp] theorem height_leaf (i : ι) (t : ℝ) : height (leaf i t) = t := rfl

omit [DecidableEq ι] in
@[simp] theorem height_node (h : ℝ) (l r : OrientedTimeTree ι) : height (node h l r) = h := rfl

theorem tips_nonempty (t : OrientedTimeTree ι) : (tips t).Nonempty := by
  induction t with
  | leaf i t => exact Finset.singleton_nonempty i
  | node h l r ihl _ => exact ihl.mono Finset.subset_union_left

omit [DecidableEq ι] in
theorem leafCount_pos (t : OrientedTimeTree ι) : 0 < leafCount t := by
  induction t with
  | leaf i t => exact Nat.one_pos
  | node h l r ihl _ => exact Nat.add_pos_left ihl _

/-- A well-formed tree has as many tips as leaves. -/
theorem card_tips {t : OrientedTimeTree ι} (ht : WellFormed t) : (tips t).card = leafCount t := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr =>
    obtain ⟨hd, -, -, hl, hr⟩ := ht
    rw [tips_node, Finset.card_union_of_disjoint hd, ihl hl, ihr hr]
    rfl

/-! ### Clusters -/

/-- A cluster is a set of tips of the tree. -/
theorem subset_tips_of_mem_clusters {t : OrientedTimeTree ι} {B : Finset ι} (hB : B ∈ clusters t) :
    B ⊆ tips t := by
  induction t with
  | leaf i t =>
    rw [clusters, Finset.mem_singleton] at hB
    rw [hB]; rfl
  | node h l r ihl ihr =>
    rw [clusters, Finset.mem_insert, Finset.mem_union] at hB
    rcases hB with rfl | hB | hB
    · rfl
    · exact (ihl hB).trans Finset.subset_union_left
    · exact (ihr hB).trans Finset.subset_union_right

/-- A cluster is not empty. -/
theorem nonempty_of_mem_clusters {t : OrientedTimeTree ι} {B : Finset ι} (hB : B ∈ clusters t) :
    B.Nonempty := by
  induction t with
  | leaf i t =>
    rw [clusters, Finset.mem_singleton] at hB
    rw [hB]; exact Finset.singleton_nonempty i
  | node h l r ihl ihr =>
    rw [clusters, Finset.mem_insert, Finset.mem_union] at hB
    rcases hB with rfl | hB | hB
    · exact (tips_nonempty l).mono Finset.subset_union_left
    · exact ihl hB
    · exact ihr hB

/-- The whole tree is a cluster. -/
theorem tips_mem_clusters (t : OrientedTimeTree ι) : tips t ∈ clusters t := by
  cases t with
  | leaf i t => exact Finset.mem_singleton_self _
  | node h l r => exact Finset.mem_insert_self _ _

/-- Every single tip is a cluster. -/
theorem singleton_mem_clusters {t : OrientedTimeTree ι} {i : ι} (hi : i ∈ tips t) : {i} ∈ clusters t := by
  induction t with
  | leaf j t =>
    rw [tips_leaf, Finset.mem_singleton] at hi
    rw [hi]; exact Finset.mem_singleton_self _
  | node h l r ihl ihr =>
    rw [tips_node, Finset.mem_union] at hi
    rw [clusters, Finset.mem_insert, Finset.mem_union]
    rcases hi with hi | hi
    · exact Or.inr (Or.inl (ihl hi))
    · exact Or.inr (Or.inr (ihr hi))

/-- Two clusters of a well-formed tree are nested or disjoint. -/
theorem clusters_laminar {t : OrientedTimeTree ι} (ht : WellFormed t) {B B' : Finset ι}
    (hB : B ∈ clusters t) (hB' : B' ∈ clusters t) : B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B' := by
  induction t generalizing B B' with
  | leaf i t =>
    rw [clusters, Finset.mem_singleton] at hB hB'
    rw [hB, hB']; exact Or.inl (Finset.Subset.refl _)
  | node h l r ihl ihr =>
    obtain ⟨hd, -, -, hl, hr⟩ := ht
    have hsub : ∀ {C : Finset ι}, C ∈ clusters (node h l r) → C ⊆ tips l ∪ tips r :=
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

/-- A well-formed tree with `n` leaves has `2n - 1` clusters: its `n` tips, its `n - 2` internal
nodes below the root, and the whole tree. -/
theorem card_clusters {t : OrientedTimeTree ι} (ht : WellFormed t) :
    (clusters t).card = 2 * leafCount t - 1 := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr =>
    obtain ⟨hd, -, -, hl, hr⟩ := ht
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

/-! ### The matrix of heights -/

theorem toGen_leaf (i : ι) (t : ℝ) : toGen (leaf i t) i i = t := by
  simp [toGen]

/-- Within the left child the matrix is that of the left child. -/
theorem toGen_node_left (h : ℝ) {l : OrientedTimeTree ι} (r : OrientedTimeTree ι) {a b : ι} (ha : a ∈ tips l)
    (hb : b ∈ tips l) : toGen (node h l r) a b = toGen l a b := by
  simp [toGen, ha, hb]

/-- Within the right child the matrix is that of the right child. -/
theorem toGen_node_right (h : ℝ) {l r : OrientedTimeTree ι} (hd : Disjoint (tips l) (tips r)) {a b : ι}
    (ha : a ∈ tips r) (hb : b ∈ tips r) : toGen (node h l r) a b = toGen r a b := by
  have ha' : a ∉ tips l := fun h' => Finset.disjoint_left.1 hd h' ha
  simp [toGen, ha, hb, ha']

/-- A tip of the left child and a tip of the right child meet at the node. -/
theorem toGen_node_cross (h : ℝ) {l r : OrientedTimeTree ι} (hd : Disjoint (tips l) (tips r)) {a b : ι}
    (ha : a ∈ tips l) (hb : b ∈ tips r) : toGen (node h l r) a b = h := by
  have hb' : b ∉ tips l := fun h' => Finset.disjoint_left.1 hd h' hb
  have ha' : a ∉ tips r := fun h' => Finset.disjoint_left.1 hd ha h'
  simp [toGen, ha, hb, ha', hb']

/-- A tip of the right child and a tip of the left child meet at the node. -/
theorem toGen_node_cross' (h : ℝ) {l r : OrientedTimeTree ι} (hd : Disjoint (tips l) (tips r)) {a b : ι}
    (ha : a ∈ tips r) (hb : b ∈ tips l) : toGen (node h l r) a b = h := by
  have ha' : a ∉ tips l := fun h' => Finset.disjoint_left.1 hd h' ha
  have hb' : b ∉ tips r := fun h' => Finset.disjoint_left.1 hd hb h'
  simp [toGen, ha, hb, ha', hb']

/-- The matrix of heights is symmetric. -/
theorem toGen_symm (t : OrientedTimeTree ι) (a b : ι) : toGen t a b = toGen t b a := by
  induction t with
  | leaf i t => simp [toGen, and_comm]
  | node h l r ihl ihr =>
    by_cases h1 : a ∈ tips l <;> by_cases h2 : b ∈ tips l <;> by_cases h3 : a ∈ tips r <;>
      by_cases h4 : b ∈ tips r <;> simp [toGen, h1, h2, h3, h4, ihl, ihr]

/-- No two tips of a well-formed tree meet above its root, and no tip is sampled above it. -/
theorem toGen_le_height {t : OrientedTimeTree ι} (ht : WellFormed t) {a b : ι} (ha : a ∈ tips t)
    (hb : b ∈ tips t) : toGen t a b ≤ height t := by
  induction t with
  | leaf i t =>
    rw [tips_leaf, Finset.mem_singleton] at ha hb
    rw [ha, hb, toGen_leaf]; rfl
  | node h l r ihl ihr =>
    obtain ⟨hd, hlh, hrh, hl, hr⟩ := ht
    rw [tips_node, Finset.mem_union] at ha hb
    rw [height_node]
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [toGen_node_left h r ha hb]; exact (ihl hl ha hb).trans hlh.le
    · rw [toGen_node_cross h hd ha hb]
    · rw [toGen_node_cross' h hd ha hb]
    · rw [toGen_node_right h hd ha hb]; exact (ihr hr ha hb).trans hrh.le

/-- The sampling time of a tip is on the diagonal, and the diagonal is below every height at which
the tip meets another tip: stated here as the diagonal being at most the root height. -/
theorem toGen_diag_le_height {t : OrientedTimeTree ι} (ht : WellFormed t) {a : ι} (ha : a ∈ tips t) :
    toGen t a a ≤ height t :=
  toGen_le_height ht ha ha

/-! ### Clusters of the tree and clusters of the matrix -/

/-- `IsCluster` reads only the entries among the tips `U`. -/
theorem isCluster_congr {U B : Finset ι} {T T' : Gen ι} (hBU : B ⊆ U)
    (h : ∀ a ∈ U, ∀ b ∈ U, T a b = T' a b) : IsCluster U T B ↔ IsCluster U T' B := by
  constructor
  · intro hc i hi i' hi' k hk j hj
    rw [← h i (hBU hi) i' (hBU hi'), ← h k (hBU hk) j (Finset.mem_sdiff.1 hj).1]
    exact hc i hi i' hi' k hk j hj
  · intro hc i hi i' hi' k hk j hj
    rw [h i (hBU hi) i' (hBU hi'), h k (hBU hk) j (Finset.mem_sdiff.1 hj).1]
    exact hc i hi i' hi' k hk j hj

/-- A cluster of a well-formed tree is a cluster of its matrix of heights. For the whole tree the
statement is empty, because `IsCluster U T U` holds for every matrix. -/
theorem isCluster_of_mem_clusters {t : OrientedTimeTree ι} (ht : WellFormed t) {B : Finset ι}
    (hB : B ∈ clusters t) : IsCluster (tips t) (toGen t) B := by
  induction t generalizing B with
  | leaf i t =>
    rw [clusters, Finset.mem_singleton] at hB
    intro a _ a' _ k _ j hj
    rw [hB, tips_leaf, Finset.sdiff_self] at hj
    exact absurd hj (Finset.notMem_empty j)
  | node h l r ihl ihr =>
    obtain ⟨hd, hlh, hrh, hl, hr⟩ := ht
    rw [clusters, Finset.mem_insert, Finset.mem_union] at hB
    intro a ha a' ha' k hk j hj
    rw [tips_node, Finset.mem_sdiff, Finset.mem_union] at hj
    rcases hB with rfl | hB | hB
    · exact absurd (Finset.mem_union.2 hj.1) hj.2
    · have hsub := subset_tips_of_mem_clusters hB
      rw [toGen_node_left h r (hsub ha) (hsub ha')]
      rcases hj.1 with hjl | hjr
      · rw [toGen_node_left h r (hsub hk) hjl]
        exact ihl hl hB a ha a' ha' k hk j (Finset.mem_sdiff.2 ⟨hjl, hj.2⟩)
      · rw [toGen_node_cross h hd (hsub hk) hjr]
        exact (toGen_le_height hl (hsub ha) (hsub ha')).trans_lt hlh
    · have hsub := subset_tips_of_mem_clusters hB
      rw [toGen_node_right h hd (hsub ha) (hsub ha')]
      rcases hj.1 with hjl | hjr
      · rw [toGen_node_cross' h hd (hsub hk) hjl]
        exact (toGen_le_height hr (hsub ha) (hsub ha')).trans_lt hrh
      · rw [toGen_node_right h hd (hsub hk) hjr]
        exact ihr hr hB a ha a' ha' k hk j (Finset.mem_sdiff.2 ⟨hjr, hj.2⟩)

/-- A nonempty set of tips that is a cluster of the matrix of heights of a well-formed tree is a
cluster of the tree. -/
theorem mem_clusters_of_isCluster {t : OrientedTimeTree ι} (ht : WellFormed t) {B : Finset ι}
    (hsub : B ⊆ tips t) (hne : B.Nonempty) (hc : IsCluster (tips t) (toGen t) B) :
    B ∈ clusters t := by
  induction t generalizing B with
  | leaf i t =>
    rw [tips_leaf] at hsub
    rw [clusters, Finset.mem_singleton]
    exact (Finset.subset_singleton_iff.1 hsub).resolve_left hne.ne_empty
  | node h l r ihl ihr =>
    obtain ⟨hd, hlh, hrh, hl, hr⟩ := ht
    have hwf : WellFormed (node h l r) := ⟨hd, hlh, hrh, hl, hr⟩
    rw [clusters, Finset.mem_insert, Finset.mem_union]
    by_cases hfull : B = tips l ∪ tips r
    · exact Or.inl hfull
    right
    -- a tip of the tree outside `B`
    obtain ⟨j, hjt, hjB⟩ : ∃ j, j ∈ tips l ∪ tips r ∧ j ∉ B := by
      by_contra hno
      push Not at hno
      exact hfull (Finset.Subset.antisymm hsub hno)
    -- `B` cannot meet both children
    have hside : B ⊆ tips l ∨ B ⊆ tips r := by
      by_contra hno
      rw [not_or, Finset.not_subset, Finset.not_subset] at hno
      obtain ⟨⟨b, hbB, hbl⟩, ⟨a, haB, har⟩⟩ := hno
      have hal : a ∈ tips l := (Finset.mem_union.1 (hsub haB)).resolve_right har
      have hbr : b ∈ tips r := (Finset.mem_union.1 (hsub hbB)).resolve_left hbl
      have h1 := hc a haB b hbB a haB j (Finset.mem_sdiff.2 ⟨hjt, hjB⟩)
      rw [toGen_node_cross h hd hal hbr] at h1
      have h2 := toGen_le_height hwf (hsub haB) hjt
      rw [height_node] at h2
      exact absurd h1 (not_lt.2 h2)
    rcases hside with hBl | hBr
    · refine Or.inl (ihl hl hBl hne ?_)
      intro a ha a' ha' k hk j' hj'
      rw [Finset.mem_sdiff] at hj'
      have h1 := hc a ha a' ha' k hk j'
        (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hj'.1, hj'.2⟩)
      rwa [toGen_node_left h r (hBl ha) (hBl ha'), toGen_node_left h r (hBl hk) hj'.1] at h1
    · refine Or.inr (ihr hr hBr hne ?_)
      intro a ha a' ha' k hk j' hj'
      rw [Finset.mem_sdiff] at hj'
      have h1 := hc a ha a' ha' k hk j'
        (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hj'.1, hj'.2⟩)
      rwa [toGen_node_right h hd (hBr ha) (hBr ha'), toGen_node_right h hd (hBr hk) hj'.1] at h1

/-- **Clusters of the tree are clusters of the matrix.** For a well-formed tree `t` and a nonempty
set `B` of its tips, `B` is a cluster of the matrix of heights exactly when it is the tip set of a
subtree. The two excluded cases: the empty set satisfies `IsCluster` for every matrix and is never
a cluster of a tree; the whole tip set satisfies `IsCluster` for every matrix and is always a
cluster of the tree, so it is covered by the statement. -/
theorem isCluster_iff_mem_clusters {t : OrientedTimeTree ι} (ht : WellFormed t) {B : Finset ι}
    (hsub : B ⊆ tips t) (hne : B.Nonempty) :
    IsCluster (tips t) (toGen t) B ↔ B ∈ clusters t :=
  ⟨mem_clusters_of_isCluster ht hsub hne, isCluster_of_mem_clusters ht⟩

/-- The same for the subtrees below the root: a nonempty proper set of tips is a cluster of the
matrix exactly when it is the tip set of a subtree other than the whole tree. -/
theorem isCluster_iff_mem_clusters_proper {t : OrientedTimeTree ι} (ht : WellFormed t) {B : Finset ι}
    (hsub : B ⊆ tips t) (hne : B.Nonempty) (hproper : B ≠ tips t) :
    IsCluster (tips t) (toGen t) B ↔ B ∈ clusters t ∧ B ≠ tips t := by
  rw [isCluster_iff_mem_clusters ht hsub hne]
  exact ⟨fun h => ⟨h, hproper⟩, fun h => h.1⟩

/-- A characterisation of the clusters of a well-formed tree by its matrix of heights. -/
theorem mem_clusters_iff {t : OrientedTimeTree ι} (ht : WellFormed t) {B : Finset ι} :
    B ∈ clusters t ↔ B ⊆ tips t ∧ B.Nonempty ∧ IsCluster (tips t) (toGen t) B :=
  ⟨fun h => ⟨subset_tips_of_mem_clusters h, nonempty_of_mem_clusters h,
      isCluster_of_mem_clusters ht h⟩,
    fun h => mem_clusters_of_isCluster ht h.1 h.2.1 h.2.2⟩

/-- **The matrix determines the clusters.** Two well-formed trees on the same tips with the same
heights between tips have the same clusters, so they differ at most in the order of the children
at their nodes. -/
theorem clusters_eq_of_toGen_eq {t t' : OrientedTimeTree ι} (ht : WellFormed t) (ht' : WellFormed t')
    (htips : tips t = tips t')
    (h : ∀ a ∈ tips t, ∀ b ∈ tips t, toGen t a b = toGen t' a b) : clusters t = clusters t' := by
  ext B
  rw [mem_clusters_iff ht, mem_clusters_iff ht', ← htips]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (isCluster_congr h1 h).1 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (isCluster_congr h1 h).2 h3⟩

/-! ### Trees up to swapping children -/

omit [DecidableEq ι] in
/-- Two oriented trees are isomorphic when one is obtained from the other by swapping the two
children at some of the nodes. The classes of this relation are the unoriented time-trees. -/
inductive Iso : OrientedTimeTree ι → OrientedTimeTree ι → Prop
  | leaf (i : ι) (s : ℝ) : Iso (leaf i s) (leaf i s)
  | node (h : ℝ) {l l' r r' : OrientedTimeTree ι} :
      Iso l l' → Iso r r' → Iso (node h l r) (node h l' r')
  | swap (h : ℝ) {l l' r r' : OrientedTimeTree ι} :
      Iso l l' → Iso r r' → Iso (node h l r) (node h r' l')

omit [DecidableEq ι] in
theorem Iso.refl (t : OrientedTimeTree ι) : Iso t t := by
  induction t with
  | leaf i s => exact Iso.leaf i s
  | node h l r ihl ihr => exact Iso.node h ihl ihr

omit [DecidableEq ι] in
theorem Iso.symm {t t' : OrientedTimeTree ι} (h : Iso t t') : Iso t' t := by
  induction h with
  | leaf i s => exact Iso.leaf i s
  | node k _ _ ihl ihr => exact Iso.node k ihl ihr
  | swap k _ _ ihl ihr => exact Iso.swap k ihr ihl

omit [DecidableEq ι] in
theorem Iso.trans {t t' t'' : OrientedTimeTree ι} (h1 : Iso t t') (h2 : Iso t' t'') :
    Iso t t'' := by
  induction h1 generalizing t'' with
  | leaf i s => exact h2
  | node k _ _ ihl ihr =>
    cases h2 with
    | node _ hl hr => exact Iso.node k (ihl hl) (ihr hr)
    | swap _ hl hr => exact Iso.swap k (ihl hl) (ihr hr)
  | swap k _ _ ihl ihr =>
    cases h2 with
    | node _ hr hl => exact Iso.swap k (ihl hl) (ihr hr)
    | swap _ hr hl => exact Iso.node k (ihl hl) (ihr hr)

theorem Iso.tips_eq {t t' : OrientedTimeTree ι} (h : Iso t t') : tips t' = tips t := by
  induction h with
  | leaf i s => rfl
  | node k _ _ ihl ihr => rw [tips_node, tips_node, ihl, ihr]
  | swap k _ _ ihl ihr => rw [tips_node, tips_node, ihl, ihr, Finset.union_comm]

omit [DecidableEq ι] in
theorem Iso.height_eq {t t' : OrientedTimeTree ι} (h : Iso t t') : height t' = height t := by
  cases h <;> rfl

omit [DecidableEq ι] in
theorem Iso.leafCount_eq {t t' : OrientedTimeTree ι} (h : Iso t t') :
    leafCount t' = leafCount t := by
  induction h with
  | leaf i s => rfl
  | node k _ _ ihl ihr => simp only [leafCount, ihl, ihr]
  | swap k _ _ ihl ihr => simp only [leafCount, ihl, ihr]; exact Nat.add_comm _ _

theorem Iso.clusters_eq {t t' : OrientedTimeTree ι} (h : Iso t t') : clusters t' = clusters t := by
  induction h with
  | leaf i s => rfl
  | node k hl hr ihl ihr => simp only [clusters, ihl, ihr, hl.tips_eq, hr.tips_eq]
  | swap k hl hr ihl ihr =>
    simp only [clusters, ihl, ihr, hl.tips_eq, hr.tips_eq]
    rw [Finset.union_comm (tips _), Finset.union_comm (clusters _)]

theorem Iso.wellFormed {t t' : OrientedTimeTree ι} (h : Iso t t') (ht : WellFormed t) :
    WellFormed t' := by
  induction h with
  | leaf i s => exact ht
  | node k hl hr ihl ihr =>
    obtain ⟨hd, h1, h2, wl, wr⟩ := ht
    exact ⟨by rw [hl.tips_eq, hr.tips_eq]; exact hd, by rw [hl.height_eq]; exact h1,
      by rw [hr.height_eq]; exact h2, ihl wl, ihr wr⟩
  | swap k hl hr ihl ihr =>
    obtain ⟨hd, h1, h2, wl, wr⟩ := ht
    exact ⟨by rw [hl.tips_eq, hr.tips_eq]; exact hd.symm, by rw [hr.height_eq]; exact h2,
      by rw [hl.height_eq]; exact h1, ihr wr, ihl wl⟩

/-- Swapping children does not change the matrix of heights of a well-formed tree. -/
theorem Iso.toGen_eq {t t' : OrientedTimeTree ι} (h : Iso t t') (ht : WellFormed t) :
    toGen t' = toGen t := by
  induction h with
  | leaf i s => rfl
  | node k hl hr ihl ihr =>
    obtain ⟨hd, h1, h2, wl, wr⟩ := ht
    funext a b
    simp only [toGen, ihl wl, ihr wr, hl.tips_eq, hr.tips_eq]
  | @swap k l l' r r' hl hr ihl ihr =>
    obtain ⟨hd, -, -, wl, wr⟩ := ht
    have hd' := Finset.disjoint_left.1 hd
    funext a b
    simp only [toGen, ihl wl, ihr wr, hl.tips_eq, hr.tips_eq]
    by_cases h1 : a ∈ tips l <;> by_cases h2 : b ∈ tips l <;> by_cases h3 : a ∈ tips r <;>
      by_cases h4 : b ∈ tips r <;>
      first
        | exact absurd h3 (hd' h1)
        | exact absurd h4 (hd' h2)
        | simp [h1, h2, h3, h4]

/-! ### The matrix of heights determines the tree up to swapping children -/

/-- In a well-formed tree two tips meet strictly below the root exactly when they are in the same
child of the root. -/
theorem toGen_lt_iff_same_side {h : ℝ} {l r : OrientedTimeTree ι} (ht : WellFormed (node h l r))
    {a b : ι} (ha : a ∈ tips (node h l r)) (hb : b ∈ tips (node h l r)) :
    toGen (node h l r) a b < h ↔ (a ∈ tips l ↔ b ∈ tips l) := by
  obtain ⟨hd, hlh, hrh, hl, hr⟩ := ht
  have hd' := Finset.disjoint_left.1 hd
  rw [tips_node, Finset.mem_union] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [toGen_node_left h r ha hb]
    exact ⟨fun _ => ⟨fun _ => hb, fun _ => ha⟩, fun _ => (toGen_le_height hl ha hb).trans_lt hlh⟩
  · rw [toGen_node_cross h hd ha hb]
    exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd hb (hd' (h'.1 ha))⟩
  · rw [toGen_node_cross' h hd ha hb]
    exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd ha (hd' (h'.2 hb))⟩
  · rw [toGen_node_right h hd ha hb]
    exact ⟨fun _ => ⟨fun h' => absurd ha (hd' h'), fun h' => absurd hb (hd' h')⟩,
      fun _ => (toGen_le_height hr ha hb).trans_lt hrh⟩

omit [DecidableEq ι] in
/-- A node has at least two leaves. -/
theorem two_le_leafCount_node (h : ℝ) (l r : OrientedTimeTree ι) :
    2 ≤ leafCount (node h l r) := by
  have h1 := leafCount_pos l
  have h2 := leafCount_pos r
  change 2 ≤ leafCount l + leafCount r
  omega

/-- **The matrix determines the tree up to orientation.** Two well-formed trees on the same tips
with the same heights between tips differ only in the order of the children at their nodes. -/
theorem iso_of_toGen_eq {t t' : OrientedTimeTree ι} (ht : WellFormed t) (ht' : WellFormed t')
    (htips : tips t = tips t')
    (h : ∀ a ∈ tips t, ∀ b ∈ tips t, toGen t a b = toGen t' a b) : Iso t t' := by
  induction t generalizing t' with
  | leaf i s =>
    cases t' with
    | leaf j s' =>
      rw [tips_leaf, tips_leaf, Finset.singleton_inj] at htips
      subst htips
      have := h i (Finset.mem_singleton_self i) i (Finset.mem_singleton_self i)
      rw [toGen_leaf, toGen_leaf] at this
      subst this
      exact Iso.leaf i s
    | node h' l' r' =>
      have h1 := card_tips ht'
      rw [← htips, tips_leaf, Finset.card_singleton] at h1
      have h2 := two_le_leafCount_node h' l' r'
      omega
  | node k l r ihl ihr =>
    cases t' with
    | leaf j s' =>
      have h1 := card_tips ht
      rw [htips, tips_leaf, Finset.card_singleton] at h1
      have h2 := two_le_leafCount_node k l r
      omega
    | node k' l' r' =>
      have hwf := ht
      have hwf' := ht'
      obtain ⟨hd, hlh, hrh, hl, hr⟩ := ht
      obtain ⟨hd', hlh', hrh', hl', hr'⟩ := ht'
      have hdl := Finset.disjoint_left.1 hd
      have hdl' := Finset.disjoint_left.1 hd'
      obtain ⟨a0, ha0⟩ := tips_nonempty l
      obtain ⟨b0, hb0⟩ := tips_nonempty r
      obtain ⟨a1, ha1⟩ := tips_nonempty l'
      obtain ⟨b1, hb1⟩ := tips_nonempty r'
      have hto : ∀ {x}, x ∈ tips (node k l r) → x ∈ tips (node k' l' r') := fun hx => by
        rw [← htips]; exact hx
      have hfrom : ∀ {x}, x ∈ tips (node k' l' r') → x ∈ tips (node k l r) := fun hx => by
        rw [htips]; exact hx
      have hmemL : ∀ {x}, x ∈ tips l → x ∈ tips (node k l r) := fun hx =>
        Finset.mem_union_left _ hx
      have hmemR : ∀ {x}, x ∈ tips r → x ∈ tips (node k l r) := fun hx =>
        Finset.mem_union_right _ hx
      have hmemL' : ∀ {x}, x ∈ tips l' → x ∈ tips (node k' l' r') := fun hx =>
        Finset.mem_union_left _ hx
      have hmemR' : ∀ {x}, x ∈ tips r' → x ∈ tips (node k' l' r') := fun hx =>
        Finset.mem_union_right _ hx
      -- the root heights agree
      have hk : k = k' := by
        apply le_antisymm
        · have e := h a0 (hmemL ha0) b0 (hmemR hb0)
          rw [toGen_node_cross k hd ha0 hb0] at e
          rw [e]
          have := toGen_le_height hwf' (hto (hmemL ha0)) (hto (hmemR hb0))
          rwa [height_node] at this
        · have e := h a1 (hfrom (hmemL' ha1)) b1 (hfrom (hmemR' hb1))
          rw [toGen_node_cross k' hd' ha1 hb1] at e
          rw [← e]
          have := toGen_le_height hwf (hfrom (hmemL' ha1)) (hfrom (hmemR' hb1))
          rwa [height_node] at this
      subst hk
      -- being in the same child is read off the matrix
      have hside : ∀ a ∈ tips (node k l r), ∀ b ∈ tips (node k l r),
          ((a ∈ tips l ↔ b ∈ tips l) ↔ (a ∈ tips l' ↔ b ∈ tips l')) := by
        intro a ha b hb
        rw [← toGen_lt_iff_same_side hwf ha hb,
          ← toGen_lt_iff_same_side hwf' (hto ha) (hto hb), h a ha b hb]
      have hright : ∀ x, x ∈ tips r ↔ x ∈ tips (node k l r) ∧ x ∉ tips l := fun x =>
        ⟨fun hx => ⟨hmemR hx, fun hx' => hdl hx' hx⟩,
          fun hx => (Finset.mem_union.1 hx.1).resolve_left hx.2⟩
      have hright' : ∀ x, x ∈ tips r' ↔ x ∈ tips (node k l r) ∧ x ∉ tips l' := fun x =>
        ⟨fun hx => ⟨hfrom (hmemR' hx), fun hx' => hdl' hx' hx⟩,
          fun hx => (Finset.mem_union.1 (hto hx.1)).resolve_left hx.2⟩
      have hleftmem : ∀ x, x ∈ tips l → x ∈ tips (node k l r) := fun x hx => hmemL hx
      have hleftmem' : ∀ x, x ∈ tips l' → x ∈ tips (node k l r) := fun x hx =>
        hfrom (hmemL' hx)
      by_cases hcase : a0 ∈ tips l'
      · -- the children correspond in order
        have hL : tips l = tips l' := by
          ext x
          constructor
          · intro hx
            exact ((hside a0 (hmemL ha0) x (hmemL hx)).1 ⟨fun _ => hx, fun _ => ha0⟩).1 hcase
          · intro hx
            exact ((hside a0 (hmemL ha0) x (hleftmem' x hx)).2 ⟨fun _ => hx, fun _ => hcase⟩).1 ha0
        have hR : tips r = tips r' := by
          ext x
          rw [hright, hright', hL]
        refine Iso.node k (ihl hl hl' hL ?_) (ihr hr hr' hR ?_)
        · intro a ha b hb
          have e := h a (hmemL ha) b (hmemL hb)
          rwa [toGen_node_left k r ha hb, toGen_node_left k r' (hL ▸ ha) (hL ▸ hb)] at e
        · intro a ha b hb
          have e := h a (hmemR ha) b (hmemR hb)
          rwa [toGen_node_right k hd ha hb, toGen_node_right k hd' (hR ▸ ha) (hR ▸ hb)] at e
      · -- the children correspond crosswise
        have hL : tips l = tips r' := by
          ext x
          rw [hright']
          constructor
          · intro hx
            refine ⟨hmemL hx, fun hx' => hcase ?_⟩
            exact ((hside a0 (hmemL ha0) x (hmemL hx)).1 ⟨fun _ => hx, fun _ => ha0⟩).2 hx'
          · rintro ⟨hx, hx'⟩
            exact ((hside a0 (hmemL ha0) x hx).2
              ⟨fun h' => absurd h' hcase, fun h' => absurd h' hx'⟩).1 ha0
        have hR : tips r = tips l' := by
          ext x
          rw [hright]
          constructor
          · rintro ⟨hx, hx'⟩
            by_contra hnot
            exact hx' (hL ▸ (hright' x).2 ⟨hx, hnot⟩)
          · intro hx
            refine ⟨hleftmem' x hx, fun hx' => ?_⟩
            exact hdl' hx (hL ▸ hx')
        refine Iso.swap k (ihl hl hr' hL ?_) (ihr hr hl' hR ?_)
        · intro a ha b hb
          have e := h a (hmemL ha) b (hmemL hb)
          rwa [toGen_node_left k r ha hb, toGen_node_right k hd' (hL ▸ ha) (hL ▸ hb)] at e
        · intro a ha b hb
          have e := h a (hmemR ha) b (hmemR hb)
          rwa [toGen_node_right k hd ha hb, toGen_node_left k r' (hR ▸ ha) (hR ▸ hb)] at e

/-- For well-formed trees, differing only in the order of children is the same as having the same
tips and the same matrix of heights among them. -/
theorem iso_iff_toGen_eq {t t' : OrientedTimeTree ι} (ht : WellFormed t) (ht' : WellFormed t') :
    Iso t t' ↔ tips t = tips t' ∧ ∀ a ∈ tips t, ∀ b ∈ tips t, toGen t a b = toGen t' a b :=
  ⟨fun h => ⟨h.tips_eq.symm, fun a _ b _ => by rw [h.toGen_eq ht]⟩,
    fun h => iso_of_toGen_eq ht ht' h.1 h.2⟩

end OrientedTimeTree

end PhyloLean
