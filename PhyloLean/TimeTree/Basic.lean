import PhyloLean.TimeTree.Oriented

/-!
# Time-trees

A time-tree is a rooted binary tree whose leaves carry a tip and its sampling time and whose
internal nodes carry a height, with no order on the two children of a node. Heights are measured
into the past, so a node is higher than its children.

`TimeTree ι` is the type of well-formed oriented time-trees (`OrientedTimeTree`, the inductive
type of `Oriented.lean`) up to swapping the children at any nodes. Every element is a genuine
tree: the children of a node have disjoint tips and are strictly lower than the node.

| Object | Meaning |
|---|---|
| `TimeTree ι` | time-trees with tips in `ι`, children unordered |
| `TimeTree.mk o ho` | the time-tree of a well-formed oriented tree `o` |
| `TimeTree.leaf i s`, `TimeTree.node h l r` | a single tip sampled at `s`; the tree with root at height `h` over `l` and `r` |
| `tips t`, `height t`, `leafCount t`, `clusters t` | as for oriented trees |
| `toGen t` | the matrix of heights: sampling times on the diagonal, heights of common ancestors off it |

| Theorem | Statement |
|---|---|
| `mk_eq_mk` | two oriented trees give the same time-tree exactly when they differ by swaps of children |
| `node_comm` | `node h l r = node h r l` |
| `leaf_or_node` | every time-tree is a leaf or a node |
| `ext_toGen` | a time-tree is determined by its tips and its matrix of heights |
| `card_tips`, `card_clusters`, `clusters_laminar` | `leafCount t` tips, `2 * leafCount t - 1` clusters, nested or disjoint |
| `isCluster_iff_mem_clusters` | a nonempty set of tips is a cluster of the matrix exactly when it is a cluster of the tree |
-/

open Finset

namespace PhyloLean

variable {ι : Type*} [DecidableEq ι]

/-- Well-formed oriented time-trees up to swapping children. -/
def OrientedTimeTree.wfSetoid (ι : Type*) [DecidableEq ι] :
    Setoid {t : OrientedTimeTree ι // t.WellFormed} :=
  ⟨fun a b => OrientedTimeTree.Iso a.1 b.1,
    ⟨fun a => OrientedTimeTree.Iso.refl a.1, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩

/-- A time-tree with tips in `ι`: a rooted binary tree with sampling times at the leaves and
heights at the nodes, every node strictly above its two children, which are unordered and have
disjoint sets of tips. -/
def TimeTree (ι : Type*) [DecidableEq ι] : Type _ := Quotient (OrientedTimeTree.wfSetoid ι)

namespace TimeTree

open OrientedTimeTree (Iso)

/-- The time-tree of a well-formed oriented tree. -/
def mk (o : OrientedTimeTree ι) (ho : o.WellFormed) : TimeTree ι :=
  Quotient.mk (OrientedTimeTree.wfSetoid ι) ⟨o, ho⟩

/-- Two oriented trees give the same time-tree exactly when they differ by swaps of children. -/
theorem mk_eq_mk {o o' : OrientedTimeTree ι} {ho : o.WellFormed} {ho' : o'.WellFormed} :
    mk o ho = mk o' ho' ↔ Iso o o' :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Every time-tree comes from an oriented tree. -/
theorem exists_rep (t : TimeTree ι) : ∃ (o : OrientedTimeTree ι) (ho : o.WellFormed), t = mk o ho :=
  Quotient.inductionOn t fun ⟨o, ho⟩ => ⟨o, ho, rfl⟩

/-- An oriented tree representing `t`, chosen arbitrarily. -/
noncomputable def rep (t : TimeTree ι) : OrientedTimeTree ι := (Quotient.out t).1

theorem rep_wellFormed (t : TimeTree ι) : (rep t).WellFormed := (Quotient.out t).2

theorem mk_rep (t : TimeTree ι) : mk (rep t) (rep_wellFormed t) = t := Quotient.out_eq t

/-! ### Tips, heights, clusters and the matrix of heights -/

/-- The tips of a time-tree. -/
def tips : TimeTree ι → Finset ι :=
  Quotient.lift (fun a => a.1.tips) fun _ _ (h : Iso _ _) => h.tips_eq.symm

/-- The height of the root: the sampling time for a single tip. -/
def height : TimeTree ι → ℝ :=
  Quotient.lift (fun a => a.1.height) fun _ _ (h : Iso _ _) => h.height_eq.symm

/-- The number of leaves. -/
def leafCount : TimeTree ι → ℕ :=
  Quotient.lift (fun a => a.1.leafCount) fun _ _ (h : Iso _ _) => h.leafCount_eq.symm

/-- The tip sets of all subtrees: the single tips, the internal nodes and the whole tree. -/
def clusters : TimeTree ι → Finset (Finset ι) :=
  Quotient.lift (fun a => a.1.clusters) fun _ _ (h : Iso _ _) => h.clusters_eq.symm

/-- The matrix of heights. For tips `a`, `b` of the tree, `toGen t a b` is the sampling time of
`a` when `a = b`, and otherwise the height of the most recent common ancestor of `a` and `b`.
Entries with an index that is not a tip of the tree are `0`. -/
noncomputable def toGen : TimeTree ι → Gen ι :=
  Quotient.lift (fun a => a.1.toGen) fun a _ (h : Iso _ _) => (h.toGen_eq a.2).symm

@[simp] theorem tips_mk (o : OrientedTimeTree ι) (ho : o.WellFormed) :
    tips (mk o ho) = o.tips := rfl

@[simp] theorem height_mk (o : OrientedTimeTree ι) (ho : o.WellFormed) :
    height (mk o ho) = o.height := rfl

@[simp] theorem leafCount_mk (o : OrientedTimeTree ι) (ho : o.WellFormed) :
    leafCount (mk o ho) = o.leafCount := rfl

@[simp] theorem clusters_mk (o : OrientedTimeTree ι) (ho : o.WellFormed) :
    clusters (mk o ho) = o.clusters := rfl

@[simp] theorem toGen_mk (o : OrientedTimeTree ι) (ho : o.WellFormed) :
    toGen (mk o ho) = o.toGen := rfl

theorem tips_rep (t : TimeTree ι) : (rep t).tips = tips t := congrArg tips (mk_rep t)

theorem height_rep (t : TimeTree ι) : (rep t).height = height t := congrArg height (mk_rep t)

theorem tips_nonempty (t : TimeTree ι) : (tips t).Nonempty := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact o.tips_nonempty

theorem leafCount_pos (t : TimeTree ι) : 0 < leafCount t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact o.leafCount_pos

/-- A time-tree has as many tips as leaves. -/
theorem card_tips (t : TimeTree ι) : (tips t).card = leafCount t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedTimeTree.card_tips ho

/-- A cluster is a set of tips of the tree. -/
theorem subset_tips_of_mem_clusters {t : TimeTree ι} {B : Finset ι} (hB : B ∈ clusters t) :
    B ⊆ tips t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedTimeTree.subset_tips_of_mem_clusters hB

/-- A cluster is not empty. -/
theorem nonempty_of_mem_clusters {t : TimeTree ι} {B : Finset ι} (hB : B ∈ clusters t) :
    B.Nonempty := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedTimeTree.nonempty_of_mem_clusters hB

/-- The whole tree is a cluster. -/
theorem tips_mem_clusters (t : TimeTree ι) : tips t ∈ clusters t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact o.tips_mem_clusters

/-- Every single tip is a cluster. -/
theorem singleton_mem_clusters {t : TimeTree ι} {i : ι} (hi : i ∈ tips t) : {i} ∈ clusters t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedTimeTree.singleton_mem_clusters hi

/-- Two clusters of a time-tree are nested or disjoint. -/
theorem clusters_laminar (t : TimeTree ι) {B B' : Finset ι} (hB : B ∈ clusters t)
    (hB' : B' ∈ clusters t) : B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B' := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedTimeTree.clusters_laminar ho hB hB'

/-- A time-tree with `n` leaves has `2n - 1` clusters. -/
theorem card_clusters (t : TimeTree ι) : (clusters t).card = 2 * leafCount t - 1 := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedTimeTree.card_clusters ho

/-- The matrix of heights is symmetric. -/
theorem toGen_symm (t : TimeTree ι) (a b : ι) : toGen t a b = toGen t b a := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact o.toGen_symm a b

/-- No two tips meet above the root, and no tip is sampled above it. -/
theorem toGen_le_height (t : TimeTree ι) {a b : ι} (ha : a ∈ tips t) (hb : b ∈ tips t) :
    toGen t a b ≤ height t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedTimeTree.toGen_le_height ho ha hb

/-- **Clusters of the tree are clusters of the matrix.** For a nonempty set `B` of tips of a
time-tree, `B` is a cluster of the matrix of heights exactly when it is the tip set of a subtree.
The whole tip set is covered: it satisfies `IsCluster` for every matrix and is always a cluster of
the tree. The empty set is excluded: it satisfies `IsCluster` for every matrix and is never a
cluster of a tree. -/
theorem isCluster_iff_mem_clusters (t : TimeTree ι) {B : Finset ι} (hsub : B ⊆ tips t)
    (hne : B.Nonempty) : IsCluster (tips t) (toGen t) B ↔ B ∈ clusters t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedTimeTree.isCluster_iff_mem_clusters ho hsub hne

/-- A characterisation of the clusters of a time-tree by its matrix of heights. -/
theorem mem_clusters_iff (t : TimeTree ι) {B : Finset ι} :
    B ∈ clusters t ↔ B ⊆ tips t ∧ B.Nonempty ∧ IsCluster (tips t) (toGen t) B := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedTimeTree.mem_clusters_iff ho

/-- **A time-tree is its matrix of heights.** Two time-trees with the same tips and the same
heights between tips are equal. -/
theorem ext_toGen {t t' : TimeTree ι} (htips : tips t = tips t')
    (h : ∀ a ∈ tips t, ∀ b ∈ tips t, toGen t a b = toGen t' a b) : t = t' := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  obtain ⟨o', ho', rfl⟩ := exists_rep t'
  exact mk_eq_mk.2 (OrientedTimeTree.iso_of_toGen_eq ho ho' htips h)

theorem ext_toGen_iff {t t' : TimeTree ι} :
    t = t' ↔ tips t = tips t' ∧ ∀ a ∈ tips t, ∀ b ∈ tips t, toGen t a b = toGen t' a b :=
  ⟨fun h => by subst h; exact ⟨rfl, fun _ _ _ _ => rfl⟩, fun h => ext_toGen h.1 h.2⟩

/-! ### Leaves and nodes -/

/-- The time-tree with the single tip `i`, sampled at time `s`. -/
def leaf (i : ι) (s : ℝ) : TimeTree ι := mk (OrientedTimeTree.leaf i s) trivial

/-- The time-tree with root at height `h` over the two subtrees `l` and `r`, which must have
disjoint tips and be strictly lower than `h`. -/
noncomputable def node (h : ℝ) (l r : TimeTree ι) (hd : Disjoint (tips l) (tips r))
    (hl : height l < h) (hr : height r < h) : TimeTree ι :=
  mk (OrientedTimeTree.node h (rep l) (rep r))
    ⟨by rw [tips_rep, tips_rep]; exact hd, by rw [height_rep]; exact hl,
      by rw [height_rep]; exact hr, rep_wellFormed l, rep_wellFormed r⟩

/-- The time-tree of an oriented node is the node over the time-trees of its children. -/
theorem mk_node (h : ℝ) (a b : OrientedTimeTree ι) (hw : (OrientedTimeTree.node h a b).WellFormed) :
    mk (OrientedTimeTree.node h a b) hw
      = node h (mk a hw.2.2.2.1) (mk b hw.2.2.2.2) hw.1 hw.2.1 hw.2.2.1 :=
  mk_eq_mk.2 (Iso.node h (mk_eq_mk.1 (mk_rep (mk a hw.2.2.2.1)).symm)
    (mk_eq_mk.1 (mk_rep (mk b hw.2.2.2.2)).symm))

/-- The two children of a node are not ordered. -/
theorem node_comm (h : ℝ) (l r : TimeTree ι) (hd : Disjoint (tips l) (tips r))
    (hl : height l < h) (hr : height r < h) :
    node h l r hd hl hr = node h r l hd.symm hr hl :=
  mk_eq_mk.2 (Iso.swap h (Iso.refl _) (Iso.refl _))

@[simp] theorem tips_leaf (i : ι) (s : ℝ) : tips (leaf i s) = {i} := rfl

@[simp] theorem height_leaf (i : ι) (s : ℝ) : height (leaf i s) = s := rfl

@[simp] theorem tips_node (h : ℝ) (l r : TimeTree ι) (hd : Disjoint (tips l) (tips r))
    (hl : height l < h) (hr : height r < h) : tips (node h l r hd hl hr) = tips l ∪ tips r := by
  change (rep l).tips ∪ (rep r).tips = _
  rw [tips_rep, tips_rep]

@[simp] theorem height_node (h : ℝ) (l r : TimeTree ι) (hd : Disjoint (tips l) (tips r))
    (hl : height l < h) (hr : height r < h) : height (node h l r hd hl hr) = h := rfl

/-- Every time-tree is a single tip or a node over two time-trees. -/
theorem leaf_or_node (t : TimeTree ι) :
    (∃ i s, t = leaf i s) ∨
      ∃ (h : ℝ) (l r : TimeTree ι) (hd : Disjoint (tips l) (tips r)) (hl : height l < h)
        (hr : height r < h), t = node h l r hd hl hr := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  cases o with
  | leaf i s => exact Or.inl ⟨i, s, rfl⟩
  | node h a b => exact Or.inr ⟨h, _, _, _, _, _, mk_node h a b ho⟩

end TimeTree

end PhyloLean
