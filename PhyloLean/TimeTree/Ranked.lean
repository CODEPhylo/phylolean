import PhyloLean.TimeTree.Basic
import PhyloLean.TimeTree.OrientedCount

/-!
# Ranked trees

A ranked tree is a rooted binary tree on labelled leaves whose `n - 1` interior vertices are
totally ordered compatibly with ancestry, with no order on the two children of a vertex. It is
what is left of a time-tree with distinct node heights when the heights are forgotten and only
their order is kept.

`RankedTree ι` is the type of ranked oriented trees (`OrientedRankedTree` with `IsRanked`, see
`OrientedRanked.lean`) up to swapping the children at any vertices. The ranks of a ranked tree
with `n` leaves are `0, ..., n - 2`, rank `0` being the first coalescence.

| Object | Meaning |
|---|---|
| `RankedTree ι` | ranked trees with tips in `ι`, children unordered |
| `RankedTree.mk o ho` | the ranked tree of a ranked oriented tree `o` |
| `tips t`, `leafCount t`, `clusters t` | as for oriented trees |
| `ranks t`, `rankedClusters t` | the ranks of the interior vertices; their tip sets with their ranks |
| `TimeTree.nodeHeights t`, `TimeTree.DistinctHeights t` | the heights of the interior nodes of a time-tree; they are pairwise distinct |
| `TimeTree.toRanked t h` | the ranked tree of a time-tree `t` with distinct heights |

| Theorem | Statement |
|---|---|
| `ext_rankedClusters` | a ranked tree is determined by its tips and its interior vertices with their ranks |
| `ranks_eq` | the ranks are `0, ..., leafCount t - 2` |
| `rank_lt_of_ssubset` | a vertex has a smaller rank than its ancestors |
| `exists_merge` | every interior vertex merges two blocks, each a tip or a vertex of smaller rank |
| `TimeTree.tips_toRanked`, `clusters_toRanked` | the ranked tree of a time-tree has the same tips and clusters |
| `card_tips_univ` | there are `n! (n - 1)! / 2 ^ (n - 1)` ranked trees on `n` labelled leaves |
-/

open Finset

namespace PhyloLean

variable {ι : Type*} [DecidableEq ι]

/-- Ranked oriented trees up to swapping children. -/
def OrientedRankedTree.rankedSetoid (ι : Type*) [DecidableEq ι] :
    Setoid {t : OrientedRankedTree ι // t.IsRanked} :=
  ⟨fun a b => OrientedRankedTree.Iso a.1 b.1,
    ⟨fun a => OrientedRankedTree.Iso.refl a.1, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩

/-- A ranked tree with tips in `ι`: a rooted binary tree whose interior vertices carry the ranks
`0, ..., n - 2`, each vertex ranked above its descendants, the two children of a vertex unordered
and with disjoint sets of tips. -/
def RankedTree (ι : Type*) [DecidableEq ι] : Type _ :=
  Quotient (OrientedRankedTree.rankedSetoid ι)

namespace RankedTree

open OrientedRankedTree (Iso)

/-- The ranked tree of a ranked oriented tree. -/
def mk (o : OrientedRankedTree ι) (ho : o.IsRanked) : RankedTree ι :=
  Quotient.mk (OrientedRankedTree.rankedSetoid ι) ⟨o, ho⟩

/-- Two oriented trees give the same ranked tree exactly when they differ by swaps of children. -/
theorem mk_eq_mk {o o' : OrientedRankedTree ι} {ho : o.IsRanked} {ho' : o'.IsRanked} :
    mk o ho = mk o' ho' ↔ Iso o o' :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Every ranked tree comes from an oriented tree. -/
theorem exists_rep (t : RankedTree ι) :
    ∃ (o : OrientedRankedTree ι) (ho : o.IsRanked), t = mk o ho :=
  Quotient.inductionOn t fun ⟨o, ho⟩ => ⟨o, ho, rfl⟩

/-- The tips of a ranked tree. -/
def tips : RankedTree ι → Finset ι :=
  Quotient.lift (fun a => a.1.tips) fun _ _ (h : Iso _ _) => h.tips_eq.symm

/-- The number of leaves. -/
def leafCount : RankedTree ι → ℕ :=
  Quotient.lift (fun a => a.1.leafCount) fun _ _ (h : Iso _ _) => h.leafCount_eq.symm

/-- The tip sets of all subtrees: the single tips, the interior vertices and the whole tree. -/
def clusters : RankedTree ι → Finset (Finset ι) :=
  Quotient.lift (fun a => a.1.clusters) fun _ _ (h : Iso _ _) => h.clusters_eq.symm

/-- The ranks of the interior vertices. -/
def ranks : RankedTree ι → Finset ℕ :=
  Quotient.lift (fun a => a.1.ranks) fun _ _ (h : Iso _ _) => h.ranks_eq.symm

/-- The tip set of every interior vertex, with its rank. -/
def rankedClusters : RankedTree ι → Finset (Finset ι × ℕ) :=
  Quotient.lift (fun a => a.1.rankedClusters) fun _ _ (h : Iso _ _) => h.rankedClusters_eq.symm

@[simp] theorem tips_mk (o : OrientedRankedTree ι) (ho : o.IsRanked) :
    tips (mk o ho) = o.tips := rfl

@[simp] theorem leafCount_mk (o : OrientedRankedTree ι) (ho : o.IsRanked) :
    leafCount (mk o ho) = o.leafCount := rfl

@[simp] theorem clusters_mk (o : OrientedRankedTree ι) (ho : o.IsRanked) :
    clusters (mk o ho) = o.clusters := rfl

@[simp] theorem ranks_mk (o : OrientedRankedTree ι) (ho : o.IsRanked) :
    ranks (mk o ho) = o.ranks := rfl

@[simp] theorem rankedClusters_mk (o : OrientedRankedTree ι) (ho : o.IsRanked) :
    rankedClusters (mk o ho) = o.rankedClusters := rfl

theorem tips_nonempty (t : RankedTree ι) : (tips t).Nonempty := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact o.tips_nonempty

theorem leafCount_pos (t : RankedTree ι) : 0 < leafCount t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact o.leafCount_pos

/-- A ranked tree has as many tips as leaves. -/
theorem card_tips (t : RankedTree ι) : (tips t).card = leafCount t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedRankedTree.card_tips ho.1

/-- Two clusters of a ranked tree are nested or disjoint. -/
theorem clusters_laminar (t : RankedTree ι) {B B' : Finset ι} (hB : B ∈ clusters t)
    (hB' : B' ∈ clusters t) : B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B' := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedRankedTree.clusters_laminar ho.1 hB hB'

/-- A ranked tree with `n` leaves has `2n - 1` clusters. -/
theorem card_clusters (t : RankedTree ι) : (clusters t).card = 2 * leafCount t - 1 := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedRankedTree.card_clusters ho.1

/-- The ranks of a ranked tree with `n` leaves are `0, ..., n - 2`. -/
theorem ranks_eq (t : RankedTree ι) : ranks t = Finset.range (leafCount t - 1) := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact ho.2

/-- A vertex has a smaller rank than its ancestors. -/
theorem rank_lt_of_ssubset (t : RankedTree ι) {B B' : Finset ι} {k k' : ℕ}
    (hB : (B, k) ∈ rankedClusters t) (hB' : (B', k') ∈ rankedClusters t) (hss : B ⊂ B') :
    k < k' := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedRankedTree.rank_lt_of_ssubset ho.1 hB hB' hss

/-- **Each interior vertex is a merge.** The tip set of the vertex of rank `k` is the disjoint
union of two blocks, each a single tip or the tip set of a vertex of smaller rank. -/
theorem exists_merge (t : RankedTree ι) {B : Finset ι} {k : ℕ} (hB : (B, k) ∈ rankedClusters t) :
    ∃ B₁ B₂, B = B₁ ∪ B₂ ∧ Disjoint B₁ B₂ ∧
      ((∃ i, B₁ = {i}) ∨ ∃ j < k, (B₁, j) ∈ rankedClusters t) ∧
      ((∃ i, B₂ = {i}) ∨ ∃ j < k, (B₂, j) ∈ rankedClusters t) := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedRankedTree.exists_merge ho.1 hB

/-- **A ranked tree is its set of ranked interior vertices.** Two ranked trees with the same tips
and the same interior vertices with the same ranks are equal. -/
theorem ext_rankedClusters {t t' : RankedTree ι} (htips : tips t = tips t')
    (h : rankedClusters t = rankedClusters t') : t = t' := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  obtain ⟨o', ho', rfl⟩ := exists_rep t'
  exact mk_eq_mk.2 (OrientedRankedTree.iso_of_rankedClusters_eq ho.1 ho'.1 htips.symm h.symm)

/-! ### The number of ranked trees -/

/-- **The number of ranked trees** on `n` labelled leaves is `n! (n - 1)! / 2 ^ (n - 1)`. -/
theorem card_tips_univ [Fintype ι] (hn : 1 ≤ Fintype.card ι) :
    Nat.card {t : RankedTree ι // t.tips = Finset.univ}
      = (Fintype.card ι).factorial * (Fintype.card ι - 1).factorial
        / 2 ^ (Fintype.card ι - 1) := by
  let f : RankedTree ι → Quotient (OrientedRankedTree.isoSetoid ι) :=
    Quotient.lift (fun a => Quotient.mk (OrientedRankedTree.isoSetoid ι) a.1)
      fun _ _ (h : Iso _ _) => Quotient.sound h
  have hf : Function.Injective f := by
    intro t t' h
    obtain ⟨o, ho, rfl⟩ := exists_rep t
    obtain ⟨o', ho', rfl⟩ := exists_rep t'
    exact mk_eq_mk.2 (OrientedRankedTree.mk_eq_mk_iff.1 h)
  have himg : f '' {t : RankedTree ι | t.tips = Finset.univ}
      = Quotient.mk (OrientedRankedTree.isoSetoid ι) ''
          {o : OrientedRankedTree ι | o.IsRanked ∧ o.tips = Finset.univ} := by
    ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨o, ho, rfl⟩ := exists_rep t
      exact ⟨o, ⟨ho, ht⟩, rfl⟩
    · rintro ⟨o, ⟨ho, ht⟩, rfl⟩
      exact ⟨mk o ho, ht, rfl⟩
  change Nat.card ↥{t : RankedTree ι | t.tips = Finset.univ} = _
  rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ hf, himg,
    OrientedRankedTree.ncard_isoClasses hn]

end RankedTree

/-! ### The ranked tree of a time-tree -/

namespace TimeTree

open OrientedTimeTree (Iso)

/-- The heights of the interior nodes. -/
noncomputable def nodeHeights : TimeTree ι → Finset ℝ :=
  Quotient.lift (fun a => a.1.nodeHeights) fun _ _ (h : Iso _ _) => h.nodeHeights_eq.symm

/-- The interior nodes have pairwise distinct heights. -/
def DistinctHeights : TimeTree ι → Prop :=
  Quotient.lift (fun a => a.1.DistinctHeights) fun _ _ (h : Iso _ _) =>
    propext ⟨h.distinctHeights, h.symm.distinctHeights⟩

@[simp] theorem nodeHeights_mk (o : OrientedTimeTree ι) (ho : o.WellFormed) :
    nodeHeights (mk o ho) = o.nodeHeights := rfl

@[simp] theorem distinctHeights_mk (o : OrientedTimeTree ι) (ho : o.WellFormed) :
    DistinctHeights (mk o ho) ↔ o.DistinctHeights := Iff.rfl

/-- The heights are distinct exactly when there are `n - 1` of them. -/
theorem distinctHeights_iff_card (t : TimeTree ι) :
    DistinctHeights t ↔ (nodeHeights t).card = leafCount t - 1 := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact o.distinctHeights_iff_card

/-- The ranked tree of a time-tree with distinct node heights: the height of every interior node
is replaced by the number of interior node heights strictly below it. The sampling times are
forgotten. -/
noncomputable def toRanked (t : TimeTree ι) (h : DistinctHeights t) : RankedTree ι :=
  RankedTree.mk (rep t).toRanked
    (OrientedTimeTree.isRanked_toRanked (rep_wellFormed t)
      (Eq.mpr (congrArg DistinctHeights (mk_rep t)) h))

/-- The ranked tree of the time-tree of an oriented tree is the ranked tree of its oriented ranked
tree. -/
theorem toRanked_mk (o : OrientedTimeTree ι) (ho : o.WellFormed) (hd : o.DistinctHeights) :
    toRanked (mk o ho) hd = RankedTree.mk o.toRanked (OrientedTimeTree.isRanked_toRanked ho hd) :=
  RankedTree.mk_eq_mk.2 (Iso.toRanked (mk_eq_mk.1 (mk_rep (mk o ho))))

/-- The ranked tree has the same tips. -/
@[simp] theorem tips_toRanked (t : TimeTree ι) (h : DistinctHeights t) :
    (toRanked t h).tips = tips t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  rw [toRanked_mk o ho h]
  exact o.tips_toRanked

/-- The ranked tree has the same number of leaves. -/
@[simp] theorem leafCount_toRanked (t : TimeTree ι) (h : DistinctHeights t) :
    (toRanked t h).leafCount = leafCount t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  rw [toRanked_mk o ho h]
  exact o.leafCount_toRanked

/-- The ranked tree has the same clusters. -/
@[simp] theorem clusters_toRanked (t : TimeTree ι) (h : DistinctHeights t) :
    (toRanked t h).clusters = clusters t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  rw [toRanked_mk o ho h]
  exact o.clusters_toRanked

end TimeTree

end PhyloLean
