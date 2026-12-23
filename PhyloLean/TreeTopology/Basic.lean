import PhyloLean.Cites
import PhyloLean.TimeTree.Ranked
import Mathlib.Tactic.DeriveCountable

/-!
# Rooted topologies and the Robinson–Foulds distance

A rooted topology is what is left of a rooted binary tree when its heights or ranks are forgotten
and its children are unordered: its set of clusters, the tip sets of its subtrees. Oriented
topologies (`Shape ι`, a leaf or a node with a left and a right child) represent them, and a rooted
topology (`TreeTopology ι`) is a set of clusters of a well-formed shape. Time-trees and ranked trees
have topologies (`TimeTree.topology`, `RankedTree.topology`), with the same clusters.

The Robinson–Foulds distance between two topologies is the number of clusters found in one and
not the other. It is a metric on topologies, and between two topologies on the same `n ≥ 2` tips
it is at most `2 (n - 2)`: the tips and the whole tree are clusters of both, so only the `n - 2`
other interior clusters of each can differ.

| Object | Meaning |
|---|---|
| `Shape ι` | oriented rooted binary trees with tips in `ι`, without heights or ranks |
| `Shape.WellFormed s` | at every node the two children have disjoint tips |
| `TreeTopology ι` | rooted topologies: the cluster sets of well-formed shapes |
| `TimeTree.topology t`, `RankedTree.topology t` | the topology of a time-tree, of a ranked tree |
| `rf T T'` | the Robinson–Foulds distance, `#(clusters T ∆ clusters T')` |

| Theorem | Statement |
|---|---|
| `Shape.clusters_laminar`, `Shape.card_clusters` | the clusters of a well-formed shape with `n` leaves are nested or disjoint, and there are `2n - 1` of them |
| `TreeTopology.ext` | a topology is its set of clusters |
| `TimeTree.clusters_topology`, `RankedTree.clusters_topology` | the topology of a time-tree or ranked tree has its clusters |
| `rf_self`, `rf_comm`, `rf_eq_zero_iff`, `rf_triangle` | **the Robinson–Foulds distance is a metric** |
| `rf_le` | **two topologies on the same `n` tips are at Robinson–Foulds distance at most `2 (n - 2)`** |
-/

open Finset

namespace PhyloLean

/-- An oriented rooted binary tree with tips in `ι`, without heights or ranks. -/
inductive Shape (ι : Type*)
  | leaf (i : ι)
  | node (l r : Shape ι)
  deriving Countable

namespace Shape

variable {ι : Type*} [DecidableEq ι]

set_option linter.unusedSectionVars false

/-- The tips of a shape. -/
def tips : Shape ι → Finset ι
  | leaf i => {i}
  | node l r => tips l ∪ tips r

/-- A tip of the shape: the leftmost. -/
def someTip : Shape ι → ι
  | leaf i => i
  | node l _ => someTip l

theorem someTip_mem : ∀ σ : Shape ι, someTip σ ∈ tips σ
  | leaf _ => Finset.mem_singleton_self _
  | node l _ => Finset.mem_union_left _ (someTip_mem l)

/-- The number of leaves. -/
def leafCount : Shape ι → ℕ
  | leaf _ => 1
  | node l r => leafCount l + leafCount r

/-- A shape has at least one leaf. -/
theorem leafCount_pos : ∀ s : Shape ι, 0 < leafCount s
  | leaf _ => Nat.one_pos
  | node l _ => Nat.add_pos_left (leafCount_pos l) _

/-- The tip sets of all subtrees: the single tips, the interior vertices and the whole tree. -/
def clusters : Shape ι → Finset (Finset ι)
  | leaf i => {{i}}
  | node l r => insert (tips l ∪ tips r) (clusters l ∪ clusters r)

/-- At every node the two children have disjoint sets of tips. -/
def WellFormed : Shape ι → Prop
  | leaf _ => True
  | node l r => Disjoint (tips l) (tips r) ∧ WellFormed l ∧ WellFormed r

/-- The number of nodes on the longest path from the root down to a leaf. -/
def depth : Shape ι → ℕ
  | leaf _ => 0
  | node l r => max (depth l) (depth r) + 1

/-- A shape as a time-tree: tips sampled at `0`, each node at its depth. -/
def toTimeTree : Shape ι → OrientedTimeTree ι
  | leaf i => .leaf i 0
  | node l r => .node (max (depth l) (depth r) + 1 : ℕ) (toTimeTree l) (toTimeTree r)

theorem height_toTimeTree : ∀ s : Shape ι, (toTimeTree s).height = depth s
  | leaf _ => rfl
  | node _ _ => rfl

theorem tips_toTimeTree : ∀ s : Shape ι, (toTimeTree s).tips = tips s
  | leaf _ => rfl
  | node l r => by
    simp only [toTimeTree, OrientedTimeTree.tips_node, tips_toTimeTree l, tips_toTimeTree r, tips]

theorem leafCount_toTimeTree : ∀ s : Shape ι, (toTimeTree s).leafCount = leafCount s
  | leaf _ => rfl
  | node l r => by
    simp only [toTimeTree, OrientedTimeTree.leafCount, leafCount_toTimeTree l,
      leafCount_toTimeTree r, leafCount]

theorem clusters_toTimeTree : ∀ s : Shape ι, (toTimeTree s).clusters = clusters s
  | leaf _ => rfl
  | node l r => by
    simp only [toTimeTree, OrientedTimeTree.clusters, tips_toTimeTree, clusters_toTimeTree l,
      clusters_toTimeTree r, clusters]

theorem wellFormed_toTimeTree : ∀ {s : Shape ι}, WellFormed s → (toTimeTree s).WellFormed
  | leaf _, _ => trivial
  | node l r, ⟨hd, hl, hr⟩ => by
    refine ⟨by rwa [tips_toTimeTree, tips_toTimeTree], ?_, ?_, wellFormed_toTimeTree hl,
      wellFormed_toTimeTree hr⟩
    · rw [height_toTimeTree]
      exact_mod_cast Nat.lt_succ_of_le (le_max_left _ _)
    · rw [height_toTimeTree]
      exact_mod_cast Nat.lt_succ_of_le (le_max_right _ _)

theorem tips_mem_clusters (s : Shape ι) : tips s ∈ clusters s := by
  rw [← tips_toTimeTree, ← clusters_toTimeTree]
  exact OrientedTimeTree.tips_mem_clusters _

theorem singleton_mem_clusters {s : Shape ι} {i : ι} (hi : i ∈ tips s) : {i} ∈ clusters s := by
  rw [← clusters_toTimeTree]
  exact OrientedTimeTree.singleton_mem_clusters (by rwa [tips_toTimeTree])

theorem subset_tips_of_mem_clusters {s : Shape ι} {B : Finset ι} (hB : B ∈ clusters s) :
    B ⊆ tips s := by
  rw [← tips_toTimeTree]
  exact OrientedTimeTree.subset_tips_of_mem_clusters (by rwa [clusters_toTimeTree])

/-- Two clusters of a well-formed shape are nested or disjoint. -/
theorem clusters_laminar {s : Shape ι} (hs : WellFormed s) {B B' : Finset ι}
    (hB : B ∈ clusters s) (hB' : B' ∈ clusters s) : B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B' := by
  rw [← clusters_toTimeTree] at hB hB'
  exact OrientedTimeTree.clusters_laminar (wellFormed_toTimeTree hs) hB hB'

/-- A well-formed shape has as many tips as leaves. -/
theorem card_tips {s : Shape ι} (hs : WellFormed s) : (tips s).card = leafCount s := by
  rw [← tips_toTimeTree, ← leafCount_toTimeTree]
  exact OrientedTimeTree.card_tips (wellFormed_toTimeTree hs)

/-- A well-formed shape with `n` leaves has `2n - 1` clusters. -/
theorem card_clusters {s : Shape ι} (hs : WellFormed s) :
    (clusters s).card = 2 * leafCount s - 1 := by
  rw [← clusters_toTimeTree, ← leafCount_toTimeTree]
  exact OrientedTimeTree.card_clusters (wellFormed_toTimeTree hs)

end Shape

/-! ### Forgetting heights and ranks -/

namespace OrientedTimeTree

variable {ι : Type*} [DecidableEq ι]

/-- The shape of an oriented time-tree. -/
def shape : OrientedTimeTree ι → Shape ι
  | leaf i _ => .leaf i
  | node _ l r => .node (shape l) (shape r)

theorem tips_shape : ∀ t : OrientedTimeTree ι, (shape t).tips = tips t
  | leaf _ _ => rfl
  | node _ l r => by simp only [shape, Shape.tips, tips_shape l, tips_shape r, tips]

theorem clusters_shape : ∀ t : OrientedTimeTree ι, (shape t).clusters = clusters t
  | leaf _ _ => rfl
  | node _ l r => by
    simp only [shape, Shape.clusters, tips_shape, clusters_shape l, clusters_shape r, clusters]

theorem wellFormed_shape : ∀ {t : OrientedTimeTree ι}, WellFormed t → (shape t).WellFormed
  | leaf _ _, _ => trivial
  | node _ l r, ⟨hd, _, _, hl, hr⟩ =>
    ⟨by rwa [tips_shape, tips_shape], wellFormed_shape hl, wellFormed_shape hr⟩

end OrientedTimeTree

namespace OrientedRankedTree

variable {ι : Type*} [DecidableEq ι]

/-- The shape of an oriented ranked tree. -/
def shape : OrientedRankedTree ι → Shape ι
  | leaf i => .leaf i
  | node _ l r => .node (shape l) (shape r)

theorem tips_shape : ∀ t : OrientedRankedTree ι, (shape t).tips = tips t
  | leaf _ => rfl
  | node _ l r => by simp only [shape, Shape.tips, tips_shape l, tips_shape r, tips]

theorem clusters_shape : ∀ t : OrientedRankedTree ι, (shape t).clusters = clusters t
  | leaf _ => rfl
  | node _ l r => by
    simp only [shape, Shape.clusters, tips_shape, clusters_shape l, clusters_shape r, clusters]

theorem wellFormed_shape : ∀ {t : OrientedRankedTree ι}, WellFormed t → (shape t).WellFormed
  | leaf _, _ => trivial
  | node _ l r, ⟨hd, _, _, _, hl, hr⟩ =>
    ⟨by rwa [tips_shape, tips_shape], wellFormed_shape hl, wellFormed_shape hr⟩

end OrientedRankedTree

/-! ### Rooted topologies -/

variable {ι : Type*} [DecidableEq ι]

/-- A rooted topology with tips in `ι`: the set of clusters of a well-formed shape. -/
def TreeTopology (ι : Type*) [DecidableEq ι] : Type _ :=
  {F : Finset (Finset ι) // ∃ s : Shape ι, s.WellFormed ∧ s.clusters = F}

namespace TreeTopology

/-- The clusters of a topology. -/
def clusters (T : TreeTopology ι) : Finset (Finset ι) := T.1

/-- The topology of a well-formed shape. -/
def ofShape (s : Shape ι) (hs : s.WellFormed) : TreeTopology ι := ⟨s.clusters, s, hs, rfl⟩

@[simp] theorem clusters_ofShape (s : Shape ι) (hs : s.WellFormed) :
    (ofShape s hs).clusters = s.clusters := rfl

/-- **A topology is its set of clusters.** -/
@[ext] theorem ext {T T' : TreeTopology ι} (h : T.clusters = T'.clusters) : T = T' :=
  Subtype.ext h

theorem exists_shape (T : TreeTopology ι) : ∃ (s : Shape ι) (hs : s.WellFormed), T = ofShape s hs :=
  let ⟨s, hs, e⟩ := T.2
  ⟨s, hs, Subtype.ext e.symm⟩

/-- The tips of a topology: the largest cluster. -/
noncomputable def tips (T : TreeTopology ι) : Finset ι := T.clusters.sup id

theorem tips_ofShape (s : Shape ι) (hs : s.WellFormed) : (ofShape s hs).tips = s.tips :=
  le_antisymm (Finset.sup_le fun _ hB => Shape.subset_tips_of_mem_clusters hB)
    (Finset.le_sup (f := id) (Shape.tips_mem_clusters s))

theorem tips_mem_clusters (T : TreeTopology ι) : T.tips ∈ T.clusters := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  rw [tips_ofShape]
  exact Shape.tips_mem_clusters s

theorem singleton_mem_clusters (T : TreeTopology ι) {i : ι} (hi : i ∈ T.tips) :
    {i} ∈ T.clusters := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  rw [tips_ofShape] at hi
  exact Shape.singleton_mem_clusters hi

/-- Two clusters are nested or disjoint. -/
theorem clusters_laminar (T : TreeTopology ι) {B B' : Finset ι} (hB : B ∈ T.clusters)
    (hB' : B' ∈ T.clusters) : B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B' := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  exact Shape.clusters_laminar hs hB hB'

/-- A topology on `n` tips has `2n - 1` clusters. -/
theorem card_clusters (T : TreeTopology ι) : T.clusters.card = 2 * T.tips.card - 1 := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  rw [tips_ofShape, Shape.card_tips hs]
  exact Shape.card_clusters hs

end TreeTopology

/-- The topology of a time-tree. -/
def TimeTree.topology (t : TimeTree ι) : TreeTopology ι :=
  ⟨t.clusters, by
    obtain ⟨o, ho, rfl⟩ := TimeTree.exists_rep t
    exact ⟨o.shape, OrientedTimeTree.wellFormed_shape ho, OrientedTimeTree.clusters_shape o⟩⟩

/-- The topology of a time-tree has its clusters. -/
@[simp] theorem TimeTree.clusters_topology (t : TimeTree ι) :
    t.topology.clusters = t.clusters := rfl

/-- The topology of a ranked tree. -/
def RankedTree.topology (t : RankedTree ι) : TreeTopology ι :=
  ⟨t.clusters, by
    obtain ⟨o, ho, rfl⟩ := RankedTree.exists_rep t
    exact ⟨o.shape, OrientedRankedTree.wellFormed_shape ho.1, OrientedRankedTree.clusters_shape o⟩⟩

/-- The topology of a ranked tree has its clusters. -/
@[simp] theorem RankedTree.clusters_topology (t : RankedTree ι) :
    t.topology.clusters = t.clusters := rfl

/-! ### The Robinson–Foulds distance -/

/-- The Robinson–Foulds distance: the number of clusters of one topology that are not clusters
of the other. -/
def rf (T T' : TreeTopology ι) : ℕ := (symmDiff T.clusters T'.clusters).card

theorem rf_self (T : TreeTopology ι) : rf T T = 0 := by simp [rf]

theorem rf_comm (T T' : TreeTopology ι) : rf T T' = rf T' T := by rw [rf, rf, symmDiff_comm]

theorem rf_eq_zero_iff {T T' : TreeTopology ι} : rf T T' = 0 ↔ T = T' := by
  rw [rf, Finset.card_eq_zero, ← Finset.bot_eq_empty, symmDiff_eq_bot, TreeTopology.ext_iff]

@[cites robinson1981
  "the Robinson–Foulds distance is a metric"
  "rooted (cluster) version"
  with PhyloLean.rf_self PhyloLean.rf_comm PhyloLean.rf_eq_zero_iff]
theorem rf_triangle (T T' T'' : TreeTopology ι) : rf T T'' ≤ rf T T' + rf T' T'' :=
  (Finset.card_le_card (symmDiff_triangle _ _ _)).trans (Finset.card_union_le _ _)

/-- The clusters every topology on the tips `S` has: the single tips and `S` itself. -/
def trivialClusters (S : Finset ι) : Finset (Finset ι) := insert S (S.image singleton)

theorem trivialClusters_subset (T : TreeTopology ι) : trivialClusters T.tips ⊆ T.clusters := by
  intro B hB
  rw [trivialClusters, Finset.mem_insert, Finset.mem_image] at hB
  rcases hB with rfl | ⟨i, hi, rfl⟩
  · exact T.tips_mem_clusters
  · exact T.singleton_mem_clusters hi

theorem card_trivialClusters {S : Finset ι} (hS : 2 ≤ S.card) :
    (trivialClusters S).card = S.card + 1 := by
  rw [trivialClusters, Finset.card_insert_of_notMem, Finset.card_image_of_injective _
    Finset.singleton_injective]
  rw [Finset.mem_image]
  rintro ⟨i, -, hi⟩
  have := congrArg Finset.card hi
  rw [Finset.card_singleton] at this
  omega

/-- The clusters of `T` not in `T'` number at most `n - 2`. -/
theorem card_sdiff_le {T T' : TreeTopology ι} (h : T.tips = T'.tips) (hn : 2 ≤ T.tips.card) :
    (T.clusters \ T'.clusters).card ≤ T.tips.card - 2 := by
  have hsub : T.clusters \ T'.clusters ⊆ T.clusters \ trivialClusters T.tips :=
    Finset.sdiff_subset_sdiff le_rfl (h ▸ trivialClusters_subset T')
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_sdiff_of_subset (trivialClusters_subset T), T.card_clusters,
    card_trivialClusters hn]
  omega

/-- **Two topologies on the same `n` tips are at Robinson–Foulds distance at most `2 (n - 2)`.** -/
theorem rf_le {T T' : TreeTopology ι} (h : T.tips = T'.tips) :
    rf T T' ≤ 2 * (T.tips.card - 2) := by
  by_cases hn : 2 ≤ T.tips.card
  · have h' : 2 ≤ T'.tips.card := h ▸ hn
    rw [rf, symmDiff_def]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := card_sdiff_le h hn
    have h2 := card_sdiff_le h.symm h'
    rw [← h] at h2
    exact (Nat.add_le_add h1 h2).trans (by omega)
  · have one : ∀ U : TreeTopology ι, U.tips.card < 2 → U.clusters = {U.tips} := fun U hU => by
      have hc : U.clusters.card ≤ 1 := by rw [U.card_clusters]; omega
      obtain ⟨B, hB⟩ := Finset.card_le_one_iff_subset_singleton.1 hc
      have ht := U.tips_mem_clusters
      have htB : U.tips = B := Finset.mem_singleton.1 (hB ht)
      rcases Finset.subset_singleton_iff.1 hB with e | e
      · rw [e] at ht
        exact absurd ht (Finset.notMem_empty _)
      · rw [e, htB]
    have e : T = T' := TreeTopology.ext (by
      rw [one T (by omega), one T' (by rw [← h]; omega), h])
    rw [e, rf_self]
    exact Nat.zero_le _

end PhyloLean
