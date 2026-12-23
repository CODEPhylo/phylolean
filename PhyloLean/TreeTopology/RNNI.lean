import PhyloLean.Cites
import PhyloLean.TimeTree.Ranked
import PhyloLean.TreeTopology.NNI

/-!
# Ranked nearest neighbour interchange

The ranked nearest neighbour interchange (RNNI) graph has the ranked trees on a set of tips as
vertices. A move acts on the two interior vertices of consecutive ranks `k` and `k + 1`:

* if neither is the parent of the other, a **rank swap** exchanges their ranks;
* if the vertex of rank `k + 1` is the parent of the vertex of rank `k`, an **interchange** on the
  edge between them, `((A, B)ₖ, C)ₖ₊₁ ↦ (A, (B, C)ₖ)ₖ₊₁` up to the order of children, keeps
  every rank and changes the topology by a rooted NNI.

**The RNNI graph is connected** (`rnni_connected`). The proof uses interchanges only. Ranked
caterpillars on the same tips are joined, since two neighbouring tips on the spine change places by
an interchange between two swaps of children. Every ranked tree is joined to a caterpillar: its
vertex of rank `0` is a cherry `(a, b)`. Contracting it to the tip `a` gives a ranked tree with one
tip fewer, joined to a caterpillar with `a` at the bottom by induction. Growing the cherry back
(`lift a b`) carries the moves along and turns that caterpillar into a caterpillar.

| Object | Meaning |
|---|---|
| `OrientedRankedTree.mapRanks f t` | `t` with `f` applied to every rank |
| `OrientedRankedTree.RankSwap t t'` | `t'` is `t` with the ranks `k` and `k + 1` exchanged |
| `OrientedRankedTree.Rot t t'` | `t'` is `t` with the interchange `((A, B)ₖ, C)ₖ₊₁ ↦ (A, (B, C)ₖ)ₖ₊₁` at some vertex |
| `OrientedRankedTree.Conn` | joined by swaps of children and rotations through ranked trees |
| `OrientedRankedTree.cat z l` | the ranked caterpillar with `z` at the bottom and the tips `l` up the spine |
| `OrientedRankedTree.lift a b t` | `t` with the tip `a` replaced by the cherry `(a, b)` of rank `0`, every other rank raised by one |
| `RankedTree.RNNI t t'` | `t'` is one RNNI move from `t` |

| Theorem | Statement |
|---|---|
| `RankedTree.RNNI.symm`, `RankedTree.RNNI.tips_eq` | a move can be undone by a move, and keeps the tips |
| `RankedTree.RNNI.rankedClusters` | a rank swap exchanges two ranks; an interchange keeps every rank and every vertex but the one of rank `k` |
| `RankedTree.RNNI.topology` | a rank swap keeps the topology; an interchange is a rooted NNI of the topology |
| `OrientedRankedTree.conn_cat` | any two ranked caterpillars on the same tips are joined |
| `OrientedRankedTree.conn_cat_of_isRanked` | every ranked tree is joined to every ranked caterpillar on its tips |
| `RankedTree.rnni_connected` | **any two ranked trees on the same tips are joined by RNNI moves** |
-/

open Finset

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace OrientedRankedTree

variable {ι : Type*} [DecidableEq ι]

/-! ### Relabelling ranks -/

/-- The tree with `f` applied to the rank of every interior vertex. -/
def mapRanks (f : ℕ → ℕ) : OrientedRankedTree ι → OrientedRankedTree ι
  | leaf i => leaf i
  | node k l r => node (f k) (mapRanks f l) (mapRanks f r)

theorem tips_mapRanks (f : ℕ → ℕ) : ∀ t : OrientedRankedTree ι, tips (mapRanks f t) = tips t
  | leaf _ => rfl
  | node _ l r => by rw [mapRanks, tips_node, tips_node, tips_mapRanks f l, tips_mapRanks f r]

theorem ranks_mapRanks (f : ℕ → ℕ) :
    ∀ t : OrientedRankedTree ι, ranks (mapRanks f t) = (ranks t).image f
  | leaf _ => rfl
  | node k l r => by
    rw [mapRanks, ranks, ranks, ranks_mapRanks f l, ranks_mapRanks f r, image_insert, image_union]

theorem rankedClusters_mapRanks (f : ℕ → ℕ) : ∀ t : OrientedRankedTree ι,
    rankedClusters (mapRanks f t) = (rankedClusters t).image (Prod.map id f)
  | leaf _ => rfl
  | node k l r => by
    rw [mapRanks, rankedClusters, rankedClusters, rankedClusters_mapRanks f l,
      rankedClusters_mapRanks f r, tips_mapRanks, tips_mapRanks, image_insert, image_union]
    rfl

theorem mapRanks_mapRanks (f g : ℕ → ℕ) :
    ∀ t : OrientedRankedTree ι, mapRanks f (mapRanks g t) = mapRanks (f ∘ g) t
  | leaf _ => rfl
  | node k l r => by rw [mapRanks, mapRanks, mapRanks, mapRanks_mapRanks f g l,
      mapRanks_mapRanks f g r]; rfl

theorem mapRanks_id : ∀ t : OrientedRankedTree ι, mapRanks id t = t
  | leaf _ => rfl
  | node k l r => by rw [mapRanks, mapRanks_id l, mapRanks_id r]; rfl

/-! ### Ranked rotations -/

/-- One ranked rotation `((A, B)ₖ, C)ₖ₊₁ ↦ (A, (B, C)ₖ)ₖ₊₁` at some vertex: the nearest neighbour
interchange on the edge between the vertices of ranks `k` and `k + 1`, which keeps the ranks. -/
inductive Rot : OrientedRankedTree ι → OrientedRankedTree ι → Prop
  | rotate (k : ℕ) (A B C : OrientedRankedTree ι) :
      Rot (node (k + 1) (node k A B) C) (node (k + 1) A (node k B C))
  | left (k : ℕ) {l l' : OrientedRankedTree ι} (r : OrientedRankedTree ι) :
      Rot l l' → Rot (node k l r) (node k l' r)
  | right (k : ℕ) (l : OrientedRankedTree ι) {r r' : OrientedRankedTree ι} :
      Rot r r' → Rot (node k l r) (node k l r')

theorem Rot.tips_eq {t t' : OrientedRankedTree ι} (h : Rot t t') : tips t' = tips t := by
  induction h with
  | rotate k A B C => simp only [tips_node, union_assoc]
  | left k r _ ih => rw [tips_node, tips_node, ih]
  | right k l _ ih => rw [tips_node, tips_node, ih]

theorem Rot.ranks_eq {t t' : OrientedRankedTree ι} (h : Rot t t') : ranks t' = ranks t := by
  induction h with
  | rotate k A B C =>
    ext j; simp only [ranks, mem_insert, mem_union]; tauto
  | left k r _ ih => rw [ranks, ranks, ih]
  | right k l _ ih => rw [ranks, ranks, ih]

theorem Rot.leafCount_eq {t t' : OrientedRankedTree ι} (h : Rot t t') :
    leafCount t' = leafCount t := by
  induction h with
  | rotate k A B C => simp only [leafCount]; omega
  | left k r _ ih => rw [leafCount, leafCount, ih]
  | right k l _ ih => rw [leafCount, leafCount, ih]

theorem Rot.wellFormed {t t' : OrientedRankedTree ι} (h : Rot t t') (ht : WellFormed t) :
    WellFormed t' := by
  induction h with
  | rotate k A B C =>
    obtain ⟨hd, hlk, hrk, hdr, ⟨hdAB, hAk, hBk, hdrAB, hA, hB⟩, hC⟩ := ht
    simp only [tips_node, disjoint_union_left] at hd
    simp only [ranks, mem_insert, mem_union] at hlk hdr
    have hkC : k ∉ ranks C := fun hk => disjoint_left.1 hdr (mem_insert_self _ _) hk
    have hCk : ∀ j ∈ ranks C, j < k := fun j hj => by
      have := hrk j hj
      have : j ≠ k := fun e => hkC (e ▸ hj)
      omega
    refine ⟨?_, fun j hj => hlk j (Or.inr (Or.inl hj)), ?_, ?_, hA, hd.2, hBk, hCk, ?_, hB, hC⟩
    · rw [tips_node, disjoint_union_right]; exact ⟨hdAB, hd.1⟩
    · intro j hj
      simp only [ranks, mem_insert, mem_union] at hj
      rcases hj with rfl | hj | hj
      · omega
      · exact (hBk j hj).trans (Nat.lt_succ_self k)
      · exact hrk j hj
    · rw [ranks, disjoint_insert_right, disjoint_union_right]
      refine ⟨fun hk => (Nat.lt_irrefl k) (hAk k hk), hdrAB, ?_⟩
      exact disjoint_left.2 fun j hj hjC =>
        disjoint_left.1 hdr (mem_insert_of_mem (mem_union_left _ hj)) hjC
    · exact disjoint_left.2 fun j hj hjC =>
        disjoint_left.1 hdr (mem_insert_of_mem (mem_union_right _ hj)) hjC
  | left k r h ih =>
    obtain ⟨hd, hlk, hrk, hdr, hl, hr⟩ := ht
    exact ⟨by rwa [h.tips_eq], by rwa [h.ranks_eq], hrk, by rwa [h.ranks_eq], ih hl, hr⟩
  | right k l h ih =>
    obtain ⟨hd, hlk, hrk, hdr, hl, hr⟩ := ht
    exact ⟨by rwa [h.tips_eq], hlk, by rwa [h.ranks_eq], by rwa [h.ranks_eq], hl, ih hr⟩

/-- A rotation undone keeps well-formedness too. -/
theorem Rot.wellFormed_symm {t t' : OrientedRankedTree ι} (h : Rot t t') (ht : WellFormed t') :
    WellFormed t := by
  induction h with
  | rotate k A B C =>
    obtain ⟨hd, hlk, hrk, hdr, hA, ⟨hdBC, hBk, hCk, hdrBC, hB, hC⟩⟩ := ht
    simp only [tips_node, disjoint_union_right] at hd
    simp only [ranks, mem_insert, mem_union] at hrk
    rw [ranks, disjoint_insert_right, disjoint_union_right] at hdr
    have hAk : ∀ j ∈ ranks A, j < k := fun j hj => by
      have := hlk j hj
      have : j ≠ k := fun e => hdr.1 (e ▸ hj)
      omega
    refine ⟨?_, ?_, fun j hj => hrk j (Or.inr (Or.inr hj)), ?_, ⟨hd.1, hAk, hBk, hdr.2.1, hA, hB⟩,
      hC⟩
    · rw [tips_node, disjoint_union_left]; exact ⟨hd.2, hdBC⟩
    · intro j hj
      simp only [ranks, mem_insert, mem_union] at hj
      rcases hj with rfl | hj | hj
      · omega
      · exact hlk j hj
      · exact (hBk j hj).trans (Nat.lt_succ_self k)
    · rw [ranks, disjoint_insert_left, disjoint_union_left]
      exact ⟨fun hk => Nat.lt_irrefl k (hCk k hk), hdr.2.2, hdrBC⟩
  | left k r h ih =>
    obtain ⟨hd, hlk, hrk, hdr, hl, hr⟩ := ht
    exact ⟨by rwa [← h.tips_eq], by rwa [← h.ranks_eq], hrk, by rwa [← h.ranks_eq], ih hl, hr⟩
  | right k l h ih =>
    obtain ⟨hd, hlk, hrk, hdr, hl, hr⟩ := ht
    exact ⟨by rwa [← h.tips_eq], hlk, by rwa [← h.ranks_eq], by rwa [← h.ranks_eq], hl, ih hr⟩

theorem Rot.isRanked {t t' : OrientedRankedTree ι} (h : Rot t t') (ht : IsRanked t) :
    IsRanked t' :=
  ⟨h.wellFormed ht.1, by rw [h.ranks_eq, h.leafCount_eq]; exact ht.2⟩

theorem Rot.isRanked_symm {t t' : OrientedRankedTree ι} (h : Rot t t') (ht : IsRanked t') :
    IsRanked t :=
  ⟨h.wellFormed_symm ht.1, by rw [← h.ranks_eq, ← h.leafCount_eq]; exact ht.2⟩

/-- A rotation on the edge between the ranks `k` and `k + 1` keeps every interior vertex except
the one of rank `k`. -/
theorem Rot.mem_rankedClusters {t t' : OrientedRankedTree ι} (h : Rot t t') :
    ∃ k, ∀ (B : Finset ι) (j : ℕ), j ≠ k →
      ((B, j) ∈ rankedClusters t ↔ (B, j) ∈ rankedClusters t') := by
  induction h with
  | rotate k A B C =>
    refine ⟨k, fun X j hj => ?_⟩
    simp only [rankedClusters, tips_node, mem_insert, mem_union, Prod.mk.injEq, union_assoc]
    constructor
    · rintro (h | (h | h | h) | h)
      · exact Or.inl h
      · exact absurd h.2 hj
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rintro (h | h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      · exact absurd h.2 hj
      · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr h)
  | left k r h ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m, fun X j hj => ?_⟩
    simp only [rankedClusters, h.tips_eq, mem_insert, mem_union, hm X j hj]
  | right k l h ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m, fun X j hj => ?_⟩
    simp only [rankedClusters, h.tips_eq, mem_insert, mem_union, hm X j hj]

/-- A rotation of a ranked tree is a rotation of its shape. -/
theorem Rot.shape {t t' : OrientedRankedTree ι} (h : Rot t t') : Shape.RotStep t.shape t'.shape := by
  induction h with
  | rotate k A B C => exact .rotate _ _ _
  | left k r _ ih => exact .left _ ih
  | right k l _ ih => exact .right _ ih

theorem shape_mapRanks (f : ℕ → ℕ) : ∀ t : OrientedRankedTree ι, (mapRanks f t).shape = t.shape
  | leaf _ => rfl
  | node _ l r => by rw [mapRanks, shape, shape, shape_mapRanks f l, shape_mapRanks f r]

theorem Iso.shape_clusters {t t' : OrientedRankedTree ι} (h : Iso t t') :
    t'.shape.clusters = t.shape.clusters := by
  rw [clusters_shape, clusters_shape, h.clusters_eq]

/-! ### Moves between ranked trees, and the trees they join -/

/-- One move between ranked trees: a swap of children, or a rotation either way. -/
def Move (a b : OrientedRankedTree ι) : Prop :=
  IsRanked a ∧ IsRanked b ∧ (Iso a b ∨ Rot a b ∨ Rot b a)

/-- Joined by moves. -/
def Conn : OrientedRankedTree ι → OrientedRankedTree ι → Prop := Relation.EqvGen Move

theorem Move.tips_eq {a b : OrientedRankedTree ι} (h : Move a b) : tips a = tips b := by
  rcases h.2.2 with h | h | h
  · exact h.tips_eq.symm
  · exact h.tips_eq.symm
  · exact h.tips_eq

theorem Move.ranks_eq {a b : OrientedRankedTree ι} (h : Move a b) : ranks a = ranks b := by
  rcases h.2.2 with h | h | h
  · exact h.ranks_eq.symm
  · exact h.ranks_eq.symm
  · exact h.ranks_eq

theorem Move.leafCount_eq {a b : OrientedRankedTree ι} (h : Move a b) :
    leafCount a = leafCount b := by
  rcases h.2.2 with h | h | h
  · exact h.leafCount_eq.symm
  · exact h.leafCount_eq.symm
  · exact h.leafCount_eq

/-- What joined trees share. -/
theorem Conn.invariants {a b : OrientedRankedTree ι} (h : Conn a b) :
    tips a = tips b ∧ ranks a = ranks b ∧ leafCount a = leafCount b ∧
      (IsRanked a ↔ IsRanked b) := by
  induction h with
  | rel x y h => exact ⟨h.tips_eq, h.ranks_eq, h.leafCount_eq, iff_of_true h.1 h.2.1⟩
  | refl => exact ⟨rfl, rfl, rfl, Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.1.symm, ih.2.2.2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, ih₁.2.1.trans ih₂.2.1, ih₁.2.2.1.trans ih₂.2.2.1,
      ih₁.2.2.2.trans ih₂.2.2.2⟩

theorem conn_iso {a b : OrientedRankedTree ι} (ha : IsRanked a) (h : Iso a b) : Conn a b :=
  .rel _ _ ⟨ha, h.isRanked ha, Or.inl h⟩

theorem conn_rot {a b : OrientedRankedTree ι} (ha : IsRanked a) (h : Rot a b) : Conn a b :=
  .rel _ _ ⟨ha, h.isRanked ha, Or.inr (Or.inl h)⟩

theorem Conn.trans' {a b c : OrientedRankedTree ι} (h₁ : Conn a b) (h₂ : Conn b c) : Conn a c :=
  .trans _ _ _ h₁ h₂

theorem Conn.symm' {a b : OrientedRankedTree ι} (h : Conn a b) : Conn b a := .symm _ _ h

/-- A well-formed node is ranked when its children are replaced by trees with the same tips,
ranks and number of leaves, if those are well formed. -/
theorem isRanked_node_congr {k : ℕ} {a b c : OrientedRankedTree ι} (h : IsRanked (node k a c))
    (hb : WellFormed b) (ht : tips a = tips b) (hr : ranks a = ranks b)
    (hn : leafCount a = leafCount b) : IsRanked (node k b c) := by
  obtain ⟨⟨hd, hlk, hrk, hdr, -, hc⟩, hR⟩ := h
  refine ⟨⟨by rwa [← ht], by rwa [← hr], hrk, by rwa [← hr], hb, hc⟩, ?_⟩
  rw [ranks, leafCount, ← hr, ← hn]
  exact hR

/-- Moves inside the left child of a node whose right child is a tip. -/
theorem Conn.node_left {a b : OrientedRankedTree ι} (h : Conn a b) (k : ℕ) (x : ι) :
    IsRanked a → IsRanked (node k a (leaf x)) → Conn (node k a (leaf x)) (node k b (leaf x)) := by
  induction h with
  | rel a b h =>
    intro _ hn
    have hn' := isRanked_node_congr hn h.2.1.1 h.tips_eq h.ranks_eq h.leafCount_eq
    refine .rel _ _ ⟨hn, hn', ?_⟩
    rcases h.2.2 with h | h | h
    · exact Or.inl (.node k h (.leaf x))
    · exact Or.inr (Or.inl (.left k _ h))
    · exact Or.inr (Or.inr (.left k _ h))
  | refl => intro _ _; exact .refl _
  | symm a b hab ih =>
    intro hb hn
    obtain ⟨ht, hr, hc, hR⟩ := Conn.invariants hab
    have ha := hR.2 hb
    exact (ih ha (isRanked_node_congr hn ha.1 ht.symm hr.symm hc.symm)).symm'
  | trans a b c hab hbc ih₁ ih₂ =>
    intro ha hn
    obtain ⟨ht, hr, hc, hR⟩ := Conn.invariants hab
    have hb := hR.1 ha
    exact (ih₁ ha hn).trans' (ih₂ hb (isRanked_node_congr hn hb.1 ht hr hc))

/-! ### Ranked caterpillars -/

/-- The ranked caterpillar with the tip `z` at the bottom and the tips `l` up the spine, the head of
`l` at the root: each vertex joins the next tip to the vertex below it. -/
def cat (z : ι) : List ι → OrientedRankedTree ι
  | [] => leaf z
  | x :: l => node l.length (cat z l) (leaf x)

theorem mem_tips_cat (z : ι) (i : ι) : ∀ l : List ι, i ∈ tips (cat z l) ↔ i ∈ z :: l
  | [] => by simp [cat]
  | x :: l => by
    rw [cat, tips_node, mem_union, mem_tips_cat z i l]
    simp only [List.mem_cons, tips_leaf, mem_singleton]
    tauto

theorem leafCount_cat (z : ι) : ∀ l : List ι, leafCount (cat z l) = l.length + 1
  | [] => rfl
  | x :: l => by rw [cat, leafCount, leafCount_cat z l]; rfl

theorem ranks_cat (z : ι) : ∀ l : List ι, ranks (cat z l) = range l.length
  | [] => rfl
  | x :: l => by
    rw [cat, ranks, ranks_cat z l, List.length_cons, range_add_one]
    simp [ranks]

theorem isRanked_cat (z : ι) : ∀ {l : List ι}, (z :: l).Nodup → IsRanked (cat z l)
  | [], _ => ⟨trivial, rfl⟩
  | x :: l, h => by
    have hz : (z :: l).Nodup := h.sublist (List.Sublist.cons_cons z (List.sublist_cons_self x l))
    have hx : x ∉ z :: l := by
      have := (List.nodup_cons.1 (List.Perm.nodup_iff (List.Perm.swap x z l) |>.1 h)).1
      exact this
    refine ⟨⟨?_, ?_, fun j hj => absurd hj (notMem_empty j), disjoint_empty_right _,
      (isRanked_cat z hz).1, trivial⟩, ?_⟩
    · rw [tips_leaf, disjoint_singleton_right, mem_tips_cat]; exact hx
    · intro j hj; rw [ranks_cat] at hj; exact mem_range.1 hj
    · simp [ranks_cat, leafCount_cat, range_add_one]

/-- Two neighbouring tips at the top of a caterpillar change places by a rotation, a swap of
children and a rotation back. -/
theorem conn_cat_swap (z x y : ι) (l : List ι) (h : (z :: y :: x :: l).Nodup) :
    Conn (cat z (y :: x :: l)) (cat z (x :: y :: l)) := by
  have h₁ := isRanked_cat z h
  have h₂ : IsRanked (cat z (x :: y :: l)) :=
    isRanked_cat z ((List.Perm.swap x y l).cons z |>.nodup_iff.1 h)
  have r₁ : Rot (cat z (y :: x :: l)) (node (l.length + 1) (cat z l) (node l.length (leaf x) (leaf y))) :=
    Rot.rotate l.length (cat z l) (leaf x) (leaf y)
  have r₂ : Rot (cat z (x :: y :: l)) (node (l.length + 1) (cat z l) (node l.length (leaf y) (leaf x))) :=
    Rot.rotate l.length (cat z l) (leaf y) (leaf x)
  have i₁ : Iso (node (l.length + 1) (cat z l) (node l.length (leaf x) (leaf y)))
      (node (l.length + 1) (cat z l) (node l.length (leaf y) (leaf x))) :=
    .node _ (Iso.refl _) (.swap _ (.leaf _) (.leaf _))
  exact (conn_rot h₁ r₁).trans' ((conn_iso (r₁.isRanked h₁) i₁).trans' (conn_rot h₂ r₂).symm')

/-- Caterpillars whose spines are permutations of each other are joined. -/
theorem conn_cat_perm (z : ι) {l l' : List ι} (hp : l.Perm l') (h : (z :: l).Nodup) :
    Conn (cat z l) (cat z l') := by
  induction hp with
  | nil => exact .refl _
  | cons x hp ih =>
    rename_i l₁ l₂
    have hz : (z :: l₁).Nodup := h.sublist (List.Sublist.cons_cons z (List.sublist_cons_self x l₁))
    have := Conn.node_left (ih hz) l₁.length x (isRanked_cat z hz) (isRanked_cat z h)
    show Conn (node l₁.length (cat z l₁) (leaf x)) (node l₂.length (cat z l₂) (leaf x))
    rw [← hp.length_eq]
    exact this
  | swap x y l => exact conn_cat_swap z x y l h
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ h).trans' (ih₂ ((h₁.cons z).nodup_iff.1 h))

/-- The tip at the bottom of a caterpillar and the one just above it change places by a swap of
children. -/
theorem conn_cat_bottom (z x : ι) : ∀ (l : List ι), (z :: x :: l).Nodup →
    Conn (cat z (l ++ [x])) (cat x (l ++ [z]))
  | [], h => conn_iso (isRanked_cat z (by simpa using h)) (.swap 0 (.leaf z) (.leaf x))
  | y :: l, h => by
    have h' : (z :: x :: l).Nodup :=
      h.sublist (.cons_cons z (.cons_cons x (List.sublist_cons_self y l)))
    have hp : (z :: (y :: l ++ [x])).Nodup :=
      ((List.perm_append_singleton x (y :: l)).cons z).nodup_iff.2 h
    have hr : (z :: (l ++ [x])).Nodup :=
      hp.sublist (List.Sublist.cons_cons z (List.sublist_cons_self y _))
    have := Conn.node_left (conn_cat_bottom z x l h') (l ++ [x]).length y (isRanked_cat z hr)
      (isRanked_cat z hp)
    simp only [List.length_append, List.length_singleton] at this
    simpa [cat] using this

/-- **Any two ranked caterpillars on the same tips are joined.** -/
theorem conn_cat {z z' : ι} {l l' : List ι} (h : (z :: l).Nodup) (h' : (z' :: l').Nodup)
    (hm : ∀ i, i ∈ z :: l ↔ i ∈ z' :: l') : Conn (cat z l) (cat z' l') := by
  have hp : (z :: l).Perm (z' :: l') := (List.perm_ext_iff_of_nodup h h').2 hm
  by_cases hz : z = z'
  · subst hz
    exact conn_cat_perm z ((List.perm_cons z).1 hp) h
  · have hz₂ : z' ∈ l := by
      rcases List.mem_cons.1 (hp.mem_iff.2 List.mem_cons_self) with e | e
      · exact absurd e.symm hz
      · exact e
    set m := l.erase z'
    have hl₁ : l.Perm (m ++ [z']) :=
      (List.perm_cons_erase hz₂).trans (List.perm_append_singleton z' m).symm
    have hl₂ : (m ++ [z]).Perm l' := by
      have : (z' :: (m ++ [z])).Perm (z' :: l') := by
        refine List.Perm.trans ?_ hp
        refine ((List.perm_append_singleton z m).cons z').trans ?_
        refine (List.Perm.swap z z' m).trans ?_
        exact ((hl₁.trans (List.perm_append_singleton z' m)).cons z).symm
      exact (List.perm_cons z').1 this
    have hn₁ : (z :: z' :: m).Nodup :=
      ((List.perm_cons_erase hz₂).cons z).nodup_iff.1 h
    have hn₂ : (z' :: (m ++ [z])).Nodup := ((hl₂.cons z').nodup_iff).2 h'
    exact (conn_cat_perm z hl₁ h).trans' ((conn_cat_bottom z z' m hn₁).trans'
      (conn_cat_perm z' hl₂ hn₂))

/-! ### Growing a cherry at a tip -/

/-- The tree with the tip `a` replaced by the cherry `(a, b)` of rank `0`, every other rank raised
by one. -/
def lift (a b : ι) : OrientedRankedTree ι → OrientedRankedTree ι
  | leaf i => if i = a then node 0 (leaf a) (leaf b) else leaf i
  | node k l r => node (k + 1) (lift a b l) (lift a b r)

variable {a b : ι}

theorem mem_tips_lift (i : ι) : ∀ t : OrientedRankedTree ι,
    i ∈ tips (lift a b t) ↔ i ∈ tips t ∨ (i = b ∧ a ∈ tips t)
  | leaf j => by
    unfold lift
    split_ifs with h
    · subst h; simp only [tips_node, tips_leaf, mem_union, mem_singleton, and_true]
    · simp only [tips_leaf, mem_singleton]
      constructor
      · exact Or.inl
      · rintro (e | ⟨-, e⟩)
        · exact e
        · exact absurd e.symm h
  | node k l r => by
    simp only [lift, tips_node, mem_union, mem_tips_lift i l, mem_tips_lift i r]
    tauto

theorem mem_ranks_lift (j : ℕ) : ∀ t : OrientedRankedTree ι,
    j ∈ ranks (lift a b t) ↔ (∃ k ∈ ranks t, j = k + 1) ∨ (j = 0 ∧ a ∈ tips t)
  | leaf i => by
    unfold lift
    split_ifs with h
    · subst h; simp [ranks]
    · have h' : a ≠ i := fun e => h e.symm
      simp [ranks, h']
  | node k l r => by
    simp only [lift, ranks, mem_insert, mem_union, mem_ranks_lift j l, mem_ranks_lift j r,
      tips_node]
    constructor
    · rintro (rfl | ((⟨m, hm, rfl⟩ | ⟨rfl, ha⟩) | (⟨m, hm, rfl⟩ | ⟨rfl, ha⟩)))
      · exact Or.inl ⟨k, Or.inl rfl, rfl⟩
      · exact Or.inl ⟨m, Or.inr (Or.inl hm), rfl⟩
      · exact Or.inr ⟨rfl, Or.inl ha⟩
      · exact Or.inl ⟨m, Or.inr (Or.inr hm), rfl⟩
      · exact Or.inr ⟨rfl, Or.inr ha⟩
    · rintro (⟨m, (rfl | hm | hm), rfl⟩ | ⟨rfl, (ha | ha)⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl ⟨m, hm, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨m, hm, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, ha⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, ha⟩))

theorem leafCount_lift : ∀ {t : OrientedRankedTree ι}, WellFormed t →
    leafCount (lift a b t) = leafCount t + if a ∈ tips t then 1 else 0
  | leaf i, _ => by
    by_cases h : i = a
    · subst h; simp [lift, leafCount]
    · have h' : a ≠ i := fun e => h e.symm
      simp [lift, h, h', leafCount]
  | node k l r, ⟨hd, _, _, _, hl, hr⟩ => by
    rw [lift, leafCount, leafCount, leafCount_lift hl, leafCount_lift hr, tips_node]
    by_cases ha : a ∈ tips l
    · have : a ∉ tips r := disjoint_left.1 hd ha
      simp only [ha, this, mem_union, true_or, ↓reduceIte]; omega
    · by_cases hb : a ∈ tips r
      · simp only [ha, hb, mem_union, or_true, ↓reduceIte]; omega
      · simp only [ha, hb, mem_union, or_false, ↓reduceIte]; omega

theorem wellFormed_lift : ∀ {t : OrientedRankedTree ι}, WellFormed t → b ∉ tips t →
    WellFormed (lift a b t)
  | leaf i, _, hb => by
    unfold lift
    split_ifs with h
    · subst h
      refine ⟨?_, fun j hj => absurd hj (notMem_empty j), fun j hj => absurd hj (notMem_empty j),
        disjoint_empty_left _, trivial, trivial⟩
      rw [tips_leaf, tips_leaf, disjoint_singleton]
      exact fun e => hb (e ▸ mem_singleton_self _)
    · trivial
  | node k l r, ⟨hd, hlk, hrk, hdr, hl, hr⟩, hb => by
    rw [tips_node, mem_union, not_or] at hb
    refine ⟨?_, ?_, ?_, ?_, wellFormed_lift hl hb.1, wellFormed_lift hr hb.2⟩
    · refine disjoint_left.2 fun i hil hir => ?_
      rw [mem_tips_lift] at hil hir
      rcases hil with hil | ⟨rfl, hal⟩
      · rcases hir with hir | ⟨rfl, -⟩
        · exact disjoint_left.1 hd hil hir
        · exact hb.1 hil
      · rcases hir with hir | ⟨-, har⟩
        · exact hb.2 hir
        · exact disjoint_left.1 hd hal har
    · intro j hj
      rcases (mem_ranks_lift j l).1 hj with ⟨m, hm, rfl⟩ | ⟨rfl, -⟩
      · exact Nat.succ_lt_succ (hlk m hm)
      · exact Nat.succ_pos k
    · intro j hj
      rcases (mem_ranks_lift j r).1 hj with ⟨m, hm, rfl⟩ | ⟨rfl, -⟩
      · exact Nat.succ_lt_succ (hrk m hm)
      · exact Nat.succ_pos k
    · refine disjoint_left.2 fun j hjl hjr => ?_
      rw [mem_ranks_lift] at hjl hjr
      rcases hjl with ⟨m, hm, rfl⟩ | ⟨rfl, hal⟩
      · rcases hjr with ⟨m', hm', e⟩ | ⟨e, -⟩
        · rw [Nat.succ_inj.1 e] at hm
          exact disjoint_left.1 hdr hm hm'
        · omega
      · rcases hjr with ⟨m', -, e⟩ | ⟨-, har⟩
        · omega
        · exact disjoint_left.1 hd hal har

theorem wellFormed_of_lift : ∀ {t : OrientedRankedTree ι}, WellFormed (lift a b t) → WellFormed t
  | leaf _, _ => trivial
  | node k l r, ⟨hd, hlk, hrk, hdr, hl, hr⟩ => by
    refine ⟨?_, fun j hj => ?_, fun j hj => ?_, ?_, wellFormed_of_lift hl, wellFormed_of_lift hr⟩
    · exact disjoint_left.2 fun i hil hir => disjoint_left.1 hd ((mem_tips_lift i l).2 (Or.inl hil))
        ((mem_tips_lift i r).2 (Or.inl hir))
    · exact Nat.succ_lt_succ_iff.1 (hlk (j + 1) ((mem_ranks_lift _ l).2 (Or.inl ⟨j, hj, rfl⟩)))
    · exact Nat.succ_lt_succ_iff.1 (hrk (j + 1) ((mem_ranks_lift _ r).2 (Or.inl ⟨j, hj, rfl⟩)))
    · exact disjoint_left.2 fun j hjl hjr => disjoint_left.1 hdr
        ((mem_ranks_lift _ l).2 (Or.inl ⟨j, hjl, rfl⟩)) ((mem_ranks_lift _ r).2 (Or.inl ⟨j, hjr, rfl⟩))

theorem notMem_of_lift : ∀ {t : OrientedRankedTree ι}, WellFormed (lift a b t) → a ∈ tips t →
    b ∉ tips t
  | leaf i, h, ha => by
    rw [tips_leaf, mem_singleton] at ha
    subst ha
    unfold lift at h
    simp only [↓reduceIte] at h
    obtain ⟨hd, -⟩ := h
    rw [tips_leaf, tips_leaf, disjoint_singleton] at hd
    rw [tips_leaf, mem_singleton]
    exact fun e => hd e.symm
  | node k l r, ⟨hd, _, _, _, hl, hr⟩, ha => by
    rw [tips_node, mem_union, not_or]
    rw [tips_node, mem_union] at ha
    have hb : ∀ {u v : OrientedRankedTree ι}, Disjoint (tips (lift a b u)) (tips (lift a b v)) →
        a ∈ tips u → b ∉ tips v := fun hd ha hb => disjoint_left.1 hd
          ((mem_tips_lift b _).2 (Or.inr ⟨rfl, ha⟩)) ((mem_tips_lift b _).2 (Or.inl hb))
    rcases ha with ha | ha
    · exact ⟨notMem_of_lift hl ha, hb hd ha⟩
    · exact ⟨hb hd.symm ha, notMem_of_lift hr ha⟩

theorem isRanked_lift {t : OrientedRankedTree ι} (ht : IsRanked t) (ha : a ∈ tips t)
    (hb : b ∉ tips t) : IsRanked (lift a b t) := by
  refine ⟨wellFormed_lift ht.1 hb, ?_⟩
  rw [leafCount_lift ht.1]; simp only [ha, ↓reduceIte]
  have hn := leafCount_pos t
  ext j
  rw [mem_ranks_lift, ht.2, mem_range]
  constructor
  · rintro (⟨m, hm, rfl⟩ | ⟨rfl, -⟩)
    · rw [mem_range] at hm; omega
    · omega
  · intro hj
    rcases j with _ | m
    · exact Or.inr ⟨rfl, ha⟩
    · exact Or.inl ⟨m, mem_range.2 (by omega), rfl⟩

theorem isRanked_of_lift {t : OrientedRankedTree ι} (ht : IsRanked (lift a b t)) (ha : a ∈ tips t) :
    IsRanked t := by
  have hw := wellFormed_of_lift ht.1
  refine ⟨hw, ?_⟩
  have hR := ht.2
  rw [leafCount_lift hw] at hR; simp only [ha, ↓reduceIte, Nat.add_sub_cancel] at hR
  ext j
  rw [mem_range]
  constructor
  · intro hj
    have := (mem_ranks_lift (a := a) (b := b) (j + 1) t).2 (Or.inl ⟨j, hj, rfl⟩)
    rw [hR, mem_range] at this
    omega
  · intro hj
    have : j + 1 ∈ ranks (lift a b t) := by rw [hR, mem_range]; omega
    rcases (mem_ranks_lift _ t).1 this with ⟨m, hm, e⟩ | ⟨e, -⟩
    · rwa [Nat.succ_inj.1 e]
    · omega

theorem Iso.lift {t t' : OrientedRankedTree ι} (h : Iso t t') : Iso (lift a b t) (lift a b t') := by
  induction h with
  | leaf i => exact Iso.refl _
  | node k _ _ ihl ihr => exact .node _ ihl ihr
  | swap k _ _ ihl ihr => exact .swap _ ihl ihr

theorem Rot.lift {t t' : OrientedRankedTree ι} (h : Rot t t') : Rot (lift a b t) (lift a b t') := by
  induction h with
  | rotate k A B C => exact .rotate (k + 1) _ _ _
  | left k r _ ih => exact .left _ _ ih
  | right k l _ ih => exact .right _ _ ih

theorem Conn.lift {t t' : OrientedRankedTree ι} (h : Conn t t') (ha : a ∈ tips t) (hb : b ∉ tips t) :
    Conn (lift a b t) (lift a b t') := by
  induction h with
  | rel x y h =>
    have ht := h.tips_eq
    refine .rel _ _ ⟨isRanked_lift h.1 ha hb, isRanked_lift h.2.1 (ht ▸ ha) (ht ▸ hb), ?_⟩
    rcases h.2.2 with h | h | h
    · exact Or.inl h.lift
    · exact Or.inr (Or.inl h.lift)
    · exact Or.inr (Or.inr h.lift)
  | refl => exact .refl _
  | symm x y hxy ih =>
    have ht := (Conn.invariants hxy).1
    exact .symm _ _ (ih (ht ▸ ha) (ht ▸ hb))
  | trans x y z hxy _ ih₁ ih₂ =>
    have ht := (Conn.invariants hxy).1
    exact .trans _ _ _ (ih₁ ha hb) (ih₂ (ht ▸ ha) (ht ▸ hb))

theorem lift_cat : ∀ {l : List ι}, a ∉ l → lift a b (cat a l) = cat a (l ++ [b])
  | [], _ => by simp [cat, lift]
  | x :: l, h => by
    rw [List.mem_cons, not_or] at h
    rw [cat, lift, lift_cat h.2, List.cons_append, cat, List.length_append, List.length_singleton,
      lift]
    simp only [Ne.symm h.1, ↓reduceIte]

theorem lift_mapRanks_pred : ∀ {v : OrientedRankedTree ι}, a ∉ tips v → 0 ∉ ranks v →
    lift a b (mapRanks (· - 1) v) = v
  | leaf i, ha, _ => by
    have : i ≠ a := by rintro rfl; exact ha (mem_singleton_self _)
    simp only [mapRanks, lift, this, ↓reduceIte]
  | node k l r, ha, h0 => by
    rw [tips_node, mem_union, not_or] at ha
    simp only [ranks, mem_insert, mem_union, not_or] at h0
    rw [mapRanks, lift, lift_mapRanks_pred ha.1 h0.2.1, lift_mapRanks_pred ha.2 h0.2.2]
    congr 1
    omega

/-- A well-formed tree with a vertex of rank `0` has a cherry there: it is a tree with a cherry
grown at a tip. -/
theorem exists_lift : ∀ {t : OrientedRankedTree ι}, WellFormed t → 0 ∈ ranks t →
    ∃ a b u, t = lift a b u ∧ a ∈ tips u
  | leaf _, _, h => absurd h (notMem_empty 0)
  | node k l r, ⟨hd, hlk, hrk, hdr, hl, hr⟩, h0 => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · cases l with
      | node j _ _ => exact absurd (hlk j (mem_insert_self _ _)) (Nat.not_lt_zero j)
      | leaf a =>
        cases r with
        | node j _ _ => exact absurd (hrk j (mem_insert_self _ _)) (Nat.not_lt_zero j)
        | leaf b => exact ⟨a, b, leaf a, by simp [lift], mem_singleton_self a⟩
    · simp only [ranks, mem_insert, mem_union] at h0
      rcases h0 with e | h0 | h0
      · omega
      · obtain ⟨a, b, u, rfl, ha⟩ := exists_lift hl h0
        have ha' : a ∉ tips r := disjoint_left.1 hd ((mem_tips_lift a u).2 (Or.inl ha))
        have h0' : 0 ∉ ranks r := disjoint_left.1 hdr h0
        refine ⟨a, b, node (k - 1) u (mapRanks (· - 1) r), ?_, mem_union_left _ ha⟩
        rw [lift, lift_mapRanks_pred ha' h0', Nat.sub_add_cancel hk]
      · obtain ⟨a, b, u, rfl, ha⟩ := exists_lift hr h0
        have ha' : a ∉ tips l := disjoint_right.1 hd ((mem_tips_lift a u).2 (Or.inl ha))
        have h0' : 0 ∉ ranks l := disjoint_right.1 hdr h0
        refine ⟨a, b, node (k - 1) (mapRanks (· - 1) l) u, ?_, mem_union_right _ ha⟩
        rw [lift, lift_mapRanks_pred ha' h0', Nat.sub_add_cancel hk]

/-! ### Every ranked tree is joined to every caterpillar -/

/-- A finite set listed without repetition, from a chosen element. -/
theorem exists_listing {S : Finset ι} {z : ι} (hz : z ∈ S) :
    ∃ l : List ι, (z :: l).Nodup ∧ ∀ i, i ∈ z :: l ↔ i ∈ S := by
  refine ⟨(S.erase z).toList, List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩, fun i => ?_⟩
  simp only [List.mem_cons, mem_toList, mem_erase]
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · exact hz
    · exact h
  · intro h; by_cases e : i = z
    · exact Or.inl e
    · exact Or.inr ⟨e, h⟩

theorem conn_cat_of_isRanked : ∀ (n : ℕ) {t : OrientedRankedTree ι}, leafCount t = n →
    IsRanked t → ∀ {z : ι} {l : List ι}, (z :: l).Nodup → (∀ i, i ∈ z :: l ↔ i ∈ tips t) →
      Conn t (cat z l)
  | 0, t, hn, _, _, _, _, _ => absurd hn (leafCount_pos t).ne'
  | n + 1, t, hn, ht, z, l, hz, hm => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · cases t with
      | node k l r =>
        have := leafCount_pos l; have := leafCount_pos r
        simp only [leafCount] at hn; omega
      | leaf i =>
        have hzi : z = i := by simpa using (hm z).1 List.mem_cons_self
        subst hzi
        have hl : l = [] := by
          rcases l with _ | ⟨x, l⟩
          · rfl
          · have hx := (hm x).1 (List.mem_cons_of_mem _ List.mem_cons_self)
            rw [tips_leaf, mem_singleton] at hx
            subst hx
            exact absurd List.mem_cons_self (List.nodup_cons.1 hz).1
        subst hl
        exact .refl _
    · have h0 : 0 ∈ ranks t := by rw [ht.2, mem_range, hn]; omega
      obtain ⟨a, b, u, rfl, ha⟩ := exists_lift ht.1 h0
      have hb : b ∉ tips u := notMem_of_lift ht.1 ha
      have hu : IsRanked u := isRanked_of_lift ht ha
      have hnu : leafCount u = n := by
        rw [leafCount_lift hu.1] at hn; simp only [ha, ↓reduceIte] at hn; omega
      obtain ⟨l', hl', hm'⟩ := exists_listing ha
      have h₁ := (conn_cat_of_isRanked n hnu hu hl' hm').lift ha hb
      have hal : a ∉ l' := (List.nodup_cons.1 hl').1
      rw [lift_cat hal] at h₁
      refine h₁.trans' (conn_cat ?_ hz fun i => ?_)
      · refine ((List.perm_append_singleton b l').cons a).nodup_iff.2 ?_
        have hbl : b ∉ l' := fun e => hb ((hm' b).1 (List.mem_cons_of_mem _ e))
        refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hbl, (List.nodup_cons.1 hl').2⟩⟩
        intro e; rcases List.mem_cons.1 e with e | e
        · exact hb (e ▸ ha)
        · exact hal e
      · rw [hm i, mem_tips_lift]
        simp only [List.mem_cons, List.mem_append]
        rw [← hm' i]
        simp only [List.mem_cons]
        tauto

/-- A rank swap: the ranks `k` and `k + 1` of two interior vertices are exchanged. `RNNI` asks the
result to be ranked, which rules out exchanging the ranks of a vertex and its parent. -/
def RankSwap (t t' : OrientedRankedTree ι) : Prop :=
  ∃ k, t' = mapRanks (Equiv.swap k (k + 1)) t

theorem RankSwap.symm {t t' : OrientedRankedTree ι} (h : RankSwap t t') : RankSwap t' t := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k, ?_⟩
  rw [mapRanks_mapRanks]
  have : (Equiv.swap k (k + 1) : ℕ → ℕ) ∘ Equiv.swap k (k + 1) = id := by
    funext j; simp
  rw [this, mapRanks_id]

end OrientedRankedTree

end PhyloLean

namespace PhyloLean

namespace RankedTree

open OrientedRankedTree

variable {ι : Type*} [DecidableEq ι]

/-- **One ranked nearest neighbour interchange (RNNI)**: either a rank swap, which exchanges the
ranks `k` and `k + 1` of two interior vertices neither of which is the parent of the other, or
an interchange on the edge between the vertices of ranks `k` and `k + 1` when one is the parent of
the other, which keeps all ranks. -/
def RNNI (t t' : RankedTree ι) : Prop :=
  ∃ (o : OrientedRankedTree ι) (ho : o.IsRanked) (o' : OrientedRankedTree ι) (ho' : o'.IsRanked),
    t = mk o ho ∧ t' = mk o' ho' ∧ (RankSwap o o' ∨ Rot o o' ∨ Rot o' o)

/-- An RNNI move can be undone by one. -/
theorem RNNI.symm {t t' : RankedTree ι} (h : RNNI t t') : RNNI t' t := by
  obtain ⟨o, ho, o', ho', rfl, rfl, h⟩ := h
  refine ⟨o', ho', o, ho, rfl, rfl, ?_⟩
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- An RNNI move keeps the tips. -/
theorem RNNI.tips_eq {t t' : RankedTree ι} (h : RNNI t t') : t.tips = t'.tips := by
  obtain ⟨o, ho, o', ho', rfl, rfl, h⟩ := h
  rw [tips_mk, tips_mk]
  rcases h with ⟨k, rfl⟩ | h | h
  · exact (tips_mapRanks _ o).symm
  · exact h.tips_eq.symm
  · exact h.tips_eq

/-- What an RNNI move does to the interior vertices: a rank swap exchanges the ranks `k` and
`k + 1` and keeps the vertices; an interchange keeps the ranks and every vertex except the one of
some rank `k`. -/
theorem RNNI.rankedClusters {t t' : RankedTree ι} (h : RNNI t t') :
    (∃ k, t'.rankedClusters = t.rankedClusters.image (Prod.map id (Equiv.swap k (k + 1)))) ∨
      (t'.ranks = t.ranks ∧ ∃ k, ∀ (B : Finset ι) (j : ℕ), j ≠ k →
        ((B, j) ∈ t.rankedClusters ↔ (B, j) ∈ t'.rankedClusters)) := by
  obtain ⟨o, ho, o', ho', rfl, rfl, h⟩ := h
  simp only [rankedClusters_mk, ranks_mk]
  rcases h with ⟨k, rfl⟩ | h | h
  · exact Or.inl ⟨k, rankedClusters_mapRanks _ o⟩
  · exact Or.inr ⟨h.ranks_eq, h.mem_rankedClusters⟩
  · obtain ⟨k, hk⟩ := h.mem_rankedClusters
    exact Or.inr ⟨h.ranks_eq.symm, k, fun B j hj => (hk B j hj).symm⟩

/-- **An RNNI move keeps the topology or changes it by one NNI**: a rank swap keeps the
topology, and an interchange is a rooted NNI of it. -/
theorem RNNI.topology {t t' : RankedTree ι} (h : RNNI t t') :
    t.topology = t'.topology ∨ NNI t.topology t'.topology ∨ NNI t'.topology t.topology := by
  obtain ⟨o, ho, o', ho', rfl, rfl, h⟩ := h
  have e : ∀ (u : OrientedRankedTree ι) (hu : u.IsRanked),
      (mk u hu).topology = TreeTopology.ofShape u.shape (wellFormed_shape hu.1) :=
    fun u hu => TreeTopology.ext (by
      rw [RankedTree.clusters_topology, clusters_mk, TreeTopology.clusters_ofShape,
        clusters_shape])
  rw [e o ho, e o' ho']
  rcases h with ⟨k, rfl⟩ | h | h
  · exact Or.inl (TreeTopology.ext (by simp only [TreeTopology.clusters_ofShape, shape_mapRanks]))
  · exact Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, h.shape⟩)
  · exact Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, h.shape⟩)

/-- Trees joined by swaps of children and rotations give ranked trees joined by RNNI moves. -/
theorem eqvGen_rnni_of_conn {o o' : OrientedRankedTree ι} (h : Conn o o') :
    ∀ (ho : o.IsRanked) (ho' : o'.IsRanked), Relation.EqvGen RNNI (mk o ho) (mk o' ho') := by
  induction h with
  | rel a b h =>
    intro ha hb
    rcases h.2.2 with h | h | h
    · rw [mk_eq_mk.2 h]; exact .refl _
    · exact .rel _ _ ⟨a, ha, b, hb, rfl, rfl, Or.inr (Or.inl h)⟩
    · exact .rel _ _ ⟨a, ha, b, hb, rfl, rfl, Or.inr (Or.inr h)⟩
  | refl => intro _ _; exact .refl _
  | symm a b _ ih => intro ha hb; exact .symm _ _ (ih hb ha)
  | trans a b c hab _ ih₁ ih₂ =>
    intro ha hc
    have hb := (Conn.invariants hab).2.2.2.1 ha
    exact .trans _ _ _ (ih₁ ha hb) (ih₂ hb hc)

/-- **The RNNI graph is connected**: any two ranked trees on the same tips are joined by RNNI
moves. The proof uses interchanges only, through ranked caterpillars. -/
@[cites gavryushkin2018
  "the ranked NNI (RNNI) graph on ranked trees is connected"
  "connected by interchanges alone, without rank swaps"]
theorem rnni_connected {t t' : RankedTree ι} (h : t.tips = t'.tips) :
    Relation.EqvGen RNNI t t' := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  obtain ⟨o', ho', rfl⟩ := exists_rep t'
  rw [tips_mk, tips_mk] at h
  obtain ⟨z, hz⟩ := o.tips_nonempty
  obtain ⟨l, hl, hm⟩ := exists_listing hz
  have h₁ := conn_cat_of_isRanked _ rfl ho hl hm
  have h₂ := conn_cat_of_isRanked _ rfl ho' hl fun i => by rw [hm, h]
  exact eqvGen_rnni_of_conn (h₁.trans' h₂.symm') ho ho'

end RankedTree

end PhyloLean
