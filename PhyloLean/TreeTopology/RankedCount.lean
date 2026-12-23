import PhyloLean.Cites
import PhyloLean.TreeTopology.Basic

/-!
# The number of ranked trees of a rooted topology

A ranked tree is a rooted topology together with a ranking of its `n - 1` interior vertices that
puts every vertex above its descendants. The rankings of a topology are the linear extensions of
its interior vertices ordered by ancestry, and their number is given by the hook-length formula
for trees: `(n - 1)!` divided by the product, over the interior vertices, of the number of
interior vertices at or below each. For an interior vertex with cluster `C` that number is
`|C| - 1`.

The count goes by the root. The root has the largest rank; the other ranks are shared between the
two subtrees, `C(a + b, a)` ways for subtrees with `a` and `b` interior vertices, and each subtree
is ranked on its own (`numRankings`). The oriented ranked trees with a given shape and given ranks
are listed by `rankingsOn`; two of them with the same shape give the same ranked tree only if they
are equal, and every ranked tree with the clusters of the shape has a representative of that shape,
so they are the ranked trees of the topology.

| Object | Meaning |
|---|---|
| `Shape.numRankings s` | the number of rankings of the interior vertices of `s`, by the root recursion |
| `Shape.hookProd s` | the product over interior vertices of the number of interior vertices at or below |
| `rankingsOn s R` | the well-formed oriented ranked trees with shape `s` and ranks `R` |

| Theorem | Statement |
|---|---|
| `Shape.numRankings_mul_hookProd` | `numRankings s * hookProd s = (n - 1)!` |
| `Shape.hookProd_eq` | the hook product is `∏ (|C| - 1)` over the clusters with at least two tips |
| `mem_rankingsOn`, `card_rankingsOn` | what `rankingsOn` lists, and how many |
| `OrientedRankedTree.exists_iso_shape` | a well-formed tree with the clusters of a shape is isomorphic to one of that shape |
| `card_rankedTree_topology_ofShape` | the ranked trees with the topology of `s` number `numRankings s` |
| `card_rankedTree_topology_mul`, `card_rankedTree_topology` | **the hook-length formula**: the ranked trees with topology `T` on `n` tips number `(n - 1)! / ∏ (|C| - 1)`, over the clusters `C` of `T` with at least two tips |
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [DecidableEq ι]

namespace Shape

theorem nonempty_of_mem_clusters {s : Shape ι} {B : Finset ι} (hB : B ∈ clusters s) :
    B.Nonempty := by
  rw [← clusters_toTimeTree] at hB
  exact OrientedTimeTree.nonempty_of_mem_clusters hB

/-- The number of rankings of the interior vertices compatible with ancestry: the root is last,
and the ranks below it are shared between the two subtrees. -/
def numRankings : Shape ι → ℕ
  | leaf _ => 1
  | node l r => (leafCount l - 1 + (leafCount r - 1)).choose (leafCount l - 1) *
      numRankings l * numRankings r

/-- The product over the interior vertices of the number of interior vertices at or below each. -/
def hookProd : Shape ι → ℕ
  | leaf _ => 1
  | node l r => (leafCount l + leafCount r - 1) * hookProd l * hookProd r

/-- **The hook-length formula, by the root recursion.** -/
theorem numRankings_mul_hookProd :
    ∀ s : Shape ι, numRankings s * hookProd s = (leafCount s - 1).factorial
  | leaf _ => rfl
  | node l r => by
    have hl := numRankings_mul_hookProd l
    have hr := numRankings_mul_hookProd r
    obtain ⟨a, ha⟩ : ∃ a, leafCount l = a + 1 := ⟨_, (Nat.sub_add_cancel (leafCount_pos l)).symm⟩
    obtain ⟨b, hb⟩ : ∃ b, leafCount r = b + 1 := ⟨_, (Nat.sub_add_cancel (leafCount_pos r)).symm⟩
    simp only [numRankings, hookProd, leafCount]
    rw [ha] at hl ⊢
    rw [hb] at hr ⊢
    simp only [Nat.add_sub_cancel] at hl hr ⊢
    rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega, Nat.factorial_succ]
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at hc
    rw [← hc, ← hl, ← hr]
    ring

/-- The hook product is the product of `|C| - 1` over the clusters `C` with at least two tips, the
interior vertices. -/
theorem hookProd_eq {s : Shape ι} (hs : s.WellFormed) :
    hookProd s = ∏ C ∈ (clusters s).filter (fun C => 2 ≤ C.card), (C.card - 1) := by
  induction s with
  | leaf i => rw [hookProd, clusters, filter_singleton, if_neg (by simp)]; rfl
  | node l r ihl ihr =>
    obtain ⟨hd, hl, hr⟩ := hs
    have hsl : ∀ C ∈ clusters l, C ⊆ tips l := fun C hC => subset_tips_of_mem_clusters hC
    have hsr : ∀ C ∈ clusters r, C ⊆ tips r := fun C hC => subset_tips_of_mem_clusters hC
    have hU : (tips l ∪ tips r).card = leafCount l + leafCount r := by
      rw [card_union_of_disjoint hd, card_tips hl, card_tips hr]
    have h2 : 2 ≤ (tips l ∪ tips r).card := by
      rw [hU]; have := leafCount_pos l; have := leafCount_pos r; omega
    have hnot : tips l ∪ tips r ∉ (clusters l ∪ clusters r).filter (fun C => 2 ≤ C.card) := by
      intro h
      rw [mem_filter, mem_union] at h
      rcases h.1 with h | h
      · exact disjoint_left.1 hd (hsl _ h (mem_union_right _ (someTip_mem r))) (someTip_mem r)
      · exact disjoint_left.1 hd (someTip_mem l) (hsr _ h (mem_union_left _ (someTip_mem l)))
    have hdisj : Disjoint ((clusters l).filter (fun C => 2 ≤ C.card))
        ((clusters r).filter (fun C => 2 ≤ C.card)) := by
      rw [disjoint_left]
      intro C hCl hCr
      obtain ⟨x, hx⟩ := nonempty_of_mem_clusters (mem_filter.1 hCl).1
      exact disjoint_left.1 hd (hsl _ (mem_filter.1 hCl).1 hx) (hsr _ (mem_filter.1 hCr).1 hx)
    rw [clusters, filter_insert, if_pos h2, prod_insert hnot, filter_union, prod_union hdisj,
      ← ihl hl, ← ihr hr, hookProd, hU]
    ring

theorem clusters_node_comm (l r : Shape ι) : clusters (node l r) = clusters (node r l) := by
  simp only [clusters, union_comm]

/-- The clusters of a node inside its left child are the clusters of the left child. -/
theorem filter_subset_clusters_node {l r : Shape ι} (hd : Disjoint (tips l) (tips r)) :
    (clusters (node l r)).filter (· ⊆ tips l) = clusters l := by
  ext C
  simp only [clusters, mem_filter, mem_insert, mem_union]
  constructor
  · rintro ⟨h | h | h, hC⟩
    · subst h
      exact absurd (someTip_mem r) (disjoint_left.1 hd (hC (mem_union_right _ (someTip_mem r))))
    · exact h
    · obtain ⟨x, hx⟩ := nonempty_of_mem_clusters h
      exact absurd (subset_tips_of_mem_clusters h hx) (disjoint_left.1 hd (hC hx))
  · intro h
    exact ⟨Or.inr (Or.inl h), subset_tips_of_mem_clusters h⟩

theorem filter_subset_clusters_node' {l r : Shape ι} (hd : Disjoint (tips l) (tips r)) :
    (clusters (node l r)).filter (· ⊆ tips r) = clusters r := by
  rw [clusters_node_comm]
  exact filter_subset_clusters_node hd.symm

/-- In two well-formed nodes with the same clusters, a child of one that is inside a child of the
other is that child. -/
theorem tips_eq_of_mem_clusters_child {a b l r : Shape ι} (hab : Disjoint (tips a) (tips b))
    (hlr : Disjoint (tips l) (tips r))
    (h : clusters (node a b) = clusters (node l r)) (ha : tips a ∈ clusters l) :
    tips a = tips l := by
  have hal : tips a ⊆ tips l := subset_tips_of_mem_clusters ha
  have hl : tips l ∈ clusters (node a b) := by
    rw [h]; simp only [clusters, mem_insert, mem_union]; exact Or.inr (Or.inl (tips_mem_clusters l))
  have hroot : tips (node l r) ∈ clusters (node a b) := h ▸ tips_mem_clusters _
  have hsub : tips (node l r) ⊆ tips (node a b) := subset_tips_of_mem_clusters hroot
  simp only [clusters, mem_insert, mem_union] at hl
  rcases hl with hl | hl | hl
  · exfalso
    have hr : someTip r ∈ tips l := by
      rw [hl]; exact hsub (mem_union_right _ (someTip_mem r))
    exact disjoint_left.1 hlr hr (someTip_mem r)
  · exact Subset.antisymm hal (subset_tips_of_mem_clusters hl)
  · exfalso
    have hlb : tips l ⊆ tips b := subset_tips_of_mem_clusters hl
    exact disjoint_left.1 hab (someTip_mem a) (hlb (hal (someTip_mem a)))

/-- Two well-formed nodes with the same clusters have the same children, in one order or the
other, up to their own clusters. -/
theorem children_of_clusters_eq {a b l r : Shape ι} (hab : Disjoint (tips a) (tips b))
    (hlr : Disjoint (tips l) (tips r)) (h : clusters (node a b) = clusters (node l r)) :
    (clusters a = clusters l ∧ clusters b = clusters r) ∨
      (clusters a = clusters r ∧ clusters b = clusters l) := by
  have hU : tips (node a b) = tips (node l r) := by
    apply Subset.antisymm
    · exact subset_tips_of_mem_clusters (h ▸ tips_mem_clusters (node a b))
    · exact subset_tips_of_mem_clusters (h.symm ▸ tips_mem_clusters (node l r))
  have ha : tips a ∈ clusters (node l r) := by
    rw [← h]; simp only [clusters, mem_insert, mem_union]; exact Or.inr (Or.inl (tips_mem_clusters a))
  have hh' : clusters (node a b) = clusters (node r l) := h.trans (clusters_node_comm l r)
  simp only [clusters, mem_insert, mem_union] at ha
  -- the other child follows from the first
  have hb : ∀ {X Y : Shape ι}, tips X ∪ tips Y = tips l ∪ tips r → Disjoint (tips X) (tips Y) →
      tips a = tips X → tips b = tips Y := by
    intro X Y hXY hd haX
    have e1 : tips b = (tips a ∪ tips b) \ tips a := (union_sdiff_cancel_left hab).symm
    rw [e1, show tips a ∪ tips b = tips l ∪ tips r from hU, ← hXY, haX, union_sdiff_cancel_left hd]
  rcases ha with ha | ha | ha
  · exfalso
    have : tips b ⊆ tips a := by
      rw [ha]; exact (subset_union_right).trans (le_of_eq hU)
    exact disjoint_left.1 hab (this (someTip_mem b)) (someTip_mem b)
  · have e := tips_eq_of_mem_clusters_child hab hlr h ha
    have e' := hb rfl hlr e
    left
    constructor
    · rw [← filter_subset_clusters_node hab, h, e, filter_subset_clusters_node hlr]
    · rw [← filter_subset_clusters_node' hab, h, e', filter_subset_clusters_node' hlr]
  · have e := tips_eq_of_mem_clusters_child hab hlr.symm hh' ha
    have e' := hb (union_comm _ _) hlr.symm e
    right
    constructor
    · rw [← filter_subset_clusters_node hab, h, e, filter_subset_clusters_node' hlr]
    · rw [← filter_subset_clusters_node' hab, h, e', filter_subset_clusters_node hlr]

end Shape

/-! ### Oriented ranked trees of a given shape -/

namespace OrientedRankedTree

theorem leafCount_shape : ∀ t : OrientedRankedTree ι, t.shape.leafCount = t.leafCount
  | leaf _ => rfl
  | node _ l r => by
    simp only [shape, Shape.leafCount, leafCount_shape l, leafCount_shape r, leafCount]

/-- **Isomorphic trees of the same shape are equal**, when the children of every vertex have
disjoint tips. -/
theorem eq_of_iso_of_shape_eq {o o' : OrientedRankedTree ι} (h : Iso o o')
    (ho : o.WellFormed) (hs : o.shape = o'.shape) : o = o' := by
  induction h with
  | leaf i => rfl
  | node k hl hr ihl ihr =>
    obtain ⟨-, -, -, -, wl, wr⟩ := ho
    simp only [shape, Shape.node.injEq] at hs
    rw [ihl wl hs.1, ihr wr hs.2]
  | @swap k l l' r r' hl hr ihl ihr =>
    exfalso
    obtain ⟨hd, -, -, -, -, -⟩ := ho
    simp only [shape, Shape.node.injEq] at hs
    have e : tips l = tips r := by
      rw [← tips_shape l, hs.1, tips_shape, hr.tips_eq]
    obtain ⟨x, hx⟩ := tips_nonempty l
    exact disjoint_left.1 hd hx (e ▸ hx)

/-- **A well-formed tree with the clusters of a shape is isomorphic to a tree of that shape.** -/
theorem exists_iso_shape : ∀ {o : OrientedRankedTree ι}, o.WellFormed → ∀ {s : Shape ι},
    s.WellFormed → o.clusters = s.clusters → ∃ o', Iso o o' ∧ o'.shape = s
  | leaf i, _, s, hs, h => by
    cases s with
    | leaf j =>
      have : ({i} : Finset ι) = {j} := by
        simpa [clusters, Shape.clusters] using h
      rw [Finset.singleton_inj] at this
      subst this
      exact ⟨leaf i, Iso.leaf i, rfl⟩
    | node l r =>
      exfalso
      have h1 := Shape.card_clusters hs
      rw [← h] at h1
      have := Shape.leafCount_pos l
      have := Shape.leafCount_pos r
      simp [clusters, Shape.leafCount] at h1
      omega
  | node k a b, ho, s, hs, h => by
    have hW : (Shape.node a.shape b.shape).WellFormed := wellFormed_shape ho
    have hc : Shape.clusters (Shape.node a.shape b.shape) = s.clusters :=
      (clusters_shape (node k a b)).trans h
    obtain ⟨-, -, -, -, ha, hb⟩ := ho
    cases s with
    | leaf j =>
      exfalso
      have h1 := Shape.card_clusters hW
      rw [hc] at h1
      have := Shape.leafCount_pos a.shape
      have := Shape.leafCount_pos b.shape
      simp [Shape.clusters, Shape.leafCount] at h1
      omega
    | node l r =>
      obtain ⟨hlr, hl, hr⟩ := hs
      obtain ⟨hab, -, -⟩ := hW
      rcases Shape.children_of_clusters_eq hab hlr hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [clusters_shape] at e1 e2
        obtain ⟨a', ha', sa⟩ := exists_iso_shape ha hl e1
        obtain ⟨b', hb', sb⟩ := exists_iso_shape hb hr e2
        exact ⟨node k a' b', Iso.node k ha' hb', by simp only [shape, sa, sb]⟩
      · rw [clusters_shape] at e1 e2
        obtain ⟨a', ha', sa⟩ := exists_iso_shape ha hr e1
        obtain ⟨b', hb', sb⟩ := exists_iso_shape hb hl e2
        exact ⟨node k b' a', Iso.swap k ha' hb', by simp only [shape, sa, sb]⟩

end OrientedRankedTree

/-! ### Listing the rankings of a shape -/

open Classical in
/-- The oriented ranked trees with the shape `s` and the ranks `R`: the largest rank goes to the
root, and the rest are split between the two subtrees. -/
noncomputable def rankingsOn : Shape ι → Finset ℕ → Finset (OrientedRankedTree ι)
  | .leaf i, R => if R = ∅ then {.leaf i} else ∅
  | .node l r, R =>
    if h : R.Nonempty then
      (R.erase (R.max' h)).powerset.biUnion fun A =>
        (rankingsOn l A ×ˢ rankingsOn r (R.erase (R.max' h) \ A)).image
          fun p => .node (R.max' h) p.1 p.2
    else ∅

open Classical in
/-- **`rankingsOn s R` lists the well-formed trees of shape `s` with ranks `R`.** -/
theorem mem_rankingsOn {s : Shape ι} (hs : s.WellFormed) {R : Finset ℕ}
    {o : OrientedRankedTree ι} :
    o ∈ rankingsOn s R ↔ o.shape = s ∧ o.WellFormed ∧ o.ranks = R := by
  induction s generalizing R o with
  | leaf i =>
    simp only [rankingsOn]
    split_ifs with hR
    · subst hR
      rw [mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, trivial, rfl⟩
      · rintro ⟨h, -, -⟩
        cases o with
        | leaf j => simp only [OrientedRankedTree.shape, Shape.leaf.injEq] at h; rw [h]
        | node k l r => simp [OrientedRankedTree.shape] at h
    · simp only [notMem_empty, false_iff]
      rintro ⟨h, -, h'⟩
      cases o with
      | leaf j => exact hR h'.symm
      | node k l r => simp [OrientedRankedTree.shape] at h
  | node l r ihl ihr =>
    obtain ⟨hd, hl, hr⟩ := hs
    simp only [rankingsOn]
    split_ifs with hR
    · rw [mem_biUnion]
      constructor
      · rintro ⟨A, hA, ho⟩
        rw [mem_image] at ho
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := ho
        rw [mem_product, ihl hl, ihr hr] at hab
        obtain ⟨⟨sa, wa, ra⟩, ⟨sb, wb, rb⟩⟩ := hab
        rw [mem_powerset] at hA
        refine ⟨by simp only [OrientedRankedTree.shape, sa, sb], ⟨?_, ?_, ?_, ?_, wa, wb⟩, ?_⟩
        · rw [← OrientedRankedTree.tips_shape a, ← OrientedRankedTree.tips_shape b, sa, sb]
          exact hd
        · intro j hj
          rw [ra] at hj
          exact lt_of_le_of_ne (R.le_max' j (mem_of_mem_erase (hA hj))) (ne_of_mem_erase (hA hj))
        · intro j hj
          rw [rb] at hj
          have := (mem_sdiff.1 hj).1
          exact lt_of_le_of_ne (R.le_max' j (mem_of_mem_erase this)) (ne_of_mem_erase this)
        · rw [ra, rb]; exact disjoint_sdiff
        · simp only [OrientedRankedTree.ranks]
          rw [ra, rb, union_sdiff_of_subset hA, insert_erase (R.max'_mem hR)]
      · rintro ⟨hsh, ho, hro⟩
        cases o with
        | leaf j => simp [OrientedRankedTree.shape] at hsh
        | node k a b =>
          simp only [OrientedRankedTree.shape, Shape.node.injEq] at hsh
          obtain ⟨sa, sb⟩ := hsh
          obtain ⟨-, hak, hbk, hdr, wa, wb⟩ := ho
          simp only [OrientedRankedTree.ranks] at hro
          have hkR : k ∈ R := hro ▸ mem_insert_self _ _
          have hmax : R.max' hR = k := by
            apply le_antisymm _ (R.le_max' k hkR)
            apply R.max'_le
            intro j hj
            rw [← hro, mem_insert, mem_union] at hj
            rcases hj with hj | hj | hj
            · exact hj.le
            · exact (hak j hj).le
            · exact (hbk j hj).le
          rw [hmax]
          have hrb : b.ranks = R.erase k \ a.ranks := by
            ext j
            simp only [mem_sdiff, mem_erase]
            constructor
            · intro hj
              refine ⟨⟨(hbk j hj).ne, hro ▸ mem_insert_of_mem (mem_union_right _ hj)⟩, ?_⟩
              exact fun hja => disjoint_left.1 hdr hja hj
            · rintro ⟨⟨hjk, hjR⟩, hja⟩
              rw [← hro, mem_insert, mem_union] at hjR
              rcases hjR with hj | hj | hj
              · exact absurd hj hjk
              · exact absurd hj hja
              · exact hj
          refine ⟨a.ranks, ?_, ?_⟩
          · rw [mem_powerset]
            intro j hj
            exact mem_erase.2 ⟨(hak j hj).ne, hro ▸ mem_insert_of_mem (mem_union_left _ hj)⟩
          · rw [mem_image]
            refine ⟨(a, b), ?_, rfl⟩
            rw [mem_product, ihl hl, ihr hr]
            exact ⟨⟨sa, wa, rfl⟩, ⟨sb, wb, hrb⟩⟩
    · simp only [notMem_empty, false_iff]
      rintro ⟨hsh, -, hro⟩
      cases o with
      | leaf j => simp [OrientedRankedTree.shape] at hsh
      | node k a b =>
        exact hR ⟨k, hro ▸ OrientedRankedTree.rootRank_mem_ranks k a b⟩

open Classical in
/-- **The number of trees of shape `s` with ranks `R`**: `numRankings s` when there are as many
ranks as interior vertices, and none otherwise. -/
theorem card_rankingsOn {s : Shape ι} (hs : s.WellFormed) (R : Finset ℕ) :
    (rankingsOn s R).card = if R.card = s.leafCount - 1 then s.numRankings else 0 := by
  induction s generalizing R with
  | leaf i =>
    simp only [rankingsOn, Shape.leafCount, Shape.numRankings, Nat.sub_self, card_eq_zero]
    split_ifs <;> simp_all
  | node l r ihl ihr =>
    obtain ⟨hd, hl, hr⟩ := hs
    simp only [rankingsOn]
    have pl := Shape.leafCount_pos l
    have pr := Shape.leafCount_pos r
    split_ifs with hR hc hc
    · set k := R.max' hR
      set E := R.erase k
      have hE : E.card + 1 = R.card := card_erase_add_one (R.max'_mem hR)
      have hinj : Function.Injective
          (fun p : OrientedRankedTree ι × OrientedRankedTree ι => OrientedRankedTree.node k p.1 p.2) := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ h
        simp only [OrientedRankedTree.node.injEq, true_and] at h
        exact Prod.ext h.1 h.2
      rw [card_biUnion]
      · simp_rw [card_image_of_injective _ hinj, card_product, ihl hl, ihr hr]
        rw [Finset.sum_congr rfl (g := fun A => if A.card = l.leafCount - 1 then
            (if E.card = l.leafCount - 1 + (r.leafCount - 1) then l.numRankings * r.numRankings
              else 0) else 0)]
        · have hEc : E.card = l.leafCount - 1 + (r.leafCount - 1) := by
            simp only [Shape.leafCount] at hc; omega
          rw [← sum_filter, sum_const, smul_eq_mul, ← powersetCard_eq_filter, card_powersetCard,
            if_pos hEc, Shape.numRankings, hEc]
          ring
        · intro A hA
          rw [mem_powerset] at hA
          rw [card_sdiff_of_subset hA]
          by_cases h1 : A.card = l.leafCount - 1
          · simp only [h1, if_true]
            by_cases h2 : E.card = l.leafCount - 1 + (r.leafCount - 1)
            · have hle := card_le_card hA
              rw [if_pos (show E.card - (l.leafCount - 1) = r.leafCount - 1 by omega), if_pos h2]
            · have hle := card_le_card hA
              rw [if_neg (show ¬ E.card - (l.leafCount - 1) = r.leafCount - 1 by omega), if_neg h2,
                mul_zero]
          · simp only [h1, if_false, zero_mul]
      · intro A _ B _ hAB
        rw [Function.onFun, disjoint_left]
        intro o hoA hoB
        rw [mem_image] at hoA hoB
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := hoA
        obtain ⟨⟨a', b'⟩, hab', he⟩ := hoB
        simp only [OrientedRankedTree.node.injEq, true_and] at he
        rw [mem_product, mem_rankingsOn hl] at hab hab'
        exact hAB (hab.1.2.2.symm.trans (he.1 ▸ hab'.1.2.2))
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro o ho
      rw [mem_biUnion] at ho
      obtain ⟨A, hA, ho⟩ := ho
      rw [mem_image] at ho
      obtain ⟨⟨a, b⟩, hab, -⟩ := ho
      rw [mem_product] at hab
      obtain ⟨ha, hb⟩ := hab
      have hE : (R.erase (R.max' hR)).card + 1 = R.card := card_erase_add_one (R.max'_mem hR)
      rw [mem_powerset] at hA
      rw [mem_rankingsOn hl] at ha
      rw [mem_rankingsOn hr] at hb
      have e1 := OrientedRankedTree.card_ranks ha.2.1
      have e2 := OrientedRankedTree.card_ranks hb.2.1
      rw [ha.2.2, ← OrientedRankedTree.leafCount_shape, ha.1] at e1
      rw [hb.2.2, ← OrientedRankedTree.leafCount_shape, hb.1] at e2
      rw [card_sdiff_of_subset hA] at e2
      have hle := card_le_card hA
      simp only [Shape.leafCount] at hc
      have hE' : (R.erase (R.max' hR)).card = R.card - 1 := by rw [← hE]; rfl
      rw [hE'] at e2 hle
      omega
    · exfalso
      rw [not_nonempty_iff_eq_empty] at hR
      subst hR
      simp [Shape.leafCount] at hc
      omega
    · rfl

/-! ### The ranked trees of a topology -/

/-- **The ranked trees with the topology of a shape `s` number `numRankings s`.** Each is the
class of exactly one oriented ranked tree of shape `s`. -/
theorem card_rankedTree_topology_ofShape {s : Shape ι} (hs : s.WellFormed) :
    Nat.card {t : RankedTree ι // t.topology = TreeTopology.ofShape s hs} = s.numRankings := by
  set R := Finset.range (s.leafCount - 1)
  have hmem : ∀ o ∈ rankingsOn s R, o.IsRanked ∧ o.clusters = s.clusters := by
    intro o ho
    obtain ⟨hsh, hw, hr⟩ := (mem_rankingsOn hs).1 ho
    refine ⟨⟨hw, by rw [hr, ← OrientedRankedTree.leafCount_shape, hsh]⟩, ?_⟩
    rw [← OrientedRankedTree.clusters_shape, hsh]
  let g : rankingsOn s R → {t : RankedTree ι // t.topology = TreeTopology.ofShape s hs} :=
    fun o => ⟨RankedTree.mk o.1 (hmem o.1 o.2).1,
      TreeTopology.ext (by
        rw [RankedTree.clusters_topology, RankedTree.clusters_mk, TreeTopology.clusters_ofShape]
        exact (hmem o.1 o.2).2)⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨o, ho⟩ ⟨o', ho'⟩ h
      have hi := RankedTree.mk_eq_mk.1 (congrArg Subtype.val h)
      have e : o = o' := OrientedRankedTree.eq_of_iso_of_shape_eq hi
        ((mem_rankingsOn hs).1 ho).2.1
        (((mem_rankingsOn hs).1 ho).1.trans ((mem_rankingsOn hs).1 ho').1.symm)
      exact Subtype.ext e
    · rintro ⟨t, ht⟩
      obtain ⟨o, ho, rfl⟩ := RankedTree.exists_rep t
      have hc : o.clusters = s.clusters := by
        have := congrArg TreeTopology.clusters ht
        rwa [RankedTree.clusters_topology, RankedTree.clusters_mk,
          TreeTopology.clusters_ofShape] at this
      obtain ⟨o', hi, hsh⟩ := OrientedRankedTree.exists_iso_shape ho.1 hs hc
      have hw' := hi.wellFormed ho.1
      have hl : o'.leafCount = s.leafCount := by rw [← OrientedRankedTree.leafCount_shape, hsh]
      have hm : o' ∈ rankingsOn s R := by
        refine (mem_rankingsOn hs).2 ⟨hsh, hw', ?_⟩
        rw [hi.ranks_eq, ho.2, ← hi.leafCount_eq, hl]
      exact ⟨⟨o', hm⟩, Subtype.ext (RankedTree.mk_eq_mk.2 hi.symm)⟩
  rw [← Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_rankingsOn hs, if_pos (Finset.card_range _)]

/-- **The hook-length formula for ranked trees.** The number of ranked trees with the topology `T`
on `n` tips, times the product of `|C| - 1` over the clusters `C` of `T` with at least two tips
(the interior vertices, `|C| - 1` being the number of interior vertices at or below), is
`(n - 1)!`. -/
theorem card_rankedTree_topology_mul (T : TreeTopology ι) :
    Nat.card {t : RankedTree ι // t.topology = T} *
      ∏ C ∈ T.clusters.filter (fun C => 2 ≤ C.card), (C.card - 1)
      = (T.tips.card - 1).factorial := by
  obtain ⟨s, hs, rfl⟩ := TreeTopology.exists_shape T
  rw [card_rankedTree_topology_ofShape hs, TreeTopology.clusters_ofShape, ← Shape.hookProd_eq hs,
    Shape.numRankings_mul_hookProd, TreeTopology.tips_ofShape, Shape.card_tips hs]

/-- **The number of ranked trees with the topology `T`** on `n` tips is `(n - 1)!` divided by the
product of `|C| - 1` over the clusters `C` of `T` with at least two tips. -/
@[cites knuth1973 steel2016
  "the number of rankings of a rooted topology is `(n - 1)!` over the product of the hook \
  lengths"
  "the hook-length formula for the linear extensions of a rooted tree, applied to its interior \
  vertices"]
theorem card_rankedTree_topology (T : TreeTopology ι) :
    Nat.card {t : RankedTree ι // t.topology = T}
      = (T.tips.card - 1).factorial /
          ∏ C ∈ T.clusters.filter (fun C => 2 ≤ C.card), (C.card - 1) := by
  have hpos : 0 < ∏ C ∈ T.clusters.filter (fun C => 2 ≤ C.card), (C.card - 1) :=
    Finset.prod_pos fun C hC => by have := (mem_filter.1 hC).2; omega
  exact (Nat.div_eq_of_eq_mul_left hpos (card_rankedTree_topology_mul T).symm).symm

end PhyloLean
