import PhyloLean.BirthDeath.Forward.Orient
import PhyloLean.BirthDeath.SampledAncestors

/-!
# Orientations that put the sampled ancestors on the left

A planar tree read as a pair of orderings (`ofPair`, `Orient.lean`) has its leaves at positions
`0, …, n` and its interior vertices, the gaps, at positions `0, …, n - 1`, gap `k` between the
leaves `k` and `k + 1`; the gap of larger rank is the higher one. The parent of a leaf is the lower
of the two gaps next to it, so the leaf at position `i` is the left child of its parent exactly when
it has a gap on its right that is lower than the gap on its left, if any. A sampled ancestor is a
tip that must be the left child of its parent. Of the `2 ^ n` orientations of a ranked tree, those
that put every tip of `A` on the left number `2 ^ (n - |A|)` when no two tips of `A` share a
parent, one free choice at each vertex without a child in `A`, and there are none otherwise.

| Object | Meaning |
|---|---|
| `AncLeft p A` | in the pair of orderings `p`, every tip of `A` is the left child of its parent |
| `RightLeaf a o` | the tip `a` is the right child of its parent in the oriented tree `o` |
| `NoRightAnc A o` | no tip of `A` is the right child of its parent |
| `AncLeaf A o` | `o` is a single tip, and it is in `A` |
| `tipParentRank o a` | the rank of the parent of the tip `a`: the smallest rank of a vertex above `a` |
| `leftCount A o` | the number of orientations of `o` in which no tip of `A` is a right child |

| Theorem | Statement |
|---|---|
| `tipParentRank_node_left`, `tipParentRank_node_right` | the parent of a tip is the root if the tip is a child of the root, and its parent in the child otherwise |
| `rightLeaf_iff` | the leaf at position `i` is a right child exactly when `i > 0` and the gap on its left is lower than the gap on its right, if any |
| `tipParentRank_eq_of_pos` | the parent of a leaf whose right gap is lower than its left gap is the right gap |
| `ncard_iso_noRightAnc` | the orientations with no tip of `A` on the right number `leftCount A o` |
| `leftCount_ne_zero_iff`, `leftCount_mul` | `leftCount` is not zero exactly when no two tips of `A` share a parent, and then it is `2 ^ (n - 1 - |A|)` |
| `leftCount_eq_of_isRanked` | a ranked tree on all the tips has `2 ^ (n - |A|)` orientations with `A` on the left if it carries `A`, and none otherwise |
| `ancLeft_iff` | `AncLeft p A` says that no tip of `A` is a right child in `ofPair p` |
| `parentRank_rankedOfPair` | **the parent of a left child is the gap on its right** |
| `card_ancLeft_rankedOfPair_eq` | a ranked tree that carries `A` comes from `2 ^ (n - |A|)` pairs of orderings with `A` on the left, the others from none |
| `sum_rankedOfPair_ancLeft` | **summing over the pairs of orderings with `A` on the left counts each ranked tree that carries `A` `2 ^ (n - |A|)` times** |
-/

open Finset

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace OrientedRankedTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-! ### The parent of a tip -/

/-- The rank of the parent of the tip `a` of an oriented tree: the smallest rank of an interior
vertex above `a`, and `0` if the tree is the single tip. -/
noncomputable def tipParentRank (o : OrientedRankedTree ι) (a : ι) : ℕ :=
  mergeRank o.rankedClusters a a

theorem aboveRanks_subset_ranks {o : OrientedRankedTree ι} {a : ι} {j : ℕ}
    (hj : j ∈ aboveRanks o.rankedClusters a a) : j ∈ o.ranks := by
  obtain ⟨B, hB, -, -⟩ := mem_aboveRanks.1 hj
  exact mem_ranks_of_mem_rankedClusters hB

/-- The vertices above a tip of the left child are the root and the vertices above it in the left
child. -/
theorem aboveRanks_node_left {k : ℕ} {l r : OrientedRankedTree ι} (ht : WellFormed (node k l r))
    {a : ι} (ha : a ∈ l.tips) :
    aboveRanks (node k l r).rankedClusters a a = insert k (aboveRanks l.rankedClusters a a) := by
  obtain ⟨hd, -, -, -, -, -⟩ := ht
  ext j
  rw [Finset.mem_insert, mem_aboveRanks, mem_aboveRanks]
  constructor
  · rintro ⟨B, hB, haB, -⟩
    simp only [rankedClusters, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq] at hB
    rcases hB with ⟨-, rfl⟩ | hB | hB
    · exact Or.inl rfl
    · exact Or.inr ⟨B, hB, haB, haB⟩
    · exact absurd (subset_tips_of_mem_rankedClusters hB haB) (Finset.disjoint_left.1 hd ha)
  · rintro (rfl | ⟨B, hB, haB, -⟩)
    · exact ⟨_, root_mem_rankedClusters j l r, Finset.mem_union_left _ ha, Finset.mem_union_left _ ha⟩
    · exact ⟨B, mem_rankedClusters_left r hB, haB, haB⟩

/-- Swapping the children of the root does not change the parents of the tips. -/
theorem tipParentRank_swap (k : ℕ) (l r : OrientedRankedTree ι) (a : ι) :
    tipParentRank (node k l r) a = tipParentRank (node k r l) a := by
  unfold tipParentRank
  rw [(Iso.swap k (Iso.refl l) (Iso.refl r)).rankedClusters_eq]

theorem tipParentRank_mem_aboveRanks {o : OrientedRankedTree ι} {a : ι}
    (hne : (aboveRanks o.rankedClusters a a).Nonempty) :
    tipParentRank o a ∈ aboveRanks o.rankedClusters a a := by
  unfold tipParentRank mergeRank
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_mem _ hne

theorem tipParentRank_le {o : OrientedRankedTree ι} {a : ι} {j : ℕ}
    (hj : j ∈ aboveRanks o.rankedClusters a a) : tipParentRank o a ≤ j := by
  have hne : (aboveRanks o.rankedClusters a a).Nonempty := ⟨j, hj⟩
  unfold tipParentRank mergeRank
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ hj

/-- **The parent of a tip of the left child**: the root if the left child is that tip, and
otherwise its parent in the left child, which is a vertex of the left child. -/
theorem tipParentRank_node_left {k : ℕ} {l r : OrientedRankedTree ι} (ht : WellFormed (node k l r))
    {a : ι} (ha : a ∈ l.tips) :
    (l = leaf a ∧ tipParentRank (node k l r) a = k) ∨
      (tipParentRank (node k l r) a = tipParentRank l a ∧ tipParentRank l a ∈ l.ranks) := by
  have hins := aboveRanks_node_left ht ha
  have hk : k ∈ aboveRanks (node k l r).rankedClusters a a := by
    rw [hins]; exact Finset.mem_insert_self _ _
  have hmem := tipParentRank_mem_aboveRanks ⟨k, hk⟩
  obtain ⟨-, hlk, -, -, -, -⟩ := ht
  cases l with
  | leaf i =>
    left
    rw [tips_leaf, Finset.mem_singleton] at ha
    subst ha
    refine ⟨rfl, ?_⟩
    have he : aboveRanks (leaf a : OrientedRankedTree ι).rankedClusters a a = ∅ := by
      simp [aboveRanks, rankedClusters]
    rw [hins, he] at hmem
    simpa using hmem
  | node k' l' r' =>
    right
    have hm : tipParentRank (node k' l' r') a ∈ aboveRanks (node k' l' r').rankedClusters a a :=
      tipParentRank_mem_aboveRanks
        ⟨k', mem_aboveRanks.2 ⟨_, root_mem_rankedClusters k' l' r', ha, ha⟩⟩
    refine ⟨le_antisymm (tipParentRank_le (by rw [hins]; exact Finset.mem_insert_of_mem hm)) ?_,
      aboveRanks_subset_ranks hm⟩
    rw [hins, Finset.mem_insert] at hmem
    rcases hmem with h | h
    · rw [h]; exact (hlk _ (aboveRanks_subset_ranks hm)).le
    · exact tipParentRank_le h

/-- **The parent of a tip of the right child.** -/
theorem tipParentRank_node_right {k : ℕ} {l r : OrientedRankedTree ι} (ht : WellFormed (node k l r))
    {a : ι} (ha : a ∈ r.tips) :
    (r = leaf a ∧ tipParentRank (node k l r) a = k) ∨
      (tipParentRank (node k l r) a = tipParentRank r a ∧ tipParentRank r a ∈ r.ranks) := by
  rw [tipParentRank_swap]
  exact tipParentRank_node_left ((Iso.swap k (Iso.refl l) (Iso.refl r)).wellFormed ht) ha

/-- The parent of a tip of a tree that is not a single tip is a vertex of the tree. -/
theorem tipParentRank_mem_ranks {k : ℕ} {l r : OrientedRankedTree ι} (ht : WellFormed (node k l r))
    {a : ι} (ha : a ∈ (node k l r).tips) : tipParentRank (node k l r) a ∈ (node k l r).ranks := by
  rw [tips_node, Finset.mem_union] at ha
  rw [ranks, Finset.mem_insert, Finset.mem_union]
  rcases ha with ha | ha
  · rcases tipParentRank_node_left ht ha with ⟨-, h⟩ | ⟨h, hm⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (h ▸ hm))
  · rcases tipParentRank_node_right ht ha with ⟨-, h⟩ | ⟨h, hm⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (h ▸ hm))

/-! ### Right children -/

/-- The tip `a` is the right child of its parent. -/
def RightLeaf (a : ι) : OrientedRankedTree ι → Prop
  | leaf _ => False
  | node _ l r => r = leaf a ∨ RightLeaf a l ∨ RightLeaf a r

/-- No tip of `A` is the right child of its parent. -/
def NoRightAnc (A : Finset ι) (o : OrientedRankedTree ι) : Prop := ∀ a ∈ A, ¬ RightLeaf a o

/-- The tree is a single tip, which is in `A`. -/
def AncLeaf (A : Finset ι) (o : OrientedRankedTree ι) : Prop := ∃ a ∈ A, o = leaf a

theorem RightLeaf.mem_tips {a : ι} {o : OrientedRankedTree ι} (h : RightLeaf a o) : a ∈ o.tips := by
  induction o with
  | leaf i => exact h.elim
  | node k l r ihl ihr =>
    rw [tips_node, Finset.mem_union]
    rcases h with rfl | h | h
    · exact Or.inr (by simp)
    · exact Or.inl (ihl h)
    · exact Or.inr (ihr h)

theorem noRightAnc_leaf (A : Finset ι) (i : ι) : NoRightAnc A (leaf i) := fun _ _ h => h

theorem noRightAnc_node (A : Finset ι) (k : ℕ) (l r : OrientedRankedTree ι) :
    NoRightAnc A (node k l r) ↔ ¬ AncLeaf A r ∧ NoRightAnc A l ∧ NoRightAnc A r := by
  constructor
  · intro h
    exact ⟨fun ⟨a, ha, e⟩ => h a ha (Or.inl e), fun a ha h' => h a ha (Or.inr (Or.inl h')),
      fun a ha h' => h a ha (Or.inr (Or.inr h'))⟩
  · rintro ⟨h1, h2, h3⟩ a ha (e | h' | h')
    · exact h1 ⟨a, ha, e⟩
    · exact h2 a ha h'
    · exact h3 a ha h'

theorem Iso.ancLeaf_iff {A : Finset ι} {o o' : OrientedRankedTree ι} (h : Iso o o') :
    AncLeaf A o' ↔ AncLeaf A o := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    cases h
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    cases h
    exact ⟨a, ha, rfl⟩

/-! ### Counting the orientations -/

open Classical in
/-- The number of orientations in which no tip of `A` is a right child: at each vertex, the
children can be in either order, except that a child that is a tip of `A` must be on the left. -/
noncomputable def leftCount (A : Finset ι) : OrientedRankedTree ι → ℕ
  | leaf _ => 1
  | node _ l r => ((if AncLeaf A r then 0 else 1) + (if AncLeaf A l then 0 else 1)) *
      (leftCount A l * leftCount A r)

/-- **The orientations of a tree with no tip of `A` on the right number `leftCount A o`.** -/
theorem ncard_iso_noRightAnc (A : Finset ι) {o : OrientedRankedTree ι} (ho : WellFormed o) :
    {o' | Iso o o' ∧ NoRightAnc A o'}.ncard = leftCount A o := by
  classical
  have hfin : ∀ {t : OrientedRankedTree ι}, WellFormed t → {t' | Iso t t' ∧ NoRightAnc A t'}.Finite :=
    fun ht => (finite_ncard_isoClass ht).1.subset fun _ h => h.1
  induction o with
  | leaf i =>
    have : {o' | Iso (leaf i) o' ∧ NoRightAnc A o'} = {leaf i} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h, -⟩; cases h; rfl
      · rintro rfl; exact ⟨Iso.leaf i, noRightAnc_leaf A i⟩
    rw [this, Set.ncard_singleton]; rfl
  | node k l r ihl ihr =>
    obtain ⟨hd, -, -, -, hl, hr⟩ := ho
    set Sl := {t | Iso l t ∧ NoRightAnc A t} with hSl
    set Sr := {t | Iso r t ∧ NoRightAnc A t} with hSr
    have fl : Sl.Finite := hfin hl
    have fr : Sr.Finite := hfin hr
    let f1 : OrientedRankedTree ι × OrientedRankedTree ι → OrientedRankedTree ι := fun p => node k p.1 p.2
    let f2 : OrientedRankedTree ι × OrientedRankedTree ι → OrientedRankedTree ι := fun p => node k p.2 p.1
    have hf1 : Function.Injective f1 := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [f1, node.injEq, true_and] at h
      exact Prod.ext h.1 h.2
    have hf2 : Function.Injective f2 := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [f2, node.injEq, true_and] at h
      exact Prod.ext h.2 h.1
    set T1 : Set (OrientedRankedTree ι) := if AncLeaf A r then ∅ else f1 '' (Sl ×ˢ Sr) with hT1
    set T2 : Set (OrientedRankedTree ι) := if AncLeaf A l then ∅ else f2 '' (Sl ×ˢ Sr) with hT2
    have hfin12 : (Sl ×ˢ Sr).Finite := fl.prod fr
    have hT1f : T1.Finite := by
      rw [hT1]; split_ifs
      · exact Set.finite_empty
      · exact hfin12.image _
    have hT2f : T2.Finite := by
      rw [hT2]; split_ifs
      · exact Set.finite_empty
      · exact hfin12.image _
    have hT1s : T1 ⊆ f1 '' (Sl ×ˢ Sr) := by
      rw [hT1]; split_ifs
      · exact Set.empty_subset _
      · exact subset_rfl
    have hT2s : T2 ⊆ f2 '' (Sl ×ˢ Sr) := by
      rw [hT2]; split_ifs
      · exact Set.empty_subset _
      · exact subset_rfl
    have hset : {o' | Iso (node k l r) o' ∧ NoRightAnc A o'} = T1 ∪ T2 := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨h, hP⟩
        cases h with
        | node _ h1 h2 =>
          rw [noRightAnc_node] at hP
          left
          have hc : ¬ AncLeaf A r := fun hc => hP.1 (h2.ancLeaf_iff.2 hc)
          simp only [hT1, hc, ↓reduceIte]
          exact ⟨(_, _), ⟨⟨h1, hP.2.1⟩, ⟨h2, hP.2.2⟩⟩, rfl⟩
        | swap _ h1 h2 =>
          rw [noRightAnc_node] at hP
          right
          have hc : ¬ AncLeaf A l := fun hc => hP.1 (h1.ancLeaf_iff.2 hc)
          simp only [hT2, hc, ↓reduceIte]
          exact ⟨(_, _), ⟨⟨h1, hP.2.2⟩, ⟨h2, hP.2.1⟩⟩, rfl⟩
      · rintro (h | h)
        · rw [hT1] at h
          split_ifs at h with hc
          · exact h.elim
          · obtain ⟨⟨a, b⟩, ⟨⟨ha, hPa⟩, ⟨hb, hPb⟩⟩, rfl⟩ := h
            exact ⟨Iso.node k ha hb,
              (noRightAnc_node A k a b).2 ⟨fun h' => hc (hb.ancLeaf_iff.1 h'), hPa, hPb⟩⟩
        · rw [hT2] at h
          split_ifs at h with hc
          · exact h.elim
          · obtain ⟨⟨a, b⟩, ⟨⟨ha, hPa⟩, ⟨hb, hPb⟩⟩, rfl⟩ := h
            exact ⟨Iso.swap k ha hb,
              (noRightAnc_node A k b a).2 ⟨fun h' => hc (ha.ancLeaf_iff.1 h'), hPb, hPa⟩⟩
    have hdisj : Disjoint T1 T2 := by
      refine Set.disjoint_of_subset hT1s hT2s ?_
      rw [Set.disjoint_left]
      rintro _ ⟨⟨a, b⟩, ⟨⟨ha, -⟩, -⟩, rfl⟩ ⟨⟨a', b'⟩, ⟨-, ⟨hb', -⟩⟩, h⟩
      simp only [f1, f2, node.injEq, true_and] at h
      have h1 : tips a = tips l := Iso.tips_eq ha
      have h2 : tips b' = tips r := Iso.tips_eq hb'
      rw [h.1] at h2
      have h3 : tips l = tips r := h1.symm.trans h2
      obtain ⟨x, hx⟩ := tips_nonempty l
      exact Finset.disjoint_left.1 hd hx (h3 ▸ hx)
    have hc1 : T1.ncard = (if AncLeaf A r then 0 else 1) * (leftCount A l * leftCount A r) := by
      rw [hT1]; split_ifs
      · rw [Set.ncard_empty, zero_mul]
      · rw [Set.ncard_image_of_injective _ hf1, Set.ncard_prod, ihl hl, ihr hr, one_mul]
    have hc2 : T2.ncard = (if AncLeaf A l then 0 else 1) * (leftCount A l * leftCount A r) := by
      rw [hT2]; split_ifs
      · rw [Set.ncard_empty, zero_mul]
      · rw [Set.ncard_image_of_injective _ hf2, Set.ncard_prod, ihl hl, ihr hr, one_mul]
    rw [hset, Set.ncard_union_eq hdisj hT1f hT2f, hc1, hc2, leftCount, add_mul]

theorem leftCount_node_ne_zero (A : Finset ι) (k : ℕ) (l r : OrientedRankedTree ι) :
    leftCount A (node k l r) ≠ 0 ↔
      ¬ (AncLeaf A l ∧ AncLeaf A r) ∧ leftCount A l ≠ 0 ∧ leftCount A r ≠ 0 := by
  rw [leftCount]
  by_cases hl : AncLeaf A l <;> by_cases hr : AncLeaf A r <;> simp [hl, hr]

/-- **There is an orientation with `A` on the left exactly when no two tips of `A` have the same
parent.** -/
theorem leftCount_ne_zero_iff (A : Finset ι) {o : OrientedRankedTree ι} (ho : WellFormed o) :
    leftCount A o ≠ 0 ↔ Set.InjOn (tipParentRank o) ↑(A ∩ o.tips) := by
  induction o with
  | leaf i =>
    refine iff_of_true (by simp [leftCount]) ?_
    intro a ha b hb _
    simp only [tips_leaf, Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe,
      Finset.mem_singleton] at ha hb
    rw [ha.2, hb.2]
  | node k l r ihl ihr =>
    have ho' := ho
    obtain ⟨hd, hlk, hrk, hdr, hl, hr⟩ := ho
    have hleafl : ∀ {a b : ι}, l = leaf a → b ∈ l.tips → b = a := by
      rintro a b rfl hb; simpa using hb
    have hleafr : ∀ {a b : ι}, r = leaf a → b ∈ r.tips → b = a := by
      rintro a b rfl hb; simpa using hb
    rw [leftCount_node_ne_zero, ihl hl, ihr hr]
    constructor
    · rintro ⟨hnot, injl, injr⟩
      have cross : ∀ a b : ι, a ∈ A → b ∈ A → a ∈ l.tips → b ∈ r.tips →
          tipParentRank (node k l r) a = tipParentRank (node k l r) b → False := by
        intro a b haA hbA ha hb hab
        rcases tipParentRank_node_left ho' ha with ⟨e, h⟩ | ⟨h, hm⟩ <;>
          rcases tipParentRank_node_right ho' hb with ⟨e', h'⟩ | ⟨h', hm'⟩
        · exact hnot ⟨⟨a, haA, e⟩, ⟨b, hbA, e'⟩⟩
        · rw [h, h'] at hab; exact lt_irrefl _ (hrk k (hab ▸ hm'))
        · rw [h, h'] at hab; exact lt_irrefl _ (hlk k (hab ▸ hm))
        · rw [h, h'] at hab
          exact Finset.disjoint_left.1 hdr hm (hab ▸ hm')
      intro a ha b hb hab
      simp only [tips_node, Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe,
        Finset.mem_union] at ha hb
      obtain ⟨haA, ha⟩ := ha
      obtain ⟨hbA, hb⟩ := hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rcases tipParentRank_node_left ho' ha with ⟨e, -⟩ | ⟨h, -⟩
        · exact (hleafl e hb).symm
        · rcases tipParentRank_node_left ho' hb with ⟨e', -⟩ | ⟨h', -⟩
          · exact hleafl e' ha
          · rw [h, h'] at hab
            exact injl (by simp [haA, ha]) (by simp [hbA, hb]) hab
      · exact (cross a b haA hbA ha hb hab).elim
      · exact (cross b a hbA haA hb ha hab.symm).elim
      · rcases tipParentRank_node_right ho' ha with ⟨e, -⟩ | ⟨h, -⟩
        · exact (hleafr e hb).symm
        · rcases tipParentRank_node_right ho' hb with ⟨e', -⟩ | ⟨h', -⟩
          · exact hleafr e' ha
          · rw [h, h'] at hab
            exact injr (by simp [haA, ha]) (by simp [hbA, hb]) hab
    · intro inj
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨⟨a, haA, rfl⟩, ⟨b, hbA, rfl⟩⟩
        have ha : a ∈ (leaf a : OrientedRankedTree ι).tips := by simp
        have hb : b ∈ (leaf b : OrientedRankedTree ι).tips := by simp
        rcases tipParentRank_node_left ho' ha with ⟨-, h⟩ | ⟨-, hm⟩
        · rcases tipParentRank_node_right ho' hb with ⟨-, h'⟩ | ⟨-, hm'⟩
          · have hab : a = b := inj (by simp [haA]) (by simp [hbA]) (h.trans h'.symm)
            subst hab
            exact Finset.disjoint_left.1 hd ha hb
          · simp [ranks] at hm'
        · simp [ranks] at hm
      · intro a ha b hb hab
        simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at ha hb
        rcases tipParentRank_node_left ho' ha.2 with ⟨e, -⟩ | ⟨h, -⟩
        · exact (hleafl e hb.2).symm
        · rcases tipParentRank_node_left ho' hb.2 with ⟨e', -⟩ | ⟨h', -⟩
          · exact hleafl e' ha.2
          · exact inj (by simp [ha.1, ha.2]) (by simp [hb.1, hb.2]) (by rw [h, h', hab])
      · intro a ha b hb hab
        simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at ha hb
        rcases tipParentRank_node_right ho' ha.2 with ⟨e, -⟩ | ⟨h, -⟩
        · exact (hleafr e hb.2).symm
        · rcases tipParentRank_node_right ho' hb.2 with ⟨e', -⟩ | ⟨h', -⟩
          · exact hleafr e' ha.2
          · exact inj (by simp [ha.1, ha.2]) (by simp [hb.1, hb.2]) (by rw [h, h', hab])

open Classical in
/-- **The number of orientations with `A` on the left**, when there is one: every vertex has two
orders of its children, except the parents of the tips of `A`. A single tip of `A` is the one
case in which a tip of `A` is not below a vertex of the tree. -/
theorem leftCount_mul (A : Finset ι) {o : OrientedRankedTree ι} (ho : WellFormed o)
    (h0 : leftCount A o ≠ 0) :
    leftCount A o * 2 ^ (A ∩ o.tips).card
      = 2 ^ (leafCount o - 1) * (if AncLeaf A o then 2 else 1) := by
  induction o with
  | leaf i =>
    by_cases hi : i ∈ A
    · have h1 : A ∩ {i} = {i} := Finset.inter_singleton_of_mem hi
      have h2 : AncLeaf A (leaf i) := ⟨i, hi, rfl⟩
      simp [h1, h2, leftCount, leafCount]
    · have h1 : A ∩ {i} = ∅ := Finset.inter_singleton_of_notMem hi
      have h2 : ¬ AncLeaf A (leaf i) := by
        rintro ⟨a, ha, e⟩
        rw [leaf.injEq] at e
        exact hi (e ▸ ha)
      simp [h1, h2, leftCount, leafCount]
  | node k l r ihl ihr =>
    obtain ⟨hd, -, -, -, hl, hr⟩ := ho
    obtain ⟨hnot, hl0, hr0⟩ := (leftCount_node_ne_zero A k l r).1 h0
    have hn : ¬ AncLeaf A (node k l r) := by rintro ⟨a, -, e⟩; cases e
    have hcard : (A ∩ (node k l r).tips).card = (A ∩ l.tips).card + (A ∩ r.tips).card := by
      rw [tips_node, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
      exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hd)
    obtain ⟨a, ha⟩ : ∃ a, leafCount l = a + 1 := ⟨leafCount l - 1, by have := leafCount_pos l; omega⟩
    obtain ⟨b, hb⟩ : ∃ b, leafCount r = b + 1 := ⟨leafCount r - 1, by have := leafCount_pos r; omega⟩
    have el := ihl hl hl0
    have er := ihr hr hr0
    rw [ha, Nat.add_sub_cancel] at el
    rw [hb, Nat.add_sub_cancel] at er
    have hnode : leafCount (node k l r) - 1 = a + b + 1 := by
      change leafCount l + leafCount r - 1 = _; omega
    rw [hcard, hnode, ite_eq_right hn, leftCount, pow_add]
    calc ((if AncLeaf A r then 0 else 1) + if AncLeaf A l then 0 else 1) *
          (leftCount A l * leftCount A r) * (2 ^ (A ∩ l.tips).card * 2 ^ (A ∩ r.tips).card)
        = ((if AncLeaf A r then 0 else 1) + if AncLeaf A l then 0 else 1) *
          ((leftCount A l * 2 ^ (A ∩ l.tips).card) * (leftCount A r * 2 ^ (A ∩ r.tips).card)) := by
          ring
      _ = 2 ^ (a + b + 1) * 1 := by
          rw [el, er]
          by_cases h1 : AncLeaf A l <;> by_cases h2 : AncLeaf A r
          · exact absurd ⟨h1, h2⟩ hnot
          · simp only [h1, h2, ↓reduceIte]; ring
          · simp only [h1, h2, ↓reduceIte]; ring
          · simp only [h1, h2, ↓reduceIte]; ring

open Classical in
/-- **A ranked tree on all the tips that carries `A` has `2 ^ (n - |A|)` orientations with `A` on
the left; one that does not carry `A` has none.** -/
theorem leftCount_eq_of_isRanked (hn : Fintype.card ι = n + 1) (A : Finset ι)
    {o : OrientedRankedTree ι} (ho : o.IsRanked) (hu : o.tips = Finset.univ) :
    (if AncLeaf A o then 0 else leftCount A o)
      = if FitsAncestors (RankedTree.mk o ho) A then 2 ^ (n - A.card) else 0 := by
  have hlc : leafCount o = n + 1 := by rw [← card_tips ho.1, hu, Finset.card_univ, hn]
  have hpr : ∀ a, parentRank (RankedTree.mk o ho) a = tipParentRank o a := fun _ => rfl
  cases o with
  | leaf i =>
    have hn0 : n = 0 := by simpa [leafCount] using hlc.symm
    subst hn0
    by_cases hi : i ∈ A
    · have h2 : AncLeaf A (leaf i) := ⟨i, hi, rfl⟩
      have h3 : ¬ FitsAncestors (RankedTree.mk (leaf i) ho) A := by
        intro h
        have := h.1 i hi
        omega
      rw [ite_eq_left h2, ite_eq_right h3]
    · have h2 : ¬ AncLeaf A (leaf i) := by
        rintro ⟨a, ha, e⟩
        rw [leaf.injEq] at e
        exact hi (e ▸ ha)
      have hA : A = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
        have : a ∈ (leaf i : OrientedRankedTree ι).tips := hu ▸ Finset.mem_univ a
        rw [tips_leaf, Finset.mem_singleton] at this
        exact hi (this ▸ ha)
      subst hA
      rw [ite_eq_right h2, ite_eq_left (fitsAncestors_empty _)]
      rfl
  | node k l r =>
    have h2 : ¬ AncLeaf A (node k l r) := by rintro ⟨a, -, e⟩; cases e
    have hfit : FitsAncestors (RankedTree.mk (node k l r) ho) A ↔ leftCount A (node k l r) ≠ 0 := by
      rw [leftCount_ne_zero_iff A ho.1, hu, Finset.inter_univ]
      constructor
      · intro h a ha b hb hab
        exact h.2 ha hb hab
      · intro h
        refine ⟨fun a _ => ?_, fun a ha b hb hab => h ha hb hab⟩
        rw [hpr, hn, Nat.add_sub_cancel]
        have := tipParentRank_mem_ranks ho.1 (a := a) (hu ▸ Finset.mem_univ a)
        rw [ho.2, hlc, Nat.add_sub_cancel, Finset.mem_range] at this
        exact this
    rw [ite_eq_right h2]
    by_cases h0 : leftCount A (node k l r) = 0
    · rw [ite_eq_right (fun h => hfit.1 h h0), h0]
    · rw [ite_eq_left (hfit.2 h0)]
      have hm := leftCount_mul A ho.1 h0
      rw [hu, Finset.inter_univ, hlc, Nat.add_sub_cancel, ite_eq_right h2, mul_one] at hm
      have hle : A.card ≤ n :=
        (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (Dvd.intro_left _ hm)
      refine Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < 2) A.card) ?_
      rw [hm, ← pow_add, Nat.sub_add_cancel hle]

/-! ### Right children by position -/

theorem getElem?_leaves_node_of_lt (k : ℕ) (l r : OrientedRankedTree ι) {i : ℕ}
    (h : i < (inorder l).length + 1) : (leaves (node k l r))[i]? = (leaves l)[i]? :=
  List.getElem?_append_left (by rw [length_leaves]; exact h)

theorem getElem?_leaves_node_add (k : ℕ) (l r : OrientedRankedTree ι) (j : ℕ) :
    (leaves (node k l r))[(inorder l).length + 1 + j]? = (leaves r)[j]? := by
  rw [leaves, List.getElem?_append_right (by rw [length_leaves]; omega), length_leaves]
  congr 1
  omega

theorem getElem?_inorder_node_of_lt (k : ℕ) (l r : OrientedRankedTree ι) {i : ℕ}
    (h : i < (inorder l).length) : (inorder (node k l r))[i]? = (inorder l)[i]? :=
  List.getElem?_append_left h

theorem getElem?_inorder_node_self (k : ℕ) (l r : OrientedRankedTree ι) :
    (inorder (node k l r))[(inorder l).length]? = some k := by
  simp [inorder]

theorem getElem?_inorder_node_add (k : ℕ) (l r : OrientedRankedTree ι) (j : ℕ) :
    (inorder (node k l r))[(inorder l).length + 1 + j]? = (inorder r)[j]? := by
  rw [inorder, List.getElem?_append_right (by omega)]
  have : (inorder l).length + 1 + j - (inorder l).length = j + 1 := by omega
  rw [this, List.getElem?_cons_succ]

theorem mem_tips_of_getElem?_leaves {o : OrientedRankedTree ι} {i : ℕ} {a : ι}
    (h : (leaves o)[i]? = some a) : a ∈ o.tips :=
  (mem_leaves o a).1 (List.mem_of_getElem? h)

theorem mem_ranks_of_getElem?_inorder {o : OrientedRankedTree ι} {i x : ℕ}
    (h : (inorder o)[i]? = some x) : x ∈ o.ranks :=
  (mem_inorder o x).1 (List.mem_of_getElem? h)

/-- A tree without interior vertices is a single tip. -/
theorem eq_leaf_of_inorder_length {o : OrientedRankedTree ι} {a : ι} (h : (inorder o).length = 0)
    (ha : (leaves o)[0]? = some a) : o = leaf a := by
  cases o with
  | leaf c => simp only [leaves, List.getElem?_cons_zero, Option.some.injEq] at ha; rw [ha]
  | node k l r => simp [inorder] at h

/-- **A right child by position.** The leaf at position `i` is the right child of its parent
exactly when it is not the first leaf and the gap on its left is lower than the gap on its right,
if there is one. -/
theorem rightLeaf_iff {o : OrientedRankedTree ι} (ho : WellFormed o) {i : ℕ} {a : ι}
    (ha : (leaves o)[i]? = some a) :
    RightLeaf a o ↔ 0 < i ∧
      ∀ x y, (inorder o)[i]? = some x → (inorder o)[i - 1]? = some y → y < x := by
  induction o generalizing i with
  | leaf c =>
    rcases i with _ | i
    · simp [RightLeaf]
    · simp [leaves] at ha
  | node k l r ihl ihr =>
    obtain ⟨hd, hlk, hrk, -, hl, hr⟩ := ho
    change (r = leaf a ∨ RightLeaf a l ∨ RightLeaf a r) ↔ _
    rcases lt_or_ge i ((inorder l).length + 1) with h | h
    · rw [getElem?_leaves_node_of_lt k l r h] at ha
      have hal := mem_tips_of_getElem?_leaves ha
      have har : a ∉ r.tips := Finset.disjoint_left.1 hd hal
      have h1 : r ≠ leaf a := by rintro rfl; exact har (by simp)
      have h2 : ¬ RightLeaf a r := fun h' => har h'.mem_tips
      rw [or_iff_right h1, or_iff_left h2, ihl hl ha]
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
      · rw [getElem?_inorder_node_of_lt k l r h',
          getElem?_inorder_node_of_lt k l r (show i - 1 < _ by omega)]
      · rw [getElem?_inorder_node_self]
        refine and_congr_right fun hpos => ?_
        constructor
        · intro _ x y hx hy
          rw [getElem?_inorder_node_of_lt k l r (by omega)] at hy
          rw [Option.some.injEq] at hx
          exact hx ▸ hlk y (mem_ranks_of_getElem?_inorder hy)
        · intro _ x y hx
          rw [List.getElem?_eq_none (le_refl _)] at hx
          cases hx
    · obtain ⟨j, rfl⟩ : ∃ j, i = (inorder l).length + 1 + j := ⟨i - ((inorder l).length + 1), by omega⟩
      rw [getElem?_leaves_node_add] at ha
      have har := mem_tips_of_getElem?_leaves ha
      have hal : a ∉ l.tips := Finset.disjoint_right.1 hd har
      have h2 : ¬ RightLeaf a l := fun h' => hal h'.mem_tips
      rw [or_iff_right h2, getElem?_inorder_node_add,
        ihr hr ha]
      rcases j with _ | j
      · rw [Nat.add_zero, Nat.add_sub_cancel, getElem?_inorder_node_self]
        simp only [lt_self_iff_false, false_and, or_false, Nat.succ_pos, true_and,
          Option.some.injEq]
        constructor
        · rintro rfl x y hx
          simp [inorder] at hx
        · intro hxy
          refine eq_leaf_of_inorder_length ?_ ha
          by_contra hne
          obtain ⟨x, hx⟩ : ∃ x, (inorder r)[0]? = some x :=
            ⟨_, List.getElem?_eq_getElem (Nat.pos_of_ne_zero hne)⟩
          exact lt_asymm (hxy x k hx rfl) (hrk x (mem_ranks_of_getElem?_inorder hx))
      · have h1 : r ≠ leaf a := by
          rintro rfl
          simp [leaves] at ha
        have e : (inorder l).length + 1 + (j + 1) - 1 = (inorder l).length + 1 + j := by omega
        rw [or_iff_right h1, e, getElem?_inorder_node_add, Nat.add_sub_cancel]
        simp

/-- **The parent of a left child by position.** If the gap on the right of the leaf at position
`i` is lower than the gap on its left, if any, it is the parent of the leaf. -/
theorem tipParentRank_eq_of_pos {o : OrientedRankedTree ι} (ho : WellFormed o) {i x : ℕ} {a : ι}
    (ha : (leaves o)[i]? = some a) (hx : (inorder o)[i]? = some x)
    (h0 : ∀ y, 0 < i → (inorder o)[i - 1]? = some y → x < y) : tipParentRank o a = x := by
  induction o generalizing i with
  | leaf c => simp [inorder] at hx
  | node k l r ihl ihr =>
    have ho' := ho
    obtain ⟨hd, hlk, hrk, -, hl, hr⟩ := ho
    rcases lt_or_ge i ((inorder l).length + 1) with h | h
    · rw [getElem?_leaves_node_of_lt k l r h] at ha
      have hal := mem_tips_of_getElem?_leaves ha
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
      · rw [getElem?_inorder_node_of_lt k l r h'] at hx
        rcases tipParentRank_node_left ho' hal with ⟨e, -⟩ | ⟨e, -⟩
        · rw [e] at h'; simp [inorder] at h'
        · rw [e]
          refine ihl hl ha hx fun y hpos hy => h0 y hpos ?_
          rw [getElem?_inorder_node_of_lt k l r (by omega)]
          exact hy
      · rw [getElem?_inorder_node_self, Option.some.injEq] at hx
        subst hx
        rcases tipParentRank_node_left ho' hal with ⟨-, e⟩ | ⟨-, hm⟩
        · exact e
        · exfalso
          have hpos : 0 < (inorder l).length :=
            List.length_pos_of_mem ((mem_inorder l _).2 hm)
          have hy : (inorder l)[(inorder l).length - 1]? = some _ :=
            List.getElem?_eq_getElem (show (inorder l).length - 1 < _ by omega)
          have := h0 _ hpos (by rw [getElem?_inorder_node_of_lt k l r (by omega)]; exact hy)
          exact lt_asymm this (hlk _ (mem_ranks_of_getElem?_inorder hy))
    · obtain ⟨j, rfl⟩ : ∃ j, i = (inorder l).length + 1 + j := ⟨i - ((inorder l).length + 1), by omega⟩
      rw [getElem?_leaves_node_add] at ha
      rw [getElem?_inorder_node_add] at hx
      have har := mem_tips_of_getElem?_leaves ha
      rcases tipParentRank_node_right ho' har with ⟨e, -⟩ | ⟨e, -⟩
      · rw [e] at hx; simp [inorder] at hx
      · rw [e]
        refine ihr hr ha hx fun y hpos hy => h0 y (by omega) ?_
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have e' : (inorder l).length + 1 + (j + 1) - 1 = (inorder l).length + 1 + j := by omega
        rw [e', getElem?_inorder_node_add]
        rw [Nat.add_sub_cancel] at hy
        exact hy

/-! ### Pairs of orderings -/

/-- Every tip of `A` is the left child of its parent: it is not at the last position, and the gap
on its right is lower than the gap on its left. -/
def AncLeft (p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n)) (A : Finset ι) : Prop :=
  ∀ i : Fin (n + 1), p.1 i ∈ A →
    ∃ hi : (i : ℕ) < n, ∀ _ : 0 < (i : ℕ), p.2 ⟨i, hi⟩ < p.2 ⟨i - 1, by omega⟩

theorem getElem?_leaves_ofPair (p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n)) (i : Fin (n + 1)) :
    (leaves (ofPair p))[(i : ℕ)]? = some (p.1 i) := by
  rw [(ofPair_spec p).2.1, List.getElem?_ofFn, dite_eq_left i.isLt]

theorem getElem?_inorder_ofPair (p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n)) (i : Fin n) :
    (inorder (ofPair p))[(i : ℕ)]? = some (p.2 i : ℕ) := by
  rw [(ofPair_spec p).2.2, List.getElem?_ofFn, dite_eq_left i.isLt]

theorem length_inorder_ofPair (p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n)) :
    (inorder (ofPair p)).length = n := by
  rw [(ofPair_spec p).2.2, List.length_ofFn]

/-- **`AncLeft` on the tree.** Every tip of `A` is a left child in the pair of orderings `p`
exactly when no tip of `A` is a right child in the oriented tree of `p`, which is not a single tip
of `A`. -/
theorem ancLeft_iff (p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n)) (A : Finset ι) :
    AncLeft p A ↔ NoRightAnc A (ofPair p) ∧ ¬ AncLeaf A (ofPair p) := by
  have hw := (ofPair_spec p).1
  have hlen := length_inorder_ofPair p
  constructor
  · intro h
    constructor
    · intro a ha hR
      obtain ⟨i, rfl⟩ := p.1.surjective a
      obtain ⟨hi, h0⟩ := h i ha
      obtain ⟨hpos, hxy⟩ := (rightLeaf_iff hw (getElem?_leaves_ofPair p i)).1 hR
      have := hxy _ _ (getElem?_inorder_ofPair p ⟨i, hi⟩)
        (getElem?_inorder_ofPair p ⟨i - 1, by omega⟩)
      have h0' := h0 hpos
      rw [Fin.lt_def] at h0'
      omega
    · rintro ⟨a, ha, e⟩
      obtain ⟨i, rfl⟩ := p.1.surjective a
      obtain ⟨hi, -⟩ := h i ha
      rw [e] at hlen
      simp only [inorder, List.length_nil] at hlen
      omega
  · rintro ⟨hP, hL⟩ i hiA
    have hnR := hP _ hiA
    rw [rightLeaf_iff hw (getElem?_leaves_ofPair p i)] at hnR
    have hi : (i : ℕ) < n := by
      by_contra hge
      have hnone : (inorder (ofPair p))[(i : ℕ)]? = none :=
        List.getElem?_eq_none (by rw [hlen]; omega)
      have hi0 : (i : ℕ) = 0 := by
        by_contra hne
        exact hnR ⟨Nat.pos_of_ne_zero hne, fun x y hx => by rw [hnone] at hx; cases hx⟩
      have hl := getElem?_leaves_ofPair p i
      rw [hi0] at hl
      exact hL ⟨_, hiA, eq_leaf_of_inorder_length (by rw [hlen]; omega) hl⟩
    refine ⟨hi, fun hpos => ?_⟩
    by_contra hlt
    refine hnR ⟨hpos, fun x y hx hy => ?_⟩
    rw [getElem?_inorder_ofPair p ⟨i, hi⟩, Option.some.injEq] at hx
    rw [getElem?_inorder_ofPair p ⟨i - 1, by omega⟩, Option.some.injEq] at hy
    have hne : (p.2 ⟨i, hi⟩ : ℕ) ≠ p.2 ⟨i - 1, by omega⟩ := by
      intro he
      have := congrArg Fin.val (p.2.injective (Fin.ext he))
      simp only at this
      omega
    rw [Fin.lt_def] at hlt
    omega

/-- **The parent of a left child is the gap on its right.** -/
theorem parentRank_rankedOfPair (p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n)) {i : Fin (n + 1)}
    (hi : (i : ℕ) < n) (h0 : 0 < (i : ℕ) → p.2 ⟨i, hi⟩ < p.2 ⟨i - 1, by omega⟩) :
    parentRank (rankedOfPair p) (p.1 i) = (p.2 ⟨i, hi⟩ : ℕ) := by
  change tipParentRank (ofPair p) (p.1 i) = _
  refine tipParentRank_eq_of_pos (ofPair_spec p).1 (getElem?_leaves_ofPair p i)
    (getElem?_inorder_ofPair p ⟨i, hi⟩) fun y hpos hy => ?_
  rw [getElem?_inorder_ofPair p ⟨i - 1, by omega⟩, Option.some.injEq] at hy
  rw [← hy]
  exact Fin.lt_def.1 (h0 hpos)

open Classical in
/-- **A ranked tree that carries `A` comes from `2 ^ (n - |A|)` pairs of orderings with `A` on the
left**, one for each orientation of the children at the vertices that are not the parent of a tip
of `A`; a ranked tree that does not carry `A` comes from none. -/
theorem card_ancLeft_rankedOfPair_eq (hn : Fintype.card ι = n + 1) (A : Finset ι)
    (r : RankedTrees ι) :
    (Finset.univ.filter fun p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n) =>
      AncLeft p A ∧ rankedOfPair p = r.1).card
      = if FitsAncestors r.1 A then 2 ^ (n - A.card) else 0 := by
  obtain ⟨o₀, ho₀, hr⟩ := RankedTree.exists_rep r.1
  have hu₀ : o₀.tips = Finset.univ := by
    have := r.2; rw [hr, RankedTree.tips_mk] at this; exact this
  set T : Set (OrientedRankedTree ι) := {o | Iso o₀ o ∧ NoRightAnc A o ∧ ¬ AncLeaf A o} with hT
  rw [← Set.ncard_coe_finset]
  have hset : (↑(Finset.univ.filter fun p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n) =>
      AncLeft p A ∧ rankedOfPair p = r.1) : Set ((Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n)))
        = {p | ofPair p ∈ T} := by
    ext p
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, rankedOfPair, hr,
      RankedTree.mk_eq_mk, hT, ancLeft_iff]
    exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
  rw [hset, ← Set.ncard_image_of_injective _ ofPair_injective]
  have himg : ofPair '' {p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n) | ofPair p ∈ T} = T := by
    ext o
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro ho
      have hiso : Iso o₀ o := ho.1
      obtain ⟨p, rfl⟩ := exists_ofPair hn (hiso.isRanked ho₀) (by rw [hiso.tips_eq, hu₀])
      exact ⟨p, ho, rfl⟩
  have hTc : T.ncard = if AncLeaf A o₀ then 0 else leftCount A o₀ := by
    split_ifs with hc
    · have : T = ∅ := by
        ext o
        simp only [hT, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => h.2.2 (h.1.ancLeaf_iff.2 hc)
      rw [this, Set.ncard_empty]
    · have : T = {o | Iso o₀ o ∧ NoRightAnc A o} := by
        ext o
        simp only [hT, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun h' => hc (h.1.ancLeaf_iff.1 h')⟩⟩
      rw [this, ncard_iso_noRightAnc A ho₀.1]
  rw [himg, hTc, leftCount_eq_of_isRanked hn A ho₀ hu₀, hr]

open Classical in
/-- **Summing over the pairs of orderings in which every tip of `A` is a left child**: each
ranked tree that carries `A` is counted `2 ^ (n - |A|)` times, the others not at all. -/
theorem sum_rankedOfPair_ancLeft (hn : Fintype.card ι = n + 1) (A : Finset ι) {M : Type*}
    [AddCommMonoid M] (G : RankedTree ι → M) :
    ∑ p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n), (if AncLeft p A then G (rankedOfPair p) else 0)
      = ∑ r : RankedTrees ι, if FitsAncestors r.1 A then 2 ^ (n - A.card) • G r.1 else 0 := by
  have hmaps : ∀ p ∈ (Finset.univ : Finset ((Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n))),
      (⟨rankedOfPair p, tips_ofPair p⟩ : RankedTrees ι) ∈ (Finset.univ : Finset (RankedTrees ι)) :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl (g := fun p => if AncLeft p A then G r.1 else 0) fun p hp => by
    rw [← congrArg Subtype.val (Finset.mem_filter.1 hp).2], ← Finset.sum_filter, Finset.sum_const,
    Finset.filter_filter]
  have hcard := card_ancLeft_rankedOfPair_eq hn A r
  have hfilt : (Finset.univ.filter fun p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n) =>
      (⟨rankedOfPair p, tips_ofPair p⟩ : RankedTrees ι) = r ∧ AncLeft p A)
      = Finset.univ.filter fun p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n) =>
        AncLeft p A ∧ rankedOfPair p = r.1 :=
    Finset.filter_congr fun p _ =>
      ⟨fun h => ⟨h.2, by rw [← h.1]⟩, fun h => ⟨Subtype.ext h.2, h.1⟩⟩
  rw [hfilt, hcard]
  split_ifs
  · rfl
  · rw [zero_smul]

end OrientedRankedTree

end PhyloLean
