import PhyloLean.BirthDeath.SampledAncestors

/-!
# The oriented tree space: oriented time-trees with sampled ancestors as zero-length leaves

The form in which engines store a tree, the one space of CODEPhylo/phylospec#207 ("The tree
space"), and the space of a model that tells the two children of a node apart: a labelled,
**oriented** (each node has a left and a right child) time-tree whose leaves carry ages, in which a sampled ancestor is written as a leaf
on a branch of **length zero**, its age equal to the height of its parent. Every other space of the
library sits inside it: the unoriented sampled-ancestor trees of `BirthDeath/SampledAncestors`, the
trees with no sampled ancestor, the trees with all tips at the present.

**Legality.** A tree written with sampled ancestors as zero-length leaves is legal (`SAForm`,
`Legal`) when

1. only a leaf's branch has length zero: an internal child is strictly below its parent;
2. at most one child of a node is a zero-length leaf (no cherry with both branches zero); that leaf
   marks its parent as a sampled ancestor, ancestral to its sibling;
3. hence no sampled ancestor is at the present (`ancestor_age_pos`);
4. ages are `≥ 0`, the extant tips being exactly those at age `0`;

and every taxon is a tip once. Rule 5 (given the root age the root is a true bifurcation, given
the origin it may be a sampled ancestor) is the predicate `RootBifurcation`, used by the laws
conditioned on the root age. `OrientedSATree ι` is the type of legal trees on all the taxa.

**The forgetful map.** `forget` reads off the sampled ancestors (`ancestors`, the zero-length
leaves) and forgets the orientation; to land in `SATree ι = Finset ι × TimeTree ι`, whose
time-trees have no zero-length edges, it lowers each zero-length leaf by `1`, the dummy height of
`BirthDeath/SampledAncestors` (`lower`). Two legal trees have the same image exactly when they
differ by swapping children (`forget_eq_forget_iff`), and every node has two orders, the nodes of
sampled ancestors included: **every fibre has `2 ^ (n - 1)` elements** (`ncard_fibre`), the image
is the set `SATree.IsLegal` of sampled-ancestor trees whose zero-length form is legal
(`range_forget`).

**The σ-algebra.** The coordinates of a tree are its set of sampled ancestors, its leaves read from
left to right, and its matrix of heights (`coords`); the σ-algebra is the one they generate, and
`forget` is measurable (`measurable_forget`).

| Object | Meaning |
|---|---|
| `IsLeaf`, `SAForm o` | rules 1, 2 and 4 at every node, and disjoint tips |
| `zeroAt h o`, `ancestors o` | the tip of `o` if it is a leaf at height `h`; the zero-length leaves |
| `mapLeaves f o`, `lower A o`, `raise A o` | a map on the ages of the leaves; the leaves of `A` moved down / up by `1` |
| `leafList o` | the leaves read from left to right |
| `Legal o`, `OrientedSATree ι` | a legal tree on all the taxa; the type of them |
| `RootBifurcation o` | rule 5: no zero-length leaf below the root |
| `forget o` | the sampled-ancestor tree: ancestors and unoriented time-tree with dummy heights |
| `SATree.IsLegal p` | the sampled-ancestor trees whose zero-length form is legal |
| `coords o`, `instMeasurableSpace` | ancestors, leaf order, matrix of heights; the σ-algebra they generate |

| Theorem | Statement |
|---|---|
| `ancestor_age_pos` | rule 3: a sampled ancestor has a positive age |
| `wellFormed_lower` | lowering the zero-length leaves gives a time-tree (no zero-length edges) |
| `forget_eq_forget_iff` | **same image exactly when they differ by swaps of children** |
| `card_isoClass` | a tree with `n` leaves and disjoint tips at every node has `2 ^ (n - 1)` orientations |
| `ncard_fibre` | **every fibre of `forget` has `2 ^ (n - 1)` elements** |
| `range_forget`, `forget_surjective` | **the image of `forget` is `SATree.IsLegal`** |
| `measurable_forget` | **`forget` is measurable** |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace OrientedTimeTree

variable {ι : Type*} [DecidableEq ι]

/-! ### Legality -/

/-- A tree is a single leaf. -/
def IsLeaf : OrientedTimeTree ι → Prop
  | leaf _ _ => True
  | node _ _ _ => False

/-- **Legality of a tree with sampled ancestors as zero-length leaves**, at every node: the two
children have disjoint tips and are not above the node; a child at the height of the node is a
leaf (rule 1: only a leaf's branch has length zero); the two children are not both at the height
of the node (rule 2: no cherry with both branches zero); and every leaf has a nonnegative age
(rule 4). -/
def SAForm : OrientedTimeTree ι → Prop
  | leaf _ t => 0 ≤ t
  | node h l r => Disjoint (tips l) (tips r) ∧ height l ≤ h ∧ height r ≤ h ∧
      (height l = h → IsLeaf l) ∧ (height r = h → IsLeaf r) ∧ ¬(height l = h ∧ height r = h) ∧
      SAForm l ∧ SAForm r

/-- The tip of `o` when `o` is a leaf at height `h`, a zero-length leaf below a node at `h`. -/
noncomputable def zeroAt (h : ℝ) : OrientedTimeTree ι → Finset ι
  | leaf i t => if t = h then {i} else ∅
  | node _ _ _ => ∅

/-- **The sampled ancestors**: the tips on a zero-length branch. -/
noncomputable def ancestors : OrientedTimeTree ι → Finset ι
  | leaf _ _ => ∅
  | node h l r => zeroAt h l ∪ zeroAt h r ∪ ancestors l ∪ ancestors r

/-- `f` applied to the age of every leaf. -/
def mapLeaves (f : ι → ℝ → ℝ) : OrientedTimeTree ι → OrientedTimeTree ι
  | leaf i t => leaf i (f i t)
  | node h l r => node h (mapLeaves f l) (mapLeaves f r)

/-- The leaves of `A` moved down by `1`: the dummy heights of `BirthDeath/SampledAncestors`. -/
def lower (A : Finset ι) : OrientedTimeTree ι → OrientedTimeTree ι :=
  mapLeaves fun i t => if i ∈ A then t - 1 else t

/-- The leaves of `A` moved up by `1`. -/
def raise (A : Finset ι) : OrientedTimeTree ι → OrientedTimeTree ι :=
  mapLeaves fun i t => if i ∈ A then t + 1 else t

/-- The leaves read from left to right. -/
def leafList : OrientedTimeTree ι → List ι
  | leaf i _ => [i]
  | node _ l r => leafList l ++ leafList r

/-- **Rule 5**: the root is a true bifurcation, not a sampled ancestor: both children of the root
are strictly below it. -/
def RootBifurcation : OrientedTimeTree ι → Prop
  | leaf _ _ => True
  | node h l r => height l < h ∧ height r < h

/-! ### Basic facts -/

@[simp] theorem tips_mapLeaves (f : ι → ℝ → ℝ) (o : OrientedTimeTree ι) :
    (mapLeaves f o).tips = o.tips := by
  induction o with
  | leaf i t => rfl
  | node h l r ihl ihr => simp [mapLeaves, ihl, ihr]

@[simp] theorem leafCount_mapLeaves (f : ι → ℝ → ℝ) (o : OrientedTimeTree ι) :
    (mapLeaves f o).leafCount = o.leafCount := by
  induction o with
  | leaf i t => rfl
  | node h l r ihl ihr => simp [mapLeaves, leafCount, ihl, ihr]

theorem mapLeaves_mapLeaves (f g : ι → ℝ → ℝ) (o : OrientedTimeTree ι) :
    mapLeaves f (mapLeaves g o) = mapLeaves (fun i t => f i (g i t)) o := by
  induction o with
  | leaf i t => rfl
  | node h l r ihl ihr => simp [mapLeaves, ihl, ihr]

theorem mapLeaves_id (o : OrientedTimeTree ι) : mapLeaves (fun _ t => t) o = o := by
  induction o with
  | leaf i t => rfl
  | node h l r ihl ihr => simp [mapLeaves, ihl, ihr]

theorem raise_lower (A : Finset ι) (o : OrientedTimeTree ι) : raise A (lower A o) = o := by
  unfold raise lower
  rw [mapLeaves_mapLeaves]
  conv_rhs => rw [← mapLeaves_id o]
  congr 1
  funext i t
  split_ifs <;> ring

theorem Iso.mapLeaves (f : ι → ℝ → ℝ) {t t' : OrientedTimeTree ι} (h : Iso t t') :
    Iso (t.mapLeaves f) (t'.mapLeaves f) := by
  induction h with
  | leaf i s => exact Iso.leaf i _
  | node k _ _ ihl ihr => exact Iso.node k ihl ihr
  | swap k _ _ ihl ihr => exact Iso.swap k ihl ihr

@[simp] theorem zeroAt_leaf (h : ℝ) (i : ι) (t : ℝ) :
    zeroAt h (leaf i t) = if t = h then {i} else ∅ := rfl

@[simp] theorem zeroAt_node (h k : ℝ) (l r : OrientedTimeTree ι) : zeroAt h (node k l r) = ∅ := rfl

@[simp] theorem ancestors_leaf (i : ι) (t : ℝ) : ancestors (leaf i t) = ∅ := rfl

theorem ancestors_node (h : ℝ) (l r : OrientedTimeTree ι) :
    ancestors (node h l r) = zeroAt h l ∪ zeroAt h r ∪ ancestors l ∪ ancestors r := rfl

theorem zeroAt_subset_tips (h : ℝ) (o : OrientedTimeTree ι) : zeroAt h o ⊆ o.tips := by
  cases o with
  | leaf i t => rw [zeroAt_leaf]; split_ifs <;> simp
  | node _ _ _ => simp

theorem ancestors_subset_tips (o : OrientedTimeTree ι) : ancestors o ⊆ o.tips := by
  induction o with
  | leaf i t => simp
  | node h l r ihl ihr =>
    simp only [ancestors_node, tips_node, Finset.union_subset_iff]
    exact ⟨⟨⟨(zeroAt_subset_tips h l).trans Finset.subset_union_left,
      (zeroAt_subset_tips h r).trans Finset.subset_union_right⟩,
      ihl.trans Finset.subset_union_left⟩, ihr.trans Finset.subset_union_right⟩

theorem Iso.isLeaf {t t' : OrientedTimeTree ι} (h : Iso t t') (ht : IsLeaf t) : IsLeaf t' := by
  cases h with
  | leaf => trivial
  | node => exact ht.elim
  | swap => exact ht.elim

theorem Iso.zeroAt_eq (k : ℝ) {t t' : OrientedTimeTree ι} (h : Iso t t') :
    zeroAt k t' = zeroAt k t := by
  cases h <;> rfl

theorem Iso.ancestors_eq {t t' : OrientedTimeTree ι} (h : Iso t t') :
    ancestors t' = ancestors t := by
  induction h with
  | leaf i s => rfl
  | node k hl hr ihl ihr => simp only [ancestors_node, ihl, ihr, hl.zeroAt_eq, hr.zeroAt_eq]
  | swap k hl hr ihl ihr =>
    simp only [ancestors_node, ihl, ihr, hl.zeroAt_eq, hr.zeroAt_eq]
    ac_rfl

theorem Iso.saForm {t t' : OrientedTimeTree ι} (h : Iso t t') (ht : SAForm t) : SAForm t' := by
  induction h with
  | leaf i s => exact ht
  | node k hl hr ihl ihr =>
    obtain ⟨hd, h1, h2, h3, h4, h5, wl, wr⟩ := ht
    refine ⟨by rw [hl.tips_eq, hr.tips_eq]; exact hd, by rw [hl.height_eq]; exact h1,
      by rw [hr.height_eq]; exact h2, fun e => hl.isLeaf (h3 (hl.height_eq ▸ e)),
      fun e => hr.isLeaf (h4 (hr.height_eq ▸ e)), by rw [hl.height_eq, hr.height_eq]; exact h5,
      ihl wl, ihr wr⟩
  | swap k hl hr ihl ihr =>
    obtain ⟨hd, h1, h2, h3, h4, h5, wl, wr⟩ := ht
    refine ⟨by rw [hl.tips_eq, hr.tips_eq]; exact hd.symm, by rw [hr.height_eq]; exact h2,
      by rw [hl.height_eq]; exact h1, fun e => hr.isLeaf (h4 (hr.height_eq ▸ e)),
      fun e => hl.isLeaf (h3 (hl.height_eq ▸ e)),
      by rw [hl.height_eq, hr.height_eq]; exact fun e => h5 ⟨e.2, e.1⟩, ihr wr, ihl wl⟩

/-- In a legal tree every age and every height is nonnegative. -/
theorem SAForm.height_nonneg {o : OrientedTimeTree ι} (ho : SAForm o) : 0 ≤ o.height := by
  induction o with
  | leaf i t => exact ho
  | node h l r ihl _ => exact (ihl ho.2.2.2.2.2.2.1).trans ho.2.1

/-- **Rule 3: no sampled ancestor at the present.** A zero-length leaf is at the height of its
parent, above its sibling, which is not below `0`. -/
theorem ancestor_age_pos {o : OrientedTimeTree ι} (ho : SAForm o) {i : ι} (hi : i ∈ ancestors o) :
    0 < o.toGen i i := by
  induction o with
  | leaf j t => simp at hi
  | node h l r ihl ihr =>
    obtain ⟨hd, h1, h2, h3, h4, h5, wl, wr⟩ := ho
    have hd' := Finset.disjoint_left.1 hd
    simp only [ancestors_node, Finset.mem_union] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · cases l with
      | node => simp at hi
      | leaf j t =>
        by_cases ht : t = h
        swap
        · simp [ht] at hi
        simp only [zeroAt_leaf, ht, ↓reduceIte, Finset.mem_singleton] at hi
        subst hi
        rw [toGen_node_left _ _ (by simp) (by simp), toGen_leaf]
        have hr : height r < h := lt_of_le_of_ne h2 fun e => h5 ⟨ht, e⟩
        have := wr.height_nonneg
        linarith
    · cases r with
      | node => simp at hi
      | leaf j t =>
        by_cases ht : t = h
        swap
        · simp [ht] at hi
        simp only [zeroAt_leaf, ht, ↓reduceIte, Finset.mem_singleton] at hi
        subst hi
        rw [toGen_node_right _ hd (by simp) (by simp), toGen_leaf]
        have hl : height l < h := lt_of_le_of_ne h1 fun e => h5 ⟨e, ht⟩
        have := wl.height_nonneg
        linarith
    · have hil := ancestors_subset_tips l hi
      rw [toGen_node_left _ _ hil hil]
      exact ihl wl hi
    · have hir := ancestors_subset_tips r hi
      rw [toGen_node_right _ hd hir hir]
      exact ihr wr hi

/-- **Lowering the zero-length leaves gives a time-tree**: every child strictly below its parent. -/
theorem wellFormed_lower {o : OrientedTimeTree ι} (ho : SAForm o) {A : Finset ι}
    (h1 : ancestors o ⊆ A) (h2 : ∀ i ∈ A, i ∈ o.tips → i ∈ ancestors o ∨ IsLeaf o) :
    (lower A o).WellFormed := by
  induction o with
  | leaf i t => trivial
  | node h l r ihl ihr =>
    obtain ⟨hd, hl, hr, hl', hr', -, wl, wr⟩ := ho
    have hd' := Finset.disjoint_left.1 hd
    simp only [ancestors_node, Finset.union_subset_iff] at h1
    obtain ⟨⟨⟨hzl, hzr⟩, hal⟩, har⟩ := h1
    -- the height of a lowered child
    have key : ∀ c : OrientedTimeTree ι, height c ≤ h → (height c = h → IsLeaf c) →
        zeroAt h c ⊆ A → height (lower A c) < h := by
      intro c hc hc' hz
      cases c with
      | node h' _ _ =>
        exact lt_of_le_of_ne hc fun e => hc' e
      | leaf j t =>
        simp only [lower, mapLeaves, height_leaf] at hc ⊢
        split_ifs with hj
        · linarith
        · refine lt_of_le_of_ne hc fun e => hj (hz ?_)
          simp [zeroAt, e]
    have sub : ∀ c c' : OrientedTimeTree ι, Disjoint c.tips c'.tips →
        (∀ i ∈ A, i ∈ (node h c c').tips → i ∈ (node h c c').ancestors ∨ IsLeaf (node h c c')) →
        ∀ i ∈ A, i ∈ c.tips → i ∈ ancestors c ∨ IsLeaf c := by
      intro c c' hdc H i hiA hic
      rcases H i hiA (Finset.mem_union_left _ hic) with hi | hi
      · simp only [ancestors_node, Finset.mem_union] at hi
        rcases hi with ((hi | hi) | hi) | hi
        · right
          cases c with
          | leaf => trivial
          | node => simp at hi
        · exact absurd (zeroAt_subset_tips h c' hi) (Finset.disjoint_left.1 hdc hic)
        · exact Or.inl hi
        · exact absurd (ancestors_subset_tips c' hi) (Finset.disjoint_left.1 hdc hic)
      · exact hi.elim
    refine ⟨by simpa [lower] using hd, key l hl hl' hzl, key r hr hr' hzr,
      ihl wl hal (sub l r hd h2), ihr wr har (sub r l hd.symm ?_)⟩
    intro i hiA hir
    rcases h2 i hiA (Finset.mem_union.2 (Finset.mem_union.1 hir).symm) with hi | hi
    · left
      simp only [ancestors_node, Finset.mem_union] at hi ⊢
      rcases hi with ((hi | hi) | hi) | hi
      · exact Or.inl (Or.inl (Or.inr hi))
      · exact Or.inl (Or.inl (Or.inl hi))
      · exact Or.inr hi
      · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

theorem wellFormed_lower_ancestors {o : OrientedTimeTree ι} (ho : SAForm o) :
    (lower (ancestors o) o).WellFormed :=
  wellFormed_lower ho le_rfl fun _ hi _ => Or.inl hi

/-! ### The matrix of heights -/

theorem toGen_mapLeaves_of_ne (f : ι → ℝ → ℝ) (o : OrientedTimeTree ι) {a b : ι} (hab : a ≠ b) :
    (mapLeaves f o).toGen a b = o.toGen a b := by
  induction o with
  | leaf i t =>
    simp only [mapLeaves, toGen]
    have : ¬(a = i ∧ b = i) := fun h => hab (h.1.trans h.2.symm)
    simp [this]
  | node h l r ihl ihr =>
    simp only [mapLeaves, toGen, tips_mapLeaves, ihl, ihr]

theorem toGen_mapLeaves_self (f : ι → ℝ → ℝ) (o : OrientedTimeTree ι) {a : ι} (ha : a ∈ o.tips) :
    (mapLeaves f o).toGen a a = f a (o.toGen a a) := by
  induction o with
  | leaf i t =>
    simp only [tips_leaf, Finset.mem_singleton] at ha
    subst ha
    simp [mapLeaves, toGen]
  | node h l r ihl ihr =>
    simp only [mapLeaves, toGen, tips_mapLeaves]
    by_cases hl : a ∈ l.tips
    · simp [hl, ihl hl]
    · have hr : a ∈ r.tips := (Finset.mem_union.1 ha).resolve_left hl
      simp [hl, hr, ihr hr]

/-! ### Orientations -/

/-- The trees obtained from `t` by swapping children. -/
def isoClass (t : OrientedTimeTree ι) : Set (OrientedTimeTree ι) := {t' | Iso t t'}

theorem isoClass_leaf (i : ι) (s : ℝ) : isoClass (leaf i s) = {leaf i s} := by
  ext t'
  constructor
  · rintro (h : Iso (leaf i s) t')
    cases h
    rfl
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst h
    exact Iso.leaf i s

theorem isoClass_node (k : ℝ) (l r : OrientedTimeTree ι) :
    isoClass (node k l r)
      = (fun p : OrientedTimeTree ι × OrientedTimeTree ι => node k p.1 p.2) '' (isoClass l ×ˢ isoClass r)
        ∪ (fun p : OrientedTimeTree ι × OrientedTimeTree ι => node k p.2 p.1) ''
          (isoClass l ×ˢ isoClass r) := by
  ext t'
  constructor
  · rintro (h : Iso (node k l r) t')
    cases h with
    | node _ hl hr => exact Or.inl ⟨(_, _), ⟨hl, hr⟩, rfl⟩
    | swap _ hl hr => exact Or.inr ⟨(_, _), ⟨hl, hr⟩, rfl⟩
  · rintro (⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩)
    · exact Iso.node k ha hb
    · exact Iso.swap k ha hb

/-- Disjoint tips at every node: what makes swapping children change the tree. -/
def DisjointTips : OrientedTimeTree ι → Prop
  | leaf _ _ => True
  | node _ l r => Disjoint (tips l) (tips r) ∧ DisjointTips l ∧ DisjointTips r

theorem SAForm.disjointTips {o : OrientedTimeTree ι} (ho : SAForm o) : DisjointTips o := by
  induction o with
  | leaf => trivial
  | node h l r ihl ihr => exact ⟨ho.1, ihl ho.2.2.2.2.2.2.1, ihr ho.2.2.2.2.2.2.2⟩

/-- **A tree with `n` leaves and disjoint tips at every node has `2 ^ (n - 1)` orientations**: at
each of its `n - 1` nodes the children can be in either order. -/
theorem card_isoClass {t : OrientedTimeTree ι} (ht : DisjointTips t) :
    (isoClass t).Finite ∧ (isoClass t).ncard = 2 ^ (leafCount t - 1) := by
  induction t with
  | leaf i s =>
    rw [isoClass_leaf]
    exact ⟨Set.finite_singleton _, by rw [Set.ncard_singleton]; rfl⟩
  | node k l r ihl ihr =>
    obtain ⟨hd, hl, hr⟩ := ht
    obtain ⟨fl, cl⟩ := ihl hl
    obtain ⟨fr, cr⟩ := ihr hr
    have hf1 : Function.Injective
        (fun p : OrientedTimeTree ι × OrientedTimeTree ι => node k p.1 p.2) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [node.injEq, true_and] at h
      exact Prod.ext h.1 h.2
    have hf2 : Function.Injective
        (fun p : OrientedTimeTree ι × OrientedTimeTree ι => node k p.2 p.1) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [node.injEq, true_and] at h
      exact Prod.ext h.2 h.1
    have hfin : (isoClass l ×ˢ isoClass r).Finite := fl.prod fr
    have hdisj : Disjoint
        ((fun p : OrientedTimeTree ι × OrientedTimeTree ι => node k p.1 p.2) ''
          (isoClass l ×ˢ isoClass r))
        ((fun p : OrientedTimeTree ι × OrientedTimeTree ι => node k p.2 p.1) ''
          (isoClass l ×ˢ isoClass r)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ ⟨⟨a', b'⟩, ⟨ha', hb'⟩, h⟩
      simp only [node.injEq, true_and] at h
      have h1 : tips a = tips l := Iso.tips_eq ha
      have h2 : tips b' = tips r := Iso.tips_eq hb'
      rw [h.1] at h2
      have h3 : tips l = tips r := h1.symm.trans h2
      obtain ⟨x, hx⟩ := tips_nonempty l
      exact Finset.disjoint_left.1 hd hx (h3 ▸ hx)
    rw [isoClass_node]
    refine ⟨(hfin.image _).union (hfin.image _), ?_⟩
    rw [Set.ncard_union_eq hdisj (hfin.image _) (hfin.image _),
      Set.ncard_image_of_injective _ hf1, Set.ncard_image_of_injective _ hf2, Set.ncard_prod,
      cl, cr]
    have hnode : leafCount (node k l r) = leafCount l + leafCount r := rfl
    obtain ⟨a, ha⟩ : ∃ a, leafCount l = a + 1 := ⟨leafCount l - 1, by have := leafCount_pos l; omega⟩
    obtain ⟨b, hb⟩ : ∃ b, leafCount r = b + 1 := ⟨leafCount r - 1, by have := leafCount_pos r; omega⟩
    rw [hnode, ha, hb, show a + 1 + (b + 1) - 1 = a + b + 1 by omega, Nat.add_sub_cancel,
      Nat.add_sub_cancel, pow_succ, pow_add]
    ring

/-- A leaf of a legal tree is lowered exactly when it is a sampled ancestor, so lowering and then
raising the ancestors gives the tree back, and two legal trees with the same ancestors and
isomorphic lowered trees are isomorphic. -/
theorem iso_of_lower_iso {o o' : OrientedTimeTree ι} {A : Finset ι}
    (h : Iso (lower A o) (lower A o')) : Iso o o' := by
  have : Iso (raise A (lower A o)) (raise A (lower A o')) :=
    h.mapLeaves fun i t => if i ∈ A then t + 1 else t
  rwa [raise_lower, raise_lower] at this

end OrientedTimeTree

open OrientedTimeTree

/-! ### The type -/

section Space

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A **legal** tree on all the taxa: every taxon is a tip, and `SAForm` (rules 1, 2 and 4) holds. -/
def Legal (o : OrientedTimeTree ι) : Prop := o.tips = Finset.univ ∧ SAForm o

theorem OrientedTimeTree.Iso.legal {o o' : OrientedTimeTree ι} (h : Iso o o') (ho : Legal o) : Legal o' :=
  ⟨h.tips_eq.trans ho.1, h.saForm ho.2⟩

variable (ι) in
/-- **The oriented tree space**: labelled oriented time-trees on all the taxa with sampled
ancestors written as zero-length leaves, legal. -/
def OrientedSATree : Type _ := {o : OrientedTimeTree ι // Legal o}

namespace OrientedSATree

/-- **The forgetful map**: the sampled ancestors, and the unoriented time-tree in which each
sampled ancestor's leaf is moved down by `1` (the dummy height of `SATree`). -/
noncomputable def forget (o : OrientedSATree ι) : SATree ι :=
  (ancestors o.1, TimeTree.mk (lower (ancestors o.1) o.1) (wellFormed_lower_ancestors o.2.2))

theorem forget_fst (o : OrientedSATree ι) : (forget o).1 = ancestors o.1 := rfl

/-- **Two legal trees have the same image exactly when they differ by swapping children.** -/
theorem forget_eq_forget_iff {o o' : OrientedSATree ι} : forget o = forget o' ↔ Iso o.1 o'.1 := by
  constructor
  · intro h
    have hA : ancestors o.1 = ancestors o'.1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [forget, hA] at h2
    exact iso_of_lower_iso (TimeTree.mk_eq_mk.1 h2)
  · intro h
    have hA : ancestors o'.1 = ancestors o.1 := h.ancestors_eq
    simp only [forget, hA]
    exact Prod.ext rfl (TimeTree.mk_eq_mk.2 (h.mapLeaves _))

/-- The fibre of `forget` through `o`, as a set of oriented trees: the orientations of `o`. -/
theorem val_image_fibre (o : OrientedSATree ι) :
    Subtype.val '' {o' : OrientedSATree ι | forget o' = forget o} = isoClass o.1 := by
  ext t
  constructor
  · rintro ⟨o', ho', rfl⟩
    exact (forget_eq_forget_iff.1 ho').symm
  · intro ht
    have ht' : Iso o.1 t := ht
    exact ⟨⟨t, ht'.legal o.2⟩, forget_eq_forget_iff.2 ht'.symm, rfl⟩

/-- **Every fibre of the forgetful map has `2 ^ (n - 1)` elements**: every internal node, the nodes
of sampled ancestors included, has two orders of its children. -/
theorem ncard_fibre (o : OrientedSATree ι) :
    {o' : OrientedSATree ι | forget o' = forget o}.ncard = 2 ^ (Fintype.card ι - 1) := by
  have h1 : {o' : OrientedSATree ι | forget o' = forget o}.ncard = (isoClass o.1).ncard :=
    (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans
      (congrArg Set.ncard (val_image_fibre o))
  rw [h1, (card_isoClass o.2.2.disjointTips).2, ← card_tips_of_disjoint o.2.2.disjointTips, o.2.1,
    Finset.card_univ]
where
  card_tips_of_disjoint {t : OrientedTimeTree ι} (ht : DisjointTips t) :
      t.tips.card = t.leafCount := by
    induction t with
    | leaf i s => rfl
    | node h l r ihl ihr =>
      rw [tips_node, Finset.card_union_of_disjoint ht.1, ihl ht.2.1, ihr ht.2.2]
      rfl

theorem finite_fibre (o : OrientedSATree ι) :
    {o' : OrientedSATree ι | forget o' = forget o}.Finite := by
  have h := (card_isoClass o.2.2.disjointTips).1
  rw [← val_image_fibre] at h
  exact Set.Finite.of_finite_image h Subtype.val_injective.injOn

end OrientedSATree

/-- **The legal sampled-ancestor trees**: those `(A, t)` with `t` on all the taxa whose zero-length
form, the leaves of `A` moved up by `1`, is legal with sampled ancestors exactly `A`. -/
def SATree.IsLegal (p : SATree ι) : Prop :=
  ∃ (o : OrientedTimeTree ι) (ho : o.WellFormed), p.2 = TimeTree.mk o ho ∧
    Legal (raise p.1 o) ∧ ancestors (raise p.1 o) = p.1

namespace OrientedSATree

/-- **The image of the forgetful map is the set of legal sampled-ancestor trees.** -/
theorem range_forget : Set.range (forget (ι := ι)) = {p | SATree.IsLegal p} := by
  ext p
  constructor
  · rintro ⟨o, rfl⟩
    refine ⟨lower (ancestors o.1) o.1, wellFormed_lower_ancestors o.2.2, rfl, ?_, ?_⟩
    · simp only [forget, raise_lower]; exact o.2
    · simp only [forget, raise_lower]
  · rintro ⟨o, ho, hp, hL, hA⟩
    refine ⟨⟨raise p.1 o, hL⟩, Prod.ext hA ?_⟩
    simp only [forget, hA, hp]
    rw [TimeTree.mk_eq_mk]
    unfold lower raise
    rw [mapLeaves_mapLeaves]
    conv_rhs => rw [← mapLeaves_id o]
    have : (fun i t => if i ∈ p.1 then (if i ∈ p.1 then t + 1 else t) - 1
        else (if i ∈ p.1 then t + 1 else t)) = fun (_ : ι) (t : ℝ) => t := by
      funext i t; split_ifs <;> ring
    rw [this]
    exact Iso.refl _

/-- Every legal sampled-ancestor tree is the image of a legal oriented tree. -/
theorem forget_surjective {p : SATree ι} (hp : SATree.IsLegal p) : ∃ o, forget o = p := by
  have : p ∈ Set.range (forget (ι := ι)) := by rw [range_forget]; exact hp
  exact this

/-! ### The σ-algebra -/

/-- The coordinates of a tree: its sampled ancestors, its leaves from left to right, and its
matrix of heights. -/
noncomputable def coords (o : OrientedSATree ι) : Finset ι × List ι × Gen ι :=
  (ancestors o.1, leafList o.1, o.1.toGen)

/-- Any set of lists is measurable: the leaf orders form a countable discrete space. -/
scoped instance instMeasurableSpaceList : MeasurableSpace (List ι) := ⊤

scoped instance : DiscreteMeasurableSpace (List ι) := ⟨fun _ => trivial⟩

/-- **The σ-algebra on the oriented tree space**, generated by the coordinates. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (OrientedSATree ι) :=
  MeasurableSpace.comap coords inferInstance

theorem measurable_coords : Measurable (coords (ι := ι)) := Measurable.of_comap_le le_rfl

/-- **Measurable maps into the oriented tree space** are those whose coordinates are
measurable. -/
theorem measurable_iff {α : Type*} [MeasurableSpace α] {f : α → OrientedSATree ι} :
    Measurable f ↔ Measurable (fun a => coords (f a)) := by
  constructor
  · exact fun hf => measurable_coords.comp hf
  · intro h
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap f (MeasurableSpace.comap coords _) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact h.comap_le

theorem measurable_ancestors : Measurable fun o : OrientedSATree ι => ancestors o.1 :=
  measurable_fst.comp measurable_coords

theorem measurable_toGen : Measurable fun o : OrientedSATree ι => o.1.toGen :=
  measurable_snd.comp (measurable_snd.comp measurable_coords)

/-- The matrix of the lowered tree, from the matrix and the ancestors. -/
noncomputable def lowerGen (A : Finset ι) (G : Gen ι) : Gen ι := fun a b =>
  if a = b then (if a ∈ A then G a a - 1 else G a a) else G a b

theorem toGen_lower (A : Finset ι) {o : OrientedTimeTree ι} (ho : o.tips = Finset.univ) :
    (lower A o).toGen = lowerGen A o.toGen := by
  funext a b
  by_cases hab : a = b
  · subst hab
    simp only [lowerGen, ↓reduceIte, lower, toGen_mapLeaves_self _ _ (ho ▸ Finset.mem_univ a)]
  · simp only [lowerGen, hab, ↓reduceIte, lower, toGen_mapLeaves_of_ne _ _ hab]

theorem measurable_lowerGen : Measurable fun q : Finset ι × Gen ι => lowerGen q.1 q.2 := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  unfold lowerGen
  have hG : ∀ a b : ι, Measurable fun q : Finset ι × Gen ι => q.2 a b := fun a b =>
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp measurable_snd)
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte]
    exact Measurable.ite (show MeasurableSet {q : Finset ι × Gen ι | b ∈ q.1} from
      measurable_fst (MeasurableSet.of_discrete (s := {A : Finset ι | b ∈ A})))
      ((hG b b).sub_const 1) (hG b b)
  · simp only [hab, ↓reduceIte]
    exact hG a b

/-- **The forgetful map is measurable.** -/
theorem measurable_forget : Measurable (forget (ι := ι)) := by
  refine Measurable.prodMk measurable_ancestors ?_
  refine TimeTree.measurable_iff.2 ⟨?_, fun U => ?_⟩
  · have e : (fun o : OrientedSATree ι => TimeTree.toGen (TimeTree.mk (lower (ancestors o.1) o.1)
        (wellFormed_lower_ancestors o.2.2)))
        = fun o => lowerGen (ancestors o.1) o.1.toGen := by
      funext o
      rw [TimeTree.toGen_mk, toGen_lower _ o.2.1]
    rw [e]
    exact measurable_lowerGen.comp (measurable_ancestors.prodMk measurable_toGen)
  · have e : {o : OrientedSATree ι | TimeTree.tips (TimeTree.mk (lower (ancestors o.1) o.1)
        (wellFormed_lower_ancestors o.2.2)) = U} = if Finset.univ = U then univ else ∅ := by
      ext o
      simp only [TimeTree.tips_mk, lower, tips_mapLeaves, o.2.1, mem_ofPred_eq]
      split_ifs <;> simp_all
    rw [e]
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty

end OrientedSATree

end Space

end PhyloLean
