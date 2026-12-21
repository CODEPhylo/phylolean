import PhyloLean.BirthDeath.OrientedSA
import PhyloLean.BirthDeath.Forward.Labelled
import PhyloLean.Coalescent.Support

/-!
# The reference measure on the universal tree space, and the transfer of densities

`OrientedSA` defines the universal tree space `OrientedSATree ι` (oriented, sampled ancestors as
zero-length leaves) and the forgetful map to `SATree ι`. Here it gets its reference measure, and
every density on `SATree ι` is carried to it.

**Orienting a tree.** A tree `p` of the support of `saRef d` has a ranked tree `τ` and heights `x`
in order of rank, read off its matrix (`rankedOf`, `heightsOf`), and its sampling times
(`agesOf`, the dummy heights of the ancestors moved back up). For each choice
`ε : Fin (n - 1) → Bool` of a swap at the vertex of each rank, `orientSA ε p` is the oriented tree
with the leaves at the ages, the vertex of rank `k` at `x k`, and the children of a fixed
orientation of `τ` swapped where `ε` says (`flip`). These `2 ^ (n - 1)` maps are measurable
(`measurable_orientSA`), each is a section of `forget` on the support (`ae_forget_orientSA`), and
together they enumerate every fibre exactly once (`orientSA_bijOn`).

**The reference measure.** `orientedSARef d = ∑_ε (saRef d).map (orientSA ε)`: on each fibre the
counting measure, times the pull-back of `saRef d`. Its push-forward is `2 ^ (n - 1) • saRef d`
(`map_forget_orientedSARef`).

**Transfer.** For a law on `SATree ι` concentrated on the support of the sections, choosing the
orientation uniformly at random is `orientLaw μ = 2^{-(n-1)} ∑_ε μ.map (orientSA ε)`, which pushes
forward to `μ` (`map_forget_orientLaw`); a density `f` against `saRef d` becomes the density
`f ∘ forget / 2 ^ (n - 1)` against `orientedSARef d` (`orientLaw_withDensity`); and conversely
an orientation-invariant density on oriented trees descends (`withDensity_invariant`).

| Object | Meaning |
|---|---|
| `OrientedRankedTree.flip ε o` | `o` with the children of the vertex of rank `k` swapped when `ε k` |
| `OrientedRankedTree.leafRank a o` | the rank of the parent of the leaf `a` |
| `liftTree q o` | the legal tree with the leaves at `q.1`, the vertex of rank `k` at `q.2 k`, shape `o` |
| `agesOf p`, `heightsOf p`, `rankedOf p` | the sampling times, the heights in order of rank, the ranked tree |
| `orientSA ε p` | **the orientation `ε` of the sampled-ancestor tree `p`** |
| `orientedSARef d` | **the reference measure on the universal tree space**, given the tip ages `d` |
| `orientLaw μ` | the law `μ` with the orientation chosen uniformly at random |

| Theorem | Statement |
|---|---|
| `mergeRank_self_eq_leafRank` | the parent rank of `BirthDeath/SampledAncestors` is the rank of the parent |
| `saForm_withHeights` | a ranked tree with valid heights and the ancestors at their parents' heights is legal, with exactly the ancestors `A` |
| `forget_liftTree` | **its image is the sampled-ancestor tree of `saRef`** |
| `measurable_orientSA` | the sections are measurable |
| `ae_forget_orientSA` | **almost every tree of `saRef d` is the image of each of its orientations** |
| `orientSA_bijOn` | **on the support, the `2 ^ (n - 1)` orientations enumerate the fibre exactly once** |
| `map_forget_orientedSARef` | **the push-forward of the reference measure is `2 ^ (n - 1) • saRef d`** |
| `map_forget_orientLaw` | the uniformly oriented law pushes forward to the law |
| `orientLaw_withDensity` | **a density `f` against `saRef d` becomes `f ∘ forget / 2 ^ (n - 1)` against `orientedSARef d`** |
| `withDensity_invariant` | **an orientation-invariant density descends to `SATree ι`** |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace OrientedRankedTree

variable {ι : Type*} [DecidableEq ι]

/-! ### Swapping children at chosen ranks -/

/-- `o` with the children of the vertex of rank `k` swapped when `ε k`. -/
def flip (ε : ℕ → Bool) : OrientedRankedTree ι → OrientedRankedTree ι
  | leaf i => leaf i
  | node k l r => if ε k then node k (flip ε r) (flip ε l) else node k (flip ε l) (flip ε r)

theorem iso_flip (ε : ℕ → Bool) (o : OrientedRankedTree ι) : Iso o (flip ε o) := by
  induction o with
  | leaf i => exact Iso.leaf i
  | node k l r ihl ihr =>
    unfold flip
    split_ifs
    · exact Iso.swap k ihl ihr
    · exact Iso.node k ihl ihr

/-- **Different choices of swaps give different trees**, at the ranks of a well-formed tree. -/
theorem eq_of_flip_eq {o : OrientedRankedTree ι} (ho : o.WellFormed) {ε ε' : ℕ → Bool}
    (h : flip ε o = flip ε' o) : ∀ k ∈ o.ranks, ε k = ε' k := by
  induction o with
  | leaf i => simp [ranks]
  | node k l r ihl ihr =>
    obtain ⟨hd, -, -, -, hl, hr⟩ := ho
    have hne : ∀ {a b : OrientedRankedTree ι}, Iso l a → Iso r b → a ≠ b := by
      intro a b ha hb e
      obtain ⟨x, hx⟩ := tips_nonempty l
      have h1 : x ∈ a.tips := ha.tips_eq ▸ hx
      rw [e, hb.tips_eq] at h1
      exact Finset.disjoint_left.1 hd hx h1
    unfold flip at h
    intro j hj
    rw [ranks, Finset.mem_insert, Finset.mem_union] at hj
    cases hεk : ε k <;> cases hε'k : ε' k <;> simp only [hεk, hε'k, Bool.false_eq_true,
      ↓reduceIte, node.injEq, true_and] at h
    · rcases hj with rfl | hj | hj
      · rw [hεk, hε'k]
      · exact ihl hl h.1 j hj
      · exact ihr hr h.2 j hj
    · exact absurd h.1 (hne (iso_flip ε l) (iso_flip ε' r))
    · exact absurd h.1.symm (hne (iso_flip ε' l) (iso_flip ε r))
    · rcases hj with rfl | hj | hj
      · rw [hεk, hε'k]
      · exact ihl hl h.2 j hj
      · exact ihr hr h.1 j hj

/-! ### The rank of the parent of a leaf -/

/-- The tree is the leaf `a`. -/
def leafIs (a : ι) : OrientedRankedTree ι → Bool
  | leaf b => decide (a = b)
  | node _ _ _ => false

/-- The rank of the parent of the leaf `a`; `0` when the tree is a single leaf. -/
def leafRank (a : ι) : OrientedRankedTree ι → ℕ
  | leaf _ => 0
  | node k l r => if leafIs a l || leafIs a r then k
      else if a ∈ tips l then leafRank a l else leafRank a r

theorem leafIs_iff {a : ι} {o : OrientedRankedTree ι} : leafIs a o = true ↔ o = leaf a := by
  cases o with
  | leaf b => simp [leafIs, eq_comm]
  | node => simp [leafIs]

theorem leafIs_false {a : ι} {o : OrientedRankedTree ι} (h : o ≠ leaf a) : leafIs a o = false := by
  cases e : leafIs a o
  · rfl
  · exact absurd (leafIs_iff.1 e) h

theorem leafRank_node_left {a : ι} {k : ℕ} {l r : OrientedRankedTree ι}
    (hd : Disjoint l.tips r.tips) (ha : a ∈ l.tips) (hl : l ≠ leaf a) :
    leafRank a (node k l r) = leafRank a l := by
  have hr : r ≠ leaf a := fun e => Finset.disjoint_left.1 hd ha (by rw [e]; simp)
  have h1 : leafIs a l = false := leafIs_false hl
  have h2 : leafIs a r = false := leafIs_false hr
  simp [leafRank, h1, h2, ha]

theorem leafRank_node_right {a : ι} {k : ℕ} {l r : OrientedRankedTree ι}
    (hd : Disjoint l.tips r.tips) (ha : a ∈ r.tips) (hr : r ≠ leaf a) :
    leafRank a (node k l r) = leafRank a r := by
  have hal : a ∉ l.tips := fun h => Finset.disjoint_left.1 hd h ha
  have hl : l ≠ leaf a := fun e => hal (by rw [e]; simp)
  have h1 : leafIs a l = false := leafIs_false hl
  have h2 : leafIs a r = false := leafIs_false hr
  simp [leafRank, h1, h2, hal]

theorem leafRank_node_of_leaf {a : ι} {k : ℕ} {l r : OrientedRankedTree ι}
    (h : l = leaf a ∨ r = leaf a) : leafRank a (node k l r) = k := by
  have : (leafIs a l || leafIs a r) = true := by
    rcases h with h | h <;> simp [h, leafIs]
  simp [leafRank, this]

theorem leafRank_mem_ranks {a : ι} {o : OrientedRankedTree ι} (ha : a ∈ o.tips)
    (hno : o ≠ leaf a) : leafRank a o ∈ o.ranks := by
  induction o with
  | leaf b => simp at ha; exact absurd (ha ▸ rfl) hno
  | node k l r ihl ihr =>
    unfold leafRank
    split_ifs with h1 h2
    · simp [ranks]
    · have hl : l ≠ leaf a := fun e => by simp [e, leafIs] at h1
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihl h2 hl))
    · have har : a ∈ r.tips := (Finset.mem_union.1 ha).resolve_left h2
      have hr : r ≠ leaf a := fun e => by simp [e, leafIs] at h1
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihr har hr))

/-- **The parent rank of `BirthDeath/SampledAncestors` is the rank of the parent of the leaf.** -/
theorem mergeRank_self_eq_leafRank [Fintype ι] {o : OrientedRankedTree ι} (ho : o.WellFormed)
    {a : ι} (ha : a ∈ o.tips) : mergeRank o.rankedClusters a a = leafRank a o := by
  have key : ∀ {o : OrientedRankedTree ι}, o.WellFormed → a ∈ o.tips → o ≠ leaf a →
      leafRank a o ∈ aboveRanks o.rankedClusters a a ∧
        ∀ j ∈ aboveRanks o.rankedClusters a a, leafRank a o ≤ j := by
    intro o ho ha hno
    induction o with
    | leaf b => simp at ha; exact absurd (ha ▸ rfl) hno
    | node k l r ihl ihr =>
      obtain ⟨hd, hkl, hkr, -, hl, hr⟩ := ho
      have hsub : ∀ {B j}, (B, j) ∈ l.rankedClusters → B ⊆ l.tips :=
        fun h => subset_tips_of_mem_rankedClusters h
      have hsubr : ∀ {B j}, (B, j) ∈ r.rankedClusters → B ⊆ r.tips :=
        fun h => subset_tips_of_mem_rankedClusters h
      have hroot : k ∈ aboveRanks (node k l r).rankedClusters a a :=
        mem_aboveRanks.2 ⟨_, root_mem_rankedClusters k l r, ha, ha⟩
      by_cases hlf : l = leaf a ∨ r = leaf a
      · rw [leafRank_node_of_leaf hlf]
        refine ⟨hroot, fun j hj => ?_⟩
        obtain ⟨B, hB, haB, -⟩ := mem_aboveRanks.1 hj
        simp only [rankedClusters, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq] at hB
        rcases hB with ⟨-, rfl⟩ | hB | hB
        · exact le_rfl
        · rcases hlf with e | e
          · simp [e, rankedClusters] at hB
          · exact absurd (by rw [e]; simp) (Finset.disjoint_left.1 hd (hsub hB haB))
        · rcases hlf with e | e
          · exact absurd (by rw [e]; simp) (Finset.disjoint_right.1 hd (hsubr hB haB))
          · simp [e, rankedClusters] at hB
      · push Not at hlf
        rcases Finset.mem_union.1 ha with hal | har
        · rw [leafRank_node_left hd hal hlf.1]
          obtain ⟨m1, m2⟩ := ihl hl hal hlf.1
          refine ⟨?_, fun j hj => ?_⟩
          · obtain ⟨B, hB, haB, -⟩ := mem_aboveRanks.1 m1
            exact mem_aboveRanks.2 ⟨B, mem_rankedClusters_left r hB, haB, haB⟩
          · obtain ⟨B, hB, haB, -⟩ := mem_aboveRanks.1 hj
            simp only [rankedClusters, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq] at hB
            rcases hB with ⟨-, rfl⟩ | hB | hB
            · exact (hkl _ (leafRank_mem_ranks hal hlf.1)).le
            · exact m2 j (mem_aboveRanks.2 ⟨B, hB, haB, haB⟩)
            · exact absurd (hsubr hB haB) (Finset.disjoint_left.1 hd hal)
        · rw [leafRank_node_right hd har hlf.2]
          obtain ⟨m1, m2⟩ := ihr hr har hlf.2
          refine ⟨?_, fun j hj => ?_⟩
          · obtain ⟨B, hB, haB, -⟩ := mem_aboveRanks.1 m1
            exact mem_aboveRanks.2 ⟨B, mem_rankedClusters_right l hB, haB, haB⟩
          · obtain ⟨B, hB, haB, -⟩ := mem_aboveRanks.1 hj
            simp only [rankedClusters, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq] at hB
            rcases hB with ⟨-, rfl⟩ | hB | hB
            · exact (hkr _ (leafRank_mem_ranks har hlf.2)).le
            · exact absurd (hsub hB haB) (Finset.disjoint_right.1 hd har)
            · exact m2 j (mem_aboveRanks.2 ⟨B, hB, haB, haB⟩)
  by_cases hno : o = leaf a
  · subst hno
    simp [mergeRank, aboveRanks, rankedClusters, leafRank]
  · obtain ⟨m1, m2⟩ := key ho ha hno
    unfold mergeRank
    simp only [show (aboveRanks o.rankedClusters a a).Nonempty from ⟨_, m1⟩, ↓reduceDIte]
    exact le_antisymm (Finset.min'_le _ _ m1) (Finset.le_min' _ _ _ m2)

/-! ### Legality of a ranked tree with heights -/

variable (d : ι → ℝ) (y : ℕ → ℝ)

@[simp] theorem height_withHeights_leaf (i : ι) : (withHeights d y (leaf i)).height = d i := rfl

@[simp] theorem height_withHeights_node (k : ℕ) (l r : OrientedRankedTree ι) :
    (withHeights d y (node k l r)).height = y k := rfl

theorem lower_withHeights (A : Finset ι) (o : OrientedRankedTree ι) :
    OrientedTimeTree.lower A (withHeights d y o) = withHeights (saTimes d A) y o := by
  induction o with
  | leaf i => simp [withHeights, OrientedTimeTree.lower, OrientedTimeTree.mapLeaves, saTimes]
  | node k l r ihl ihr =>
    simp only [withHeights, OrientedTimeTree.lower, OrientedTimeTree.mapLeaves] at ihl ihr ⊢
    rw [ihl, ihr]

theorem mrcaRank_node_cross {k : ℕ} {l r : OrientedRankedTree ι} (hd : Disjoint l.tips r.tips)
    {a b : ι} (ha : a ∈ l.tips) (hb : b ∈ r.tips) : mrcaRank a b (node k l r) = k := by
  have hbl : b ∉ l.tips := fun h => Finset.disjoint_left.1 hd h hb
  have har : a ∉ r.tips := fun h => Finset.disjoint_left.1 hd ha h
  simp [mrcaRank, hbl, har]

theorem mrcaRank_node_left {k : ℕ} {l : OrientedRankedTree ι} (r : OrientedRankedTree ι)
    {a b : ι} (ha : a ∈ l.tips) (hb : b ∈ l.tips) : mrcaRank a b (node k l r) = mrcaRank a b l := by
  simp [mrcaRank, ha, hb]

theorem mrcaRank_node_right {k : ℕ} {l r : OrientedRankedTree ι} (hd : Disjoint l.tips r.tips)
    {a b : ι} (ha : a ∈ r.tips) (hb : b ∈ r.tips) : mrcaRank a b (node k l r) = mrcaRank a b r := by
  have hal : a ∉ l.tips := fun h => Finset.disjoint_left.1 hd h ha
  simp [mrcaRank, hal, ha, hb]

/-- **A ranked tree with heights is legal**, with sampled ancestors exactly `A`, when the heights
increase with the rank, the ages are nonnegative, every tip is strictly below the vertices above
it once the ancestors are moved down by `1` (`saTimes d A`), each ancestor is at the height of its
parent, and no two ancestors share a parent. -/
theorem saForm_withHeights (A : Finset ι) {o : OrientedRankedTree ι} (ho : o.WellFormed)
    {S : Set ℕ} (hS : ↑o.ranks ⊆ S) (hy : StrictMonoOn y S) (h0 : ∀ a ∈ o.tips, 0 ≤ d a)
    (hlt : ∀ a ∈ o.tips, ∀ b ∈ o.tips, a ≠ b → saTimes d A a < y (mrcaRank a b o))
    (hanc : ∀ a ∈ A, a ∈ o.tips → o ≠ leaf a → y (leafRank a o) = d a)
    (hinj : ∀ a ∈ A, ∀ b ∈ A, a ∈ o.tips → b ∈ o.tips → leafRank a o = leafRank b o → a = b) :
    OrientedTimeTree.SAForm (withHeights d y o) ∧
      ((∀ i, o ≠ leaf i) → OrientedTimeTree.ancestors (withHeights d y o) = A ∩ o.tips) := by
  induction o with
  | leaf i => exact ⟨h0 i (by simp), fun h => absurd rfl (h i)⟩
  | node k l r ihl ihr =>
    obtain ⟨hd, hkl, hkr, -, hl, hr⟩ := ho
    have hSk : k ∈ S := hS (by simp [ranks])
    have hSl : ↑l.ranks ⊆ S := fun j hj => hS (by simp [ranks, Finset.mem_coe.1 hj])
    have hSr : ↑r.ranks ⊆ S := fun j hj => hS (by simp [ranks, Finset.mem_coe.1 hj])
    have hd' := Finset.disjoint_left.1 hd
    -- a child `c` of the node, with sibling `c'`
    have side : ∀ c c' : OrientedRankedTree ι, Disjoint c.tips c'.tips → ↑c.ranks ⊆ S →
        (∀ j ∈ c.ranks, j < k) →
        (∀ a ∈ c.tips, ∀ b ∈ c'.tips, mrcaRank a b (node k l r) = k) →
        (∀ a, c = leaf a → leafRank a (node k l r) = k) →
        (c.tips ⊆ (node k l r).tips) → (c'.tips ⊆ (node k l r).tips) →
        (withHeights d y c).height ≤ y k ∧
        ((withHeights d y c).height = y k → ∃ a ∈ A, c = leaf a) ∧
        (∀ a, c = leaf a → OrientedTimeTree.zeroAt (y k) (withHeights d y c) = A ∩ c.tips) ∧
        ((∀ a, c ≠ leaf a) → OrientedTimeTree.zeroAt (y k) (withHeights d y c) = ∅) := by
      intro c c' hdc hcS hck hcross hpar hcsub hc'sub
      cases c with
      | node k' c1 c2 =>
        have hk' : y k' < y k := hy (hcS (by simp [ranks])) hSk (hck k' (by simp [ranks]))
        refine ⟨hk'.le, fun e => absurd e hk'.ne, fun a e => absurd e (by simp), fun _ => ?_⟩
        simp [withHeights]
      | leaf a =>
        obtain ⟨b, hb⟩ := tips_nonempty c'
        have hab : a ≠ b := by
          rintro rfl
          exact Finset.disjoint_left.1 hdc (Finset.mem_singleton_self a) hb
        have ha' : a ∈ (node k l r).tips := hcsub (Finset.mem_singleton_self a)
        by_cases haA : a ∈ A
        · have hy : y k = d a := by
            rw [← hpar a rfl]
            exact hanc a haA ha' (by simp)
          refine ⟨le_of_eq hy.symm, fun _ => ⟨a, haA, rfl⟩, fun a' e => ?_,
            fun h => absurd rfl (h a)⟩
          cases e
          simp [withHeights, hy, haA]
        · have hlt' := hlt a ha' b (hc'sub hb) hab
          rw [hcross a (Finset.mem_singleton_self a) b hb, saTimes] at hlt'
          simp only [haA, ↓reduceIte] at hlt'
          refine ⟨hlt'.le, fun e => absurd e hlt'.ne, fun a' e => ?_, fun h => absurd rfl (h a)⟩
          cases e
          simp [withHeights, hlt'.ne, haA]
    have hsubl : l.tips ⊆ (node k l r).tips := fun x hx => by simp [hx]
    have hsubr : r.tips ⊆ (node k l r).tips := fun x hx => by simp [hx]
    have hL := side l r hd hSl hkl (fun a ha b hb => mrcaRank_node_cross hd ha hb)
      (fun a e => leafRank_node_of_leaf (Or.inl e)) hsubl hsubr
    have hR := side r l hd.symm hSr hkr
      (fun a ha b hb => by rw [mrcaRank_symm]; exact mrcaRank_node_cross hd hb ha)
      (fun a e => leafRank_node_of_leaf (Or.inr e)) hsubr hsubl
    have IHl := ihl hl hSl (fun a ha => h0 a (hsubl ha))
      (fun a ha b hb hab => by rw [← mrcaRank_node_left r ha hb]; exact hlt a (hsubl ha) b (hsubl hb) hab)
      (fun a haA ha hne => by
        rw [← leafRank_node_left hd ha hne]; exact hanc a haA (hsubl ha) (by simp))
      (fun a haA b hbA ha hb e => by
        by_cases hla : l = leaf a
        · subst hla; simp at hb; exact hb.symm
        by_cases hlb : l = leaf b
        · subst hlb; simp at ha; exact ha
        exact hinj a haA b hbA (hsubl ha) (hsubl hb)
          (by rw [leafRank_node_left hd ha hla, leafRank_node_left hd hb hlb, e]))
    have IHr := ihr hr hSr (fun a ha => h0 a (hsubr ha))
      (fun a ha b hb hab => by
        rw [← mrcaRank_node_right hd ha hb]; exact hlt a (hsubr ha) b (hsubr hb) hab)
      (fun a haA ha hne => by
        rw [← leafRank_node_right hd ha hne]; exact hanc a haA (hsubr ha) (by simp))
      (fun a haA b hbA ha hb e => by
        by_cases hra : r = leaf a
        · subst hra; simp at hb; exact hb.symm
        by_cases hrb : r = leaf b
        · subst hrb; simp at ha; exact ha
        exact hinj a haA b hbA (hsubr ha) (hsubr hb)
          (by rw [leafRank_node_right hd ha hra, leafRank_node_right hd hb hrb, e]))
    have hsum : ∀ c : OrientedRankedTree ι,
        (withHeights d y c).height ≤ y k ∧
        ((withHeights d y c).height = y k → ∃ a ∈ A, c = leaf a) ∧
        (∀ a, c = leaf a → OrientedTimeTree.zeroAt (y k) (withHeights d y c) = A ∩ c.tips) ∧
        ((∀ a, c ≠ leaf a) → OrientedTimeTree.zeroAt (y k) (withHeights d y c) = ∅) →
        ((∀ i, c ≠ leaf i) → OrientedTimeTree.ancestors (withHeights d y c) = A ∩ c.tips) →
        OrientedTimeTree.zeroAt (y k) (withHeights d y c) ∪
          OrientedTimeTree.ancestors (withHeights d y c) = A ∩ c.tips := by
      intro c hc hanc'
      by_cases hlf : ∃ a, c = leaf a
      · obtain ⟨a, rfl⟩ := hlf
        rw [hc.2.2.1 a rfl]
        simp [withHeights]
      · push Not at hlf
        rw [hc.2.2.2 hlf, hanc' hlf, Finset.empty_union]
    refine ⟨⟨by simpa using hd, hL.1, hR.1, fun e => ?_, fun e => ?_, ?_, IHl.1, IHr.1⟩, fun _ => ?_⟩
    · obtain ⟨a, -, rfl⟩ := hL.2.1 e; trivial
    · obtain ⟨a, -, rfl⟩ := hR.2.1 e; trivial
    · rintro ⟨e1, e2⟩
      obtain ⟨a, haA, rfl⟩ := hL.2.1 e1
      obtain ⟨b, hbA, rfl⟩ := hR.2.1 e2
      have := hinj a haA b hbA (by simp) (by simp)
        (by rw [leafRank_node_of_leaf (Or.inl rfl), leafRank_node_of_leaf (Or.inr rfl)])
      subst this
      exact Finset.disjoint_left.1 hd (Finset.mem_singleton_self a) (Finset.mem_singleton_self a)
    · have e1 := hsum l hL IHl.2
      have e2 := hsum r hR IHr.2
      simp only [withHeights, OrientedTimeTree.ancestors_node, tips_node] at e1 e2 ⊢
      rw [Finset.inter_union_distrib_left, ← e1, ← e2]
      ac_rfl

theorem leafList_withHeights (d' : ι → ℝ) (y' : ℕ → ℝ) (o : OrientedRankedTree ι) :
    OrientedTimeTree.leafList (withHeights d y o) = OrientedTimeTree.leafList (withHeights d' y' o) := by
  induction o with
  | leaf i => rfl
  | node k l r ihl ihr => simp only [withHeights, OrientedTimeTree.leafList, ihl, ihr]

end OrientedRankedTree

open OrientedTimeTree OrientedRankedTree

/-! ### The tree with given ages and heights, as a point of the universal space -/

namespace OrientedSATree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The oriented tree with shape `o`, the leaf `i` at age `q.1 i` and the vertex of rank `k` at
height `q.2 k`. -/
noncomputable def wH (q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) (o : OrientedRankedTree ι) :
    OrientedTimeTree ι :=
  withHeights q.1 (extHeights q.2) o

theorem measurable_extHeights_apply (k : ℕ) :
    Measurable fun x : Fin (Fintype.card ι - 1) → ℝ => extHeights x k := by
  unfold extHeights
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

theorem measurable_height_wH (o : OrientedRankedTree ι) :
    Measurable fun q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => (wH q o).height := by
  cases o with
  | leaf i => exact (measurable_pi_apply i).comp measurable_fst
  | node k l r => exact (measurable_extHeights_apply k).comp measurable_snd

theorem measurable_toGen_wH (o : OrientedRankedTree ι) :
    Measurable fun q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => (wH q o).toGen := by
  induction o with
  | leaf i =>
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [wH, withHeights, OrientedTimeTree.toGen]
    split_ifs
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact measurable_const
  | node k l r ihl ihr =>
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [wH, withHeights, OrientedTimeTree.toGen, tips_withHeights] at ihl ihr ⊢
    split_ifs
    · exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp ihl)
    · exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp ihr)
    · exact (measurable_extHeights_apply k).comp measurable_snd
    · exact measurable_const

theorem isLeaf_withHeights_iff (d : ι → ℝ) (y : ℕ → ℝ) (o : OrientedRankedTree ι) :
    IsLeaf (withHeights d y o) ↔ ∃ i, o = .leaf i := by
  cases o with
  | leaf i => simp [withHeights, IsLeaf]
  | node => simp [withHeights, IsLeaf]

theorem measurable_saForm_wH (o : OrientedRankedTree ι) :
    Measurable fun q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => SAForm (wH q o) := by
  induction o with
  | leaf i =>
    exact measurableSet_setOfPred.1 (measurableSet_le measurable_const
      ((measurable_pi_apply i).comp measurable_fst))
  | node k l r ihl ihr =>
    have hk : Measurable fun q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => extHeights q.2 k :=
      (measurable_extHeights_apply k).comp measurable_snd
    have hl := measurable_height_wH l
    have hr := measurable_height_wH r
    simp only [wH, withHeights, SAForm, tips_withHeights, isLeaf_withHeights_iff] at ihl ihr hl hr ⊢
    refine measurable_const.and (Measurable.and ?_ (Measurable.and ?_ (Measurable.and
      (Measurable.imp ?_ measurable_const) (Measurable.and (Measurable.imp ?_ measurable_const)
        (Measurable.and (Measurable.not (Measurable.and ?_ ?_)) (ihl.and ihr))))))
    · exact measurableSet_setOfPred.1 (measurableSet_le hl hk)
    · exact measurableSet_setOfPred.1 (measurableSet_le hr hk)
    · exact measurableSet_setOfPred.1 (measurableSet_eq_fun hl hk)
    · exact measurableSet_setOfPred.1 (measurableSet_eq_fun hr hk)
    · exact measurableSet_setOfPred.1 (measurableSet_eq_fun hl hk)
    · exact measurableSet_setOfPred.1 (measurableSet_eq_fun hr hk)

theorem measurable_union_finset {α : Type*} [MeasurableSpace α] {f g : α → Finset ι}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => f a ∪ g a :=
  (measurable_of_countable fun p : Finset ι × Finset ι => p.1 ∪ p.2).comp (hf.prodMk hg)

theorem measurable_ancestors_wH (o : OrientedRankedTree ι) :
    Measurable fun q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => ancestors (wH q o) := by
  induction o with
  | leaf i => exact measurable_const
  | node k l r ihl ihr =>
    have hk : Measurable fun q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => extHeights q.2 k :=
      (measurable_extHeights_apply k).comp measurable_snd
    have hz : ∀ c : OrientedRankedTree ι, Measurable fun q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) =>
        zeroAt (extHeights q.2 k) (wH q c) := by
      intro c
      cases c with
      | leaf i =>
        simp only [wH, withHeights, zeroAt_leaf]
        exact Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) hk)
          measurable_const measurable_const
      | node => simp only [wH, withHeights, zeroAt_node]; exact measurable_const
    simp only [wH, withHeights, ancestors_node] at ihl ihr hz ⊢
    exact measurable_union_finset (measurable_union_finset (measurable_union_finset (hz l) (hz r))
      ihl) ihr

/-- A legal tree on all the taxa exists. -/
instance [Nonempty ι] : Nonempty (OrientedSATree ι) := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 := ⟨Fintype.card ι - 1, by
    have := Fintype.card_pos (α := ι); omega⟩
  set e : Fin (n + 1) ≃ ι := (finCongr hn.symm).trans (Fintype.equivFin ι).symm
  set o := ofPair (e, Equiv.refl (Fin n))
  have ho := isRanked_ofPair (e, Equiv.refl (Fin n))
  have hu := tips_ofPair (e, Equiv.refl (Fin n))
  refine ⟨⟨withHeights (fun _ => 0) (fun k => (k : ℝ) + 1) o, ?_, ?_⟩⟩
  · rw [tips_withHeights, hu]
  · refine (saForm_withHeights (fun _ => 0) (fun k => (k : ℝ) + 1) ∅ ho.1 (subset_univ _)
      (fun a _ b _ h => by simpa using h) (fun _ _ => le_rfl) (fun a _ b _ _ => ?_)
      (fun a ha => absurd ha (Finset.notMem_empty a))
      (fun a ha => absurd ha (Finset.notMem_empty a))).1
    simp only [saTimes, Finset.notMem_empty, ↓reduceIte]
    positivity

open Classical in
/-- **The point of the universal space with shape `o`, ages `q.1` and heights `q.2`**; a fixed
point when that tree is not legal. -/
noncomputable def liftTree [Nonempty ι] (q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ))
    (o : OrientedRankedTree ι) : OrientedSATree ι :=
  if h : Legal (wH q o) then ⟨wH q o, h⟩ else Classical.arbitrary _

open Classical in
theorem measurable_liftTree [Nonempty ι] (o : OrientedRankedTree ι) :
    Measurable fun q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => liftTree q o := by
  rw [measurable_iff]
  have hL : MeasurableSet {q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) | Legal (wH q o)} := by
    have e : {q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) | Legal (wH q o)}
        = {q | (wH q o).tips = Finset.univ} ∩ {q | SAForm (wH q o)} := rfl
    rw [e]
    refine MeasurableSet.inter ?_ (measurableSet_setOfPred.2 (measurable_saForm_wH o))
    simp only [wH, tips_withHeights]
    exact MeasurableSet.const _
  have e : (fun q => coords (liftTree q o)) = fun q =>
      if Legal (wH q o) then (ancestors (wH q o), leafList (wH q o), (wH q o).toGen)
      else coords (Classical.arbitrary (OrientedSATree ι)) := by
    funext q
    unfold liftTree
    by_cases h : Legal (wH q o)
    · simp only [h, ↓reduceDIte, ↓reduceIte]; rfl
    · simp only [h, ↓reduceDIte, ↓reduceIte]
  rw [e]
  refine Measurable.ite hL ((measurable_ancestors_wH o).prodMk (Measurable.prodMk ?_
    (measurable_toGen_wH o))) measurable_const
  have : (fun q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => leafList (wH q o))
      = fun _ => leafList (withHeights (fun _ : ι => (0 : ℝ)) (fun _ => 0) o) := by
    funext q; exact leafList_withHeights _ _ _ _ o
  rw [this]
  exact measurable_const

theorem mk_congr {o o' : OrientedTimeTree ι} (h : o = o') {ho : o.WellFormed}
    {ho' : o'.WellFormed} : TimeTree.mk o ho = TimeTree.mk o' ho' := by
  subst h; rfl

/-- **The tree of `saRef d` with ancestors `A`, ranked tree `[o]` and heights `x`, written with
zero-length leaves, is legal and forgets to it**, for nonnegative ages, valid heights, and each
ancestor at the height of its parent. -/
theorem liftTree_spec [Nonempty ι] {A : Finset ι} {o : OrientedRankedTree ι} (ho : o.IsRanked)
    (hu : o.tips = Finset.univ) (hfit : FitsAncestors (RankedTree.mk o ho) A) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) {x : Fin (Fintype.card ι - 1) → ℝ}
    (hx : x ∈ validHeights (saTimes d A) (RankedTree.mk o ho))
    (hW : ∀ a ∈ A, ∀ h : parentRank (RankedTree.mk o ho) a < Fintype.card ι - 1,
      x ⟨_, h⟩ = d a) :
    ∃ h : Legal (wH (d, x) o), liftTree (d, x) o = ⟨wH (d, x) o, h⟩ ∧
      forget (liftTree (d, x) o) = (A, treeOfHeights (saTimes d A) (RankedTree.mk o ho) x) := by
  set τ := RankedTree.mk o ho
  have hsm : StrictMono x := by
    obtain ⟨t, htd, ht, htG, -⟩ := rankedOfGen_eq_some_iff.1 hx.1
    rw [← hx.2, ← htG]
    exact strictMono_rankHeights_toGen t ht htd
  have hS : ↑o.ranks ⊆ Set.Iio (Fintype.card ι - 1) := by
    intro k hk
    rw [Finset.mem_coe, ranks_eq_range ho hu] at hk
    exact Set.mem_Iio.2 (Finset.mem_range.1 hk)
  have hy := strictMonoOn_extHeights hsm
  have hpr : ∀ a, parentRank τ a = leafRank a o := fun a => by
    unfold parentRank
    rw [RankedTree.rankedClusters_mk]
    exact mergeRank_self_eq_leafRank ho.1 (hu ▸ Finset.mem_univ a)
  have hlt : ∀ a ∈ o.tips, ∀ b ∈ o.tips, a ≠ b →
      saTimes d A a < extHeights x (mrcaRank a b o) := by
    intro a ha b hb hab
    have := lt_genOf_of_mem_validHeights hx hab
    rwa [genOf_mk _ ho hu, toGen_withHeights _ _ ho.1 hab ha hb] at this
  have hanc : ∀ a ∈ A, a ∈ o.tips → o ≠ .leaf a → extHeights x (leafRank a o) = d a := by
    intro a haA _ _
    have h := hfit.1 a haA
    rw [← hpr]
    simp only [extHeights, h, ↓reduceDIte]
    exact hW a haA h
  have hinj : ∀ a ∈ A, ∀ b ∈ A, a ∈ o.tips → b ∈ o.tips → leafRank a o = leafRank b o → a = b :=
    fun a haA b hbA _ _ e => hfit.2 haA hbA (by rw [hpr, hpr, e])
  obtain ⟨hF, hanc'⟩ := saForm_withHeights d (extHeights x) A ho.1 hS hy (fun a _ => hd a) hlt
    hanc hinj
  have hL : Legal (wH (d, x) o) := ⟨by simp [wH, hu], hF⟩
  have hA : ancestors (wH (d, x) o) = A := by
    by_cases hl : ∃ i, o = .leaf i
    · obtain ⟨i, rfl⟩ := hl
      have hc : Fintype.card ι = 1 := by
        rw [← Finset.card_univ, ← hu]; rfl
      have : A = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun a haA => ?_
        have := hfit.1 a haA
        omega
      simp [wH, withHeights, this]
    · push Not at hl
      rw [wH, hanc' hl, hu, Finset.inter_univ]
  have e1 : liftTree (d, x) o = ⟨wH (d, x) o, hL⟩ := by
    unfold liftTree
    simp only [hL, ↓reduceDIte]
    rfl
  refine ⟨hL, e1, ?_⟩
  rw [e1]
  refine Prod.ext hA ?_
  have hwf : (wH (saTimes d A, x) o).WellFormed :=
    wellFormed_withHeights _ _ ho.1 hS hy fun a ha b hb hab => hlt a ha b hb hab
  have htu : (TimeTree.mk _ hwf).tips = Finset.univ := by simp [wH, hu]
  show TimeTree.mk (lower (ancestors (wH (d, x) o)) (wH (d, x) o)) _ = _
  rw [mk_congr (o' := wH (saTimes d A, x) o) (by rw [hA, wH, wH, lower_withHeights])
    (ho' := hwf), treeOfHeights, genOf_mk _ ho hu, ← treeOfGen_toGen _ htu]
  rfl

/-! ### The orientations of a sampled-ancestor tree -/

/-- The sampling times of a sampled-ancestor tree: the dummy heights of the ancestors moved back
up by `1`. -/
noncomputable def agesOf (p : SATree ι) (i : ι) : ℝ :=
  p.2.toGen i i + if i ∈ p.1 then 1 else 0

/-- The heights of the interior vertices in order of rank. -/
noncomputable def heightsOf (p : SATree ι) : Fin (Fintype.card ι - 1) → ℝ :=
  rankHeights p.2.toGen (Fintype.card ι - 1)

open Classical in
/-- The ranked tree, when the time-tree is on all the taxa with distinct heights. -/
noncomputable def rankedOf (p : SATree ι) : Option (RankedTrees ι) :=
  if h : ∃ τ : RankedTrees ι, rankedOfGen p.2.toGen = some τ.1 then some h.choose else none

/-- The orientation `ε` of a ranked tree: a fixed orientation, with the children of the vertex
of rank `k` swapped when `ε k`. -/
noncomputable def shapeOf (ε : Fin (Fintype.card ι - 1) → Bool) (τ : RankedTree ι) :
    OrientedRankedTree ι :=
  flip (fun k => if h : k < Fintype.card ι - 1 then ε ⟨k, h⟩ else false) (Quotient.out τ).1

/-- The orientation `ε` of `p`, given its ranked tree `c`. -/
noncomputable def orientAt [Nonempty ι] (ε : Fin (Fintype.card ι - 1) → Bool)
    (c : Option (RankedTrees ι)) (p : SATree ι) : OrientedSATree ι :=
  match c with
  | some τ => liftTree (agesOf p, heightsOf p) (shapeOf ε τ.1)
  | none => Classical.arbitrary _

/-- **The orientation `ε` of the sampled-ancestor tree `p`**: the leaves at their ages, the
vertex of rank `k` at the `k`-th height, and the children of the vertex of rank `k` of a fixed
orientation of the ranked tree swapped when `ε k`. -/
noncomputable def orientSA [Nonempty ι] (ε : Fin (Fintype.card ι - 1) → Bool) (p : SATree ι) :
    OrientedSATree ι :=
  orientAt ε (rankedOf p) p

open Classical in
theorem rankedOf_eq_some_iff {p : SATree ι} {τ : RankedTrees ι} :
    rankedOf p = some τ ↔ rankedOfGen p.2.toGen = some τ.1 := by
  unfold rankedOf
  constructor
  · intro h
    split_ifs at h with hex
    rw [Option.some.injEq] at h
    rw [← h]
    exact hex.choose_spec
  · intro h
    have hex : ∃ τ : RankedTrees ι, rankedOfGen p.2.toGen = some τ.1 := ⟨τ, h⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    exact Subtype.ext (Option.some.inj (hex.choose_spec.symm.trans h))

open Classical in
theorem rankedOf_eq_none_iff {p : SATree ι} :
    rankedOf p = none ↔ rankedOfGen p.2.toGen = none := by
  unfold rankedOf
  constructor
  · intro h
    split_ifs at h with hex
    push Not at hex
    cases e : rankedOfGen p.2.toGen with
    | none => rfl
    | some r => exact absurd e (hex ⟨r, tips_of_rankedOfGen e⟩)
  · intro h
    have hex : ¬∃ τ : RankedTrees ι, rankedOfGen p.2.toGen = some τ.1 := by
      rintro ⟨τ, hτ⟩
      rw [h] at hτ
      cases hτ
    simp only [hex, ↓reduceDIte]

local instance instMeasurableSpaceOptionRankedTrees : MeasurableSpace (Option (RankedTrees ι)) := ⊤

local instance : DiscreteMeasurableSpace (Option (RankedTrees ι)) := ⟨fun _ => trivial⟩

theorem measurable_rankedOf : Measurable (rankedOf (ι := ι)) := by
  refine measurable_to_countable' fun c => ?_
  cases c with
  | some τ =>
    have e : rankedOf ⁻¹' {some τ} = {p : SATree ι | rankedOfGen p.2.toGen = some τ.1} := by
      ext p; exact rankedOf_eq_some_iff
    rw [e]
    exact (TimeTree.measurable_toGen.comp measurable_snd) (measurableSet_rankedOfGen_eq_some τ.1)
  | none =>
    have e : rankedOf ⁻¹' {none} = {p : SATree ι | rankedOfGen p.2.toGen = none} := by
      ext p; exact rankedOf_eq_none_iff
    rw [e]
    exact (TimeTree.measurable_toGen.comp measurable_snd) measurableSet_rankedOfGen_eq_none

theorem measurable_agesOf : Measurable (agesOf (ι := ι)) := by
  refine measurable_pi_iff.2 fun i => Measurable.add ?_ ?_
  · exact TimeTree.measurable_toGen_apply i i |>.comp measurable_snd
  · exact Measurable.ite (show MeasurableSet {p : SATree ι | i ∈ p.1} from
      measurable_fst (MeasurableSet.of_discrete (s := {A : Finset ι | i ∈ A})))
      measurable_const measurable_const

theorem measurable_heightsOf : Measurable (heightsOf (ι := ι)) :=
  (measurable_rankHeights _).comp (TimeTree.measurable_toGen.comp measurable_snd)

/-- **The orientations are measurable.** -/
theorem measurable_orientSA [Nonempty ι] (ε : Fin (Fintype.card ι - 1) → Bool) :
    Measurable (orientSA (ι := ι) ε) := by
  have h : Measurable fun q : SATree ι × Option (RankedTrees ι) => orientAt ε q.2 q.1 := by
    refine measurable_from_prod_countable_left fun c => ?_
    cases c with
    | some τ =>
      exact (measurable_liftTree _).comp (measurable_agesOf.prodMk measurable_heightsOf)
    | none => exact measurable_const
  exact h.comp (measurable_id.prodMk measurable_rankedOf)

theorem shapeOf_spec (ε : Fin (Fintype.card ι - 1) → Bool) (τ : RankedTrees ι) :
    ∃ ho : (shapeOf ε τ.1).IsRanked, (shapeOf ε τ.1).tips = Finset.univ ∧
      RankedTree.mk (shapeOf ε τ.1) ho = τ.1 := by
  have hiso := iso_flip (fun k => if h : k < Fintype.card ι - 1 then ε ⟨k, h⟩ else false)
    (Quotient.out τ.1).1
  have hr : (Quotient.out τ.1).1.IsRanked := (Quotient.out τ.1).2
  have hmk : RankedTree.mk (Quotient.out τ.1).1 hr = τ.1 := Quotient.out_eq τ.1
  refine ⟨hiso.isRanked hr, ?_, ?_⟩
  · rw [shapeOf, hiso.tips_eq]
    exact (congrArg RankedTree.tips hmk).trans τ.2
  · exact (RankedTree.mk_eq_mk.2 hiso.symm).trans hmk

/-- **On the support of `saRef d`, each orientation is a legal tree that forgets to the tree.** -/
theorem orientSA_spec [Nonempty ι] {A : Finset ι} {τ : RankedTrees ι}
    (hfit : FitsAncestors τ.1 A) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    {x : Fin (Fintype.card ι - 1) → ℝ} (hx : x ∈ validHeights (saTimes d A) τ.1)
    (hW : ∀ a ∈ A, ∀ h : parentRank τ.1 a < Fintype.card ι - 1, x ⟨_, h⟩ = d a)
    (ε : Fin (Fintype.card ι - 1) → Bool) :
    ∃ h : Legal (wH (d, x) (shapeOf ε τ.1)),
      orientSA ε (A, treeOfHeights (saTimes d A) τ.1 x) = ⟨wH (d, x) (shapeOf ε τ.1), h⟩ ∧
      forget (orientSA ε (A, treeOfHeights (saTimes d A) τ.1 x))
        = (A, treeOfHeights (saTimes d A) τ.1 x) := by
  set p : SATree ι := (A, treeOfHeights (saTimes d A) τ.1 x)
  obtain ⟨t, -, ht, htG, -⟩ := rankedOfGen_eq_some_iff.1 hx.1
  have hG : p.2.toGen = genOf (saTimes d A) τ.1 x := toGen_treeOfGen ⟨t, ht, htG⟩
  have hr : rankedOf p = some τ := rankedOf_eq_some_iff.2 (by rw [hG]; exact hx.1)
  have hh : heightsOf p = x := by unfold heightsOf; rw [hG]; exact hx.2
  have ha : agesOf p = d := by
    funext i
    unfold agesOf
    rw [hG]
    simp only [genOf, ↓reduceIte, saTimes]
    split_ifs <;> simp_all
  have e : orientSA ε p = liftTree (d, x) (shapeOf ε τ.1) := by
    unfold orientSA
    rw [hr, orientAt, ha, hh]
  obtain ⟨ho, hu, hmk⟩ := shapeOf_spec ε τ
  rw [← hmk] at hfit hx hW
  obtain ⟨hL, h1, h2⟩ := liftTree_spec ho hu hfit hd hx hW
  rw [hmk] at h2
  exact ⟨hL, e.trans h1, e ▸ h2⟩

/-! ### Almost every tree of the reference measure -/

theorem measurable_tips : Measurable (TimeTree.tips (ι := ι)) :=
  fun S _ => TimeTree.measurableSet_tips_mem S

/-- Fixed points of a measurable map of sampled-ancestor trees form a measurable set. -/
theorem measurableSet_eq_self {f : SATree ι → SATree ι} (hf : Measurable f) :
    MeasurableSet {p | f p = p} := by
  have e : {p | f p = p} = (⋃ B : Finset ι, {p : SATree ι | (f p).1 = B} ∩ {p | p.1 = B}) ∩
      ((⋃ U : Finset ι, {p : SATree ι | (f p).2.tips = U} ∩ {p | p.2.tips = U}) ∩
        ⋂ a, ⋂ b, {p : SATree ι | (f p).2.toGen a b = p.2.toGen a b}) := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
    constructor
    · intro h
      rw [h]
      exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, fun _ _ => rfl⟩
    · rintro ⟨⟨B, h1, h2⟩, ⟨U, h3, h4⟩, h5⟩
      exact Prod.ext (h1.trans h2.symm) (TimeTree.ext_toGen (h3.trans h4.symm)
        fun a _ b _ => h5 a b)
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.iUnion fun B => ?_) (MeasurableSet.inter
    (MeasurableSet.iUnion fun U => ?_) (MeasurableSet.iInter fun a => MeasurableSet.iInter
      fun b => measurableSet_eq_fun ((TimeTree.measurable_toGen_apply a b).comp
        (measurable_snd.comp hf)) ((TimeTree.measurable_toGen_apply a b).comp measurable_snd)))
  · exact ((measurable_fst.comp hf) (measurableSet_singleton B)).inter
      (measurable_fst (measurableSet_singleton B))
  · exact ((measurable_tips.comp (measurable_snd.comp hf)) (measurableSet_singleton U)).inter
      ((measurable_tips.comp measurable_snd) (measurableSet_singleton U))

/-- Almost every height vector has each ancestor at its sampling time. -/
theorem ae_saHeightMeasure_anc [Nonempty ι] (d : ι → ℝ) {A : Finset ι} {τ : RankedTree ι}
    (hfit : FitsAncestors τ A) :
    ∀ᵐ x ∂saHeightMeasure d A τ,
      ∀ a ∈ A, ∀ h : parentRank τ a < Fintype.card ι - 1, x ⟨_, h⟩ = d a := by
  have key : ∀ a, ∀ᵐ x ∂saHeightMeasure d A τ,
      a ∈ A → ∀ h : parentRank τ a < Fintype.card ι - 1, x ⟨_, h⟩ = d a := by
    intro a
    by_cases haA : a ∈ A
    · have h := hfit.1 a haA
      set j : Fin (Fintype.card ι - 1) := ⟨parentRank τ a, h⟩
      have hc : saCoord d A τ j = Measure.dirac (d a) := by
        unfold saCoord
        have hex : ∃ a' ∈ A, parentRank τ a' = j := ⟨a, haA, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hs := hex.choose_spec
        rw [hfit.2 hs.1 haA hs.2]
      have h0 : saHeightMeasure d A τ (Function.eval j ⁻¹' {d a}ᶜ) = 0 := by
        unfold saHeightMeasure
        refine Measure.pi_eval_preimage_null _ ?_
        rw [hc, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
        simp
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _ _
      simpa using hx
    · exact Filter.Eventually.of_forall fun x h => absurd h haA
  filter_upwards [ae_all_iff.2 key] with x hx a ha h using hx a ha h

/-- **A measurable property that holds at every tree built from ancestors that fit, valid
heights and each ancestor at its sampling time holds almost everywhere for `saRef d`.** -/
theorem ae_saRef_of [Nonempty ι] {d : ι → ℝ} {P : SATree ι → Prop} (hP : MeasurableSet {p | P p})
    (h : ∀ (A : Finset ι) (τ : RankedTrees ι), FitsAncestors τ.1 A →
      ∀ x ∈ validHeights (saTimes d A) τ.1,
        (∀ a ∈ A, ∀ h : parentRank τ.1 a < Fintype.card ι - 1, x ⟨_, h⟩ = d a) →
          P (A, treeOfHeights (saTimes d A) τ.1 x)) :
    ∀ᵐ p ∂saRef d, P p := by
  classical
  unfold saRef saFiberRef
  rw [Measure.ae_sum_iff]
  intro A
  rw [ae_map_iff measurable_prodMk_left.aemeasurable hP, Measure.ae_sum_iff]
  intro τ
  split_ifs with hfit
  · rw [ae_map_iff (measurable_treeOfHeights _ τ.1).aemeasurable
      (show MeasurableSet {y : TimeTree ι | P (A, y)} from measurable_prodMk_left hP),
      ae_restrict_iff' (measurableSet_validHeights _ τ.1)]
    filter_upwards [ae_saHeightMeasure_anc d hfit] with x hW hx using h A τ hfit x hx hW
  · simp

/-- **Almost every tree of `saRef d` is the image of each of its orientations**, for nonnegative
ages. -/
theorem ae_forget_orientSA [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∀ᵐ p ∂saRef d, ∀ ε, forget (orientSA ε p) = p := by
  refine ae_saRef_of (by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun ε =>
      measurableSet_eq_self (f := fun p => forget (orientSA ε p))
        (measurable_forget.comp (measurable_orientSA ε)))
    fun A τ hfit x hx hW ε => (orientSA_spec hfit hd hx hW ε).2.2

/-- Almost every tree of `saRef d` is legal. -/
theorem ae_isLegal [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∀ᵐ p ∂saRef d, p ∈ Set.range (forget (ι := ι)) := by
  filter_upwards [ae_forget_orientSA hd] with p hp
  exact ⟨_, hp (fun _ => false)⟩

/-- **On the support of `saRef d` the `2 ^ (n - 1)` orientations enumerate the fibre exactly
once.** -/
theorem orientSA_bijOn [Nonempty ι] {A : Finset ι} {τ : RankedTrees ι}
    (hfit : FitsAncestors τ.1 A) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    {x : Fin (Fintype.card ι - 1) → ℝ} (hx : x ∈ validHeights (saTimes d A) τ.1)
    (hW : ∀ a ∈ A, ∀ h : parentRank τ.1 a < Fintype.card ι - 1, x ⟨_, h⟩ = d a) :
    Set.BijOn (fun ε => orientSA ε (A, treeOfHeights (saTimes d A) τ.1 x)) univ
      {o | forget o = (A, treeOfHeights (saTimes d A) τ.1 x)} := by
  set p : SATree ι := (A, treeOfHeights (saTimes d A) τ.1 x)
  have hsm : StrictMono x := by
    obtain ⟨t, htd, ht, htG, -⟩ := rankedOfGen_eq_some_iff.1 hx.1
    rw [← hx.2, ← htG]
    exact strictMono_rankHeights_toGen t ht htd
  have hmaps : Set.MapsTo (fun ε => orientSA ε p) univ {o | forget o = p} :=
    fun ε _ => (orientSA_spec hfit hd hx hW ε).2.2
  have hinj : Set.InjOn (fun ε => orientSA ε p) univ := by
    intro ε _ ε' _ h
    obtain ⟨_, e1, -⟩ := orientSA_spec hfit hd hx hW ε
    obtain ⟨_, e2, -⟩ := orientSA_spec hfit hd hx hW ε'
    have h' := congrArg Subtype.val ((e1.symm.trans h).trans e2)
    simp only at h'
    obtain ⟨ho, hu, -⟩ := shapeOf_spec ε τ
    obtain ⟨ho', hu', -⟩ := shapeOf_spec ε' τ
    have hy := strictMonoOn_extHeights hsm
    have hs : shapeOf ε τ.1 = shapeOf ε' τ.1 := by
      have r1 := rankWith_withHeights d (extHeights x) (ranks_eq_range ho hu).le hy
      have r2 := rankWith_withHeights d (extHeights x) (ranks_eq_range ho' hu').le hy
      unfold wH at h'
      rw [← r1, ← r2, h']
    have hr : (Quotient.out τ.1).1.IsRanked := (Quotient.out τ.1).2
    have hu0 : (Quotient.out τ.1).1.tips = Finset.univ :=
      (congrArg RankedTree.tips (Quotient.out_eq τ.1)).trans τ.2
    have hk := eq_of_flip_eq hr.1 hs
    funext j
    have := hk j (by rw [ranks_eq_range hr hu0]; exact Finset.mem_range.2 j.isLt)
    simpa [j.isLt] using this
  refine ⟨hmaps, hinj, ?_⟩
  -- by counting
  have hfib : {o | forget o = p} = {o | forget o = forget (orientSA (fun _ => false) p)} := by
    rw [hmaps (mem_univ (fun _ => false))]
  have hsub : (fun ε => orientSA ε p) '' univ ⊆ {o | forget o = p} := hmaps.image_subset
  have hcard : ((fun ε => orientSA ε p) '' univ).ncard = 2 ^ (Fintype.card ι - 1) := by
    rw [hinj.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hfin := finite_fibre (orientSA (fun _ => false) p)
  rw [← hfib] at hfin
  have := Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, hfib, ncard_fibre]) hfin
  intro o ho
  rw [← this] at ho
  exact ho

/-! ### The reference measure -/

/-- **The reference measure on the universal tree space**, given the tip ages `d`: the counting
measure on the orientations of each tree, times the pull-back of `saRef d`. -/
noncomputable def orientedSARef [Nonempty ι] (d : ι → ℝ) : Measure (OrientedSATree ι) :=
  Measure.sum fun ε : Fin (Fintype.card ι - 1) → Bool => (saRef d).map (orientSA ε)

/-- **A law on sampled-ancestor trees with the orientation chosen uniformly at random.** -/
noncomputable def orientLaw [Nonempty ι] (μ : Measure (SATree ι)) : Measure (OrientedSATree ι) :=
  (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ •
    Measure.sum fun ε : Fin (Fintype.card ι - 1) → Bool => μ.map (orientSA ε)

theorem two_pow_ne_zero' : (2 ^ (Fintype.card ι - 1) : ℝ≥0∞) ≠ 0 := by positivity

theorem two_pow_ne_top' : (2 ^ (Fintype.card ι - 1) : ℝ≥0∞) ≠ ∞ :=
  ENNReal.pow_ne_top ENNReal.ofNat_ne_top

/-- The sum over the orientations, pushed forward, is `2 ^ (n - 1)` times the law, when almost
every tree is the image of each of its orientations. -/
theorem map_forget_sum [Nonempty ι] {μ : Measure (SATree ι)}
    (hμ : ∀ᵐ p ∂μ, ∀ ε, forget (orientSA ε p) = p) :
    (Measure.sum fun ε : Fin (Fintype.card ι - 1) → Bool => μ.map (orientSA ε)).map forget
      = (2 ^ (Fintype.card ι - 1) : ℝ≥0∞) • μ := by
  rw [Measure.map_sum measurable_forget.aemeasurable]
  have e : ∀ ε : Fin (Fintype.card ι - 1) → Bool, (μ.map (orientSA ε)).map forget = μ := by
    intro ε
    rw [Measure.map_map measurable_forget (measurable_orientSA ε)]
    rw [Measure.map_congr (f := forget ∘ orientSA ε) (g := id) (hμ.mono fun p hp => hp ε),
      Measure.map_id]
  simp only [e, Measure.sum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  norm_num

/-- **The push-forward of the reference measure is `2 ^ (n - 1) • saRef d`.** -/
theorem map_forget_orientedSARef [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (orientedSARef d).map forget = (2 ^ (Fintype.card ι - 1) : ℝ≥0∞) • saRef d :=
  map_forget_sum (ae_forget_orientSA hd)

/-- **The uniformly oriented law pushes forward to the law.** -/
theorem map_forget_orientLaw [Nonempty ι] {μ : Measure (SATree ι)}
    (hμ : ∀ᵐ p ∂μ, ∀ ε, forget (orientSA ε p) = p) : (orientLaw μ).map forget = μ := by
  rw [orientLaw, Measure.map_smul _ measurable_forget.aemeasurable, map_forget_sum hμ, smul_smul,
    ENNReal.inv_mul_cancel two_pow_ne_zero' two_pow_ne_top', one_smul]

/-- A law with a density against `saRef d` is carried by the trees that are the image of each of
their orientations. -/
theorem ae_forget_orientSA_of_ac [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    {μ : Measure (SATree ι)} (hμ : μ ≪ saRef d) : ∀ᵐ p ∂μ, ∀ ε, forget (orientSA ε p) = p :=
  hμ.ae_le (ae_forget_orientSA hd)

theorem orientedSARef_eq [Nonempty ι] (d : ι → ℝ) :
    orientedSARef d = (2 ^ (Fintype.card ι - 1) : ℝ≥0∞) • orientLaw (saRef d) := by
  rw [orientLaw, smul_smul, ENNReal.mul_inv_cancel two_pow_ne_zero' two_pow_ne_top', one_smul]
  rfl

/-- **Transfer of densities.** A law with density `f` against `saRef d`, with the orientation
chosen uniformly at random, has density `f ∘ forget / 2 ^ (n - 1)` against `orientedSARef d`. -/
theorem orientLaw_withDensity [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    {f : SATree ι → ℝ≥0∞} (hf : Measurable f) :
    orientLaw ((saRef d).withDensity f)
      = (orientedSARef d).withDensity
          fun o => (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * f (forget o) := by
  have h1 : ∀ ε : Fin (Fintype.card ι - 1) → Bool,
      ((saRef d).withDensity f).map (orientSA ε)
        = ((saRef d).map (orientSA ε)).withDensity (f ∘ forget) := by
    intro ε
    rw [withDensity_map_eq (measurable_orientSA ε) (hf.comp measurable_forget)]
    congr 1
    refine withDensity_congr_ae ?_
    filter_upwards [ae_forget_orientSA hd] with p hp
    simp [hp ε]
  have h2 : (fun o => (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * f (forget o))
      = (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ • (f ∘ forget) := rfl
  rw [orientLaw, h2, withDensity_smul _ (hf.comp measurable_forget), orientedSARef,
    withDensity_sum]
  simp only [h1]

/-- **The transferred law pushes forward to the law with density `f`.** -/
theorem map_forget_orientLaw_withDensity [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (f : SATree ι → ℝ≥0∞) :
    (orientLaw ((saRef d).withDensity f)).map forget = (saRef d).withDensity f :=
  map_forget_orientLaw (ae_forget_orientSA_of_ac hd (withDensity_absolutelyContinuous _ _))

/-- **An orientation-invariant density descends.** A density `g` on the universal space that takes
the same value on all the orientations of a tree is, almost everywhere for `orientedSARef d`, the
density `p ↦ g (orientSA ε p)` composed with `forget`, and its law pushes forward to `2 ^ (n - 1)`
times that density against `saRef d`. -/
theorem withDensity_invariant [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    {g : OrientedSATree ι → ℝ≥0∞} (hg : Measurable g)
    (hinv : ∀ o o', forget o = forget o' → g o = g o') (ε₀ : Fin (Fintype.card ι - 1) → Bool) :
    (orientedSARef d).withDensity g
        = (orientedSARef d).withDensity (fun o => g (orientSA ε₀ (forget o))) ∧
      ((orientedSARef d).withDensity g).map forget
        = (2 ^ (Fintype.card ι - 1) : ℝ≥0∞) • (saRef d).withDensity (fun p => g (orientSA ε₀ p)) := by
  have hg' : Measurable fun p => g (orientSA ε₀ p) := hg.comp (measurable_orientSA ε₀)
  have hae : ∀ᵐ o ∂orientedSARef d, g o = g (orientSA ε₀ (forget o)) := by
    have hS : MeasurableSet {o : OrientedSATree ι | g o = g (orientSA ε₀ (forget o))} := by
      have e : {o : OrientedSATree ι | g o = g (orientSA ε₀ (forget o))}
          = {o | g o ≤ g (orientSA ε₀ (forget o))} ∩ {o | g (orientSA ε₀ (forget o)) ≤ g o} := by
        ext o; simp [le_antisymm_iff]
      rw [e]
      exact (measurableSet_le hg (hg'.comp measurable_forget)).inter
        (measurableSet_le (hg'.comp measurable_forget) hg)
    rw [orientedSARef, Measure.ae_sum_iff]
    intro ε
    rw [ae_map_iff (measurable_orientSA ε).aemeasurable hS]
    filter_upwards [ae_forget_orientSA hd] with p hp
    simp only [hp ε]
    exact hinv _ _ (by rw [hp ε, hp ε₀])
  have h1 := withDensity_congr_ae hae
  refine ⟨h1, ?_⟩
  rw [h1, show (fun o => g (orientSA ε₀ (forget o))) = (fun p => g (orientSA ε₀ p)) ∘ forget from rfl,
    ← withDensity_map_eq measurable_forget hg', map_forget_orientedSARef hd,
    withDensity_smul_measure]

end OrientedSATree

end PhyloLean
