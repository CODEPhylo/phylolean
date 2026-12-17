import PhyloLean.BirthDeath.Forward.Density
import PhyloLean.BirthDeath.IidHeights

/-!
# Oriented ranked trees with heights

The combinatorics that relates planar trees with labelled tips to the ranked trees of tree space.
An oriented ranked tree is its leaves read from left to right and the ranks of its interior
vertices read in the same sweep (`OrientedCount`). The most recent common ancestor of two leaves
is the vertex of largest rank read between them, so with heights increasing in the rank, two tips
meet at the largest height between them: a planar tree with gaps `H` is the oriented ranked tree
whose inorder ranks order the gaps, with heights `H` sorted.

| Object | Meaning |
|---|---|
| `mrcaRank a b o` | the rank of the most recent common ancestor of `a` and `b` |
| `withHeights d x o` | the time-tree with tip `i` at `d i` and the vertex of rank `k` at `x k` |
| `ofPair (e, π)` | the oriented ranked tree with leaves `e 0, e 1, …` and inorder ranks `π 0, π 1, …` |
| `rankedOfPair (e, π)` | its ranked tree |

| Theorem | Statement |
|---|---|
| `mergeRank_eq` | the smallest rank above two tips is the rank of their most recent common ancestor |
| `mrcaRank_eq_sup` | **the most recent common ancestor of the leaves at positions `i < j` has the largest inorder rank between them** |
| `genOf_mk` | the matrix with ranked tree `[o]` and heights `x` is the matrix of `withHeights d x o` |
| `mem_validHeights` | increasing heights with every tip below the vertices above it are valid |
| `rankedOfGen_withHeights` | the same, without the index set of the heights: such a tree has its own ranked tree |
| `card_rankedOfPair_eq`, `sum_rankedOfPair` | **each ranked tree on `n` tips comes from `2 ^ (n - 1)` pairs of orderings** |
| `card_rankedTrees_mul` | so `2 ^ (n - 1)` times the number of ranked trees is `n! (n - 1)!` |
-/

open MeasureTheory Set

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace OrientedRankedTree

variable {ι : Type*} [DecidableEq ι]

/-- The rank of the most recent common ancestor of `a` and `b`. -/
def mrcaRank (a b : ι) : OrientedRankedTree ι → ℕ
  | leaf _ => 0
  | node k l r => if a ∈ tips l ∧ b ∈ tips l then mrcaRank a b l
      else if a ∈ tips r ∧ b ∈ tips r then mrcaRank a b r else k

theorem mrcaRank_symm (a b : ι) (o : OrientedRankedTree ι) : mrcaRank a b o = mrcaRank b a o := by
  induction o with
  | leaf i => rfl
  | node k l r ihl ihr => simp only [mrcaRank, ihl, ihr, and_comm]

theorem mrcaRank_mem_ranks {o : OrientedRankedTree ι} (ho : o.WellFormed) {a b : ι} (hab : a ≠ b)
    (ha : a ∈ o.tips) (hb : b ∈ o.tips) : mrcaRank a b o ∈ o.ranks := by
  induction o with
  | leaf i => simp only [tips_leaf, Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
  | node k l r ihl ihr =>
    obtain ⟨-, -, -, -, hl, hr⟩ := ho
    simp only [mrcaRank, ranks]
    split_ifs with h1 h2
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihl hl h1.1 h1.2))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihr hr h2.1 h2.2))
    · exact Finset.mem_insert_self _ _

/-- The smallest rank of a vertex above `a` and `b` is the rank of their most recent common
ancestor. -/
theorem mergeRank_eq [Fintype ι] {o : OrientedRankedTree ι} (ho : o.WellFormed) {a b : ι} (hab : a ≠ b)
    (ha : a ∈ o.tips) (hb : b ∈ o.tips) :
    mergeRank o.rankedClusters a b = mrcaRank a b o := by
  have key : ∀ {o : OrientedRankedTree ι}, o.WellFormed → a ∈ o.tips → b ∈ o.tips →
      mrcaRank a b o ∈ aboveRanks o.rankedClusters a b ∧
        ∀ j ∈ aboveRanks o.rankedClusters a b, mrcaRank a b o ≤ j := by
    intro o ho ha hb
    induction o with
    | leaf i =>
      simp only [tips_leaf, Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
    | node k l r ihl ihr =>
      obtain ⟨hd, hkl, hkr, -, hl, hr⟩ := ho
      have hsub : ∀ {B j}, (B, j) ∈ l.rankedClusters → B ⊆ l.tips :=
        fun h => subset_tips_of_mem_rankedClusters h
      have hsubr : ∀ {B j}, (B, j) ∈ r.rankedClusters → B ⊆ r.tips :=
        fun h => subset_tips_of_mem_rankedClusters h
      simp only [mrcaRank]
      split_ifs with h1 h2
      · obtain ⟨m1, m2⟩ := ihl hl h1.1 h1.2
        refine ⟨?_, fun j hj => ?_⟩
        · obtain ⟨B, hB, haB, hbB⟩ := mem_aboveRanks.1 m1
          exact mem_aboveRanks.2 ⟨B, mem_rankedClusters_left r hB, haB, hbB⟩
        · obtain ⟨B, hB, haB, hbB⟩ := mem_aboveRanks.1 hj
          simp only [rankedClusters, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq] at hB
          rcases hB with ⟨-, rfl⟩ | hB | hB
          · exact (hkl _ (mrcaRank_mem_ranks hl hab h1.1 h1.2)).le
          · exact m2 j (mem_aboveRanks.2 ⟨B, hB, haB, hbB⟩)
          · exact absurd (hsubr hB haB) (Finset.disjoint_left.1 hd h1.1)
      · obtain ⟨m1, m2⟩ := ihr hr h2.1 h2.2
        refine ⟨?_, fun j hj => ?_⟩
        · obtain ⟨B, hB, haB, hbB⟩ := mem_aboveRanks.1 m1
          exact mem_aboveRanks.2 ⟨B, mem_rankedClusters_right l hB, haB, hbB⟩
        · obtain ⟨B, hB, haB, hbB⟩ := mem_aboveRanks.1 hj
          simp only [rankedClusters, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq] at hB
          rcases hB with ⟨-, rfl⟩ | hB | hB
          · exact (hkr _ (mrcaRank_mem_ranks hr hab h2.1 h2.2)).le
          · exact absurd (hsub hB haB) (Finset.disjoint_right.1 hd h2.1)
          · exact m2 j (mem_aboveRanks.2 ⟨B, hB, haB, hbB⟩)
      · refine ⟨mem_aboveRanks.2 ⟨_, root_mem_rankedClusters k l r, ha, hb⟩, fun j hj => ?_⟩
        obtain ⟨B, hB, haB, hbB⟩ := mem_aboveRanks.1 hj
        simp only [rankedClusters, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq] at hB
        rcases hB with ⟨-, rfl⟩ | hB | hB
        · exact le_rfl
        · exact absurd ⟨hsub hB haB, hsub hB hbB⟩ h1
        · exact absurd ⟨hsubr hB haB, hsubr hB hbB⟩ h2
  obtain ⟨m1, m2⟩ := key ho ha hb
  unfold mergeRank
  simp only [show (aboveRanks o.rankedClusters a b).Nonempty from ⟨_, m1⟩, ↓reduceDIte]
  exact le_antisymm (Finset.min'_le _ _ m1) (Finset.le_min' _ _ _ m2)

/-- **The most recent common ancestor of the leaves at positions `i < j` has the largest rank read
between them.** -/
theorem mrcaRank_eq_sup {o : OrientedRankedTree ι} (ho : o.WellFormed) {i j : ℕ} {a b : ι}
    (hij : i < j) (ha : (leaves o)[i]? = some a) (hb : (leaves o)[j]? = some b) :
    mrcaRank a b o = (Finset.Ico i j).sup fun k => (inorder o).getD k 0 := by
  induction o generalizing i j a b with
  | leaf c =>
    have : j < 1 := by
      have := (List.getElem?_eq_some_iff.1 hb).1; simpa [leaves] using this
    omega
  | node k l r ihl ihr =>
    obtain ⟨hd, hkl, hkr, -, hl, hr⟩ := ho
    have hlen : (leaves l).length = (inorder l).length + 1 := length_leaves l
    set p := (leaves l).length
    simp only [leaves] at ha hb
    simp only [inorder]
    have hKl : ∀ q, q < (inorder l).length →
        (inorder l ++ k :: inorder r).getD q 0 = (inorder l).getD q 0 := fun q hq => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hq]
    have hKk : (inorder l ++ k :: inorder r).getD (inorder l).length 0 = k := by
      simp [List.getD_eq_getElem?_getD]
    have hKr : ∀ q, p ≤ q →
        (inorder l ++ k :: inorder r).getD q 0 = (inorder r).getD (q - p) 0 := fun q hq => by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show q - (inorder l).length = (q - p) + 1 by omega,
        List.getElem?_cons_succ]
    -- ranks below the root
    have hbound : ∀ q, (inorder l ++ k :: inorder r).getD q 0 ≤ k := by
      intro q
      simp only [List.getD_eq_getElem?_getD]
      cases h : (inorder l ++ k :: inorder r)[q]? with
      | none => simp
      | some v =>
        simp only [Option.getD_some]
        have hv := List.mem_of_getElem? h
        rw [List.mem_append, List.mem_cons] at hv
        rcases hv with hv | rfl | hv
        · exact (hkl v ((mem_inorder l v).1 hv)).le
        · exact le_rfl
        · exact (hkr v ((mem_inorder r v).1 hv)).le
    by_cases hj : j < p
    · rw [List.getElem?_append_left (by omega)] at ha
      rw [List.getElem?_append_left hj] at hb
      have ha' : a ∈ l.tips := (mem_leaves l a).1 (List.mem_of_getElem? ha)
      have hb' : b ∈ l.tips := (mem_leaves l b).1 (List.mem_of_getElem? hb)
      simp only [mrcaRank, ha', hb', and_self, ↓reduceIte]
      rw [ihl hl hij ha hb]
      exact Finset.sup_congr rfl fun q hq => (hKl q (by simp at hq; omega)).symm
    · by_cases hi : p ≤ i
      · rw [List.getElem?_append_right hi] at ha
        rw [List.getElem?_append_right (by omega)] at hb
        have ha' : a ∈ r.tips := (mem_leaves r a).1 (List.mem_of_getElem? ha)
        have hb' : b ∈ r.tips := (mem_leaves r b).1 (List.mem_of_getElem? hb)
        have hal : a ∉ l.tips := fun h => Finset.disjoint_left.1 hd h ha'
        simp only [mrcaRank, hal, false_and, ↓reduceIte, ha', hb', and_self]
        rw [ihr hr (by omega) ha hb]
        refine le_antisymm (Finset.sup_le fun q hq => ?_) (Finset.sup_le fun q hq => ?_)
        · simp only [Finset.mem_Ico] at hq
          refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun q =>
            (inorder l ++ k :: inorder r).getD q 0) (Finset.mem_Ico.2 ⟨show i ≤ q + p by omega,
              show q + p < j by omega⟩))
          rw [hKr (q + p) (by omega), Nat.add_sub_cancel]
        · simp only [Finset.mem_Ico] at hq
          rw [hKr q (by omega)]
          exact Finset.le_sup (f := fun q => (inorder r).getD q 0)
            (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      · rw [List.getElem?_append_left (by omega)] at ha
        rw [List.getElem?_append_right (by omega)] at hb
        have ha' : a ∈ l.tips := (mem_leaves l a).1 (List.mem_of_getElem? ha)
        have hb' : b ∈ r.tips := (mem_leaves r b).1 (List.mem_of_getElem? hb)
        have hbl : b ∉ l.tips := fun h => Finset.disjoint_left.1 hd h hb'
        have har : a ∉ r.tips := fun h => Finset.disjoint_left.1 hd ha' h
        simp only [mrcaRank, hbl, and_false, ↓reduceIte, har, false_and]
        refine le_antisymm ?_ (Finset.sup_le fun q _ => hbound q)
        exact hKk.symm.trans_le (Finset.le_sup (f := fun q => (inorder l ++ k :: inorder r).getD q 0)
          (b := (inorder l).length) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))

/-! ### Heights on an oriented ranked tree -/

/-- The time-tree with the tip `i` at height `d i` and the vertex of rank `k` at height `x k`. -/
def withHeights (d : ι → ℝ) (x : ℕ → ℝ) : OrientedRankedTree ι → OrientedTimeTree ι
  | leaf i => .leaf i (d i)
  | node k l r => .node (x k) (withHeights d x l) (withHeights d x r)

variable (d : ι → ℝ) (x : ℕ → ℝ)

@[simp] theorem tips_withHeights (o : OrientedRankedTree ι) : (withHeights d x o).tips = o.tips := by
  induction o with
  | leaf i => rfl
  | node k l r ihl ihr => simp [withHeights, ihl, ihr]

theorem toGen_withHeights_self {o : OrientedRankedTree ι} (ho : o.WellFormed) {a : ι}
    (ha : a ∈ o.tips) : (withHeights d x o).toGen a a = d a := by
  induction o with
  | leaf i =>
    simp only [tips_leaf, Finset.mem_singleton] at ha; subst ha
    exact OrientedTimeTree.toGen_leaf _ _
  | node k l r ihl ihr =>
    obtain ⟨hd, -, -, -, hl, hr⟩ := ho
    have hd' : Disjoint (withHeights d x l).tips (withHeights d x r).tips := by simpa using hd
    rcases Finset.mem_union.1 ha with h | h
    · rw [withHeights, OrientedTimeTree.toGen_node_left _ _ (by simpa using h) (by simpa using h),
        ihl hl h]
    · rw [withHeights, OrientedTimeTree.toGen_node_right _ hd' (by simpa using h) (by simpa using h),
        ihr hr h]

/-- Two tips meet at the height of the rank of their most recent common ancestor. -/
theorem toGen_withHeights {o : OrientedRankedTree ι} (ho : o.WellFormed) {a b : ι} (hab : a ≠ b)
    (ha : a ∈ o.tips) (hb : b ∈ o.tips) :
    (withHeights d x o).toGen a b = x (mrcaRank a b o) := by
  induction o with
  | leaf i =>
    simp only [tips_leaf, Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
  | node k l r ihl ihr =>
    obtain ⟨hd, -, -, -, hl, hr⟩ := ho
    have hd' : Disjoint (withHeights d x l).tips (withHeights d x r).tips := by simpa using hd
    simp only [mrcaRank]
    split_ifs with h1 h2
    · rw [withHeights, OrientedTimeTree.toGen_node_left _ _ (by simpa using h1.1)
        (by simpa using h1.2), ihl hl h1.1 h1.2]
    · rw [withHeights, OrientedTimeTree.toGen_node_right _ hd' (by simpa using h2.1)
        (by simpa using h2.2), ihr hr h2.1 h2.2]
    · rw [withHeights]
      rcases Finset.mem_union.1 ha with ha' | ha'
      · have hb' : b ∈ r.tips := (Finset.mem_union.1 hb).resolve_left fun h => h1 ⟨ha', h⟩
        exact OrientedTimeTree.toGen_node_cross _ hd' (by simpa using ha') (by simpa using hb')
      · have hb' : b ∈ l.tips := (Finset.mem_union.1 hb).resolve_right fun h => h2 ⟨ha', h⟩
        exact OrientedTimeTree.toGen_node_cross' _ hd' (by simpa using ha') (by simpa using hb')

/-- **The tree with heights is well formed** when the heights increase with the rank and every tip
is below the vertices above it. -/
theorem wellFormed_withHeights {o : OrientedRankedTree ι} (ho : o.WellFormed) {S : Set ℕ}
    (hS : ↑o.ranks ⊆ S) (hx : StrictMonoOn x S)
    (hlt : ∀ a ∈ o.tips, ∀ b ∈ o.tips, a ≠ b → d a < x (mrcaRank a b o)) :
    (withHeights d x o).WellFormed := by
  induction o with
  | leaf i => trivial
  | node k l r ihl ihr =>
    obtain ⟨hd, hkl, hkr, -, hl, hr⟩ := ho
    have hSk : k ∈ S := hS (by simp [ranks])
    have hSl : ↑l.ranks ⊆ S := fun j hj => hS (by simp [ranks, Finset.mem_coe.1 hj])
    have hSr : ↑r.ranks ⊆ S := fun j hj => hS (by simp [ranks, Finset.mem_coe.1 hj])
    -- a child is below the node
    have hchild : ∀ (c c' : OrientedRankedTree ι), (∀ j ∈ c.ranks, j < k) → ↑c.ranks ⊆ S →
        (∀ i ∈ c.tips, ∀ b ∈ c'.tips, d i < x k) → c'.tips.Nonempty →
        (withHeights d x c).height < x k := by
      intro c c' hck hcS htip hne
      cases c with
      | leaf i =>
        obtain ⟨b, hb⟩ := hne
        exact htip i (by simp) b hb
      | node k' c1 c2 =>
        have hk' : k' ∈ ranks (node k' c1 c2) := by simp [ranks]
        exact hx (hcS hk') hSk (hck k' hk')
    refine ⟨by simpa using hd, hchild l r hkl hSl (fun i hi b hb => ?_) (tips_nonempty r),
      hchild r l hkr hSr (fun i hi b hb => ?_) (tips_nonempty l),
      ihl hl hSl (fun a ha b hb hab => ?_), ihr hr hSr (fun a ha b hb hab => ?_)⟩
    · have hbl : b ∉ l.tips := fun h => Finset.disjoint_left.1 hd h hb
      have hir : i ∉ r.tips := fun h => Finset.disjoint_left.1 hd hi h
      have := hlt i (by simp [hi]) b (by simp [hb]) (fun h => hbl (h ▸ hi))
      simpa [mrcaRank, hbl, hir] using this
    · have hil : i ∉ l.tips := fun h => Finset.disjoint_left.1 hd h hi
      have hbr : b ∉ r.tips := fun h => Finset.disjoint_left.1 hd hb h
      have := hlt i (by simp [hi]) b (by simp [hb]) (fun h => hil (h ▸ hb))
      simpa [mrcaRank, hil, hbr] using this
    · have := hlt a (by simp [ha]) b (by simp [hb]) hab
      simpa [mrcaRank, ha, hb] using this
    · have hal : a ∉ l.tips := fun h => Finset.disjoint_left.1 hd h ha
      have := hlt a (by simp [ha]) b (by simp [hb]) hab
      simpa [mrcaRank, hal, ha, hb] using this

theorem nodeHeights_withHeights (o : OrientedRankedTree ι) :
    (withHeights d x o).nodeHeights = o.ranks.image x := by
  induction o with
  | leaf i => rfl
  | node k l r ihl ihr =>
    simp only [withHeights, OrientedTimeTree.nodeHeights, ihl, ihr, ranks, Finset.image_insert,
      Finset.image_union]

theorem distinctHeights_withHeights {o : OrientedRankedTree ι} (ho : o.WellFormed) {S : Set ℕ}
    (hS : ↑o.ranks ⊆ S) (hx : StrictMonoOn x S) : (withHeights d x o).DistinctHeights := by
  induction o with
  | leaf i => trivial
  | node k l r ihl ihr =>
    obtain ⟨-, hkl, hkr, hdr, hl, hr⟩ := ho
    have hSk : k ∈ S := hS (by simp [ranks])
    have hSl : ↑l.ranks ⊆ S := fun j hj => hS (by simp [ranks, Finset.mem_coe.1 hj])
    have hSr : ↑r.ranks ⊆ S := fun j hj => hS (by simp [ranks, Finset.mem_coe.1 hj])
    refine ⟨?_, ?_, ?_, ihl hl hSl, ihr hr hSr⟩
    · rw [nodeHeights_withHeights]
      intro hm
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hm
      exact (hx (hSl hj) hSk (hkl j hj)).ne e
    · rw [nodeHeights_withHeights]
      intro hm
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hm
      exact (hx (hSr hj) hSk (hkr j hj)).ne e
    · rw [nodeHeights_withHeights, nodeHeights_withHeights, Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j', hj', e⟩ := Finset.mem_image.1 hy'
      have := hx.injOn (hSr hj') (hSl hj) e
      subst this
      exact Finset.disjoint_left.1 hdr hj hj'

/-- With increasing heights, ranking the heights gives back the ranks. -/
theorem rankWith_withHeights {o : OrientedRankedTree ι} {m : ℕ}
    (hS : o.ranks ⊆ Finset.range m) (hx : StrictMonoOn x (Set.Iio m)) :
    OrientedTimeTree.rankWith ((Finset.range m).image x) (withHeights d x o) = o := by
  have hrank : ∀ k < m, rankIn ((Finset.range m).image x) (x k) = k := by
    intro k hk
    unfold rankIn
    have : ((Finset.range m).image x).filter (· < x k) = (Finset.range k).image x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hlt⟩
        exact ⟨j, (hx.lt_iff_lt (Set.mem_Iio.2 hj) (Set.mem_Iio.2 hk)).1 hlt, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, by omega, rfl⟩, hx (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hk) hj⟩
    rw [this, Finset.card_image_of_injOn (fun i hi j hj e =>
      hx.injOn (Set.mem_Iio.2 (by simp at hi; omega)) (Set.mem_Iio.2 (by simp at hj; omega)) e),
      Finset.card_range]
  induction o with
  | leaf i => rfl
  | node k l r ihl ihr =>
    have hk : k < m := Finset.mem_range.1 (hS (by simp [ranks]))
    simp only [withHeights, OrientedTimeTree.rankWith, hrank k hk,
      ihl (fun j hj => hS (by simp [ranks, hj])), ihr (fun j hj => hS (by simp [ranks, hj]))]

theorem mem_nodeClusters_withHeights {o : OrientedRankedTree ι} {B : Finset ι} {k : ℕ}
    (h : (B, k) ∈ o.rankedClusters) : (B, x k) ∈ (withHeights d x o).nodeClusters := by
  induction o with
  | leaf i => simp [rankedClusters] at h
  | node k' l r ihl ihr =>
    simp only [rankedClusters, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq] at h
    simp only [withHeights, OrientedTimeTree.nodeClusters, Finset.mem_insert, Finset.mem_union,
      Prod.mk.injEq, tips_withHeights]
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl (ihl h))
    · exact Or.inr (Or.inr (ihr h))

theorem exists_mem_rankedClusters {o : OrientedRankedTree ι} {k : ℕ} (hk : k ∈ o.ranks) :
    ∃ B, (B, k) ∈ o.rankedClusters := by
  induction o with
  | leaf i => simp [ranks] at hk
  | node k' l r ihl ihr =>
    simp only [ranks, Finset.mem_insert, Finset.mem_union] at hk
    rcases hk with rfl | hk | hk
    · exact ⟨_, root_mem_rankedClusters _ l r⟩
    · obtain ⟨B, hB⟩ := ihl hk; exact ⟨B, mem_rankedClusters_left r hB⟩
    · obtain ⟨B, hB⟩ := ihr hk; exact ⟨B, mem_rankedClusters_right l hB⟩

/-! ### On all the tips -/

section Univ

variable [Fintype ι]

/-- Heights in order of rank, extended by `0`. -/
noncomputable def extHeights (x : Fin (Fintype.card ι - 1) → ℝ) (k : ℕ) : ℝ :=
  if h : k < Fintype.card ι - 1 then x ⟨k, h⟩ else 0

theorem strictMonoOn_extHeights {x : Fin (Fintype.card ι - 1) → ℝ} (hx : StrictMono x) :
    StrictMonoOn (extHeights x) (Set.Iio (Fintype.card ι - 1)) := by
  intro i hi j hj hij
  simp only [Set.mem_Iio] at hi hj
  simp only [extHeights, hi, hj, ↓reduceDIte]
  exact hx (Fin.mk_lt_mk.2 hij)

theorem ranks_eq_range {o : OrientedRankedTree ι} (ho : o.IsRanked) (hu : o.tips = Finset.univ) :
    o.ranks = Finset.range (Fintype.card ι - 1) := by
  rw [ho.2, ← card_tips ho.1, hu, Finset.card_univ]

/-- **The matrix with ranked tree `[o]` and heights `y` is that of `o` with those heights.** -/
theorem genOf_mk {o : OrientedRankedTree ι} (ho : o.IsRanked) (hu : o.tips = Finset.univ)
    (y : Fin (Fintype.card ι - 1) → ℝ) :
    genOf d (RankedTree.mk o ho) y = (withHeights d (extHeights y) o).toGen := by
  funext a b
  unfold genOf
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [toGen_withHeights_self d _ ho.1 (hu ▸ Finset.mem_univ a)]
  · simp only [hab, ↓reduceIte]
    rw [RankedTree.rankedClusters_mk,
      mergeRank_eq ho.1 hab (hu ▸ Finset.mem_univ a) (hu ▸ Finset.mem_univ b),
      toGen_withHeights d _ ho.1 hab (hu ▸ Finset.mem_univ a) (hu ▸ Finset.mem_univ b)]
    have hlt : mrcaRank a b o < Fintype.card ι - 1 := Finset.mem_range.1 (ranks_eq_range ho hu ▸
      mrcaRank_mem_ranks ho.1 hab (hu ▸ Finset.mem_univ a) (hu ▸ Finset.mem_univ b))
    simp only [hlt, ↓reduceDIte, extHeights]

/-- **Increasing heights with every tip below the vertices above it are valid heights.** -/
theorem mem_validHeights [Nonempty ι] {o : OrientedRankedTree ι} (ho : o.IsRanked)
    (hu : o.tips = Finset.univ) {y : Fin (Fintype.card ι - 1) → ℝ} (hx : StrictMono y)
    (hlt : ∀ a b, a ≠ b → d a < genOf d (RankedTree.mk o ho) y a b) :
    y ∈ validHeights d (RankedTree.mk o ho) := by
  have hS : ↑o.ranks ⊆ Set.Iio (Fintype.card ι - 1) := fun k hk => by
    rw [Finset.mem_coe, ranks_eq_range ho hu] at hk; exact Set.mem_Iio.2 (Finset.mem_range.1 hk)
  have hx' := strictMonoOn_extHeights hx
  have hlt' : ∀ a ∈ o.tips, ∀ b ∈ o.tips, a ≠ b → d a < extHeights y (mrcaRank a b o) :=
    fun a ha b hb hab => by
      have := hlt a b hab
      rwa [genOf_mk d ho hu, toGen_withHeights d _ ho.1 hab ha hb] at this
  set t := withHeights d (extHeights y) o
  have hwf : t.WellFormed := wellFormed_withHeights d _ ho.1 hS hx' hlt'
  have hdh : t.DistinctHeights := distinctHeights_withHeights d _ ho.1 hS hx'
  set T := TimeTree.mk t hwf
  have hT : T.tips = Finset.univ := by
    show t.tips = _; rw [tips_withHeights, hu]
  have hTG : T.toGen = genOf d (RankedTree.mk o ho) y := by
    rw [TimeTree.toGen_mk, genOf_mk d ho hu]
  have hTd : T.DistinctHeights := hdh
  have hrk : T.toRanked hTd = RankedTree.mk o ho := by
    show (TimeTree.mk t hwf).toRanked hdh = _
    rw [TimeTree.toRanked_mk t hwf hdh]
    have e : t.toRanked = o := by
      show OrientedTimeTree.rankWith t.nodeHeights t = o
      rw [nodeHeights_withHeights, ranks_eq_range ho hu]
      exact rankWith_withHeights d _ (ranks_eq_range ho hu).le hx'
    exact RankedTree.mk_eq_mk.2 (e ▸ Iso.refl _)
  refine ⟨?_, ?_⟩
  · rw [rankedOfGen_eq T hT hTG hTd, hrk]
  · have hdist : DistinctClusterHeights T.toGen := (TimeTree.distinctClusterHeights_toGen_iff T hT).2 hTd
    have hR : rankedClustersOfGen T.toGen = o.rankedClusters := by
      rw [TimeTree.rankedClustersOfGen_toGen T hT hTd, hrk, RankedTree.rankedClusters_mk]
    funext j
    obtain ⟨B, hB⟩ := exists_mem_rankedClusters
      (show (j : ℕ) ∈ o.ranks by rw [ranks_eq_range ho hu]; exact Finset.mem_range.2 j.isLt)
    rw [← hTG, rankHeights_apply_of_mem hdist j.isLt (hR ▸ hB), TimeTree.toGen_mk,
      OrientedTimeTree.clusterHeight_toGen hwf (mem_nodeClusters_withHeights d _ hB)]
    simp [extHeights, j.isLt]

/-- **An oriented ranked tree with heights increasing in the rank, every tip below the vertices
above it, has its own ranked tree.** -/
theorem rankedOfGen_withHeights {o : OrientedRankedTree ι} (ho : o.IsRanked)
    (hu : o.tips = Finset.univ) {n : ℕ} (hr : o.ranks = Finset.range n) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Iio n))
    (hlt : ∀ a b, a ≠ b → d a < x (mrcaRank a b o)) :
    rankedOfGen (withHeights d x o).toGen = some (RankedTree.mk o ho) := by
  have hS : ↑o.ranks ⊆ Set.Iio n := fun k hk => by
    rw [Finset.mem_coe, hr] at hk; exact Set.mem_Iio.2 (Finset.mem_range.1 hk)
  set t := withHeights d x o
  have hwf : t.WellFormed :=
    wellFormed_withHeights d _ ho.1 hS hx fun a _ b _ hab => hlt a b hab
  have hdh : t.DistinctHeights := distinctHeights_withHeights d _ ho.1 hS hx
  set T := TimeTree.mk t hwf
  have hT : T.tips = Finset.univ := by
    show t.tips = _; rw [tips_withHeights, hu]
  have hTd : T.DistinctHeights := hdh
  have hrk : T.toRanked hTd = RankedTree.mk o ho := by
    show (TimeTree.mk t hwf).toRanked hdh = _
    rw [TimeTree.toRanked_mk t hwf hdh]
    have e : t.toRanked = o := by
      show OrientedTimeTree.rankWith t.nodeHeights t = o
      rw [nodeHeights_withHeights, hr]
      exact rankWith_withHeights d _ hr.le hx
    exact RankedTree.mk_eq_mk.2 (e ▸ Iso.refl _)
  rw [rankedOfGen_eq T hT (TimeTree.toGen_mk t hwf) hTd, hrk]

end Univ

/-! ### Oriented ranked trees as two orderings -/

section Lists

variable [Fintype ι] {n : ℕ}

/-- The oriented ranked tree whose leaves read `e 0, e 1, …` from left to right and whose `k`-th
interior vertex in the same sweep has rank `π k`. -/
noncomputable def ofPair (p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n)) : OrientedRankedTree ι :=
  Classical.choose (exists_of_lists n (List.ofFn fun k => (p.2 k : ℕ))
    (List.ofFn p.1) (by simp) (by simp)
    (List.nodup_ofFn.2 (Fin.val_injective.comp p.2.injective)) (List.nodup_ofFn.2 p.1.injective))

variable (p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n))

theorem ofPair_spec : (ofPair p).WellFormed ∧ leaves (ofPair p) = List.ofFn p.1 ∧
    inorder (ofPair p) = List.ofFn fun k => (p.2 k : ℕ) :=
  Classical.choose_spec (exists_of_lists n (List.ofFn fun k => (p.2 k : ℕ))
    (List.ofFn p.1) (by simp) (by simp)
    (List.nodup_ofFn.2 (Fin.val_injective.comp p.2.injective)) (List.nodup_ofFn.2 p.1.injective))

theorem tips_ofPair : (ofPair p).tips = Finset.univ := by
  ext a
  rw [← mem_leaves, (ofPair_spec p).2.1, List.mem_ofFn]
  simp only [Finset.mem_univ, iff_true]
  exact ⟨p.1.symm a, p.1.apply_symm_apply a⟩

theorem card_eq_of_equiv (e : Fin (n + 1) ≃ ι) : Fintype.card ι = n + 1 := by
  rw [← Fintype.card_congr e, Fintype.card_fin]

theorem isRanked_ofPair : (ofPair p).IsRanked := by
  refine ⟨(ofPair_spec p).1, ?_⟩
  rw [← card_tips (ofPair_spec p).1, tips_ofPair, Finset.card_univ, card_eq_of_equiv p.1,
    Nat.add_sub_cancel]
  ext j
  rw [← mem_inorder, (ofPair_spec p).2.2, List.mem_ofFn, Finset.mem_range]
  constructor
  · rintro ⟨k, rfl⟩; exact (p.2 k).isLt
  · intro hj; exact ⟨p.2.symm ⟨j, hj⟩, by simp⟩

theorem ofPair_injective : Function.Injective (ofPair (ι := ι) (n := n)) := by
  intro p p' h
  have h1 := (ofPair_spec p).2.1
  have h2 := (ofPair_spec p).2.2
  rw [h, (ofPair_spec p').2.1] at h1
  rw [h, (ofPair_spec p').2.2] at h2
  have e1 : p'.1 = p.1 := Equiv.ext (congrFun (List.ofFn_injective h1))
  have e2 : p'.2 = p.2 := Equiv.ext fun k => Fin.ext (congrFun (List.ofFn_injective h2) k)
  exact Prod.ext e1.symm e2.symm

theorem length_inorder_of_isRanked {o : OrientedRankedTree ι} (ho : o.IsRanked)
    (hu : o.tips = Finset.univ) : (inorder o).length = Fintype.card ι - 1 := by
  rw [← List.toFinset_card_of_nodup (nodup_inorder ho.1)]
  have : (inorder o).toFinset = o.ranks := by ext j; rw [List.mem_toFinset, mem_inorder]
  rw [this, ranks_eq_range ho hu, Finset.card_range]

theorem exists_ofPair (hn : Fintype.card ι = n + 1) {o : OrientedRankedTree ι} (ho : o.IsRanked)
    (hu : o.tips = Finset.univ) : ∃ p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n), ofPair p = o := by
  set L := leaves o
  set K := inorder o
  have hK : K.length = n := by rw [length_inorder_of_isRanked ho hu, hn, Nat.add_sub_cancel]
  have hL : L.length = n + 1 := by rw [length_leaves, hK]
  have hLn : L.Nodup := nodup_leaves ho.1
  have hKn : K.Nodup := nodup_inorder ho.1
  have hKlt : ∀ (k : ℕ) (hk : k < K.length), K[k] < n := fun k hk => by
    have := List.getElem_mem hk
    rw [mem_inorder, ranks_eq_range ho hu, Finset.mem_range, hn, Nat.add_sub_cancel] at this
    exact this
  let e : Fin (n + 1) → ι := fun i => L[(i : ℕ)]'(by rw [hL]; exact i.isLt)
  have he : Function.Bijective e := by
    refine ⟨fun i j hij => Fin.ext ?_, fun a => ?_⟩
    · exact (hLn.getElem_inj_iff).1 hij
    · have ha : a ∈ L := (mem_leaves o a).2 (hu ▸ Finset.mem_univ a)
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨m, by rw [← hL]; exact hm⟩, rfl⟩
  let π : Fin n → Fin n := fun k => ⟨K[(k : ℕ)]'(by rw [hK]; exact k.isLt), hKlt _ _⟩
  have hπ : Function.Bijective π := by
    refine (Finite.injective_iff_bijective).1 fun i j hij => Fin.ext ?_
    exact (hKn.getElem_inj_iff).1 (congrArg Fin.val hij)
  refine ⟨(Equiv.ofBijective e he, Equiv.ofBijective π hπ), ?_⟩
  have hs := ofPair_spec (Equiv.ofBijective e he, Equiv.ofBijective π hπ)
  refine eq_of_leaves_inorder hs.1 ho.1 ?_ ?_
  · rw [hs.2.1]
    refine List.ext_getElem (by simp only [List.length_ofFn]; exact hL.symm) fun m h1 h2 => ?_
    rw [List.getElem_ofFn]; rfl
  · rw [hs.2.2]
    refine List.ext_getElem (by simp only [List.length_ofFn]; exact hK.symm) fun m h1 h2 => ?_
    rw [List.getElem_ofFn]; rfl

/-- The ranked tree of a pair of orderings. -/
noncomputable def rankedOfPair : RankedTree ι := RankedTree.mk (ofPair p) (isRanked_ofPair p)

open Classical in
/-- **Each ranked tree on all the tips comes from `2 ^ (n - 1)` pairs of orderings**, one for each
orientation of its children. -/
theorem card_rankedOfPair_eq (hn : Fintype.card ι = n + 1) (r : RankedTrees ι) :
    (Finset.univ.filter fun p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n) =>
      rankedOfPair p = r.1).card = 2 ^ n := by
  obtain ⟨o₀, ho₀, hr⟩ := RankedTree.exists_rep r.1
  have hu₀ : o₀.tips = Finset.univ := by
    have := r.2; rw [hr, RankedTree.tips_mk] at this; exact this
  rw [← Set.ncard_coe_finset]
  have hset : (↑(Finset.univ.filter fun p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n) =>
      rankedOfPair p = r.1) : Set ((Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n)))
        = {p | ofPair p ∈ isoClass o₀} := by
    ext p
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, rankedOfPair, hr,
      RankedTree.mk_eq_mk]
    exact ⟨fun h => h.symm, fun h => Iso.symm h⟩
  rw [hset, ← Set.ncard_image_of_injective _ ofPair_injective]
  have himg : ofPair '' {p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n) | ofPair p ∈ isoClass o₀}
      = isoClass o₀ := by
    ext o
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro ho
      have hiso : Iso o₀ o := ho
      obtain ⟨p, rfl⟩ := exists_ofPair hn (hiso.isRanked ho₀) (by rw [hiso.tips_eq, hu₀])
      exact ⟨p, ho, rfl⟩
  rw [himg, (finite_ncard_isoClass ho₀.1).2, ← card_tips ho₀.1, hu₀, Finset.card_univ, hn,
    Nat.add_sub_cancel]

/-- **Summing over pairs of orderings is `2 ^ (n - 1)` times summing over ranked trees.** -/
theorem sum_rankedOfPair (hn : Fintype.card ι = n + 1) {M : Type*} [AddCommMonoid M]
    (G : RankedTree ι → M) :
    ∑ p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n), G (rankedOfPair p)
      = 2 ^ n • ∑ r : RankedTrees ι, G r.1 := by
  classical
  have hmaps : ∀ p ∈ (Finset.univ : Finset ((Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n))),
      (⟨rankedOfPair p, tips_ofPair p⟩ : RankedTrees ι) ∈ (Finset.univ : Finset (RankedTrees ι)) :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => G r.1) fun p hp => by
    rw [← congrArg Subtype.val (Finset.mem_filter.1 hp).2], Finset.sum_const]
  congr 1
  rw [← card_rankedOfPair_eq hn r]
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  exact ⟨fun h => by rw [← h], fun h => Subtype.ext h⟩

/-- **The number of ranked trees on `n` labelled tips is `n! (n - 1)! / 2 ^ (n - 1)`**: the pairs of
orderings, `n!` orders of the tips and `(n - 1)!` orders of the gaps, counted `2 ^ (n - 1)` times
each. -/
theorem card_rankedTrees_mul (hn : Fintype.card ι = n + 1) :
    2 ^ n * Fintype.card (RankedTrees ι) = (n + 1).factorial * n.factorial := by
  have := sum_rankedOfPair (M := ℕ) hn fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_prod,
    Fintype.card_equiv (Equiv.refl _), Fintype.card_fin] at this
  rw [← this, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hn])), Fintype.card_fin]

end Lists

end OrientedRankedTree

end PhyloLean
