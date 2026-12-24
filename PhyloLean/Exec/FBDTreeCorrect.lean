import PhyloLean.Exec.FBDCorrect
import PhyloLean.BirthDeath.OrientedSARef
import PhyloLean.BirthDeath.SampledAncestorsRootRef

/-!
# The fossilized birth-death programs: the density at the tree is the library's

`Exec/FBDCorrect` proves that the normalisers computed by the programs of `Exec/FBD` are the
library's masses. Here the rest of the density is proved: the sum of the logs of the tree's
factors is the log of the library's density at the tree. Together, over the real numbers the
program's value is the density of the law with respect to the reference measure `saRef d` on
labelled unoriented sampled-ancestor trees, or `saRootRef d R` on those with the root at `R`:

* `fbdOriginAges_eq`: `exp (logFBDOriginAges λ μ ψ ρ T t) = saDens … T d p / saMeasure … T d univ`,
  the density of `saPrior`;
* `fbdAges_eq`: `exp (logFBDAges λ μ ψ ρ t) = fbdAgesDens … d p / fbdAgesMeasure … d univ`, the
  density of `fbdAgesLaw`;
* `fbdRootAges_eq`: `exp (logFBDRootAges λ μ ψ ρ t) = saRootTreeDens … d p / saRootMeasure … d R univ`,
  `R` the height of `t`, the density of `saRootPrior`.

Here `t` is the program's tree, a legal tree with sampled ancestors as leaves on branches of
length zero (`Legal (toOriented t)`), and `p = forget ⟨toOriented t, _⟩` the sampled-ancestor tree
of the library it stands for: the set of ancestors, and the time-tree in which each ancestor's
leaf is moved down by `1`. The hypotheses are those `phylospec-ref` checks before it gives a value:
distinct node heights, ages `d ≥ 0` at the leaves, distinct fossil ages, a sample at the present,
and the root below the origin, or given the root age every age below the root.
The rates are `λ, ψ > 0`, `μ ≥ 0`, `0 < ρ ≤ 1`, with `ρ < 1` or `μ > 0` for the programs' values: at
`μ = 0`, `ρ = 1` a fossil tip has factor `0`, which has no log.

**The law given the root age** puts the root at `R`, so it has no density against `saRef d`; its
reference measure is `saRootRef d R` (`BirthDeath/SampledAncestorsRootRef`,
`saRootMeasure_eq_withDensity`), with Lebesgue measure on the free heights below the root only. The
program reads `R` as the height of the tree, and every age is below it, so that the root is a
branching; the tree is one of those of `saRootRef d (height t)` (`forget_eq_saTreeOfRoot`).

**How.** `saDens` reads the ranked tree `τ` and the heights `x` in order of rank of the lowered
tree (`rankTreeDens_toTime`). Its factor of the taxa is a product over the tips of the tree
(`prod_taxa`, by induction, the sampled ancestors being the zero-length leaves). Its factor of the
heights is a product over the ranks that are not the rank of the parent of an ancestor; the parent
of the ancestor `a` has the rank of the age `d a` among the node heights (`leafRank_lowerA`, with
`mergeRank_self_eq_leafRank`), so those ranks are the ranks of the nodes with a zero-length leaf,
and the product is over the branchings (`nodeHeights_perm`). Given the root age the root is the top
rank (`rootHeights_of_perm`), and the product is over the others. With the origin integrated out,
`∫_R^∞ g = Ḡ(R)` (`lintegral_bdsG_Ioi`).

| Theorem | Statement |
|---|---|
| `nodeHeights_perm` | the nodes are the nodes with a zero-length leaf and the branchings |
| `leafRank_lowerA` | the parent of a sampled ancestor has the rank of the ancestor's age |
| `exists_ranked_forget` | the ranked tree and the heights in order of rank of the program's tree |
| `prod_taxa` | the product over the taxa: `c` for each ancestor, `w` of the age for each tip |
| `saDens_eq_ite`, `saDens_eq` | **`saDens` at the tree is `(ψ/2)^k ∏ w(d_i) · g(T) ∏ λ g(x_j)`** below the origin, `0` otherwise |
| `exp_logFBDOrigin`, `exp_logFBDAges`, `exp_logFBDRootAges` | the exponential of the program's sum is that product |
| `fbdOriginAges_eq` | **the program's density given the origin is the density of `saPrior`** |
| `fbdAgesDens_eq` | `fbdAgesDens` at the tree is `(ψ/2)^k ∏ w(d_i) ∏ λ g(x_j) · Ḡ(R)` |
| `fbdAges_eq` | **the program's density with the origin integrated out is the density of `fbdAgesLaw`** |
| `saRootTreeDens_eq` | `saRootTreeDens` at the tree is `(ψ/2)^k ∏ w(d_i) ∏ λ g(x_j)` over the branchings below the root |
| `fbdRootAges_eq` | **the program's density given the root age is the density of `saRootPrior`** |
| `forget_eq_saTreeOfRoot` | the program's tree is one of those of `saRootRef d (height t)` |
-/

open MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

variable {ι : Type} [DecidableEq ι]

open OrientedTimeTree (SAForm ancestors zeroAt lower mapLeaves)

/-! ### Zero-length leaves -/

/-- The leaves with their ages, from left to right. -/
def leafPairs : HTree ℝ ι → List (ι × ℝ)
  | leaf i s => [(i, s)]
  | node _ l r => leafPairs l ++ leafPairs r

/-- The tree with the leaves of `A` moved down by `1`. -/
def lowerA (A : Finset ι) : HTree ℝ ι → HTree ℝ ι
  | leaf i s => leaf i (if i ∈ A then s - 1 else s)
  | node h l r => node h (lowerA A l) (lowerA A r)

/-- The heights of the nodes with a zero-length leaf. -/
noncomputable def zeroHeights : HTree ℝ ι → List ℝ
  | leaf _ _ => []
  | node h l r => (if isZeroLeaf h l || isZeroLeaf h r then [h] else [])
      ++ (zeroHeights l ++ zeroHeights r)

theorem isZeroLeaf_iff {h : ℝ} {s : HTree ℝ ι} : isZeroLeaf h s = true ↔ ∃ i, s = leaf i h := by
  cases s with
  | leaf i u =>
    show decide (u = h) = true ↔ _
    simp
  | node k l r => simp [isZeroLeaf]

theorem isZeroLeaf_iff_height {h : ℝ} {s : HTree ℝ ι} :
    isZeroLeaf h s = true ↔ (toOriented s).height = h ∧ OrientedTimeTree.IsLeaf (toOriented s) := by
  cases s with
  | leaf i u =>
    show decide (u = h) = true ↔ _
    simp [toOriented, OrientedTimeTree.height, OrientedTimeTree.IsLeaf]
  | node k l r => simp [isZeroLeaf, toOriented, OrientedTimeTree.IsLeaf]

theorem zeroAt_toOriented (h : ℝ) (s : HTree ℝ ι) :
    zeroAt h (toOriented s) = if isZeroLeaf h s then (toOriented s).tips else ∅ := by
  cases s with
  | leaf i u =>
    show (if u = h then {i} else ∅) = if decide (u = h) = true then {i} else ∅
    simp
  | node k l r => simp [isZeroLeaf, toOriented, zeroAt]

theorem toOriented_lowerA (A : Finset ι) (t : HTree ℝ ι) :
    toOriented (lowerA A t) = lower A (toOriented t) := by
  induction t with
  | leaf i s => rfl
  | node h l r ihl ihr => simp [lowerA, toOriented, lower, mapLeaves] at *; exact ⟨ihl, ihr⟩

theorem nodeHeights_lowerA (A : Finset ι) (t : HTree ℝ ι) :
    nodeHeights (lowerA A t) = nodeHeights t := by
  induction t with
  | leaf i s => rfl
  | node h l r ihl ihr => simp [lowerA, nodeHeights, ihl, ihr]

theorem sAForm_node {h : ℝ} {l r : HTree ℝ ι} (hs : SAForm (toOriented (node h l r))) :
    Disjoint (toOriented l).tips (toOriented r).tips ∧
      ¬(isZeroLeaf h l = true ∧ isZeroLeaf h r = true) ∧
      SAForm (toOriented l) ∧ SAForm (toOriented r) := by
  obtain ⟨hd, -, -, -, -, hn, hl, hr⟩ := hs
  exact ⟨hd, fun ⟨a, b⟩ => hn ⟨(isZeroLeaf_iff_height.1 a).1, (isZeroLeaf_iff_height.1 b).1⟩, hl, hr⟩

/-- The branchings of a node: itself unless a child is a zero-length leaf, and those below. -/
theorem branchHeights_node (h : ℝ) (l r : HTree ℝ ι) :
    branchHeights (node h l r) = (if isZeroLeaf h l || isZeroLeaf h r then [] else [h])
      ++ (branchHeights l ++ branchHeights r) := by
  show (if isZeroLeaf h l = true then branchHeights r else if isZeroLeaf h r = true then
    branchHeights l else h :: (branchHeights l ++ branchHeights r)) = _
  by_cases hl : isZeroLeaf h l = true
  · obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hl
    rw [if_pos hl]
    simp [hl, show branchHeights (leaf i h : HTree ℝ ι) = [] from rfl]
  · by_cases hr : isZeroLeaf h r = true
    · obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hr
      rw [if_neg hl, if_pos hr]
      simp [hr, show branchHeights (leaf i h : HTree ℝ ι) = [] from rfl]
    · rw [if_neg hl, if_neg hr]
      simp [hl, hr]

theorem nodeHeights_perm (t : HTree ℝ ι) :
    (nodeHeights t).Perm (zeroHeights t ++ branchHeights t) := by
  induction t with
  | leaf i s => simp [nodeHeights, zeroHeights, branchHeights]
  | node h l r ihl ihr =>
    rw [branchHeights_node]
    simp only [nodeHeights, zeroHeights]
    have hp : (nodeHeights l ++ nodeHeights r).Perm
        ((zeroHeights l ++ zeroHeights r) ++ (branchHeights l ++ branchHeights r)) := by
      refine (ihl.append ihr).trans ?_
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    by_cases hz : (isZeroLeaf h l || isZeroLeaf h r) = true
    · simp only [hz, if_true, List.nil_append, List.singleton_append, List.cons_append]
      exact List.Perm.cons _ hp
    · simp only [hz, if_false, Bool.false_eq_true, List.nil_append, List.singleton_append]
      refine (List.Perm.cons _ hp).trans ?_
      exact (List.perm_middle (l₁ := zeroHeights l ++ zeroHeights r)).symm

/-! ### The sampled ancestors and their parents -/

theorem leafPairs_left {d : ι → ℝ} {h : ℝ} {l r : HTree ℝ ι}
    (hage : ∀ p ∈ leafPairs (node h l r), d p.1 = p.2) : ∀ p ∈ leafPairs l, d p.1 = p.2 :=
  fun p hp => hage p (List.mem_append_left _ hp)

theorem leafPairs_right {d : ι → ℝ} {h : ℝ} {l r : HTree ℝ ι}
    (hage : ∀ p ∈ leafPairs (node h l r), d p.1 = p.2) : ∀ p ∈ leafPairs r, d p.1 = p.2 :=
  fun p hp => hage p (List.mem_append_right _ hp)

theorem mem_ancestors_node {h : ℝ} {l r : HTree ℝ ι} {a : ι} :
    a ∈ ancestors (toOriented (node h l r)) ↔
      (isZeroLeaf h l = true ∧ a ∈ (toOriented l).tips) ∨
      (isZeroLeaf h r = true ∧ a ∈ (toOriented r).tips) ∨
      a ∈ ancestors (toOriented l) ∨ a ∈ ancestors (toOriented r) := by
  show a ∈ zeroAt h (toOriented l) ∪ zeroAt h (toOriented r) ∪ ancestors (toOriented l)
    ∪ ancestors (toOriented r) ↔ _
  rw [zeroAt_toOriented, zeroAt_toOriented]
  simp only [Finset.mem_union]
  by_cases hl : isZeroLeaf h l = true <;> by_cases hr : isZeroLeaf h r = true <;>
    simp [hl, hr, or_assoc]

theorem ancestors_leaf (i : ι) (u : ℝ) : ancestors (toOriented (leaf i u : HTree ℝ ι)) = ∅ := rfl

theorem tips_leaf (i : ι) (u : ℝ) : (toOriented (leaf i u : HTree ℝ ι)).tips = {i} := rfl

theorem tips_rank_lowerA (S : Finset ℝ) (A : Finset ι) (s : HTree ℝ ι) :
    (OrientedTimeTree.rankWith S (toOriented (lowerA A s))).tips = (toOriented s).tips := by
  rw [OrientedTimeTree.tips_rankWith, toOriented_lowerA]
  exact OrientedTimeTree.tips_mapLeaves _ _

theorem rank_lowerA_ne_leaf (S : Finset ℝ) (A : Finset ι) {a : ι} {s : HTree ℝ ι}
    (ha : a ∈ ancestors (toOriented s)) :
    OrientedTimeTree.rankWith S (toOriented (lowerA A s)) ≠ OrientedRankedTree.leaf a := by
  cases s with
  | leaf i u => simp [ancestors_leaf] at ha
  | node k l r => intro e; cases e

/-- **The parent of a sampled ancestor has the rank of the ancestor's age.** -/
theorem leafRank_lowerA {d : ι → ℝ} (S : Finset ℝ) (A : Finset ι) {a : ι} {s : HTree ℝ ι}
    (hs : SAForm (toOriented s)) (hage : ∀ p ∈ leafPairs s, d p.1 = p.2)
    (ha : a ∈ ancestors (toOriented s)) :
    OrientedRankedTree.leafRank a (OrientedTimeTree.rankWith S (toOriented (lowerA A s)))
      = rankIn S (d a) := by
  induction s with
  | leaf i u => simp [ancestors_leaf] at ha
  | node h l r ihl ihr =>
    obtain ⟨hdis, -, hsl, hsr⟩ := sAForm_node hs
    have hdis' : Disjoint (OrientedTimeTree.rankWith S (toOriented (lowerA A l))).tips
        (OrientedTimeTree.rankWith S (toOriented (lowerA A r))).tips := by
      rw [tips_rank_lowerA, tips_rank_lowerA]; exact hdis
    show OrientedRankedTree.leafRank a (OrientedRankedTree.node (rankIn S h)
      (OrientedTimeTree.rankWith S (toOriented (lowerA A l)))
      (OrientedTimeTree.rankWith S (toOriented (lowerA A r)))) = _
    rcases mem_ancestors_node.1 ha with ⟨hz, hm⟩ | ⟨hz, hm⟩ | h3 | h4
    · obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hz
      rw [tips_leaf, Finset.mem_singleton] at hm
      subst hm
      have : d a = h := hage (a, h) (List.mem_append_left _ (List.mem_singleton.2 rfl))
      rw [this]
      exact OrientedRankedTree.leafRank_node_of_leaf (Or.inl rfl)
    · obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hz
      rw [tips_leaf, Finset.mem_singleton] at hm
      subst hm
      have : d a = h := hage (a, h) (List.mem_append_right _ (List.mem_singleton.2 rfl))
      rw [this]
      exact OrientedRankedTree.leafRank_node_of_leaf (Or.inr rfl)
    · rw [OrientedRankedTree.leafRank_node_left hdis'
        (by rw [tips_rank_lowerA]; exact OrientedTimeTree.ancestors_subset_tips _ h3)
        (rank_lowerA_ne_leaf S A h3)]
      exact ihl hsl (leafPairs_left hage) h3
    · rw [OrientedRankedTree.leafRank_node_right hdis'
        (by rw [tips_rank_lowerA]; exact OrientedTimeTree.ancestors_subset_tips _ h4)
        (rank_lowerA_ne_leaf S A h4)]
      exact ihr hsr (leafPairs_right hage) h4

/-- The age of a sampled ancestor is the height of a node with a zero-length leaf. -/
theorem age_mem_zeroHeights {d : ι → ℝ} {a : ι} {s : HTree ℝ ι}
    (hage : ∀ p ∈ leafPairs s, d p.1 = p.2) (ha : a ∈ ancestors (toOriented s)) :
    d a ∈ zeroHeights s := by
  induction s with
  | leaf i u => simp [ancestors_leaf] at ha
  | node h l r ihl ihr =>
    simp only [zeroHeights, List.mem_append]
    rcases mem_ancestors_node.1 ha with ⟨hz, hm⟩ | ⟨hz, hm⟩ | h3 | h4
    · obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hz
      rw [tips_leaf, Finset.mem_singleton] at hm
      subst hm
      have : d a = h := hage (a, h) (List.mem_append_left _ (List.mem_singleton.2 rfl))
      left; simp [hz, this]
    · obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hz
      rw [tips_leaf, Finset.mem_singleton] at hm
      subst hm
      have : d a = h := hage (a, h) (List.mem_append_right _ (List.mem_singleton.2 rfl))
      left; simp [hz, this]
    · exact Or.inr (Or.inl (ihl (leafPairs_left hage) h3))
    · exact Or.inr (Or.inr (ihr (leafPairs_right hage) h4))

/-- The height of a node with a zero-length leaf is the age of a sampled ancestor. -/
theorem exists_ancestor_of_zeroHeights {d : ι → ℝ} {x : ℝ} {s : HTree ℝ ι}
    (hage : ∀ p ∈ leafPairs s, d p.1 = p.2) (hx : x ∈ zeroHeights s) :
    ∃ a ∈ ancestors (toOriented s), d a = x := by
  induction s with
  | leaf i u => simp [zeroHeights] at hx
  | node h l r ihl ihr =>
    simp only [zeroHeights, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · by_cases hz : (isZeroLeaf h l || isZeroLeaf h r) = true
      · rw [if_pos hz, List.mem_singleton] at hx
        have hz' : isZeroLeaf h l = true ∨ isZeroLeaf h r = true := by simpa using hz
        subst hx
        rcases hz' with hz | hz
        · obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hz
          exact ⟨i, mem_ancestors_node.2 (Or.inl ⟨hz, by simp [tips_leaf]⟩),
            hage (i, x) (List.mem_append_left _ (List.mem_singleton.2 rfl))⟩
        · obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hz
          exact ⟨i, mem_ancestors_node.2 (Or.inr (Or.inl ⟨hz, by simp [tips_leaf]⟩)),
            hage (i, x) (List.mem_append_right _ (List.mem_singleton.2 rfl))⟩
      · simp [hz] at hx
    · obtain ⟨a, ha, e⟩ := ihl (leafPairs_left hage) hx
      exact ⟨a, mem_ancestors_node.2 (Or.inr (Or.inr (Or.inl ha))), e⟩
    · obtain ⟨a, ha, e⟩ := ihr (leafPairs_right hage) hx
      exact ⟨a, mem_ancestors_node.2 (Or.inr (Or.inr (Or.inr ha))), e⟩

/-! ### The factor of the taxa -/

theorem mem_ancestors_left {h : ℝ} {l r : HTree ℝ ι}
    (hdis : Disjoint (toOriented l).tips (toOriented r).tips) (hz : ¬isZeroLeaf h l = true) {j : ι}
    (hj : j ∈ (toOriented l).tips) :
    j ∈ ancestors (toOriented (node h l r)) ↔ j ∈ ancestors (toOriented l) := by
  have hjr : j ∉ (toOriented r).tips := fun h' => Finset.disjoint_left.1 hdis hj h'
  rw [mem_ancestors_node]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩ | h3 | h4)
    · exact absurd h1 hz
    · exact absurd h2 hjr
    · exact h3
    · exact absurd (OrientedTimeTree.ancestors_subset_tips _ h4) hjr
  · exact fun h3 => Or.inr (Or.inr (Or.inl h3))

theorem mem_ancestors_right {h : ℝ} {l r : HTree ℝ ι}
    (hdis : Disjoint (toOriented l).tips (toOriented r).tips) (hz : ¬isZeroLeaf h r = true) {j : ι}
    (hj : j ∈ (toOriented r).tips) :
    j ∈ ancestors (toOriented (node h l r)) ↔ j ∈ ancestors (toOriented r) := by
  have hjl : j ∉ (toOriented l).tips := fun h' => Finset.disjoint_left.1 hdis h' hj
  rw [mem_ancestors_node]
  constructor
  · rintro (⟨-, h1⟩ | ⟨h2, -⟩ | h3 | h4)
    · exact absurd h1 hjl
    · exact absurd h2 hz
    · exact absurd (OrientedTimeTree.ancestors_subset_tips _ h3) hjl
    · exact h4
  · exact fun h4 => Or.inr (Or.inr (Or.inr h4))

theorem ancestorCount_node (h : ℝ) (l r : HTree ℝ ι) :
    ancestorCount (node h l r) = if isZeroLeaf h l = true then 1 + ancestorCount r
      else if isZeroLeaf h r = true then 1 + ancestorCount l
      else ancestorCount l + ancestorCount r := rfl

theorem tipAges_node (h : ℝ) (l r : HTree ℝ ι) :
    tipAges (node h l r) = if isZeroLeaf h l = true then tipAges r
      else if isZeroLeaf h r = true then tipAges l else tipAges l ++ tipAges r := rfl

/-- **The product over the taxa**: `c` for each sampled ancestor and `w` of the age for each tip. -/
theorem prod_taxa (c : ℝ) (w : ℝ → ℝ) {d : ι → ℝ} (A : Finset ι) {s : HTree ℝ ι}
    (hs : SAForm (toOriented s)) (hage : ∀ p ∈ leafPairs s, d p.1 = p.2)
    (hA : ∀ i ∈ (toOriented s).tips, i ∈ A ↔ i ∈ ancestors (toOriented s)) :
    ∏ i ∈ (toOriented s).tips, (if i ∈ A then c else w (d i))
      = c ^ ancestorCount s * ((tipAges s).map w).prod := by
  induction s with
  | leaf i u =>
    have hi : i ∉ A := fun h => by simpa [ancestors_leaf] using (hA i (by simp [tips_leaf])).1 h
    have hd : d i = u := hage (i, u) (List.mem_singleton.2 rfl)
    rw [tips_leaf, Finset.prod_singleton, if_neg hi, hd]
    simp [ancestorCount, tipAges]
  | node h l r ihl ihr =>
    obtain ⟨hdis, hnz, hsl, hsr⟩ := sAForm_node hs
    show ∏ i ∈ (toOriented l).tips ∪ (toOriented r).tips, _ = _
    rw [Finset.prod_union hdis, ancestorCount_node, tipAges_node]
    have hAl : ¬isZeroLeaf h l = true → ∀ i ∈ (toOriented l).tips,
        i ∈ A ↔ i ∈ ancestors (toOriented l) := fun hz i hi =>
      (hA i (Finset.mem_union_left _ hi)).trans (mem_ancestors_left hdis hz hi)
    have hAr : ¬isZeroLeaf h r = true → ∀ i ∈ (toOriented r).tips,
        i ∈ A ↔ i ∈ ancestors (toOriented r) := fun hz i hi =>
      (hA i (Finset.mem_union_right _ hi)).trans (mem_ancestors_right hdis hz hi)
    by_cases hzl : isZeroLeaf h l = true
    · have hzr : ¬isZeroLeaf h r = true := fun h' => hnz ⟨hzl, h'⟩
      simp only [hzl, Bool.false_eq_true, ↓reduceIte]
      rw [ihr hsr (leafPairs_right hage) (hAr hzr)]
      obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hzl
      have hi : i ∈ A := (hA i (Finset.mem_union_left _ (by simp [tips_leaf]))).2
        (mem_ancestors_node.2 (Or.inl ⟨hzl, by simp [tips_leaf]⟩))
      rw [tips_leaf, Finset.prod_singleton, if_pos hi]
      ring
    · simp only [hzl, Bool.false_eq_true, ↓reduceIte]
      rw [ihl hsl (leafPairs_left hage) (hAl hzl)]
      by_cases hzr : isZeroLeaf h r = true
      · simp only [hzr, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hzr
        have hi : i ∈ A := (hA i (Finset.mem_union_right _ (by simp [tips_leaf]))).2
          (mem_ancestors_node.2 (Or.inr (Or.inl ⟨hzr, by simp [tips_leaf]⟩)))
        rw [tips_leaf, Finset.prod_singleton, if_pos hi]
        ring
      · simp only [hzr, Bool.false_eq_true, ↓reduceIte]
        rw [ihr hsr (leafPairs_right hage) (hAr hzr), List.map_append, List.prod_append]
        ring

/-- The age of a tip is the age of a leaf. -/
theorem tipAges_mem {u : ℝ} {s : HTree ℝ ι} (hu : u ∈ tipAges s) : ∃ p ∈ leafPairs s, p.2 = u := by
  induction s with
  | leaf i v =>
    have : u = v := by simpa [tipAges] using hu
    exact ⟨(i, v), List.mem_singleton.2 rfl, this.symm⟩
  | node h l r ihl ihr =>
    rw [tipAges_node] at hu
    have hl : u ∈ tipAges l → ∃ p ∈ leafPairs (node h l r), p.2 = u := fun h' => by
      obtain ⟨p, hp, e⟩ := ihl h'; exact ⟨p, List.mem_append_left _ hp, e⟩
    have hr : u ∈ tipAges r → ∃ p ∈ leafPairs (node h l r), p.2 = u := fun h' => by
      obtain ⟨p, hp, e⟩ := ihr h'; exact ⟨p, List.mem_append_right _ hp, e⟩
    split_ifs at hu
    · exact hr hu
    · exact hl hu
    · rcases List.mem_append.1 hu with h' | h'
      · exact hl h'
      · exact hr h'

/-- The leaf ages are the ages of the tips of the tree. -/
theorem leafHeights_eq_map_tips {d : ι → ℝ} {s : HTree ℝ ι} (hs : SAForm (toOriented s))
    (hage : ∀ p ∈ leafPairs s, d p.1 = p.2) :
    (leafHeights s : Multiset ℝ) = (toOriented s).tips.val.map d := by
  induction s with
  | leaf i u =>
    have hd : d i = u := hage (i, u) (List.mem_singleton.2 rfl)
    simp [leafHeights, tips_leaf, hd]
  | node h l r ihl ihr =>
    obtain ⟨hdis, -, hsl, hsr⟩ := sAForm_node hs
    show ((leafHeights l ++ leafHeights r : List ℝ) : Multiset ℝ)
      = ((toOriented l).tips ∪ (toOriented r).tips).val.map d
    rw [← Finset.disjUnion_eq_union _ _ hdis, Finset.disjUnion_val, Multiset.map_add,
      ← ihl hsl (leafPairs_left hage), ← ihr hsr (leafPairs_right hage)]
    rfl

/-! ### Heights -/

theorem leafCount_lowerA (A : Finset ι) (t : HTree ℝ ι) : leafCount (lowerA A t) = leafCount t := by
  induction t with
  | leaf i s => rfl
  | node h l r ihl ihr => simp [lowerA, leafCount, ihl, ihr]

theorem nodeHeights_pos {s : HTree ℝ ι} (hs : SAForm (toOriented s)) :
    ∀ h ∈ nodeHeights s, 0 < h := by
  induction s with
  | leaf i u => simp [nodeHeights]
  | node h l r ihl ihr =>
    obtain ⟨-, hl, hr, -, -, hn, hsl, hsr⟩ := hs
    intro x hx
    simp only [nodeHeights, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · have h1 := hsl.height_nonneg
      have h2 := hsr.height_nonneg
      by_contra hneg
      exact hn ⟨le_antisymm hl (by linarith), le_antisymm hr (by linarith)⟩
    · exact ihl hsl x hx
    · exact ihr hsr x hx

theorem prod_map_ofReal (f : ℝ → ℝ) : ∀ L : List ℝ, (∀ x ∈ L, 0 ≤ f x) →
    (L.map fun x => ENNReal.ofReal (f x)).prod = ENNReal.ofReal ((L.map f).prod)
  | [], _ => by simp
  | a :: L, h => by
    simp only [List.map_cons, List.prod_cons]
    rw [prod_map_ofReal f L fun x hx => h x (List.mem_cons_of_mem _ hx),
      ← ENNReal.ofReal_mul (h a (by simp))]

theorem exp_sumL_log (f : ℝ → ℝ) : ∀ L : List ℝ, (∀ x ∈ L, 0 < f x) →
    Real.exp (sumL (L.map fun x => Real.log (f x))) = (L.map f).prod
  | [], _ => by simp [sumL_eq]
  | a :: L, h => by
    have ih := exp_sumL_log f L fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [sumL_eq] at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [Real.exp_add, Real.exp_log (h a (by simp)), ih]

/-! ### The density at the tree -/

section Main

variable [Fintype ι] {lam mu psi rho T : ℝ}

/-- **The ranked tree and the heights in order of rank of the program's tree**: the heights are the
node heights, increasing, the parent of each sampled ancestor is at the ancestor's age, and a
density that reads the ranked tree and the heights is evaluated at them. -/
theorem exists_ranked_forget {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) :
    ∃ hd : (OrientedSATree.forget ⟨toOriented t, hl⟩).2.DistinctHeights,
      (OrientedSATree.forget ⟨toOriented t, hl⟩).2.tips = Finset.univ ∧
      StrictMono (rankHeights (OrientedSATree.forget ⟨toOriented t, hl⟩).2.toGen
        (Fintype.card ι - 1)) ∧
      (List.ofFn (rankHeights (OrientedSATree.forget ⟨toOriented t, hl⟩).2.toGen
        (Fintype.card ι - 1))).Perm (nodeHeights t) ∧
      (∀ a ∈ ancestors (toOriented t), ∃ h : parentRank
          ((OrientedSATree.forget ⟨toOriented t, hl⟩).2.toRanked hd) a < Fintype.card ι - 1,
        rankHeights (OrientedSATree.forget ⟨toOriented t, hl⟩).2.toGen (Fintype.card ι - 1) ⟨_, h⟩
          = d a) ∧
      ∀ g, rankTreeDens g (OrientedSATree.forget ⟨toOriented t, hl⟩).2
        = g ((OrientedSATree.forget ⟨toOriented t, hl⟩).2.toRanked hd)
          (rankHeights (OrientedSATree.forget ⟨toOriented t, hl⟩).2.toGen
            (Fintype.card ι - 1)) := by
  classical
  set A := ancestors (toOriented t) with hAdef
  set t' := lowerA A t with ht'def
  have e : toOriented t' = lower A (toOriented t) := toOriented_lowerA A t
  have hw' : WF t' := by
    show (toOriented t').WellFormed
    rw [e]; exact OrientedTimeTree.wellFormed_lower_ancestors hl.2
  have htips' : tipSet t' = Finset.univ := by
    show (toOriented t').tips = _
    rw [e]; exact (OrientedTimeTree.tips_mapLeaves _ _).trans hl.1
  have hd' : (toOriented t').DistinctHeights := by
    rw [OrientedTimeTree.distinctHeights_iff_card, ← toFinset_nodeHeights, nodeHeights_lowerA,
      toFinset_nodeHeights, leafCount_toOriented, leafCount_lowerA, ← leafCount_toOriented]
    exact hdist.card
  have hforget : (OrientedSATree.forget ⟨toOriented t, hl⟩).2 = toTime t' hw' :=
    OrientedSATree.mk_congr e.symm
  have htu : (toOriented t').tips = Finset.univ := htips'
  have hnh : nodeHeights t' = nodeHeights t := nodeHeights_lowerA A t
  rw [hforget]
  refine ⟨distinct_toTime hw' hd', htips', strictMono_rankHeights hw' htips' hd', ?_, ?_,
    fun g => rankTreeDens_toTime g hw' htips' hd'⟩
  · have h := sortedHeights_perm t'
    rw [sortedHeights_eq_ofFn hw' htips' hd', hnh] at h
    exact h
  · intro a ha
    have hpr : parentRank ((toTime t' hw').toRanked (distinct_toTime hw' hd')) a
        = rankIn (toOriented t').nodeHeights (d a) := by
      have hτ : (toTime t' hw').toRanked (distinct_toTime hw' hd')
          = RankedTree.mk (toOriented t').toRanked (OrientedTimeTree.isRanked_toRanked hw' hd') :=
        TimeTree.toRanked_mk _ hw' hd'
      show mergeRank (RankedTree.rankedClusters _) a a = _
      rw [hτ, RankedTree.rankedClusters_mk, OrientedRankedTree.mergeRank_self_eq_leafRank
        (OrientedTimeTree.isRanked_toRanked hw' hd').1
        (by rw [OrientedTimeTree.tips_toRanked, htu]; exact Finset.mem_univ a)]
      exact leafRank_lowerA _ A hl.2 hage ha
    have hmem : d a ∈ (toOriented t').nodeHeights := by
      rw [← toFinset_nodeHeights, hnh, List.mem_toFinset, (nodeHeights_perm t).mem_iff]
      exact List.mem_append_left _ (age_mem_zeroHeights hage ha)
    obtain ⟨hj, hxj⟩ := rankHeights_rankIn hw' htips' hd' hmem
    exact ⟨hpr ▸ hj, (congrArg _ (Fin.ext hpr)).trans hxj⟩

/-- The ranks of the parents of the sampled ancestors are those of the nodes with a zero-length
leaf. -/
theorem mem_image_parentRank_iff {t : HTree ℝ ι} {d : ι → ℝ} {τ : RankedTree ι}
    {x : Fin (Fintype.card ι - 1) → ℝ} (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hmono : StrictMono x)
    (hpar : ∀ a ∈ ancestors (toOriented t), ∃ h : parentRank τ a < Fintype.card ι - 1,
      x ⟨_, h⟩ = d a) (j : Fin (Fintype.card ι - 1)) :
    j.val ∈ (ancestors (toOriented t)).image (parentRank τ) ↔ x j ∈ zeroHeights t := by
  constructor
  · intro h
    obtain ⟨a, ha, ej⟩ := Finset.mem_image.1 h
    obtain ⟨hj, hxj⟩ := hpar a ha
    have : j = ⟨_, hj⟩ := Fin.ext ej.symm
    rw [this, hxj]
    exact age_mem_zeroHeights hage ha
  · intro h
    obtain ⟨a, ha, ea⟩ := exists_ancestor_of_zeroHeights hage h
    obtain ⟨hj, hxj⟩ := hpar a ha
    have : (⟨_, hj⟩ : Fin (Fintype.card ι - 1)) = j := hmono.injective (by rw [hxj, ea])
    exact Finset.mem_image.2 ⟨a, ha, congrArg Fin.val this⟩

/-- A product over heights that are those of `Z` and those of `B`, with the factor `1` on `Z`. -/
theorem prod_map_ite_zero {f : ℝ → ℝ} (hf : ∀ h, 0 ≤ f h) {L Z B : List ℝ}
    (hperm : L.Perm (Z ++ B)) (hnd : L.Nodup) :
    (L.map fun h => if h ∈ Z then (1 : ℝ≥0∞) else ENNReal.ofReal (f h)).prod
      = ENNReal.ofReal ((B.map f).prod) := by
  have hdis := List.disjoint_of_nodup_append (hperm.nodup_iff.1 hnd)
  rw [(hperm.map _).prod_eq, List.map_append, List.prod_append, List.prod_eq_one, one_mul,
    ← prod_map_ofReal f B fun h _ => hf h]
  · exact congrArg _ (List.map_congr_left fun h hh => ite_eq_right fun hz => hdis hz hh)
  · intro y hy
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hy
    exact ite_eq_left hh

/-- The factor of the taxa is nonnegative. -/
theorem taxaFactor_nonneg (hlam : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ} (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) :
    0 ≤ (psi / 2) ^ ancestorCount t * ((tipAges t).map (saTip lam mu psi rho 0)).prod := by
  refine mul_nonneg (pow_nonneg (half_pos hpsi).le _) (List.prod_nonneg fun y hy => ?_)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
  obtain ⟨p, hp, rfl⟩ := tipAges_mem hu
  exact saTip_nonneg (bdsrParams_zero hlam hmu hpsi hrho.le hrho1) hlam hpsi (hage p hp ▸ hd0 p.1)

/-- **The library's factor of the taxa at the program's tree**: `(ψ/2)^k ∏_{tips} w(d_i)`. -/
theorem saTaxa_eq (hlam : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) :
    saTaxa lam mu psi rho 0 d (ancestors (toOriented t))
      = ENNReal.ofReal ((psi / 2) ^ ancestorCount t
        * ((tipAges t).map (saTip lam mu psi rho 0)).prod) := by
  have h1 : saTaxa lam mu psi rho 0 d (ancestors (toOriented t))
      = ∏ i, ENNReal.ofReal (if i ∈ ancestors (toOriented t) then psi / 2
        else saTip lam mu psi rho 0 (d i)) := by
    unfold saTaxa
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · congr 1; ring
    · rfl
  rw [h1, ← ENNReal.ofReal_prod_of_nonneg fun i _ => by
    split_ifs
    · exact (half_pos hpsi).le
    · exact saTip_nonneg (bdsrParams_zero hlam hmu hpsi hrho.le hrho1) hlam hpsi (hd0 i)]
  congr 1
  rw [← hl.1]
  exact prod_taxa (psi / 2) (saTip lam mu psi rho 0) _ hl.2 hage fun i _ => Iff.rfl

/-- **The library's density at the program's tree, for every origin**: for a legal tree with
sampled ancestors as zero-length leaves, distinct node heights, and leaf ages `d`, `saDens` at the
sampled-ancestor tree it forgets to is `(ψ/2)^k ∏_{tips} w(d_i) · g(T) ∏_{branchings} λ g(x_j)`
when the nodes are below the origin `T`, and `0` otherwise. -/
theorem saDens_eq_ite (hlam : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) :
    saDens lam mu psi rho 0 T d (OrientedSATree.forget ⟨toOriented t, hl⟩)
      = if ∀ h ∈ nodeHeights t, h < T then ENNReal.ofReal ((psi / 2) ^ ancestorCount t
          * ((tipAges t).map (saTip lam mu psi rho 0)).prod
          * (bdsG lam mu psi rho T
            * ((branchHeights t).map fun h => lam * bdsG lam mu psi rho h).prod)) else 0 := by
  classical
  obtain ⟨hd, -, hmono, hperm, hpar, hdens⟩ := exists_ranked_forget hl hdist hage
  have hpos := nodeHeights_pos hl.2
  show rankTreeDens (fun τ x => saTaxa lam mu psi rho 0 d (ancestors (toOriented t))
    * saHeights lam mu psi rho T (ancestors (toOriented t)) τ x)
    (OrientedSATree.forget ⟨toOriented t, hl⟩).2 = _
  rw [hdens, saTaxa_eq hlam hmu hpsi hrho hrho1 hl hage hd0]
  set x := rankHeights (OrientedSATree.forget ⟨toOriented t, hl⟩).2.toGen (Fintype.card ι - 1)
  have hxmem : ∀ j, x j ∈ nodeHeights t := fun j => hperm.mem_iff.1 (List.mem_ofFn.2 ⟨j, rfl⟩)
  have hf : ∀ h, 0 ≤ lam * bdsG lam mu psi rho h := fun h =>
    mul_nonneg hlam.le (by unfold bdsG; positivity)
  have hprod := prod_map_ite_zero hf (hperm.trans (nodeHeights_perm t))
    (hperm.nodup_iff.2 (nodup_nodeHeights hdist))
  rw [List.map_ofFn, List.prod_ofFn] at hprod
  have hg0 : 0 ≤ bdsG lam mu psi rho T := by unfold bdsG; positivity
  unfold saHeights
  by_cases hT : ∀ h ∈ nodeHeights t, h < T
  · have hx : x ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _ :=
      ⟨fun j => hT _ (hxmem j), hmono, fun j => hpos _ (hxmem j)⟩
    rw [ite_eq_left hT, Set.indicator_of_mem hx,
      ENNReal.ofReal_mul (taxaFactor_nonneg hlam hmu hpsi hrho hrho1 hage hd0),
      ENNReal.ofReal_mul hg0, ← hprod]
    simp only [mem_image_parentRank_iff hage hmono hpar, Function.comp_apply]
  · have hx : x ∉ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _ := fun h =>
      hT fun y hy => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (hperm.mem_iff.2 hy)
        exact h.1 j
    rw [ite_eq_right hT, Set.indicator_of_notMem hx, mul_zero]

/-- **The library's density at the program's tree is the product of the tree's factors**, the
nodes below the origin `T`. -/
theorem saDens_eq (hlam : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hT : ∀ h ∈ nodeHeights t, h < T) :
    saDens lam mu psi rho 0 T d (OrientedSATree.forget ⟨toOriented t, hl⟩)
      = ENNReal.ofReal ((psi / 2) ^ ancestorCount t
          * ((tipAges t).map (saTip lam mu psi rho 0)).prod
          * (bdsG lam mu psi rho T
            * ((branchHeights t).map fun h => lam * bdsG lam mu psi rho h).prod)) := by
  rw [saDens_eq_ite hlam hmu hpsi hrho hrho1 hl hdist hage hd0, if_pos hT]

theorem nodeHeights_le_height {s : HTree ℝ ι} (hs : SAForm (toOriented s)) :
    ∀ h ∈ nodeHeights s, h ≤ height s := by
  induction s with
  | leaf i u => simp [nodeHeights]
  | node h l r ihl ihr =>
    obtain ⟨-, hl, hr, -, -, -, hsl, hsr⟩ := hs
    rw [height_toOriented] at hl hr
    intro x hx
    simp only [nodeHeights, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact le_rfl
    · exact (ihl hsl x hx).trans hl
    · exact (ihr hsr x hx).trans hr

/-- The exponential of the sums over the taxa and over some of the branchings, `B`. -/
theorem exp_taxa_heights (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hcr : rho < 1 ∨ 0 < mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ} (hs : SAForm (toOriented t))
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i)
    {B : List ℝ} (hB : ∀ h ∈ B, h ∈ branchHeights t) :
    Real.exp ((ancestorCount t : ℝ) * Real.log (psi / 2)
        + sumL ((tipAges t).map fun u => Real.log (fbdTip lam mu psi rho u))
        + sumL (B.map fun h => Real.log (lam * fbdG lam mu psi rho h)))
      = (psi / 2) ^ ancestorCount t * ((tipAges t).map (saTip lam mu psi rho 0)).prod
          * (B.map fun h => lam * bdsG lam mu psi rho h).prod := by
  have hc1 := bdsC1_pos (mu := mu) hlam hpsi
  have hc2 := bdsC2_gt (mu := mu) hlam hpsi hrho.le
  have htip : ∀ u ∈ tipAges t, 0 < fbdTip lam mu psi rho u := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := tipAges_mem hu
    rw [fbdTip_eq hlam hpsi]
    exact saTip_pos_of_corner (bdsrParams_zero hlam hmu hpsi hrho.le hrho1) hlam hpsi hrho
      (by simpa using hcr) (hage p hp ▸ hd0 p.1)
  have hbr : ∀ h ∈ B, 0 < lam * fbdG lam mu psi rho h := by
    intro h hh
    have hmem : h ∈ nodeHeights t :=
      (nodeHeights_perm t).mem_iff.2 (List.mem_append_right _ (hB h hh))
    rw [fbdG_eq hlam hpsi]
    exact mul_pos hlam (bdsG_pos hc1 hc2 (nodeHeights_pos hs h hmem).le)
  rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (half_pos hpsi),
    exp_sumL_log _ _ htip, exp_sumL_log _ _ hbr]
  have e1 : (tipAges t).map (fbdTip lam mu psi rho) = (tipAges t).map (saTip lam mu psi rho 0) :=
    List.map_congr_left fun u _ => fbdTip_eq hlam hpsi u
  have e2 : (B.map fun h => lam * fbdG lam mu psi rho h)
      = B.map fun h => lam * bdsG lam mu psi rho h :=
    List.map_congr_left fun h _ => by rw [fbdG_eq hlam hpsi]
  rw [e1, e2]

/-- The exponential of the sums over the taxa and the branchings. -/
theorem exp_taxa_branchings (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hcr : rho < 1 ∨ 0 < mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ} (hs : SAForm (toOriented t))
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) :
    Real.exp ((ancestorCount t : ℝ) * Real.log (psi / 2)
        + sumL ((tipAges t).map fun u => Real.log (fbdTip lam mu psi rho u))
        + sumL ((branchHeights t).map fun h => Real.log (lam * fbdG lam mu psi rho h)))
      = (psi / 2) ^ ancestorCount t * ((tipAges t).map (saTip lam mu psi rho 0)).prod
          * ((branchHeights t).map fun h => lam * bdsG lam mu psi rho h).prod :=
  exp_taxa_heights hlam hmu hcr hpsi hrho hrho1 hs hage hd0 fun _ h => h

/-- **The exponential of the program's sum is the product of the tree's factors**: the
log-density given the origin plus the log of its normaliser is the log of
`(ψ/2)^k ∏_{tips} w(d_i) · g(T) ∏_{branchings} λ g(x_j)`. -/
theorem exp_logFBDOrigin (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hcr : rho < 1 ∨ 0 < mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ} (hs : SAForm (toOriented t))
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hT0 : 0 ≤ T) :
    Real.exp (logFBDOriginAges lam mu psi rho T t + logFBDOriginNorm lam mu psi rho T t)
      = (psi / 2) ^ ancestorCount t * ((tipAges t).map (saTip lam mu psi rho 0)).prod
          * (bdsG lam mu psi rho T
            * ((branchHeights t).map fun h => lam * bdsG lam mu psi rho h).prod) := by
  have hc1 := bdsC1_pos (mu := mu) hlam hpsi
  have hc2 := bdsC2_gt (mu := mu) hlam hpsi hrho.le
  have hE : logFBDOriginAges lam mu psi rho T t + logFBDOriginNorm lam mu psi rho T t
      = ((ancestorCount t : ℝ) * Real.log (psi / 2)
        + sumL ((tipAges t).map fun u => Real.log (fbdTip lam mu psi rho u))
        + sumL ((branchHeights t).map fun h => Real.log (lam * fbdG lam mu psi rho h)))
        + Real.log (fbdG lam mu psi rho T) := by
    unfold logFBDOriginAges logFBDOriginNorm logFBDTaxa logBranchings
    simp only [show ∀ x : ℝ, ExpLog.log x = Real.log x from fun _ => rfl,
      show ∀ n : ℕ, (ExpLog.ofNat n : ℝ) = (n : ℝ) from fun _ => rfl, Nat.cast_ofNat]
    ring
  have hg : 0 < fbdG lam mu psi rho T := by
    rw [fbdG_eq hlam hpsi]; exact bdsG_pos hc1 hc2 hT0
  rw [hE, Real.exp_add, Real.exp_log hg, fbdG_eq hlam hpsi,
    exp_taxa_branchings hlam hmu hcr hpsi hrho hrho1 hs hage hd0]
  ring

/-- The log-density with the origin integrated out plus the log of its normaliser is the log of
`(ψ/2)^k ∏_{tips} w(d_i) ∏_{branchings} λ g(x_j) · Ḡ(R)`, `R` the height of the tree. -/
theorem exp_logFBDAges (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hcr : rho < 1 ∨ 0 < mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ} (hs : SAForm (toOriented t))
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hR : 0 ≤ height t) :
    Real.exp (logFBDAges lam mu psi rho t + logFBDAgesNorm lam mu psi rho t)
      = (psi / 2) ^ ancestorCount t * ((tipAges t).map (saTip lam mu psi rho 0)).prod
          * ((branchHeights t).map fun h => lam * bdsG lam mu psi rho h).prod
          * bdsGTail lam mu psi rho (height t) := by
  have hc1 := bdsC1_pos (mu := mu) hlam hpsi
  have hc2 := bdsC2_gt (mu := mu) hlam hpsi hrho.le
  have hE : logFBDAges lam mu psi rho t + logFBDAgesNorm lam mu psi rho t
      = ((ancestorCount t : ℝ) * Real.log (psi / 2)
        + sumL ((tipAges t).map fun u => Real.log (fbdTip lam mu psi rho u))
        + sumL ((branchHeights t).map fun h => Real.log (lam * fbdG lam mu psi rho h)))
        + (Real.log (lam * fbdGTail lam mu psi rho (height t)) - Real.log lam) := by
    unfold logFBDAges logFBDAgesNorm logFBDTaxa logBranchings
    simp only [show ∀ x : ℝ, ExpLog.log x = Real.log x from fun _ => rfl,
      show ∀ n : ℕ, (ExpLog.ofNat n : ℝ) = (n : ℝ) from fun _ => rfl, Nat.cast_ofNat]
    ring
  have hG : 0 < bdsGTail lam mu psi rho (height t) := bdsGTail_pos hc1 hc2 hR
  rw [hE, Real.exp_add, Real.exp_sub, fbdGTail_eq hlam hpsi, Real.exp_log (mul_pos hlam hG),
    Real.exp_log hlam, exp_taxa_branchings hlam hmu hcr hpsi hrho hrho1 hs hage hd0]
  field_simp

theorem ofReal_exp_div (a b : ℝ) :
    ENNReal.ofReal (Real.exp a) = ENNReal.ofReal (Real.exp (a + b)) / ENNReal.ofReal (Real.exp b) := by
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_add,
    mul_div_assoc, div_self (Real.exp_pos b).ne', mul_one]

/-- **The program's density given the origin is the library's**: for a legal tree with sampled
ancestors as zero-length leaves, distinct node heights, root below the origin `T`, and leaf ages
the ages `d` of the taxa, `exp (logFBDOriginAges λ μ ψ ρ T t)` is `saDens` at the sampled-ancestor
tree it forgets to, divided by the mass `saMeasure … univ`: the density of `saPrior` with respect
to `saRef d`. -/
theorem fbdOriginAges_eq [Nonempty ι] (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hcr : rho < 1 ∨ 0 < mu) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T) (hT : height t < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logFBDOriginAges lam mu psi rho T t))
      = saDens lam mu psi rho 0 T d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / saMeasure lam mu psi rho 0 T d Set.univ := by
  have ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d := by
    rw [leafHeights_eq_map_tips hl.2 hage, hl.1]
  have hT0 : 0 ≤ T := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ((hd0 i).trans_lt (hdT i)).le
  have hN := fbdOriginNorm_eq hlam hmu hpsi hrho hrho1 (T := T) ht hd0 hdT hinj hm
  have hD := saDens_eq hlam hmu hpsi hrho hrho1 hl hdist hage hd0
    (fun h hh => (nodeHeights_le_height hl.2 h hh).trans_lt hT)
  have hE := exp_logFBDOrigin hlam hmu hcr hpsi hrho hrho1 (T := T) hl.2 hage hd0 hT0
  have hmass : saMeasure lam mu psi rho 0 T d Set.univ
      = ENNReal.ofReal (Real.exp (logFBDOriginNorm lam mu psi rho T t)) := hN.symm
  rw [hD, hmass, ← hE]
  exact ofReal_exp_div _ _

/-! ### The origin integrated out -/

/-- With two or more taxa the height of the tree is the height of a node. -/
theorem height_mem_nodeHeights (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι}
    (hl : Legal (toOriented t)) : height t ∈ nodeHeights t := by
  have e : toOriented (lowerA (ancestors (toOriented t)) t)
      = lower (ancestors (toOriented t)) (toOriented t) := toOriented_lowerA _ t
  have hw' : WF (lowerA (ancestors (toOriented t)) t) := by
    show (toOriented _).WellFormed
    rw [e]; exact OrientedTimeTree.wellFormed_lower_ancestors hl.2
  have htips' : tipSet (lowerA (ancestors (toOriented t)) t) = Finset.univ := by
    show (toOriented _).tips = _
    rw [e]; exact (OrientedTimeTree.tips_mapLeaves _ _).trans hl.1
  have hc := leafCount_eq_card hw' htips'
  rw [leafCount_lowerA] at hc
  cases t with
  | leaf i u => simp [leafCount] at hc; omega
  | node h l r => simp [nodeHeights, height]

/-- **The library's density with the origin integrated out, at the program's tree**:
`(ψ/2)^k ∏_{tips} w(d_i) ∏_{branchings} λ g(x_j) · Ḡ(R)`, `R` the height of the tree. -/
theorem fbdAgesDens_eq (hn : 2 ≤ Fintype.card ι) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i ≤ height t) :
    fbdAgesDens lam mu psi rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
      = ENNReal.ofReal ((psi / 2) ^ ancestorCount t
          * ((tipAges t).map (saTip lam mu psi rho 0)).prod
          * ((branchHeights t).map fun h => lam * bdsG lam mu psi rho h).prod
          * bdsGTail lam mu psi rho (height t)) := by
  have hc1 := bdsC1_pos (mu := mu) hlam hpsi
  have hc2 := bdsC2_gt (mu := mu) hlam hpsi hrho.le
  have hRmem := height_mem_nodeHeights hn hl
  have hR0 : 0 < height t := nodeHeights_pos hl.2 _ hRmem
  have hcond : ∀ T, (∀ h ∈ nodeHeights t, h < T) ↔ height t < T := fun T =>
    ⟨fun h => h _ hRmem, fun h x hx => (nodeHeights_le_height hl.2 x hx).trans_lt h⟩
  set K := (psi / 2) ^ ancestorCount t * ((tipAges t).map (saTip lam mu psi rho 0)).prod
      * ((branchHeights t).map fun h => lam * bdsG lam mu psi rho h).prod with hK
  have hg0 : ∀ T, 0 ≤ bdsG lam mu psi rho T := fun T => by unfold bdsG; positivity
  have hint : ∀ T, (originsAbove d).indicator (fun T => saDens lam mu psi rho 0 T d
        (OrientedSATree.forget ⟨toOriented t, hl⟩)) T
      = (Set.Ioi (height t)).indicator
        (fun T => ENNReal.ofReal (bdsG lam mu psi rho T) * ENNReal.ofReal K) T := by
    intro T
    by_cases hT : height t < T
    · have hmem : T ∈ originsAbove d := by
        simp only [originsAbove, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
          forall_true_left]
        exact fun i => ⟨hd0 i, ((hdR i).trans_lt hT).le⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ioi.2 hT),
        saDens_eq_ite hlam hmu hpsi hrho hrho1 hl hdist hage hd0, if_pos ((hcond T).2 hT),
        ← ENNReal.ofReal_mul (hg0 T)]
      congr 1
      rw [hK]; ring
    · rw [Set.indicator_of_notMem (fun h => hT (Set.mem_Ioi.1 h))]
      by_cases hmem : T ∈ originsAbove d
      · rw [Set.indicator_of_mem hmem, saDens_eq_ite hlam hmu hpsi hrho hrho1 hl hdist hage hd0,
          if_neg (mt (hcond T).1 hT)]
      · rw [Set.indicator_of_notMem hmem]
  unfold fbdAgesDens
  simp only [hint]
  have hsub : Set.Ioi (height t) ∩ Set.Ioi 0 = Set.Ioi (height t) :=
    Set.inter_eq_left.2 fun T hT => Set.mem_Ioi.2 (hR0.trans (Set.mem_Ioi.1 hT))
  have hmeas : Measurable fun T => ENNReal.ofReal (bdsG lam mu psi rho T) :=
    ENNReal.measurable_ofReal.comp measurable_bdsG
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hsub,
    lintegral_mul_const _ hmeas, lintegral_bdsG_Ioi hc1 hc2 hR0.le,
    ← ENNReal.ofReal_mul (bdsGTail_pos hc1 hc2 hR0.le).le, mul_comm]

/-- **The program's density with the origin integrated out is the library's**: for a legal tree
on two or more taxa with sampled ancestors as zero-length leaves, distinct node heights, and leaf
ages the ages `d` of the taxa, `exp (logFBDAges λ μ ψ ρ t)` is `fbdAgesDens` at the
sampled-ancestor tree it forgets to, divided by the mass `fbdAgesMeasure … univ`: the density of
`fbdAgesLaw` with respect to `saRef d`. -/
theorem fbdAges_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hcr : rho < 1 ∨ 0 < mu) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i ≤ height t)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logFBDAges lam mu psi rho t))
      = fbdAgesDens lam mu psi rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / fbdAgesMeasure lam mu psi rho 0 d Set.univ := by
  have ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d := by
    rw [leafHeights_eq_map_tips hl.2 hage, hl.1]
  have hR0 : 0 ≤ height t := (nodeHeights_pos hl.2 _ (height_mem_nodeHeights hn hl)).le
  have hN := fbdAgesNorm_eq hlam hmu hpsi hrho hrho1 ht hd0 hinj hm
  have hmass : fbdAgesMeasure lam mu psi rho 0 d Set.univ
      = ENNReal.ofReal (Real.exp (logFBDAgesNorm lam mu psi rho t)) := hN.symm
  rw [fbdAgesDens_eq hn hlam hmu hpsi hrho hrho1 hl hdist hage hd0 hdR, hmass,
    ← exp_logFBDAges hlam hmu hcr hpsi hrho hrho1 hl.2 hage hd0 hR0]
  exact ofReal_exp_div _ _

/-! ### The root age given -/

/-- When every age is below the root, the root is a branching: the first of `branchHeights`, and
not the parent of a sampled ancestor. -/
theorem nodeHeights_tail_perm (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hdR : ∀ i, d i < height t) :
    (nodeHeights t).Perm (height t :: (nodeHeights t).tail) ∧
      (nodeHeights t).tail.Perm (zeroHeights t ++ (branchHeights t).tail) := by
  have hRmem := height_mem_nodeHeights hn hl
  have hperm := nodeHeights_perm t
  cases t with
  | leaf i u => simp [nodeHeights] at hRmem
  | node h l r =>
    have hz : (isZeroLeaf h l || isZeroLeaf h r) = false := by
      rw [Bool.eq_false_iff]
      intro hz
      have hmem : h ∈ zeroHeights (node h l r) := by simp [zeroHeights, hz]
      obtain ⟨a, -, ha⟩ := exists_ancestor_of_zeroHeights hage hmem
      exact (hdR a).ne ha
    have hb : branchHeights (node h l r) = h :: (branchHeights l ++ branchHeights r) := by
      rw [branchHeights_node, hz]; rfl
    refine ⟨List.Perm.refl _, ?_⟩
    rw [hb] at hperm ⊢
    exact (hperm.trans List.perm_middle).cons_inv

/-- The heights in order of rank are those below the top rank and that of the top rank. -/
theorem ofFn_split_top {k m : ℕ} (hk : k = m + 1) (x : Fin k → ℝ) :
    List.ofFn x = (List.ofFn fun j : Fin m => x ⟨j, by omega⟩) ++ [x ⟨m, by omega⟩] := by
  subst hk
  rw [List.ofFn_succ_last]
  rfl

/-- **In order of rank the root is last**: when the heights `x`, increasing, are the node heights,
`x` has the height of the tree at the top rank, and below it the other node heights. -/
theorem rootHeights_of_perm (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hdR : ∀ i, d i < height t) {x : Fin (Fintype.card ι - 1) → ℝ} (hmono : StrictMono x)
    (hperm : (List.ofFn x).Perm (nodeHeights t)) :
    rootHeights (height t) (lowerHeights x) = x ∧
      (List.ofFn (lowerHeights x)).Perm (zeroHeights t ++ (branchHeights t).tail) := by
  have ht : Fintype.card ι - 2 < Fintype.card ι - 1 := by omega
  have htop : x ⟨Fintype.card ι - 2, ht⟩ = height t := by
    refine le_antisymm (nodeHeights_le_height hl.2 _
      (hperm.mem_iff.1 (List.mem_ofFn.2 ⟨_, rfl⟩))) ?_
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 (hperm.mem_iff.2 (height_mem_nodeHeights hn hl))
    rw [← hj]
    exact hmono.monotone (Fin.le_def.2 (by have := j.isLt; simp only; omega))
  obtain ⟨h1, h2⟩ := nodeHeights_tail_perm hn hl hage hdR
  refine ⟨?_, ?_⟩
  · funext j
    unfold rootHeights
    split_ifs with h
    · rfl
    · rw [← htop]
      exact congrArg x (Fin.ext (by have := j.isLt; simp only; omega))
  · rw [ofFn_split_top (by omega : Fintype.card ι - 1 = Fintype.card ι - 2 + 1), htop] at hperm
    exact ((List.perm_append_singleton _ _).symm.trans (hperm.trans h1)).cons_inv.trans h2

/-- **The library's density given the root age, at the program's tree**: for a legal tree on two or
more taxa, every age below the root (so that the root is a branching), `saRootTreeDens` at the
sampled-ancestor tree it forgets to is `(ψ/2)^k ∏_{tips} w(d_i) ∏ λ g(x_j)`, the last product over
the branchings below the root. -/
theorem saRootTreeDens_eq (hn : 2 ≤ Fintype.card ι) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hpsi : 0 < psi) (hrho : 0 < rho) (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < height t) :
    saRootTreeDens lam mu psi rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
      = ENNReal.ofReal ((psi / 2) ^ ancestorCount t
          * ((tipAges t).map (saTip lam mu psi rho 0)).prod
          * (((branchHeights t).tail).map fun h => lam * bdsG lam mu psi rho h).prod) := by
  classical
  obtain ⟨hd, -, hmono, hperm, hpar, hdens⟩ := exists_ranked_forget hl hdist hage
  show rankTreeDens (fun τ x => saTaxa lam mu psi rho 0 d (ancestors (toOriented t))
    * saRootH lam mu psi rho (ancestors (toOriented t)) τ x)
    (OrientedSATree.forget ⟨toOriented t, hl⟩).2 = _
  rw [hdens, saTaxa_eq hlam hmu hpsi hrho hrho1 hl hage hd0]
  set x := rankHeights (OrientedSATree.forget ⟨toOriented t, hl⟩).2.toGen (Fintype.card ι - 1)
  have hx : x ∈ posIncr (Fintype.card ι - 1) := ⟨hmono, fun j =>
    nodeHeights_pos hl.2 _ (hperm.mem_iff.1 (List.mem_ofFn.2 ⟨j, rfl⟩))⟩
  have hf : ∀ h, 0 ≤ lam * bdsG lam mu psi rho h := fun h =>
    mul_nonneg hlam.le (by unfold bdsG; positivity)
  have hlow : StrictMono (lowerHeights x) := fun i j hij => hmono hij
  have hprod := prod_map_ite_zero hf (rootHeights_of_perm hn hl hage hdR hmono hperm).2
    (List.nodup_ofFn.2 hlow.injective)
  rw [List.map_ofFn, List.prod_ofFn] at hprod
  unfold saRootH
  rw [Set.indicator_of_mem hx,
    ENNReal.ofReal_mul (taxaFactor_nonneg hlam hmu hpsi hrho hrho1 hage hd0), ← hprod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj := mem_image_parentRank_iff hage hmono hpar ⟨j, by omega⟩
  simp only at hj
  simp only [hj, Function.comp_apply]
  rfl

/-- The log-density given the root age plus the log of its normaliser is the log of
`(ψ/2)^k ∏_{tips} w(d_i) ∏ λ g(x_j)`, the last product over the branchings below the root. -/
theorem exp_logFBDRootAges (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hcr : rho < 1 ∨ 0 < mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ} (hs : SAForm (toOriented t))
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) :
    Real.exp (logFBDRootAges lam mu psi rho t + logFBDRootNorm lam mu psi rho t)
      = (psi / 2) ^ ancestorCount t * ((tipAges t).map (saTip lam mu psi rho 0)).prod
          * (((branchHeights t).tail).map fun h => lam * bdsG lam mu psi rho h).prod := by
  have hE : logFBDRootAges lam mu psi rho t + logFBDRootNorm lam mu psi rho t
      = (ancestorCount t : ℝ) * Real.log (psi / 2)
        + sumL ((tipAges t).map fun u => Real.log (fbdTip lam mu psi rho u))
        + sumL (((branchHeights t).tail).map fun h => Real.log (lam * fbdG lam mu psi rho h)) := by
    unfold logFBDRootAges logFBDRootNorm logFBDTaxa logBranchings
    simp only [show ∀ x : ℝ, ExpLog.log x = Real.log x from fun _ => rfl,
      show ∀ n : ℕ, (ExpLog.ofNat n : ℝ) = (n : ℝ) from fun _ => rfl, Nat.cast_ofNat]
    ring
  rw [hE, exp_taxa_heights hlam hmu hcr hpsi hrho hrho1 hs hage hd0 fun h hh =>
    List.mem_of_mem_tail hh]

/-- **The program's density given the root age is the library's**: for a legal tree on two or more
taxa with sampled ancestors as zero-length leaves, distinct node heights, leaf ages the ages `d` of
the taxa, all below the root, `exp (logFBDRootAges λ μ ψ ρ t)` is `saRootTreeDens` at the
sampled-ancestor tree it forgets to, divided by the mass `saRootMeasure … univ`, the root age the
height of the tree. By `saRootMeasure_eq_withDensity` (`saRootPrior_eq_withDensity`) this is the
density of `saRootPrior` with respect to `saRootRef d (height t)`. -/
theorem fbdRootAges_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hcr : rho < 1 ∨ 0 < mu)
    (hpsi : 0 < psi) (hrho : 0 < rho) (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < height t)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logFBDRootAges lam mu psi rho t))
      = saRootTreeDens lam mu psi rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / saRootMeasure lam mu psi rho 0 d (height t) Set.univ := by
  have ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d := by
    rw [leafHeights_eq_map_tips hl.2 hage, hl.1]
  have hmass : saRootMeasure lam mu psi rho 0 d (height t) Set.univ
      = ENNReal.ofReal (Real.exp (logFBDRootNorm lam mu psi rho t)) :=
    (fbdRootNorm_eq hlam hmu hpsi hrho hrho1 hn ht hd0 hdR hinj hm (Or.inl hcr)).symm
  rw [saRootTreeDens_eq hn hlam hmu hpsi hrho hrho1 hl hdist hage hd0 hdR, hmass,
    ← exp_logFBDRootAges hlam hmu hcr hpsi hrho hrho1 hl.2 hage hd0]
  exact ofReal_exp_div _ _

/-- The diagonal of the matrix of heights is the leaf ages. -/
theorem toGen_self {d : ι → ℝ} {s : HTree ℝ ι} (hs : SAForm (toOriented s))
    (hage : ∀ p ∈ leafPairs s, d p.1 = p.2) {i : ι} (hi : i ∈ (toOriented s).tips) :
    (toOriented s).toGen i i = d i := by
  induction s with
  | leaf j u =>
    rw [tips_leaf, Finset.mem_singleton] at hi
    subst hi
    have hd : d i = u := hage (i, u) (List.mem_singleton.2 rfl)
    simp [toOriented, OrientedTimeTree.toGen, hd]
  | node h l r ihl ihr =>
    obtain ⟨hdis, -, hsl, hsr⟩ := sAForm_node hs
    rcases Finset.mem_union.1 hi with h' | h'
    · exact (OrientedTimeTree.toGen_node_left h _ h' h').trans (ihl hsl (leafPairs_left hage) h')
    · exact (OrientedTimeTree.toGen_node_right h hdis h' h').trans
        (ihr hsr (leafPairs_right hage) h')

/-- **The program's tree is one of the trees of `saRootRef d (height t)`**: the sampled-ancestor
tree it forgets to is `saTreeOfRoot` at its set of ancestors, a ranked tree that carries them below
the root, and valid heights below the root, with each ancestor's parent at the ancestor's age. -/
theorem forget_eq_saTreeOfRoot [Nonempty ι] (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hdR : ∀ i, d i < height t)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) :
    ∃ (τ : RankedTrees ι) (y : Fin (Fintype.card ι - 2) → ℝ),
      FitsAncestorsRoot τ.1 (ancestors (toOriented t)) ∧
      rootHeights (height t) y ∈ validHeights (saTimes d (ancestors (toOriented t))) τ.1 ∧
      (∀ a ∈ ancestors (toOriented t), ∃ h : parentRank τ.1 a < Fintype.card ι - 2,
        y ⟨_, h⟩ = d a) ∧
      OrientedSATree.forget ⟨toOriented t, hl⟩
        = saTreeOfRoot d (ancestors (toOriented t)) τ.1 (height t) y := by
  obtain ⟨hd, htips, hmono, hperm, hpar, -⟩ := exists_ranked_forget hl hdist hage
  set p := OrientedSATree.forget ⟨toOriented t, hl⟩ with hp
  set A := ancestors (toOriented t) with hA
  have hdiag : (fun i => p.2.toGen i i) = saTimes d A := by
    funext i
    have hi : i ∈ (toOriented t).tips := hl.1 ▸ Finset.mem_univ i
    exact (OrientedTimeTree.toGen_mapLeaves_self _ _ hi).trans
      (by rw [toGen_self hl.2 hage hi]; rfl)
  have hG := genOf_rankHeights p.2 htips hd
  rw [hdiag] at hG
  obtain ⟨hroot, -⟩ := rootHeights_of_perm hn hl hage hdR hmono hperm
  have hlow : ∀ a ∈ A, ∃ h : parentRank (p.2.toRanked hd) a < Fintype.card ι - 2,
      lowerHeights (rankHeights p.2.toGen (Fintype.card ι - 1)) ⟨_, h⟩ = d a := by
    intro a ha
    obtain ⟨h, hx⟩ := hpar a ha
    have hlt : parentRank (p.2.toRanked hd) a < Fintype.card ι - 2 := by
      by_contra hge
      have h1 := congrFun hroot ⟨_, h⟩
      rw [hx] at h1
      exact (hdR a).ne (h1.symm.trans (dite_eq_right hge))
    exact ⟨hlt, hx⟩
  refine ⟨⟨p.2.toRanked hd, (TimeTree.tips_toRanked _ _).trans htips⟩,
    lowerHeights (rankHeights p.2.toGen (Fintype.card ι - 1)),
    ⟨⟨fun a ha => (hpar a ha).1, fun a ha b hb hab => ?_⟩, fun a ha => (hlow a ha).1⟩, ?_, hlow, ?_⟩
  · obtain ⟨h1, e1⟩ := hpar a ha
    obtain ⟨h2, e2⟩ := hpar b hb
    have hdab : d a = d b := by rw [← e1, ← e2]; exact congrArg _ (Fin.ext hab)
    refine hinj a b hdab (ne_of_gt ?_)
    exact nodeHeights_pos hl.2 _ ((nodeHeights_perm t).mem_iff.2
      (List.mem_append_left _ (age_mem_zeroHeights hage ha)))
  · rw [hroot]
    exact ⟨by rw [hG]; exact rankedOfGen_eq p.2 htips rfl hd, by rw [hG]⟩
  · refine Prod.ext rfl ?_
    show p.2 = treeOfGen (genOf _ _ (rootHeights _ _))
    rw [hroot, hG, treeOfGen_toGen p.2 htips]

end Main

end HTree

end PhyloLean
