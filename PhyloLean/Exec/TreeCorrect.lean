import PhyloLean.Exec.Tree
import PhyloLean.TimeTree.Oriented

/-!
# The trees of `Exec/Tree.lean` are oriented time-trees

Over the real numbers an `HTree ℝ ι`, the tree a program runs on, is an `OrientedTimeTree ι`, and
the list of its vertices records its clusters. The proofs that a program computes a density of the
library (`Exec/DensityCorrect.lean` and the files after it) read the tree through these.

| Statement | Meaning |
|---|---|
| `toOriented`, `ofOriented` | `HTree ℝ ι` is `OrientedTimeTree ι` |
| `WF`, `tipSet` | well-formedness and the set of tips, as those of the oriented tree |
| `gen_left`, `gen_right`, `gen_cross` | the matrix of heights of a node from those of its children |
| `verts_spec` | what the list of vertices records: the cluster, its height, and when its lineage ends |
| `exists_vert_of_mem_clusters` | every cluster of the tree is in the list |
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace PhyloLean

namespace HTree

variable {ι : Type} [DecidableEq ι]

/-! ### The two tree types -/

/-- A tree as data, read as a time-tree of the library. -/
def toOriented : HTree ℝ ι → OrientedTimeTree ι
  | leaf i t => .leaf i t
  | node h l r => .node h (toOriented l) (toOriented r)

/-- A time-tree of the library, as data. -/
def ofOriented : OrientedTimeTree ι → HTree ℝ ι
  | .leaf i t => leaf i t
  | .node h l r => node h (ofOriented l) (ofOriented r)

theorem ofOriented_toOriented (t : HTree ℝ ι) : ofOriented (toOriented t) = t := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr => simp [toOriented, ofOriented, ihl, ihr]

theorem toOriented_ofOriented (t : OrientedTimeTree ι) : toOriented (ofOriented t) = t := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr => simp [toOriented, ofOriented, ihl, ihr]

/-- The set of tips. -/
abbrev tipSet (t : HTree ℝ ι) : Finset ι := (toOriented t).tips

/-- The matrix of heights. -/
noncomputable abbrev gen (t : HTree ℝ ι) : Gen ι := (toOriented t).toGen

/-- Well formed: at every node the children have disjoint tips and are strictly lower. -/
abbrev WF (t : HTree ℝ ι) : Prop := (toOriented t).WellFormed

theorem height_toOriented (t : HTree ℝ ι) : (toOriented t).height = height t := by
  cases t <;> rfl

theorem tipSet_eq (t : HTree ℝ ι) : tipSet t = (tips t).toFinset := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr =>
    show tipSet l ∪ tipSet r = (tips l ++ tips r).toFinset
    rw [List.toFinset_append, ihl, ihr]

theorem mem_tipSet {t : HTree ℝ ι} {i : ι} : i ∈ tipSet t ↔ i ∈ tips t := by
  rw [tipSet_eq, List.mem_toFinset]

theorem leafCount_toOriented (t : HTree ℝ ι) : (toOriented t).leafCount = leafCount t := by
  induction t with
  | leaf i t => rfl
  | node h l r ihl ihr => simp [toOriented, OrientedTimeTree.leafCount, leafCount, ihl, ihr]

theorem tipSet_node (h : ℝ) (l r : HTree ℝ ι) : tipSet (node h l r) = tipSet l ∪ tipSet r := rfl

theorem tipSet_nonempty (t : HTree ℝ ι) : (tipSet t).Nonempty :=
  OrientedTimeTree.tips_nonempty _

theorem tips_ne_nil (t : HTree ℝ ι) : tips t ≠ [] := by
  obtain ⟨i, hi⟩ := tipSet_nonempty t
  rw [mem_tipSet] at hi
  intro h
  rw [h] at hi
  simp at hi

theorem wf_node {h : ℝ} {l r : HTree ℝ ι} :
    WF (node h l r) ↔ Disjoint (tipSet l) (tipSet r) ∧ height l < h ∧ height r < h ∧ WF l ∧ WF r := by
  show (Disjoint (tipSet l) (tipSet r) ∧ (toOriented l).height < h ∧ (toOriented r).height < h ∧
    WF l ∧ WF r) ↔ _
  rw [height_toOriented, height_toOriented]

theorem gen_left (h : ℝ) {l : HTree ℝ ι} (r : HTree ℝ ι) {a b : ι} (ha : a ∈ tipSet l)
    (hb : b ∈ tipSet l) : gen (node h l r) a b = gen l a b :=
  OrientedTimeTree.toGen_node_left h _ ha hb

theorem gen_right (h : ℝ) {l r : HTree ℝ ι} (hd : Disjoint (tipSet l) (tipSet r)) {a b : ι}
    (ha : a ∈ tipSet r) (hb : b ∈ tipSet r) : gen (node h l r) a b = gen r a b :=
  OrientedTimeTree.toGen_node_right h hd ha hb

theorem gen_cross (h : ℝ) {l r : HTree ℝ ι} (hd : Disjoint (tipSet l) (tipSet r)) {a b : ι}
    (ha : a ∈ tipSet l) (hb : b ∈ tipSet r) : gen (node h l r) a b = h :=
  OrientedTimeTree.toGen_node_cross h hd ha hb

theorem gen_cross' (h : ℝ) {l r : HTree ℝ ι} (hd : Disjoint (tipSet l) (tipSet r)) {a b : ι}
    (ha : a ∈ tipSet r) (hb : b ∈ tipSet l) : gen (node h l r) a b = h :=
  OrientedTimeTree.toGen_node_cross' h hd ha hb

/-! ### The list of vertices -/

theorem mem_verts_leaf {q : Option ℝ} {i : ι} {t : ℝ} {v : List ι × ℝ × Option ℝ} :
    v ∈ verts q (leaf i t) ↔ v = ([i], t, q) := by
  simp [verts]

theorem mem_verts_node {q : Option ℝ} {h : ℝ} {l r : HTree ℝ ι} {v : List ι × ℝ × Option ℝ} :
    v ∈ verts q (node h l r) ↔
      v = (tips (node h l r), h, q) ∨ v ∈ verts (some h) l ∨ v ∈ verts (some h) r := by
  simp [verts]

theorem root_mem_verts (q : Option ℝ) (ρ : HTree ℝ ι) : (tips ρ, height ρ, q) ∈ verts q ρ := by
  cases ρ with
  | leaf i t => exact mem_verts_leaf.2 rfl
  | node h l r => exact mem_verts_node.2 (Or.inl rfl)

/-- What an entry of `verts` records. Its tips are a cluster; its height is the largest entry of
the matrix within the cluster; and either it is the root, or its parent's height `p` is recorded
and the lineage is unmerged exactly before `p`. -/
theorem verts_spec (q : Option ℝ) (ρ : HTree ℝ ι) (hw : WF ρ) (v : List ι × ℝ × Option ℝ)
    (hv : v ∈ verts q ρ) :
    v.1.toFinset ∈ (toOriented ρ).clusters ∧
    (∀ a ∈ v.1.toFinset, ∀ b ∈ v.1.toFinset, gen ρ a b ≤ v.2.1) ∧
    (∃ a ∈ v.1.toFinset, ∃ b ∈ v.1.toFinset, gen ρ a b = v.2.1) ∧
    (v = (tips ρ, height ρ, q) ∨
      (v.1.toFinset ≠ tipSet ρ ∧ ∃ p, v.2.2 = some p ∧ p ≤ height ρ ∧
        ∀ x, Unmerged (tipSet ρ) (gen ρ) v.1.toFinset x ↔ x < p)) := by
  induction ρ generalizing q with
  | leaf i t =>
    rw [mem_verts_leaf] at hv
    subst hv
    refine ⟨?_, ?_, ?_, Or.inl rfl⟩
    · simp [toOriented, OrientedTimeTree.clusters]
    · intro a ha b hb
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
        at ha hb
      subst ha; subst hb
      exact (OrientedTimeTree.toGen_leaf _ t).le
    · exact ⟨i, by simp, i, by simp, OrientedTimeTree.toGen_leaf i t⟩
  | node h l r ihl ihr =>
    obtain ⟨hd, hlh, hrh, hl, hr⟩ := wf_node.1 hw
    have hd' := Finset.disjoint_left.1 hd
    obtain ⟨xl, hxl⟩ := tipSet_nonempty l
    obtain ⟨xr, hxr⟩ := tipSet_nonempty r
    rw [mem_verts_node] at hv
    rcases hv with hv | hv | hv
    · subst hv
      have hC : (tips (node h l r)).toFinset = tipSet (node h l r) := (tipSet_eq _).symm
      refine ⟨?_, ?_, ?_, Or.inl rfl⟩
      · show (tips (node h l r)).toFinset ∈ _
        rw [hC]
        exact OrientedTimeTree.tips_mem_clusters _
      · intro a ha b hb
        have ha' : a ∈ tipSet (node h l r) := hC ▸ ha
        have hb' : b ∈ tipSet (node h l r) := hC ▸ hb
        exact OrientedTimeTree.toGen_le_height hw ha' hb'
      · refine ⟨xl, ?_, xr, ?_, gen_cross h hd hxl hxr⟩
        · show xl ∈ (tips (node h l r)).toFinset
          rw [hC, tipSet_node]; exact Finset.mem_union_left _ hxl
        · show xr ∈ (tips (node h l r)).toFinset
          rw [hC, tipSet_node]; exact Finset.mem_union_right _ hxr
    · obtain ⟨hcl, hle, hex, hcase⟩ := ihl (some h) hl hv
      have hCl : v.1.toFinset ⊆ tipSet l := OrientedTimeTree.subset_tips_of_mem_clusters hcl
      have hCne : v.1.toFinset ≠ tipSet (node h l r) := by
        intro hE
        have : xr ∈ v.1.toFinset := by rw [hE, tipSet_node]; exact Finset.mem_union_right _ hxr
        exact hd' (hCl this) hxr
      refine ⟨?_, ?_, ?_, Or.inr ⟨hCne, ?_⟩⟩
      · simp only [toOriented, OrientedTimeTree.clusters, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inl hcl)
      · intro a ha b hb
        rw [gen_left h r (hCl ha) (hCl hb)]
        exact hle a ha b hb
      · obtain ⟨a, ha, b, hb, hab⟩ := hex
        exact ⟨a, ha, b, hb, by rw [gen_left h r (hCl ha) (hCl hb)]; exact hab⟩
      · rcases hcase with hroot | ⟨hne, p, hp, hph, hun⟩
        · have hCeq : v.1.toFinset = tipSet l := by rw [hroot]; exact (tipSet_eq l).symm
          refine ⟨h, by rw [hroot], le_rfl, fun x => ?_⟩
          rw [hCeq]
          constructor
          · intro hU
            have := hU xl hxl xr (by
              rw [Finset.mem_sdiff, tipSet_node]
              exact ⟨Finset.mem_union_right _ hxr, fun h' => hd' h' hxr⟩)
            rwa [gen_cross h hd hxl hxr] at this
          · intro hx i hi j hj
            rw [Finset.mem_sdiff, tipSet_node, Finset.mem_union] at hj
            have hjr : j ∈ tipSet r := hj.1.resolve_left hj.2
            rw [gen_cross h hd hi hjr]
            exact hx
        · refine ⟨p, hp, hph.trans hlh.le, fun x => ?_⟩
          rw [← hun x]
          constructor
          · intro hU i hi j hj
            rw [Finset.mem_sdiff] at hj
            have := hU i hi j (by
              rw [Finset.mem_sdiff, tipSet_node]
              exact ⟨Finset.mem_union_left _ hj.1, hj.2⟩)
            rwa [gen_left h r (hCl hi) hj.1] at this
          · intro hU i hi j hj
            rw [Finset.mem_sdiff, tipSet_node, Finset.mem_union] at hj
            rcases hj.1 with hjl | hjr
            · rw [gen_left h r (hCl hi) hjl]
              exact hU i hi j (Finset.mem_sdiff.2 ⟨hjl, hj.2⟩)
            · rw [gen_cross h hd (hCl hi) hjr]
              exact ((hun x).1 hU).trans_le (hph.trans hlh.le)
    · obtain ⟨hcl, hle, hex, hcase⟩ := ihr (some h) hr hv
      have hCr : v.1.toFinset ⊆ tipSet r := OrientedTimeTree.subset_tips_of_mem_clusters hcl
      have hCne : v.1.toFinset ≠ tipSet (node h l r) := by
        intro hE
        have : xl ∈ v.1.toFinset := by rw [hE, tipSet_node]; exact Finset.mem_union_left _ hxl
        exact hd' hxl (hCr this)
      refine ⟨?_, ?_, ?_, Or.inr ⟨hCne, ?_⟩⟩
      · simp only [toOriented, OrientedTimeTree.clusters, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr hcl)
      · intro a ha b hb
        rw [gen_right h hd (hCr ha) (hCr hb)]
        exact hle a ha b hb
      · obtain ⟨a, ha, b, hb, hab⟩ := hex
        exact ⟨a, ha, b, hb, by rw [gen_right h hd (hCr ha) (hCr hb)]; exact hab⟩
      · rcases hcase with hroot | ⟨hne, p, hp, hph, hun⟩
        · have hCeq : v.1.toFinset = tipSet r := by rw [hroot]; exact (tipSet_eq r).symm
          refine ⟨h, by rw [hroot], le_rfl, fun x => ?_⟩
          rw [hCeq]
          constructor
          · intro hU
            have := hU xr hxr xl (by
              rw [Finset.mem_sdiff, tipSet_node]
              exact ⟨Finset.mem_union_left _ hxl, fun h' => hd' hxl h'⟩)
            rwa [gen_cross' h hd hxr hxl] at this
          · intro hx i hi j hj
            rw [Finset.mem_sdiff, tipSet_node, Finset.mem_union] at hj
            have hjl : j ∈ tipSet l := hj.1.resolve_right hj.2
            rw [gen_cross' h hd hi hjl]
            exact hx
        · refine ⟨p, hp, hph.trans hrh.le, fun x => ?_⟩
          rw [← hun x]
          constructor
          · intro hU i hi j hj
            rw [Finset.mem_sdiff] at hj
            have := hU i hi j (by
              rw [Finset.mem_sdiff, tipSet_node]
              exact ⟨Finset.mem_union_right _ hj.1, hj.2⟩)
            rwa [gen_right h hd (hCr hi) hj.1] at this
          · intro hU i hi j hj
            rw [Finset.mem_sdiff, tipSet_node, Finset.mem_union] at hj
            rcases hj.1 with hjl | hjr
            · rw [gen_cross' h hd (hCr hi) hjl]
              exact ((hun x).1 hU).trans_le (hph.trans hrh.le)
            · rw [gen_right h hd (hCr hi) hjr]
              exact hU i hi j (Finset.mem_sdiff.2 ⟨hjr, hj.2⟩)

/-- Every cluster is the tip set of an entry of `verts`. -/
theorem exists_vert_of_mem_clusters (q : Option ℝ) (ρ : HTree ℝ ι) {C : Finset ι}
    (hC : C ∈ (toOriented ρ).clusters) : ∃ v ∈ verts q ρ, v.1.toFinset = C := by
  induction ρ generalizing q with
  | leaf i t =>
    have h1 : C = {i} := by simpa [toOriented, OrientedTimeTree.clusters] using hC
    exact ⟨([i], t, q), mem_verts_leaf.2 rfl, by rw [h1]; rfl⟩
  | node h l r ihl ihr =>
    have hC' : C = tipSet l ∪ tipSet r ∨ C ∈ (toOriented l).clusters ∨
        C ∈ (toOriented r).clusters := by
      simpa [toOriented, OrientedTimeTree.clusters] using hC
    rcases hC' with hC' | hC' | hC'
    · exact ⟨_, root_mem_verts q _, by rw [hC']; exact (tipSet_eq (node h l r)).symm⟩
    · obtain ⟨v, hv, hvC⟩ := ihl (some h) hC'
      exact ⟨v, mem_verts_node.2 (Or.inr (Or.inl hv)), hvC⟩
    · obtain ⟨v, hv, hvC⟩ := ihr (some h) hC'
      exact ⟨v, mem_verts_node.2 (Or.inr (Or.inr hv)), hvC⟩

end HTree

end PhyloLean
