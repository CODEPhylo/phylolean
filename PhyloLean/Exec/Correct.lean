import PhyloLean.Exec.HeatBath
import PhyloLean.TimeTree.Oriented

/-!
# The program of `Exec/HeatBath.lean` computes the heat-bath move

Over the real numbers, `HTree.heatBathMove` is the `reattach` of `Coalescent/Genealogy.lean`.
The same code runs over `Float` in the executable `heatbath`; rounding is not covered here.

| Statement | Meaning |
|---|---|
| `toOriented`, `ofOriented` | `HTree ℝ ι` is `OrientedTimeTree ι` |
| `prune_spec` | pruning a subtree below the root gives a well-formed rest and the subtree, heights unchanged |
| `verts_spec` | what the list of vertices records: the cluster, its height, and when its lineage ends |
| `insertAt_spec` | the matrix of heights after a subtree is inserted above a vertex |
| `heatBathMove_spec` | the output is a well-formed tree on the same tips; the subtree and the rest keep their heights |
| `toGen_heatBathMove` | the matrix of heights of the output is `reattach` of the matrix of the input |

The last statement assumes that no two lineages that could be joined ring at the same time, which
has probability one for independent continuous clocks.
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

/-- `s` occurs in `t` as a subtree, unchanged. -/
inductive IsSubtree : HTree ℝ ι → HTree ℝ ι → Prop
  | refl (t : HTree ℝ ι) : IsSubtree t t
  | left {s : HTree ℝ ι} {h : ℝ} {l : HTree ℝ ι} (r : HTree ℝ ι) : IsSubtree s l →
      IsSubtree s (node h l r)
  | right {s : HTree ℝ ι} {h : ℝ} {r : HTree ℝ ι} (l : HTree ℝ ι) : IsSubtree s r →
      IsSubtree s (node h l r)

/-! ### Pruning -/

theorem all_iff (t : HTree ℝ ι) (B : Finset ι) :
    (tips t).all (fun i => decide (i ∈ B)) = true ↔ tipSet t ⊆ B := by
  simp [List.all_eq_true, tipSet_eq, Finset.subset_iff]

theorem any_iff (t : HTree ℝ ι) (B : Finset ι) :
    (tips t).any (fun i => decide (i ∈ B)) = true ↔ ∃ i ∈ tipSet t, i ∈ B := by
  simp [List.any_eq_true, tipSet_eq]

/-- Pruning the subtree with tip set `B`, a cluster other than the whole tree: the result is a
well-formed rest on the other tips and the subtree itself, and all heights are unchanged. -/
theorem prune_spec {tree : HTree ℝ ι} (hw : WF tree) {B : Finset ι}
    (hB : B ∈ (toOriented tree).clusters) (hne : B ≠ tipSet tree) :
    ∃ ρ sub, prune (fun i => decide (i ∈ B)) tree = some (ρ, sub) ∧ WF ρ ∧ WF sub ∧
      tipSet sub = B ∧ tipSet ρ = tipSet tree \ B ∧ height ρ ≤ height tree ∧ IsSubtree sub tree ∧
      (∀ a ∈ tipSet ρ, ∀ b ∈ tipSet ρ, gen ρ a b = gen tree a b) ∧
      (∀ a ∈ B, ∀ b ∈ B, gen sub a b = gen tree a b) := by
  induction tree with
  | leaf i t =>
    exfalso
    have h1 : B = {i} := by simpa [toOriented, OrientedTimeTree.clusters] using hB
    exact hne h1
  | node h l r ihl ihr =>
    obtain ⟨hd, hlh, hrh, hl, hr⟩ := wf_node.1 hw
    have hd' := Finset.disjoint_left.1 hd
    obtain ⟨xl, hxl⟩ := tipSet_nonempty l
    obtain ⟨xr, hxr⟩ := tipSet_nonempty r
    have hB' : B = tipSet l ∪ tipSet r ∨ B ∈ (toOriented l).clusters ∨
        B ∈ (toOriented r).clusters := by
      simpa [toOriented, OrientedTimeTree.clusters] using hB
    rcases hB' with hB' | hB' | hB'
    · exact absurd hB' hne
    · have hBl : B ⊆ tipSet l := OrientedTimeTree.subset_tips_of_mem_clusters hB'
      obtain ⟨x, hx⟩ := OrientedTimeTree.nonempty_of_mem_clusters hB'
      by_cases hE : B = tipSet l
      · have h1 : (tips l).all (fun i => decide (i ∈ B)) = true := (all_iff l B).2 hE.ge
        refine ⟨r, l, by rw [prune, if_pos h1], hr, hl, hE.symm, ?_, hrh.le,
          IsSubtree.left _ (IsSubtree.refl _), ?_, ?_⟩
        · rw [tipSet_node, hE, Finset.union_sdiff_cancel_left hd]
        · intro a ha b hb
          exact (gen_right h hd ha hb).symm
        · intro a ha b hb
          rw [hE] at ha hb
          exact (gen_left h r ha hb).symm
      · have h1 : ¬ (tips l).all (fun i => decide (i ∈ B)) = true := fun h1 =>
          hE (Finset.Subset.antisymm hBl ((all_iff l B).1 h1))
        have h2 : ¬ (tips r).all (fun i => decide (i ∈ B)) = true := fun h2 =>
          hd' (hBl ((all_iff r B).1 h2 hxr)) hxr
        have h3 : (tips l).any (fun i => decide (i ∈ B)) = true :=
          (any_iff l B).2 ⟨x, hBl hx, hx⟩
        obtain ⟨ρ, sub, hpr, hwρ, hws, hst, hρt, hρh, hsub, hgρ, hgs⟩ := ihl hl hB' hE
        have hρl : tipSet ρ ⊆ tipSet l := by rw [hρt]; exact Finset.sdiff_subset
        have hdρ : Disjoint (tipSet ρ) (tipSet r) := Finset.disjoint_of_subset_left hρl hd
        refine ⟨node h ρ r, sub, by rw [prune, if_neg h1, if_neg h2, if_pos h3, hpr]; rfl,
          wf_node.2 ⟨hdρ, hρh.trans_lt hlh, hrh, hwρ, hr⟩, hws, hst, ?_, le_rfl,
          IsSubtree.left _ hsub, ?_, ?_⟩
        · rw [tipSet_node, tipSet_node, hρt, Finset.union_sdiff_distrib]
          congr 1
          refine (Finset.sdiff_eq_self_of_disjoint ?_).symm
          exact Finset.disjoint_left.2 fun a ha hab => hd' (hBl hab) ha
        · intro a ha b hb
          rw [tipSet_node, Finset.mem_union] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · rw [gen_left h r ha hb, gen_left h r (hρl ha) (hρl hb), hgρ a ha b hb]
          · rw [gen_cross h hdρ ha hb, gen_cross h hd (hρl ha) hb]
          · rw [gen_cross' h hdρ ha hb, gen_cross' h hd ha (hρl hb)]
          · rw [gen_right h hdρ ha hb, gen_right h hd ha hb]
        · intro a ha b hb
          rw [gen_left h r (hBl ha) (hBl hb), hgs a ha b hb]
    · have hBr : B ⊆ tipSet r := OrientedTimeTree.subset_tips_of_mem_clusters hB'
      obtain ⟨x, hx⟩ := OrientedTimeTree.nonempty_of_mem_clusters hB'
      have h1 : ¬ (tips l).all (fun i => decide (i ∈ B)) = true := fun h1 =>
        hd' hxl (hBr ((all_iff l B).1 h1 hxl))
      by_cases hE : B = tipSet r
      · have h2 : (tips r).all (fun i => decide (i ∈ B)) = true := (all_iff r B).2 hE.ge
        refine ⟨l, r, by rw [prune, if_neg h1, if_pos h2], hl, hr, hE.symm, ?_, hlh.le,
          IsSubtree.right _ (IsSubtree.refl _), ?_, ?_⟩
        · rw [tipSet_node, hE, Finset.union_sdiff_cancel_right hd]
        · intro a ha b hb
          exact (gen_left h r ha hb).symm
        · intro a ha b hb
          rw [hE] at ha hb
          exact (gen_right h hd ha hb).symm
      · have h2 : ¬ (tips r).all (fun i => decide (i ∈ B)) = true := fun h2 =>
          hE (Finset.Subset.antisymm hBr ((all_iff r B).1 h2))
        have h3 : ¬ (tips l).any (fun i => decide (i ∈ B)) = true := by
          rw [any_iff]
          rintro ⟨i, hi, hiB⟩
          exact hd' hi (hBr hiB)
        obtain ⟨ρ, sub, hpr, hwρ, hws, hst, hρt, hρh, hsub, hgρ, hgs⟩ := ihr hr hB' hE
        have hρr : tipSet ρ ⊆ tipSet r := by rw [hρt]; exact Finset.sdiff_subset
        have hdρ : Disjoint (tipSet l) (tipSet ρ) := Finset.disjoint_of_subset_right hρr hd
        refine ⟨node h l ρ, sub, by rw [prune, if_neg h1, if_neg h2, if_neg h3, hpr]; rfl,
          wf_node.2 ⟨hdρ, hlh, hρh.trans_lt hrh, hl, hwρ⟩, hws, hst, ?_, le_rfl,
          IsSubtree.right _ hsub, ?_, ?_⟩
        · rw [tipSet_node, tipSet_node, hρt, Finset.union_sdiff_distrib]
          congr 1
          refine (Finset.sdiff_eq_self_of_disjoint ?_).symm
          exact Finset.disjoint_left.2 fun a ha hab => hd' ha (hBr hab)
        · intro a ha b hb
          rw [tipSet_node, Finset.mem_union] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · rw [gen_left h ρ ha hb, gen_left h r ha hb]
          · rw [gen_cross h hdρ ha hb, gen_cross h hd ha (hρr hb)]
          · rw [gen_cross' h hdρ ha hb, gen_cross' h hd (hρr ha) hb]
          · rw [gen_right h hdρ ha hb, gen_right h hd (hρr ha) (hρr hb), hgρ a ha b hb]
        · intro a ha b hb
          rw [gen_right h hd (hBr ha) (hBr hb), hgs a ha b hb]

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

/-! ### Inserting the subtree -/

/-- Nothing is inserted in a tree that has none of the tips named. -/
theorem insertAt_of_not_mem {L : List ι} (h' : ℝ) (sub : HTree ℝ ι) (ρ : HTree ℝ ι)
    (hL : ∀ i ∈ tipSet ρ, i ∉ L) : insertAt L h' sub ρ = ρ := by
  have key : ∀ τ : HTree ℝ ι, (∀ i ∈ tipSet τ, i ∉ L) → tips τ ≠ L := by
    intro τ hτ hE
    obtain ⟨i, hi⟩ := tipSet_nonempty τ
    exact hτ i hi (hE ▸ mem_tipSet.1 hi)
  induction ρ with
  | leaf i t =>
    have : ¬ [i] = L := key (leaf i t) hL
    rw [insertAt, if_neg this]
  | node h l r ihl ihr =>
    have := key (node h l r) hL
    rw [insertAt, if_neg this,
      ihl fun i hi => hL i (by rw [tipSet_node]; exact Finset.mem_union_left _ hi),
      ihr fun i hi => hL i (by rw [tipSet_node]; exact Finset.mem_union_right _ hi)]

/-- The tree after `sub` is inserted at height `h'` above the vertex `v`, where `h'` is above the
vertex and the root of `sub`, and below the parent of the vertex. It is well formed, `sub` and the
old tree keep their heights, and a tip of `sub` meets a tip `b` of the old tree at `h'` when `b` is
below the vertex, and otherwise where the vertex meets `b`. -/
theorem insertAt_spec (sub : HTree ℝ ι) (hws : WF sub) (h' : ℝ) (hsh : height sub < h')
    (ρ : HTree ℝ ι) (q : Option ℝ) (hw : WF ρ) (hd : Disjoint (tipSet ρ) (tipSet sub))
    (v : List ι × ℝ × Option ℝ) (hv : v ∈ verts q ρ) (hvh : v.2.1 < h')
    (hp : ∀ p, v.2.2 = some p → h' < p) :
    WF (insertAt v.1 h' sub ρ) ∧
    tipSet (insertAt v.1 h' sub ρ) = tipSet ρ ∪ tipSet sub ∧
    (∀ p, q = some p → height ρ < p → height (insertAt v.1 h' sub ρ) < p) ∧
    IsSubtree sub (insertAt v.1 h' sub ρ) ∧
    (∀ a ∈ tipSet ρ, ∀ b ∈ tipSet ρ, gen (insertAt v.1 h' sub ρ) a b = gen ρ a b) ∧
    (∀ a ∈ tipSet sub, ∀ b ∈ tipSet sub, gen (insertAt v.1 h' sub ρ) a b = gen sub a b) ∧
    (∀ a ∈ tipSet sub, ∀ b ∈ tipSet ρ,
      (b ∈ v.1.toFinset → gen (insertAt v.1 h' sub ρ) a b = h') ∧
      (b ∉ v.1.toFinset → ∀ c ∈ v.1.toFinset, gen (insertAt v.1 h' sub ρ) a b = gen ρ c b)) := by
  -- inserting above the root of a tree `τ`
  have top : ∀ (τ : HTree ℝ ι) (q : Option ℝ), WF τ → Disjoint (tipSet τ) (tipSet sub) →
      height τ < h' → (∀ p, q = some p → h' < p) →
      WF (node h' τ sub) ∧ tipSet (node h' τ sub) = tipSet τ ∪ tipSet sub ∧
      (∀ p, q = some p → height τ < p → height (node h' τ sub) < p) ∧
      IsSubtree sub (node h' τ sub) ∧
      (∀ a ∈ tipSet τ, ∀ b ∈ tipSet τ, gen (node h' τ sub) a b = gen τ a b) ∧
      (∀ a ∈ tipSet sub, ∀ b ∈ tipSet sub, gen (node h' τ sub) a b = gen sub a b) ∧
      (∀ a ∈ tipSet sub, ∀ b ∈ tipSet τ, gen (node h' τ sub) a b = h') := by
    intro τ q hwτ hdτ hτh hq
    exact ⟨wf_node.2 ⟨hdτ, hτh, hsh, hwτ, hws⟩, rfl, fun p hqp _ => hq p hqp,
      IsSubtree.right _ (IsSubtree.refl _), fun a ha b hb => gen_left h' sub ha hb,
      fun a ha b hb => gen_right h' hdτ ha hb, fun a ha b hb => gen_cross' h' hdτ ha hb⟩
  induction ρ generalizing q with
  | leaf i t =>
    rw [mem_verts_leaf] at hv
    subst hv
    have hE : insertAt [i] h' sub (leaf i t) = node h' (leaf i t) sub := by
      rw [insertAt, if_pos rfl]
    show WF (insertAt [i] h' sub (leaf i t)) ∧ _
    rw [hE]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := top (leaf i t) q hw hd hvh hp
    refine ⟨h1, h2, h3, h4, h5, h6, fun a ha b hb => ⟨fun _ => h7 a ha b hb, fun hb' => ?_⟩⟩
    exact absurd (by rw [tipSet_eq] at hb; exact hb) hb'
  | node h l r ihl ihr =>
    obtain ⟨hdlr, hlh, hrh, hl, hr⟩ := wf_node.1 hw
    have hd' := Finset.disjoint_left.1 hdlr
    obtain ⟨xl, hxl⟩ := tipSet_nonempty l
    obtain ⟨xr, hxr⟩ := tipSet_nonempty r
    have hdl : Disjoint (tipSet l) (tipSet sub) :=
      Finset.disjoint_of_subset_left Finset.subset_union_left hd
    have hdr : Disjoint (tipSet r) (tipSet sub) :=
      Finset.disjoint_of_subset_left Finset.subset_union_right hd
    rw [mem_verts_node] at hv
    rcases hv with hv | hv | hv
    · subst hv
      have hE : insertAt (tips (node h l r)) h' sub (node h l r) = node h' (node h l r) sub := by
        rw [insertAt, if_pos rfl]
      show WF (insertAt (tips (node h l r)) h' sub (node h l r)) ∧ _
      rw [hE]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := top (node h l r) q hw hd hvh hp
      refine ⟨h1, h2, h3, h4, h5, h6, fun a ha b hb => ⟨fun _ => h7 a ha b hb, fun hb' => ?_⟩⟩
      exact absurd (by rw [← tipSet_eq]; exact hb) hb'
    · have hcl := (verts_spec (some h) l hl v hv).1
      have hCl : v.1.toFinset ⊆ tipSet l := OrientedTimeTree.subset_tips_of_mem_clusters hcl
      have hne : tips (node h l r) ≠ v.1 := by
        intro hE
        have : xr ∈ v.1.toFinset := by
          rw [← hE, ← tipSet_eq, tipSet_node]; exact Finset.mem_union_right _ hxr
        exact hd' (hCl this) hxr
      have hrid : insertAt v.1 h' sub r = r := insertAt_of_not_mem h' sub r fun i hi hiL =>
        hd' (hCl (List.mem_toFinset.2 hiL)) hi
      have hE : insertAt v.1 h' sub (node h l r) = node h (insertAt v.1 h' sub l) r := by
        rw [insertAt, if_neg hne, hrid]
      rw [hE]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ihl (some h) hl hdl hv
      have hdo : Disjoint (tipSet (insertAt v.1 h' sub l)) (tipSet r) := by
        rw [h2, Finset.disjoint_union_left]
        exact ⟨hdlr, hdr.symm⟩
      have hlo : tipSet l ⊆ tipSet (insertAt v.1 h' sub l) := by
        rw [h2]; exact Finset.subset_union_left
      have hso : tipSet sub ⊆ tipSet (insertAt v.1 h' sub l) := by
        rw [h2]; exact Finset.subset_union_right
      refine ⟨wf_node.2 ⟨hdo, h3 h rfl hlh, hrh, h1, hr⟩, ?_, fun p _ hlt => hlt,
        IsSubtree.left _ h4, ?_, ?_, ?_⟩
      · rw [tipSet_node, tipSet_node, h2, Finset.union_right_comm]
      · intro a ha b hb
        rw [tipSet_node, Finset.mem_union] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · rw [gen_left h r (hlo ha) (hlo hb), gen_left h r ha hb, h5 a ha b hb]
        · rw [gen_cross h hdo (hlo ha) hb, gen_cross h hdlr ha hb]
        · rw [gen_cross' h hdo ha (hlo hb), gen_cross' h hdlr ha hb]
        · rw [gen_right h hdo ha hb, gen_right h hdlr ha hb]
      · intro a ha b hb
        rw [gen_left h r (hso ha) (hso hb), h6 a ha b hb]
      · intro a ha b hb
        rw [tipSet_node, Finset.mem_union] at hb
        rcases hb with hb | hb
        · rw [gen_left h r (hso ha) (hlo hb)]
          refine ⟨(h7 a ha b hb).1, fun hb' c hc => ?_⟩
          rw [gen_left h r (hCl hc) hb]
          exact (h7 a ha b hb).2 hb' c hc
        · refine ⟨fun hb' => absurd hb (hd' (hCl hb')), fun _ c hc => ?_⟩
          rw [gen_cross h hdo (hso ha) hb, gen_cross h hdlr (hCl hc) hb]
    · have hcl := (verts_spec (some h) r hr v hv).1
      have hCr : v.1.toFinset ⊆ tipSet r := OrientedTimeTree.subset_tips_of_mem_clusters hcl
      have hne : tips (node h l r) ≠ v.1 := by
        intro hE
        have : xl ∈ v.1.toFinset := by
          rw [← hE, ← tipSet_eq, tipSet_node]; exact Finset.mem_union_left _ hxl
        exact hd' hxl (hCr this)
      have hlid : insertAt v.1 h' sub l = l := insertAt_of_not_mem h' sub l fun i hi hiL =>
        hd' hi (hCr (List.mem_toFinset.2 hiL))
      have hE : insertAt v.1 h' sub (node h l r) = node h l (insertAt v.1 h' sub r) := by
        rw [insertAt, if_neg hne, hlid]
      rw [hE]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ihr (some h) hr hdr hv
      have hdo : Disjoint (tipSet l) (tipSet (insertAt v.1 h' sub r)) := by
        rw [h2, Finset.disjoint_union_right]
        exact ⟨hdlr, hdl⟩
      have hro : tipSet r ⊆ tipSet (insertAt v.1 h' sub r) := by
        rw [h2]; exact Finset.subset_union_left
      have hso : tipSet sub ⊆ tipSet (insertAt v.1 h' sub r) := by
        rw [h2]; exact Finset.subset_union_right
      refine ⟨wf_node.2 ⟨hdo, hlh, h3 h rfl hrh, hl, h1⟩, ?_, fun p _ hlt => hlt,
        IsSubtree.right _ h4, ?_, ?_, ?_⟩
      · rw [tipSet_node, tipSet_node, h2, Finset.union_assoc]
      · intro a ha b hb
        rw [tipSet_node, Finset.mem_union] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · rw [gen_left h _ ha hb, gen_left h r ha hb]
        · rw [gen_cross h hdo ha (hro hb), gen_cross h hdlr ha hb]
        · rw [gen_cross' h hdo (hro ha) hb, gen_cross' h hdlr ha hb]
        · rw [gen_right h hdo (hro ha) (hro hb), gen_right h hdlr ha hb, h5 a ha b hb]
      · intro a ha b hb
        rw [gen_right h hdo (hso ha) (hso hb), h6 a ha b hb]
      · intro a ha b hb
        rw [tipSet_node, Finset.mem_union] at hb
        rcases hb with hb | hb
        · refine ⟨fun hb' => absurd (hCr hb') (hd' hb), fun _ c hc => ?_⟩
          rw [gen_cross' h hdo (hso ha) hb, gen_cross' h hdlr (hCr hc) hb]
        · rw [gen_right h hdo (hso ha) (hro hb)]
          refine ⟨(h7 a ha b hb).1, fun hb' c hc => ?_⟩
          rw [gen_right h hdlr (hCr hc) hb]
          exact (h7 a ha b hb).2 hb' c hc

/-! ### Choosing the lineage -/

theorem argmin_spec (l : List (ℝ × List ι)) (hl : l ≠ []) :
    ∃ c, argmin l = some c ∧ c ∈ l ∧ ∀ d ∈ l, c.1 ≤ d.1 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons c cs ih =>
    by_cases hcs : cs = []
    · subst hcs
      exact ⟨c, rfl, by simp, by simp⟩
    · obtain ⟨d, hd, hdm, hdmin⟩ := ih hcs
      by_cases hlt : c.1 < d.1
      · refine ⟨c, by simp [argmin, hd, hlt], by simp, fun e he => ?_⟩
        rcases List.mem_cons.1 he with he | he
        · rw [he]
        · exact hlt.le.trans (hdmin e he)
      · refine ⟨d, by simp [argmin, hd, hlt], List.mem_cons_of_mem _ hdm, fun e he => ?_⟩
        rcases List.mem_cons.1 he with he | he
        · rw [he]; exact not_lt.1 hlt
        · exact hdmin e he

theorem mem_candidates {θ t : ℝ} {clock : List ι → ℝ} {ρ : HTree ℝ ι} {c : ℝ × List ι} :
    c ∈ candidates θ t clock ρ ↔ ∃ v ∈ verts none ρ,
      c = (max t v.2.1 + θ * clock v.1, v.1) ∧
      ∀ p, v.2.2 = some p → max t v.2.1 + θ * clock v.1 < p := by
  simp only [candidates, List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rcases v with ⟨L, hh, _ | p⟩
    · simp only [Option.some.injEq] at h
      exact ⟨h.symm, by simp⟩
    · simp only at h
      split_ifs at h with hlt
      simp only [Option.some.injEq] at h
      exact ⟨h.symm, fun p' hp' => by cases hp'; exact hlt⟩
  · rintro ⟨v, hv, hc, hp⟩
    refine ⟨v, hv, ?_⟩
    rcases v with ⟨L, hh, _ | p⟩
    · simp only [hc]
    · simp only
      rw [if_pos (hp p rfl), hc]

/-- Where `attach` puts the subtree: above a vertex of the rest whose clock rings while its
lineage exists, and no other such clock rings earlier. -/
theorem attach_detail (θ t : ℝ) (clock : List ι → ℝ) (ρ sub : HTree ℝ ι) :
    ∃ v ∈ verts none ρ,
      attach θ t clock ρ sub = some (insertAt v.1 (max t v.2.1 + θ * clock v.1) sub ρ) ∧
      (∀ p, v.2.2 = some p → max t v.2.1 + θ * clock v.1 < p) ∧
      ∀ v' ∈ verts none ρ, (∀ p, v'.2.2 = some p → max t v'.2.1 + θ * clock v'.1 < p) →
        max t v.2.1 + θ * clock v.1 ≤ max t v'.2.1 + θ * clock v'.1 := by
  have hne : candidates θ t clock ρ ≠ [] := by
    have : (max t (height ρ) + θ * clock (tips ρ), tips ρ) ∈ candidates θ t clock ρ :=
      mem_candidates.2 ⟨_, root_mem_verts none ρ, rfl, by simp⟩
    intro h
    rw [h] at this
    simp at this
  obtain ⟨c, hc, hcm, hcmin⟩ := argmin_spec _ hne
  obtain ⟨v, hv, hcv, hp⟩ := mem_candidates.1 hcm
  refine ⟨v, hv, ?_, hp, fun v' hv' hp' => ?_⟩
  · rw [attach, hc, hcv]; rfl
  · have := hcmin _ (mem_candidates.2 ⟨v', hv', rfl, hp'⟩)
    rw [hcv] at this
    exact this

/-! ### The move: what it returns -/

/-- **The output of the move is a tree, and only the place of the subtree has changed.** For a
well-formed tree, a cluster `B` other than the whole tree, `θ > 0` and positive clocks, the move
returns a well-formed tree on the same tips. The subtree with tips `B` occurs in it unchanged,
and every pair of tips outside `B` meets at the same height as before. -/
theorem heatBathMove_spec {θ : ℝ} (t₀ : ℝ) (hθ : 0 < θ) {clock : List ι → ℝ}
    (hclock : ∀ L, 0 < clock L) {tree : HTree ℝ ι} (hw : WF tree) {B : Finset ι}
    (hB : B ∈ (toOriented tree).clusters) (hne : B ≠ tipSet tree) :
    ∃ ρ sub out, prune (fun i => decide (i ∈ B)) tree = some (ρ, sub) ∧
      heatBathMove θ t₀ (fun i => decide (i ∈ B)) clock tree = some out ∧
      WF out ∧ tipSet out = tipSet tree ∧ tipSet sub = B ∧
      IsSubtree sub tree ∧ IsSubtree sub out ∧
      (∀ a ∈ tipSet tree \ B, ∀ b ∈ tipSet tree \ B, gen out a b = gen tree a b) ∧
      (∀ a ∈ B, ∀ b ∈ B, gen out a b = gen tree a b) := by
  obtain ⟨ρ, sub, hpr, hwρ, hws, hst, hρt, -, hsub, hgρ, hgs⟩ := prune_spec hw hB hne
  obtain ⟨v, hv, hatt, hp, -⟩ := attach_detail θ (max t₀ (height sub)) clock ρ sub
  have hd : Disjoint (tipSet ρ) (tipSet sub) := by
    rw [hρt, hst]; exact Finset.sdiff_disjoint
  have hpos : 0 < θ * clock v.1 := mul_pos hθ (hclock _)
  have hvh : v.2.1 < max (max t₀ (height sub)) v.2.1 + θ * clock v.1 := by
    have := le_max_right (max t₀ (height sub)) v.2.1
    linarith
  have hsh : height sub < max (max t₀ (height sub)) v.2.1 + θ * clock v.1 := by
    have := le_max_left (max t₀ (height sub)) v.2.1
    have := le_max_right t₀ (height sub)
    linarith
  obtain ⟨h1, h2, -, h4, h5, h6, -⟩ := insertAt_spec sub hws _ hsh ρ none hwρ hd v hv hvh hp
  have hany : ¬ (tips ρ).any (fun i => decide (i ∈ B)) = true := by
    rw [any_iff, hρt]
    rintro ⟨i, hi, hiB⟩
    exact (Finset.mem_sdiff.1 hi).2 hiB
  have hBsub : B ⊆ tipSet tree := OrientedTimeTree.subset_tips_of_mem_clusters hB
  refine ⟨ρ, sub, _, hpr, ?_, h1, ?_, hst, hsub, h4, ?_, ?_⟩
  · rw [heatBathMove, hpr]
    simp only
    rw [if_neg hany, hatt]
  · rw [h2, hρt, hst, Finset.sdiff_union_of_subset hBsub]
  · intro a ha b hb
    rw [← hρt] at ha hb
    rw [h5 a ha b hb, hgρ a ha b hb]
  · intro a ha b hb
    rw [← hst] at ha hb
    rw [h6 a ha b hb]
    rw [hst] at ha hb
    exact hgs a ha b hb

/-! ### The move is `reattach` -/

section Reattach

variable [Fintype ι]

/-- The height from which a vertex's lineage exists is the later of `t` and the vertex. -/
theorem birth_vert (ρ : HTree ℝ ι) (hw : WF ρ) (v : List ι × ℝ × Option ℝ)
    (hv : v ∈ verts none ρ) (t : ℝ) : birth (gen ρ) v.1.toFinset t = max t v.2.1 := by
  obtain ⟨-, hle, ⟨a, ha, b, hb, hab⟩, -⟩ := verts_spec none ρ hw v hv
  apply le_antisymm
  · rw [birth_le_iff]
    exact ⟨le_max_left _ _, fun i hi j hj => (hle i hi j hj).trans (le_max_right _ _)⟩
  · exact max_le (le_birth _ _ _) (hab ▸ le_birth_of_mem _ t ha hb)

/-- **The program computes the heat-bath move.** For a well-formed tree on all the tips, a
cluster `B` other than the whole tree, and clocks `E` indexed by tip sets, the matrix of heights of
the tree returned by `heatBathMove` is `reattach`, at the constant population size `θ` (the time
change `constRate θ`), applied to the matrix of heights of the input, provided no two lineages that could be joined ring at the same time. -/
theorem toGen_heatBathMove {θ : ℝ} (t₀ : ℝ) (hθ : 0 < θ) (E : Finset ι → ℝ) (hE : ∀ C, 0 < E C)
    {tree : HTree ℝ ι} (hw : WF tree) (huniv : tipSet tree = Finset.univ) {B : Finset ι}
    (hB : B ∈ (toOriented tree).clusters) (hne : B ≠ Finset.univ)
    (hties : ∀ C C',
      LineageOk (constRate θ hθ) (Finset.univ \ B) (gen tree) (birth (gen tree) B t₀) E C →
      LineageOk (constRate θ hθ) (Finset.univ \ B) (gen tree) (birth (gen tree) B t₀) E C' →
      lineageRing (constRate θ hθ) (gen tree) (birth (gen tree) B t₀) E C =
        lineageRing (constRate θ hθ) (gen tree) (birth (gen tree) B t₀) E C' → C = C') :
    ∃ out, heatBathMove θ t₀ (fun i => decide (i ∈ B)) (fun L => E L.toFinset) tree = some out ∧
      gen out = reattach (constRate θ hθ) Finset.univ B (gen tree) (birth (gen tree) B t₀) E := by
  obtain ⟨ρ, sub, hpr, hwρ, hws, hst, hρt, -, hsub, hgρ, hgs⟩ :=
    prune_spec hw hB (huniv ▸ hne)
  rw [huniv] at hρt
  -- the time from which the subtree looks for a parent
  have ht : birth (gen tree) B t₀ = max t₀ (height sub) := by
    rw [← birth_congr t₀ hgs]
    have := birth_vert sub hws _ (root_mem_verts none sub) t₀
    rwa [← tipSet_eq, hst] at this
  rw [ht] at hties ⊢
  set t := max t₀ (height sub) with htdef
  set U : Finset ι := Finset.univ \ B with hU
  obtain ⟨v, hv, hatt, hp, hmin⟩ := attach_detail θ t (fun L => E L.toFinset) ρ sub
  have hd : Disjoint (tipSet ρ) (tipSet sub) := by
    rw [hρt, hst]; exact Finset.sdiff_disjoint
  -- ring times of the vertices of the rest
  have hring : ∀ w ∈ verts none ρ,
      lineageRing (constRate θ hθ) (gen tree) t E w.1.toFinset = max t w.2.1 + θ * E w.1.toFinset := by
    intro w hw'
    have hsubs : w.1.toFinset ⊆ tipSet ρ :=
      OrientedTimeTree.subset_tips_of_mem_clusters (verts_spec none ρ hwρ w hw').1
    unfold lineageRing
    rw [ring_constRate, ← birth_congr t fun i hi j hj => hgρ i (hsubs hi) j (hsubs hj), birth_vert ρ hwρ w hw']
  -- an allowed vertex is an allowed lineage
  have hok : ∀ w ∈ verts none ρ, (∀ p, w.2.2 = some p → max t w.2.1 + θ * E w.1.toFinset < p) →
      LineageOk (constRate θ hθ) U (gen tree) t E w.1.toFinset := by
    intro w hw' hpw
    obtain ⟨hcl, -, -, hcase⟩ := verts_spec none ρ hwρ w hw'
    have hsubs : w.1.toFinset ⊆ tipSet ρ := OrientedTimeTree.subset_tips_of_mem_clusters hcl
    refine ⟨hρt ▸ hsubs, OrientedTimeTree.nonempty_of_mem_clusters hcl, ?_⟩
    rw [hring w hw']
    rcases hcase with hroot | ⟨-, p, hpe, -, hun⟩
    · intro i hi j hj
      exfalso
      rw [Finset.mem_sdiff, ← hρt] at hj
      apply hj.2
      rw [hroot, ← tipSet_eq]
      exact hj.1
    · have := (hun _).2 (hpw p hpe)
      intro i hi j hj
      rw [← hρt] at hj
      rw [← hgρ i (hsubs hi) j (Finset.mem_sdiff.1 hj).1]
      exact this i hi j hj
  -- an allowed lineage is an allowed vertex
  have hko : ∀ C', LineageOk (constRate θ hθ) U (gen tree) t E C' → ∃ w ∈ verts none ρ, w.1.toFinset = C' ∧
      ∀ p, w.2.2 = some p → max t w.2.1 + θ * E w.1.toFinset < p := by
    rintro C' ⟨hsubs, hnon, hun⟩
    rw [← hρt] at hsubs hun
    have hunρ : Unmerged (tipSet ρ) (gen ρ) C' (lineageRing (constRate θ hθ) (gen tree) t E C') := by
      intro i hi j hj
      rw [hgρ i (hsubs hi) j (Finset.mem_sdiff.1 hj).1]
      exact hun i hi j hj
    have hcl : C' ∈ (toOriented ρ).clusters := by
      apply OrientedTimeTree.mem_clusters_of_isCluster hwρ hsubs hnon
      intro i hi i' hi' k hk j hj
      refine lt_of_le_of_lt ?_ (hunρ k hk j hj)
      show gen ρ i i' ≤ _
      rw [hgρ i (hsubs hi) i' (hsubs hi')]
      unfold lineageRing
      rw [ring_constRate]
      have := le_birth_of_mem (gen tree) t hi hi'
      have := mul_pos hθ (hE C')
      linarith
    obtain ⟨w, hw', hwC⟩ := exists_vert_of_mem_clusters none ρ hcl
    refine ⟨w, hw', hwC, fun p hpe => ?_⟩
    obtain ⟨-, -, -, hcase⟩ := verts_spec none ρ hwρ w hw'
    rcases hcase with hroot | ⟨-, p', hpe', -, hun'⟩
    · rw [hroot] at hpe
      cases hpe
    · rw [hpe] at hpe'
      cases hpe'
      rw [← hring w hw', hwC]
      exact (hun' _).1 (hwC ▸ hunρ)
  -- the first alarm of the library is the choice of the program
  set C := v.1.toFinset with hCdef
  set x := max t v.2.1 + θ * E v.1.toFinset with hxdef
  have hCok : LineageOk (constRate θ hθ) U (gen tree) t E C := hok v hv hp
  have halarm : attachAlarm (constRate θ hθ) U (gen tree) t E = (x, C) := by
    unfold attachAlarm
    rw [firstAlarm_eq_of_unique _ _ _ _ (fun h => by simpa using h.2.1)
      (Finset.mem_toList.2 (Finset.mem_univ C)) hCok, hring v hv]
    intro C' _ hC' hCC'
    obtain ⟨w, hw', hwC, hpw⟩ := hko C' hC'
    rw [hring v hv, ← hwC, hring w hw']
    refine lt_of_le_of_ne (hmin w hw' hpw) fun heq => hCC' ?_
    refine (hties C C' hCok hC' ?_).symm
    rw [hring v hv, ← hwC, hring w hw']
    exact heq
  -- the output
  have hpos : 0 < θ * E v.1.toFinset := mul_pos hθ (hE _)
  have hvh : v.2.1 < x := by
    have := le_max_right t v.2.1
    linarith
  have hsh : height sub < x := by
    have := le_max_left t v.2.1
    have := le_max_right t₀ (height sub)
    linarith
  obtain ⟨-, h2, -, -, h5, h6, h7⟩ := insertAt_spec sub hws x hsh ρ none hwρ hd v hv hvh hp
  have hany : ¬ (tips ρ).any (fun i => decide (i ∈ B)) = true := by
    rw [any_iff, hρt]
    rintro ⟨i, hi, hiB⟩
    exact (Finset.mem_sdiff.1 hi).2 hiB
  refine ⟨insertAt v.1 x sub ρ, ?_, ?_⟩
  · rw [heatBathMove, hpr]
    simp only
    rw [if_neg hany, hatt]
  set out := insertAt v.1 x sub ρ with hout
  obtain ⟨hCU, ⟨c₀, hc₀⟩, hCun⟩ := hCok
  rw [hring v hv] at hCun
  obtain ⟨-, hle, -, -⟩ := verts_spec none ρ hwρ v hv
  have hmemρ : ∀ a, a ∉ B → a ∈ tipSet ρ := fun a ha => by
    rw [hρt]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha⟩
  have key : ∀ a ∈ B, ∀ b, b ∉ B → gen out a b = C.fold max x fun r => gen tree r b := by
    intro a ha b hb
    have ha' : a ∈ tipSet sub := hst ▸ ha
    have hb' := hmemρ b hb
    obtain ⟨k1, k2⟩ := h7 a ha' b hb'
    have hCρ : ∀ r ∈ C, r ∈ tipSet ρ := fun r hr => hρt ▸ hCU hr
    by_cases hbC : b ∈ C
    · rw [k1 hbC]
      apply le_antisymm
      · exact (Finset.le_fold_max _).2 (Or.inl le_rfl)
      · rw [Finset.fold_max_le]
        refine ⟨le_rfl, fun r hr => ?_⟩
        rw [← hgρ r (hCρ r hr) b hb']
        exact (hle r hr b hbC).trans hvh.le
    · have hval : ∀ r ∈ C, gen tree r b = gen out a b := fun r hr => by
        rw [k2 hbC r hr, hgρ r (hCρ r hr) b hb']
      apply le_antisymm
      · exact (Finset.le_fold_max _).2 (Or.inr ⟨c₀, hc₀, (hval c₀ hc₀).ge⟩)
      · rw [Finset.fold_max_le]
        refine ⟨?_, fun r hr => (hval r hr).le⟩
        rw [← hval c₀ hc₀]
        exact (hCun c₀ hc₀ b (Finset.mem_sdiff.2 ⟨hρt ▸ hb', hbC⟩)).le
  unfold reattach
  rw [halarm]
  funext a b
  unfold graft
  by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
  · rw [if_neg (fun h => h.2 hb), if_neg (fun h => h.1 ha)]
    rw [h6 a (hst ▸ ha) b (hst ▸ hb), hgs a ha b hb]
  · rw [if_pos ⟨ha, hb⟩]
    exact key a ha b hb
  · rw [if_neg (fun h => ha h.1), if_pos ⟨ha, hb⟩]
    rw [show gen out a b = gen out b a from OrientedTimeTree.toGen_symm _ a b]
    exact key b hb a ha
  · rw [if_neg (fun h => ha h.1), if_neg (fun h => hb h.2)]
    rw [h5 a (hmemρ a ha) b (hmemρ b hb), hgρ a (hmemρ a ha) b (hmemρ b hb)]

end Reattach

end HTree

end PhyloLean
