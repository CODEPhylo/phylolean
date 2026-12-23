import PhyloLean.Cites
import PhyloLean.Exec.Correct
import PhyloLean.TreeTopology.SPR

/-!
# The coalescent subtree prune and regraft is a subtree prune and regraft

The heat-bath move of `CoalescentSPR` cuts the subtree with tips `B` off a time-tree and joins it
again to a lineage of the rest, at a new height. Forgetting the heights, this is a subtree prune
and regraft of the topology: **the topology after `reattach` is one SPR from the topology before**.

The statement goes through the program of `Exec/HeatBath.lean`, which over the real numbers is
`reattach` (`HTree.toGen_heatBathMove`): its `prune` is a `Shape.Prune` of the shapes, and its
`insertAt` is a `Shape.Graft`.

| Object | Meaning |
|---|---|
| `HTree.shape t` | the shape of a tree as data |

| Theorem | Statement |
|---|---|
| `HTree.prune_shape` | the program's prune is a prune of the shapes |
| `HTree.graft_insertAt` | inserting a subtree above a vertex is a graft of the shapes |
| `HTree.spr_heatBathMove` | the shape after the move is one SPR from the shape before |
| `HTree.spr_topology_reattach` | **the time-tree whose matrix is `reattach` of the matrix of `t` has a topology one SPR from that of `t`** |
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

namespace HTree

variable {ι : Type} [DecidableEq ι]

/-- The shape of a tree as data: its heights forgotten. -/
def shape (t : HTree ℝ ι) : Shape ι := (toOriented t).shape

theorem shape_leaf (i : ι) (s : ℝ) : shape (leaf i s) = .leaf i := rfl

theorem shape_node (h : ℝ) (l r : HTree ℝ ι) : shape (node h l r) = .node (shape l) (shape r) :=
  rfl

theorem wellFormed_shape {t : HTree ℝ ι} (hw : WF t) : (shape t).WellFormed :=
  OrientedTimeTree.wellFormed_shape hw

/-- **The program's prune is a prune of the shapes.** -/
theorem prune_shape {inB : ι → Bool} :
    ∀ {t ρ sub : HTree ℝ ι}, prune inB t = some (ρ, sub) →
      Shape.Prune (shape sub) (shape t) (shape ρ)
  | leaf _ _, _, _, h => by simp [prune] at h
  | node hh l r, ρ, sub, h => by
    unfold prune at h
    split_ifs at h with h1 h2 h3
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .here_left _
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .here_right _
    · obtain ⟨⟨ρ', sub'⟩, hp, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [shape_node, shape_node]
      exact .left _ (prune_shape hp)
    · obtain ⟨⟨ρ', sub'⟩, hp, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [shape_node, shape_node]
      exact .right _ (prune_shape hp)

/-- **Inserting a subtree above a vertex of a well-formed tree is a graft of the shapes.** -/
theorem graft_insertAt (sub : HTree ℝ ι) (h' : ℝ) :
    ∀ (ρ : HTree ℝ ι) (q : Option ℝ), WF ρ → ∀ v ∈ verts q ρ,
      Shape.Graft (shape sub) (shape ρ) (shape (insertAt v.1 h' sub ρ))
  | leaf i s, q, _, v, hv => by
    rw [mem_verts_leaf.1 hv]
    simp only [insertAt]
    exact .here _
  | node hh l r, q, hw, v, hv => by
    obtain ⟨hd, -, -, hl, hr⟩ := hw
    rcases mem_verts_node.1 hv with rfl | hv' | hv'
    · simp only [insertAt, shape_node]
      exact .here _
    · have hsub : v.1.toFinset ⊆ tipSet l :=
        OrientedTimeTree.subset_tips_of_mem_clusters (verts_spec _ l hl v hv').1
      have hnot : ∀ i ∈ tipSet r, i ∉ v.1 := fun i hi hiv =>
        Finset.disjoint_left.1 hd (hsub (List.mem_toFinset.2 hiv)) hi
      have hne : tips (node hh l r) ≠ v.1 := by
        intro he
        obtain ⟨i, hi⟩ := tipSet_nonempty r
        exact hnot i hi (he ▸ by simp [HTree.tips, mem_tipSet.1 hi])
      simp only [insertAt, if_neg hne, insertAt_of_not_mem h' sub r hnot, shape_node]
      exact .left _ (graft_insertAt sub h' l _ hl v hv')
    · have hsub : v.1.toFinset ⊆ tipSet r :=
        OrientedTimeTree.subset_tips_of_mem_clusters (verts_spec _ r hr v hv').1
      have hnot : ∀ i ∈ tipSet l, i ∉ v.1 := fun i hi hiv =>
        Finset.disjoint_left.1 hd hi (hsub (List.mem_toFinset.2 hiv))
      have hne : tips (node hh l r) ≠ v.1 := by
        intro he
        obtain ⟨i, hi⟩ := tipSet_nonempty l
        exact hnot i hi (he ▸ by simp [HTree.tips, mem_tipSet.1 hi])
      simp only [insertAt, if_neg hne, insertAt_of_not_mem h' sub l hnot, shape_node]
      exact .right _ (graft_insertAt sub h' r _ hr v hv')

/-- **The heat-bath move is a subtree prune and regraft of the shapes.** For a well-formed tree
and a cluster `B` other than the whole tree, the shape of the output is one SPR from the shape of
the input. -/
theorem spr_heatBathMove {θ t₀ : ℝ} {clock : List ι → ℝ} {tree out : HTree ℝ ι} (hw : WF tree)
    {B : Finset ι} (hB : B ∈ (toOriented tree).clusters) (hne : B ≠ tipSet tree)
    (h : heatBathMove θ t₀ (fun i => decide (i ∈ B)) clock tree = some out) :
    Shape.SPR (shape tree) (shape out) := by
  obtain ⟨ρ, sub, hpr, hwρ, -⟩ := prune_spec hw hB hne
  unfold heatBathMove at h
  rw [hpr] at h
  simp only at h
  split_ifs at h
  obtain ⟨v, hv, hatt, -, -⟩ := attach_detail θ (max t₀ (height sub)) clock ρ sub
  rw [hatt, Option.some.injEq] at h
  subst h
  exact ⟨shape sub, shape ρ, prune_shape hpr, graft_insertAt sub _ ρ none hwρ v hv⟩

theorem topology_mk_eq (t : HTree ℝ ι) (hw : WF t) :
    (TimeTree.mk (toOriented t) hw).topology = TreeTopology.ofShape (shape t) (wellFormed_shape hw) :=
  TreeTopology.ext (OrientedTimeTree.clusters_shape _).symm

variable [Fintype ι]

/-- **The coalescent SPR moves the topology by one SPR.** For a time-tree on all the tips (as data,
`tree`), a cluster `B` other than the whole tree, a constant population size `θ`, positive clocks
and no ties between the lineages that could be joined, there is a time-tree whose matrix of heights
is `reattach` of the matrix of `tree`, and its topology is one SPR from the topology of `tree`. -/
@[cites beerli1999 kuhner1995
  "the conditional coalescent rearrangement: prune a subtree and reattach it to the rest of the \
  genealogy by the coalescent"
  "accepting its proposals by the likelihood ratio alone relies on the move being reversible \
  with respect to the coalescent; that heat-bath invariance and reversibility (`CoalescentSPR`) \
  are used there without a general statement, and are stated and proved here for dated tips and \
  any population size history. Its precursor, Kuhner, Yamato and Felsenstein 1995, redraws by a \
  conditional coalescent only a local neighbourhood (a node, its parent and their three \
  children, kept within the parent's ancestor), not a pruned subtree reattached anywhere"
  with PhyloLean.reattach]
theorem spr_topology_reattach {θ : ℝ} (t₀ : ℝ) (hθ : 0 < θ) (E : Finset ι → ℝ)
    (hE : ∀ C, 0 < E C) {tree : HTree ℝ ι} (hw : WF tree) (huniv : tipSet tree = Finset.univ)
    {B : Finset ι} (hB : B ∈ (toOriented tree).clusters) (hne : B ≠ Finset.univ)
    (hties : ∀ C C',
      LineageOk (constRate θ hθ) (Finset.univ \ B) (gen tree) (birth (gen tree) B t₀) E C →
      LineageOk (constRate θ hθ) (Finset.univ \ B) (gen tree) (birth (gen tree) B t₀) E C' →
      lineageRing (constRate θ hθ) (gen tree) (birth (gen tree) B t₀) E C =
        lineageRing (constRate θ hθ) (gen tree) (birth (gen tree) B t₀) E C' → C = C') :
    ∃ (t' : TimeTree ι), t'.tips = Finset.univ ∧
      t'.toGen = reattach (constRate θ hθ) Finset.univ B (gen tree) (birth (gen tree) B t₀) E ∧
      SPR (TimeTree.mk (toOriented tree) hw).topology t'.topology := by
  obtain ⟨out, hout, hgen⟩ := toGen_heatBathMove t₀ hθ E hE hw huniv hB hne hties
  obtain ⟨-, -, out', -, hout', hwo, htips, -⟩ := heatBathMove_spec t₀ hθ
    (clock := fun L => E L.toFinset) (fun L => hE _) hw hB (huniv ▸ hne)
  rw [hout] at hout'
  obtain rfl := Option.some.inj hout'
  refine ⟨TimeTree.mk (toOriented out) hwo, by rw [TimeTree.tips_mk]; exact htips.trans huniv,
    hgen, ?_⟩
  rw [topology_mk_eq, topology_mk_eq]
  exact ⟨_, _, _, _, rfl, rfl, spr_heatBathMove hw hB (huniv ▸ hne) hout⟩

end HTree

end PhyloLean
