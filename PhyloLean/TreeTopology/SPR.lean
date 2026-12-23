import PhyloLean.Cites
import PhyloLean.TreeTopology.NNI

/-!
# Subtree prune and regraft on rooted topologies

A subtree prune and regraft (SPR) cuts a subtree `P` off a rooted tree, its sibling taking the
place of their parent, and grafts `P` back beside any subtree of what is left, the whole of it
included (above the root). Every rooted NNI is an SPR: the rotation `((A, B), C) ↦ (A, (B, C))`
prunes `A` and grafts it above the root. So the SPR graph on the rooted topologies with given tips
is connected too.

| Object | Meaning |
|---|---|
| `Shape.Prune P s r` | `r` is `s` with the subtree `P` cut off |
| `Shape.Graft P r t` | `t` is `r` with `P` grafted beside one of its subtrees |
| `Shape.SPR s t` | a prune followed by a graft of the pruned subtree |
| `SPR T T'` | `T'` is one SPR from `T` |

| Theorem | Statement |
|---|---|
| `Shape.tips_eq_of_spr`, `Shape.wellFormed_of_spr` | an SPR keeps the tips and well-formedness |
| `spr_symm` | an SPR can be undone by an SPR |
| `spr_of_nni` | every rooted NNI is an SPR |
| `spr_connected` | **any two rooted topologies on the same tips are joined by SPRs** |
-/

open Finset

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [DecidableEq ι]

namespace Shape

/-- `r` is `s` with the subtree `P` cut off, the sibling of `P` taking the place of their
parent. -/
inductive Prune (P : Shape ι) : Shape ι → Shape ι → Prop
  | here_left (R : Shape ι) : Prune P (node P R) R
  | here_right (R : Shape ι) : Prune P (node R P) R
  | left {l l' : Shape ι} (r : Shape ι) : Prune P l l' → Prune P (node l r) (node l' r)
  | right (l : Shape ι) {r r' : Shape ι} : Prune P r r' → Prune P (node l r) (node l r')

/-- `t` is `r` with `P` grafted beside one of its subtrees. -/
inductive Graft (P : Shape ι) : Shape ι → Shape ι → Prop
  | here (R : Shape ι) : Graft P R (node R P)
  | left {l l' : Shape ι} (r : Shape ι) : Graft P l l' → Graft P (node l r) (node l' r)
  | right (l : Shape ι) {r r' : Shape ι} : Graft P r r' → Graft P (node l r) (node l r')

/-- One subtree prune and regraft. -/
def SPR (s t : Shape ι) : Prop := ∃ P r, Prune P s r ∧ Graft P r t

theorem tips_of_prune {P s r : Shape ι} (h : Prune P s r) : tips s = tips P ∪ tips r := by
  induction h with
  | here_left R => rfl
  | here_right R => exact union_comm _ _
  | left r _ ih => simp only [tips, ih, union_assoc]
  | right l _ ih => simp only [tips, ih, union_left_comm]

theorem wellFormed_of_prune {P s r : Shape ι} (h : Prune P s r) (hs : WellFormed s) :
    WellFormed P ∧ WellFormed r ∧ Disjoint (tips P) (tips r) := by
  induction h with
  | here_left R => exact ⟨hs.2.1, hs.2.2, hs.1⟩
  | here_right R => exact ⟨hs.2.2, hs.2.1, hs.1.symm⟩
  | left r h ih =>
    obtain ⟨hd, hl, hr⟩ := hs
    obtain ⟨hP, hl', hPl'⟩ := ih hl
    rw [tips_of_prune h, disjoint_union_left] at hd
    exact ⟨hP, ⟨hd.2, hl', hr⟩, disjoint_union_right.2 ⟨hPl', hd.1⟩⟩
  | right l h ih =>
    obtain ⟨hd, hl, hr⟩ := hs
    obtain ⟨hP, hr', hPr'⟩ := ih hr
    rw [tips_of_prune h, disjoint_union_right] at hd
    exact ⟨hP, ⟨hd.2, hl, hr'⟩, disjoint_union_right.2 ⟨hd.1.symm, hPr'⟩⟩

theorem tips_of_graft {P r t : Shape ι} (h : Graft P r t) : tips t = tips r ∪ tips P := by
  induction h with
  | here R => rfl
  | left r _ ih => simp only [tips, ih, union_right_comm]
  | right l _ ih => simp only [tips, ih, union_assoc]

theorem wellFormed_of_graft {P r t : Shape ι} (h : Graft P r t) (hP : WellFormed P)
    (hr : WellFormed r) (hd : Disjoint (tips r) (tips P)) : WellFormed t := by
  induction h with
  | here R => exact ⟨hd, hr, hP⟩
  | left r h ih =>
    obtain ⟨hlr, hl, hr⟩ := hr
    rw [tips, disjoint_union_left] at hd
    refine ⟨?_, ih hl hd.1, hr⟩
    rw [tips_of_graft h, disjoint_union_left]
    exact ⟨hlr, hd.2.symm⟩
  | right l h ih =>
    obtain ⟨hlr, hl, hr⟩ := hr
    rw [tips, disjoint_union_left] at hd
    refine ⟨?_, hl, ih hr hd.2⟩
    rw [tips_of_graft h, disjoint_union_right]
    exact ⟨hlr, hd.1⟩

/-- An SPR keeps the tips. -/
theorem tips_eq_of_spr {s t : Shape ι} (h : SPR s t) : tips s = tips t := by
  obtain ⟨P, r, hp, hg⟩ := h
  rw [tips_of_prune hp, tips_of_graft hg, union_comm]

/-- An SPR keeps well-formedness. -/
theorem wellFormed_of_spr {s t : Shape ι} (h : SPR s t) (hs : WellFormed s) : WellFormed t := by
  obtain ⟨P, r, hp, hg⟩ := h
  obtain ⟨hP, hr, hd⟩ := wellFormed_of_prune hp hs
  exact wellFormed_of_graft hg hP hr hd.symm

/-- A graft is undone by a prune. -/
theorem prune_of_graft {P r t : Shape ι} (h : Graft P r t) : Prune P t r := by
  induction h with
  | here R => exact .here_right R
  | left r _ ih => exact .left r ih
  | right l _ ih => exact .right l ih

/-- A prune is undone by a graft, up to a swap of children. -/
theorem exists_graft_of_prune {P s r : Shape ι} (h : Prune P s r) :
    ∃ t, Graft P r t ∧ tips t = tips s ∧ clusters t = clusters s := by
  induction h with
  | here_left R =>
    exact ⟨node R P, .here R, by simp only [tips, union_comm],
      by simp only [clusters, union_comm]⟩
  | here_right R => exact ⟨node R P, .here R, rfl, rfl⟩
  | left r _ ih =>
    obtain ⟨t, hg, ht, hc⟩ := ih
    exact ⟨node t r, .left r hg, by simp only [tips, ht], by simp only [clusters, ht, hc]⟩
  | right l _ ih =>
    obtain ⟨t, hg, ht, hc⟩ := ih
    exact ⟨node l t, .right l hg, by simp only [tips, ht], by simp only [clusters, ht, hc]⟩

/-- An SPR is undone by an SPR, up to swaps of children. -/
theorem exists_spr_symm {s t : Shape ι} (h : SPR s t) :
    ∃ u, SPR t u ∧ clusters u = clusters s := by
  obtain ⟨P, r, hp, hg⟩ := h
  obtain ⟨u, hu, -, hc⟩ := exists_graft_of_prune hp
  exact ⟨u, ⟨P, r, prune_of_graft hg, hu⟩, hc⟩

/-- A rotation is an SPR, up to a swap of children: prune `A` and graft it above the root. -/
theorem exists_spr_of_rot {s s' : Shape ι} (h : RotStep s s') :
    ∃ t, SPR s t ∧ tips t = tips s' ∧ clusters t = clusters s' := by
  induction h with
  | rotate A B C =>
    refine ⟨node (node B C) A, ⟨A, node B C, .left C (.here_left B), .here _⟩, ?_, ?_⟩
    · simp only [tips, union_comm]
    · simp only [clusters, tips, union_comm]
  | left r _ ih =>
    obtain ⟨t, ⟨P, r₀, hp, hg⟩, ht, hc⟩ := ih
    exact ⟨node t r, ⟨P, node r₀ r, .left r hp, .left r hg⟩, by simp only [tips, ht],
      by simp only [clusters, ht, hc]⟩
  | right l _ ih =>
    obtain ⟨t, ⟨P, r₀, hp, hg⟩, ht, hc⟩ := ih
    exact ⟨node l t, ⟨P, node l r₀, .right l hp, .right l hg⟩, by simp only [tips, ht],
      by simp only [clusters, ht, hc]⟩

end Shape

/-! ### SPR on topologies -/

open TreeTopology

/-- `T'` is one SPR from `T`. -/
def SPR (T T' : TreeTopology ι) : Prop :=
  ∃ (s : Shape ι) (hs : s.WellFormed) (s' : Shape ι) (hs' : s'.WellFormed),
    T = ofShape s hs ∧ T' = ofShape s' hs' ∧ Shape.SPR s s'

/-- An SPR keeps the tips. -/
theorem tips_eq_of_spr {T T' : TreeTopology ι} (h : SPR T T') : T.tips = T'.tips := by
  obtain ⟨s, hs, s', hs', rfl, rfl, h⟩ := h
  rw [tips_ofShape, tips_ofShape, Shape.tips_eq_of_spr h]

/-- **SPR is symmetric**: the pruned subtree can be put back where it was. -/
theorem spr_symm {T T' : TreeTopology ι} (h : SPR T T') : SPR T' T := by
  obtain ⟨s, hs, t, ht, rfl, rfl, h⟩ := h
  obtain ⟨u, hu, hc⟩ := Shape.exists_spr_symm h
  exact ⟨t, ht, u, Shape.wellFormed_of_spr hu ht, rfl, TreeTopology.ext hc.symm, hu⟩

/-- **Every rooted NNI is an SPR.** -/
theorem spr_of_nni {T T' : TreeTopology ι} (h : NNI T T') : SPR T T' := by
  obtain ⟨s, hs, s', hs', rfl, rfl, h⟩ := h
  obtain ⟨t, ht, -, hc⟩ := Shape.exists_spr_of_rot h
  have hwt := Shape.wellFormed_of_spr ht hs
  refine ⟨s, hs, t, hwt, rfl, TreeTopology.ext hc.symm, ht⟩

/-- **The SPR graph is connected**: any two rooted topologies on the same tips are joined by
SPRs. -/
@[cites allen2001 bordewich2005
  "SPR moves and the distances they induce"
  with PhyloLean.SPR]
theorem spr_connected {T T' : TreeTopology ι} (h : T.tips = T'.tips) :
    Relation.EqvGen SPR T T' := by
  have hn := nni_connected h
  clear h
  induction hn with
  | rel _ _ h => exact .rel _ _ (spr_of_nni h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end PhyloLean
