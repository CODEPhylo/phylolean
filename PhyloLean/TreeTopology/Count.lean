import PhyloLean.Cites
import PhyloLean.TreeTopology.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# There are `(2n - 3)!!` rooted topologies on `n` tips

A new tip `x` can be grafted onto a rooted topology on the tips `S` beside any of its `2n - 1`
clusters `C`, the whole tree included: `x` and `C` become siblings. On clusters this adds `x` to
every cluster strictly above `C`, and adds `{x}` and `C ∪ {x}` (`insClusters`). Every topology on
`S ∪ {x}` arises in exactly one way, from the topology on `S` obtained by removing `x` and the
cluster that was the sibling of `x`. So the topologies on `n + 1` tips number `2n - 1` times those
on `n` tips, and there are `1 · 3 · 5 ⋯ (2n - 3) = (2n - 3)!!` rooted topologies on `n` tips.

| Object | Meaning |
|---|---|
| `insClusters x C F` | the clusters after grafting `x` beside the cluster `C` |
| `insTop x T C` | the topology `T` with `x` grafted beside its cluster `C` |
| `topologiesOn S` | the rooted topologies with the tips `S` |

| Theorem | Statement |
|---|---|
| `Shape.exists_insert`, `Shape.exists_remove` | grafting gives a shape; every shape arises by grafting its tip `x` |
| `insClusters_injective` | the topology on `S` and the cluster `C` are recovered from the graftTip |
| `card_topologiesOn_insert` | the topologies on `n + 1` tips number `2n - 1` times those on `n` tips |
| `card_topologiesOn` | **there are `(2n - 3)!!` rooted topologies on `n` labelled tips** |
-/

open Finset Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [DecidableEq ι]

/-! ### Grafting a tip on cluster sets -/

/-- What grafting `x` beside `C` does to a cluster `B`: adds `x` when `B` is strictly above `C`. -/
def graftTip (x : ι) (C B : Finset ι) : Finset ι := if C ⊂ B then insert x B else B

/-- The clusters after grafting `x` beside the cluster `C`. -/
def insClusters (x : ι) (C : Finset ι) (F : Finset (Finset ι)) : Finset (Finset ι) :=
  F.image (graftTip x C) ∪ {insert x C, {x}}

theorem mem_insClusters {x : ι} {C D : Finset ι} {F : Finset (Finset ι)} :
    D ∈ insClusters x C F ↔ (∃ B ∈ F, graftTip x C B = D) ∨ D = insert x C ∨ D = {x} := by
  simp only [insClusters, mem_union, mem_image, mem_insert, mem_singleton]

theorem graft_self (x : ι) (C : Finset ι) : graftTip x C C = C := by simp [graftTip]

theorem graftTip_of_ssubset {x : ι} {C B : Finset ι} (h : C ⊂ B) : graftTip x C B = insert x B := by
  simp only [graftTip, h, ↓reduceIte]

theorem graftTip_of_not {x : ι} {C B : Finset ι} (h : ¬ C ⊂ B) : graftTip x C B = B := by
  simp only [graftTip, h, ↓reduceIte]

theorem image_graft_of {x : ι} {C : Finset ι} {F : Finset (Finset ι)} (h : ∀ B ∈ F, ¬ C ⊂ B) :
    F.image (graftTip x C) = F := by
  ext D
  simp only [mem_image]
  constructor
  · rintro ⟨B, hB, rfl⟩
    rwa [graftTip_of_not (h B hB)]
  · intro hD
    exact ⟨D, hD, graftTip_of_not (h D hD)⟩

namespace Shape

theorem nonempty_of_mem_clusters {s : Shape ι} {B : Finset ι} (hB : B ∈ clusters s) :
    B.Nonempty :=
  OrientedTimeTree.nonempty_of_mem_clusters (by rwa [clusters_toTimeTree])

theorem tips_nonempty (s : Shape ι) : (tips s).Nonempty :=
  nonempty_of_mem_clusters (tips_mem_clusters s)

/-- A well-formed shape with a single tip has that tip as its only cluster. -/
theorem clusters_of_tips_singleton {s : Shape ι} (hs : WellFormed s) {x : ι}
    (h : tips s = {x}) : clusters s = {{x}} := by
  have hc : (clusters s).card = 1 := by
    rw [card_clusters hs, ← card_tips hs, h, card_singleton]
  obtain ⟨B, hB⟩ := card_eq_one.1 hc
  have := tips_mem_clusters s
  rw [hB, mem_singleton] at this
  rw [hB, ← this, h]

/-- Grafting `x` beside the whole tree. -/
theorem insClusters_tips {s : Shape ι} (x : ι) :
    insClusters x (tips s) (clusters s) = clusters (node s (leaf x)) := by
  rw [insClusters, image_graft_of fun B hB h => not_subset_of_ssubset h
    (subset_tips_of_mem_clusters hB)]
  ext D
  simp only [clusters, tips, mem_union, mem_insert, mem_singleton, union_singleton]
  tauto

/-- Grafting `x` inside the left subtree. -/
theorem insClusters_node_left {l r : Shape ι} (hd : Disjoint (tips l) (tips r)) {x : ι}
    {C : Finset ι} (hC : C ∈ clusters l) :
    insert (insert x (tips l) ∪ tips r) (insClusters x C (clusters l) ∪ clusters r)
      = insClusters x C (clusters (node l r)) := by
  have hCl := subset_tips_of_mem_clusters hC
  have hCne := nonempty_of_mem_clusters hC
  have hr : ∀ B ∈ clusters r, ¬ C ⊂ B := fun B hB h => by
    obtain ⟨y, hy⟩ := hCne
    exact disjoint_left.1 hd (hCl hy) (subset_tips_of_mem_clusters hB (h.1 hy))
  have hroot : C ⊂ tips l ∪ tips r := by
    refine ⟨hCl.trans subset_union_left, fun h => ?_⟩
    obtain ⟨y, hy⟩ := tips_nonempty r
    exact disjoint_left.1 hd (hCl (h (mem_union_right _ hy))) hy
  rw [insClusters, insClusters, clusters, image_insert, image_union, image_graft_of hr,
    graftTip_of_ssubset hroot, insert_union]
  ext D
  simp only [mem_insert, mem_union, mem_singleton]
  tauto

/-- Grafting `x` inside the right subtree. -/
theorem insClusters_node_right {l r : Shape ι} (hd : Disjoint (tips l) (tips r)) {x : ι}
    {C : Finset ι} (hC : C ∈ clusters r) :
    insert (tips l ∪ insert x (tips r)) (clusters l ∪ insClusters x C (clusters r))
      = insClusters x C (clusters (node l r)) := by
  have hCr := subset_tips_of_mem_clusters hC
  have hCne := nonempty_of_mem_clusters hC
  have hl : ∀ B ∈ clusters l, ¬ C ⊂ B := fun B hB h => by
    obtain ⟨y, hy⟩ := hCne
    exact disjoint_left.1 hd (subset_tips_of_mem_clusters hB (h.1 hy)) (hCr hy)
  have hroot : C ⊂ tips l ∪ tips r := by
    refine ⟨hCr.trans subset_union_right, fun h => ?_⟩
    obtain ⟨y, hy⟩ := tips_nonempty l
    exact disjoint_left.1 hd hy (hCr (h (mem_union_left _ hy)))
  rw [insClusters, insClusters, clusters, image_insert, image_union, image_graft_of hl,
    graftTip_of_ssubset hroot, union_insert]
  ext D
  simp only [mem_insert, mem_union, mem_singleton]
  tauto

/-- **Grafting gives a shape**: `x` grafted beside a cluster of a well-formed shape without `x`. -/
theorem exists_insert {x : ι} : ∀ {s : Shape ι} {C : Finset ι}, WellFormed s → C ∈ clusters s →
    x ∉ tips s → ∃ s' : Shape ι, WellFormed s' ∧ tips s' = insert x (tips s) ∧
      clusters s' = insClusters x C (clusters s)
  | s, C, hs, hC, hx => by
    by_cases hCt : C = tips s
    · subst hCt
      refine ⟨node s (leaf x), ⟨disjoint_singleton_right.2 hx, hs, trivial⟩, ?_,
        (insClusters_tips x).symm⟩
      simp [tips, union_comm]
    cases s with
    | leaf i =>
      exact absurd (by simpa [clusters, tips] using hC) hCt
    | node l r =>
      obtain ⟨hd, hl, hr⟩ := hs
      simp only [tips, mem_union, not_or] at hx
      rw [clusters, mem_insert, mem_union] at hC
      rcases hC with h | hC | hC
      · exact absurd h hCt
      · obtain ⟨l', hl', htl, hcl⟩ := exists_insert hl hC hx.1
        refine ⟨node l' r, ⟨?_, hl', hr⟩, ?_, ?_⟩
        · rw [htl, disjoint_insert_left]; exact ⟨hx.2, hd⟩
        · simp only [tips, htl, insert_union]
        · rw [← insClusters_node_left hd hC, clusters, htl, hcl]
      · obtain ⟨r', hr', htr, hcr⟩ := exists_insert hr hC hx.2
        refine ⟨node l r', ⟨?_, hl, hr'⟩, ?_, ?_⟩
        · rw [htr, disjoint_insert_right]; exact ⟨hx.1, hd⟩
        · simp only [tips, htr, union_insert]
        · rw [← insClusters_node_right hd hC, clusters, htr, hcr]

/-- **Every shape arises by grafting**: a well-formed shape with the tip `x` and another tip is a
shape without `x` with `x` grafted beside one of its clusters. -/
theorem exists_remove {x : ι} : ∀ {s : Shape ι}, WellFormed s → x ∈ tips s → tips s ≠ {x} →
    ∃ (s' : Shape ι) (C : Finset ι), WellFormed s' ∧ C ∈ clusters s' ∧ x ∉ tips s' ∧
      tips s' = (tips s).erase x ∧ clusters s = insClusters x C (clusters s')
  | leaf i, _, hx, hne => absurd (by simp [tips] at hx; simp [tips, hx]) hne
  | node l r, ⟨hd, hl, hr⟩, hx, _ => by
    simp only [tips, mem_union] at hx
    rcases hx with hx | hx
    · have hxr : x ∉ tips r := disjoint_left.1 hd hx
      by_cases hlx : tips l = {x}
      · refine ⟨r, tips r, hr, tips_mem_clusters r, hxr, ?_, ?_⟩
        · simp [tips, hlx, erase_insert hxr]
        · rw [insClusters_tips, clusters, clusters, clusters, clusters_of_tips_singleton hl hlx,
            hlx, tips, union_comm {x} (tips r), union_comm {{x}} (clusters r)]
      · obtain ⟨l', C, hl', hC, hxl', htl, hcl⟩ := exists_remove hl hx hlx
        refine ⟨node l' r, C, ⟨?_, hl', hr⟩, ?_, ?_, ?_, ?_⟩
        · rw [htl]; exact disjoint_of_subset_left (erase_subset _ _) hd
        · rw [clusters]; exact mem_insert_of_mem (mem_union_left _ hC)
        · simp [tips, hxl', hxr]
        · simp only [tips, htl, erase_union_distrib, erase_eq_of_notMem hxr]
        · have hl0 : tips l = insert x (tips l') := by rw [htl, insert_erase hx]
          have hd' : Disjoint (tips l') (tips r) := by
            rw [htl]; exact disjoint_of_subset_left (erase_subset _ _) hd
          rw [← insClusters_node_left hd' hC, ← hcl, ← hl0, clusters]
    · have hxl : x ∉ tips l := fun h => disjoint_left.1 hd h hx
      by_cases hrx : tips r = {x}
      · refine ⟨l, tips l, hl, tips_mem_clusters l, hxl, ?_, ?_⟩
        · simp [tips, hrx, erase_eq_of_notMem hxl]
        · rw [insClusters_tips, clusters, clusters, clusters, clusters_of_tips_singleton hr hrx,
            hrx, tips]
      · obtain ⟨r', C, hr', hC, hxr', htr, hcr⟩ := exists_remove hr hx hrx
        refine ⟨node l r', C, ⟨?_, hl, hr'⟩, ?_, ?_, ?_, ?_⟩
        · rw [htr]; exact disjoint_of_subset_right (erase_subset _ _) hd
        · rw [clusters]; exact mem_insert_of_mem (mem_union_right _ hC)
        · simp [tips, hxr', hxl]
        · simp only [tips, htr, erase_union_distrib, erase_eq_of_notMem hxl]
        · have hr0 : tips r = insert x (tips r') := by rw [htr, insert_erase hx]
          have hd' : Disjoint (tips l) (tips r') := by
            rw [htr]; exact disjoint_of_subset_right (erase_subset _ _) hd
          rw [← insClusters_node_right hd' hC, ← hcr, ← hr0, clusters]

end Shape

/-! ### The graftTip determines the topology and the cluster -/

section Recover

variable {x : ι} {C : Finset ι} {F : Finset (Finset ι)}

/-- Removing `x` from the clusters of a graftTip gives back the clusters before it. -/
theorem image_erase_insClusters (hF : ∀ B ∈ F, B.Nonempty ∧ x ∉ B) (hC : C ∈ F) :
    ((insClusters x C F).erase {x}).image (·.erase x) = F := by
  have hxC := (hF C hC).2
  ext B
  simp only [mem_image, mem_erase, mem_insClusters]
  constructor
  · rintro ⟨D, ⟨hne, ⟨B', hB', rfl⟩ | rfl | rfl⟩, rfl⟩
    · unfold graftTip
      split_ifs
      · rwa [erase_insert (hF B' hB').2]
      · rwa [erase_eq_of_notMem (hF B' hB').2]
    · rwa [erase_insert hxC]
    · exact absurd rfl hne
  · intro hB
    obtain ⟨hBne, hxB⟩ := hF B hB
    refine ⟨graftTip x C B, ⟨?_, Or.inl ⟨B, hB, rfl⟩⟩, ?_⟩
    · unfold graftTip
      split_ifs
      · intro h
        obtain ⟨y, hy⟩ := hBne
        have : y ∈ ({x} : Finset ι) := h ▸ mem_insert_of_mem hy
        rw [mem_singleton] at this
        exact hxB (this ▸ hy)
      · rintro rfl
        exact hxB (mem_singleton_self x)
    · unfold graftTip
      split_ifs
      · rw [erase_insert hxB]
      · rw [erase_eq_of_notMem hxB]

/-- The cluster beside which `x` was grafted is the only nonempty set without `x` that is a
cluster of the graftTip both with and without `x`. -/
theorem eq_of_mem_insClusters (hF : ∀ B ∈ F, B.Nonempty ∧ x ∉ B) (hC : C ∈ F) {D : Finset ι}
    (hD : D.Nonempty) (hxD : x ∉ D) (h1 : D ∈ insClusters x C F)
    (h2 : insert x D ∈ insClusters x C F) : D = C := by
  have hxC := (hF C hC).2
  rw [mem_insClusters] at h1 h2
  have hnot : ¬ C ⊂ D := by
    rcases h1 with ⟨B, hB, rfl⟩ | rfl | rfl
    · unfold graftTip at hxD ⊢
      split_ifs at hxD ⊢ with h
      · exact absurd (mem_insert_self x B) hxD
      · exact h
    · exact absurd (mem_insert_self x C) hxD
    · exact absurd (mem_singleton_self x) hxD
  rcases h2 with ⟨B, hB, hBD⟩ | h | h
  · unfold graftTip at hBD
    split_ifs at hBD with h
    · have : B = D := by
        rw [← erase_insert (hF B hB).2, hBD, erase_insert hxD]
      exact absurd (this ▸ h) hnot
    · exact absurd (hBD ▸ mem_insert_self x D) (hF B hB).2
  · rw [← erase_insert hxD, h, erase_insert hxC]
  · obtain ⟨y, hy⟩ := hD
    have : y ∈ ({x} : Finset ι) := h ▸ mem_insert_of_mem hy
    rw [mem_singleton] at this
    exact absurd (this ▸ hy) hxD

/-- **The graftTip determines the clusters and the cluster grafted on.** -/
theorem insClusters_injective {C' : Finset ι} {F' : Finset (Finset ι)}
    (hF : ∀ B ∈ F, B.Nonempty ∧ x ∉ B) (hC : C ∈ F) (hF' : ∀ B ∈ F', B.Nonempty ∧ x ∉ B)
    (hC' : C' ∈ F') (h : insClusters x C F = insClusters x C' F') : C = C' ∧ F = F' := by
  have hCC : C' = C := by
    refine eq_of_mem_insClusters hF hC (hF' C' hC').1 (hF' C' hC').2 ?_ ?_ <;> rw [h, mem_insClusters]
    · exact Or.inl ⟨C', hC', graft_self x C'⟩
    · exact Or.inr (Or.inl rfl)
  subst hCC
  refine ⟨rfl, ?_⟩
  rw [← image_erase_insClusters hF hC, h, image_erase_insClusters hF' hC']

end Recover

/-! ### Grafting on topologies -/

namespace TreeTopology

theorem nonempty_of_mem_clusters (T : TreeTopology ι) {B : Finset ι} (hB : B ∈ T.clusters) :
    B.Nonempty := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  exact Shape.nonempty_of_mem_clusters hB

theorem subset_tips_of_mem_clusters (T : TreeTopology ι) {B : Finset ι} (hB : B ∈ T.clusters) :
    B ⊆ T.tips := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  rw [tips_ofShape]
  exact Shape.subset_tips_of_mem_clusters hB

open Classical in
/-- The topology `T` with `x` grafted beside its cluster `C` (`T` itself if this is not a
topology, which happens only if `C` is not a cluster of `T` or `x` is a tip of `T`). -/
noncomputable def insTop (x : ι) (T : TreeTopology ι) (C : Finset ι) : TreeTopology ι :=
  if h : ∃ s : Shape ι, s.WellFormed ∧ s.clusters = insClusters x C T.clusters then
    ⟨_, h⟩ else T

theorem insTop_spec {x : ι} {T : TreeTopology ι} {C : Finset ι} (hC : C ∈ T.clusters)
    (hx : x ∉ T.tips) :
    (insTop x T C).clusters = insClusters x C T.clusters ∧ (insTop x T C).tips = insert x T.tips := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  rw [tips_ofShape] at hx ⊢
  obtain ⟨s', hs', ht, hc⟩ := Shape.exists_insert hs hC hx
  have h : ∃ u : Shape ι, u.WellFormed ∧ u.clusters = insClusters x C (ofShape s hs).clusters :=
    ⟨s', hs', hc⟩
  have e : insTop x (ofShape s hs) C = ofShape s' hs' := by
    ext1
    simp only [insTop, h, ↓reduceDIte]
    exact hc.symm
  rw [e, tips_ofShape, ht, clusters_ofShape, hc]
  exact ⟨rfl, rfl⟩

end TreeTopology

/-! ### Counting -/

open TreeTopology

variable [Fintype ι]

noncomputable instance : Fintype (TreeTopology ι) := by
  classical
  unfold TreeTopology
  infer_instance

/-- The rooted topologies with the tips `S`. -/
noncomputable def topologiesOn (S : Finset ι) : Finset (TreeTopology ι) :=
  univ.filter fun T => T.tips = S

theorem mem_topologiesOn {S : Finset ι} {T : TreeTopology ι} : T ∈ topologiesOn S ↔ T.tips = S := by
  simp [topologiesOn]

/-- There is one topology on one tip. -/
theorem card_topologiesOn_singleton (i : ι) : (topologiesOn {i}).card = 1 := by
  refine card_eq_one.2 ⟨ofShape (.leaf i) trivial, ?_⟩
  ext T
  rw [mem_topologiesOn, mem_singleton]
  constructor
  · intro hT
    obtain ⟨s, hs, rfl⟩ := exists_shape T
    rw [tips_ofShape] at hT
    ext1
    rw [clusters_ofShape, Shape.clusters_of_tips_singleton hs hT]
    rfl
  · rintro rfl
    exact tips_ofShape _ _

/-- **Each topology on `n` tips extends in `2n - 1` ways**: the topologies on `S ∪ {x}` are in
bijection with the topologies on `S` together with one of their clusters. -/
theorem card_topologiesOn_insert {S : Finset ι} {x : ι} (hx : x ∉ S) (hS : S.Nonempty) :
    (topologiesOn (insert x S)).card = (topologiesOn S).card * (2 * S.card - 1) := by
  have hcount : ((topologiesOn S).sigma fun T => T.clusters).card
      = (topologiesOn S).card * (2 * S.card - 1) := by
    rw [card_sigma, sum_const_nat fun T hT => by rw [card_clusters, mem_topologiesOn.1 hT]]
  rw [← hcount]
  have hF : ∀ T ∈ topologiesOn S, ∀ B ∈ T.clusters, B.Nonempty ∧ x ∉ B := fun T hT B hB =>
    ⟨T.nonempty_of_mem_clusters hB, fun h =>
      hx (mem_topologiesOn.1 hT ▸ T.subset_tips_of_mem_clusters hB h)⟩
  symm
  refine card_bij (fun p _ => insTop x p.1 p.2) ?_ ?_ ?_
  · rintro ⟨T, C⟩ hp
    rw [mem_sigma] at hp
    rw [mem_topologiesOn, (insTop_spec hp.2 (mem_topologiesOn.1 hp.1 ▸ hx)).2,
      mem_topologiesOn.1 hp.1]
  · rintro ⟨T, C⟩ hp ⟨T', C'⟩ hp' h
    rw [mem_sigma] at hp hp'
    have e := congrArg TreeTopology.clusters h
    simp only at e
    rw [(insTop_spec hp.2 (mem_topologiesOn.1 hp.1 ▸ hx)).1,
      (insTop_spec hp'.2 (mem_topologiesOn.1 hp'.1 ▸ hx)).1] at e
    obtain ⟨h1, h2⟩ := insClusters_injective (hF T hp.1) hp.2 (hF T' hp'.1) hp'.2 e
    have : T = T' := TreeTopology.ext h2
    subst this h1
    rfl
  · intro T hT
    rw [mem_topologiesOn] at hT
    obtain ⟨s, hs, rfl⟩ := exists_shape T
    rw [tips_ofShape] at hT
    have hxs : x ∈ s.tips := hT ▸ mem_insert_self x S
    have hne : s.tips ≠ {x} := by
      obtain ⟨y, hy⟩ := hS
      intro h
      have : y ∈ ({x} : Finset ι) := h ▸ hT ▸ mem_insert_of_mem hy
      rw [mem_singleton] at this
      exact hx (this ▸ hy)
    obtain ⟨s', C, hs', hC, hxs', ht, hc⟩ := Shape.exists_remove hs hxs hne
    have hts : (ofShape s' hs').tips = S := by rw [tips_ofShape, ht, hT, erase_insert hx]
    refine ⟨⟨ofShape s' hs', C⟩, mem_sigma.2 ⟨mem_topologiesOn.2 hts, hC⟩, ?_⟩
    ext1
    rw [(insTop_spec (T := ofShape s' hs') hC (by rw [tips_ofShape]; exact hxs')).1]
    exact hc.symm

/-- **There are `(2n - 3)!!` rooted topologies on `n` labelled tips.** -/
@[cites schroder1870 cavallisforza1967a cavallisforza1967b felsenstein1978
  "`(2n - 3)!!` rooted binary topologies on `n` labelled tips"
  "proved by grafting a new tip beside one of the `2n - 1` clusters, the usual induction"]
theorem card_topologiesOn {S : Finset ι} (hS : S.Nonempty) :
    (topologiesOn S).card = (2 * S.card - 3)‼ := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i => rw [card_topologiesOn_singleton, card_singleton]; rfl
  | cons x S hx hS ih =>
    rw [cons_eq_insert, card_topologiesOn_insert hx hS, ih, card_insert_of_notMem hx]
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, (Nat.succ_pred_eq_of_pos hS.card_pos).symm⟩
    rw [hm]
    rcases m with _ | k
    · rfl
    · rw [show 2 * (k + 1 + 1 + 1) - 3 = (2 * k + 1) + 2 by omega,
        show 2 * (k + 1 + 1) - 3 = 2 * k + 1 by omega,
        show 2 * (k + 1 + 1) - 1 = 2 * k + 1 + 2 by omega, doubleFactorial_add_two, mul_comm]

end PhyloLean
