import PhyloLean.Cites
import PhyloLean.TreeTopology.Diameter

/-!
# Rooted agreement forests

An agreement forest of two rooted topologies `T`, `T'` on the tips `S` is a partition of `S` into
a root part `R` (possibly empty) and parts `F` such that each part induces the same rooted tree in
`T` and in `T'` (`restrict T F = restrict T' F`), and in each tree the subtrees spanned by the
parts are vertex-disjoint, the root part spanning everything from its tips up to the root.

**An agreement forest with `m` parts besides the root part gives at most `m` subtree prune and
regrafts** (`within_spr_of_isAF`). The proof is by induction on `m` (Bordewich and Semple 2005;
Atkins and McDiarmid 2019, Lemma 2.2): take the part `L` whose lowest common ancestor in `T'` is
highest; nothing on the path from it up to the root part belongs to another part. Prune the
subtree of `T` at the lowest common ancestor of `L` and graft it where `L` hangs off the root part
in `T'`: `L` joins the root part, and the other parts are untouched.

Everything is stated with cluster sets: a vertex of `T` is a cluster, and the subtree spanned by a
part `F` is rooted at its lowest common ancestor `lca T F`, the smallest cluster containing `F`.

| Object | Meaning |
|---|---|
| `AF.restrict 𝒞 L` | the nonempty sets `C ∩ L` for `C ∈ 𝒞`: the clusters of the tree induced on `L` |
| `AF.lca T L` | the smallest cluster of `T` containing `L` |
| `AF.Separated T R 𝓕` | in `T`, the parts span vertex-disjoint subtrees, apart from the root's |
| `AF.IsAF T T' R 𝓕` | `R` and `𝓕` form a rooted agreement forest of `T` and `T'` |

| Theorem | Statement |
|---|---|
| `AF.exists_spr_clusters` | one SPR: prune the subtree with tips `Y` and graft it above the vertex `X` of the rest, with its clusters |
| `AF.restrict_union_eq` | the tree induced on `R ∪ L` is determined by those induced on `R` and `L` and where `L` hangs off `R` |
| `AF.within_spr_of_isAF` | **an agreement forest with `m` parts besides the root part gives at most `m` SPRs** |
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [DecidableEq ι]

namespace AF

open TreeTopology

/-! ### Restriction -/

/-- The clusters of the tree induced on `L`: the nonempty traces `C ∩ L`. -/
def restrict (𝒞 : Finset (Finset ι)) (L : Finset ι) : Finset (Finset ι) :=
  (𝒞.image (· ∩ L)).filter (·.Nonempty)

theorem mem_restrict {𝒞 : Finset (Finset ι)} {L C : Finset ι} :
    C ∈ restrict 𝒞 L ↔ ∃ D ∈ 𝒞, D ∩ L = C ∧ C.Nonempty := by
  simp only [restrict, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨D, hD, rfl⟩, hne⟩
    exact ⟨D, hD, rfl, hne⟩
  · rintro ⟨D, hD, rfl, hne⟩
    exact ⟨⟨D, hD, rfl⟩, hne⟩

/-! ### Facts about topologies -/

theorem subset_tips {T : TreeTopology ι} {C : Finset ι} (hC : C ∈ T.clusters) : C ⊆ T.tips := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  rw [tips_ofShape]
  exact Shape.subset_tips_of_mem_clusters hC

theorem shape_nonempty {s : Shape ι} {B : Finset ι} (hB : B ∈ s.clusters) : B.Nonempty := by
  rw [← Shape.clusters_toTimeTree] at hB
  exact OrientedTimeTree.nonempty_of_mem_clusters hB

theorem nonempty {T : TreeTopology ι} {C : Finset ι} (hC : C ∈ T.clusters) : C.Nonempty := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  exact shape_nonempty hC

/-- Two clusters that meet are nested. -/
theorem nested {T : TreeTopology ι} {C D : Finset ι} (hC : C ∈ T.clusters) (hD : D ∈ T.clusters)
    (h : (C ∩ D).Nonempty) : C ⊆ D ∨ D ⊆ C := by
  rcases T.clusters_laminar hC hD with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
  · exact absurd (disjoint_iff_inter_eq_empty.1 h') h.ne_empty

theorem nested_of_mem {T : TreeTopology ι} {C D : Finset ι} (hC : C ∈ T.clusters)
    (hD : D ∈ T.clusters) {x : ι} (hxC : x ∈ C) (hxD : x ∈ D) : C ⊆ D ∨ D ⊆ C :=
  nested hC hD ⟨x, mem_inter.2 ⟨hxC, hxD⟩⟩

/-- The tips of a topology are its cluster containing all others. -/
theorem tips_eq_of {T : TreeTopology ι} {A : Finset ι} (hA : A ∈ T.clusters)
    (h : ∀ C ∈ T.clusters, C ⊆ A) : T.tips = A :=
  Subset.antisymm (h _ T.tips_mem_clusters) (subset_tips hA)

/-- The traces of the clusters on all the tips are the clusters. -/
theorem restrict_tips (T : TreeTopology ι) : restrict T.clusters T.tips = T.clusters := by
  ext C
  rw [mem_restrict]
  constructor
  · rintro ⟨D, hD, rfl, -⟩
    rwa [inter_eq_left.2 (subset_tips hD)]
  · intro hC
    exact ⟨C, hC, inter_eq_left.2 (subset_tips hC), nonempty hC⟩

/-- Every cluster with at least two tips is the disjoint union of two clusters. -/
theorem shape_exists_children :
    ∀ {s : Shape ι}, s.WellFormed → ∀ {C : Finset ι}, C ∈ s.clusters → 2 ≤ C.card →
      ∃ C₁ ∈ s.clusters, ∃ C₂ ∈ s.clusters, Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = C
  | .leaf i, _, C, hC, h2 => by
    simp only [Shape.clusters, mem_singleton] at hC
    subst hC
    simp at h2
  | .node l r, hs, C, hC, h2 => by
    obtain ⟨hd, hl, hr⟩ := hs
    simp only [Shape.clusters, mem_insert, mem_union] at hC
    rcases hC with rfl | hC | hC
    · exact ⟨_, by simp [Shape.clusters, Shape.tips_mem_clusters l],
        _, by simp [Shape.clusters, Shape.tips_mem_clusters r], hd, rfl⟩
    · obtain ⟨C₁, h₁, C₂, h₂, hd', he⟩ := shape_exists_children hl hC h2
      exact ⟨C₁, by simp [Shape.clusters, h₁], C₂, by simp [Shape.clusters, h₂], hd', he⟩
    · obtain ⟨C₁, h₁, C₂, h₂, hd', he⟩ := shape_exists_children hr hC h2
      exact ⟨C₁, by simp [Shape.clusters, h₁], C₂, by simp [Shape.clusters, h₂], hd', he⟩

theorem exists_children {T : TreeTopology ι} {C : Finset ι} (hC : C ∈ T.clusters)
    (h2 : 2 ≤ C.card) :
    ∃ C₁ ∈ T.clusters, ∃ C₂ ∈ T.clusters, Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = C := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  exact shape_exists_children hs hC h2

/-! ### Restriction of unions -/

theorem restrict_insert (A : Finset ι) (𝒞 : Finset (Finset ι)) (L : Finset ι) :
    restrict (insert A 𝒞) L =
      if (A ∩ L).Nonempty then insert (A ∩ L) (restrict 𝒞 L) else restrict 𝒞 L := by
  unfold restrict
  rw [image_insert, filter_insert]

theorem restrict_union (𝒞 𝒟 : Finset (Finset ι)) (L : Finset ι) :
    restrict (𝒞 ∪ 𝒟) L = restrict 𝒞 L ∪ restrict 𝒟 L := by
  unfold restrict
  rw [image_union, filter_union]

theorem restrict_congr {𝒞 : Finset (Finset ι)} {L L' : Finset ι}
    (h : ∀ C ∈ 𝒞, C ∩ L = C ∩ L') : restrict 𝒞 L = restrict 𝒞 L' := by
  ext C
  simp only [mem_restrict]
  constructor
  · rintro ⟨D, hD, rfl, hne⟩
    exact ⟨D, hD, (h D hD).symm, hne⟩
  · rintro ⟨D, hD, rfl, hne⟩
    exact ⟨D, hD, h D hD, hne⟩

theorem restrict_self {𝒞 : Finset (Finset ι)} {L : Finset ι}
    (h : ∀ C ∈ 𝒞, C ⊆ L ∧ C.Nonempty) : restrict 𝒞 L = 𝒞 := by
  ext C
  rw [mem_restrict]
  constructor
  · rintro ⟨D, hD, rfl, -⟩
    rwa [inter_eq_left.2 (h D hD).1]
  · intro hC
    exact ⟨C, hC, inter_eq_left.2 (h C hC).1, (h C hC).2⟩

theorem restrict_eq_empty {𝒞 : Finset (Finset ι)} {L : Finset ι}
    (h : ∀ C ∈ 𝒞, Disjoint C L) : restrict 𝒞 L = ∅ := by
  ext C
  simp only [mem_restrict, notMem_empty, iff_false, not_exists, not_and]
  rintro D hD rfl hne
  exact hne.ne_empty (disjoint_iff_inter_eq_empty.1 (h D hD))

/-! ### One subtree prune and regraft, in clusters -/

/-- Grafting the subtree with tips `Y` above the vertex `X`: the ancestors of `X` gain `Y`. -/
def gfun (X Y C : Finset ι) : Finset ι := if X ⊂ C then C ∪ Y else C

theorem shape_sub {s : Shape ι} {C : Finset ι} (h : C ∈ s.clusters) : C ⊆ s.tips :=
  Shape.subset_tips_of_mem_clusters h

/-- Pruning the subtree with tips `Y`: it keeps the clusters inside `Y`, and the rest has the
traces of the clusters on the other tips. -/
theorem shape_prune_at : ∀ {s : Shape ι}, s.WellFormed → ∀ {Y : Finset ι}, Y ∈ s.clusters →
    Y ≠ s.tips → ∃ P r, Shape.Prune P s r ∧ P.tips = Y ∧
      P.clusters = s.clusters.filter (· ⊆ Y) ∧ r.clusters = restrict s.clusters (s.tips \ Y)
  | .leaf i, _, Y, hY, hne => by
    simp only [Shape.clusters, mem_singleton] at hY
    exact absurd hY hne
  | .node l r, hs, Y, hY, hne => by
    obtain ⟨hd, hl, hr⟩ := hs
    have hlne := Shape.tips_nonempty l
    have hrne := Shape.tips_nonempty r
    simp only [Shape.clusters, mem_insert, mem_union] at hY
    rcases hY with hY | hY | hY
    · exact absurd hY hne
    · have hYl := shape_sub hY
      have hYr : Disjoint Y r.tips := disjoint_of_subset_left hYl hd
      by_cases he : Y = l.tips
      · subst he
        refine ⟨l, r, .here_left r, rfl, ?_, ?_⟩
        · ext C
          simp only [Shape.clusters, mem_filter, mem_insert, mem_union]
          constructor
          · intro hC
            exact ⟨Or.inr (Or.inl hC), shape_sub hC⟩
          · rintro ⟨hC | hC | hC, hsub⟩
            · subst hC
              obtain ⟨x, hx⟩ := hrne
              exact absurd (hsub (mem_union_right _ hx)) (disjoint_right.1 hd hx)
            · exact hC
            · obtain ⟨x, hx⟩ := shape_nonempty hC
              exact absurd (hsub hx) (disjoint_right.1 hd (shape_sub hC hx))
        · have e : (Shape.node l r).tips \ l.tips = r.tips := by
            simp only [Shape.tips]; exact union_sdiff_cancel_left hd
          rw [e]
          simp only [Shape.clusters]
          rw [restrict_insert, restrict_union, restrict_self (𝒞 := r.clusters)
            (fun C hC => ⟨shape_sub hC, shape_nonempty hC⟩),
            restrict_eq_empty (fun C hC => disjoint_of_subset_left (shape_sub hC) hd),
            union_inter_cancel_right, if_pos hrne, empty_union]
          exact (insert_eq_of_mem (Shape.tips_mem_clusters r)).symm
      · obtain ⟨P, l', hp, hPt, hPc, hl'c⟩ := shape_prune_at hl hY he
        have hwl := Shape.wellFormed_of_prune hp hl
        have htl : l'.tips = l.tips \ Y := by
          rw [Shape.tips_of_prune hp, hPt, union_sdiff_left]
          exact (sdiff_eq_self_of_disjoint (hPt ▸ hwl.2.2).symm).symm
        refine ⟨P, .node l' r, .left r hp, hPt, ?_, ?_⟩
        · rw [hPc]
          ext C
          simp only [Shape.clusters, mem_filter, mem_insert, mem_union]
          constructor
          · rintro ⟨hC, hsub⟩
            exact ⟨Or.inr (Or.inl hC), hsub⟩
          · rintro ⟨hC | hC | hC, hsub⟩
            · subst hC
              obtain ⟨x, hx⟩ := hrne
              exact absurd (hYl (hsub (mem_union_right _ hx))) (disjoint_right.1 hd hx)
            · exact ⟨hC, hsub⟩
            · obtain ⟨x, hx⟩ := shape_nonempty hC
              exact absurd (hYl (hsub hx)) (disjoint_right.1 hd (shape_sub hC hx))
        · simp only [Shape.clusters, Shape.tips]
          rw [restrict_insert, restrict_union, hl'c, htl,
            restrict_congr (𝒞 := l.clusters) (L := (l.tips ∪ r.tips) \ Y) (L' := l.tips \ Y)
              (fun C hC => by
                ext x
                simp only [mem_inter, mem_sdiff, mem_union]
                constructor
                · rintro ⟨hx, (h | h), hy⟩
                  · exact ⟨hx, h, hy⟩
                  · exact absurd h (disjoint_left.1 hd (shape_sub hC hx))
                · rintro ⟨hx, h, hy⟩
                  exact ⟨hx, Or.inl h, hy⟩),
            restrict_congr (𝒞 := r.clusters) (L := (l.tips ∪ r.tips) \ Y) (L' := r.tips)
              (fun C hC => by
                ext x
                simp only [mem_inter, mem_sdiff, mem_union]
                constructor
                · rintro ⟨hx, -, -⟩
                  exact ⟨hx, shape_sub hC hx⟩
                · rintro ⟨hx, h⟩
                  exact ⟨hx, Or.inr h, disjoint_right.1 hYr h⟩),
            restrict_self (𝒞 := r.clusters) (fun C hC => ⟨shape_sub hC, shape_nonempty hC⟩)]
          have e : (l.tips ∪ r.tips) ∩ ((l.tips ∪ r.tips) \ Y) = l.tips \ Y ∪ r.tips := by
            ext x
            simp only [mem_inter, mem_sdiff, mem_union]
            constructor
            · rintro ⟨-, (h | h), hy⟩
              · exact Or.inl ⟨h, hy⟩
              · exact Or.inr h
            · rintro (⟨h, hy⟩ | h)
              · exact ⟨Or.inl h, Or.inl h, hy⟩
              · exact ⟨Or.inr h, Or.inr h, disjoint_right.1 hYr h⟩
          rw [e, if_pos (hrne.mono subset_union_right)]
    · have hYr := shape_sub hY
      have hYl : Disjoint Y l.tips := disjoint_of_subset_left hYr hd.symm
      by_cases he : Y = r.tips
      · subst he
        refine ⟨r, l, .here_right l, rfl, ?_, ?_⟩
        · ext C
          simp only [Shape.clusters, mem_filter, mem_insert, mem_union]
          constructor
          · intro hC
            exact ⟨Or.inr (Or.inr hC), shape_sub hC⟩
          · rintro ⟨hC | hC | hC, hsub⟩
            · subst hC
              obtain ⟨x, hx⟩ := hlne
              exact absurd (hsub (mem_union_left _ hx)) (disjoint_left.1 hd hx)
            · obtain ⟨x, hx⟩ := shape_nonempty hC
              exact absurd (hsub hx) (disjoint_left.1 hd (shape_sub hC hx))
            · exact hC
        · have e : (Shape.node l r).tips \ r.tips = l.tips := by
            simp only [Shape.tips]; exact union_sdiff_cancel_right hd
          rw [e]
          simp only [Shape.clusters]
          rw [restrict_insert, restrict_union, restrict_self (𝒞 := l.clusters)
            (fun C hC => ⟨shape_sub hC, shape_nonempty hC⟩),
            restrict_eq_empty (fun C hC => disjoint_of_subset_left (shape_sub hC) hd.symm),
            union_inter_cancel_left, if_pos hlne, union_empty]
          exact (insert_eq_of_mem (Shape.tips_mem_clusters l)).symm
      · obtain ⟨P, r', hp, hPt, hPc, hr'c⟩ := shape_prune_at hr hY he
        have hwr := Shape.wellFormed_of_prune hp hr
        have htr : r'.tips = r.tips \ Y := by
          rw [Shape.tips_of_prune hp, hPt, union_sdiff_left]
          exact (sdiff_eq_self_of_disjoint (hPt ▸ hwr.2.2).symm).symm
        refine ⟨P, .node l r', .right l hp, hPt, ?_, ?_⟩
        · rw [hPc]
          ext C
          simp only [Shape.clusters, mem_filter, mem_insert, mem_union]
          constructor
          · rintro ⟨hC, hsub⟩
            exact ⟨Or.inr (Or.inr hC), hsub⟩
          · rintro ⟨hC | hC | hC, hsub⟩
            · subst hC
              obtain ⟨x, hx⟩ := hlne
              exact absurd (hYr (hsub (mem_union_left _ hx))) (disjoint_left.1 hd hx)
            · obtain ⟨x, hx⟩ := shape_nonempty hC
              exact absurd (hYr (hsub hx)) (disjoint_left.1 hd (shape_sub hC hx))
            · exact ⟨hC, hsub⟩
        · simp only [Shape.clusters, Shape.tips]
          rw [restrict_insert, restrict_union, hr'c, htr,
            restrict_congr (𝒞 := r.clusters) (L := (l.tips ∪ r.tips) \ Y) (L' := r.tips \ Y)
              (fun C hC => by
                ext x
                simp only [mem_inter, mem_sdiff, mem_union]
                constructor
                · rintro ⟨hx, (h | h), hy⟩
                  · exact absurd (shape_sub hC hx) (disjoint_left.1 hd h)
                  · exact ⟨hx, h, hy⟩
                · rintro ⟨hx, h, hy⟩
                  exact ⟨hx, Or.inr h, hy⟩),
            restrict_congr (𝒞 := l.clusters) (L := (l.tips ∪ r.tips) \ Y) (L' := l.tips)
              (fun C hC => by
                ext x
                simp only [mem_inter, mem_sdiff, mem_union]
                constructor
                · rintro ⟨hx, -, -⟩
                  exact ⟨hx, shape_sub hC hx⟩
                · rintro ⟨hx, h⟩
                  exact ⟨hx, Or.inl h, disjoint_right.1 hYl h⟩),
            restrict_self (𝒞 := l.clusters) (fun C hC => ⟨shape_sub hC, shape_nonempty hC⟩)]
          have e : (l.tips ∪ r.tips) ∩ ((l.tips ∪ r.tips) \ Y) = l.tips ∪ r.tips \ Y := by
            ext x
            simp only [mem_inter, mem_sdiff, mem_union]
            constructor
            · rintro ⟨-, (h | h), hy⟩
              · exact Or.inl h
              · exact Or.inr ⟨h, hy⟩
            · rintro (h | ⟨h, hy⟩)
              · exact ⟨Or.inl h, Or.inl h, disjoint_right.1 hYl h⟩
              · exact ⟨Or.inr h, Or.inr h, hy⟩
          rw [e, if_pos (hlne.mono subset_union_left)]

/-- Grafting `P` above the vertex `X` of a well-formed shape. -/
theorem shape_graft_at (P : Shape ι) : ∀ {r : Shape ι}, r.WellFormed → ∀ {X : Finset ι},
    X ∈ r.clusters → ∃ t, Shape.Graft P r t ∧
      t.clusters = P.clusters ∪ r.clusters.image (gfun X P.tips) ∪ {X ∪ P.tips}
  | .leaf i, _, X, hX => by
    simp only [Shape.clusters, mem_singleton] at hX
    subst hX
    refine ⟨.node (.leaf i) P, .here _, ?_⟩
    simp only [Shape.clusters, Shape.tips, image_singleton, gfun, ssubset_irrefl, if_false]
    ext C
    simp only [mem_insert, mem_union, mem_singleton]
    tauto
  | .node l r, hs, X, hX => by
    obtain ⟨hd, hl, hr⟩ := hs
    have hlne := Shape.tips_nonempty l
    have hrne := Shape.tips_nonempty r
    by_cases hXt : X = (Shape.node l r).tips
    · refine ⟨.node (.node l r) P, .here _, ?_⟩
      have him : (Shape.node l r).clusters.image (gfun X P.tips) = (Shape.node l r).clusters := by
        conv_rhs => rw [← image_id (s := (Shape.node l r).clusters)]
        refine image_congr fun C hC => ?_
        simp only [gfun, id]
        rw [if_neg]
        exact fun h => h.not_subset (hXt ▸ shape_sub hC)
      rw [him, hXt]
      simp only [Shape.clusters]
      ext C
      simp only [mem_insert, mem_union, mem_singleton]
      tauto
    simp only [Shape.clusters, mem_insert, mem_union] at hX
    rcases hX with hX | hX | hX
    · exact absurd hX hXt
    · obtain ⟨t, hg, htc⟩ := shape_graft_at P hl hX
      refine ⟨.node t r, .left r hg, ?_⟩
      have hXl := shape_sub hX
      have hss : X ⊂ l.tips ∪ r.tips := by
        refine ssubset_of_subset_of_ne (hXl.trans subset_union_left) ?_
        exact hXt
      have hr' : ∀ C ∈ r.clusters, gfun X P.tips C = C := fun C hC => by
        simp only [gfun]
        rw [if_neg]
        intro h
        obtain ⟨x, hx⟩ := shape_nonempty hX
        exact disjoint_left.1 hd (hXl hx) (shape_sub hC (h.subset hx))
      simp only [Shape.clusters]
      rw [htc, Shape.tips_of_graft hg, image_insert, image_union,
        image_congr (s := r.clusters) (g := id) hr', image_id]
      simp only [gfun, if_pos hss]
      ext C
      simp only [mem_insert, mem_union, mem_singleton]
      rw [show l.tips ∪ P.tips ∪ r.tips = l.tips ∪ r.tips ∪ P.tips by
        rw [union_right_comm]]
      tauto
    · obtain ⟨t, hg, htc⟩ := shape_graft_at P hr hX
      refine ⟨.node l t, .right l hg, ?_⟩
      have hXr := shape_sub hX
      have hss : X ⊂ l.tips ∪ r.tips := by
        refine ssubset_of_subset_of_ne (hXr.trans subset_union_right) ?_
        exact hXt
      have hl' : ∀ C ∈ l.clusters, gfun X P.tips C = C := fun C hC => by
        simp only [gfun]
        rw [if_neg]
        intro h
        obtain ⟨x, hx⟩ := shape_nonempty hX
        exact disjoint_left.1 hd (shape_sub hC (h.subset hx)) (hXr hx)
      simp only [Shape.clusters]
      rw [htc, Shape.tips_of_graft hg, image_insert, image_union,
        image_congr (s := l.clusters) (g := id) hl', image_id]
      simp only [gfun, if_pos hss]
      ext C
      simp only [mem_insert, mem_union, mem_singleton]
      rw [show l.tips ∪ (r.tips ∪ P.tips) = l.tips ∪ r.tips ∪ P.tips by rw [union_assoc]]
      tauto

/-- **One SPR, in clusters.** Pruning the subtree with tips `Y` (a cluster other than all the
tips) and grafting it above the vertex `X` of the rest gives a topology one SPR away, whose
clusters are those inside `Y`, the traces of the others on the rest with `Y` added to the
ancestors of `X`, and the new vertex `X ∪ Y`. -/
theorem exists_spr_clusters (T : TreeTopology ι) {Y X : Finset ι} (hY : Y ∈ T.clusters)
    (hYS : Y ≠ T.tips) (hX : X ∈ restrict T.clusters (T.tips \ Y)) :
    ∃ T₁, SPR T T₁ ∧ T₁.clusters = T.clusters.filter (· ⊆ Y) ∪
      (restrict T.clusters (T.tips \ Y)).image (gfun X Y) ∪ {X ∪ Y} := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  rw [tips_ofShape] at hYS hX ⊢
  simp only [clusters_ofShape] at hY hX ⊢
  obtain ⟨P, r, hp, hPt, hPc, hrc⟩ := shape_prune_at hs hY hYS
  have hwr := (Shape.wellFormed_of_prune hp hs).2.1
  rw [← hrc] at hX
  obtain ⟨t, hg, htc⟩ := shape_graft_at P hwr hX
  have hspr : Shape.SPR s t := ⟨P, r, hp, hg⟩
  have ht := Shape.wellFormed_of_spr hspr hs
  refine ⟨ofShape t ht, ⟨s, hs, t, ht, rfl, rfl, hspr⟩, ?_⟩
  rw [clusters_ofShape, htc, hPc, hrc, hPt]

/-! ### Lowest common ancestors -/

theorem exists_lca (T : TreeTopology ι) {L : Finset ι} (hL : L.Nonempty) (hLS : L ⊆ T.tips) :
    ∃ D ∈ T.clusters, L ⊆ D ∧ ∀ D' ∈ T.clusters, L ⊆ D' → D ⊆ D' := by
  have hne : (T.clusters.filter (L ⊆ ·)).Nonempty :=
    ⟨T.tips, mem_filter.2 ⟨T.tips_mem_clusters, hLS⟩⟩
  obtain ⟨D, hD, hmin⟩ := exists_min_image _ card hne
  rw [mem_filter] at hD
  refine ⟨D, hD.1, hD.2, fun D' hD' hLD' => ?_⟩
  obtain ⟨x, hx⟩ := hL
  rcases nested_of_mem hD.1 hD' (hD.2 hx) (hLD' hx) with h | h
  · exact h
  · have := hmin D' (mem_filter.2 ⟨hD', hLD'⟩)
    exact (eq_of_subset_of_card_le h this).symm ▸ le_rfl

open Classical in
/-- The smallest cluster containing `L`. -/
noncomputable def lca (T : TreeTopology ι) (L : Finset ι) : Finset ι :=
  if h : ∃ D ∈ T.clusters, L ⊆ D ∧ ∀ D' ∈ T.clusters, L ⊆ D' → D ⊆ D' then h.choose else T.tips

theorem lca_spec (T : TreeTopology ι) {L : Finset ι} (hL : L.Nonempty) (hLS : L ⊆ T.tips) :
    lca T L ∈ T.clusters ∧ L ⊆ lca T L ∧ ∀ D' ∈ T.clusters, L ⊆ D' → lca T L ⊆ D' := by
  have h := exists_lca T hL hLS
  unfold lca
  rw [dif_pos h]
  exact h.choose_spec

/-! ### Agreement forests -/

/-- In `T`, the parts of `𝓕` span vertex-disjoint subtrees, none meeting the subtree spanned by
the root part `R` and the root. Since spans are rooted subtrees, two meet exactly when the root of
one lies on the other: the lowest common ancestor of each part has no tip of `R` below it, and if
it has a tip of another part `G` below it, then it lies strictly above the lowest common ancestor
of `G`. -/
def Separated (T : TreeTopology ι) (R : Finset ι) (𝓕 : Finset (Finset ι)) : Prop :=
  ∀ F ∈ 𝓕, Disjoint (lca T F) R ∧
    ∀ G ∈ 𝓕, F ≠ G → (lca T F ∩ G).Nonempty → lca T G ⊂ lca T F

/-- A rooted agreement forest of `T` and `T'`: the root part `R` and the parts `𝓕` partition the
tips, each induces the same tree in both, and in each tree their spans are disjoint. -/
structure IsAF (T T' : TreeTopology ι) (R : Finset ι) (𝓕 : Finset (Finset ι)) : Prop where
  tips_eq : T'.tips = T.tips
  sub_R : R ⊆ T.tips
  sub : ∀ F ∈ 𝓕, F ⊆ T.tips
  cover : ∀ x ∈ T.tips, x ∈ R ∨ ∃ F ∈ 𝓕, x ∈ F
  ne : ∀ F ∈ 𝓕, F.Nonempty
  disjR : ∀ F ∈ 𝓕, Disjoint R F
  disj : ∀ F ∈ 𝓕, ∀ G ∈ 𝓕, F ≠ G → Disjoint F G
  agreeR : restrict T'.clusters R = restrict T.clusters R
  agree : ∀ F ∈ 𝓕, restrict T'.clusters F = restrict T.clusters F
  sep : Separated T R 𝓕
  sep' : Separated T' R 𝓕

/-! ### The tree induced on two parts -/

/-- A cluster strictly between `Λ` and `u = c₁ ∪ c₂` lies in the child it meets. -/
theorem subset_child {U : TreeTopology ι} {c₁ c₂ u Λ : Finset ι} (h₁ : c₁ ∈ U.clusters)
    (h₂ : c₂ ∈ U.clusters) (hd : Disjoint c₁ c₂) (he : c₁ ∪ c₂ = u) (hΛ : Λ ∈ U.clusters)
    (hΛu : Λ ⊂ u) {x : ι} (hx : x ∈ Λ) (hx₁ : x ∈ c₁) : Λ ⊆ c₁ := by
  rcases nested_of_mem hΛ h₁ hx hx₁ with h | h
  · exact h
  · intro y hy
    have hyu : y ∈ u := hΛu.subset hy
    rw [← he, mem_union] at hyu
    rcases hyu with hy1 | hy2
    · exact hy1
    · exfalso
      rcases nested_of_mem h₂ hΛ hy2 hy with h' | h'
      · exact hΛu.not_subset (he ▸ union_subset h h')
      · exact disjoint_left.1 hd hx₁ (h' hx)

/-- **The tree induced on `R ∪ L`.** Let `Λ` be the lowest common ancestor of `L`, which has no
tip of `R` below it, and `u` the lowest vertex above `Λ` with a tip of `R` below it; `L` hangs off
the tree induced on `R` above `u ∩ R`. The clusters induced on `R ∪ L` are those induced on `L`,
those induced on `R` containing `u ∩ R` with `L` added, and the other clusters induced on `R`
that do not strictly contain `u ∩ R`. -/
theorem restrict_union_eq (U : TreeTopology ι) {R L Λ u : Finset ι}
    (hΛ : Λ ∈ U.clusters) (hLΛ : L ⊆ Λ)
    (hΛR : Disjoint Λ R) (hu : u ∈ U.clusters) (hΛu : Λ ⊂ u) (huR : (u ∩ R).Nonempty)
    (humin : ∀ D ∈ U.clusters, Λ ⊂ D → (D ∩ R).Nonempty → u ⊆ D) :
    restrict U.clusters (R ∪ L) = restrict U.clusters L ∪
      ((restrict U.clusters R).filter (u ∩ R ⊆ ·)).image (· ∪ L) ∪
      (restrict U.clusters R).filter (fun G => ¬ u ∩ R ⊂ G) := by
  have hΛne := nonempty hΛ
  ext C
  simp only [mem_union, mem_image, mem_filter, mem_restrict]
  constructor
  · rintro ⟨D, hD, rfl, hne⟩
    by_cases hDΛ : (D ∩ Λ).Nonempty
    · have hsplit : D ⊆ Λ ∨ Λ ⊂ D := by
        rcases nested hD hΛ hDΛ with h | h
        · exact Or.inl h
        · by_cases he : Λ = D
          · exact Or.inl he.ge
          · exact Or.inr (ssubset_of_subset_of_ne h he)
      rcases hsplit with h | h
      · have hDR : D ∩ R = ∅ :=
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left h hΛR)
        refine Or.inl (Or.inl ⟨D, hD, ?_, ?_⟩)
        · rw [inter_union_distrib_left, hDR, empty_union]
        · exact hne
      · have hDL : D ∩ L = L := inter_eq_right.2 (hLΛ.trans h.subset)
        by_cases hDR : (D ∩ R).Nonempty
        · refine Or.inl (Or.inr ⟨D ∩ R, ⟨⟨D, hD, rfl, hDR⟩, ?_⟩, ?_⟩)
          · exact inter_subset_inter_right (humin D hD h hDR)
          · rw [inter_union_distrib_left, hDL]
        · rw [not_nonempty_iff_eq_empty] at hDR
          refine Or.inl (Or.inl ⟨D, hD, ?_, ?_⟩)
          · rw [inter_union_distrib_left, hDR, empty_union]
          · exact hne
    · rw [not_nonempty_iff_eq_empty] at hDΛ
      have hDL : D ∩ L = ∅ := by
        rw [← subset_empty, ← hDΛ]; exact inter_subset_inter_left hLΛ
      rw [inter_union_distrib_left, hDL, union_empty] at hne ⊢
      refine Or.inr ⟨⟨D, hD, rfl, hne⟩, fun hlt => ?_⟩
      obtain ⟨y, hy⟩ := huR
      have hyD : y ∈ D := (inter_subset_left : D ∩ R ⊆ D) (hlt.subset hy)
      rcases nested_of_mem hu hD (inter_subset_left hy) hyD with h | h
      · obtain ⟨z, hz⟩ := hΛne
        have : z ∈ D ∩ Λ := mem_inter.2 ⟨h (hΛu.subset hz), hz⟩
        rw [hDΛ] at this
        exact notMem_empty _ this
      · exact hlt.not_subset (inter_subset_inter_right h)
  · rintro ((⟨D, hD, rfl, hne⟩ | ⟨G, ⟨⟨D, hD, rfl, hGne⟩, hEG⟩, rfl⟩) | ⟨⟨D, hD, rfl, hne⟩, hnot⟩)
    · obtain ⟨x, hx⟩ := hne
      rw [mem_inter] at hx
      rcases nested_of_mem hD hΛ hx.1 (hLΛ hx.2) with h | h
      · have hDR : D ∩ R = ∅ :=
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left h hΛR)
        refine ⟨D, hD, ?_, ⟨x, mem_inter.2 hx⟩⟩
        rw [inter_union_distrib_left, hDR, empty_union]
      · have hDL : D ∩ L = L := inter_eq_right.2 (hLΛ.trans h)
        have hΛR' : Λ ∩ R = ∅ := disjoint_iff_inter_eq_empty.1 hΛR
        refine ⟨Λ, hΛ, ?_, ⟨x, mem_inter.2 hx⟩⟩
        rw [inter_union_distrib_left, hΛR', empty_union, inter_eq_right.2 hLΛ, hDL]
    · obtain ⟨y, hy⟩ := huR
      have hyD : y ∈ D := (inter_subset_left : D ∩ R ⊆ D) (hEG hy)
      have hyu : y ∈ u := inter_subset_left hy
      rcases nested_of_mem hu hD hyu hyD with h | h
      · refine ⟨D, hD, ?_, ⟨y, mem_union_left _ (hEG hy)⟩⟩
        rw [inter_union_distrib_left, inter_eq_right.2 (hLΛ.trans (hΛu.subset.trans h))]
      · have he : D ∩ R = u ∩ R := Subset.antisymm (inter_subset_inter_right h) hEG
        refine ⟨u, hu, ?_, ⟨y, mem_union_left _ (hEG hy)⟩⟩
        rw [inter_union_distrib_left, inter_eq_right.2 (hLΛ.trans hΛu.subset), he]
    · suffices h : ∃ D' ∈ U.clusters, D' ∩ (R ∪ L) = D ∩ R by
        obtain ⟨D', h1, h2⟩ := h
        exact ⟨D', h1, h2, hne⟩
      by_cases hDL : D ∩ L = ∅
      · exact ⟨D, hD, by rw [inter_union_distrib_left, hDL, union_empty]⟩
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hDL
      rw [mem_inter] at hx
      have hΛD : Λ ⊂ D := by
        rcases nested_of_mem hD hΛ hx.1 (hLΛ hx.2) with h | h
        · exfalso
          obtain ⟨z, hz⟩ := hne
          rw [mem_inter] at hz
          exact disjoint_left.1 hΛR (h hz.1) hz.2
        · refine ssubset_of_subset_of_ne h ?_
          rintro rfl
          obtain ⟨z, hz⟩ := hne
          rw [mem_inter] at hz
          exact disjoint_left.1 hΛR hz.1 hz.2
      have huD := humin D hD hΛD hne
      have he : D ∩ R = u ∩ R :=
        ((ssubset_or_eq_of_subset (inter_subset_inter_right huD)).resolve_left hnot).symm
      rw [he]
      have hxu : x ∈ u := hΛu.subset (hLΛ hx.2)
      have h2 : 2 ≤ u.card := by
        have := card_lt_card hΛu
        have := hΛne.card_pos
        omega
      obtain ⟨c₁, h₁, c₂, h₂, hd, hcu⟩ := exists_children hu h2
      have key : ∀ c₁ c₂, c₁ ∈ U.clusters → c₂ ∈ U.clusters → Disjoint c₁ c₂ → c₁ ∪ c₂ = u →
          x ∈ c₁ → ∃ D' ∈ U.clusters, D' ∩ (R ∪ L) = u ∩ R := by
        intro c₁ c₂ h₁ h₂ hd hcu hx₁
        have hΛ₁ : Λ ⊆ c₁ := subset_child h₁ h₂ hd hcu hΛ hΛu (hLΛ hx.2) hx₁
        have hc₂ne := nonempty h₂
        have hR₁ : c₁ ∩ R = ∅ := by
          by_contra hne₁
          rw [← ne_eq, ← nonempty_iff_ne_empty] at hne₁
          have hΛc : Λ ⊂ c₁ := by
            refine ssubset_of_subset_of_ne hΛ₁ ?_
            rintro rfl
            obtain ⟨z, hz⟩ := hne₁
            rw [mem_inter] at hz
            exact disjoint_left.1 hΛR hz.1 hz.2
          have hu₁ := humin c₁ h₁ hΛc hne₁
          obtain ⟨z, hz⟩ := hc₂ne
          have hz₁ : z ∈ c₁ := hu₁ (hcu ▸ mem_union_right _ hz)
          exact disjoint_left.1 hd hz₁ hz
        refine ⟨c₂, h₂, ?_⟩
        have hL₂ : c₂ ∩ L = ∅ :=
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_right (hLΛ.trans hΛ₁) hd.symm)
        rw [inter_union_distrib_left, hL₂, union_empty, ← hcu, union_inter_distrib_right, hR₁,
          empty_union]
      have : x ∈ c₁ ∪ c₂ := hcu ▸ hxu
      rcases mem_union.1 this with hx₁ | hx₂
      · exact key c₁ c₂ h₁ h₂ hd hcu hx₁
      · exact key c₂ c₁ h₂ h₁ hd.symm (by rw [union_comm, hcu]) hx₂

/-! ### The topology after one move -/

theorem lca_eq (T : TreeTopology ι) {F D : Finset ι} (hF : F.Nonempty) (hD : D ∈ T.clusters)
    (hFD : F ⊆ D) (hmin : ∀ D' ∈ T.clusters, F ⊆ D' → D ⊆ D') : lca T F = D := by
  obtain ⟨h1, h2, h3⟩ := lca_spec T hF (hFD.trans (subset_tips hD))
  exact Subset.antisymm (h3 D hD hFD) (hmin _ h1 h2)

theorem mem_restrict_sdiff {T : TreeTopology ι} {Y C : Finset ι} :
    C ∈ restrict T.clusters (T.tips \ Y) ↔ ∃ D ∈ T.clusters, D \ Y = C ∧ C.Nonempty := by
  have e : ∀ D ∈ T.clusters, D ∩ (T.tips \ Y) = D \ Y := fun D hD => by
    ext x
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, subset_tips hD h.1, h.2⟩⟩
  rw [mem_restrict]
  constructor
  · rintro ⟨D, hD, rfl, hne⟩
    exact ⟨D, hD, (e D hD).symm, hne⟩
  · rintro ⟨D, hD, rfl, hne⟩
    exact ⟨D, hD, e D hD, hne⟩

theorem subset_gfun (X Y C : Finset ι) : C ⊆ gfun X Y C := by
  unfold gfun
  split_ifs
  · exact subset_union_left
  · exact le_rfl

theorem gfun_subset (X Y C : Finset ι) : gfun X Y C ⊆ C ∪ Y := by
  unfold gfun
  split_ifs
  · exact le_rfl
  · exact subset_union_left

theorem gfun_inter_of_disjoint (X Y C : Finset ι) {F : Finset ι} (hF : Disjoint F Y) :
    gfun X Y C ∩ F = C ∩ F := by
  unfold gfun
  split_ifs
  · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hF.symm, union_empty]
  · rfl

/-- `T₁` is `T` with the subtree with tips `Y` pruned and grafted above the vertex `X` of the
rest. -/
def Moved (T T₁ : TreeTopology ι) (X Y : Finset ι) : Prop :=
  T₁.clusters = T.clusters.filter (· ⊆ Y) ∪
    (restrict T.clusters (T.tips \ Y)).image (gfun X Y) ∪ {X ∪ Y}

theorem mem_moved {T T₁ : TreeTopology ι} {X Y : Finset ι} (h : Moved T T₁ X Y) {C : Finset ι} :
    C ∈ T₁.clusters ↔ (C ∈ T.clusters ∧ C ⊆ Y) ∨
      (∃ D ∈ T.clusters, (D \ Y).Nonempty ∧ gfun X Y (D \ Y) = C) ∨ C = X ∪ Y := by
  rw [h]
  simp only [mem_union, mem_filter, mem_image, mem_singleton, mem_restrict_sdiff]
  constructor
  · rintro ((h | ⟨_, ⟨D, hD, rfl, hne⟩, rfl⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨D, hD, hne, rfl⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨D, hD, hne, rfl⟩ | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨_, ⟨D, hD, rfl, hne⟩, rfl⟩)
    · exact Or.inr h

theorem restrict_moved_of_subset {T T₁ : TreeTopology ι} {X Y F : Finset ι}
    (h : Moved T T₁ X Y) (hY : Y ∈ T.clusters) (hFY : F ⊆ Y) :
    restrict T₁.clusters F = restrict T.clusters F := by
  have hYF : Y ∩ F = F := inter_eq_right.2 hFY
  have hYm : Y ∈ T₁.clusters := (mem_moved h).2 (Or.inl ⟨hY, le_rfl⟩)
  ext C
  simp only [mem_restrict]
  constructor
  · rintro ⟨D, hD, rfl, hne⟩
    rcases (mem_moved h).1 hD with ⟨hD, -⟩ | ⟨D₂, hD₂, -, rfl⟩ | rfl
    · exact ⟨D, hD, rfl, hne⟩
    · refine ⟨Y, hY, ?_, hne⟩
      rw [hYF]
      unfold gfun at hne ⊢
      split_ifs at hne ⊢
      · rw [union_inter_distrib_right, inter_eq_right.2 hFY]
        refine (union_eq_right.2 ?_).symm
        intro x hx
        rw [mem_inter, mem_sdiff] at hx
        exact absurd (hFY hx.2) hx.1.2
      · exfalso
        obtain ⟨x, hx⟩ := hne
        rw [mem_inter, mem_sdiff] at hx
        exact hx.1.2 (hFY hx.2)
    · refine ⟨Y, hY, ?_, hne⟩
      rw [hYF, union_inter_distrib_right, inter_eq_right.2 hFY]
      exact (union_eq_right.2 inter_subset_right).symm
  · rintro ⟨D, hD, rfl, hne⟩
    obtain ⟨x, hx⟩ := hne
    rw [mem_inter] at hx
    rcases nested_of_mem hD hY hx.1 (hFY hx.2) with h' | h'
    · exact ⟨D, (mem_moved h).2 (Or.inl ⟨hD, h'⟩), rfl, ⟨x, mem_inter.2 hx⟩⟩
    · refine ⟨Y, hYm, ?_, ⟨x, mem_inter.2 hx⟩⟩
      rw [hYF, inter_eq_right.2 (hFY.trans h')]

theorem restrict_moved_of_disjoint {T T₁ : TreeTopology ι} {X Y F : Finset ι}
    (h : Moved T T₁ X Y) (hX : X ∈ restrict T.clusters (T.tips \ Y)) (hFY : Disjoint F Y) :
    restrict T₁.clusters F = restrict T.clusters F := by
  obtain ⟨D₀, hD₀, rfl, -⟩ := mem_restrict_sdiff.1 hX
  have hsd : ∀ D : Finset ι, (D \ Y) ∩ F = D ∩ F := fun D => by
    ext x
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, disjoint_left.1 hFY h.2⟩, h.2⟩⟩
  ext C
  simp only [mem_restrict]
  constructor
  · rintro ⟨D, hD, rfl, hne⟩
    rcases (mem_moved h).1 hD with ⟨-, hDY⟩ | ⟨D₂, hD₂, -, rfl⟩ | rfl
    · exfalso
      obtain ⟨x, hx⟩ := hne
      rw [mem_inter] at hx
      exact disjoint_left.1 hFY hx.2 (hDY hx.1)
    · refine ⟨D₂, hD₂, ?_, hne⟩
      rw [gfun_inter_of_disjoint _ _ _ hFY, hsd]
    · refine ⟨D₀, hD₀, ?_, hne⟩
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hFY.symm, union_empty, hsd]
  · rintro ⟨D, hD, rfl, hne⟩
    have hDY : (D \ Y).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, by rw [← hsd] at hx; exact (mem_inter.1 hx).1⟩
    refine ⟨_, (mem_moved h).2 (Or.inr (Or.inl ⟨D, hD, hDY, rfl⟩)), ?_, hne⟩
    rw [gfun_inter_of_disjoint _ _ _ hFY, hsd]

theorem lca_moved_of_subset {T T₁ : TreeTopology ι} {X Y F : Finset ι}
    (h : Moved T T₁ X Y) (hY : Y ∈ T.clusters) (hFY : F ⊆ Y) (hF : F.Nonempty) :
    lca T₁ F = lca T F := by
  obtain ⟨h1, h2, h3⟩ := lca_spec T hF (hFY.trans (subset_tips hY))
  have hΛY := h3 Y hY hFY
  refine lca_eq T₁ hF ((mem_moved h).2 (Or.inl ⟨h1, hΛY⟩)) h2 fun D' hD' hFD' => ?_
  rcases (mem_moved h).1 hD' with ⟨hD', -⟩ | ⟨D₂, hD₂, -, rfl⟩ | rfl
  · exact h3 D' hD' hFD'
  · unfold gfun at hFD' ⊢
    split_ifs at hFD' ⊢
    · exact hΛY.trans subset_union_right
    · exfalso
      obtain ⟨x, hx⟩ := hF
      exact (mem_sdiff.1 (hFD' hx)).2 (hFY hx)
  · exact hΛY.trans subset_union_right

theorem lca_moved_of_disjoint {T T₁ : TreeTopology ι} {X Y F : Finset ι}
    (h : Moved T T₁ X Y) (hX : X ∈ restrict T.clusters (T.tips \ Y)) (hFY : Disjoint F Y)
    (hF : F.Nonempty) (hFS : F ⊆ T.tips) (hnot : ¬ X ⊂ lca T F \ Y) :
    lca T₁ F = lca T F \ Y := by
  obtain ⟨D₀, hD₀, rfl, -⟩ := mem_restrict_sdiff.1 hX
  obtain ⟨h1, h2, h3⟩ := lca_spec T hF hFS
  have hFsd : ∀ {D : Finset ι}, F ⊆ D → F ⊆ D \ Y := fun hD x hx =>
    mem_sdiff.2 ⟨hD hx, disjoint_left.1 hFY hx⟩
  have hFd : ∀ {D : Finset ι}, F ⊆ D ∪ Y → F ⊆ D := fun hD x hx =>
    (mem_union.1 (hD hx)).resolve_right (disjoint_left.1 hFY hx)
  have hmem : lca T F \ Y ∈ T₁.clusters := by
    refine (mem_moved h).2 (Or.inr (Or.inl ⟨lca T F, h1, hF.mono (hFsd h2), ?_⟩))
    unfold gfun
    rw [if_neg hnot]
  refine lca_eq T₁ hF hmem (hFsd h2) fun D' hD' hFD' => ?_
  rcases (mem_moved h).1 hD' with ⟨-, hDY⟩ | ⟨D₂, hD₂, -, rfl⟩ | rfl
  · exfalso
    obtain ⟨x, hx⟩ := hF
    exact disjoint_left.1 hFY hx (hDY (hFD' hx))
  · have hF₂ : F ⊆ D₂ := (hFd ((hFD'.trans (gfun_subset _ _ _)))).trans sdiff_subset
    exact (sdiff_subset_sdiff (h3 D₂ hD₂ hF₂) le_rfl).trans (subset_gfun _ _ _)
  · have hF₀ : F ⊆ D₀ := (hFd hFD').trans sdiff_subset
    exact (sdiff_subset_sdiff (h3 D₀ hD₀ hF₀) le_rfl).trans subset_union_left

theorem tips_moved {T T₁ : TreeTopology ι} {X Y : Finset ι} (h : Moved T T₁ X Y)
    (hY : Y ∈ T.clusters) (hYS : Y ≠ T.tips) (hX : X ∈ restrict T.clusters (T.tips \ Y)) :
    T₁.tips = T.tips := by
  obtain ⟨D₀, hD₀, rfl, hXne⟩ := mem_restrict_sdiff.1 hX
  have hYS' := subset_tips hY
  have hne : (T.tips \ Y).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h' => hYS (Subset.antisymm hYS' h')
  refine tips_eq_of ?_ fun C hC => ?_
  · by_cases hlt : D₀ \ Y ⊂ T.tips \ Y
    · have : gfun (D₀ \ Y) Y (T.tips \ Y) = T.tips := by
        unfold gfun
        rw [if_pos hlt, sdiff_union_of_subset hYS']
      exact (mem_moved h).2 (Or.inr (Or.inl ⟨_, T.tips_mem_clusters, hne, this⟩))
    · have he : D₀ \ Y = T.tips \ Y :=
        ((ssubset_or_eq_of_subset (sdiff_subset_sdiff (subset_tips hD₀) le_rfl)).resolve_left
          hlt)
      refine (mem_moved h).2 (Or.inr (Or.inr ?_))
      rw [he, sdiff_union_of_subset hYS']
  · rcases (mem_moved h).1 hC with ⟨hC, -⟩ | ⟨D₂, hD₂, -, rfl⟩ | rfl
    · exact subset_tips hC
    · exact (gfun_subset _ _ _).trans
        (union_subset (sdiff_subset.trans (subset_tips hD₂)) hYS')
    · exact union_subset (sdiff_subset.trans (subset_tips hD₀)) hYS'

/-! ### The agreement forest lemma -/

/-- The new forest is an agreement forest once the new tree has the right tips, the parts other
than `L` induce the same trees as before, `R ∪ L` induces the same tree as in `T'`, and the new
tree separates the parts. -/
theorem isAF_erase {T T' T₁ : TreeTopology ι} {R L : Finset ι} {𝓕 : Finset (Finset ι)}
    (h : IsAF T T' R 𝓕) (hL : L ∈ 𝓕)
    (hmax : ∀ F ∈ 𝓕, (lca T' F).card ≤ (lca T' L).card) (htips : T₁.tips = T.tips)
    (hagF : ∀ F ∈ 𝓕.erase L, restrict T₁.clusters F = restrict T.clusters F)
    (hagRL : restrict T'.clusters (R ∪ L) = restrict T₁.clusters (R ∪ L))
    (hsep : Separated T₁ (R ∪ L) (𝓕.erase L)) : IsAF T₁ T' (R ∪ L) (𝓕.erase L) where
  tips_eq := h.tips_eq.trans htips.symm
  sub_R := htips ▸ union_subset h.sub_R (h.sub L hL)
  sub F hF := htips ▸ h.sub F (mem_of_mem_erase hF)
  cover x hx := by
    rcases h.cover x (htips ▸ hx) with hR | ⟨F, hF, hxF⟩
    · exact Or.inl (mem_union_left _ hR)
    · by_cases hFL : F = L
      · exact Or.inl (mem_union_right _ (hFL ▸ hxF))
      · exact Or.inr ⟨F, mem_erase.2 ⟨hFL, hF⟩, hxF⟩
  ne F hF := h.ne F (mem_of_mem_erase hF)
  disjR F hF := disjoint_union_left.2 ⟨h.disjR F (mem_of_mem_erase hF),
    h.disj L hL F (mem_of_mem_erase hF) (ne_of_mem_erase hF).symm⟩
  disj F hF G hG := h.disj F (mem_of_mem_erase hF) G (mem_of_mem_erase hG)
  agreeR := hagRL
  agree F hF := by rw [h.agree F (mem_of_mem_erase hF), hagF F hF]
  sep := hsep
  sep' F hF := by
    have hF' := mem_of_mem_erase hF
    refine ⟨disjoint_union_right.2 ⟨(h.sep' F hF').1, ?_⟩, fun G hG hFG =>
      (h.sep' F hF').2 G (mem_of_mem_erase hG) hFG⟩
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    have hlt := (h.sep' F hF').2 L hL (ne_of_mem_erase hF) hne
    exact absurd (hmax F hF') (not_le.2 (card_lt_card hlt))

/-- **One step of the agreement forest lemma.** Merging into the root part the part `L` whose
lowest common ancestor in `T'` is highest costs at most one SPR. -/
theorem isAF_step {T T' : TreeTopology ι} {R L : Finset ι} {𝓕 : Finset (Finset ι)}
    (h : IsAF T T' R 𝓕) (hL : L ∈ 𝓕)
    (hmax : ∀ F ∈ 𝓕, (lca T' F).card ≤ (lca T' L).card) :
    ∃ T₁, (T₁ = T ∨ SPR T T₁) ∧ IsAF T₁ T' (R ∪ L) (𝓕.erase L) := by
  have hLne := h.ne L hL
  have hLS := h.sub L hL
  obtain ⟨hY, hLY, hYmin⟩ := lca_spec T hLne hLS
  set Y := lca T L with hYdef
  have hYR : Disjoint Y R := (h.sep L hL).1
  have hYne : Y.Nonempty := hLne.mono hLY
  have hFne : ∀ F ∈ 𝓕.erase L, F.Nonempty := fun F hF => h.ne F (mem_of_mem_erase hF)
  have hFS : ∀ F ∈ 𝓕.erase L, F ⊆ T.tips := fun F hF => h.sub F (mem_of_mem_erase hF)
  -- every other part lies below `Y` or away from it
  have hsplit : ∀ F ∈ 𝓕.erase L, F ⊆ Y ∨ Disjoint F Y := by
    intro F hF
    by_cases hFY : (Y ∩ F).Nonempty
    · have hlt := (h.sep L hL).2 F (mem_of_mem_erase hF) (ne_of_mem_erase hF).symm hFY
      exact Or.inl ((lca_spec T (hFne F hF) (hFS F hF)).2.1.trans hlt.subset)
    · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hFY
      exact Or.inr hFY.symm
  -- a part below `Y` has its lowest common ancestor away from `L`
  have hbelow : ∀ F ∈ 𝓕.erase L, F ⊆ Y → lca T F ⊆ Y ∧ Disjoint (lca T F) L := by
    intro F hF hFY
    have hΛY := (lca_spec T (hFne F hF) (hFS F hF)).2.2 Y hY hFY
    refine ⟨hΛY, ?_⟩
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    have hlt := (h.sep F (mem_of_mem_erase hF)).2 L hL (ne_of_mem_erase hF) hne
    exact hlt.not_subset hΛY
  by_cases hYS : Y = T.tips
  · -- the part `L` spans the root: no move is needed
    have hR : R = ∅ := by
      rw [← subset_empty]
      intro x hx
      exact absurd (hYS ▸ h.sub_R hx) (disjoint_right.1 hYR hx)
    refine ⟨T, Or.inl rfl, isAF_erase h hL hmax rfl (fun _ _ => rfl) ?_ ?_⟩
    · rw [hR, empty_union]
      exact h.agree L hL
    · intro F hF
      have hFY : F ⊆ Y := (hsplit F hF).resolve_right fun hd => by
        obtain ⟨x, hx⟩ := hFne F hF
        exact disjoint_left.1 hd hx (hYS ▸ hFS F hF hx)
      refine ⟨disjoint_union_right.2 ⟨(h.sep F (mem_of_mem_erase hF)).1,
        (hbelow F hF hFY).2⟩, fun G hG hFG => (h.sep F (mem_of_mem_erase hF)).2 G
          (mem_of_mem_erase hG) hFG⟩
  -- the vertex `X` of the rest above which `Y` is grafted
  have hYsub := subset_tips hY
  obtain ⟨X, hX, hXR⟩ : ∃ X ∈ restrict T.clusters (T.tips \ Y),
      (R = ∅ ∧ X = T.tips \ Y) ∨ (R.Nonempty ∧ ∃ u ∈ T'.clusters, lca T' L ⊂ u ∧
        (u ∩ R).Nonempty ∧ (∀ D ∈ T'.clusters, lca T' L ⊂ D → (D ∩ R).Nonempty → u ⊆ D) ∧
        X ∩ R = u ∩ R) := by
    rcases R.eq_empty_or_nonempty with hR | hR
    · refine ⟨T.tips \ Y, mem_restrict_sdiff.2 ⟨T.tips, T.tips_mem_clusters, rfl, ?_⟩,
        Or.inl ⟨hR, rfl⟩⟩
      rw [sdiff_nonempty]
      exact fun h' => hYS (Subset.antisymm hYsub h')
    · have hLS' : L ⊆ T'.tips := h.tips_eq ▸ hLS
      obtain ⟨hΛ', hLΛ', -⟩ := lca_spec T' hLne hLS'
      have hΛ'R : Disjoint (lca T' L) R := (h.sep' L hL).1
      have hcand : (T'.clusters.filter fun D => lca T' L ⊂ D ∧ (D ∩ R).Nonempty).Nonempty := by
        refine ⟨T'.tips, mem_filter.2 ⟨T'.tips_mem_clusters, ssubset_of_subset_of_ne
          (subset_tips hΛ') ?_, ?_⟩⟩
        · intro he
          obtain ⟨x, hx⟩ := hR
          exact disjoint_left.1 hΛ'R (he ▸ h.tips_eq ▸ h.sub_R hx) hx
        · obtain ⟨x, hx⟩ := hR
          exact ⟨x, mem_inter.2 ⟨h.tips_eq ▸ h.sub_R hx, hx⟩⟩
      obtain ⟨u, hu, humin⟩ := exists_min_image _ card hcand
      rw [mem_filter] at hu
      have humin' : ∀ D ∈ T'.clusters, lca T' L ⊂ D → (D ∩ R).Nonempty → u ⊆ D := by
        intro D hD hΛD hDR
        obtain ⟨x, hx⟩ := hLne
        have hxu : x ∈ u := hu.2.1.subset (hLΛ' hx)
        have hxD : x ∈ D := hΛD.subset (hLΛ' hx)
        rcases nested_of_mem hu.1 hD hxu hxD with h' | h'
        · exact h'
        · have := humin D (mem_filter.2 ⟨hD, hΛD, hDR⟩)
          exact (eq_of_subset_of_card_le h' this).symm ▸ le_rfl
      have hE : u ∩ R ∈ restrict T.clusters R := by
        rw [← h.agreeR, mem_restrict]
        exact ⟨u, hu.1, rfl, hu.2.2⟩
      obtain ⟨D, hD, hDE, hEne⟩ := mem_restrict.1 hE
      have hRY : ∀ {x}, x ∈ R → x ∉ Y := fun hx hxY => disjoint_left.1 hYR hxY hx
      refine ⟨D \ Y, mem_restrict_sdiff.2 ⟨D, hD, rfl, ?_⟩, Or.inr ⟨hR, u, hu.1, hu.2.1, hu.2.2,
        humin', ?_⟩⟩
      · obtain ⟨x, hx⟩ := hEne
        rw [← hDE, mem_inter] at hx
        exact ⟨x, mem_sdiff.2 ⟨hx.1, hRY hx.2⟩⟩
      · rw [← hDE]
        ext x
        simp only [mem_inter, mem_sdiff]
        exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, hRY h'.2⟩, h'.2⟩⟩
  obtain ⟨D₀, hD₀, hD₀X, hXne⟩ := mem_restrict_sdiff.1 hX
  have hXY : Disjoint X Y := hD₀X ▸ sdiff_disjoint
  -- `X` lies strictly below no lowest common ancestor of a part away from `Y`
  have hnot : ∀ F ∈ 𝓕.erase L, Disjoint F Y → ¬ X ⊂ lca T F \ Y := by
    intro F hF _ hlt
    rcases hXR with ⟨-, hXS⟩ | ⟨-, u, -, -, huR, -, hXu⟩
    · exact hlt.not_subset (hXS ▸ sdiff_subset_sdiff (subset_tips
        (lca_spec T (hFne F hF) (hFS F hF)).1) le_rfl)
    · obtain ⟨x, hx⟩ := huR
      rw [← hXu, mem_inter] at hx
      exact disjoint_left.1 (h.sep F (mem_of_mem_erase hF)).1
        (sdiff_subset (hlt.subset hx.1)) hx.2
  obtain ⟨T₁, hspr, hT₁⟩ := exists_spr_clusters T hY hYS hX
  have hm : Moved T T₁ X Y := hT₁
  have hYm : Y ∈ T₁.clusters := (mem_moved hm).2 (Or.inl ⟨hY, le_rfl⟩)
  have hlcaF : ∀ F ∈ 𝓕.erase L, Disjoint F Y → lca T₁ F = lca T F \ Y := fun F hF hd =>
    lca_moved_of_disjoint hm hX hd (hFne F hF) (hFS F hF) (hnot F hF hd)
  refine ⟨T₁, Or.inr hspr, isAF_erase h hL hmax (tips_moved hm hY hYS hX) ?_ ?_ ?_⟩
  · intro F hF
    rcases hsplit F hF with hFY | hFY
    · exact restrict_moved_of_subset hm hY hFY
    · exact restrict_moved_of_disjoint hm hX hFY
  · have hagL : restrict T'.clusters L = restrict T₁.clusters L := by
      rw [h.agree L hL, restrict_moved_of_subset hm hY hLY]
    rcases hXR with ⟨hR, -⟩ | ⟨hR, u, hu, hΛu, huR, humin, hXu⟩
    · rw [hR, empty_union]
      exact hagL
    · have hRY : Disjoint R Y := hYR.symm
      have hagR : restrict T'.clusters R = restrict T₁.clusters R := by
        rw [h.agreeR, restrict_moved_of_disjoint hm hX hRY]
      obtain ⟨hΛ', hLΛ', -⟩ := lca_spec T' hLne (h.tips_eq ▸ hLS)
      have hXYR : (X ∪ Y) ∩ R = u ∩ R := by
        rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hYR, union_empty, hXu]
      have hYXY : Y ⊂ X ∪ Y := by
        refine ssubset_of_subset_of_ne subset_union_right fun he => ?_
        obtain ⟨x, hx⟩ := hXne
        exact disjoint_left.1 hXY hx (he ▸ mem_union_left _ hx)
      have humin₁ : ∀ D ∈ T₁.clusters, Y ⊂ D → (D ∩ R).Nonempty → X ∪ Y ⊆ D := by
        intro D hD hYD _
        rcases (mem_moved hm).1 hD with ⟨-, hDY⟩ | ⟨D₂, -, -, rfl⟩ | rfl
        · exact absurd hDY hYD.not_subset
        · unfold gfun at hYD ⊢
          split_ifs at hYD ⊢ with hlt
          · exact union_subset_union hlt.subset le_rfl
          · exfalso
            obtain ⟨x, hx⟩ := hYne
            exact (mem_sdiff.1 (hYD.subset hx)).2 hx
        · exact le_rfl
      rw [restrict_union_eq T' hΛ' hLΛ' (h.sep' L hL).1 hu hΛu huR humin,
        restrict_union_eq T₁ hYm hLY hYR ((mem_moved hm).2 (Or.inr (Or.inr rfl))) hYXY
          (hXYR ▸ huR) humin₁, hXYR, hagL, hagR]
  · intro F hF
    have hF' := mem_of_mem_erase hF
    rcases hsplit F hF with hFY | hFY
    · rw [lca_moved_of_subset hm hY hFY (hFne F hF)]
      obtain ⟨hΛY, hΛL⟩ := hbelow F hF hFY
      refine ⟨disjoint_union_right.2 ⟨disjoint_of_subset_left hΛY hYR, hΛL⟩,
        fun G hG hFG hne => ?_⟩
      rcases hsplit G hG with hGY | hGY
      · rw [lca_moved_of_subset hm hY hGY (hFne G hG)]
        exact (h.sep F hF').2 G (mem_of_mem_erase hG) hFG hne
      · exfalso
        obtain ⟨x, hx⟩ := hne
        rw [mem_inter] at hx
        exact disjoint_left.1 hGY hx.2 (hΛY hx.1)
    · rw [hlcaF F hF hFY]
      refine ⟨disjoint_union_right.2 ⟨disjoint_of_subset_left sdiff_subset
        (h.sep F hF').1, disjoint_of_subset_right hLY sdiff_disjoint⟩,
        fun G hG hFG hne => ?_⟩
      rcases hsplit G hG with hGY | hGY
      · exfalso
        obtain ⟨x, hx⟩ := hne
        rw [mem_inter, mem_sdiff] at hx
        exact hx.1.2 (hGY hx.2)
      · rw [hlcaF G hG hGY]
        have hlt := (h.sep F hF').2 G (mem_of_mem_erase hG) hFG (hne.mono
          (inter_subset_inter_right sdiff_subset))
        refine ssubset_of_subset_of_ne (sdiff_subset_sdiff hlt.subset le_rfl) fun he => ?_
        have hFG' : F ⊆ lca T G := by
          intro x hx
          have : x ∈ lca T F \ Y := mem_sdiff.2
            ⟨(lca_spec T (hFne F hF) (hFS F hF)).2.1 hx, disjoint_left.1 hFY hx⟩
          exact sdiff_subset (he ▸ this)
        exact hlt.not_subset ((lca_spec T (hFne F hF) (hFS F hF)).2.2 _
          (lca_spec T (hFne G hG) (hFS G hG)).1 hFG')

/-- **The agreement forest lemma.** Two topologies with an agreement forest of `m` parts besides
the root part are joined by at most `m` subtree prune and regrafts. -/
@[cites bordewich2005 atkins2019
  "an agreement forest with `m` parts besides the root part gives at most `m` rooted SPRs"
  "the induction of Atkins and McDiarmid's Lemma 2.2: merge into the root part the part whose \
  lowest common ancestor in the target is highest"]
theorem within_spr_of_isAF : ∀ (m : ℕ) {T T' : TreeTopology ι} {R : Finset ι}
    {𝓕 : Finset (Finset ι)}, IsAF T T' R 𝓕 → 𝓕.card = m → Within SPR m T T'
  | 0, T, T', R, 𝓕, h, hm => by
    rw [card_eq_zero] at hm
    subst hm
    have hR : R = T.tips := Subset.antisymm h.sub_R fun x hx =>
      (h.cover x hx).resolve_right fun ⟨_, hF, _⟩ => by simp at hF
    have := h.agreeR
    rw [hR, restrict_tips, ← h.tips_eq, restrict_tips] at this
    rw [show T = T' from TreeTopology.ext this.symm]
    exact .refl _ _
  | m + 1, T, T', R, 𝓕, h, hm => by
    have hne : 𝓕.Nonempty := by
      rw [← card_pos, hm]
      exact Nat.succ_pos m
    obtain ⟨L, hL, hmax⟩ := exists_max_image 𝓕 (fun F => (lca T' F).card) hne
    obtain ⟨T₁, hT₁, h₁⟩ := isAF_step h hL hmax
    have ih := within_spr_of_isAF m h₁ (by rw [card_erase_of_mem hL, hm]; rfl)
    rcases hT₁ with rfl | hspr
    · exact ih.mono (Nat.le_succ m)
    · exact .step hspr ih

end AF

end PhyloLean
