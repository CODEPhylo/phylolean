import PhyloLean.Cites
import PhyloLean.TreeTopology.AgreementForest

/-!
# The SPR diameter is `n - Θ(√n)`

Two rooted topologies on the same `n ≥ 1` tips are joined by fewer than `n - √n / (6√3)` subtree
prune and regrafts (Atkins and McDiarmid 2019, Theorem 1.1).

The proof builds an agreement forest of `n - m` parts out of `m` disjoint pairs of tips and
singletons. A two-tip part induces the same tree in any topology, so all that matters is that
the pairs span vertex-disjoint subtrees in both trees.

**Pieces.** Cut each tree bottom-up into pieces: at each vertex gather the tips not yet in a
piece, and once there are at least `h` of them make them a piece. Every piece has at most
`2h - 2` tips, all but the last at least `h`, so there are at most `⌈n / h⌉` pieces. Pairs taken
from different pieces span vertex-disjoint subtrees (`Pieces.lca_ssubset_of_ok`).

**Counting.** Call a pair of pieces, one of each tree, good if they share at least two tips.
Greedily choose good pairs with distinct pieces in each tree; each choice rules out at most
`2(2h - 2)` tips, and the tips in no good pair are at most one per pair of pieces. With
`t = ⌊√(n/3)⌋` and `h = ⌈n / t⌉` this gives `m > t / 6`, so `108 m² > n`.

| Object | Meaning |
|---|---|
| `Pieces.aux h s` | the pieces cut from the shape `s`, each with the vertex where it was cut, and the tips left over |

| Theorem | Statement |
|---|---|
| `Pieces.exists_pieces` | a topology is cut into at most `⌈n / h⌉` pieces of at most `2h - 2` tips with separated spans |
| `Pieces.exists_matching` | a set of tip pairs, one per good pair of pieces, with distinct pieces, covering all but a few tips |
| `Pieces.isAF_pairs` | pairs from distinct pieces of both trees and singletons form an agreement forest |
| `exists_pairs` | with `t` pieces per tree, an agreement forest of `n - m` parts with `t < 6m` |
| `spr_diameter_sqrt` | **`n` tips: fewer than `n - √n / (6√3)` SPRs** |
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [DecidableEq ι]

namespace Pieces

open TreeTopology AF

/-! ### Separation from nested vertices -/

/-- Two pieces `P ⊆ v`, `P' ⊆ v'` cut at vertices `v`, `v'` that are disjoint, or nested with the
lower one away from the piece of the higher. -/
def Ok (p q : Finset ι × Finset ι) : Prop :=
  Disjoint p.2 q.2 ∨ (q.2 ⊆ p.2 ∧ Disjoint p.1 q.2) ∨ (p.2 ⊆ q.2 ∧ Disjoint q.1 p.2)

theorem Ok.symm {p q : Finset ι × Finset ι} (h : Ok p q) : Ok q p := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- Sets taken from two pieces cut at well-placed vertices span vertex-disjoint subtrees. -/
theorem lca_ssubset_of_ok (T : TreeTopology ι) {p q : Finset ι × Finset ι} (hok : Ok p q)
    (hp : p.1 ⊆ p.2) (hq : q.1 ⊆ q.2) (hpc : p.2 ∈ T.clusters) (hqc : q.2 ∈ T.clusters)
    {F G : Finset ι} (hF : F ⊆ p.1) (hG : G ⊆ q.1) (hFne : F.Nonempty) (hGne : G.Nonempty)
    (hFG : (lca T F ∩ G).Nonempty) : lca T G ⊂ lca T F := by
  obtain ⟨hΛ, hFΛ, hΛmin⟩ := lca_spec T hFne ((hF.trans hp).trans (subset_tips hpc))
  have hΛv : lca T F ⊆ p.2 := hΛmin _ hpc (hF.trans hp)
  obtain ⟨x, hx⟩ := hFG
  rw [mem_inter] at hx
  rcases hok with hd | ⟨hsub, hd⟩ | ⟨hsub, hd⟩
  · exact absurd (hq (hG hx.2)) (disjoint_left.1 hd (hΛv hx.1))
  · obtain ⟨hΛ', hGΛ', hΛ'min⟩ := lca_spec T hGne ((hG.trans hq).trans (subset_tips hqc))
    have hΛ'v : lca T G ⊆ q.2 := hΛ'min _ hqc (hG.trans hq)
    have hFq : ¬ F ⊆ q.2 := fun h' => by
      obtain ⟨y, hy⟩ := hFne
      exact disjoint_left.1 hd (hF hy) (h' hy)
    rcases nested_of_mem hΛ hqc hx.1 (hq (hG hx.2)) with h' | h'
    · exact absurd (hFΛ.trans h') hFq
    · refine ssubset_of_subset_of_ne (hΛ'v.trans h') fun he => hFq ?_
      exact hFΛ.trans (he ▸ hΛ'v)
  · exact absurd (hΛv hx.1) (disjoint_left.1 hd (hG hx.2))

/-! ### Cutting a shape into pieces -/

/-- The pieces cut bottom-up from a shape with threshold `h`, each with the vertex where it was
cut, and the tips not yet in a piece. -/
def aux (h : ℕ) : Shape ι → Finset (Finset ι × Finset ι) × Finset ι
  | .leaf i => (∅, {i})
  | .node l r =>
    if h ≤ ((aux h l).2 ∪ (aux h r).2).card then
      ((aux h l).1 ∪ (aux h r).1 ∪ {((aux h l).2 ∪ (aux h r).2, (Shape.node l r).tips)}, ∅)
    else ((aux h l).1 ∪ (aux h r).1, (aux h l).2 ∪ (aux h r).2)

/-- The invariants of the cutting. -/
structure Inv (h : ℕ) (s : Shape ι) (A : Finset (Finset ι × Finset ι)) (ρ : Finset ι) : Prop where
  res_lt : ρ.card < h
  res_sub : ρ ⊆ s.tips
  size : ∀ p ∈ A, h ≤ p.1.card ∧ p.1.card + 2 ≤ 2 * h
  sub : ∀ p ∈ A, p.1 ⊆ p.2 ∧ p.2 ∈ s.clusters
  res_disj : ∀ p ∈ A, Disjoint ρ p.2
  pair : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → Disjoint p.1 q.1 ∧ Ok p q
  cover : ∀ x ∈ s.tips, x ∈ ρ ∨ ∃ p ∈ A, x ∈ p.1
  count : A.card * h + ρ.card ≤ s.tips.card

theorem inv_aux {h : ℕ} (hh : 2 ≤ h) : ∀ {s : Shape ι}, s.WellFormed →
    Inv h s (aux h s).1 (aux h s).2
  | .leaf i, _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [aux, Shape.tips]; omega
  | .node l r, hs => by
    obtain ⟨hd, hl, hr⟩ := hs
    unfold aux
    have il := inv_aux hh hl
    have ir := inv_aux hh hr
    set Al := (aux h l).1
    set ρl := (aux h l).2
    set Ar := (aux h r).1
    set ρr := (aux h r).2
    have hcl : ∀ p ∈ Al, p.2 ⊆ l.tips := fun p hp => shape_sub (il.sub p hp).2
    have hcr : ∀ p ∈ Ar, p.2 ⊆ r.tips := fun p hp => shape_sub (ir.sub p hp).2
    have hcard : (Shape.node l r).tips.card = l.tips.card + r.tips.card :=
      card_union_of_disjoint hd
    have hres : (ρl ∪ ρr).card ≤ ρl.card + ρr.card := card_union_le _ _
    have hmemc : ∀ {C}, C ∈ l.clusters ∨ C ∈ r.clusters → C ∈ (Shape.node l r).clusters :=
      fun hC => by
        simp only [Shape.clusters, mem_insert, mem_union]
        exact Or.inr hC
    -- the pieces from the two sides
    have hlr : ∀ p ∈ Al, ∀ q ∈ Ar, Disjoint p.1 q.1 ∧ Ok p q := fun p hp q hq =>
      ⟨disjoint_of_subset_left ((il.sub p hp).1.trans (hcl p hp))
        (disjoint_of_subset_right ((ir.sub q hq).1.trans (hcr q hq)) hd),
        Or.inl (disjoint_of_subset_left (hcl p hp) (disjoint_of_subset_right (hcr q hq) hd))⟩
    have hρdisj : ∀ p ∈ Al ∪ Ar, Disjoint (ρl ∪ ρr) p.2 := by
      intro p hp
      rcases mem_union.1 hp with hp | hp
      · exact disjoint_union_left.2 ⟨il.res_disj p hp,
          disjoint_of_subset_left ir.res_sub (disjoint_of_subset_right (hcl p hp) hd.symm)⟩
      · exact disjoint_union_left.2 ⟨disjoint_of_subset_left il.res_sub
          (disjoint_of_subset_right (hcr p hp) hd), ir.res_disj p hp⟩
    have hpair : ∀ p ∈ Al ∪ Ar, ∀ q ∈ Al ∪ Ar, p ≠ q → Disjoint p.1 q.1 ∧ Ok p q := by
      intro p hp q hq hpq
      rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
      · exact il.pair p hp q hq hpq
      · exact hlr p hp q hq
      · obtain ⟨h1, h2⟩ := hlr q hq p hp
        exact ⟨h1.symm, h2.symm⟩
      · exact ir.pair p hp q hq hpq
    have hsize : ∀ p ∈ Al ∪ Ar, h ≤ p.1.card ∧ p.1.card + 2 ≤ 2 * h := fun p hp =>
      (mem_union.1 hp).elim (il.size p) (ir.size p)
    have hsub : ∀ p ∈ Al ∪ Ar, p.1 ⊆ p.2 ∧ p.2 ∈ (Shape.node l r).clusters := fun p hp =>
      (mem_union.1 hp).elim (fun hp => ⟨(il.sub p hp).1, hmemc (Or.inl (il.sub p hp).2)⟩)
        (fun hp => ⟨(ir.sub p hp).1, hmemc (Or.inr (ir.sub p hp).2)⟩)
    have hρsub : ρl ∪ ρr ⊆ (Shape.node l r).tips :=
      union_subset_union il.res_sub ir.res_sub
    have hcover : ∀ x ∈ (Shape.node l r).tips, x ∈ ρl ∪ ρr ∨ ∃ p ∈ Al ∪ Ar, x ∈ p.1 := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · rcases il.cover x hx with h' | ⟨p, hp, hxp⟩
        · exact Or.inl (mem_union_left _ h')
        · exact Or.inr ⟨p, mem_union_left _ hp, hxp⟩
      · rcases ir.cover x hx with h' | ⟨p, hp, hxp⟩
        · exact Or.inl (mem_union_right _ h')
        · exact Or.inr ⟨p, mem_union_right _ hp, hxp⟩
    have hAcard : (Al ∪ Ar).card ≤ Al.card + Ar.card := card_union_le _ _
    have il' := il.count
    have ir' := ir.count
    have ilr := il.res_lt
    have irr := ir.res_lt
    split_ifs with hge
    · set new := (ρl ∪ ρr, (Shape.node l r).tips)
      have hnew : new ∉ Al ∪ Ar := fun hm => by
        have := hρdisj new hm
        obtain ⟨x, hx⟩ := card_pos.1 (lt_of_lt_of_le (by omega) hge)
        exact disjoint_left.1 this hx (hρsub hx)
      refine ⟨by simp; omega, empty_subset _, ?_, ?_, fun _ _ => disjoint_empty_left _, ?_, ?_, ?_⟩
      · intro p hp
        rcases mem_union.1 hp with hp | hp
        · exact hsize p hp
        · rw [mem_singleton] at hp
          subst hp
          exact ⟨hge, by simp only [new]; omega⟩
      · intro p hp
        rcases mem_union.1 hp with hp | hp
        · exact hsub p hp
        · rw [mem_singleton] at hp
          subst hp
          exact ⟨hρsub, Shape.tips_mem_clusters _⟩
      · intro p hp q hq hpq
        rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
        · exact hpair p hp q hq hpq
        · rw [mem_singleton] at hq
          subst hq
          exact ⟨disjoint_of_subset_left (hsub p hp).1 (hρdisj p hp).symm,
            Or.inr (Or.inr ⟨shape_sub (hsub p hp).2, (hρdisj p hp)⟩)⟩
        · rw [mem_singleton] at hp
          subst hp
          exact ⟨disjoint_of_subset_right (hsub q hq).1 (hρdisj q hq),
            Or.inr (Or.inl ⟨shape_sub (hsub q hq).2, (hρdisj q hq)⟩)⟩
        · rw [mem_singleton] at hp hq
          exact absurd (hp.trans hq.symm) hpq
      · intro x hx
        rcases hcover x hx with h' | ⟨p, hp, hxp⟩
        · exact Or.inr ⟨new, mem_union_right _ (mem_singleton_self _), h'⟩
        · exact Or.inr ⟨p, mem_union_left _ hp, hxp⟩
      · rw [card_union_of_disjoint (disjoint_singleton_right.2 hnew), card_singleton, card_empty,
          hcard]
        nlinarith
    · refine ⟨by dsimp only; omega, hρsub, hsize, hsub, hρdisj, hpair, hcover, ?_⟩
      rw [hcard]
      nlinarith

/-- **Pieces.** A topology on `n` tips is cut into at most `⌈n / h⌉` pieces of at most `2h - 2`
tips each, such that sets taken from two different pieces span vertex-disjoint subtrees. -/
theorem exists_pieces (T : TreeTopology ι) {h : ℕ} (hh : 2 ≤ h) :
    ∃ Ps : Finset (Finset ι), (∀ P ∈ Ps, P ⊆ T.tips) ∧ (∀ x ∈ T.tips, ∃ P ∈ Ps, x ∈ P) ∧
      (∀ P ∈ Ps, ∀ P' ∈ Ps, P ≠ P' → Disjoint P P') ∧ (∀ P ∈ Ps, P.card + 2 ≤ 2 * h) ∧
      Ps.card * h < T.tips.card + h ∧
      ∀ P ∈ Ps, ∀ P' ∈ Ps, P ≠ P' → ∀ F ⊆ P, ∀ G ⊆ P', F.Nonempty → G.Nonempty →
        (lca T F ∩ G).Nonempty → lca T G ⊂ lca T F := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  have I := inv_aux hh hs
  set A := (aux h s).1
  set ρ := (aux h s).2
  rw [tips_ofShape]
  have hcl : ∀ {C}, C ∈ s.clusters → C ∈ (ofShape s hs).clusters := fun hC => by
    rwa [clusters_ofShape]
  -- the pieces with their vertices, the leftover tips cut at the root
  let B : Finset (Finset ι × Finset ι) := if ρ.Nonempty then insert (ρ, s.tips) A else A
  have hB : ∀ p ∈ B, p ∈ A ∨ p = (ρ, s.tips) := by
    intro p hp
    simp only [B] at hp
    split_ifs at hp
    · rcases mem_insert.1 hp with h' | h'
      · exact Or.inr h'
      · exact Or.inl h'
    · exact Or.inl hp
  have hBsub : ∀ p ∈ B, p.1 ⊆ p.2 ∧ p.2 ∈ s.clusters := by
    intro p hp
    rcases hB p hp with hp | rfl
    · exact I.sub p hp
    · exact ⟨I.res_sub, Shape.tips_mem_clusters s⟩
  have hBpair : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → Disjoint p.1 q.1 ∧ Ok p q := by
    intro p hp q hq hpq
    rcases hB p hp with hp | rfl <;> rcases hB q hq with hq | rfl
    · exact I.pair p hp q hq hpq
    · exact ⟨disjoint_of_subset_left (I.sub p hp).1 (I.res_disj p hp).symm,
        Or.inr (Or.inr ⟨shape_sub (I.sub p hp).2, I.res_disj p hp⟩)⟩
    · exact ⟨disjoint_of_subset_right (I.sub q hq).1 (I.res_disj q hq),
        Or.inr (Or.inl ⟨shape_sub (I.sub q hq).2, I.res_disj q hq⟩)⟩
    · exact absurd rfl hpq
  refine ⟨B.image Prod.fst, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hP
    exact (hBsub p hp).1.trans (shape_sub (hBsub p hp).2)
  · intro x hx
    rcases I.cover x hx with h' | ⟨p, hp, hxp⟩
    · refine ⟨ρ, mem_image.2 ⟨(ρ, s.tips), ?_, rfl⟩, h'⟩
      have hρ : ρ.Nonempty := ⟨x, h'⟩
      simp only [B, if_pos hρ]
      exact mem_insert_self _ _
    · refine ⟨p.1, mem_image.2 ⟨p, ?_, rfl⟩, hxp⟩
      simp only [B]
      split_ifs
      · exact mem_insert_of_mem hp
      · exact hp
  · intro P hP P' hP' hne
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hP
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hP'
    exact (hBpair p hp q hq fun h' => hne (h' ▸ rfl)).1
  · intro P hP
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hP
    rcases hB p hp with hp | rfl
    · exact (I.size p hp).2
    · have := I.res_lt
      simp only
      omega
  · have hc := I.count
    have hBc : B.card ≤ A.card + (if ρ.Nonempty then 1 else 0) := by
      simp only [B]
      split_ifs
      · exact card_insert_le _ _
      · omega
    refine lt_of_le_of_lt (Nat.mul_le_mul_right h (card_image_le.trans hBc)) ?_
    split_ifs with hρ
    · have := hρ.card_pos
      nlinarith
    · nlinarith
  · intro P hP P' hP' hne F hF G hG hFne hGne hFG
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hP
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hP'
    have hpq : p ≠ q := fun h' => hne (h' ▸ rfl)
    exact lca_ssubset_of_ok _ (hBpair p hp q hq hpq).2 (hBsub p hp).1 (hBsub q hq).1
      (hcl (hBsub p hp).2) (hcl (hBsub q hq).2) hF hG hFne hGne hFG

/-! ### Counting -/

/-- The tips of `S` in a pair of pieces, one from `Ps` and one from `Qs`, sharing at least two
tips. -/
def good (S : Finset ι) (Ps Qs : Finset (Finset ι)) : Finset ι :=
  S.filter fun x => ∃ P ∈ Ps, ∃ Q ∈ Qs, x ∈ P ∧ x ∈ Q ∧ 2 ≤ (P ∩ Q).card

theorem eq_of_mem_mem {Ps : Finset (Finset ι)}
    (hd : ∀ P ∈ Ps, ∀ P' ∈ Ps, P ≠ P' → Disjoint P P') {P P' : Finset ι} (hP : P ∈ Ps)
    (hP' : P' ∈ Ps) {x : ι} (hx : x ∈ P) (hx' : x ∈ P') : P = P' := by
  by_contra hne
  exact disjoint_left.1 (hd P hP P' hP' hne) hx hx'

theorem exists_matching_aux (S : Finset ι) {Ps Qs : Finset (Finset ι)}
    (hPd : ∀ P ∈ Ps, ∀ P' ∈ Ps, P ≠ P' → Disjoint P P')
    (hQd : ∀ Q ∈ Qs, ∀ Q' ∈ Qs, Q ≠ Q' → Disjoint Q Q') {s : ℕ}
    (hPs : ∀ P ∈ Ps, P.card ≤ s) (hQs : ∀ Q ∈ Qs, Q.card ≤ s) :
    ∀ n, ∀ Ps' ⊆ Ps, Ps'.card ≤ n → ∀ Qs' ⊆ Qs, ∃ M : Finset (Finset ι),
      (∀ F ∈ M, F.card = 2 ∧ (∃ P ∈ Ps', F ⊆ P) ∧ ∃ Q ∈ Qs', F ⊆ Q) ∧
      (∀ F ∈ M, ∀ G ∈ M, (∀ P ∈ Ps, F ⊆ P → G ⊆ P → F = G) ∧
        (∀ Q ∈ Qs, F ⊆ Q → G ⊆ Q → F = G)) ∧
      (good S Ps' Qs').card ≤ 2 * s * M.card := by
  intro n
  induction n with
  | zero =>
    intro Ps' _ hc Qs' _
    rw [Nat.le_zero, card_eq_zero] at hc
    subst hc
    refine ⟨∅, by simp, by simp, ?_⟩
    simp [good]
  | succ n ih =>
    intro Ps' hPs' hc Qs' hQs'
    by_cases hg : good S Ps' Qs' = ∅
    · exact ⟨∅, by simp, by simp, by simp [hg]⟩
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hg
    obtain ⟨-, P₀, hP₀, Q₀, hQ₀, hxP, hxQ, h2⟩ := mem_filter.1 hx
    obtain ⟨M', hM'1, hM'2, hM'3⟩ := ih (Ps'.erase P₀) ((erase_subset _ _).trans hPs')
      (by rw [card_erase_of_mem hP₀]; omega) (Qs'.erase Q₀) ((erase_subset _ _).trans hQs')
    obtain ⟨F, hFsub, hF2⟩ := exists_subset_card_eq h2
    have hFne : F.Nonempty := card_pos.1 (by omega)
    have hFP : F ⊆ P₀ := hFsub.trans inter_subset_left
    have hFQ : F ⊆ Q₀ := hFsub.trans inter_subset_right
    -- a pair of `M'` lies in no piece containing `F`
    have hP₀' : ∀ G ∈ M', ¬ G ⊆ P₀ := by
      intro G hG hGP
      obtain ⟨hG2, ⟨P, hP, hGP'⟩, -⟩ := hM'1 G hG
      obtain ⟨y, hy⟩ := (card_pos.1 (by omega) : G.Nonempty)
      have := eq_of_mem_mem hPd (hPs' (mem_of_mem_erase hP)) (hPs' hP₀) (hGP' hy) (hGP hy)
      exact ne_of_mem_erase hP this
    have hQ₀' : ∀ G ∈ M', ¬ G ⊆ Q₀ := by
      intro G hG hGQ
      obtain ⟨hG2, -, ⟨Q, hQ, hGQ'⟩⟩ := hM'1 G hG
      obtain ⟨y, hy⟩ := (card_pos.1 (by omega) : G.Nonempty)
      have := eq_of_mem_mem hQd (hQs' (mem_of_mem_erase hQ)) (hQs' hQ₀) (hGQ' hy) (hGQ hy)
      exact ne_of_mem_erase hQ this
    have hFM : F ∉ M' := fun h => hP₀' F h hFP
    have hPF : ∀ P ∈ Ps, F ⊆ P → P = P₀ := fun P hP hFP' => by
      obtain ⟨y, hy⟩ := hFne
      exact eq_of_mem_mem hPd hP (hPs' hP₀) (hFP' hy) (hFP hy)
    have hQF : ∀ Q ∈ Qs, F ⊆ Q → Q = Q₀ := fun Q hQ hFQ' => by
      obtain ⟨y, hy⟩ := hFne
      exact eq_of_mem_mem hQd hQ (hQs' hQ₀) (hFQ' hy) (hFQ hy)
    refine ⟨insert F M', ?_, ?_, ?_⟩
    · intro G hG
      rcases mem_insert.1 hG with rfl | hG
      · exact ⟨hF2, ⟨P₀, hP₀, hFP⟩, ⟨Q₀, hQ₀, hFQ⟩⟩
      · obtain ⟨h1, ⟨P, hP, h2⟩, ⟨Q, hQ, h3⟩⟩ := hM'1 G hG
        exact ⟨h1, ⟨P, mem_of_mem_erase hP, h2⟩, ⟨Q, mem_of_mem_erase hQ, h3⟩⟩
    · intro G hG G' hG'
      rcases mem_insert.1 hG with hGF | hGM <;> rcases mem_insert.1 hG' with hG'F | hG'M
      · subst hGF hG'F
        exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      · subst hGF
        exact ⟨fun P hP h1 h2 => absurd (hPF P hP h1 ▸ h2) (hP₀' G' hG'M),
          fun Q hQ h1 h2 => absurd (hQF Q hQ h1 ▸ h2) (hQ₀' G' hG'M)⟩
      · subst hG'F
        exact ⟨fun P hP h1 h2 => absurd (hPF P hP h2 ▸ h1) (hP₀' G hGM),
          fun Q hQ h1 h2 => absurd (hQF Q hQ h2 ▸ h1) (hQ₀' G hGM)⟩
      · exact hM'2 G hGM G' hG'M
    · have hsub : good S Ps' Qs' ⊆ good S (Ps'.erase P₀) (Qs'.erase Q₀) ∪ (P₀ ∪ Q₀) := by
        intro y hy
        obtain ⟨hyS, P, hP, Q, hQ, hyP, hyQ, h2'⟩ := mem_filter.1 hy
        by_cases hPP : P = P₀
        · exact mem_union_right _ (mem_union_left _ (hPP ▸ hyP))
        by_cases hQQ : Q = Q₀
        · exact mem_union_right _ (mem_union_right _ (hQQ ▸ hyQ))
        exact mem_union_left _ (mem_filter.2 ⟨hyS, P, mem_erase.2 ⟨hPP, hP⟩, Q,
          mem_erase.2 ⟨hQQ, hQ⟩, hyP, hyQ, h2'⟩)
      have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
        (card_union_le _ _) _))
      have h1 := hPs P₀ (hPs' hP₀)
      have h2 := hQs Q₀ (hQs' hQ₀)
      rw [card_insert_of_notMem hFM]
      nlinarith

/-- **Matching.** Given two partitions of `S` into pieces of at most `s` tips, there are pairs of
tips, each inside one piece of each partition, no two in the same piece of either, such that
`|S| ≤ |Ps| |Qs| + 2 s m` with `m` the number of pairs. -/
theorem exists_matching (S : Finset ι) {Ps Qs : Finset (Finset ι)}
    (hPS : ∀ P ∈ Ps, P ⊆ S)
    (hPc : ∀ x ∈ S, ∃ P ∈ Ps, x ∈ P) (hQc : ∀ x ∈ S, ∃ Q ∈ Qs, x ∈ Q)
    (hPd : ∀ P ∈ Ps, ∀ P' ∈ Ps, P ≠ P' → Disjoint P P')
    (hQd : ∀ Q ∈ Qs, ∀ Q' ∈ Qs, Q ≠ Q' → Disjoint Q Q') {s : ℕ}
    (hPs : ∀ P ∈ Ps, P.card ≤ s) (hQs : ∀ Q ∈ Qs, Q.card ≤ s) :
    ∃ M : Finset (Finset ι),
      (∀ F ∈ M, F.card = 2 ∧ (∃ P ∈ Ps, F ⊆ P) ∧ ∃ Q ∈ Qs, F ⊆ Q) ∧
      (∀ F ∈ M, ∀ G ∈ M, (∀ P ∈ Ps, F ⊆ P → G ⊆ P → F = G) ∧
        (∀ Q ∈ Qs, F ⊆ Q → G ⊆ Q → F = G)) ∧
      S.card ≤ Ps.card * Qs.card + 2 * s * M.card := by
  obtain ⟨M, h1, h2, h3⟩ := exists_matching_aux S hPd hQd hPs hQs Ps.card Ps le_rfl le_rfl Qs le_rfl
  refine ⟨M, h1, h2, ?_⟩
  have hbad : S \ good S Ps Qs ⊆
      (Ps ×ˢ Qs).biUnion fun c => (c.1 ∩ c.2) \ good S Ps Qs := by
    intro x hx
    obtain ⟨hxS, hxg⟩ := mem_sdiff.1 hx
    obtain ⟨P, hP, hxP⟩ := hPc x hxS
    obtain ⟨Q, hQ, hxQ⟩ := hQc x hxS
    exact mem_biUnion.2 ⟨(P, Q), mem_product.2 ⟨hP, hQ⟩,
      mem_sdiff.2 ⟨mem_inter.2 ⟨hxP, hxQ⟩, hxg⟩⟩
  have hle : ∀ c ∈ Ps ×ˢ Qs, ((c.1 ∩ c.2) \ good S Ps Qs).card ≤ 1 := by
    intro c hc
    obtain ⟨hP, hQ⟩ := mem_product.1 hc
    rw [card_le_one]
    intro a ha b hb
    by_contra hab
    obtain ⟨ha1, ha2⟩ := mem_sdiff.1 ha
    obtain ⟨hb1, -⟩ := mem_sdiff.1 hb
    have h2' : 2 ≤ (c.1 ∩ c.2).card := one_lt_card.2 ⟨a, ha1, b, hb1, hab⟩
    exact ha2 (mem_filter.2 ⟨hPS _ hP (mem_inter.1 ha1).1, c.1, hP, c.2, hQ,
      (mem_inter.1 ha1).1, (mem_inter.1 ha1).2, h2'⟩)
  have hb : (S \ good S Ps Qs).card ≤ Ps.card * Qs.card := by
    refine (card_le_card hbad).trans ((card_biUnion_le).trans ?_)
    rw [← card_product]
    calc ∑ c ∈ Ps ×ˢ Qs, ((c.1 ∩ c.2) \ good S Ps Qs).card
        ≤ ∑ _c ∈ Ps ×ˢ Qs, 1 := sum_le_sum hle
      _ = (Ps ×ˢ Qs).card := by simp
  have hgS : good S Ps Qs ⊆ S := filter_subset _ _
  have := card_sdiff_add_card_eq_card hgS
  omega

/-! ### The agreement forest of pairs and singletons -/

/-- On at most two tips every topology induces the same tree. -/
theorem restrict_of_card_le_two (T : TreeTopology ι) {F : Finset ι} (hF : F ⊆ T.tips)
    (h2 : F.card ≤ 2) : restrict T.clusters F = F.powerset.filter (·.Nonempty) := by
  ext C
  rw [mem_restrict, mem_filter, mem_powerset]
  constructor
  · rintro ⟨D, -, rfl, hne⟩
    exact ⟨inter_subset_right, hne⟩
  · rintro ⟨hCF, hne⟩
    by_cases hCe : C = F
    · subst hCe
      exact ⟨T.tips, T.tips_mem_clusters, inter_eq_right.2 hF, hne⟩
    · have hlt := card_lt_card (ssubset_of_subset_of_ne hCF hCe)
      have : C.card = 1 := by have := hne.card_pos; omega
      obtain ⟨a, rfl⟩ := card_eq_one.1 this
      have ha : a ∈ F := hCF (mem_singleton_self a)
      exact ⟨{a}, T.singleton_mem_clusters (hF ha), inter_eq_left.2 hCF, hne⟩

theorem lca_singleton (T : TreeTopology ι) {x : ι} (hx : x ∈ T.tips) : lca T {x} = {x} :=
  lca_eq T (singleton_nonempty x) (T.singleton_mem_clusters hx) le_rfl fun _ _ h => h

/-- The forest of the pairs `M` and singletons for the other tips. -/
def forest (S : Finset ι) (M : Finset (Finset ι)) : Finset (Finset ι) :=
  M ∪ (S \ M.biUnion id).image singleton

theorem mem_forest {S : Finset ι} {M : Finset (Finset ι)} {F : Finset ι} :
    F ∈ forest S M ↔ F ∈ M ∨ ∃ x ∈ S, x ∉ M.biUnion id ∧ F = {x} := by
  simp only [forest, mem_union, mem_image, mem_sdiff]
  constructor
  · rintro (h | ⟨x, ⟨hx, hx'⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, hx', rfl⟩
  · rintro (h | ⟨x, hx, hx', rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, ⟨hx, hx'⟩, rfl⟩

/-- Pairs whose spans are separated, and singletons, separate. -/
theorem separated_forest (T : TreeTopology ι) {M : Finset (Finset ι)}
    (hM2 : ∀ F ∈ M, F.card = 2 ∧ F ⊆ T.tips)
    (hMs : ∀ F ∈ M, ∀ G ∈ M, F ≠ G → (lca T F ∩ G).Nonempty → lca T G ⊂ lca T F) :
    Separated T ∅ (forest T.tips M) := by
  intro F hF
  refine ⟨disjoint_empty_right _, fun G hG hFG hne => ?_⟩
  rcases mem_forest.1 hF with hF | ⟨x, hx, hxM, rfl⟩ <;>
    rcases mem_forest.1 hG with hG | ⟨y, hy, hyM, rfl⟩
  · exact hMs F hF G hG hFG hne
  · rw [lca_singleton T hy]
    obtain ⟨z, hz⟩ := hne
    rw [mem_inter, mem_singleton] at hz
    obtain ⟨hz, rfl⟩ := hz
    refine ssubset_of_subset_of_ne (singleton_subset_iff.2 hz) fun he => ?_
    have := card_le_card (lca_spec T (card_pos.1 (by rw [(hM2 F hF).1]; omega))
      (hM2 F hF).2).2.1
    rw [← he, (hM2 F hF).1, card_singleton] at this
    omega
  · exfalso
    rw [lca_singleton T hx] at hne
    obtain ⟨z, hz⟩ := hne
    rw [mem_inter, mem_singleton] at hz
    obtain ⟨rfl, hz⟩ := hz
    exact hxM (mem_biUnion.2 ⟨G, hG, hz⟩)
  · exfalso
    rw [lca_singleton T hx] at hne
    obtain ⟨z, hz⟩ := hne
    rw [mem_inter, mem_singleton, mem_singleton] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact hFG rfl

/-- **Pairs and singletons form an agreement forest** when the pairs are disjoint and their spans
are separated in both trees; it has `n - m` parts. -/
theorem isAF_pairs {T T' : TreeTopology ι} (htips : T.tips = T'.tips) {M : Finset (Finset ι)}
    (hM2 : ∀ F ∈ M, F.card = 2 ∧ F ⊆ T.tips)
    (hMd : ∀ F ∈ M, ∀ G ∈ M, F ≠ G → Disjoint F G)
    (hMs : ∀ F ∈ M, ∀ G ∈ M, F ≠ G → (lca T F ∩ G).Nonempty → lca T G ⊂ lca T F)
    (hMs' : ∀ F ∈ M, ∀ G ∈ M, F ≠ G → (lca T' F ∩ G).Nonempty → lca T' G ⊂ lca T' F) :
    IsAF T T' ∅ (forest T.tips M) ∧ (forest T.tips M).card = T.tips.card - M.card := by
  have hsmall : ∀ F ∈ forest T.tips M, F ⊆ T.tips ∧ F.card ≤ 2 := by
    intro F hF
    rcases mem_forest.1 hF with hF | ⟨x, hx, -, rfl⟩
    · exact ⟨(hM2 F hF).2, (hM2 F hF).1.le⟩
    · exact ⟨singleton_subset_iff.2 hx, by simp⟩
  have hU : (M.biUnion id).card = 2 * M.card := by
    rw [card_biUnion (t := id) fun F hF G hG hne => hMd F hF G hG hne]
    simp only [id]
    rw [sum_congr rfl fun F hF => (hM2 F hF).1]
    simp [mul_comm]
  have hUS : M.biUnion id ⊆ T.tips := biUnion_subset.2 fun F hF => (hM2 F hF).2
  refine ⟨⟨htips.symm, empty_subset _, fun F hF => (hsmall F hF).1, ?_, ?_,
    fun _ _ => disjoint_empty_left _, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    by_cases hxM : x ∈ M.biUnion id
    · obtain ⟨F, hF, hxF⟩ := mem_biUnion.1 hxM
      exact Or.inr ⟨F, mem_forest.2 (Or.inl hF), hxF⟩
    · exact Or.inr ⟨{x}, mem_forest.2 (Or.inr ⟨x, hx, hxM, rfl⟩), mem_singleton_self x⟩
  · intro F hF
    rcases mem_forest.1 hF with hF | ⟨x, -, -, rfl⟩
    · exact card_pos.1 (by rw [(hM2 F hF).1]; omega)
    · exact singleton_nonempty x
  · intro F hF G hG hFG
    rcases mem_forest.1 hF with hF | ⟨x, hx, hxM, rfl⟩ <;>
      rcases mem_forest.1 hG with hG | ⟨y, hy, hyM, rfl⟩
    · exact hMd F hF G hG hFG
    · exact disjoint_singleton_right.2 fun h => hyM (mem_biUnion.2 ⟨F, hF, h⟩)
    · exact disjoint_singleton_left.2 fun h => hxM (mem_biUnion.2 ⟨G, hG, h⟩)
    · exact disjoint_singleton.2 fun h => hFG (h ▸ rfl)
  · rw [restrict_eq_empty (fun _ _ => disjoint_empty_right _),
      restrict_eq_empty (fun _ _ => disjoint_empty_right _)]
  · intro F hF
    rw [restrict_of_card_le_two T' (htips ▸ (hsmall F hF).1) (hsmall F hF).2,
      restrict_of_card_le_two T (hsmall F hF).1 (hsmall F hF).2]
  · exact separated_forest T hM2 hMs
  · have := separated_forest T' (fun F hF => ⟨(hM2 F hF).1, htips ▸ (hM2 F hF).2⟩) hMs'
    rwa [← htips] at this
  · have hdisj : Disjoint M ((T.tips \ M.biUnion id).image singleton) := by
      rw [disjoint_left]
      intro F hF hF'
      obtain ⟨x, -, rfl⟩ := mem_image.1 hF'
      have := (hM2 _ hF).1
      simp at this
    rw [forest, card_union_of_disjoint hdisj, card_image_of_injective _ singleton_injective,
      card_sdiff_of_subset hUS, hU]
    have := card_le_card hUS
    omega

end Pieces

/-! ### The bound -/

open TreeTopology Pieces AF

/-- With `t` pieces of at most `2(h - 1)` tips in each tree and `(h - 1) t < n`, there is an
agreement forest of pairs and singletons with `n - m` parts, where `t < 6 m` when `3 t² ≤ n`. -/
theorem exists_pairs {T T' : TreeTopology ι} (htips : T.tips = T'.tips) {t h : ℕ}
    (hh : 2 ≤ h) (hth : T.tips.card ≤ h * t) (hth' : (h - 1) * t < T.tips.card)
    (h3 : 3 * (t * t) ≤ T.tips.card) :
    ∃ M : Finset (Finset ι), t < 6 * M.card ∧ M.card ≤ T.tips.card ∧
      Within SPR (T.tips.card - M.card) T T' := by
  set n := T.tips.card with hn
  obtain ⟨Ps, hPS, hPc, hPd, hPs, hPn, hPsep⟩ := exists_pieces T hh
  obtain ⟨Qs, hQS, hQc, hQd, hQs, hQn, hQsep⟩ := exists_pieces T' hh
  rw [← htips] at hQS hQc hQn
  have hpt : Ps.card ≤ t := by
    by_contra hlt
    have : (t + 1) * h ≤ Ps.card * h := Nat.mul_le_mul_right h (by omega)
    nlinarith
  have hqt : Qs.card ≤ t := by
    by_contra hlt
    have : (t + 1) * h ≤ Qs.card * h := Nat.mul_le_mul_right h (by omega)
    nlinarith
  obtain ⟨M, hM1, hM2, hcount⟩ := exists_matching T.tips hPS hPc hQc hPd hQd
    (s := 2 * h - 2) (fun P hP => by have := hPs P hP; omega)
    (fun Q hQ => by have := hQs Q hQ; omega)
  -- the pairs of `M` lie in distinct pieces of both trees
  have hpiece : ∀ F ∈ M, ∀ G ∈ M, F ≠ G → ∃ P ∈ Ps, ∃ P' ∈ Ps, P ≠ P' ∧ F ⊆ P ∧ G ⊆ P' := by
    intro F hF G hG hFG
    obtain ⟨-, ⟨P, hP, hFP⟩, -⟩ := hM1 F hF
    obtain ⟨-, ⟨P', hP', hGP⟩, -⟩ := hM1 G hG
    refine ⟨P, hP, P', hP', fun he => hFG ((hM2 F hF G hG).1 P hP hFP (he ▸ hGP)), hFP, hGP⟩
  have hpiece' : ∀ F ∈ M, ∀ G ∈ M, F ≠ G → ∃ Q ∈ Qs, ∃ Q' ∈ Qs, Q ≠ Q' ∧ F ⊆ Q ∧ G ⊆ Q' := by
    intro F hF G hG hFG
    obtain ⟨-, -, ⟨Q, hQ, hFQ⟩⟩ := hM1 F hF
    obtain ⟨-, -, ⟨Q', hQ', hGQ⟩⟩ := hM1 G hG
    refine ⟨Q, hQ, Q', hQ', fun he => hFG ((hM2 F hF G hG).2 Q hQ hFQ (he ▸ hGQ)), hFQ, hGQ⟩
  have hne : ∀ F ∈ M, F.Nonempty := fun F hF => card_pos.1 (by rw [(hM1 F hF).1]; omega)
  have hsubT : ∀ F ∈ M, F ⊆ T.tips := fun F hF => by
    obtain ⟨-, ⟨P, hP, hFP⟩, -⟩ := hM1 F hF
    exact hFP.trans (hPS P hP)
  obtain ⟨hAF, hcard⟩ := isAF_pairs htips (M := M) (fun F hF => ⟨(hM1 F hF).1, hsubT F hF⟩)
    (fun F hF G hG hFG => by
      obtain ⟨P, hP, P', hP', hPP, hFP, hGP⟩ := hpiece F hF G hG hFG
      exact disjoint_of_subset_left hFP (disjoint_of_subset_right hGP (hPd P hP P' hP' hPP)))
    (fun F hF G hG hFG hFG' => by
      obtain ⟨P, hP, P', hP', hPP, hFP, hGP⟩ := hpiece F hF G hG hFG
      exact hPsep P hP P' hP' hPP F hFP G hGP (hne F hF) (hne G hG) hFG')
    (fun F hF G hG hFG hFG' => by
      obtain ⟨Q, hQ, Q', hQ', hQQ, hFQ, hGQ⟩ := hpiece' F hF G hG hFG
      exact hQsep Q hQ Q' hQ' hQQ F hFQ G hGQ (hne F hF) (hne G hG) hFG')
  have hMn : M.card ≤ n := by
    have : (M.biUnion id).card ≤ n :=
      card_le_card (biUnion_subset.2 fun F hF => hsubT F hF)
    rw [card_biUnion (t := id) fun F hF G hG hne' => by
      obtain ⟨P, hP, P', hP', hPP, hFP, hGP⟩ := hpiece F hF G hG hne'
      exact disjoint_of_subset_left hFP (disjoint_of_subset_right hGP (hPd P hP P' hP' hPP))]
      at this
    simp only [id] at this
    rw [sum_congr rfl fun F hF => (hM1 F hF).1] at this
    simp at this
    omega
  refine ⟨M, ?_, hMn, within_spr_of_isAF _ hAF hcard⟩
  -- the count
  have hpq : Ps.card * Qs.card ≤ t * t := Nat.mul_le_mul hpt hqt
  have hc : n ≤ t * t + 4 * (h - 1) * M.card := by
    have : 2 * (2 * h - 2) = 4 * (h - 1) := by omega
    rw [← this]
    omega
  by_contra hlt
  push Not at hlt
  have hM0 : 0 < M.card := by
    by_contra h0
    have : M.card = 0 := by omega
    rw [this] at hc
    have : 0 < n := by nlinarith
    nlinarith
  -- `t n ≤ t³ + 4 m (h - 1) t < t³ + 4 m n`, and `3 t³ ≤ t n`
  have e1 : t * n ≤ t * (t * t) + 4 * M.card * ((h - 1) * t) := by
    have := Nat.mul_le_mul_left t hc
    nlinarith
  have e2 : 4 * M.card * ((h - 1) * t) < 4 * M.card * n :=
    Nat.mul_lt_mul_of_pos_left hth' (by omega)
  have e3 : 3 * (t * (t * t)) ≤ t * n := by nlinarith
  have e4 : 6 * M.card * n ≤ t * n := Nat.mul_le_mul_right n hlt
  nlinarith

/-- **Two rooted topologies on the same `n ≥ 1` tips are joined by fewer than `n - √n / (6√3)`
subtree prune and regrafts** (Atkins and McDiarmid 2019). -/
@[cites ding2011 atkins2019
  "the rooted SPR diameter is `n - Θ(√n)`; at most `n - √n/(6√3)` moves"
  "the explicit constant of Atkins and McDiarmid (pieces of each tree, a matching of pairs of \
  tips sharing a piece in both); only the upper bound"]
theorem spr_diameter_sqrt {T T' : TreeTopology ι} (h : T.tips = T'.tips)
    (hn : 1 ≤ T.tips.card) :
    ∃ k : ℕ, (k : ℝ) < T.tips.card - √(T.tips.card : ℝ) / (6 * √3) ∧ Within SPR k T T' := by
  set n := T.tips.card with hn_def
  have hs3 : (1 : ℝ) < 6 * √3 := by
    have : (1 : ℝ) ≤ √3 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  by_cases hsmall : n < 3
  · refine ⟨n - 2, ?_, spr_diameter h⟩
    have hk : n - 2 = 0 := by omega
    rw [hk, Nat.cast_zero, sub_pos]
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : √(n : ℝ) ≤ n := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  -- `t = ⌊√(n/3)⌋` pieces of at most `2 ⌈n / t⌉ - 2` tips
  set t := Nat.sqrt (n / 3) with ht_def
  have ht1 : 1 ≤ t := Nat.sqrt_pos.2 (by omega)
  have htt : t * t ≤ n / 3 := Nat.sqrt_le (n / 3)
  have htt' : n / 3 < (t + 1) * (t + 1) := Nat.lt_succ_sqrt (n / 3)
  have h3 : 3 * (t * t) ≤ n := by omega
  have h3' : n < 3 * ((t + 1) * (t + 1)) := by omega
  set hc := (n - 1) / t + 1 with hc_def
  have hc1 : (n - 1) / t * t ≤ n - 1 := Nat.div_mul_le_self _ _
  have hc2 : n - 1 < (n - 1) / t * t + t := Nat.lt_div_mul_add (by omega)
  have htn : t ≤ n - 1 := by have := Nat.le_mul_self t; omega
  have hc3 : 1 ≤ (n - 1) / t := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  obtain ⟨M, h6, hMn, hW⟩ := exists_pairs (h := hc) h (by omega)
    (by rw [hc_def, add_mul, one_mul]; omega)
    (by rw [hc_def, Nat.add_sub_cancel]; omega) h3
  refine ⟨n - M.card, ?_, hW⟩
  rw [Nat.cast_sub hMn]
  have hm : (n : ℝ) < 3 * (6 * M.card) ^ 2 := by
    have : n < 3 * ((6 * M.card) * (6 * M.card)) := by nlinarith
    exact_mod_cast (by nlinarith : n < 3 * (6 * M.card) ^ 2)
  have hsqrt : √(n : ℝ) < 6 * √3 * M.card := by
    have := Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hm
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity), ← mul_assoc,
      mul_comm (√3) 6] at this
  have : √(n : ℝ) / (6 * √3) < M.card := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

end PhyloLean
