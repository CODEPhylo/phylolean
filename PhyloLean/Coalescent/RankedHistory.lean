import PhyloLean.Coalescent.RankHeights
import PhyloLean.Coalescent.TreeDensity

/-!
# Ranked trees and histories correspond one to one

A history is the sequence of the pairs of lineages merged, in order. Each ranked tree on all the
tips is built by one possible history from the single tips (`historyOf`), and here each possible
history of `n - 1` merges from the single tips builds a ranked tree: a sequence of merges, each of
a pair of the lineages present, is a ranked tree, and the other way round.

| Object | Meaning |
|---|---|
| `Histories ι` | the possible histories of `n - 1` merges from the single tips |
| `rankedHistoryEquiv` | the ranked trees on all the tips are the histories, by `historyOf` |

| Theorem | Statement |
|---|---|
| `exists_ranked_of_history` | **every possible history of `n - 1` merges from the single tips builds a ranked tree on all the tips** |
| `rankedHistoryEquiv_symm_rankedClusters` | the ranked tree of a history has the ranked interior vertices of the history |
| `card_add_one_le_insideCount` | **the merges of a history within a set of tips are fewer than the tips of the set** |

The proof that a history builds a ranked tree uses the coalescent with contemporaneous tips: the
history has a positive probability (`history_prob_prior`), so some positive clocks have it, and
the finished run of positive clocks is a ranked tree with the interior vertices of its history
(`exists_rankedOfGen_run`).
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Every possible history of `n - 1` merges from the single tips builds a ranked tree on all
the tips.** -/
theorem exists_ranked_of_history (hn : 1 ≤ Fintype.card ι) (L : List (Sym2 (Finset ι)))
    (hL : IsHistory (singletons ι) L) (hlen : L.length = Fintype.card ι - 1) :
    ∃ r : RankedTree ι, r.tips = Finset.univ ∧ r.rankedClusters = clustersOfHistory L := by
  classical
  set μ := Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι))
  set S := {E : Fin (Fintype.card ι - 1) → Sym2 (Finset ι) → ℝ |
    history (OrderIso.refl ℝ) (Fintype.card ι - 1) (singletons ι) (startGen fun _ : ι => (0 : ℝ))
      0 E = L}
  have hS : μ S ≠ 0 := by
    rw [history_prob_prior (Λ := OrderIso.refl ℝ) (fun _ : ι => (0 : ℝ)) 0 (fun _ _ => rfl) hn L
      hL hlen]
    exact ENNReal.inv_ne_zero.2 (ENNReal.prod_ne_top fun j _ => ENNReal.natCast_ne_top _)
  have hpos : μ {E : Fin (Fintype.card ι - 1) → Sym2 (Finset ι) → ℝ | ∀ i p, 0 < E i p}ᶜ = 0 :=
    ae_pos_pi (Fintype.card ι - 1) (Sym2 (Finset ι))
  obtain ⟨E, hES, hE⟩ := nonempty_of_measure_ne_zero ((measure_inter_conull hpos).trans_ne hS)
  obtain ⟨r, hr, hrc⟩ := exists_rankedOfGen_run (Λ := OrderIso.refl ℝ) (fun _ : ι => (0 : ℝ)) 0
    hn E hE
  exact ⟨r, hr, by rw [hrc, hES]⟩

/-- The possible histories of `n - 1` merges from the single tips. -/
abbrev Histories (ι : Type*) [Fintype ι] [DecidableEq ι] : Type _ :=
  {L : List (Sym2 (Finset ι)) // IsHistory (singletons ι) L ∧ L.length = Fintype.card ι - 1}

/-- **The ranked trees on all the tips are the possible histories of `n - 1` merges from the
single tips**: a ranked tree goes to the history that builds it. -/
noncomputable def rankedHistoryEquiv [Nonempty ι] : RankedTrees ι ≃ Histories ι where
  toFun τ := ⟨historyOf τ.1, (historyOf_spec τ.1 τ.2).1, (historyOf_spec τ.1 τ.2).2.1⟩
  invFun L := ⟨(exists_ranked_of_history Fintype.card_pos L.1 L.2.1 L.2.2).choose,
    (exists_ranked_of_history Fintype.card_pos L.1 L.2.1 L.2.2).choose_spec.1⟩
  left_inv τ := by
    have h := (exists_ranked_of_history Fintype.card_pos (historyOf τ.1)
      (historyOf_spec τ.1 τ.2).1 (historyOf_spec τ.1 τ.2).2.1).choose_spec
    refine Subtype.ext (RankedTree.ext_rankedClusters ?_ ?_)
    · exact h.1.trans τ.2.symm
    · exact h.2.trans (historyOf_spec τ.1 τ.2).2.2.symm
  right_inv L := by
    have h := (exists_ranked_of_history Fintype.card_pos L.1 L.2.1 L.2.2).choose_spec
    refine Subtype.ext (history_eq_of_clustersOfHistory_eq valid_singletons
      (historyOf_spec _ h.1).1 L.2.1 ((historyOf_spec _ h.1).2.1.trans L.2.2.symm) ?_)
    exact (historyOf_spec _ h.1).2.2.symm.trans h.2

@[simp] theorem rankedHistoryEquiv_apply [Nonempty ι] (τ : RankedTrees ι) :
    (rankedHistoryEquiv τ).1 = historyOf τ.1 := rfl

/-- The ranked tree of a history has the ranked interior vertices of the history. -/
theorem rankedHistoryEquiv_symm_rankedClusters [Nonempty ι] (L : Histories ι) :
    (rankedHistoryEquiv.symm L).1.rankedClusters = clustersOfHistory L.1 :=
  (exists_ranked_of_history Fintype.card_pos L.1 L.2.1 L.2.2).choose_spec.2

/-! ### Merges within a set of tips -/

/-- The number of the blocks of `𝒜` within the set of tips `S`. -/
def insideCount (S : Finset ι) (𝒜 : Finset (Finset ι)) : ℕ := (𝒜.filter (· ⊆ S)).card

theorem insideCount_singletons (S : Finset ι) : insideCount S (singletons ι) = S.card := by
  unfold insideCount singletons
  have : (Finset.univ.image fun i : ι => ({i} : Finset ι)).filter (· ⊆ S)
      = S.image fun i : ι => ({i} : Finset ι) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, Finset.singleton_subset_iff.1 h, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, Finset.singleton_subset_iff.2 hi⟩
  rw [this, Finset.card_image_of_injective _ Finset.singleton_injective]

/-- A merge does not add to the blocks within `S`, and a merge within `S` of two of at least two
blocks within `S` takes one away. -/
theorem insideCount_mergePair (S : Finset ι) {𝒜 : Finset (Finset ι)} {p : Sym2 (Finset ι)}
    (hp : IsPair 𝒜 p) :
    insideCount S (mergePair 𝒜 p) ≤ insideCount S 𝒜 ∧
      (pairUnion p ⊆ S → insideCount S (mergePair 𝒜 p) + 1 ≤ insideCount S 𝒜 ∧
        2 ≤ insideCount S 𝒜) := by
  induction p using Sym2.ind with
  | _ X Y =>
    obtain ⟨hd, hmem⟩ := hp
    have hXY : X ≠ Y := fun h => hd (Sym2.mk_isDiag_iff.2 h)
    have hX : X ∈ 𝒜 := hmem X (Sym2.mem_mk_left X Y)
    have hY : Y ∈ 𝒜 := hmem Y (Sym2.mem_mk_right X Y)
    simp only [mergePair_mk, pairUnion_mk, mergeBlocks, insideCount]
    have hsub : ((𝒜.erase X).erase Y).filter (· ⊆ S) ⊆ 𝒜.filter (· ⊆ S) :=
      Finset.filter_subset_filter _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have key : X ∪ Y ⊆ S → ((insert (X ∪ Y) ((𝒜.erase X).erase Y)).filter (· ⊆ S)).card + 1
        ≤ (𝒜.filter (· ⊆ S)).card ∧ 2 ≤ (𝒜.filter (· ⊆ S)).card := by
      intro hS
      have hXS : X ⊆ S := Finset.union_subset_left hS
      have hYS : Y ⊆ S := Finset.union_subset_right hS
      have hXf : X ∈ 𝒜.filter (· ⊆ S) := Finset.mem_filter.2 ⟨hX, hXS⟩
      have hYf : Y ∈ (𝒜.filter (· ⊆ S)).erase X :=
        Finset.mem_erase.2 ⟨hXY.symm, Finset.mem_filter.2 ⟨hY, hYS⟩⟩
      have h2 : 2 ≤ (𝒜.filter (· ⊆ S)).card :=
        Finset.one_lt_card.2 ⟨X, hXf, Y, Finset.mem_of_mem_erase hYf, hXY⟩
      have he : ((𝒜.erase X).erase Y).filter (· ⊆ S)
          = ((𝒜.filter (· ⊆ S)).erase X).erase Y := by
        rw [Finset.filter_erase, Finset.filter_erase]
      have hc : (((𝒜.erase X).erase Y).filter (· ⊆ S)).card + 2 = (𝒜.filter (· ⊆ S)).card := by
        rw [he, Finset.card_erase_of_mem hYf, Finset.card_erase_of_mem hXf]; omega
      have hi : ((insert (X ∪ Y) ((𝒜.erase X).erase Y)).filter (· ⊆ S)).card
          ≤ (((𝒜.erase X).erase Y).filter (· ⊆ S)).card + 1 := by
        rw [Finset.filter_insert, if_pos hS]
        exact Finset.card_insert_le _ _
      exact ⟨by omega, h2⟩
    refine ⟨?_, key⟩
    by_cases hS : X ∪ Y ⊆ S
    · have := (key hS).1; omega
    · rw [Finset.filter_insert, if_neg hS]
      exact Finset.card_le_card hsub

/-- **The merges of a history within a set of tips are fewer than the tips of the set**: if the
merges at the steps `J` of a possible history from the blocks `𝒜` are each within `S`, then
`|J| + 1` is at most the number of the blocks of `𝒜` within `S`. -/
theorem card_add_one_le_insideCount (S : Finset ι) : ∀ (L : List (Sym2 (Finset ι)))
    (𝒜 : Finset (Finset ι)), IsHistory 𝒜 L → ∀ J : Finset ℕ,
    (∀ j ∈ J, ∃ p, L[j]? = some p ∧ pairUnion p ⊆ S) → J.Nonempty →
    J.card + 1 ≤ insideCount S 𝒜
  | [], _, _, J, hJ, ⟨j, hj⟩ => by
    obtain ⟨p, hp, -⟩ := hJ j hj
    simp at hp
  | p :: L, 𝒜, hL, J, hJ, hne => by
    obtain ⟨hp, hL'⟩ := hL
    obtain ⟨hle, hlt⟩ := insideCount_mergePair S hp
    set J' := (J.filter (0 < ·)).image Nat.pred with hJ'
    have hcard' : J'.card = (J.filter (0 < ·)).card := by
      refine Finset.card_image_of_injOn fun a ha b hb h => ?_
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      simp only [Nat.pred_eq_sub_one] at h
      omega
    have hJ'p : ∀ j ∈ J', ∃ q, L[j]? = some q ∧ pairUnion q ⊆ S := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨hiJ, hi0⟩ := Finset.mem_filter.1 hi
      obtain ⟨q, hq, hqS⟩ := hJ i hiJ
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      exact ⟨q, by simpa using hq, hqS⟩
    have hsplit : J.card = (J.filter (0 < ·)).card + (J.filter fun j => ¬ 0 < j).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hzero : (J.filter fun j => ¬ 0 < j).card ≤ if 0 ∈ J then 1 else 0 := by
      by_cases h0 : 0 ∈ J
      · rw [if_pos h0]
        refine (Finset.card_le_card (t := {0}) fun j hj => ?_).trans (by simp)
        have := (Finset.mem_filter.1 hj).2
        simp only [Finset.mem_singleton]; omega
      · rw [if_neg h0]
        refine le_of_eq (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j hj => ?_))
        have : j ≠ 0 := fun h => h0 (h ▸ hj)
        omega
    by_cases hJ'e : J'.Nonempty
    · have ih := card_add_one_le_insideCount S L (mergePair 𝒜 p) hL' J' hJ'p hJ'e
      by_cases h0 : 0 ∈ J
      · obtain ⟨q, hq, hqS⟩ := hJ 0 h0
        have : q = p := by simpa using hq.symm
        subst this
        have := (hlt hqS).1
        rw [if_pos h0] at hzero; omega
      · rw [if_neg h0] at hzero; omega
    · have h0card : J'.card = 0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hJ'e)
      have h0 : 0 ∈ J := by
        by_contra h0
        rw [if_neg h0] at hzero
        have : J.card = 0 := by omega
        exact hne.ne_empty (Finset.card_eq_zero.1 this)
      obtain ⟨q, hq, hqS⟩ := hJ 0 h0
      have : q = p := by simpa using hq.symm
      subst this
      have := (hlt hqS).2
      rw [if_pos h0] at hzero; omega

end PhyloLean
