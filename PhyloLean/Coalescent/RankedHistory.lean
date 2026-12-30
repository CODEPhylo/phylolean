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

The proof that a history builds a ranked tree uses the coalescent with contemporaneous tips: the
history has a positive probability (`history_prob_prior`), so some positive clocks have it, and
the finished run of positive clocks is a ranked tree with the interior vertices of its history
(`exists_rankedOfGen_run`).
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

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

end PhyloLean
