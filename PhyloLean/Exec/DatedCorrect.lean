import PhyloLean.Exec.DensityCorrect
import PhyloLean.Coalescent.Support
import PhyloLean.Spec.Display

/-!
# The coalescent with dated tips, as a program

`logCoalescentDated θ t` (`Exec/Density.lean`) reads the sampling ages off the leaves of `t`. Over
`ℝ`, on a well-formed tree on all the tips with distinct node heights and nonnegative sampling ages,
it is the logarithm of the density of PhyloSpec's `Coalescent(populationSize = θ, taxa)` with those
sampling ages. The density is not zero there (`treeDens_tree_ne_zero`), so the statement holds with
no hypothesis on it.

| Theorem | Statement |
|---|---|
| `leafHeights_eq_map` | the leaf heights are the diagonal of the matrix of heights, tip by tip |
| `eventTimes_eq_sort` | `eventTimes t` is `0`, the sampling ages and the heights, sorted without repeats |
| `lineagesAt_eq` | `lineagesAt t u` is `lineagesAfter s x u` |
| `intervalSum_eq` | `intervalSum t (eventTimes t)` is `∑_{i<m} C(k_i, 2) (τ_{i+1} - τ_i)` |
| `treeDens_dated_eq` | `treeDens θ s 0` is `exp (logCoalescentDated θ t)`, `s` the leaf heights |
| `coalescent_dated_dens_eq` | the same for the binding `Spec.coalescent s` |
-/

open Finset MeasureTheory
open scoped ENNReal Nat

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

namespace HTree

variable {ι : Type} [DecidableEq ι]

/-! ### Sorted lists without repeats -/

theorem mem_dedupSorted : ∀ {l : List ℝ} {a : ℝ}, a ∈ dedupSorted l ↔ a ∈ l
  | [], _ => Iff.rfl
  | [_], _ => Iff.rfl
  | b :: c :: l, a => by
    unfold dedupSorted
    by_cases h : ExpLog.beq b c = true
    · rw [if_pos h, mem_dedupSorted]
      have hbc : b = c := by simpa [ExpLog.beq] using h
      subst hbc
      simp
    · rw [if_neg h, List.mem_cons, mem_dedupSorted, List.mem_cons (l := c :: l)]

theorem pairwise_dedupSorted : ∀ {l : List ℝ}, l.Pairwise (· ≤ ·) →
    (dedupSorted l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | b :: c :: l, h => by
    unfold dedupSorted
    have h' : (c :: l).Pairwise (· ≤ ·) := (List.pairwise_cons.1 h).2
    by_cases hbc : ExpLog.beq b c = true
    · rw [if_pos hbc]; exact pairwise_dedupSorted h'
    · rw [if_neg hbc]
      have hne : b ≠ c := by simpa [ExpLog.beq] using hbc
      have hb : ∀ y ∈ c :: l, b ≤ y := (List.pairwise_cons.1 h).1
      have hc : ∀ y ∈ l, c ≤ y := (List.pairwise_cons.1 h').1
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, pairwise_dedupSorted h'⟩
      rw [mem_dedupSorted] at hy
      have hbc' : b < c := lt_of_le_of_ne (hb c List.mem_cons_self) hne
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hbc'
      · exact hbc'.trans_le (hc y hy)

/-! ### The leaves -/

theorem length_tips (t : HTree ℝ ι) : (tips t).length = leafCount t := by
  induction t with
  | leaf => rfl
  | node h l r ihl ihr => simp [tips, leafCount, ihl, ihr]

theorem nodup_tips {t : HTree ℝ ι} (hw : WF t) : (tips t).Nodup := by
  have hc := OrientedTimeTree.card_tips hw
  rw [show (toOriented t).tips = tipSet t from rfl, tipSet_eq, leafCount_toOriented,
    ← length_tips] at hc
  exact Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 hc)

theorem gen_leaf (i : ι) (u : ℝ) : gen (leaf i u) i i = u := by
  simp [gen, toOriented, OrientedTimeTree.toGen]

/-- **The leaf heights are the sampling ages read off the matrix of heights, tip by tip.** -/
theorem leafHeights_eq_map {t : HTree ℝ ι} (hw : WF t) :
    leafHeights t = (tips t).map fun a => gen t a a := by
  induction t with
  | leaf i u => simp [leafHeights, tips, gen_leaf]
  | node h l r ihl ihr =>
    obtain ⟨hd, -, -, hl, hr⟩ := wf_node.1 hw
    simp only [leafHeights, tips, List.map_append, ihl hl, ihr hr]
    congr 1
    · refine List.map_congr_left fun a ha => ?_
      have ha' : a ∈ tipSet l := mem_tipSet.2 ha
      exact (gen_left h r ha' ha').symm
    · refine List.map_congr_left fun a ha => ?_
      have ha' : a ∈ tipSet r := mem_tipSet.2 ha
      exact (gen_right h hd ha' ha').symm

/-! ### Counting -/

/-- On a list without repeats that lists every element, the entries with a property are as many
as the elements with it. -/
theorem length_filter_eq_card {β : Type*} [Fintype β] [DecidableEq β] {l : List β} (hl : l.Nodup)
    (hu : l.toFinset = Finset.univ) (p : β → Bool) :
    (l.filter p).length = (Finset.univ.filter fun b => p b = true).card := by
  rw [← List.toFinset_card_of_nodup (hl.filter p), List.toFinset_filter, hu]

section Rank

variable [Fintype ι]

/-- The sampling ages: the heights of the leaves. -/
noncomputable abbrev ages (t : HTree ℝ ι) : ι → ℝ := fun a => gen t a a

/-- The heights in order of rank. -/
noncomputable abbrev xs (t : HTree ℝ ι) : Fin (Fintype.card ι - 1) → ℝ :=
  rankHeights (gen t) (Fintype.card ι - 1)

theorem countLe_leafHeights {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ) (u : ℝ) :
    countLe u (leafHeights t) = (Finset.univ.filter fun a => ages t a ≤ u).card := by
  unfold countLe
  rw [leafHeights_eq_map hw, List.filter_map, List.length_map,
    length_filter_eq_card (nodup_tips hw) (by rw [← tipSet_eq]; exact ht)]
  simp [ExpLog.ble]

theorem countLe_nodeHeights {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (u : ℝ) :
    countLe u (nodeHeights t) = (Finset.univ.filter fun j => xs t j ≤ u).card := by
  unfold countLe
  rw [← List.countP_eq_length_filter, ← (sortedHeights_perm t).countP_eq,
    sortedHeights_eq_ofFn hw ht hd, List.countP_eq_length_filter, List.ofFn_eq_map,
    List.filter_map, List.length_map,
    length_filter_eq_card (List.nodup_finRange _) (by ext; simp)]
  simp [ExpLog.ble]

theorem lineagesAt_eq {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (u : ℝ) :
    lineagesAt t u = lineagesAfter (ages t) (xs t) u := by
  unfold lineagesAt lineagesAfter
  rw [countLe_leafHeights hw ht, countLe_nodeHeights hw ht hd]

/-! ### The events -/

theorem toFinset_leafHeights {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ) :
    (leafHeights t).toFinset = Finset.univ.image (ages t) := by
  rw [leafHeights_eq_map hw]
  ext v
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, -, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_, rfl⟩
    rw [← mem_tipSet, ht]; exact Finset.mem_univ a

theorem toFinset_nodeHeights_eq {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) :
    (nodeHeights t).toFinset = Finset.univ.image (xs t) := by
  rw [← List.toFinset_eq_of_perm _ _ (sortedHeights_perm t), sortedHeights_eq_ofFn hw ht hd]
  ext h
  simp [List.mem_ofFn]

/-- **`eventTimes t` is `0`, the sampling ages and the heights in order of rank, sorted without
repeats.** -/
theorem eventTimes_eq_sort {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) :
    eventTimes t = (eventPoints (ages t) (xs t)).sort (· ≤ ·) := by
  set M := (0 :: (leafHeights t ++ nodeHeights t)).mergeSort ExpLog.ble
  have hM : M.Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
      (fun a b => by simpa using le_total a b) (0 :: (leafHeights t ++ nodeHeights t))
    simp only [decide_eq_true_eq] at this
    exact this
  have hE : (eventTimes t).Pairwise (· < ·) := pairwise_dedupSorted hM
  have hS : ((eventPoints (ages t) (xs t)).sort (· ≤ ·)).Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ (· ≤ ·)).and (Finset.sort_nodup _ (· ≤ ·))).imp
      fun h => lt_of_le_of_ne h.1 h.2
  have hfin : (eventTimes t).toFinset = eventPoints (ages t) (xs t) := by
    ext v
    rw [List.mem_toFinset, eventTimes, mem_dedupSorted, List.mem_mergeSort, eventPoints,
      Finset.mem_insert, Finset.mem_union, ← toFinset_leafHeights hw ht,
      ← toFinset_nodeHeights_eq hw ht hd, List.mem_toFinset, List.mem_toFinset, List.mem_cons,
      List.mem_append]
  have hperm : (eventTimes t).Perm ((eventPoints (ages t) (xs t)).sort (· ≤ ·)) :=
    List.perm_of_nodup_nodup_toFinset_eq (hE.imp ne_of_lt) (hS.imp ne_of_lt)
      (by rw [hfin, Finset.sort_toFinset])
  exact List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hE.imp le_of_lt) (hS.imp le_of_lt) hperm

/-! ### The sum over the intervals -/

theorem intervalSum_eq_sum (t : HTree ℝ ι) : ∀ L : List ℝ,
    intervalSum t L = ∑ i ∈ Finset.range (L.length - 1),
      (((lineagesAt t (L.getD i 0)).choose 2 : ℕ) : ℝ) * (L.getD (i + 1) 0 - L.getD i 0)
  | [] => by simp [intervalSum]
  | [_] => by simp [intervalSum]
  | a :: b :: l => by
    rw [intervalSum, intervalSum_eq_sum t (b :: l)]
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ', Nat.choose_two_right, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rfl

/-- **`intervalSum t (eventTimes t)` is `∑_{i<m} C(k_i, 2) (τ_{i+1} - τ_i)`.** -/
theorem intervalSum_eq {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) :
    intervalSum t (eventTimes t) = ∑ i ∈ Finset.range (eventCount (ages t) (xs t)),
      ((intervalLineages (ages t) (xs t) i).choose 2 : ℝ) *
        (eventTime (ages t) (xs t) (i + 1) - eventTime (ages t) (xs t) i) := by
  rw [intervalSum_eq_sum, eventTimes_eq_sort hw ht hd, length_sort_eventPoints, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lineagesAt_eq hw ht hd]
  rfl

/-! ### The density -/

variable [Nonempty ι]

/-- **`logCoalescentDated` is the log-density of PhyloSpec's `Coalescent(populationSize = θ,
taxa)` with the sampling ages the heights of the leaves**: on a well-formed tree on all the tips
with distinct node heights and nonnegative leaf heights, `treeDens θ s 0` is
`exp (logCoalescentDated θ t)`, `s a` the height of the leaf of `a`. -/
theorem treeDens_dated_eq {θ : ℝ} (hθ : 0 < θ) {t : HTree ℝ ι} (hw : WF t)
    (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hs : ∀ a, 0 ≤ ages t a) :
    treeDens θ (ages t) 0 (toTime t hw) = ENNReal.ofReal (Real.exp (logCoalescentDated θ t)) := by
  have hne := treeDens_tree_ne_zero hθ (toTime t hw) ht hd hs
  rw [treeDens_eq_intervals hθ hs _ hne]
  congr 1
  unfold logCoalescentDated
  rw [show rankHeights (toTime t hw).toGen (Fintype.card ι - 1) = xs t from rfl,
    ← intervalSum_eq hw ht hd, leafCount_eq_card hw ht]
  simp only [ExpLog.log, ExpLog.ofNat]
  rw [Real.exp_add, ← Real.log_pow, Real.exp_neg (Real.log _), Real.exp_log (pow_pos hθ _),
    show -(intervalSum t (eventTimes t) / θ) = -(1 / θ * intervalSum t (eventTimes t)) by ring,
    one_div]

/-- **The density of the binding of `Coalescent(populationSize = θ, taxa)`** with the sampling
ages `s` the heights of the leaves of `t`, at `t`, is `exp (logCoalescentDated θ t)`. -/
theorem coalescent_dated_dens_eq (θ : Spec.PositiveReal) (s : ι → Spec.NonNegativeReal)
    {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hs : ∀ a, (s a : ℝ) = gen t a a) :
    (Spec.coalescent s).dens θ (toTime t hw)
      = ENNReal.ofReal (Real.exp (logCoalescentDated θ.1 t)) := by
  have he : (fun a => (s a : ℝ)) = ages t := funext hs
  show treeDens θ.1 (fun a => (s a : ℝ)) 0 (toTime t hw) = _
  rw [he]
  exact treeDens_dated_eq θ.2 hw ht hd fun a => by rw [ages, ← hs a]; exact (s a).2

end Rank

end HTree

end PhyloLean
