import PhyloLean.Exec.Completion
import PhyloLean.Exec.PopCorrect
import PhyloLean.Coalescent.PopulationForward
import PhyloLean.Coalescent.PopulationCompletion

/-!
# The probability of completion, as a program: correctness

`completionProb c us` (`Exec/Completion.lean`) is, over the real numbers, the probability
`Z = popNorm f s 0` that the coalescent with the population size `f` completes, when the intensity
of `f` has the finite limit `c` and `us` are the intensities of the sampling ages
(`popNorm_eq_completionProb`). It is the forward computation `forwardZ`
(`Coalescent/PopulationForward.lean`) on lists, with the transition probabilities of the number of
lineages in their closed form (`deathTrans_eq_deathP`).

So the density of the binding of `Coalescent(exponentialPopulationFunction(populationSize,
growthRate), taxa)` at a growth rate `g < 0` is `exp (logExponentialCoalescentNeg N₀ g t)`
(`exponentialCoalescent_dens_eq_of_neg`): the coalescent's density divided by `Z`.
-/

open Finset MeasureTheory
open scoped ENNReal Nat

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

/-! ### Lists -/

theorem sum_map_range (f : ℕ → ℝ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ c ∈ Finset.range m, f c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem getD_map_range (f : ℕ → ℝ) (n i : ℕ) :
    ((List.range n).map f).getD i 0 = if i < n then f i else 0 := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp
  · rw [List.getElem?_eq_none (by simpa using not_lt.1 h)]
    rfl

theorem getD_snoc (l : List ℝ) (a : ℝ) (i : ℕ) :
    (l ++ [a]).getD i 0 = if i < l.length then l.getD i 0 else if i = l.length then a else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split_ifs with h h'
  · rw [List.getElem?_append_left h]
  · subst h'
    simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

/-- A list of numbers as a vector of probabilities indexed by the natural numbers. -/
noncomputable def vec (v : List ℝ) : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (v.getD k 0)

theorem vec_eq_zero {v : List ℝ} {k : ℕ} (hk : v.length ≤ k) : vec v k = 0 := by
  unfold vec
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
  simp

/-- A sum against a vector of probabilities given by a list is a finite sum. -/
theorem tsum_vec_mul {v : List ℝ} (hv : ∀ k, 0 ≤ v.getD k 0) {g : ℕ → ℝ≥0∞} {G : ℕ → ℝ}
    (hG : ∀ k, 0 ≤ G k) (hg : ∀ k, k < v.length → g k = ENNReal.ofReal (G k)) :
    ∑' k, vec v k * g k
      = ENNReal.ofReal (sumL ((List.range v.length).map fun k => v.getD k 0 * G k)) := by
  rw [tsum_eq_sum (s := Finset.range v.length) fun k hk => by
    rw [vec_eq_zero (by simpa using hk), zero_mul], sumL_eq, sum_map_range,
    ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hv k) (hG k)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hg k (Finset.mem_range.1 hk), vec, ENNReal.ofReal_mul (hv k)]

/-! ### The transition probabilities -/

theorem chooseTwo_eq (k : ℕ) : (chooseTwo k : ℝ) = (k.choose 2 : ℝ) := by
  unfold chooseTwo
  rw [Nat.choose_two_right]
  rfl

/-- **The rows of coefficients are the coefficients of the closed form.** -/
theorem getD_deathCoefRow (j : ℕ) : ∀ k i, (deathCoefRow j k : List ℝ).getD i 0 = deathCoef j k i
  | 0, i => by
    rw [deathCoef, deathCoefRow]
    cases i with
    | zero => simp
    | succ i => simp
  | k + 1, i => by
    rw [deathCoef, deathCoefRow]
    by_cases h1 : k + 1 < j
    · rw [if_pos h1, if_pos h1]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    by_cases h2 : k + 1 = j
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
      rw [getD_map_range]
      split_ifs <;> first | rfl | omega
    rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
    unfold closeRow scaleRow
    rw [getD_snoc, List.length_map, List.length_range]
    by_cases h3 : i < k + 1
    · rw [if_pos h3, if_pos h3, getD_map_range, if_pos h3, chooseTwo_eq, chooseTwo_eq,
        getD_deathCoefRow j k i]
    by_cases h4 : i = k + 1
    · rw [if_neg h3, if_pos h4, if_neg h3, if_pos h4, sumL_eq, sum_map_range]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [chooseTwo_eq, chooseTwo_eq, getD_deathCoefRow j k l]
    · rw [if_neg h3, if_neg h4, if_neg h3, if_neg h4]

theorem deathP_eq_deathFormula {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (Δ : ℝ) :
    deathP k j Δ = deathFormula j k Δ := by
  unfold deathP deathFormula rowSum
  rw [if_neg (by omega), if_neg (by omega), sumL_eq, sum_map_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_deathCoefRow, chooseTwo_eq]
  rfl

/-- From at least one lineage, the chain never reaches none. -/
theorem deathTrans_pos_zero : ∀ (k : ℕ) (t u : ℝ), deathTrans (k + 1) 0 t u = 0
  | 0, t, u => by rw [deathTrans_one, if_neg (by omega)]
  | k + 1, t, u => by
    rw [deathTrans_succ, if_neg (by omega), zero_add]
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) fun σ _ => by
      rw [deathTrans_pos_zero k σ u, mul_zero]]
    simp

/-- **The transition probabilities of the number of lineages are `deathP`**, for every `k` and
`j`. -/
theorem deathTrans_eq_deathP (k j : ℕ) {t u : ℝ} (htu : t ≤ u) :
    0 ≤ deathP k j (u - t) ∧ deathTrans k j t u = ENNReal.ofReal (deathP k j (u - t)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · cases k with
    | zero => simp [deathP, deathTrans_zero]
    | succ k => simp [deathP, deathTrans_pos_zero]
  · rcases lt_or_ge k j with h | h
    · rw [deathTrans_eq_zero_of_lt k j t u h]
      have : deathP k j (u - t) = 0 := by
        unfold deathP
        rw [if_neg (by omega), if_pos h]
      rw [this]
      simp
    · rw [deathP_eq_deathFormula hj h]
      exact ⟨(deathTrans_eq_deathFormula hj k h).1 _ (sub_nonneg.2 htu),
        (deathTrans_eq_deathFormula hj k h).2 t u htu⟩

/-! ### The forward computation -/

theorem getD_advanceX (Δ : ℝ) (m : ℕ) (v : List ℝ) (j : ℕ) :
    (advanceX Δ m v).getD j 0
      = if m ≤ j then sumL ((List.range v.length).map fun k => v.getD k 0 * deathP k (j - m) Δ)
        else 0 := by
  unfold advanceX
  rw [getD_map_range]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · rw [sumL_eq, sum_map_range]
    refine (Finset.sum_eq_zero fun k hk => ?_).symm
    have hk' := Finset.mem_range.1 hk
    have : deathP k (j - m) Δ = 0 := by
      unfold deathP
      rw [if_neg (by omega), if_pos (by omega)]
    rw [this, mul_zero]
  · rfl

/-- **`advanceX` is `advance`**: on a vector of nonnegative numbers, over `t ≤ u`. -/
theorem advance_vec {t u : ℝ} (htu : t ≤ u) (m : ℕ) {v : List ℝ} (hv : ∀ k, 0 ≤ v.getD k 0) :
    (∀ j, 0 ≤ (advanceX (u - t) m v).getD j 0)
      ∧ advance t u m (vec v) = vec (advanceX (u - t) m v) := by
  have hnn : ∀ j, 0 ≤ sumL ((List.range v.length).map fun k =>
      v.getD k 0 * deathP k (j - m) (u - t)) := fun j => by
    rw [sumL_eq, sum_map_range]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hv k) (deathTrans_eq_deathP k _ htu).1
  refine ⟨fun j => ?_, funext fun j => ?_⟩
  · rw [getD_advanceX]
    split_ifs
    exacts [hnn j, le_rfl]
  · rw [advance, vec, getD_advanceX]
    split_ifs with h
    · exact tsum_vec_mul hv (fun k => (deathTrans_eq_deathP k _ htu).1)
        fun k _ => (deathTrans_eq_deathP k _ htu).2
    · simp

theorem decide_lt_eq_not_ble (u x : ℝ) : decide (u < x) = !(ExpLog.ble x u) := by
  simp only [ExpLog.ble]
  rcases le_or_gt x u with h | h
  · simp [h, not_lt.2 h]
  · simp [h, not_le.2 h]

theorem minL_spec : ∀ (l : List ℝ) (a : ℝ), minL a l ∈ a :: l ∧ ∀ x ∈ a :: l, minL a l ≤ x
  | [], a => by simp [minL]
  | b :: l, a => by
    have hab : (if ExpLog.ble a b = true then a else b) = min a b := by
      simp only [ExpLog.ble, decide_eq_true_eq]
      rcases le_total a b with h | h
      · rw [if_pos h, min_eq_left h]
      · rcases eq_or_lt_of_le h with h' | h'
        · subst h'; simp
        · rw [if_neg (not_le.2 h'), min_eq_right h]
    rw [minL, hab]
    obtain ⟨hm, hle⟩ := minL_spec l (min a b)
    refine ⟨?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hm with h | h
      · rw [h]
        rcases min_choice a b with h' | h' <;> rw [h'] <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact (hle _ (List.mem_cons_self ..)).trans (min_le_left _ _)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact (hle _ (List.mem_cons_self ..)).trans (min_le_right _ _)
        · exact hle _ (List.mem_cons_of_mem _ hx)

theorem nextTime_coe (a : ℝ) (l : List ℝ) (hM : ((a :: l : List ℝ) : Multiset ℝ) ≠ 0) :
    nextTime ((a :: l : List ℝ) : Multiset ℝ) hM = minL a l := by
  obtain ⟨hm, hle⟩ := minL_spec l a
  refine le_antisymm (nextTime_le hM (Multiset.mem_coe.2 hm)) ?_
  exact Finset.le_min' _ _ _ fun y hy => hle y (Multiset.mem_coe.1 (Multiset.mem_toFinset.1 hy))

/-- **`completionFrom` is the forward computation `forwardZ`**, with the horizon `c > 0`, from a
vector of nonnegative numbers at `t ∈ [0, c]` and the tips to come at or after `t`. -/
theorem forwardZ_eq_completionFrom {c : ℝ} (hc : 0 < c) : ∀ (fuel : ℕ) (t : ℝ) (v xs : List ℝ),
    xs.length ≤ fuel → 0 ≤ t → t ≤ c → (∀ x ∈ xs, t ≤ x) → (∀ k, 0 ≤ v.getD k 0) →
    forwardZ (ENNReal.ofReal c) t (vec v) (xs : Multiset ℝ)
      = ENNReal.ofReal (completionFrom c fuel t v xs) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t v xs hlen ht htc _ hv
    obtain rfl : xs = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)
    rw [forwardZ, dif_pos Multiset.coe_nil, completionFrom]
    refine tsum_vec_mul hv (G := fun k => if k = 0 then 1 else deathP k 1 (c - t))
      (fun k => ?_) fun k _ => ?_
    · split_ifs
      exacts [zero_le_one, (deathTrans_eq_deathP k 1 htc).1]
    · unfold finalProb
      rw [if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc.le]
      split_ifs
      exacts [ENNReal.ofReal_one.symm, (deathTrans_eq_deathP k 1 htc).2]
  | succ fuel ih =>
    intro t v xs hlen ht htc hxs hv
    cases xs with
    | nil =>
      rw [forwardZ, dif_pos Multiset.coe_nil, completionFrom]
      refine tsum_vec_mul hv (G := fun k => if k = 0 then 1 else deathP k 1 (c - t))
        (fun k => ?_) fun k _ => ?_
      · split_ifs
        exacts [zero_le_one, (deathTrans_eq_deathP k 1 htc).1]
      · unfold finalProb
        rw [if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc.le]
        split_ifs
        exacts [ENNReal.ofReal_one.symm, (deathTrans_eq_deathP k 1 htc).2]
    | cons a l =>
      have hM : ((a :: l : List ℝ) : Multiset ℝ) ≠ 0 := by simp
      have hn := nextTime_coe a l hM
      obtain ⟨hm, hle⟩ := minL_spec l a
      have htu : t ≤ minL a l := hxs _ hm
      rw [forwardZ, dif_neg hM, hn, completionFrom]
      by_cases hcu : c ≤ minL a l
      · have : ExpLog.ble c (minL a l) = true := by simp [ExpLog.ble, hcu]
        rw [this, if_pos rfl, if_neg (by rw [ENNReal.ofReal_lt_ofReal_iff hc]; exact not_lt.2 hcu)]
        refine tsum_vec_mul hv (G := fun k => if k + (l.length + 1) ≤ 1 then 1 else 0)
          (fun k => ?_) fun k _ => ?_
        · split_ifs
          exacts [zero_le_one, le_rfl]
        · rw [Multiset.coe_card, List.length_cons]
          split_ifs <;> simp
      · have huc : minL a l < c := not_le.1 hcu
        have : ExpLog.ble c (minL a l) = false := by simp [ExpLog.ble, hcu]
        rw [this, if_pos (by rw [ENNReal.ofReal_lt_ofReal_iff hc]; exact huc)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcount : Multiset.count (minL a l) ((a :: l : List ℝ) : Multiset ℝ)
            = tipsAt (minL a l) (a :: l) := by
          unfold tipsAt
          rw [Multiset.coe_count, List.count_eq_countP, List.countP_eq_length_filter]
          congr 1
        have hfilter : Multiset.filter (minL a l < ·) ((a :: l : List ℝ) : Multiset ℝ)
            = ((tipsAfter (minL a l) (a :: l) : List ℝ) : Multiset ℝ) := by
          unfold tipsAfter
          rw [Multiset.filter_coe]
          exact congrArg _ (List.filter_congr fun x _ => decide_lt_eq_not_ble _ _)
        have hshort : (tipsAfter (minL a l) (a :: l)).length ≤ fuel := by
          have h := card_filter_nextTime_lt hM
          rw [hn, hfilter, Multiset.coe_card, Multiset.coe_card] at h
          omega
        obtain ⟨hv', hadv⟩ := advance_vec htu (tipsAt (minL a l) (a :: l)) hv
        rw [hcount, hfilter, hadv]
        refine ih _ _ _ hshort (ht.trans htu) huc.le (fun x hx => ?_) hv'
        unfold tipsAfter at hx
        have := (List.mem_filter.1 hx).2
        simp only [ExpLog.ble, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at this
        exact this.le

/-! ### The probability of completion of the coalescent with a population size -/

section Popn

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- **`completionProb` is the probability that the coalescent completes**: with a size `f` whose
intensity has the finite limit `c`, and `I` its intensity at nonnegative ages,
`popNorm f s 0 = completionProb c (I ∘ leaf heights)`, the sampling ages the heights of the
leaves. -/
theorem popNorm_eq_completionProb [Nonempty ι] (f : SizeFun) {c : ℝ} (hc : 0 < c)
    (hf : f.intensityLim = ENNReal.ofReal c) {I : ℝ → ℝ} (hI : ∀ u, 0 ≤ u → I u = f.intensity u)
    {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ) (hs : ∀ a, 0 ≤ ages t a) :
    popNorm f (ages t) 0 = ENNReal.ofReal (completionProb c ((leafHeights t).map I)) := by
  have htips : (tips t).toFinset = Finset.univ := by rw [← tipSet_eq]; exact ht
  have hus : (leafHeights t).map I = (tips t).map fun a => f.intensity (ages t a) := by
    rw [leafHeights_eq_map hw, List.map_map]
    exact List.map_congr_left fun a _ => hI _ (hs a)
  have huniv : (Finset.univ : Finset ι).val = ((tips t : List ι) : Multiset ι) := by
    rw [← htips, List.toFinset_val, (nodup_tips hw).dedup]
  rw [popNorm_eq_forwardZ, hf]
  unfold completionProb tipsAfter unitVec
  rw [hus]
  have hk : ((List.map (fun a => f.intensity (ages t a)) (tips t)).filter
      fun x => ExpLog.ble x 0).length
      = (Finset.univ.filter fun i => f.intensity (ages t i) ≤ 0).card := by
    rw [List.filter_map, List.length_map, length_filter_eq_card (nodup_tips hw) htips]
    simp [ExpLog.ble]
  have hM : ((Finset.univ.filter fun i => 0 < f.intensity (ages t i)).val.map
      (f.intensity ∘ ages t))
      = (((List.map (fun a => f.intensity (ages t a)) (tips t)).filter
          fun x => !(ExpLog.ble x 0) : List ℝ) : Multiset ℝ) := by
    rw [Finset.filter_val, huniv, Multiset.filter_coe, Multiset.map_coe, List.filter_map]
    exact congrArg _ (congrArg₂ List.map rfl
      (List.filter_congr fun x _ => decide_lt_eq_not_ble _ _))
  rw [hM, hk]
  set k₀ := (Finset.univ.filter fun i => f.intensity (ages t i) ≤ 0).card
  have hv : (fun k => if k = k₀ then (1 : ℝ≥0∞) else 0)
      = vec ((List.range (k₀ + 1)).map fun k => if k = k₀ then (1 : ℝ) else 0) := by
    funext k
    rw [vec, getD_map_range]
    by_cases h : k = k₀
    · subst h; simp
    · rcases Nat.lt_or_ge k (k₀ + 1) with h' | h' <;> simp [h, h']
  rw [hv]
  refine forwardZ_eq_completionFrom hc _ 0 _ _ le_rfl le_rfl hc.le (fun x hx => ?_) fun k => ?_
  · have := (List.mem_filter.1 hx).2
    simp only [ExpLog.ble, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at this
    exact this.le
  · rw [getD_map_range]
    split_ifs <;> norm_num

/-- **The density of the binding of `Coalescent(exponentialPopulationFunction(populationSize = N₀,
growthRate = g), taxa)` at a growth rate `g < 0`**, with the sampling ages `s` the heights of the
leaves of `t`, at `t`, is `exp (logExponentialCoalescentNeg N₀ g t)`: the coalescent's density
divided by the probability that it completes. -/
theorem exponentialCoalescent_dens_eq_of_neg [Nonempty ι] (N₀ : Spec.PositiveReal) {g : ℝ}
    (hg : g < 0) (s : ι → Spec.NonNegativeReal) {t : HTree ℝ ι} (hw : WF t)
    (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hs : ∀ a, (s a : ℝ) = gen t a a) (hpos : ∀ h ∈ nodeHeights t, 0 ≤ h) :
    (Spec.exponentialCoalescent s).dens (N₀, g) (toTime t hw)
      = ENNReal.ofReal (Real.exp (logExponentialCoalescentNeg N₀.1 g t)) := by
  have he : (fun a => (s a : ℝ)) = ages t := funext hs
  have hs' : ∀ a, 0 ≤ ages t a := fun a => by rw [ages, ← hs a]; exact (s a).2
  have hc : 0 < 1 / (-g * N₀.1) := one_div_pos.2 (mul_pos (neg_pos.2 hg) N₀.2)
  show (popNorm (SizeFun.exponential N₀.1 g N₀.2) (fun a => (s a : ℝ)) 0)⁻¹
    * popDens (SizeFun.exponential N₀.1 g N₀.2) (fun a => (s a : ℝ)) 0 (toTime t hw) = _
  have hZ := popNorm_eq_completionProb (SizeFun.exponential N₀.1 g N₀.2) hc
    (by rw [intensityLim_exponential_of_neg N₀.2 hg, one_div])
    (fun _ hu => expIntensity_eq N₀.2 hu) hw ht hs'
  have hZpos : 0 < completionProb (1 / (-g * N₀.1))
      ((leafHeights t).map (expIntensity N₀.1 g)) := by
    have h := popNorm_pos (SizeFun.exponential N₀.1 g N₀.2) (ages t) 0
    rw [hZ] at h
    exact ENNReal.ofReal_pos.1 h
  rw [he, hZ, popDens_dated_eq _ (N := expSize N₀.1 g) (I := expIntensity N₀.1 g) (fun _ _ => rfl)
    (fun _ hu => expIntensity_eq N₀.2 hu) hw ht hd hs' hpos, ← ENNReal.ofReal_inv_of_pos hZpos,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hZpos.le)]
  congr 1
  unfold logExponentialCoalescentNeg
  show _ = Real.exp (_ - Real.log _)
  rw [Real.exp_sub, Real.exp_log hZpos]
  exact (div_eq_inv_mul _ _).symm

end Popn

end HTree

end PhyloLean
