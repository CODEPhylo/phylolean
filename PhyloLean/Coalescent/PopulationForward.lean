import PhyloLean.Coalescent.PopulationRecursion

/-!
# The probability of completion, computed forward in time

`popNorm_eq_lineageRec` (`PopulationRecursion.lean`) gives the probability of completion `Z` of the
coalescent with a population size as a recursion over the states `(t, k, M)`: the time, the number
of lineages present and the sampling times to come, one event ahead. This file turns it into the
computation an engine runs, forward in (intensity) time, carrying the vector of probabilities of
the number of lineages:

* **between sampling times** the number of lineages is the pure-death chain in which `k` lineages
  become `k - 1` at rate `C(k, 2)`; its transition probabilities `deathTrans k j t u`, from `k`
  lineages at `t` to `j` at `u`, are defined by the first coalescence (`deathTrans_succ`): either
  none before `u` (probability `e^{-C(k,2)(u - t)}`) or a first one at `σ ∈ (t, u)`, with density
  `C(k,2) e^{-C(k,2)(σ - t)}`, after which `k - 1` lineages go on from `σ`;
* **at a sampling time** `t'` with `m'` new tips, the vector is shifted by `m'` (`advance`);
* **after the last sampling time** the probability of completing by the horizon `c` from `k`
  lineages at `t` is `P(k → 1)` over `(t, c)`, or `1` when `c = ∞` (`finalProb`);
* **if a sampling time is at or past the horizon**, nothing with two lineages present or to come
  completes, and the answer is `1` only on the states with at most one lineage.

`forwardZ c t v M` is this computation started from the vector `v` at `t` with the tips to come at
`M`, and `forwardZ_eq`: **it is the average of `lineageRec` under `v`**. The proof is the Markov
decomposition at the next sampling time (`lineageRec_eq_tsum_deathTrans`): from `k` lineages at `t`,
`lineageRec c t k M = Σ_j P(k → j over (t, t')) · lineageRec c t' (j + m') M'`, by induction on `k`
with the first coalescence; then the vector is carried forward by exchanging the sums. So
`Z = forwardZ I∞ 0 δ_{k₀} M₀` (`popNorm_eq_forwardZ`).

**Cost.** With `n` tips there are at most `n` sampling times, and the vector has at most `n + 1`
entries; each step multiplies it by the `(n + 1) × (n + 1)` lower-triangular matrix of the
`P(k → j)` over the interval, so `O(n³)` arithmetic operations given those entries. The `P(k → j)`
are the transition probabilities of a pure-death chain with distinct rates `C(k, 2)` (`k ≥ 2`), a
hypoexponential law with a closed form as a sum of exponentials; this file defines them by the
first coalescence and does not prove that closed form.

| Object | Meaning |
|---|---|
| `deathTrans k j t u` | **the probability of going from `k` lineages at `t` to `j` at `u`** |
| `finalProb c t k` | the probability of completing by `c` from `k` lineages at `t`, with no tip to come |
| `advance t u m v` | the vector `v` at `t`, carried to `u`, with `m` new tips at `u` |
| `forwardZ c t v M` | **the forward computation of the probability of completion** |

| Theorem | Statement |
|---|---|
| `deathTrans_zero`, `deathTrans_succ`, `deathTrans_one` | the equations of the transition probabilities; one lineage stays one |
| `measurable_deathTrans` | measurable in the starting time |
| `lineageRec_top_zero`, `lineageRec_zero_eq_deathTrans`, `lineageRec_zero_eq_finalProb` | no tip to come: `P(k → 1)` over `(t, c)`, or `1` when `c = ∞` |
| `lineageRec_eq_zero_of_nextTime`, `lineageRec_past` | a tip to come at or past the horizon: `0` with two lineages present or to come |
| `lineageRec_eq_tsum_deathTrans` | **the Markov decomposition at the next sampling time** |
| `forwardZ_eq` | **`forwardZ c t v M = Σ_k v k · lineageRec c t k M`** |
| `popNorm_eq_forwardZ` | **`Z = forwardZ I∞ 0 δ_{k₀} M₀`** |
-/

open MeasureTheory Finset Set Filter
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

/-! ### The transition probabilities of the pure-death chain -/

/-- **The transition probabilities of the number of lineages**: the probability of going from `k`
lineages at `t` to `j` lineages at `u`, pairs merging at rate `1`. By the first coalescence: none
before `u`, with probability `e^{-C(k,2)(u - t)}` (and then `j = k`), or a first one at
`σ ∈ (t, u)`, after which `k - 1` lineages go on from `σ`. -/
noncomputable def deathTrans : ℕ → ℕ → ℝ → ℝ → ℝ≥0∞
  | 0, j, _, _ => if j = 0 then 1 else 0
  | k + 1, j, t, u =>
    (if j = k + 1 then ENNReal.ofReal (Real.exp (-((k + 1).choose 2 : ℝ) * (u - t))) else 0)
      + ∫⁻ σ in Ioo t u, coalDensity (k + 1) t σ * deathTrans k j σ u

theorem deathTrans_zero (j : ℕ) (t u : ℝ) : deathTrans 0 j t u = if j = 0 then 1 else 0 := by
  rw [deathTrans]

theorem deathTrans_succ (k j : ℕ) (t u : ℝ) :
    deathTrans (k + 1) j t u
      = (if j = k + 1 then ENNReal.ofReal (Real.exp (-((k + 1).choose 2 : ℝ) * (u - t))) else 0)
        + ∫⁻ σ in Ioo t u, coalDensity (k + 1) t σ * deathTrans k j σ u := by
  rw [deathTrans]

/-- One lineage stays one. -/
theorem deathTrans_one (j : ℕ) (t u : ℝ) : deathTrans 1 j t u = if j = 1 then 1 else 0 := by
  rw [deathTrans_succ]
  simp [coalDensity]

theorem measurable_coalDensity_prod (k : ℕ) :
    Measurable fun p : ℝ × ℝ => coalDensity k p.1 p.2 := by
  unfold coalDensity
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

/-- The transition probabilities are measurable in the starting time. -/
theorem measurable_deathTrans : ∀ (k j : ℕ) (u : ℝ), Measurable fun t => deathTrans k j t u
  | 0, j, u => by simp only [deathTrans_zero]; exact measurable_const
  | k + 1, j, u => by
    simp only [deathTrans_succ]
    refine Measurable.add ?_ ?_
    · split_ifs
      · exact ENNReal.measurable_ofReal.comp (by fun_prop)
      · exact measurable_const
    · have hF : Measurable fun p : ℝ × ℝ =>
          (Ioo p.1 u).indicator (fun σ => coalDensity (k + 1) p.1 σ * deathTrans k j σ u) p.2 := by
        have hS : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < u} :=
          (measurableSet_lt measurable_fst measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_const)
        have e : (fun p : ℝ × ℝ =>
            (Ioo p.1 u).indicator (fun σ => coalDensity (k + 1) p.1 σ * deathTrans k j σ u) p.2)
            = {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < u}.indicator
              (fun p => coalDensity (k + 1) p.1 p.2 * deathTrans k j p.2 u) := by
          funext p
          simp only [Set.indicator_apply, Set.mem_Ioo, Set.mem_setOf_eq]
        rw [e]
        exact ((measurable_coalDensity_prod (k + 1)).mul
          ((measurable_deathTrans k j u).comp measurable_snd)).indicator hS
      have e : (fun t => ∫⁻ σ in Ioo t u, coalDensity (k + 1) t σ * deathTrans k j σ u)
          = fun t => ∫⁻ σ, (Ioo t u).indicator
              (fun σ => coalDensity (k + 1) t σ * deathTrans k j σ u) σ := by
        funext t
        rw [lintegral_indicator measurableSet_Ioo]
      rw [e]
      exact hF.lintegral_prod_right'

/-! ### No tip to come -/

/-- With no tip to come and the horizon at infinity, the coalescent completes. -/
theorem lineageRec_top_zero (t : ℝ) (k : ℕ) : lineageRec ∞ t k 0 = 1 := by
  by_cases hk : k ≤ 1
  · exact lineageRec_zero_of_le_one _ t hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [lineageRec_zero_eq_coalWaits, show {e : Fin (j + 1) → ℝ | ENNReal.ofReal (t + ∑ i, e i) < ∞}
    = Set.univ from Set.eq_univ_of_forall fun _ => ENNReal.ofReal_lt_top, measure_univ]

/-- **With no tip to come, completing by a finite horizon `c` is reaching one lineage by `c`.** -/
theorem lineageRec_zero_eq_deathTrans {c : ℝ≥0∞} (hc : c ≠ ∞) :
    ∀ (k : ℕ) (t : ℝ), 0 ≤ t → 1 ≤ k → lineageRec c t k 0 = deathTrans k 1 t c.toReal := by
  intro k
  induction k with
  | zero => intro t _ h; omega
  | succ k ih =>
    intro t ht _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [lineageRec_zero_of_le_one c t le_rfl, deathTrans_one, if_pos rfl]
    rw [lineageRec_zero c t (by omega), deathTrans_succ, if_neg (by omega), zero_add]
    set c' := c.toReal
    have hpt : ∀ σ ∈ Ioi t, coalDensity (k + 1) t σ *
        (if ENNReal.ofReal σ < c then lineageRec c σ (k + 1 - 1) 0 else 0)
          = (Ioo t c').indicator (fun σ => coalDensity (k + 1) t σ * deathTrans k 1 σ c') σ := by
      intro σ hσ
      have hσ0 : 0 ≤ σ := ht.trans (le_of_lt hσ)
      by_cases hσc : σ < c'
      · rw [Set.indicator_of_mem (show σ ∈ Ioo t c' from ⟨hσ, hσc⟩), if_pos, Nat.add_sub_cancel,
          ih σ hσ0 hk]
        rw [← ENNReal.ofReal_toReal hc]
        exact (ENNReal.ofReal_lt_ofReal_iff (hσ0.trans_lt hσc)).2 hσc
      · rw [Set.indicator_of_notMem (fun h : σ ∈ Ioo t c' => hσc h.2), if_neg, mul_zero]
        rw [not_lt, ← ENNReal.ofReal_toReal hc]
        exact ENNReal.ofReal_le_ofReal (not_lt.1 hσc)
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt, setLIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_left.2 Set.Ioo_subset_Ioi_self]

/-- The probability of completing by `c` from `k` lineages at `t`, with no tip to come: `1` with no
lineage or with the horizon at infinity, and otherwise the probability of reaching one lineage by
`c`. -/
noncomputable def finalProb (c : ℝ≥0∞) (t : ℝ) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then 1 else if c = ∞ then 1 else deathTrans k 1 t c.toReal

theorem lineageRec_zero_eq_finalProb (c : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    lineageRec c t k 0 = finalProb c t k := by
  unfold finalProb
  split_ifs with hk hc
  · subst hk; exact lineageRec_zero_of_le_one c t (by omega)
  · subst hc; exact lineageRec_top_zero t k
  · exact lineageRec_zero_eq_deathTrans hc k t ht (by omega)

/-! ### A tip to come at or past the horizon -/

/-- **A tip to come at or past the horizon**: with two lineages present or to come, the coalescent
cannot complete before `c`. -/
theorem lineageRec_eq_zero_of_nextTime (c : ℝ≥0∞) {M : Multiset ℝ} (hM : M ≠ 0)
    (hc : c ≤ ENNReal.ofReal (nextTime M hM)) :
    ∀ (k : ℕ) (t : ℝ), (∀ x ∈ M, t ≤ x) → 2 ≤ k + Multiset.card M → lineageRec c t k M = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t hM' h2
    have hcount := count_nextTime_add_card_filter hM
    by_cases hk : k ≤ 1
    · rw [lineageRec_of_le_one c t hk hM]
      exact lineageRec_eq_zero c _ _ _ _ rfl hc (fun x hx => (filter_nextTime_mem hM hx).le)
        (by omega)
    rw [lineageRec_of_two_le c t (by omega) hM, if_neg (not_lt.2 hc), add_zero]
    have hpos : 0 < Multiset.card M := Multiset.card_pos.2 hM
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) fun σ hσ => by
      split_ifs
      · rw [ih (k - 1) (by omega) σ (fun x hx => (hσ.2.trans_le (nextTime_le hM hx)).le)
          (by omega), mul_zero]
      · rw [mul_zero]]
    simp

/-- A tip to come at or past the horizon: `1` with at most one lineage present or to come, and
otherwise `0`. -/
theorem lineageRec_past (c : ℝ≥0∞) {M : Multiset ℝ} (hM : M ≠ 0)
    (hc : ¬ ENNReal.ofReal (nextTime M hM) < c) (k : ℕ) {t : ℝ} (hM' : ∀ x ∈ M, t ≤ x) :
    lineageRec c t k M = if k + Multiset.card M ≤ 1 then 1 else 0 := by
  split_ifs with h
  · exact lineageRec_eq_one c t h
  · exact lineageRec_eq_zero_of_nextTime c hM (not_lt.1 hc) k t hM' (by omega)

/-! ### The Markov decomposition at the next sampling time -/

/-- **The Markov decomposition at the next sampling time**: from `k` lineages at `t`, with the next
sampling time `t'` before the horizon, the probability of completion is the average, over the
number `j` of lineages at `t'`, of the probability of completion from `t'` with the `m'` new tips
added. -/
theorem lineageRec_eq_tsum_deathTrans (c : ℝ≥0∞) {M : Multiset ℝ} (hM : M ≠ 0)
    (hc : ENNReal.ofReal (nextTime M hM) < c) :
    ∀ (k : ℕ) (t : ℝ), t ≤ nextTime M hM →
      lineageRec c t k M = ∑' j, deathTrans k j t (nextTime M hM)
        * lineageRec c (nextTime M hM) (j + M.count (nextTime M hM))
            (M.filter (nextTime M hM < ·)) := by
  set t' := nextTime M hM
  set R : ℕ → ℝ≥0∞ := fun j => lineageRec c t' (j + M.count t') (M.filter (t' < ·)) with hR
  intro k
  induction k with
  | zero =>
    intro t _
    rw [lineageRec_of_le_one c t (by omega) hM, tsum_eq_single 0 fun j hj => by
      rw [deathTrans_zero, if_neg hj, zero_mul], deathTrans_zero, if_pos rfl, one_mul]
  | succ k ih =>
    intro t ht
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [lineageRec_of_le_one c t le_rfl hM, tsum_eq_single 1 fun j hj => by
        rw [deathTrans_one, if_neg hj, zero_mul], deathTrans_one, if_pos rfl, one_mul]
    rw [lineageRec_of_two_le c t (by omega) hM, if_pos hc]
    have hmeas : ∀ j, Measurable fun σ => coalDensity (k + 1) t σ * deathTrans k j σ t' := fun j =>
      ((measurable_coalDensity_prod (k + 1)).comp (measurable_const.prodMk measurable_id)).mul
        (measurable_deathTrans k j t')
    have hint : ∫⁻ σ in Ioo t t', coalDensity (k + 1) t σ *
          (if ENNReal.ofReal σ < c then lineageRec c σ (k + 1 - 1) M else 0)
        = ∑' j, (∫⁻ σ in Ioo t t', coalDensity (k + 1) t σ * deathTrans k j σ t') * R j := by
      calc _ = ∫⁻ σ in Ioo t t', ∑' j, coalDensity (k + 1) t σ * deathTrans k j σ t' * R j := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun σ hσ => ?_
              rw [if_pos ((ENNReal.ofReal_le_ofReal hσ.2.le).trans_lt hc), Nat.add_sub_cancel,
                ih σ hσ.2.le, ← ENNReal.tsum_mul_left]
              exact tsum_congr fun j => (mul_assoc _ _ _).symm
        _ = ∑' j, ∫⁻ σ in Ioo t t', coalDensity (k + 1) t σ * deathTrans k j σ t' * R j :=
              lintegral_tsum fun j => ((hmeas j).mul_const _).aemeasurable
        _ = _ := tsum_congr fun j => lintegral_mul_const _ (hmeas j)
    rw [hint]
    simp only [deathTrans_succ, add_mul]
    rw [ENNReal.tsum_add, add_comm]
    congr 1
    rw [tsum_eq_single (k + 1) fun j hj => by rw [if_neg hj, zero_mul], if_pos rfl]

/-! ### The forward computation -/

/-- The vector `v` of probabilities of the number of lineages at `t`, carried to `u` by the
pure-death chain, with `m` new tips at `u`. -/
noncomputable def advance (t u : ℝ) (m : ℕ) (v : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞ :=
  fun j => if m ≤ j then ∑' k, v k * deathTrans k (j - m) t u else 0

theorem tsum_advance_mul (t u : ℝ) (m : ℕ) (v : ℕ → ℝ≥0∞) (g : ℕ → ℝ≥0∞) :
    ∑' j, advance t u m v j * g j = ∑' i, (∑' k, v k * deathTrans k i t u) * g (i + m) := by
  rw [← (ENNReal.summable.sum_add_tsum_nat_add' (k := m)
    (f := fun j => advance t u m v j * g j)), Finset.sum_eq_zero fun j hj => by
      rw [advance, if_neg (by simp at hj; omega), zero_mul], zero_add]
  refine tsum_congr fun i => ?_
  rw [advance, if_pos (by omega), Nat.add_sub_cancel]

/-- **The probability of completion, computed forward in time**, from the vector `v` of
probabilities of the number of lineages at `t`, with the tips to come at `M`: carry `v` to the next
sampling time `t'` and add the `m'` new tips (`advance`), while `t'` is before the horizon; at the
end, average the probability of completing by `c` (`finalProb`). If a sampling time is at or past
the horizon, only the states with at most one lineage present or to come complete. -/
noncomputable def forwardZ (c : ℝ≥0∞) (t : ℝ) (v : ℕ → ℝ≥0∞) (M : Multiset ℝ) : ℝ≥0∞ :=
  if hM : M = 0 then ∑' k, v k * finalProb c t k
  else if ENNReal.ofReal (nextTime M hM) < c then
    forwardZ c (nextTime M hM) (advance t (nextTime M hM) (M.count (nextTime M hM)) v)
      (M.filter (nextTime M hM < ·))
  else ∑' k, v k * (if k + Multiset.card M ≤ 1 then 1 else 0)
termination_by Multiset.card M
decreasing_by exact card_filter_nextTime_lt hM

/-- **The forward computation is the average of the recursion**: from the vector `v` at `t`,
`forwardZ c t v M = Σ_k v k · lineageRec c t k M`. -/
theorem forwardZ_eq (c : ℝ≥0∞) : ∀ (m : ℕ) (t : ℝ) (v : ℕ → ℝ≥0∞) (M : Multiset ℝ),
    Multiset.card M = m → 0 ≤ t → (∀ x ∈ M, t ≤ x) →
    forwardZ c t v M = ∑' k, v k * lineageRec c t k M := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t v M hm ht hM'
    by_cases hM : M = 0
    · subst hM
      rw [forwardZ, dif_pos rfl]
      exact tsum_congr fun k => by rw [lineageRec_zero_eq_finalProb c ht]
    have hnt : t ≤ nextTime M hM := hM' _ (nextTime_mem hM)
    rw [forwardZ, dif_neg hM]
    split_ifs with hc
    · rw [ih _ (hm ▸ card_filter_nextTime_lt hM) _ _ _ rfl (ht.trans hnt)
        (fun x hx => (filter_nextTime_mem hM hx).le), tsum_advance_mul]
      simp_rw [← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun k => ?_
      rw [lineageRec_eq_tsum_deathTrans c hM hc k t hnt, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun j => mul_assoc _ _ _
    · exact tsum_congr fun k => by rw [lineageRec_past c hM hc k hM']

section Popn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The probability of completion, computed forward**: `Z = popNorm f s 0` is the forward
computation with the horizon `I∞`, started at time `0` from the `k₀` tips of intensity `≤ 0`, with
the other tips to come at the intensities `I(sᵢ)` of their sampling times. -/
theorem popNorm_eq_forwardZ [Nonempty ι] (f : SizeFun) (s : ι → ℝ) :
    popNorm f s 0
      = forwardZ f.intensityLim 0
          (fun k => if k = (Finset.univ.filter fun i => f.intensity (s i) ≤ 0).card then 1 else 0)
          ((Finset.univ.filter fun i => 0 < f.intensity (s i)).val.map (f.intensity ∘ s)) := by
  rw [popNorm_eq_lineageRec, forwardZ_eq _ _ _ _ _ rfl le_rfl, tsum_eq_single
    (Finset.univ.filter fun i => f.intensity (s i) ≤ 0).card fun k hk => by rw [if_neg hk, zero_mul],
    if_pos rfl, one_mul]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
  have hi' : 0 < f.intensity (s i) := by simpa using hi
  exact hi'.le

end Popn

end PhyloLean
