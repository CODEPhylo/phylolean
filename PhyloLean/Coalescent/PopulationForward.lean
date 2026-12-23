import PhyloLean.Cites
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
are the transition probabilities of a pure-death chain with distinct rates `C(k, 2)` (`k ≥ 2`).

**Their closed form** (`deathTrans_eq_deathFormula`): for `1 ≤ j ≤ k` and `t ≤ u`,
`P(k → j over (t, u)) = Σ_{i ≤ k} a_{k,i} e^{-C(i,2)(u - t)}`, the coefficients by the recursion
`a_{j,i} = [i = j]`, `a_{k,i} = C(k,2) / (C(k,2) - C(i,2)) · a_{k-1,i}` for `i < k` and
`a_{k,k} = -Σ_{i<k} a_{k,i}` (`deathCoef`): `O(k)` operations per coefficient from the previous
row. The proof is one integral, of the first coalescence against the closed form one lineage down
(`integral_deathFormula`); the rates are distinct because `C(i,2) < C(k,2)` for `i < k`, `k ≥ 2`.
With all the tips at the present, `Z = P(n → 1 over (0, I∞))` (`lineageRec_zero_eq_deathFormula`).
`scripts/check-death-formula.py` checks, in exact arithmetic, that these coefficients are those of
Tavaré's (1984) formula, `(2i-1)(-1)^{i-j} j_{(i-1)} k_{[i]} / (j! (i-j)! k_{(i)})`, which is not
proved here.

| Object | Meaning |
|---|---|
| `deathTrans k j t u` | **the probability of going from `k` lineages at `t` to `j` at `u`** |
| `finalProb c t k` | the probability of completing by `c` from `k` lineages at `t`, with no tip to come |
| `advance t u m v` | the vector `v` at `t`, carried to `u`, with `m` new tips at `u` |
| `forwardZ c t v M` | **the forward computation of the probability of completion** |
| `deathCoef j k i`, `deathFormula j k Δ` | the coefficients of the closed form, and the closed form `Σᵢ a_{k,i} e^{-C(i,2) Δ}` |

| Theorem | Statement |
|---|---|
| `deathTrans_zero`, `deathTrans_succ`, `deathTrans_one` | the equations of the transition probabilities; one lineage stays one |
| `measurable_deathTrans` | measurable in the starting time |
| `lineageRec_top_zero`, `lineageRec_zero_eq_deathTrans`, `lineageRec_zero_eq_finalProb` | no tip to come: `P(k → 1)` over `(t, c)`, or `1` when `c = ∞` |
| `lineageRec_eq_zero_of_nextTime`, `lineageRec_past` | a tip to come at or past the horizon: `0` with two lineages present or to come |
| `lineageRec_eq_tsum_deathTrans` | **the Markov decomposition at the next sampling time** |
| `forwardZ_eq` | **`forwardZ c t v M = Σ_k v k · lineageRec c t k M`** |
| `popNorm_eq_forwardZ` | **`Z = forwardZ I∞ 0 δ_{k₀} M₀`** |
| `deathTrans_eq_zero_of_lt` | fewer than `j` lineages never reach `j` |
| `integral_deathFormula` | one step of the closed form: the first coalescence integrated against the closed form one lineage down |
| `deathTrans_eq_deathFormula` | **the transition probabilities in closed form, a nonnegative sum of exponentials** |
| `lineageRec_zero_eq_deathFormula` | no tip to come: completing by `c` in closed form; all tips at the present: `Z = P(n → 1 over (0, I∞))` |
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

/-! ### The closed form of the transition probabilities -/

/-- The coefficients of the transition probabilities from `k` lineages to `j ≥ 1` as a sum of
exponentials, `P(k → j over Δ) = Σᵢ a_{k,i} e^{-C(i,2) Δ}`: `a_{j,i} = [i = j]`, and for `k > j`,
with `r = C(k, 2)`, `a_{k,i} = r / (r - C(i,2)) · a_{k-1,i}` for `i < k` and
`a_{k,k} = -Σ_{i<k} a_{k,i}` (so that `P(k → j over 0) = 0`). -/
noncomputable def deathCoef (j : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if j = 0 ∧ i = 0 then 1 else 0
  | k + 1, i =>
    if k + 1 < j then 0
    else if k + 1 = j then (if i = j then 1 else 0)
    else if i < k + 1 then
      ((k + 1).choose 2 : ℝ) / (((k + 1).choose 2 : ℝ) - (i.choose 2 : ℝ)) * deathCoef j k i
    else if i = k + 1 then
      -∑ l ∈ Finset.range (k + 1),
        ((k + 1).choose 2 : ℝ) / (((k + 1).choose 2 : ℝ) - (l.choose 2 : ℝ)) * deathCoef j k l
    else 0

/-- **The closed form of the transition probabilities**, a sum of exponentials:
`Σ_{i ≤ k} a_{k,i} e^{-C(i,2) Δ}`. -/
noncomputable def deathFormula (j k : ℕ) (Δ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), deathCoef j k i * Real.exp (-(i.choose 2 : ℝ) * Δ)

theorem deathCoef_self {j : ℕ} (hj : 1 ≤ j) (i : ℕ) : deathCoef j j i = if i = j then 1 else 0 := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [deathCoef, if_neg (lt_irrefl _), if_pos rfl]

theorem deathCoef_succ {j k : ℕ} (hjk : j ≤ k) (i : ℕ) :
    deathCoef j (k + 1) i =
      if i < k + 1 then
        ((k + 1).choose 2 : ℝ) / (((k + 1).choose 2 : ℝ) - (i.choose 2 : ℝ)) * deathCoef j k i
      else if i = k + 1 then
        -∑ l ∈ Finset.range (k + 1),
          ((k + 1).choose 2 : ℝ) / (((k + 1).choose 2 : ℝ) - (l.choose 2 : ℝ)) * deathCoef j k l
      else 0 := by
  rw [deathCoef, if_neg (by omega), if_neg (by omega)]

theorem deathFormula_self {j : ℕ} (hj : 1 ≤ j) (Δ : ℝ) :
    deathFormula j j Δ = Real.exp (-(j.choose 2 : ℝ) * Δ) := by
  unfold deathFormula
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [deathCoef_self hj, if_neg hi, zero_mul])
    (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self j)) h), deathCoef_self hj, if_pos rfl,
    one_mul]

theorem deathFormula_succ {j k : ℕ} (hjk : j ≤ k) (Δ : ℝ) :
    deathFormula j (k + 1) Δ =
      ∑ i ∈ Finset.range (k + 1),
        ((k + 1).choose 2 : ℝ) / (((k + 1).choose 2 : ℝ) - (i.choose 2 : ℝ)) * deathCoef j k i
          * (Real.exp (-(i.choose 2 : ℝ) * Δ) - Real.exp (-((k + 1).choose 2 : ℝ) * Δ)) := by
  unfold deathFormula
  rw [Finset.sum_range_succ, deathCoef_succ hjk, if_neg (lt_irrefl _), if_pos rfl,
    Finset.sum_congr rfl fun i hi => by
      rw [deathCoef_succ hjk, if_pos (Finset.mem_range.1 hi)]]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, neg_mul]
  ring

/-- Fewer lineages than `j` never reach `j`. -/
theorem deathTrans_eq_zero_of_lt : ∀ (k j : ℕ) (t u : ℝ), k < j → deathTrans k j t u = 0
  | 0, j, t, u, h => by rw [deathTrans_zero, if_neg (by omega)]
  | k + 1, j, t, u, h => by
    rw [deathTrans_succ, if_neg (by omega), zero_add]
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) fun σ _ => by
      rw [deathTrans_eq_zero_of_lt k j σ u (by omega), mul_zero]]
    simp

theorem choose_two_lt {i k : ℕ} (hi : i < k) (hk : 2 ≤ k) :
    (i.choose 2 : ℝ) < (k.choose 2 : ℝ) := by
  rw [Nat.cast_choose_two, Nat.cast_choose_two]
  have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  nlinarith

/-- **One step of the closed form**: the first coalescence among `k + 1 > j` lineages at
`σ ∈ (t, u)`, then the closed form from `k`, integrates to the closed form from `k + 1`. -/
theorem integral_deathFormula {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (t u : ℝ) :
    ∫ σ in t..u, ((k + 1).choose 2 : ℝ) * Real.exp (-((k + 1).choose 2 : ℝ) * (σ - t))
        * deathFormula j k (u - σ)
      = deathFormula j (k + 1) (u - t) := by
  set r : ℝ := ((k + 1).choose 2 : ℝ)
  have hr : ∀ i ∈ Finset.range (k + 1), r - (i.choose 2 : ℝ) ≠ 0 := fun i hi =>
    (sub_pos.2 (choose_two_lt (Finset.mem_range.1 hi) (by omega))).ne'
  set c : ℕ → ℝ := fun i => r / (r - (i.choose 2 : ℝ)) * deathCoef j k i
  set E : ℕ → ℝ → ℝ := fun i σ => -r * (σ - t) + -(i.choose 2 : ℝ) * (u - σ)
  have hint : ∀ σ, r * Real.exp (-r * (σ - t)) * deathFormula j k (u - σ)
      = ∑ i ∈ Finset.range (k + 1), c i * (r - (i.choose 2 : ℝ)) * Real.exp (E i σ) := by
    intro σ
    unfold deathFormula
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [c, E, Real.exp_add]
    field_simp [hr i hi]
  have hderiv : ∀ σ ∈ uIcc t u, HasDerivAt
      (fun σ => -∑ i ∈ Finset.range (k + 1), c i * Real.exp (E i σ))
      (∑ i ∈ Finset.range (k + 1), c i * (r - (i.choose 2 : ℝ)) * Real.exp (E i σ)) σ := by
    intro σ _
    have h := (HasDerivAt.fun_sum (u := Finset.range (k + 1)) fun i _ =>
      (((((hasDerivAt_id σ).sub_const t).const_mul (-r)).add
        (((hasDerivAt_id σ).const_sub u).const_mul (-(i.choose 2 : ℝ)))).exp.const_mul (c i))).neg
    refine h.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [E, id, Pi.add_apply]
    ring
  have hcont : Continuous fun σ =>
      ∑ i ∈ Finset.range (k + 1), c i * (r - (i.choose 2 : ℝ)) * Real.exp (E i σ) := by
    simp only [E]; fun_prop
  simp_rw [hint]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable t u),
    deathFormula_succ hjk]
  simp only [E, c, r, sub_self, mul_zero, add_zero, zero_add]
  rw [neg_sub_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring_nf

/-- **The transition probabilities in closed form**: for `1 ≤ j ≤ k` and `t ≤ u`,
`P(k → j over (t, u)) = Σ_{i ≤ k} a_{k,i} e^{-C(i,2)(u - t)}` (`deathFormula`), a nonnegative sum of
exponentials. -/
@[cites tavare1984 griffiths1998
  "the transition probabilities of the number of lineages in closed form, `Σ_i a_{k,i} \
  e^{-C(i,2) Δ}`"
  "Sources: Tavaré 1984, eq. (6.1), p. 132; Griffiths and Tavaré 1998, eq. (2.2). Griffiths and \
  Tavaré give it through the intensity, for any size. Here the coefficients come from a \
  recursion (`deathCoef`) and the proof is one integral; that they are Tavaré's coefficients is \
  checked in exact arithmetic (`scripts/check-death-formula.py`), not proved"]
theorem deathTrans_eq_deathFormula {j : ℕ} (hj : 1 ≤ j) :
    ∀ k, j ≤ k → (∀ Δ, 0 ≤ Δ → 0 ≤ deathFormula j k Δ) ∧
      ∀ t u, t ≤ u → deathTrans k j t u = ENNReal.ofReal (deathFormula j k (u - t)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨fun Δ _ => by rw [deathFormula_self hj]; exact (Real.exp_pos _).le, fun t u _ => ?_⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [deathTrans_succ, if_pos rfl, deathFormula_self hj]
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) fun σ _ => by
      rw [deathTrans_eq_zero_of_lt j' (j' + 1) σ u (by omega), mul_zero]]
    simp
  | succ k hjk ih =>
    obtain ⟨hpos, heq⟩ := ih
    set r : ℝ := ((k + 1).choose 2 : ℝ)
    have hr : 0 ≤ r := Nat.cast_nonneg _
    have hcont : ∀ t u : ℝ, Continuous fun σ =>
        r * Real.exp (-r * (σ - t)) * deathFormula j k (u - σ) := fun t u => by
      unfold deathFormula; fun_prop
    have hnn : ∀ t u σ, σ ≤ u → 0 ≤ r * Real.exp (-r * (σ - t)) * deathFormula j k (u - σ) :=
      fun t u σ hσ => mul_nonneg (mul_nonneg hr (Real.exp_pos _).le) (hpos _ (by linarith))
    have hval : ∀ t u, t ≤ u →
        deathTrans (k + 1) j t u = ENNReal.ofReal (deathFormula j (k + 1) (u - t)) := by
      intro t u htu
      rw [deathTrans_succ, if_neg (by omega), zero_add,
        setLIntegral_congr_fun measurableSet_Ioo (g := fun σ =>
          ENNReal.ofReal (r * Real.exp (-r * (σ - t)) * deathFormula j k (u - σ))) fun σ hσ => by
            rw [heq σ u hσ.2.le, coalDensity, ← ENNReal.ofReal_mul
              (mul_nonneg hr (Real.exp_pos _).le)],
        ← ofReal_integral_eq_lintegral_ofReal
          ((hcont t u).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall
            fun σ hσ => hnn t u σ hσ.2.le)),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htu,
        integral_deathFormula hj hjk]
    refine ⟨fun Δ hΔ => ?_, hval⟩
    have h := integral_deathFormula hj hjk 0 Δ
    rw [sub_zero] at h
    rw [← h]
    exact intervalIntegral.integral_nonneg hΔ fun σ hσ => hnn 0 Δ σ hσ.2

/-- **Completing by a finite horizon with no tip to come, in closed form**: from `k ≥ 1` lineages
at `t ≥ 0`, `lineageRec c t k 0 = P(k → 1 over (t, c))`, a sum of exponentials. With all `n` tips
at the present this is `Z = deathFormula 1 n I∞` (Tavaré 1984). -/
theorem lineageRec_zero_eq_deathFormula {c : ℝ≥0∞} (hc : c ≠ ∞) {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 ≤ t) (htc : t ≤ c.toReal) :
    lineageRec c t k 0 = ENNReal.ofReal (deathFormula 1 k (c.toReal - t)) := by
  rw [lineageRec_zero_eq_deathTrans hc k t ht hk, ((deathTrans_eq_deathFormula le_rfl k hk).2 t _ htc)]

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
