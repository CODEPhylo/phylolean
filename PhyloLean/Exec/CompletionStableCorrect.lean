import PhyloLean.Exec.CompletionStable
import PhyloLean.Exec.CompletionCorrect
import PhyloLean.Exec.FBDStableCorrect

/-!
# The enclosure of the probability of completion is correct

Over `ℝ`, the program of `Exec/CompletionStable` encloses the probability of completion `Z`, the
`completionProb` of `Exec/Completion`, which is `popNorm` (`popNorm_eq_completionProb`):
`e^l ≤ Z ≤ e^l + e^e` for the `(l, e)` it returns (`completionBounds_encloses`). It is an enclosure
and not an equality: the series of uniformisation is infinite.

**Uniformisation.** With `Q` the generator of the pure-death chain and `A = Q + Λ` (`uniOp`), acting
on functions of the number of lineages,

  `∑_m (d^m / m!) (A^m P(· → j over s)) k = e^{Λ d} P(k → j over s + d)`

(`hasSum_uniOp_deathP`). The proof is algebra: in the closed form
`P(k → j over s) = ∑_i a_{k,i} e^{-C(i,2) s}` the coefficients, as functions of `k`, are eigenvectors
of `Q` with the eigenvalues `-C(i, 2)` (`uniOp_deathCoef`), and on an eigenvector the series is an
exponential series. The probability of completion from `k` lineages at `t`, `H_t(k)` (`complProb`),
is an average of these up to the next sampling time (`exists_complProb_eq`), so it has the same
series (`hasSum_uniOp_complProb`).

**The invariant** (`Encloses`): `∑_k v_k H_t(k) ≤ Z ≤ ∑_k v_k H_t(k) + e^{gap}` for the window `v` at
`t`. As `0 ≤ H_t ≤ 1`, leaving out part of the window costs at most its mass (`Encloses.drop`), and
`0 ≤ A^m H ≤ Λ^m` bounds the terms left out by the tail of the Poisson weights
(`exp_sub_le_logPoisTail`). At a sampling time `H_t` with the tip to come at `k` lineages is `H_t`
without it at `k + 1` (`complProb_cons`), and at the horizon `H` is `1` on at most one lineage.

| Theorem | Statement |
|---|---|
| `uniOp_deathCoef`, `hasSum_uniOp_deathP` | **uniformisation of the pure-death chain** |
| `hasSum_uniOp_complProb` | the same for the probability of completion between sampling times |
| `winSum_uniHorner` | the program's Horner rule is the partial sum |
| `Encloses.uniformise`, `Encloses.carry`, `Encloses.carryTips` | every step keeps the enclosure |
| `completionRun_encloses`, `completionBounds_encloses` | **`e^l ≤ Z ≤ e^l + e^e`**, for every budget, `X > 0`, tolerance and number of repeats, the tips at any intensities before the horizon |
| `log_mem_of_encloses` | then `l ≤ log Z ≤ l + e^{e - l}` |
| `logCompletionNeg_encloses` | the enclosure under exponential growth at a rate `g < 0` |
| `logExponentialCoalescentNeg_mem` | the log-density is in `[v - e^δ, v]` |
| `exponentialCoalescent_dens_mem_of_neg` | **the density of the binding is in `[e^{v - e^δ}, e^v]`** |

Not proved: that the program returns a value, or a gap below its tolerance; and rounding.
-/

open Finset MeasureTheory
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

/-! ### Uniformisation of the pure-death chain -/

/-- `Q + Λ` on functions of the number of lineages, `Q` the generator of the pure-death chain:
`(Λ - C(k, 2)) g k + C(k, 2) g (k - 1)`. Over `Λ` it is one step of the uniformised chain. -/
noncomputable def uniOp (Λ : ℝ) : Module.End ℝ (ℕ → ℝ) where
  toFun g k := (Λ - (k.choose 2 : ℝ)) * g k + (k.choose 2 : ℝ) * g (k - 1)
  map_add' f g := by funext k; simp only [Pi.add_apply]; ring
  map_smul' a g := by funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem uniOp_apply (Λ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    uniOp Λ g k = (Λ - (k.choose 2 : ℝ)) * g k + (k.choose 2 : ℝ) * g (k - 1) := rfl

/-- The powers of `uniOp` at `k` read the function at the numbers up to `k` only. -/
theorem uniOp_pow_congr (Λ : ℝ) {g g' : ℕ → ℝ} {N : ℕ} (h : ∀ k ≤ N, g k = g' k) :
    ∀ m, ∀ k ≤ N, (uniOp Λ ^ m) g k = (uniOp Λ ^ m) g' k
  | 0, k, hk => h k hk
  | m + 1, k, hk => by
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, uniOp_apply, uniOp_apply,
      uniOp_pow_congr Λ h m k hk, uniOp_pow_congr Λ h m (k - 1) (by omega)]

/-- A function with values in `[0, 1]` up to `N` goes to one with values in `[0, Λ^m]`, when
`C(N, 2) ≤ Λ`. -/
theorem uniOp_pow_bounds {Λ : ℝ} {N : ℕ} (hΛ : (N.choose 2 : ℝ) ≤ Λ) {g : ℕ → ℝ}
    (h : ∀ k ≤ N, 0 ≤ g k ∧ g k ≤ 1) :
    ∀ m, ∀ k ≤ N, 0 ≤ (uniOp Λ ^ m) g k ∧ (uniOp Λ ^ m) g k ≤ Λ ^ m
  | 0, k, hk => by simpa using h k hk
  | m + 1, k, hk => by
    rw [pow_succ', mul_apply_eq_comp, uniOp_apply]
    obtain ⟨a0, a1⟩ := uniOp_pow_bounds hΛ h m k hk
    obtain ⟨b0, b1⟩ := uniOp_pow_bounds hΛ h m (k - 1) (by omega)
    have hr0 : (0 : ℝ) ≤ (k.choose 2 : ℝ) := Nat.cast_nonneg _
    have hr1 : (k.choose 2 : ℝ) ≤ Λ :=
      le_trans (by exact_mod_cast Nat.choose_le_choose 2 hk) hΛ
    refine ⟨add_nonneg (mul_nonneg (by linarith) a0) (mul_nonneg hr0 b0), ?_⟩
    calc _ ≤ (Λ - (k.choose 2 : ℝ)) * Λ ^ m + (k.choose 2 : ℝ) * Λ ^ m :=
          add_le_add (mul_le_mul_of_nonneg_left a1 (by linarith)) (mul_le_mul_of_nonneg_left b1 hr0)
      _ = Λ ^ (m + 1) := by ring

theorem deathCoef_of_lt {j k : ℕ} (h : k < j) (i : ℕ) : deathCoef j k i = 0 := by
  cases k with
  | zero => rw [deathCoef, ite_eq_right (by omega)]
  | succ k => rw [deathCoef, ite_eq_left h]

theorem deathCoef_of_gt {j k : ℕ} (hj : 1 ≤ j) {i : ℕ} (h : k < i) : deathCoef j k i = 0 := by
  cases k with
  | zero => rw [deathCoef, ite_eq_right (by omega)]
  | succ k =>
    rw [deathCoef]
    split_ifs <;> first | rfl | omega

/-- **The coefficients of the closed form are eigenvectors of the generator**: as a function of
the number `k` of lineages at the start, `a_{k,i}` has the eigenvalue `-C(i, 2)`. -/
theorem uniOp_deathCoef (Λ : ℝ) {j : ℕ} (hj : 1 ≤ j) (i : ℕ) :
    uniOp Λ (fun k => deathCoef j k i) = (Λ - (i.choose 2 : ℝ)) • fun k => deathCoef j k i := by
  funext k
  rw [uniOp_apply, Pi.smul_apply, smul_eq_mul]
  cases k with
  | zero => simp [deathCoef_of_lt (show 0 < j by omega)]
  | succ k =>
    rw [Nat.add_sub_cancel]
    rcases lt_trichotomy (k + 1) j with h | rfl | h
    · rw [deathCoef_of_lt h, deathCoef_of_lt (show k < j by omega)]; ring
    · rw [deathCoef_self hj, deathCoef_of_lt (Nat.lt_succ_self k)]
      split_ifs with hi
      · subst hi; ring
      · ring
    · rw [deathCoef_succ (by omega)]
      split_ifs with h1 h2
      · have hr := (sub_pos.2 (choose_two_lt h1 (by omega))).ne'
        field_simp
        ring
      · subst h2
        rw [deathCoef_of_gt hj (Nat.lt_succ_self k)]; ring
      · rw [deathCoef_of_gt hj (show k < i by omega)]; ring

theorem hasSum_exp (x : ℝ) : HasSum (fun m : ℕ => x ^ m / (m ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- The series of an eigenfunction. -/
theorem hasSum_uniOp_of_eigen {Λ μ : ℝ} {v : ℕ → ℝ} (h : uniOp Λ v = μ • v) (d : ℝ) (k : ℕ) :
    HasSum (fun m : ℕ => d ^ m / (m ! : ℝ) * (uniOp Λ ^ m) v k) (Real.exp (d * μ) * v k) := by
  have hp : ∀ m, (uniOp Λ ^ m) v = μ ^ m • v := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, pow_succ']
  refine ((hasSum_exp (d * μ)).mul_right (v k)).congr_fun fun m => ?_
  rw [hp, Pi.smul_apply, smul_eq_mul, mul_pow]
  ring

theorem uniOp_deathP_zero (Λ s : ℝ) :
    uniOp Λ (fun k => deathP k 0 s) = Λ • fun k => deathP k 0 s := by
  funext k
  rw [uniOp_apply, Pi.smul_apply, smul_eq_mul]
  rcases k with _ | _ | k
  · simp [deathP]
  · simp [deathP]
  · simp only [deathP, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_one_sub_one, mul_zero, add_zero]

/-- The closed form as a sum over the exponentials, with one range for every `l ≤ k`. -/
theorem deathP_eq_sum {j : ℕ} (hj : 1 ≤ j) (k : ℕ) (s : ℝ) {l : ℕ} (hl : l ≤ k) :
    deathP l j s
      = ∑ i ∈ range (k + 1), Real.exp (-(i.choose 2 : ℝ) * s) * deathCoef j l i := by
  rcases lt_or_ge l j with h | h
  · rw [deathP, ite_eq_right (by omega), ite_eq_left h]
    exact (Finset.sum_eq_zero fun i _ => by rw [deathCoef_of_lt h, mul_zero]).symm
  · rw [deathP_eq_deathFormula hj h, deathFormula]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl)) fun i _ hi => by
      rw [deathCoef_of_gt hj (by simpa using hi), mul_zero]]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The series of a finite combination, from those of its terms: only the values up to `k`
matter. -/
theorem hasSum_uniOp_sum {Λ d : ℝ} {k : ℕ} {ι : Type*} (S : Finset ι) (b : ι → ℝ)
    (f : ι → ℕ → ℝ) (v : ι → ℝ) {g : ℕ → ℝ} (hg : ∀ l ≤ k, g l = ∑ i ∈ S, b i * f i l)
    (h : ∀ i ∈ S, HasSum (fun m : ℕ => d ^ m / (m ! : ℝ) * (uniOp Λ ^ m) (f i) k) (v i)) :
    HasSum (fun m : ℕ => d ^ m / (m ! : ℝ) * (uniOp Λ ^ m) g k) (∑ i ∈ S, b i * v i) := by
  refine (hasSum_sum fun i hi => (h i hi).mul_left (b i)).congr_fun fun m => ?_
  have hg' : ∀ l ≤ k, g l = (∑ i ∈ S, b i • f i) l := fun l hl => by
    rw [hg l hl, Finset.sum_apply]; rfl
  rw [uniOp_pow_congr Λ hg' m k le_rfl, map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Uniformisation of the pure-death chain**: for any `Λ`, with `A = Q + Λ`,
`∑_m (d^m / m!) (A^m P(· → j over s)) k = e^{Λ d} P(k → j over s + d)`. -/
theorem hasSum_uniOp_deathP (Λ s d : ℝ) (j k : ℕ) :
    HasSum (fun m : ℕ => d ^ m / (m ! : ℝ) * (uniOp Λ ^ m) (fun k => deathP k j s) k)
      (Real.exp (Λ * d) * deathP k j (s + d)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h := hasSum_uniOp_of_eigen (uniOp_deathP_zero Λ s) d k
    rwa [mul_comm d, show deathP k 0 s = deathP k 0 (s + d) by simp [deathP]] at h
  · have h := hasSum_uniOp_sum (range (k + 1)) _ (fun i l => deathCoef j l i) _
      (fun l hl => deathP_eq_sum hj k s hl)
      fun i _ => hasSum_uniOp_of_eigen (uniOp_deathCoef Λ hj i) d k
    rw [deathP_eq_sum hj k (s + d) le_rfl, Finset.mul_sum]
    convert h using 2 with i
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring

/-- The same for an average of the transition probabilities over the number of lineages at the
end. -/
theorem hasSum_uniOp_sum_deathP (Λ s d : ℝ) (G : ℕ → ℝ) (k : ℕ) :
    HasSum (fun m : ℕ => d ^ m / (m ! : ℝ)
        * (uniOp Λ ^ m) (fun k => ∑ j ∈ range (k + 1), deathP k j s * G j) k)
      (Real.exp (Λ * d) * ∑ j ∈ range (k + 1), deathP k j (s + d) * G j) := by
  have h := hasSum_uniOp_sum (range (k + 1)) G (fun j l => deathP l j s) _
    (g := fun k => ∑ j ∈ range (k + 1), deathP k j s * G j) (fun l hl => by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl)) fun j _ hj => by
        have : l < j := by simpa using hj
        rw [deathP, ite_eq_right (by omega), ite_eq_left this, mul_zero]]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _)
    fun j _ => hasSum_uniOp_deathP Λ s d j k
  rw [Finset.mul_sum]
  convert h using 2 with j
  ring

/-! ### The probability of completion from a state -/

/-- The probability of completion before the horizon `c` from `k` lineages at the intensity `t`, with
the tips to come at `M`: `lineageRec` as a real number. -/
noncomputable def complProb (c : ℝ) (M : Multiset ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  (lineageRec (ENNReal.ofReal c) t k M).toReal

theorem complProb_bounds {c : ℝ} {M : Multiset ℝ} {t : ℝ} (hM : ∀ x ∈ M, t ≤ x) (k : ℕ) :
    0 ≤ complProb c M t k ∧ complProb c M t k ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using lineageRec_le_one (ENNReal.ofReal c) _ t k M rfl hM)⟩

/-- `u` ends the interval in which nothing happens but coalescences: the horizon with no tip to
come, and otherwise the next sampling time, before the horizon. -/
def IntervalEnd (c : ℝ) (M : Multiset ℝ) (u : ℝ) : Prop :=
  (M = 0 ∧ u = c) ∨ ∃ hM : M ≠ 0, u = nextTime M hM ∧ u < c

/-- Up to the end `u` of the interval, the probability of completion is an average of
`P(k → j over u - t)`, with weights that do not depend on `t`. -/
theorem exists_complProb_eq {c : ℝ} (hc : 0 < c) {M : Multiset ℝ} {u : ℝ}
    (hu : IntervalEnd c M u) :
    ∃ G : ℕ → ℝ, ∀ t, 0 ≤ t → t ≤ u → ∀ k,
      complProb c M t k = ∑ j ∈ range (k + 1), deathP k j (u - t) * G j := by
  rcases hu with ⟨rfl, rfl⟩ | ⟨hM, rfl, huc⟩
  · refine ⟨fun j => if j ≤ 1 then 1 else 0, fun t ht htu k => ?_⟩
    rw [complProb, lineageRec_zero_eq_finalProb _ ht, finalProb]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [deathP]
    · rw [ite_eq_right (by omega), ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc.le,
        (deathTrans_eq_deathP k 1 htu).2, ENNReal.toReal_ofReal (deathTrans_eq_deathP k 1 htu).1,
        Finset.sum_eq_single 1]
      · simp
      · intro j _ hj
        rcases Nat.eq_zero_or_pos j with rfl | hj'
        · rw [deathP, ite_eq_left rfl, ite_eq_right (by omega), zero_mul]
        · simp only
          rw [ite_eq_right (by omega), mul_zero]
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
  · set u := nextTime M hM
    refine ⟨fun j => (lineageRec (ENNReal.ofReal c) u (j + M.count u) (M.filter (u < ·))).toReal,
      fun t ht htu k => ?_⟩
    rw [complProb, lineageRec_eq_tsum_deathTrans _ hM ((ENNReal.ofReal_lt_ofReal_iff hc).2 huc) k t
      htu, tsum_eq_sum (s := range (k + 1)) fun j hj => by
        rw [deathTrans_eq_zero_of_lt k j t _ (by simpa using hj), zero_mul], ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.toReal_mul, (deathTrans_eq_deathP k j htu).2,
        ENNReal.toReal_ofReal (deathTrans_eq_deathP k j htu).1]
    · intro j _
      refine ENNReal.mul_ne_top ?_ ?_
      · rw [(deathTrans_eq_deathP k j htu).2]; exact ENNReal.ofReal_ne_top
      · exact ne_top_of_le_ne_top ENNReal.one_ne_top (lineageRec_le_one _ _ _ _ _ rfl
          fun x hx => (Multiset.mem_filter.1 hx).2.le)

/-- **Uniformisation of the probability of completion**: over `(t, t + d)` in an interval without
sampling times, `e^{Λ d} H_t(k) = ∑_m (d^m / m!) (A^m H_{t+d})(k)`. -/
theorem hasSum_uniOp_complProb (Λ : ℝ) {c : ℝ} (hc : 0 < c) {M : Multiset ℝ} {u : ℝ}
    (hu : IntervalEnd c M u) {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (htd : t + d ≤ u) (k : ℕ) :
    HasSum (fun m : ℕ => d ^ m / (m ! : ℝ) * (uniOp Λ ^ m) (complProb c M (t + d)) k)
      (Real.exp (Λ * d) * complProb c M t k) := by
  obtain ⟨G, hG⟩ := exists_complProb_eq hc hu
  have h := hasSum_uniOp_sum_deathP Λ (u - (t + d)) d G k
  rw [show u - (t + d) + d = u - t by ring, ← hG t ht (by linarith) k] at h
  rwa [show complProb c M (t + d)
    = fun k => ∑ j ∈ range (k + 1), deathP k j (u - (t + d)) * G j from
      funext fun l => hG (t + d) (by linarith) htd l]

theorem deathTrans_self (k j : ℕ) (t : ℝ) : deathTrans k j t t = if j = k then 1 else 0 := by
  cases k with
  | zero => rw [deathTrans_zero]
  | succ k => rw [deathTrans_succ]; simp

/-- At a sampling time before the horizon the new tips are added. -/
theorem lineageRec_nextTime {c : ℝ≥0∞} {M : Multiset ℝ} (hM : M ≠ 0)
    (hc : ENNReal.ofReal (nextTime M hM) < c) (k : ℕ) :
    lineageRec c (nextTime M hM) k M
      = lineageRec c (nextTime M hM) (k + M.count (nextTime M hM))
          (M.filter (nextTime M hM < ·)) := by
  rw [lineageRec_eq_tsum_deathTrans c hM hc k _ le_rfl, tsum_eq_single k fun j hj => by
    rw [deathTrans_self, ite_eq_right hj, zero_mul], deathTrans_self, ite_eq_left rfl, one_mul]

theorem nextTime_eq {M : Multiset ℝ} (hM : M ≠ 0) {x : ℝ} (hx : x ∈ M) (h : ∀ y ∈ M, x ≤ y) :
    nextTime M hM = x :=
  le_antisymm (nextTime_le hM hx) (h _ (nextTime_mem hM))

/-- **One tip at its sampling time** `x`, the first of those to come: one lineage more. The tips of
one age may be added one at a time. -/
theorem complProb_cons {c x : ℝ} (hc : 0 < c) (hx : x < c) {M : Multiset ℝ} (hM : ∀ y ∈ M, x ≤ y)
    (k : ℕ) : complProb c (x ::ₘ M) x k = complProb c M x (k + 1) := by
  have h0 : x ::ₘ M ≠ 0 := Multiset.cons_ne_zero
  have hn : nextTime (x ::ₘ M) h0 = x :=
    nextTime_eq h0 (Multiset.mem_cons_self _ _) fun y hy => by
      rcases Multiset.mem_cons.1 hy with rfl | hy
      exacts [le_rfl, hM y hy]
  have hxc : ENNReal.ofReal x < ENNReal.ofReal c := (ENNReal.ofReal_lt_ofReal_iff hc).2 hx
  have h1 := lineageRec_nextTime (c := ENNReal.ofReal c) h0 (by rwa [hn]) k
  rw [hn, Multiset.count_cons_self, Multiset.filter_cons_of_neg _ (lt_irrefl x)] at h1
  unfold complProb
  rw [h1]
  congr 1
  by_cases hxM : x ∈ M
  · have hM0 : M ≠ 0 := fun h => by simp [h] at hxM
    have hn' : nextTime M hM0 = x := nextTime_eq hM0 hxM hM
    have h2 := lineageRec_nextTime (c := ENNReal.ofReal c) hM0 (by rwa [hn']) (k + 1)
    rw [hn'] at h2
    rw [h2]
    congr 1
    omega
  · rw [Multiset.count_eq_zero_of_notMem hxM, Multiset.filter_eq_self.2 fun y hy =>
      lt_of_le_of_ne (hM y hy) fun h => hxM (h ▸ hy)]

/-! ### Sums over a window -/

theorem exp_logAdd (a b : ℝ) : Real.exp (logAdd a b) = Real.exp a + Real.exp b := by
  have h : ∀ a b : ℝ, Real.exp (b + Real.log (1 + Real.exp (a - b))) = Real.exp a + Real.exp b :=
    fun a b => by
      rw [Real.exp_add, Real.exp_log (by positivity), mul_add, mul_one, ← Real.exp_add,
        add_sub_cancel, add_comm]
  show Real.exp (if ExpLog.ble a b = true then _ else _) = _
  split_ifs
  · exact h a b
  · exact (h b a).trans (add_comm _ _)

theorem pairsOf_eq (k : ℕ) : pairsOf k = k.choose 2 := (Nat.choose_two_right k).symm

/-- `∑_i e^{a_i} h(K - i)`: the average of `h` over the window `a` with the top `K`. -/
noncomputable def winSum (K : ℕ) (a : Array ℝ) (h : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range a.size, Real.exp (a.getD i 0) * h (K - i)

theorem getD_ofFn {n : ℕ} (f : Fin n → ℝ) {i : ℕ} (hi : i < n) :
    (Array.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi)]
  simp

theorem lookUp_ofFn (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    lookUp (Array.ofFn (n := n) fun i => f i.1) f i = f i := by
  unfold lookUp
  split_ifs <;> simp

theorem exp_logStay {K : ℕ} (i : ℕ) :
    Real.exp (logStay K i) = ((K.choose 2 : ℝ) + 1) - ((K - i).choose 2 : ℝ) := by
  have h : (K - i).choose 2 ≤ K.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le _ _)
  show Real.exp (Real.log ((pairsOf K + 1 - pairsOf (K - i) : ℕ) : ℝ)) = _
  rw [pairsOf_eq, pairsOf_eq, Real.exp_log (by exact_mod_cast (by omega)),
    Nat.cast_sub (by omega)]
  push_cast
  ring

theorem exp_logMove {K i : ℕ} (hi : i + 2 ≤ K) :
    Real.exp (logMove K i) = ((K - i).choose 2 : ℝ) := by
  show Real.exp (Real.log ((pairsOf (K - i) : ℕ) : ℝ)) = _
  rw [pairsOf_eq, Real.exp_log]
  exact_mod_cast Nat.choose_pos (by omega)

/-- **One step of Horner's rule**: `y ↦ w + e^{lq} y A`, tested against any `h`. -/
theorem winSum_uniStep {K : ℕ} {st mv : Array ℝ} (hst : ∀ i, lookUp st (logStay K) i = logStay K i)
    (hmv : ∀ i, lookUp mv (logMove K) i = logMove K i) (lq : ℝ) {w y : Array ℝ}
    (hw : w.size ≤ y.size) (hy : 1 ≤ y.size) (hK : y.size ≤ K) (h : ℕ → ℝ) :
    winSum K (uniStep K st mv lq w y) h
      = winSum K w h + Real.exp lq * winSum K y (uniOp ((K.choose 2 : ℝ) + 1) h) := by
  set n := y.size with hn
  set q := Real.exp lq
  set Y : ℕ → ℝ := fun i => Real.exp (y.getD i 0)
  set S : ℕ → ℝ := fun i => ((K.choose 2 : ℝ) + 1) - ((K - i).choose 2 : ℝ)
  set R : ℕ → ℝ := fun i => ((K - i).choose 2 : ℝ)
  set E : ℕ → ℝ := fun i => (if i < n then q * S i * Y i else 0)
    + (if 1 ≤ i then q * R (i - 1) * Y (i - 1) else 0)
    + (if i < w.size then Real.exp (w.getD i 0) else 0) with hE
  have hsize : (uniStep K st mv lq w y).size = min K (n + 1) := by simp [uniStep, hn]
  have hget : ∀ i < min K (n + 1), Real.exp ((uniStep K st mv lq w y).getD i 0) = E i := by
    intro i hi
    have hiK : i < K := lt_of_lt_of_le hi (min_le_left _ _)
    have hin : i < n + 1 := lt_of_lt_of_le hi (min_le_right _ _)
    have hstay : Real.exp (lq + logStay K i + y.getD i 0) = q * S i * Y i := by
      rw [Real.exp_add, Real.exp_add, exp_logStay]
    have hmove : 1 ≤ i → Real.exp (lq + logMove K (i - 1) + y.getD (i - 1) 0)
        = q * R (i - 1) * Y (i - 1) := fun h1 => by
      rw [Real.exp_add, Real.exp_add, exp_logMove (by omega)]
    unfold uniStep
    rw [getD_ofFn _ hi]
    simp only [hst, hmv, ← hn, hE]
    by_cases h1 : i < n
    · by_cases h2 : 1 ≤ i <;> by_cases h3 : i < w.size <;>
        simp only [h1, h2, h3, ↓reduceIte, exp_logAdd, hstay, add_zero]
      · rw [hmove h2]
      · rw [hmove h2]
    · have h2 : 1 ≤ i := by omega
      have h3 : ¬ i < w.size := by omega
      simp only [h1, h2, h3, ↓reduceIte, hmove h2, add_zero, zero_add]
  have hext : ∑ i ∈ range (min K (n + 1)), E i * h (K - i)
      = ∑ i ∈ range (n + 1), E i * h (K - i) := by
    rcases Nat.lt_or_ge n K with hnK | hnK
    · rw [min_eq_right (by omega)]
    · have hnK' : n = K := le_antisymm hK hnK
      rw [min_eq_left (by omega), Finset.sum_range_succ, ← hnK']
      have : E n = 0 := by
        have h1 : R (n - 1) = 0 := by
          show (((K - (n - 1)).choose 2 : ℕ) : ℝ) = 0
          rw [show K - (n - 1) = 1 by omega]; simp
        simp only [hE, lt_irrefl, ↓reduceIte, h1, mul_zero, zero_mul, ite_self, zero_add]
        rw [ite_eq_right (by omega)]
      rw [this, zero_mul, add_zero]
  unfold winSum
  rw [hsize, Finset.sum_congr rfl fun i hi => by rw [hget i (Finset.mem_range.1 hi)], hext]
  simp only [hE, add_mul, Finset.sum_add_distrib]
  have e1 : ∑ i ∈ range (n + 1), (if i < n then q * S i * Y i else 0) * h (K - i)
      = ∑ i ∈ range n, q * S i * Y i * h (K - i) := by
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl n), zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.1 hi)]
  have e2 : ∑ i ∈ range (n + 1), (if 1 ≤ i then q * R (i - 1) * Y (i - 1) else 0) * h (K - i)
      = ∑ i ∈ range n, q * R i * Y i * h (K - i - 1) := by
    rw [Finset.sum_range_succ']
    simp [Nat.sub_sub]
  have e3 : ∑ i ∈ range (n + 1), (if i < w.size then Real.exp (w.getD i 0) else 0) * h (K - i)
      = ∑ i ∈ range w.size, Real.exp (w.getD i 0) * h (K - i) := by
    rw [← Finset.sum_subset (Finset.range_mono (show w.size ≤ n + 1 by omega)) fun i _ hi => by
      rw [ite_eq_right (by simpa using hi), zero_mul]]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.1 hi)]
  rw [e1, e2, e3, ← Finset.sum_add_distrib, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [uniOp_apply]
  ring

/-- **Horner's rule**: from `y`, `m` steps give
`∑_{i < m} (d^i / i!) w A^i + (d^m / m!) y A^m`. -/
theorem winSum_uniHorner {K : ℕ} {st mv : Array ℝ}
    (hst : ∀ i, lookUp st (logStay K) i = logStay K i)
    (hmv : ∀ i, lookUp mv (logMove K) i = logMove K i) {d : ℝ} (hd : 0 < d) (w : Array ℝ) :
    ∀ (m : ℕ) (y : Array ℝ), w.size ≤ y.size → 1 ≤ y.size → y.size ≤ K →
      1 ≤ (uniHorner K st mv (Real.log d) w m y).size
        ∧ (uniHorner K st mv (Real.log d) w m y).size ≤ K
        ∧ ∀ h, winSum K (uniHorner K st mv (Real.log d) w m y) h
          = ∑ i ∈ range m, d ^ i / (i ! : ℝ)
                * winSum K w ((uniOp ((K.choose 2 : ℝ) + 1) ^ i) h)
              + d ^ m / (m ! : ℝ) * winSum K y ((uniOp ((K.choose 2 : ℝ) + 1) ^ m) h)
  | 0, y, _, hy, hK => ⟨hy, hK, fun h => by simp [uniHorner]⟩
  | m + 1, y, hw, hy, hK => by
    set y' := uniStep K st mv (Real.log d - Real.log ((m + 1 : ℕ) : ℝ)) w y with hy'
    have hs : y'.size = min K (y.size + 1) := by simp [hy', uniStep]
    obtain ⟨h1, h2, h3⟩ := winSum_uniHorner hst hmv hd w m y' (by omega) (by omega) (by omega)
    refine ⟨h1, h2, fun h => (h3 h).trans ?_⟩
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [hy', winSum_uniStep hst hmv _ hw hy hK, Real.exp_sub, Real.exp_log hd, Real.exp_log hm,
      Finset.sum_range_succ, pow_succ' (uniOp _), mul_apply_eq_comp, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-! ### The tail of the Poisson weights -/

/-- The bound of the program on the tail of the exponential series: for `x > 0`,
`0 ≤ e^x - ∑_{i ≤ m} x^i / i! ≤ e^x e^{logPoisTail x m}`. -/
theorem exp_sub_le_logPoisTail {x : ℝ} (hx : 0 < x) (m : ℕ) :
    0 ≤ Real.exp x - ∑ i ∈ range (m + 1), x ^ i / (i ! : ℝ)
      ∧ Real.exp x - ∑ i ∈ range (m + 1), x ^ i / (i ! : ℝ)
        ≤ Real.exp x * Real.exp (logPoisTail x m) := by
  have hnn : ∀ i : ℕ, 0 ≤ x ^ i / (i ! : ℝ) := fun i => by positivity
  have hs := hasSum_exp x
  refine ⟨sub_nonneg.2 (sum_le_hasSum _ (fun i _ => hnn i) hs), ?_⟩
  unfold logPoisTail
  by_cases hm : ((m + 2 : ℕ) : ℝ) ≤ x
  · rw [ite_eq_left (by simpa [ExpLog.ble, ExpLog.ofNat] using hm), Real.exp_zero, mul_one]
    exact sub_le_self _ (Finset.sum_nonneg fun i _ => hnn i)
  · rw [ite_eq_right (by simpa [ExpLog.ble, ExpLog.ofNat] using hm)]
    have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hq : x / ((m + 2 : ℕ) : ℝ) < 1 := (div_lt_one hm2).2 (not_le.1 hm)
    have hq0 : 0 ≤ x / ((m + 2 : ℕ) : ℝ) := by positivity
    have htail := (hasSum_nat_add_iff' (m + 1)).2 hs
    have hgeo := (hasSum_geometric_of_lt_one hq0 hq).mul_left (x ^ (m + 1) / ((m + 1)! : ℝ))
    refine (hasSum_le (fun i => ?_) htail hgeo).trans (le_of_eq ?_)
    · have hf : ((m + 1)! : ℝ) * ((m + 2 : ℕ) : ℝ) ^ i ≤ ((i + (m + 1))! : ℝ) := by
        have := Nat.factorial_mul_pow_le_factorial (m := m + 1) (n := i)
        rw [add_comm i]
        exact_mod_cast this
      rw [div_pow, div_mul_div_comm, pow_add, mul_comm (x ^ i)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf
    · show _ = Real.exp x * Real.exp (((m + 1 : ℕ) : ℝ) * Real.log x - x - logFact (m + 1)
        - Real.log (1 - x / ((m + 2 : ℕ) : ℝ)))
      rw [logFact_eq, Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log (sub_pos.2 hq),
        Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log hx]
      field_simp

/-! ### The enclosure, kept by every step -/

/-- The window `s` encloses `Z` when `h` is the probability of completion from each number of
lineages: `Z` is between the average of `h` over the window and that plus `e^{gap}`. The window is
not empty and has no more entries than its top (one, for the top `0`). -/
structure Encloses (s : LineageWindow ℝ) (h : ℕ → ℝ) (Z : ℝ) : Prop where
  pos : 1 ≤ s.logs.size
  le : s.logs.size ≤ max 1 s.top
  lower : winSum s.top s.logs h ≤ Z
  upper : Z ≤ winSum s.top s.logs h + Real.exp s.gap

theorem exp_logSumExp_toList {a : Array ℝ} (h : 1 ≤ a.size) :
    Real.exp (logSumExp a.toList) = ∑ i ∈ range a.size, Real.exp (a.getD i 0) := by
  rw [exp_logSumExp (by intro h'; have := congrArg List.length h'; simp at this; simp [this] at h),
    ← sum_map_range]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp at h1
  simp [Array.getD_eq_getD_getElem?, h1]

theorem getD_extract (a : Array ℝ) {i j k : ℕ} (hj : j ≤ a.size) (h : k < j - i) :
    (a.extract i j).getD k 0 = a.getD (i + k) 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract,
    ite_eq_left (by omega)]

/-- Leaving out part of the window: what it adds to the average of a function with values in
`[0, 1]` is between `0` and its mass. -/
theorem Encloses.drop {s : LineageWindow ℝ} {h : ℕ → ℝ} {Z : ℝ} (hs : Encloses s h Z)
    (hh : ∀ k ≤ s.top, 0 ≤ h k ∧ h k ≤ 1) {a : Array ℝ} {K i j : ℕ} (hij : i < j)
    (hj : j ≤ s.logs.size) (ha1 : 1 ≤ a.size) (ha2 : a.size ≤ max 1 K)
    (hsplit : winSum s.top s.logs h
      = winSum K a h + ∑ l ∈ Finset.Ico i j, Real.exp (s.logs.getD l 0) * h (s.top - l)) :
    Encloses ⟨K, a, logAdd s.gap (logSumExp (s.logs.extract i j).toList)⟩ h Z := by
  have hsz : (s.logs.extract i j).size = j - i := by simp; omega
  have hmass : Real.exp (logSumExp (s.logs.extract i j).toList)
      = ∑ l ∈ Finset.Ico i j, Real.exp (s.logs.getD l 0) := by
    rw [exp_logSumExp_toList (by omega), hsz, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun k hk => by rw [getD_extract _ hj (Finset.mem_range.1 hk)]
  have h0 : 0 ≤ ∑ l ∈ Finset.Ico i j, Real.exp (s.logs.getD l 0) * h (s.top - l) :=
    Finset.sum_nonneg fun l _ => mul_nonneg (Real.exp_pos _).le (hh _ (Nat.sub_le _ _)).1
  have h1 : ∑ l ∈ Finset.Ico i j, Real.exp (s.logs.getD l 0) * h (s.top - l)
      ≤ ∑ l ∈ Finset.Ico i j, Real.exp (s.logs.getD l 0) :=
    Finset.sum_le_sum fun l _ =>
      mul_le_of_le_one_right (Real.exp_pos _).le (hh _ (Nat.sub_le _ _)).2
  have hl := hs.lower
  have hu := hs.upper
  refine ⟨ha1, ha2, ?_, ?_⟩
  · show winSum K a h ≤ Z
    linarith
  · show Z ≤ winSum K a h + Real.exp (logAdd _ _)
    rw [exp_logAdd, hmass]
    linarith

theorem Encloses.dropTop {s : LineageWindow ℝ} {h : ℕ → ℝ} {Z : ℝ} (hs : Encloses s h Z)
    (hh : ∀ k ≤ s.top, 0 ≤ h k ∧ h k ≤ 1) (j : ℕ) :
    Encloses (dropTop j s) h Z ∧ (HTree.dropTop j s).top ≤ s.top := by
  unfold HTree.dropTop
  simp only
  set l := min j (s.logs.size - 1) with hl
  have hp := hs.pos
  have hle := hs.le
  split_ifs with h0
  · exact ⟨hs, le_rfl⟩
  · have hsz : (s.logs.extract l s.logs.size).size = s.logs.size - l := by simp
    refine ⟨hs.drop hh (by omega) (by omega) (by omega) (by omega) ?_, Nat.sub_le _ _⟩
    unfold winSum
    rw [hsz, ← Finset.sum_range_add_sum_Ico _ (show l ≤ s.logs.size by omega), add_comm,
      Finset.sum_Ico_eq_sum_range, ← Finset.range_eq_Ico]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [getD_extract _ le_rfl (Finset.mem_range.1 hi), Nat.sub_sub]

theorem Encloses.dropBottom {s : LineageWindow ℝ} {h : ℕ → ℝ} {Z : ℝ} (hs : Encloses s h Z)
    (hh : ∀ k ≤ s.top, 0 ≤ h k ∧ h k ≤ 1) (j : ℕ) :
    Encloses (dropBottom j s) h Z ∧ (HTree.dropBottom j s).top ≤ s.top := by
  unfold HTree.dropBottom
  simp only
  set l := min j (s.logs.size - 1) with hl
  have hp := hs.pos
  have hle := hs.le
  split_ifs with h0
  · exact ⟨hs, le_rfl⟩
  · have hsz : (s.logs.extract 0 (s.logs.size - l)).size = s.logs.size - l := by simp
    have hsplit : winSum s.top s.logs h = winSum s.top (s.logs.extract 0 (s.logs.size - l)) h
        + ∑ i ∈ Finset.Ico (s.logs.size - l) s.logs.size,
            Real.exp (s.logs.getD i 0) * h (s.top - i) := by
      have h1 := Finset.sum_range_add_sum_Ico
        (fun i => Real.exp (s.logs.getD i 0) * h (s.top - i)) (Nat.sub_le s.logs.size l)
      refine h1.symm.trans (congrArg (· + _) ?_)
      unfold winSum
      rw [hsz]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [getD_extract _ (Nat.sub_le _ _) (by simpa using hi), Nat.zero_add]
    exact ⟨hs.drop hh (i := s.logs.size - l) (j := s.logs.size) (by omega) le_rfl
      (by rw [hsz]; omega) (by rw [hsz]; omega) hsplit, le_rfl⟩

theorem Encloses.trim {s : LineageWindow ℝ} {h : ℕ → ℝ} {Z : ℝ} (hs : Encloses s h Z)
    (hh : ∀ k ≤ s.top, 0 ≤ h k ∧ h k ≤ 1) (le : ℝ) : Encloses (trim le s) h Z := by
  unfold HTree.trim
  obtain ⟨h1, h2⟩ := hs.dropTop hh
    (dropCount le (fun i => s.logs.getD i 0) (s.logs.size - 1) 0 0)
  exact (h1.dropBottom (fun k hk => hh k (hk.trans h2)) _).1

theorem winSum_congr {K : ℕ} {a : Array ℝ} {h h' : ℕ → ℝ} (H : ∀ k ≤ K, h k = h' k) :
    winSum K a h = winSum K a h' :=
  Finset.sum_congr rfl fun _ _ => by rw [H _ (Nat.sub_le _ _)]

theorem winSum_nonneg {K : ℕ} {a : Array ℝ} {h : ℕ → ℝ} (H : ∀ k ≤ K, 0 ≤ h k) :
    0 ≤ winSum K a h :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (H _ (Nat.sub_le _ _))

theorem winSum_le {K : ℕ} {a : Array ℝ} {h : ℕ → ℝ} {b : ℝ} (H : ∀ k ≤ K, h k ≤ b) :
    winSum K a h ≤ b * ∑ i ∈ range a.size, Real.exp (a.getD i 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun _ _ => ?_
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left (H _ (Nat.sub_le _ _)) (Real.exp_pos _).le

theorem winSum_map_sub (K : ℕ) (a : Array ℝ) (x : ℝ) (h : ℕ → ℝ) :
    winSum K (a.map fun z => z - x) h = Real.exp (-x) * winSum K a h := by
  unfold winSum
  rw [Array.size_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have : (a.map fun z => z - x).getD i 0 = a.getD i 0 - x := by
    simp [Array.getD_eq_getD_getElem?, hi']
  rw [this, sub_eq_add_neg, Real.exp_add]
  ring

/-- **One step of uniformisation keeps the enclosure**, whatever the number of terms and what is
left out at the ends of the window. -/
theorem Encloses.uniformise {c : ℝ} (hc : 0 < c) {M : Multiset ℝ} {u : ℝ}
    (hu : IntervalEnd c M u) (hM : ∀ x ∈ M, u ≤ x) {t d : ℝ} (ht : 0 ≤ t) (hd : 0 < d)
    (htd : t + d ≤ u) {s : LineageWindow ℝ} {Z : ℝ} (hK : 2 ≤ s.top)
    (hs : Encloses s (complProb c M t) Z) (le : ℝ) :
    Encloses (uniformise le s d) (complProb c M (t + d)) Z := by
  have hb : ∀ k ≤ s.top, 0 ≤ complProb c M (t + d) k ∧ complProb c M (t + d) k ≤ 1 :=
    fun k _ => complProb_bounds (fun x hx => htd.trans (hM x hx)) k
  unfold HTree.uniformise
  simp only
  set K := s.top
  set a := s.logs with ha
  have hx : (ExpLog.ofNat (pairsOf K + 1) : ℝ) * d = ((K.choose 2 : ℝ) + 1) * d := by
    show ((pairsOf K + 1 : ℕ) : ℝ) * d = _
    rw [pairsOf_eq]; push_cast; ring
  rw [hx]
  set Λ : ℝ := (K.choose 2 : ℝ) + 1 with hΛ
  set x := Λ * d with hxdef
  have hΛ0 : 0 < Λ := by positivity
  have hx0 : 0 < x := mul_pos hΛ0 hd
  set m := poisTerms x (ExpLog.log x) (le - logSumExp a.toList) 1000000 0 (-x)
  set h' := complProb c M (t + d)
  set mass := ∑ i ∈ range a.size, Real.exp (a.getD i 0) with hmass
  have hm0 : 0 ≤ mass := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hsize : a.size ≤ K := by
    have h1 : a.size ≤ max 1 K := hs.le
    omega
  obtain ⟨y1, y2, y3⟩ := winSum_uniHorner (lookUp_ofFn (min K (a.size + m)) (logStay K))
    (lookUp_ofFn (min K (a.size + m)) (logMove K)) hd a m a le_rfl hs.pos hsize
  refine Encloses.trim (h := h') (Z := Z) ?_ ?_ le
  swap
  · exact hb
  refine ⟨by rw [Array.size_map]; exact y1,
    by rw [Array.size_map]; exact y2.trans (le_max_right _ _), ?_, ?_⟩
  all_goals
    set S : ℕ → ℝ := fun i => d ^ i / (i ! : ℝ) * winSum K a ((uniOp Λ ^ i) h') with hS
    have hbd := uniOp_pow_bounds (Λ := Λ) (N := K) (by rw [hΛ]; linarith) hb
    have hsum : HasSum S (Real.exp x * winSum K a (complProb c M t)) := by
      have := hasSum_sum (s := range a.size) fun i _ =>
        (hasSum_uniOp_complProb Λ hc hu ht hd.le htd (K - i)).mul_left (Real.exp (a.getD i 0))
      convert this using 1
      · funext l
        simp only [hS, winSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      · simp only [winSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    have hS0 : ∀ i, 0 ≤ S i := fun i =>
      mul_nonneg (by positivity) (winSum_nonneg fun k hk => (hbd i k hk).1)
    have hS1 : ∀ i, S i ≤ x ^ i / (i ! : ℝ) * mass := fun i => by
      calc S i ≤ d ^ i / (i ! : ℝ) * (Λ ^ i * mass) :=
            mul_le_mul_of_nonneg_left (winSum_le fun k hk => (hbd i k hk).2) (by positivity)
        _ = _ := by rw [hxdef, mul_pow]; ring
    have hy : winSum K (uniHorner K (Array.ofFn fun i : Fin (min K (a.size + m)) => logStay K i.1)
        (Array.ofFn fun i : Fin (min K (a.size + m)) => logMove K i.1) (Real.log d) a m a) h'
        = ∑ i ∈ range (m + 1), S i := by
      rw [y3, Finset.sum_range_succ]
    have hlow := sum_le_hasSum (range (m + 1)) (fun i _ => hS0 i) hsum
    have hup := sum_le_hasSum (range (m + 1)) (fun i _ => sub_nonneg.2 (hS1 i))
      (((hasSum_exp x).mul_right mass).sub hsum)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hup
    have hP := (exp_sub_le_logPoisTail hx0 m).2
    have hexp : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have he0 := (Real.exp_pos (-x)).le
  · show winSum K (Array.map (fun z => z - x) _) h' ≤ Z
    rw [winSum_map_sub]
    refine le_trans ?_ hs.lower
    calc _ = Real.exp (-x) * ∑ i ∈ range (m + 1), S i := by rw [← hy]; rfl
      _ ≤ Real.exp (-x) * (Real.exp x * winSum K a (complProb c M t)) :=
          mul_le_mul_of_nonneg_left hlow he0
      _ = winSum K a (complProb c M t) := by rw [← mul_assoc, hexp, one_mul]
  · show Z ≤ winSum K (Array.map (fun z => z - x) _) h'
      + Real.exp (logAdd s.gap (logPoisTail x m + logSumExp a.toList))
    rw [winSum_map_sub, exp_logAdd, Real.exp_add, exp_logSumExp_toList hs.pos]
    refine hs.upper.trans ?_
    have h1 : winSum K a (complProb c M t)
        ≤ Real.exp (-x) * ∑ i ∈ range (m + 1), S i + Real.exp (logPoisTail x m) * mass := by
      calc winSum K a (complProb c M t)
          = Real.exp (-x) * (Real.exp x * winSum K a (complProb c M t)) := by
            rw [← mul_assoc, hexp, one_mul]
        _ ≤ Real.exp (-x) * (∑ i ∈ range (m + 1), S i
              + Real.exp x * Real.exp (logPoisTail x m) * mass) :=
            mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hP hm0]) he0
        _ = _ := by rw [mul_add, ← mul_assoc, ← mul_assoc, hexp, one_mul]
    rw [← hy] at h1
    have h2 : winSum s.top s.logs (complProb c M t) = winSum K a (complProb c M t) := rfl
    rw [h2]
    refine (add_le_add_left h1 _).trans (le_of_eq ?_)
    show _ = _ + (_ + _)
    rw [add_assoc, add_comm (Real.exp s.gap)]
    rfl

/-- With at most one lineage nothing changes before the end of the interval. -/
theorem complProb_of_le_one {c : ℝ} (hc : 0 < c) {M : Multiset ℝ} {u : ℝ}
    (hu : IntervalEnd c M u) {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (htd : t + d ≤ u) {k : ℕ}
    (hk : k ≤ 1) : complProb c M t k = complProb c M (t + d) k := by
  have h := hasSum_uniOp_complProb 0 hc hu ht hd htd k
  have hk0 : k.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h' := hasSum_single (f := fun m : ℕ => d ^ m / (m ! : ℝ)
      * (uniOp 0 ^ m) (complProb c M (t + d)) k) 0 fun m hm => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [pow_succ' (uniOp 0), mul_apply_eq_comp, uniOp_apply, hk0]
    simp
  have := h.unique h'
  simpa using this

theorem Encloses.uniformiseAll {c : ℝ} (hc : 0 < c) {M : Multiset ℝ} {u : ℝ}
    (hu : IntervalEnd c M u) (hM : ∀ x ∈ M, u ≤ x) {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d)
    (htd : t + d ≤ u) {s : LineageWindow ℝ} {Z : ℝ} (hs : Encloses s (complProb c M t) Z)
    (le : ℝ) : Encloses (uniformiseAll le s d) (complProb c M (t + d)) Z := by
  unfold HTree.uniformiseAll
  split_ifs with h
  · by_cases hd0 : d = 0
    · subst hd0; rwa [add_zero]
    · have h1 : s.top ≤ 1 := h.resolve_right fun h' => hd0 (le_antisymm (by
        simpa [ExpLog.ble] using h') hd)
      have := winSum_congr (a := s.logs) fun k (hk : k ≤ s.top) =>
        complProb_of_le_one hc hu ht hd htd (hk.trans h1)
      exact ⟨hs.pos, hs.le, this ▸ hs.lower, this ▸ hs.upper⟩
  · have h1 : ¬ s.top ≤ 1 := fun h' => h (Or.inl h')
    have h2 : 0 < d := by
      by_contra h'
      exact h (Or.inr (by simpa [ExpLog.ble] using h'))
    exact hs.uniformise hc hu hM ht h2 htd (by omega) le

/-- **The window carried over an interval without sampling times keeps the enclosure**, for every
`X > 0` and whatever the fuel. -/
theorem Encloses.carry {X : ℝ} (hX : 0 < X) {c : ℝ} (hc : 0 < c) {M : Multiset ℝ} {u : ℝ}
    (hu : IntervalEnd c M u) (hM : ∀ x ∈ M, u ≤ x) (le : ℝ) {Z : ℝ} :
    ∀ (fuel : ℕ) {s : LineageWindow ℝ} {t d : ℝ}, 0 ≤ t → 0 ≤ d → t + d ≤ u →
      Encloses s (complProb c M t) Z →
      Encloses (carry X le fuel s d) (complProb c M (t + d)) Z
  | 0, s, t, d, ht, hd, htd, hs => hs.uniformiseAll hc hu hM ht hd htd le
  | fuel + 1, s, t, d, ht, hd, htd, hs => by
    rw [HTree.carry]
    split_ifs with h
    · exact hs.uniformiseAll hc hu hM ht hd htd le
    · have hΛ : (0 : ℝ) < ((pairsOf s.top + 1 : ℕ) : ℝ) := by positivity
      have h1 : X < ((pairsOf s.top + 1 : ℕ) : ℝ) * d := by
        by_contra h'
        exact h (Or.inr (by simpa [ExpLog.ble, ExpLog.ofNat] using h'))
      set e : ℝ := X / ((pairsOf s.top + 1 : ℕ) : ℝ) with he
      have he0 : 0 ≤ e := by positivity
      have hed : e ≤ d := by
        rw [he, div_le_iff₀ hΛ, mul_comm]
        exact h1.le
      have hstep := hs.uniformiseAll hc hu hM ht he0 (by linarith) le
      have := Encloses.carry hX hc hu hM le fuel (t := t + e) (d := d - e) (by linarith)
        (by linarith) (by linarith) hstep
      rwa [show t + e + (d - e) = t + d by ring] at this

/-- One more tip: the window moves up by one. -/
theorem Encloses.shift {c x : ℝ} (hc : 0 < c) (hx : x < c) {M : Multiset ℝ}
    (hM : ∀ y ∈ M, x ≤ y) {s : LineageWindow ℝ} {Z : ℝ}
    (hs : Encloses s (complProb c (x ::ₘ M) x) Z) :
    Encloses ⟨s.top + 1, s.logs, s.gap⟩ (complProb c M x) Z := by
  have hle := hs.le
  have h : winSum (s.top + 1) s.logs (complProb c M x)
      = winSum s.top s.logs (complProb c (x ::ₘ M) x) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [complProb_cons hc hx hM, show s.top + 1 - i = s.top - i + 1 by omega]
  exact ⟨hs.pos, by show s.logs.size ≤ max 1 (s.top + 1); omega, h ▸ hs.lower, h ▸ hs.upper⟩

/-- **The whole computation keeps the enclosure**: from the intensity `c - r` to the horizon, the
tips to come at `c - x`, `x` in the list. -/
theorem Encloses.carryTips {X : ℝ} (hX : 0 < X) {c : ℝ} (hc : 0 < c) (le : ℝ) {Z : ℝ} :
    ∀ (rs : List ℝ) {s : LineageWindow ℝ} {r : ℝ}, 0 ≤ r → r ≤ c → (∀ x ∈ rs, 0 < x ∧ x ≤ r) →
      rs.Pairwise (fun a b => b ≤ a) →
      Encloses s (complProb c ((rs.map fun x => c - x : List ℝ) : Multiset ℝ) (c - r)) Z →
      Encloses (carryTips X le s r rs) (complProb c 0 c) Z
  | [], s, r, hr, hrc, _, _, hs => by
    have := Encloses.carry hX hc (M := 0) (Or.inl ⟨rfl, rfl⟩) (by simp) le 1000000
      (t := c - r) (d := r) (by linarith) hr (by linarith) hs
    rwa [sub_add_cancel] at this
  | x :: xs, s, r, hr, hrc, hrs, hp, hs => by
    obtain ⟨hx0, hxr⟩ := hrs x (List.mem_cons_self ..)
    have hp' := List.pairwise_cons.1 hp
    set M : Multiset ℝ := ((xs.map fun x => c - x : List ℝ) : Multiset ℝ) with hMdef
    have hM : ∀ y ∈ M, c - x ≤ y := fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hy)
      have := hp'.1 z hz
      linarith
    have hM' : ∀ y ∈ (c - x) ::ₘ M, c - x ≤ y := fun y hy => by
      rcases Multiset.mem_cons.1 hy with rfl | hy
      exacts [le_rfl, hM y hy]
    rw [List.map_cons, ← Multiset.cons_coe] at hs
    have h0 : (c - x) ::ₘ M ≠ 0 := Multiset.cons_ne_zero
    have h1 := Encloses.carry hX hc (u := c - x)
      (Or.inr ⟨h0, (nextTime_eq h0 (Multiset.mem_cons_self _ _) hM').symm, by linarith⟩) hM' le
      1000000 (t := c - r) (d := r - x) (by linarith) (by linarith) (by linarith) hs
    rw [show c - r + (r - x) = c - x by ring] at h1
    exact Encloses.carryTips hX hc le xs hx0.le (hxr.trans hrc)
      (fun y hy => ⟨(hrs y (List.mem_cons_of_mem _ hy)).1, hp'.1 y hy⟩) hp'.2
      (h1.shift hc (by linarith) hM)

theorem complProb_horizon {c : ℝ} (hc : 0 < c) (k : ℕ) :
    complProb c 0 c k = if k ≤ 1 then 1 else 0 := by
  rw [complProb, lineageRec_zero_eq_finalProb _ hc.le, finalProb, ENNReal.toReal_ofReal hc.le,
    deathTrans_self]
  rcases k with _ | _ | k <;> simp

/-! ### The probability of completion -/

/-- The probability of completion of `Exec/Completion` as the recursion over the number of
lineages. -/
theorem ofReal_completionProb {c : ℝ} (hc : 0 < c) (us : List ℝ) :
    ENNReal.ofReal (completionProb c us)
      = lineageRec (ENNReal.ofReal c) 0 (us.filter fun x => ExpLog.ble x 0).length
          (tipsAfter 0 us : Multiset ℝ) := by
  have hpos : ∀ x ∈ tipsAfter 0 us, 0 ≤ x := fun x hx => by
    have := (List.mem_filter.1 hx).2
    simp only [ExpLog.ble, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at this
    exact this.le
  unfold completionProb unitVec
  set k₀ := (us.filter fun x => ExpLog.ble x 0).length
  have hv : vec ((List.range (k₀ + 1)).map fun k => if k = k₀ then (1 : ℝ) else 0)
      = fun k => if k = k₀ then (1 : ℝ≥0∞) else 0 := by
    funext k
    rw [vec, getD_map_range]
    by_cases h : k = k₀
    · subst h; simp
    · rcases Nat.lt_or_ge k (k₀ + 1) with h' | h' <;> simp [h, h']
  rw [← forwardZ_eq_completionFrom hc _ 0 _ _ le_rfl le_rfl hc.le hpos fun k => by
      rw [getD_map_range]; split_ifs <;> norm_num,
    hv, forwardZ_eq _ _ _ _ _ rfl le_rfl hpos, tsum_eq_single k₀ fun k hk => by
      rw [ite_eq_right hk, zero_mul], ite_eq_left rfl, one_mul]

/-- **The enclosure of one run**, for every budget `e^{lb}` and every `X > 0`: with the tips at the
intensities `us`, all before the horizon `c`, given by what is left to it. -/
theorem completionRun_encloses {X : ℝ} (hX : 0 < X) (lb : ℝ) {c : ℝ} (hc : 0 < c) {us : List ℝ}
    (hus : ∀ x ∈ us, x < c) {l e : ℝ}
    (h : completionRun X lb c (us.map fun x => c - x) = some (l, e)) :
    Real.exp l ≤ completionProb c us ∧ completionProb c us ≤ Real.exp l + Real.exp e := by
  set rs := us.map fun x => c - x with hrs
  unfold completionRun at h
  simp only at h
  set le : ℝ := lb - ExpLog.log (ExpLog.ofNat (4 * (rs.length + 100)))
  set k₀ := (rs.filter fun x => ExpLog.ble c x).length with hk₀
  set L := (rs.filter fun x => !(ExpLog.ble c x)).mergeSort fun a b => ExpLog.ble b a with hL
  set Z := complProb c ((L.map fun x => c - x : List ℝ) : Multiset ℝ) 0 k₀ with hZ
  have hmem : ∀ x ∈ L, 0 < x ∧ x ≤ c := fun x hx => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_mergeSort.1 hx)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1
    simp only [ExpLog.ble, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at h2
    exact ⟨sub_pos.2 (hus y hy), h2.le⟩
  have hpw : L.Pairwise (fun a b => b ≤ a) := by
    have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (b ≤ a))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hbc.trans hab)
      (fun a b => by simpa using le_total b a) (rs.filter fun x => !(ExpLog.ble c x))
    simp only [decide_eq_true_eq] at this
    exact this
  have hstart : Encloses ⟨k₀, #[0], le⟩
      (complProb c ((L.map fun x => c - x : List ℝ) : Multiset ℝ) (c - c)) Z := by
    have : winSum k₀ #[0] (complProb c ((L.map fun x => c - x : List ℝ) : Multiset ℝ) (c - c))
        = Z := by simp [winSum, hZ]
    refine ⟨by simp, by simp, this.le, ?_⟩
    rw [this]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hend := Encloses.carryTips hX hc le L hc.le le_rfl hmem hpw hstart
  set s := HTree.carryTips X le ⟨k₀, #[0], le⟩ c L
  split_ifs at h with hidx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have hread : winSum s.top s.logs (complProb c 0 c) = Real.exp (s.logs.getD (s.top - 1) 0) := by
    have hle := hend.le
    unfold winSum
    rw [Finset.sum_eq_single (s.top - 1)]
    · rw [complProb_horizon hc, ite_eq_left (by omega), mul_one]
    · intro i hi hne
      have := Finset.mem_range.1 hi
      rw [complProb_horizon hc, ite_eq_right (by omega), mul_zero]
    · intro h'
      exact absurd (Finset.mem_range.2 hidx) h'
  have hlow := hend.lower
  have hup := hend.upper
  rw [hread] at hlow hup
  have hZ' : (ENNReal.ofReal (completionProb c us)).toReal = Z := by
    rw [ofReal_completionProb hc, hZ, complProb]
    congr 2
    · rw [hk₀, hrs, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun x _ => ?_
      simp [ExpLog.ble]
    · rw [← Multiset.map_coe, hL, Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _), hrs,
        List.filter_map, ← Multiset.map_coe, Multiset.map_map]
      simp only [Function.comp_def, sub_sub_cancel, Multiset.map_id']
      unfold tipsAfter
      refine congrArg _ (List.filter_congr fun x _ => ?_)
      simp [ExpLog.ble]
  have hpos : 0 < completionProb c us := by
    by_contra hneg
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 hneg), ENNReal.toReal_zero] at hZ'
    rw [← hZ'] at hlow
    exact absurd hlow (not_le.2 (Real.exp_pos _))
  rw [ENNReal.toReal_ofReal hpos.le] at hZ'
  rw [hZ']
  exact ⟨by simpa [hidx] using hlow, by simpa [hidx] using hup⟩

/-- **The enclosure of the program**, for every tolerance, first budget and number of repeats:
`e^l ≤ Z ≤ e^l + e^e`. -/
theorem completionBounds_encloses {X : ℝ} (hX : 0 < X) (tol : ℝ) {c : ℝ} (hc : 0 < c)
    {us : List ℝ} (hus : ∀ x ∈ us, x < c) {l e : ℝ} : ∀ (fuel : ℕ) (lb : ℝ),
    completionBounds X tol c (us.map fun x => c - x) fuel lb = some (l, e) →
    Real.exp l ≤ completionProb c us ∧ completionProb c us ≤ Real.exp l + Real.exp e
  | 0, lb, h => completionRun_encloses hX lb hc hus h
  | fuel + 1, lb, h => by
    rw [completionBounds] at h
    split at h
    · exact completionBounds_encloses hX tol hc hus fuel _ h
    · next l' e' h' =>
      split_ifs at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact completionRun_encloses hX lb hc hus h'
      all_goals exact completionBounds_encloses hX tol hc hus fuel _ h

/-- **The accuracy of the lower bound**: from an enclosure, `l ≤ log Z ≤ l + e^{e - l}`. -/
theorem log_mem_of_encloses {Z l e : ℝ}
    (h : Real.exp l ≤ Z ∧ Z ≤ Real.exp l + Real.exp e) :
    l ≤ Real.log Z ∧ Real.log Z ≤ l + Real.exp (e - l) := by
  have hZ : 0 < Z := (Real.exp_pos l).trans_le h.1
  refine ⟨(Real.le_log_iff_exp_le hZ).2 h.1, (Real.log_le_iff_le_exp hZ).2 (h.2.trans ?_)⟩
  calc Real.exp l + Real.exp e = Real.exp l * (Real.exp (e - l) + 1) := by
        rw [mul_add, mul_one, ← Real.exp_add, add_sub_cancel, add_comm]
    _ ≤ Real.exp l * Real.exp (Real.exp (e - l)) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

/-! ### Exponential growth at a negative rate -/

variable {ι : Type}

/-- **The enclosure of the probability of completion** under
`exponentialPopulationFunction(N₀, g)`, `g < 0`, whatever the sampling ages. -/
theorem logCompletionNeg_encloses {N₀ g : ℝ} (hN : 0 < N₀) (hg : g < 0) (t : HTree ℝ ι) {l e : ℝ}
    (h : logCompletionNeg N₀ g t = some (l, e)) :
    Real.exp l ≤ completionProb (1 / (-g * N₀)) ((leafHeights t).map (expIntensity N₀ g))
      ∧ completionProb (1 / (-g * N₀)) ((leafHeights t).map (expIntensity N₀ g))
        ≤ Real.exp l + Real.exp e := by
  have hc : 0 < 1 / (-g * N₀) := one_div_pos.2 (mul_pos (neg_pos.2 hg) hN)
  have hleft : ∀ u, expIntensityLeft N₀ g u = 1 / (-g * N₀) - expIntensity N₀ g u := fun u => by
    have hb : ExpLog.beq g (0 : ℝ) = false := by simp [ExpLog.beq, hg.ne]
    simp only [expIntensityLeft, expIntensity, hb, Bool.false_eq_true, ↓reduceIte, ExpLog.exp]
    have := hg.ne
    field_simp
    ring
  have hlt : ∀ x ∈ (leafHeights t).map (expIntensity N₀ g), x < 1 / (-g * N₀) := fun x hx => by
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
    have h1 := hleft u
    have h2 : 0 < expIntensityLeft N₀ g u :=
      div_pos (Real.exp_pos _) (mul_pos (neg_pos.2 hg) hN)
    linarith
  have hmap : (leafHeights t).map (expIntensityLeft N₀ g)
      = ((leafHeights t).map (expIntensity N₀ g)).map fun x => 1 / (-g * N₀) - x := by
    rw [List.map_map]
    exact List.map_congr_left fun u _ => hleft u
  rw [logCompletionNeg, hmap] at h
  exact completionBounds_encloses (Nat.cast_pos.2 (by norm_num)) _ hc hlt 12 _ h

/-- The log-density of the program against that of the exact one: within `e^δ`, from above. -/
theorem logExponentialCoalescentNeg_mem {N₀ g : ℝ} (hN : 0 < N₀) (hg : g < 0) (t : HTree ℝ ι)
    {v δ : ℝ} (h : logExponentialCoalescentNegS N₀ g t = some (v, δ)) :
    v - Real.exp δ ≤ logExponentialCoalescentNeg N₀ g t
      ∧ logExponentialCoalescentNeg N₀ g t ≤ v := by
  obtain ⟨⟨l, e⟩, hle, hv⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
  obtain ⟨h1, h2⟩ := log_mem_of_encloses (logCompletionNeg_encloses hN hg t hle)
  unfold logExponentialCoalescentNeg
  show _ ≤ _ - Real.log _ ∧ _ - Real.log _ ≤ _
  simp only
  constructor <;> linarith

variable [DecidableEq ι] [Fintype ι]

/-- **The density of the binding of `Coalescent(exponentialPopulationFunction(populationSize = N₀,
growthRate = g), taxa)` at a growth rate `g < 0`**, with the sampling ages `s` the heights of the
leaves of `t`, at `t`, is in `[e^{v - e^δ}, e^v]`, `(v, δ)` the value of
`logExponentialCoalescentNegS N₀ g t`. -/
theorem exponentialCoalescent_dens_mem_of_neg [Nonempty ι] (N₀ : Spec.PositiveReal) {g : ℝ}
    (hg : g < 0) (s : ι → Spec.NonNegativeReal) {t : HTree ℝ ι} (hw : WF t)
    (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hs : ∀ a, (s a : ℝ) = gen t a a) (hpos : ∀ h ∈ nodeHeights t, 0 ≤ h) {v δ : ℝ}
    (h : logExponentialCoalescentNegS N₀.1 g t = some (v, δ)) :
    ENNReal.ofReal (Real.exp (v - Real.exp δ))
        ≤ (Spec.exponentialCoalescent s).dens (N₀, g) (toTime t hw)
      ∧ (Spec.exponentialCoalescent s).dens (N₀, g) (toTime t hw)
        ≤ ENNReal.ofReal (Real.exp v) := by
  obtain ⟨h1, h2⟩ := logExponentialCoalescentNeg_mem N₀.2 hg t h
  rw [exponentialCoalescent_dens_eq_of_neg N₀ hg s hw ht hd hs hpos]
  exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h1),
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h2)⟩

end HTree

end PhyloLean
