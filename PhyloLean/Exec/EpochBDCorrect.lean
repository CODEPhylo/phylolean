import PhyloLean.Exec.EpochBD
import PhyloLean.Exec.BDTaxaLawCorrect
import PhyloLean.Exec.EpochFBDCorrect
import PhyloLean.BirthDeath.Forward.EpochBDLaws

/-!
# The programs of `Exec/EpochBD.lean` compute the birth-death densities by epoch

Over `ℝ`, for the birth-death priors with rates constant within epochs and all taxa at the present,
the serial sampling rates `0` or more (`epochBdPrior`, `epochBdRootPrior`, `epochBdTaxaPrior`). The
programs take the rates and the change times as lists; here the lists are those of the library's
vectors. The same code runs over `Float`; rounding is not covered.

**One epoch.** With `c = c₁`, the program's `S`, `β` are `e^{-c t / 2}` times the `S`, `B` of
`BirthDeath/RegularForms`, so its quotients are `1 - p₀`, `∫ g` and the tail of `g`
(`regSx_eq`, `regBetax_eq`, `regSampledx_eq`, `regIx_eq`). The branches on the sign of `λ - μ - ψ`,
on `c t ≤ 1` and on `e^{-c t} = 1` change the rounding only.

**The table** is the list over the epochs of the library's start values (`epochBDRows_ofFn`).

| Theorem | Statement |
|---|---|
| `bdAt_epochBDRows` | the row of the age `t` is that of the epoch `epoch c t` |
| `logBDBranch_eq`, `epochBDU_eq`, `logBDTail_eq` | `log (λ g)`, `u`, `log ∫_t^∞ g` |
| `exp_logEpochBDTaxaNorm` | **`logEpochBDTaxaNorm` is `log Z`** |
| `epochBdPrior_dens_eq` | **`logEpochBDOrigin` is the log-density given the origin** |
| `epochBdRootPrior_dens_eq` | **`logEpochBDRoot`: the heights below the root** |
| `epochBdTaxaDens_eq` | **`logEpochBDTaxa` is the log-density given the taxa only** |

Hypotheses: `EpochRatesNonneg`; some lineage can be sampled (`EpochSampled`) where the origin is
integrated out; a well-formed tree on all the taxa with distinct positive node heights, below the
origin when it is given. The programs do not check them.
-/

open MeasureTheory
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

theorem expLog_ofNat (n : ℕ) : (ExpLog.ofNat n : ℝ) = n := rfl

theorem expLog_exp (x : ℝ) : ExpLog.exp x = Real.exp x := rfl

theorem expLog_log (x : ℝ) : ExpLog.log x = Real.log x := rfl

/-! ### One epoch -/

section OneEpoch

variable {l m p r : ℝ}

theorem bdsC1_sq (hl : 0 ≤ l) (hp : 0 ≤ p) :
    bdsC1 l m p ^ 2 = (l - m - p) ^ 2 + 4 * l * p :=
  Real.sq_sqrt (by positivity)

theorem regC1x_eq (hl : 0 < l) (hp : 0 ≤ p) : (regC1x l m p : ℝ) = bdsC1 l m p := by
  unfold regC1x
  by_cases h : p = 0
  · subst h
    rw [show (ExpLog.beq (0 : ℝ) 0) = true from decide_eq_true rfl, bdsC1_psi_zero]
    by_cases h' : m ≤ l
    · rw [show (ExpLog.ble m l) = true from decide_eq_true h', abs_of_nonneg (by linarith)]
      rfl
    · rw [show (ExpLog.ble m l) = false from decide_eq_false h', abs_of_neg (by linarith)]
      simp
  · rw [show (ExpLog.beq p 0) = false from decide_eq_false h]
    have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm h)
    have hD : 0 < (l - m - p) * (l - m - p) + 4 * l * p := by
      have := mul_self_nonneg (l - m - p); positivity
    simp only [Bool.false_eq_true, ↓reduceIte, expLog_exp, expLog_log, expLog_ofNat_two,
      expLog_ofNat_four]
    rw [Real.exp_half, Real.exp_log hD, bdsC1]
    congr 1
    ring

theorem regSubx_eq (hl : 0 < l) (hp : 0 ≤ p) :
    (regSubx l m p : ℝ) = bdsC1 l m p - (l - m - p) := by
  have h2 := bdsC1_sq (m := m) hl.le hp
  have h0 := bdsC1_nonneg (lam := l) (mu := m) (psi := p)
  unfold regSubx
  rw [regC1x_eq hl hp, expLog_ofNat_four]
  by_cases h : l - m - p ≤ 0
  · rw [show (ExpLog.ble (l - m - p) 0) = true from decide_eq_true h]; rfl
  · rw [show (ExpLog.ble (l - m - p) 0) = false from decide_eq_false h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [div_eq_iff (by linarith)]
    linear_combination -h2

theorem regAddx_eq (hl : 0 < l) (hp : 0 ≤ p) :
    (regAddx l m p : ℝ) = bdsC1 l m p + (l - m - p) := by
  have h2 := bdsC1_sq (m := m) hl.le hp
  have h0 := bdsC1_nonneg (lam := l) (mu := m) (psi := p)
  unfold regAddx
  rw [regC1x_eq hl hp, expLog_ofNat_four]
  by_cases h : 0 ≤ l - m - p
  · rw [show (ExpLog.ble 0 (l - m - p)) = true from decide_eq_true h]; rfl
  · rw [show (ExpLog.ble 0 (l - m - p)) = false from decide_eq_false h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [div_eq_iff (by linarith)]
    linear_combination -h2

theorem regBx_eq (hl : 0 < l) (hp : 0 ≤ p) :
    (regBx l m p r : ℝ) = bdsC1 l m p + regK l m p r := by
  unfold regBx
  rw [regSubx_eq hl hp, expLog_ofNat_two, regK]
  ring

/-- The program's `S` is `e^{-c t / 2} S(t)`. -/
theorem regSx_eq {c : ℝ} (t : ℝ) :
    (regSx c t : ℝ) = Real.exp (-(c * t / 2)) * regS c t := by
  unfold regSx
  simp only [expLog_exp, expLog_log, expLog_ofNat_two]
  have hkey : c ≠ 0 → Real.exp (-(c * t / 2)) * regS c t = (1 - Real.exp (-(c * t))) / (2 * c) := by
    intro hc
    have e1 : Real.exp (-(c * t)) = Real.exp (-(c * t / 2)) * Real.exp (-(c * t / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(c * t / 2)) * Real.exp (c * t / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [regS, ite_eq_right hc, Real.sinh_eq, e1]
    field_simp
    linear_combination e2
  by_cases h : Real.exp (-(c * t)) = 1
  · rw [show (ExpLog.beq (Real.exp (-(c * t))) 1) = true from decide_eq_true h]
    have h0 : c * t = 0 := by simpa using h
    rw [h0]
    simp only [↓reduceIte, zero_div, neg_zero, Real.exp_zero, one_mul]
    rcases mul_eq_zero.1 h0 with h' | h'
    · simp [regS, h']
    · simp [h', regS_zero]
  · rw [show (ExpLog.beq (Real.exp (-(c * t))) 1) = false from decide_eq_false h]
    have h0 : c * t ≠ 0 := fun h' => h (by rw [h']; simp)
    have hc := left_ne_zero_of_mul h0
    have ht := right_ne_zero_of_mul h0
    rw [hkey hc]
    simp only [Bool.false_eq_true, ↓reduceIte, Real.log_exp, neg_neg]
    split_ifs
    · field_simp
    · rfl

/-- The program's `β` is `e^{-c₁ t / 2} B(t)`. -/
theorem regBetax_eq (t : ℝ) :
    (regBetax (bdsC1 l m p) (bdsC1 l m p + regK l m p r) t : ℝ)
      = Real.exp (-(bdsC1 l m p * t / 2)) * regB l m p r t := by
  have e1 : Real.exp (-(bdsC1 l m p * t))
      = Real.exp (-(bdsC1 l m p * t / 2)) * Real.exp (-(bdsC1 l m p * t / 2)) := by
    rw [← Real.exp_add]; ring_nf
  unfold regBetax
  rw [regSx_eq, regB_eq_add, expLog_exp, e1]
  ring

theorem regSampledx_eq (hl : 0 < l) (hp : 0 ≤ p) {t : ℝ} (hB : regB l m p r t ≠ 0) :
    (regSampledx l m p r t : ℝ) = 1 - regP0 l m p r t := by
  have hE := (Real.exp_pos (-(bdsC1 l m p * t / 2))).ne'
  have e1 : Real.exp (-(bdsC1 l m p * t))
      = Real.exp (-(bdsC1 l m p * t / 2)) * Real.exp (-(bdsC1 l m p * t / 2)) := by
    rw [← Real.exp_add]; ring_nf
  unfold regSampledx
  simp only
  rw [regC1x_eq hl hp, regBx_eq hl hp, regAddx_eq hl hp, regBetax_eq, regSx_eq, expLog_exp,
    expLog_ofNat_two, one_sub_regP0 (mul_nonneg hl.le hp) hl.ne' hB, e1,
    show r * (Real.exp (-(bdsC1 l m p * t / 2)) * Real.exp (-(bdsC1 l m p * t / 2)))
        + (2 * p + r * (bdsC1 l m p + (l - m - p))) *
          (Real.exp (-(bdsC1 l m p * t / 2)) * regS (bdsC1 l m p) t)
      = Real.exp (-(bdsC1 l m p * t / 2)) * (r * Real.exp (-(bdsC1 l m p * t / 2))
        + (2 * p + r * (bdsC1 l m p + (l - m - p))) * regS (bdsC1 l m p) t) by ring,
    mul_div_mul_left _ _ hE, ← regC_sub]
  congr 1
  ring

theorem regIx_eq (t : ℝ) :
    (regIx (bdsC1 l m p) (bdsC1 l m p + regK l m p r) t : ℝ) = regI l m p r t := by
  have hE := (Real.exp_pos (-(bdsC1 l m p * t / 2))).ne'
  unfold regIx
  rw [regSx_eq, regBetax_eq, expLog_ofNat_two, regI, mul_left_comm, mul_div_mul_left _ _ hE]

/-- `log g` in the program's terms. -/
theorem log_regG {t : ℝ} (hB : 0 < regB l m p r t) :
    -(bdsC1 l m p * t) - Real.log 4
        - 2 * Real.log (regBetax (bdsC1 l m p) (bdsC1 l m p + regK l m p r) t)
      = Real.log (regG l m p r t) := by
  rw [regBetax_eq, Real.log_mul (Real.exp_pos _).ne' hB.ne', Real.log_exp, regG,
    Real.log_div one_ne_zero (by positivity), Real.log_mul four_ne_zero (by positivity),
    Real.log_pow, Real.log_one]
  push_cast
  ring

/-- `log ∫_t^∞ g` in the program's terms. -/
theorem log_regGTail (hb : 0 < bdsC1 l m p + regK l m p r) {t : ℝ} (hB : 0 < regB l m p r t) :
    -(bdsC1 l m p * t) - Real.log (2 * (bdsC1 l m p + regK l m p r) *
        regBetax (bdsC1 l m p) (bdsC1 l m p + regK l m p r) t)
      = Real.log (regGTail l m p r t) := by
  rw [regBetax_eq, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' hB.ne', Real.log_exp, regGTail,
    Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_mul (by positivity) hB.ne',
    Real.log_exp]
  ring

end OneEpoch

/-! ### The table -/

variable {k : ℕ} {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho : ℝ}

/-- The row of the epoch `j` in the library's terms. -/
noncomputable def bdRowOf (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ)
    (j : Fin (k + 1)) : BDRow ℝ :=
  ⟨epochStart c j, lam j, bdsC1 (lam j) (mu j) (psi j),
    bdsC1 (lam j) (mu j) (psi j) + regK (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j),
    Real.log (epochRegWt lam mu psi c rho j), epochRegUStart lam mu psi c rho j⟩

private theorem log_wt_succ (h : EpochRatesNonneg lam mu psi c rho) (i : Fin k) :
    Real.log (epochRegWt lam mu psi c rho i.castSucc)
        + (-(bdsC1 (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
            * (c i - epochStart c i.castSucc))
          - 2 * Real.log (regBetax (bdsC1 (lam i.castSucc) (mu i.castSucc) (psi i.castSucc))
            (bdsC1 (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
              + regK (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
                (epochRegRho lam mu psi c rho i.castSucc)) (c i - epochStart c i.castSucc)))
      = Real.log (epochRegWt lam mu psi c rho i.succ) := by
  have hB := h.regB_pos i.castSucc (h.dur_pos i).le
  have hw := epochRegWt_pos h i.castSucc
  have hg := regG_pos (mu := mu i.castSucc) (h.lam_pos i.castSucc).le
    (h.psi_nonneg i.castSucc) (h.epochRegRho_mem i.castSucc).1 (h.dur_pos i).le
  have h1 := log_regG hB
  rw [epochRegWt_succ, Real.log_mul four_ne_zero (by positivity), Real.log_mul hw.ne' hg.ne', ← h1]
  ring

/-- The rows from the epoch `j` backwards. -/
theorem epochBDRowsFrom_drop (h : EpochRatesNonneg lam mu psi c rho) :
    ∀ (n j : ℕ) (hj : j + n = k),
    epochBDRowsFrom (epochStart c ⟨j, by omega⟩) (epochRegRho lam mu psi c rho ⟨j, by omega⟩)
        (Real.log (epochRegWt lam mu psi c rho ⟨j, by omega⟩))
        (epochRegUStart lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn lam).drop j) ((List.ofFn mu).drop j) ((List.ofFn psi).drop j)
        ((List.ofFn c).drop j)
      = (List.ofFn (bdRowOf lam mu psi c rho)).drop j
  | 0, j, hj => by
    have hk : j < k + 1 := by omega
    rw [drop_ofFn_cons hk lam, drop_ofFn_cons hk mu, drop_ofFn_cons hk psi,
      drop_ofFn_cons hk (bdRowOf lam mu psi c rho), drop_ofFn_nil (by omega) c,
      drop_ofFn_nil (by omega) (bdRowOf lam mu psi c rho)]
    unfold epochBDRowsFrom
    simp only [regC1x_eq (h.lam_pos _) (h.psi_nonneg _), regBx_eq (h.lam_pos _) (h.psi_nonneg _)]
    rfl
  | n + 1, j, hj => by
    have hk : j < k + 1 := by omega
    have hk' : j < k := by omega
    have ih := epochBDRowsFrom_drop h n (j + 1) (by omega)
    rw [drop_ofFn_cons hk lam, drop_ofFn_cons hk mu, drop_ofFn_cons hk psi,
      drop_ofFn_cons hk (bdRowOf lam mu psi c rho), drop_ofFn_cons hk' c]
    unfold epochBDRowsFrom
    simp only [regC1x_eq (h.lam_pos _) (h.psi_nonneg _), regBx_eq (h.lam_pos _) (h.psi_nonneg _)]
    refine congrArg₂ List.cons rfl ?_
    rw [← ih]
    have hB := h.regB_pos ⟨j, hk⟩ (h.dur_pos ⟨j, hk'⟩).le
    have e1 := regSampledx_eq (h.lam_pos ⟨j, hk⟩) (h.psi_nonneg ⟨j, hk⟩) hB.ne'
    have e2 := log_wt_succ h ⟨j, hk'⟩
    have e3 : Real.exp (Real.log (epochRegWt lam mu psi c rho ⟨j, hk⟩))
        = epochRegWt lam mu psi c rho ⟨j, hk⟩ := Real.exp_log (epochRegWt_pos h _)
    have r1 : epochRegRho lam mu psi c rho ⟨j + 1, by omega⟩ = _ :=
      epochRegRho_succ lam mu psi c rho ⟨j, hk'⟩
    have r2 : epochRegUStart lam mu psi c rho ⟨j + 1, by omega⟩ = _ :=
      epochRegUStart_succ lam mu psi c rho ⟨j, hk'⟩
    have hcs : (⟨j, hk'⟩ : Fin k).castSucc = ⟨j, hk⟩ := rfl
    have hsc : (⟨j, hk'⟩ : Fin k).succ = ⟨j + 1, by omega⟩ := rfl
    rw [hcs] at e1 e2 r1 r2
    rw [hsc] at e2
    simp only [expLog_exp, expLog_log, expLog_ofNat_two, e3, regIx_eq]
    rw [e1, e2, r1, r2, regU]
    rfl

/-- **The program's table is the list of the library's start values.** -/
theorem epochBDRows_ofFn (h : EpochRatesNonneg lam mu psi c rho) :
    epochBDRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho
      = List.ofFn (bdRowOf lam mu psi c rho) := by
  have h0 := epochBDRowsFrom_drop h k 0 (by omega)
  simp only [List.drop_zero] at h0
  rw [← h0, epochBDRows]
  congr 1
  exact Real.log_one.symm

private theorem rows_cons (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ) :
    List.ofFn (bdRowOf lam mu psi c rho) = bdRowOf lam mu psi c rho ⟨0, by omega⟩
      :: (List.ofFn (bdRowOf lam mu psi c rho)).drop (0 + 1) := by
  rw [← drop_ofFn_cons, List.drop_zero]

/-- From a row at or before the epoch of `t`, the program finds the row of the epoch of `t`. -/
theorem bdRowAt_drop (h : EpochRatesNonneg lam mu psi c rho) (t : ℝ) :
    ∀ (n j : ℕ) (hj : j + n = k), j ≤ (epoch c t : ℕ) →
    bdRowAt t (bdRowOf lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn (bdRowOf lam mu psi c rho)).drop (j + 1))
      = bdRowOf lam mu psi c rho (epoch c t)
  | 0, j, hj, hle => by
    rw [drop_ofFn_nil (by omega)]
    have h2 := (epoch c t).2
    exact congrArg (bdRowOf lam mu psi c rho)
      (Fin.ext (le_antisymm hle (by simp only; omega)))
  | n + 1, j, hj, hle => by
    have hk' : j < k := by omega
    have hiff := le_iff_lt_epoch (t := t) h.strictMono ⟨j, hk'⟩
    rw [drop_ofFn_cons (by omega : j + 1 < k + 1)]
    show (if decide (c ⟨j, hk'⟩ ≤ t) = true then _ else _) = _
    by_cases hc : c ⟨j, hk'⟩ ≤ t
    · rw [ite_eq_left (decide_eq_true hc)]
      exact bdRowAt_drop h t n (j + 1) (by omega) (hiff.1 hc)
    · rw [ite_eq_right (by simpa using hc)]
      have h1 : ¬ j < (epoch c t : ℕ) := fun h' => hc (hiff.2 h')
      exact congrArg (bdRowOf lam mu psi c rho) (Fin.ext (by simp only; omega))

/-- **The program's epoch of the age `t` is the library's.** -/
theorem bdAt_epochBDRows (h : EpochRatesNonneg lam mu psi c rho) (t : ℝ) :
    bdAt (epochBDRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) t
      = bdRowOf lam mu psi c rho (epoch c t) := by
  rw [epochBDRows_ofFn h, rows_cons]
  exact bdRowAt_drop h t k 0 (by omega) (Nat.zero_le _)

/-! ### The functions of the process -/

/-- **`logBDBranch` is `log (λ g)`**, at ages `t ≥ 0`. -/
theorem logBDBranch_eq (h : EpochRatesNonneg lam mu psi c rho) {t : ℝ} (ht : 0 ≤ t) :
    logBDBranch (epochBDRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) t
      = Real.log (epochLam lam c t * epochRegG lam mu psi c rho t) := by
  have hB := h.regB_pos (epoch c t) (h.sub_nonneg ht)
  have hw := epochRegWt_pos h (epoch c t)
  have hg := regG_pos (mu := mu (epoch c t)) (h.lam_pos (epoch c t)).le
    (h.psi_nonneg (epoch c t)) (h.epochRegRho_mem (epoch c t)).1 (h.sub_nonneg ht)
  have h1 := log_regG hB
  unfold logBDBranch
  simp only [bdAt_epochBDRows h, expLog_log, expLog_ofNat_two, expLog_ofNat_four]
  rw [epochRegG, epochLam, Real.log_mul (h.lam_pos _).ne' (by positivity),
    Real.log_mul hw.ne' hg.ne', ← h1]
  rfl

/-- **`epochBDU` is `epochRegU`.** -/
theorem epochBDU_eq (h : EpochRatesNonneg lam mu psi c rho) (t : ℝ) :
    epochBDU (epochBDRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) t
      = epochRegU lam mu psi c rho t := by
  unfold epochBDU
  simp only [bdAt_epochBDRows h, expLog_exp, bdRowOf, regIx_eq]
  rw [Real.exp_log (epochRegWt_pos h _)]
  rfl

/-! ### The tail of `g` -/

theorem epochRegTailStart_eq (h : EpochRatesNonneg lam mu psi c rho) (j : Fin (k + 1)) :
    epochRegTailStart lam mu psi c rho j = epochRegGTail lam mu psi c rho (epochStart c j) := by
  rw [epochRegGTail, epoch_start h.strictMono h.time_pos, sub_self, regI_zero, mul_zero, sub_zero]

theorem epochRegTailStart_pos (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) (j : Fin (k + 1)) : 0 < epochRegTailStart lam mu psi c rho j := by
  rw [epochRegTailStart_eq h]; exact epochRegGTail_pos h hs (epochStart_nonneg h.time_pos _)

/-- `log q_j`. -/
theorem logBDTailStart_drop (h : EpochRatesNonneg lam mu psi c rho) (hs : EpochSampled psi rho) :
    ∀ (n j : ℕ) (hj : j + n = k),
    logBDTailStart (bdRowOf lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn (bdRowOf lam mu psi c rho)).drop (j + 1))
      = Real.log (epochRegTailStart lam mu psi c rho ⟨j, by omega⟩)
  | 0, j, hj => by
    rw [drop_ofFn_nil (by omega)]
    have e : (⟨j, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simpa using hj)
    have hb := h.regCK_last_pos hs
    have hw := epochRegWt_pos h (Fin.last k)
    rw [e, epochRegTailStart_last, regGTail_zero]
    unfold logBDTailStart
    simp only [bdRowOf, expLog_log, expLog_ofNat_two]
    rw [Real.log_mul hw.ne' (by positivity), one_div, Real.log_inv]
    ring
  | n + 1, j, hj => by
    have hk' : j < k := by omega
    have ih := logBDTailStart_drop h hs n (j + 1) (by omega)
    have hw := epochRegWt_pos h (⟨j, by omega⟩ : Fin (k + 1))
    have hq := epochRegTailStart_pos h hs (⟨j + 1, by omega⟩ : Fin (k + 1))
    have hI := regI_nonneg (mu := mu ⟨j, by omega⟩) (h.lam_pos ⟨j, by omega⟩).le
      (h.psi_nonneg ⟨j, by omega⟩) (h.epochRegRho_mem ⟨j, by omega⟩).1 (h.dur_pos ⟨j, hk'⟩).le
    rw [drop_ofFn_cons (by omega : j + 1 < k + 1)]
    unfold logBDTailStart
    rw [ih]
    have e : epochRegTailStart lam mu psi c rho ⟨j, by omega⟩ = _ :=
      epochRegTailStart_castSucc lam mu psi c rho ⟨j, hk'⟩
    simp only [bdRowOf, expLog_log, expLog_exp, regIx_eq]
    rw [e, Real.exp_sub, Real.exp_log hq, Real.exp_log hw,
      ← Real.log_mul hw.ne' (by
        have := div_pos hq hw; exact (add_pos_of_nonneg_of_pos hI this).ne')]
    congr 1
    rw [mul_add, mul_div_cancel₀ _ hw.ne', add_comm]
    rfl

/-- From a row at or before the epoch of `t`, the program finds `log ∫_t^∞ g`. -/
theorem logBDTailAt_drop (h : EpochRatesNonneg lam mu psi c rho) (hs : EpochSampled psi rho)
    {t : ℝ} (ht : 0 ≤ t) : ∀ (n j : ℕ) (hj : j + n = k), j ≤ (epoch c t : ℕ) →
    logBDTailAt t (bdRowOf lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn (bdRowOf lam mu psi c rho)).drop (j + 1))
      = Real.log (epochRegGTail lam mu psi c rho t)
  | 0, j, hj, hle => by
    rw [drop_ofFn_nil (by omega)]
    have e : (⟨j, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simpa using hj)
    have e' : epoch c t = Fin.last k := Fin.ext (by
      have := (epoch c t).2; simp only [Fin.val_last]; omega)
    have hst := h.sub_nonneg ht
    rw [e'] at hst
    have hb := h.regCK_last_pos hs
    have hw := epochRegWt_pos h (Fin.last k)
    have hB := h.regB_pos (Fin.last k) hst
    have h1 := log_regGTail hb hB
    have hT : 0 < regGTail (lam (Fin.last k)) (mu (Fin.last k)) (psi (Fin.last k))
        (epochRegRho lam mu psi c rho (Fin.last k)) (t - epochStart c (Fin.last k)) := by
      unfold regGTail; positivity
    have h2 := regI_add_regGTail hb.ne' hB.ne'
    have h3 : epochRegGTail lam mu psi c rho t = epochRegWt lam mu psi c rho (Fin.last k) *
        regGTail (lam (Fin.last k)) (mu (Fin.last k)) (psi (Fin.last k))
          (epochRegRho lam mu psi c rho (Fin.last k)) (t - epochStart c (Fin.last k)) := by
      rw [epochRegGTail, e', epochRegTailStart_last, ← h2]; ring
    rw [e, h3, Real.log_mul hw.ne' hT.ne', ← h1]
    unfold logBDTailAt
    simp only [bdRowOf, expLog_log, expLog_ofNat_two]
  | n + 1, j, hj, hle => by
    have hk' : j < k := by omega
    have hiff := le_iff_lt_epoch (t := t) h.strictMono ⟨j, hk'⟩
    have hq := epochRegTailStart_pos h hs (⟨j + 1, by omega⟩ : Fin (k + 1))
    have hTS := logBDTailStart_drop h hs n (j + 1) (by omega)
    rw [drop_ofFn_cons (by omega : j + 1 < k + 1)]
    unfold logBDTailAt
    by_cases hc : c ⟨j, hk'⟩ ≤ t
    · rw [show ExpLog.ble (bdRowOf lam mu psi c rho ⟨j + 1, by omega⟩).start t = true from
        decide_eq_true hc]
      exact logBDTailAt_drop h hs ht n (j + 1) (by omega) (hiff.1 hc)
    · rw [show ExpLog.ble (bdRowOf lam mu psi c rho ⟨j + 1, by omega⟩).start t = false from
        decide_eq_false hc]
      have h1 : ¬ j < (epoch c t : ℕ) := fun h' => hc (hiff.2 h')
      have ej : epoch c t = ⟨j, by omega⟩ := Fin.ext (by simp only; omega)
      have hst := h.sub_nonneg ht
      rw [hTS, epochRegGTail, ej]
      rw [ej] at hst
      have e : epochRegTailStart lam mu psi c rho ⟨j, by omega⟩ = _ :=
        epochRegTailStart_castSucc lam mu psi c rho ⟨j, hk'⟩
      have hcs : (⟨j, hk'⟩ : Fin k).castSucc = ⟨j, by omega⟩ := rfl
      have hsc : (⟨j, hk'⟩ : Fin k).succ = ⟨j + 1, by omega⟩ := rfl
      rw [hcs, hsc] at e
      have hw := epochRegWt_pos h (⟨j, by omega⟩ : Fin (k + 1))
      have hdur := (h.dur_pos ⟨j, hk'⟩).le
      rw [hcs] at hdur
      have hBs := h.regB_pos ⟨j, by omega⟩ hst
      have hBd := h.regB_pos ⟨j, by omega⟩ hdur
      have hS := regI_sub _ _ hBs.ne' hBd.ne'
      have hd0 : 0 ≤ c ⟨j, hk'⟩ - epochStart c ⟨j, by omega⟩ -
          (t - epochStart c ⟨j, by omega⟩) := by
        linarith [not_le.1 hc]
      have hSn := regS_nonneg (bdsC1_nonneg (lam := lam ⟨j, by omega⟩) (mu := mu ⟨j, by omega⟩)
        (psi := psi ⟨j, by omega⟩)) hd0
      simp only [Bool.false_eq_true, ↓reduceIte, bdRowOf, expLog_log, expLog_exp,
        expLog_ofNat_two, regBetax_eq, regSx_eq]
      rw [show epochStart c (⟨j + 1, by omega⟩ : Fin (k + 1)) = c ⟨j, hk'⟩ from rfl]
      rw [e]
      generalize epochRegWt lam mu psi c rho ⟨j, by omega⟩ = w at *
      generalize epochRegTailStart lam mu psi c rho ⟨j + 1, by omega⟩ = q at *
      generalize epochRegRho lam mu psi c rho ⟨j, by omega⟩ = r at *
      generalize c ⟨j, hk'⟩ - epochStart c ⟨j, by omega⟩ = d at *
      generalize t - epochStart c ⟨j, by omega⟩ = s at *
      generalize lam ⟨j, by omega⟩ = l at *
      generalize mu ⟨j, by omega⟩ = m at *
      generalize psi ⟨j, by omega⟩ = p at *
      have hpos : 0 < regS (bdsC1 l m p) (d - s) / (2 * (regB l m p r s * regB l m p r d))
          + q / w :=
        add_pos_of_nonneg_of_pos (by positivity) (div_pos hq hw)
      have e1 : Real.exp (-(bdsC1 l m p * (d - s) / 2)) * regS (bdsC1 l m p) (d - s) /
            (2 * (Real.exp (-(bdsC1 l m p * s / 2)) * regB l m p r s *
              (Real.exp (-(bdsC1 l m p * d / 2)) * regB l m p r d)))
          = Real.exp (bdsC1 l m p * s) * (regS (bdsC1 l m p) (d - s) /
              (2 * (regB l m p r s * regB l m p r d))) := by
        have e2 : Real.exp (-(bdsC1 l m p * (d - s) / 2)) = Real.exp (bdsC1 l m p * s) *
            (Real.exp (-(bdsC1 l m p * s / 2)) * Real.exp (-(bdsC1 l m p * d / 2))) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        have h3 := (Real.exp_pos (-(bdsC1 l m p * s / 2))).ne'
        have h4 := (Real.exp_pos (-(bdsC1 l m p * d / 2))).ne'
        rw [e2]
        field_simp
      rw [e1, Real.exp_add, Real.exp_sub, Real.exp_log hq, Real.exp_log hw,
        mul_comm (q / w), ← mul_add, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp,
        neg_add_cancel_left, ← Real.log_mul hw.ne' hpos.ne', ← hS]
      congr 1
      field_simp
      ring

/-- **`logBDTail` is `log ∫_t^∞ g`**, at ages `t ≥ 0`. -/
theorem logBDTail_eq (h : EpochRatesNonneg lam mu psi c rho) (hs : EpochSampled psi rho) {t : ℝ}
    (ht : 0 ≤ t) :
    logBDTail (epochBDRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) t
      = Real.log (epochRegGTail lam mu psi c rho t) := by
  rw [epochBDRows_ofFn h, rows_cons]
  exact logBDTailAt_drop h hs ht k 0 (by omega) (Nat.zero_le _)

/-! ### The normaliser with the origin integrated out -/

theorem geomPair_snd (a b : ℝ) (n : ℕ) : (geomPair a b n).2 = a ^ n := by
  induction n with
  | zero => simp [geomPair]
  | succ n ih => simp only [geomPair, ih]; ring

theorem sub_mul_geomPair (a b : ℝ) (n : ℕ) : (a - b) * (geomPair a b n).1 = a ^ n - b ^ n := by
  induction n with
  | zero => simp [geomPair]
  | succ n ih =>
    simp only [geomPair, geomPair_snd]
    linear_combination b * ih

theorem epochBDUInf_drop (h : EpochRatesNonneg lam mu psi c rho) :
    ∀ (n j : ℕ) (hj : j + n = k),
    epochBDUInf (bdRowOf lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn (bdRowOf lam mu psi c rho)).drop (j + 1))
      = epochRegUInf lam mu psi c rho
  | 0, j, hj => by
    rw [drop_ofFn_nil (by omega)]
    have e : (⟨j, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simpa using hj)
    rw [e]
    unfold epochBDUInf
    simp only [bdRowOf, expLog_exp, expLog_ofNat_two]
    rw [Real.exp_log (epochRegWt_pos h _), epochRegUInf, regGTail_zero]
  | n + 1, j, hj => by
    rw [drop_ofFn_cons (by omega : j + 1 < k + 1)]
    unfold epochBDUInf
    exact epochBDUInf_drop h n (j + 1) (by omega)

theorem epochRegUInf_pos (h : EpochRatesNonneg lam mu psi c rho) (hs : EpochSampled psi rho) :
    0 < epochRegUInf lam mu psi c rho :=
  (epochRegU_pos h one_pos).trans_le (epochRegU_mem h hs zero_le_one).2

/-- The sum over the epochs from `j` backwards, over `u(∞)ⁿ`. -/
theorem bdNormPieces_drop (h : EpochRatesNonneg lam mu psi c rho) (hs : EpochSampled psi rho)
    {N : ℕ} (hN : N ≠ 0) : ∀ (n j : ℕ) (hj : j + n = k),
    epochRegUInf lam mu psi c rho ^ N *
      bdNormPieces (epochRegUInf lam mu psi c rho) N (bdRowOf lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn (bdRowOf lam mu psi c rho)).drop (j + 1))
      = ∑ i : Fin k, (if j ≤ (i : ℕ) then (epochRegUStart lam mu psi c rho i.succ ^ N
          - epochRegUStart lam mu psi c rho i.castSucc ^ N) / (N * lam i.castSucc) else 0)
        + (epochRegUInf lam mu psi c rho ^ N
          - epochRegUStart lam mu psi c rho (Fin.last k) ^ N) / (N * lam (Fin.last k))
  | 0, j, hj => by
    have hv := (epochRegUInf_pos h hs).ne'
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have hz : ∀ f : Fin k → ℝ, (∑ i : Fin k, if j ≤ (i : ℕ) then f i else 0) = 0 := fun f =>
      Finset.sum_eq_zero fun i _ => ite_eq_right (by have := i.2; omega : ¬ j ≤ (i : ℕ))
    rw [drop_ofFn_nil (by omega), hz, zero_add]
    have e : (⟨j, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simpa using hj)
    rw [e]
    have hg := sub_mul_geomPair 1
      (epochRegUStart lam mu psi c rho (Fin.last k) / epochRegUInf lam mu psi c rho) N
    have hl := (h.lam_pos (Fin.last k)).ne'
    have hU : epochRegWt lam mu psi c rho (Fin.last k) *
        (1 / (2 * (bdsC1 (lam (Fin.last k)) (mu (Fin.last k)) (psi (Fin.last k))
          + regK (lam (Fin.last k)) (mu (Fin.last k)) (psi (Fin.last k))
            (epochRegRho lam mu psi c rho (Fin.last k)))))
        = (epochRegUInf lam mu psi c rho - epochRegUStart lam mu psi c rho (Fin.last k))
          / lam (Fin.last k) := by
      rw [eq_div_iff hl, epochRegUInf, regGTail_zero]; ring
    unfold bdNormPieces
    simp only [bdRowOf, expLog_exp, expLog_ofNat_two]
    rw [expLog_ofNat]
    rw [Real.exp_log (epochRegWt_pos h _), hU]
    generalize epochRegUInf lam mu psi c rho = v at *
    generalize epochRegUStart lam mu psi c rho (Fin.last k) = u at *
    have e2 : (v - u) / lam (Fin.last k) / v * ((geomPair 1 (u / v) N).1 / (N : ℝ))
        = ((1 - u / v) * (geomPair 1 (u / v) N).1) / (N * lam (Fin.last k)) := by
      field_simp
    rw [e2, hg, one_pow, div_pow]
    field_simp
  | n + 1, j, hj => by
    have hk' : j < k := by omega
    have hv := (epochRegUInf_pos h hs).ne'
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have ih := bdNormPieces_drop h hs hN n (j + 1) (by omega)
    rw [drop_ofFn_cons (by omega : j + 1 < k + 1)]
    unfold bdNormPieces
    rw [mul_add, ih, ← add_assoc]
    congr 1
    have hsplit : ∀ f : Fin k → ℝ, (∑ i : Fin k, if j ≤ (i : ℕ) then f i else 0)
        = f ⟨j, hk'⟩ + ∑ i : Fin k, if j + 1 ≤ (i : ℕ) then f i else 0 := by
      intro f
      have e : ∀ i : Fin k, (if j ≤ (i : ℕ) then f i else 0)
          = (if i = ⟨j, hk'⟩ then f i else 0) + if j + 1 ≤ (i : ℕ) then f i else 0 := by
        intro i
        by_cases h1 : i = ⟨j, hk'⟩
        · subst h1; simp
        · have h2 : (i : ℕ) ≠ j := fun h' => h1 (Fin.ext h')
          have h3 : j ≤ (i : ℕ) ↔ j + 1 ≤ (i : ℕ) := by omega
          simp [h1, h3]
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib]
      simp
    rw [hsplit]
    congr 1
    have hl := (h.lam_pos ⟨j, by omega⟩).ne'
    have hU : epochRegWt lam mu psi c rho ⟨j, by omega⟩ * regI (lam ⟨j, by omega⟩)
        (mu ⟨j, by omega⟩) (psi ⟨j, by omega⟩) (epochRegRho lam mu psi c rho ⟨j, by omega⟩)
          (c ⟨j, hk'⟩ - epochStart c ⟨j, by omega⟩)
        = (epochRegUStart lam mu psi c rho ⟨j + 1, by omega⟩
          - epochRegUStart lam mu psi c rho ⟨j, by omega⟩) / lam ⟨j, by omega⟩ := by
      have e : epochRegUStart lam mu psi c rho ⟨j + 1, by omega⟩ = _ :=
        epochRegUStart_succ lam mu psi c rho ⟨j, hk'⟩
      rw [eq_div_iff hl, e, regU]
      have hcs : (⟨j, hk'⟩ : Fin k).castSucc = ⟨j, by omega⟩ := rfl
      rw [hcs]; ring
    have hg := sub_mul_geomPair
      (epochRegUStart lam mu psi c rho ⟨j + 1, by omega⟩ / epochRegUInf lam mu psi c rho)
      (epochRegUStart lam mu psi c rho ⟨j, by omega⟩ / epochRegUInf lam mu psi c rho) N
    simp only [bdRowOf, expLog_exp, expLog_ofNat, regIx_eq]
    rw [show epochStart c (⟨j + 1, by omega⟩ : Fin (k + 1)) = c ⟨j, hk'⟩ from rfl,
      Real.exp_log (epochRegWt_pos h _), hU]
    show _ = (epochRegUStart lam mu psi c rho ⟨j + 1, by omega⟩ ^ N
      - epochRegUStart lam mu psi c rho ⟨j, by omega⟩ ^ N) / (N * lam ⟨j, by omega⟩)
    generalize epochRegUInf lam mu psi c rho = v at *
    generalize epochRegUStart lam mu psi c rho ⟨j + 1, by omega⟩ = u' at *
    generalize epochRegUStart lam mu psi c rho ⟨j, by omega⟩ = u at *
    generalize lam ⟨j, by omega⟩ = l at *
    have e2 : (u' - u) / l / v * ((geomPair (u' / v) (u / v) N).1 / (N : ℝ))
        = ((u' / v - u / v) * (geomPair (u' / v) (u / v) N).1) / (N * l) := by
      field_simp
    rw [e2, hg, div_pow, div_pow]
    field_simp

/-- **`logEpochBDTaxaNorm` is the logarithm of the normaliser** `epochBdTaxaNorm n`, `n ≥ 1`. -/
theorem logEpochBDTaxaNorm_eq (h : EpochRatesNonneg lam mu psi c rho) (hs : EpochSampled psi rho)
    {n : ℕ} (hn : 1 ≤ n) :
    logEpochBDTaxaNorm (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho n
      = Real.log (epochBdTaxaNorm lam mu psi c rho n) := by
  have hZ := epochBdTaxaNorm_pos h hs hn
  have hv := epochRegUInf_pos h hs
  have h1 := bdNormPieces_drop h hs (by omega : n ≠ 0) k 0 (by omega)
  simp only [Nat.zero_le, ↓reduceIte] at h1
  rw [← epochBdTaxaNorm] at h1
  have h2 := epochBDUInf_drop h k 0 (by omega)
  unfold logEpochBDTaxaNorm
  rw [epochBDRows_ofFn h, rows_cons]
  unfold logBDNorm
  simp only
  rw [h2, expLog_log, expLog_log, expLog_ofNat, ← Real.log_pow,
    ← Real.log_mul (pow_pos hv _).ne' (fun h0 => by rw [h0, mul_zero] at h1; exact hZ.ne h1), h1]

theorem exp_logEpochBDTaxaNorm (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (logEpochBDTaxaNorm (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c)
      rho n) = epochBdTaxaNorm lam mu psi c rho n := by
  rw [logEpochBDTaxaNorm_eq h hs hn, Real.exp_log (epochBdTaxaNorm_pos h hs hn)]

/-! ### The densities -/

section Dens

variable {ι : Type} [DecidableEq ι] [Fintype ι]

private theorem exp_const (n : ℕ) :
    Real.exp ((ExpLog.ofNat (n - 1) : ℝ) * ExpLog.log (ExpLog.ofNat 2) - Real.log (n ! : ℝ))
      = 2 ^ (n - 1) / (n ! : ℝ) := by
  rw [expLog_ofNat_two, expLog_log, expLog_ofNat, ← Real.log_pow, Real.exp_sub,
    Real.exp_log (by positivity), Real.exp_log (by positivity)]

private theorem lam_mul_g_pos (h : EpochRatesNonneg lam mu psi c rho) {y : ℝ} (hy : 0 ≤ y) :
    0 < epochLam lam c y * epochRegG lam mu psi c rho y :=
  mul_pos (h.lam_pos _) (epochRegG_pos h hy)

variable {t : HTree ℝ ι}

/-- **`logEpochBDOrigin` is the log-density given the origin `T`**: on a well-formed tree on all the
taxa with distinct node heights in `(0, T)`. -/
theorem epochBdPrior_dens_eq [Nonempty ι] (h : EpochRatesNonneg lam mu psi c rho) (hw : WF t)
    (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hpos : ∀ h ∈ nodeHeights t, 0 < h) {T : ℝ} (hT : 0 < T) (htT : ∀ h ∈ nodeHeights t, h < T) :
    iidDens (bdDepthOf (epochLam lam c) (epochRegG lam mu psi c rho)
        (epochRegU lam mu psi c rho) T) (toTime t hw)
      = ENNReal.ofReal (Real.exp (logEpochBDOrigin (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
          (List.ofFn c) rho T t)) := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  set x := rankHeights (gen t) (Fintype.card ι - 1) with hxdef
  have hL := sortedHeights_eq_ofFn hw ht hd
  have hxpos : ∀ j, 0 < x j := fun j => hpos _ (rankHeights_mem hw ht hd j)
  have hxT : ∀ j, x j < T := fun j => htT _ (rankHeights_mem hw ht hd j)
  have hx : x ∈ posIncr (Fintype.card ι - 1) := ⟨strictMono_rankHeights hw ht hd, hxpos⟩
  have hU := epochRegU_pos h hT
  rw [iidDens, rankTreeDens_toTime _ hw ht hd, ← hxdef, Set.indicator_of_mem hx,
    iidConst_eq hn]
  have hdep : ∀ j, bdDepthOf (epochLam lam c) (epochRegG lam mu psi c rho)
      (epochRegU lam mu psi c rho) T (x j)
        = ENNReal.ofReal (epochLam lam c (x j) * epochRegG lam mu psi c rho (x j)
            / epochRegU lam mu psi c rho T) := fun j =>
    Set.indicator_of_mem (show x j ∈ Set.Ioo 0 T from ⟨hxpos j, hxT j⟩) _
  simp_rw [hdep]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ =>
      (div_pos (lam_mul_g_pos h (hxpos j).le) hU).le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold logEpochBDOrigin
  simp only
  rw [hL, ← hxdef, leafCount_eq_card hw ht, sumL_map_ofFn, logFact_eq, epochBDU_eq h,
    Finset.sum_congr rfl fun j _ => logBDBranch_eq h (hxpos j).le, Real.exp_sub, Real.exp_add,
    exp_const, Real.exp_sum, Finset.prod_congr rfl fun j _ =>
      Real.exp_log (lam_mul_g_pos h (hxpos j).le), expLog_log, expLog_ofNat, ← Real.log_pow,
    Real.exp_log (pow_pos hU _), Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_div_assoc]

/-- **`logEpochBDRoot` is the log-density of the heights below the root given the root age**, the
root age the height of the tree: on a well-formed tree on all the taxa, two or more, with distinct
positive node heights. -/
theorem epochBdRootPrior_dens_eq (hn : 2 ≤ Fintype.card ι)
    (h : EpochRatesNonneg lam mu psi c rho) (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hpos : ∀ h ∈ nodeHeights t, 0 < h) :
    rootDens (ι := ι) (bdDepthOf (epochLam lam c) (epochRegG lam mu psi c rho)
        (epochRegU lam mu psi c rho) (height t))
          (lowerHeights (rankHeights (gen t) (Fintype.card ι - 1)))
      = ENNReal.ofReal (Real.exp (logEpochBDRoot (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
          (List.ofFn c) rho t)) := by
  set x := rankHeights (gen t) (Fintype.card ι - 1) with hxdef
  set R := height t with hRdef
  have hL := sortedHeights_eq_ofFn hw ht hd
  have hmono := strictMono_rankHeights hw ht hd
  have hxpos : ∀ j, 0 < x j := fun j => hpos _ (rankHeights_mem hw ht hd j)
  have hxR : ∀ j, x j ≤ R := by
    intro j
    have hm := rankHeights_mem hw ht hd j
    rw [← List.mem_toFinset, toFinset_nodeHeights] at hm
    change rankHeights _ _ j ≤ height t
    rw [← height_toOriented]
    exact OrientedTimeTree.nodeHeights_le_height hw hm
  set top : Fin (Fintype.card ι - 1) := ⟨Fintype.card ι - 2, by omega⟩
  have hyR : ∀ j : Fin (Fintype.card ι - 2), lowerHeights x j < R := fun j =>
    (hmono (show (⟨j, by omega⟩ : Fin (Fintype.card ι - 1)) < top from
      Fin.mk_lt_mk.2 j.2)).trans_le (hxR top)
  have hR0 : 0 < R := (hxpos top).trans_le (hxR top)
  have hy : lowerHeights x ∈ posIncr (Fintype.card ι - 2) :=
    ⟨fun i j hij => hmono (Fin.mk_lt_mk.2 hij), fun j => hxpos _⟩
  have hU := epochRegU_pos h hR0
  have hdep : ∀ j, bdDepthOf (epochLam lam c) (epochRegG lam mu psi c rho)
      (epochRegU lam mu psi c rho) R (lowerHeights x j)
        = ENNReal.ofReal (epochLam lam c (lowerHeights x j) *
            epochRegG lam mu psi c rho (lowerHeights x j) / epochRegU lam mu psi c rho R) :=
    fun j =>
    Set.indicator_of_mem (show lowerHeights x j ∈ Set.Ioo 0 R from ⟨hxpos _, hyR j⟩) _
  unfold rootDens
  rw [Set.indicator_of_mem hy, rootConst_eq (by omega)]
  simp_rw [hdep]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ =>
      (div_pos (lam_mul_g_pos h (hy.2 j).le) hU).le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold logEpochBDRoot
  simp only
  have hn1 : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card ι - 1)
  have hf : ((Fintype.card ι - 1)! : ℝ)
      = ((Fintype.card ι - 1 : ℕ) : ℝ) * ((Fintype.card ι - 2)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : Fintype.card ι - 1 ≠ 0)).symm
  have hsum : ∀ j : Fin (Fintype.card ι - 1 - 1),
      logBDBranch (epochBDRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho)
        (x ⟨j, by omega⟩) = Real.log (epochLam lam c (x ⟨j, by omega⟩) *
          epochRegG lam mu psi c rho (x ⟨j, by omega⟩)) := fun j =>
    logBDBranch_eq h (hxpos _).le
  rw [hL, ← hxdef, dropLast_ofFn, leafCount_eq_card hw ht, sumL_map_ofFn, logFact_eq, ← hRdef,
    epochBDU_eq h, Finset.sum_congr rfl fun j _ => hsum j, Real.exp_sub, Real.exp_add,
    Real.exp_sub, exp_const, Real.exp_sum, Finset.prod_congr rfl fun j _ =>
      Real.exp_log (lam_mul_g_pos h (hxpos _).le), expLog_log, expLog_log, expLog_ofNat,
    expLog_ofNat, ← Real.log_pow, Real.exp_log (pow_pos hU _), Real.exp_log hn1,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hf]
  have hprod : ∏ j, epochLam lam c (lowerHeights x j) * epochRegG lam mu psi c rho
      (lowerHeights x j) = ∏ j : Fin (Fintype.card ι - 1 - 1), epochLam lam c (x ⟨j, by omega⟩) *
        epochRegG lam mu psi c rho (x ⟨j, by omega⟩) := rfl
  rw [hprod]
  field_simp

private theorem getLastD_eq_topHeight (x : Fin (Fintype.card ι - 1) → ℝ) :
    (List.ofFn x).getLastD 0 = topHeight x := by
  unfold topHeight
  split_ifs with hk
  · rw [getLastD_ofFn x (by omega)]
    congr 1
  · have h0 : Fintype.card ι - 1 = 0 := by omega
    have : List.ofFn x = [] := List.eq_nil_of_length_eq_zero (by simp [h0])
    rw [this]; rfl

/-- **`logEpochBDTaxa` is the log-density given the taxa only, the origin integrated out**: on a
well-formed tree on all the taxa with distinct positive node heights. -/
theorem epochBdTaxaDens_eq [Nonempty ι] (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hpos : ∀ h ∈ nodeHeights t, 0 < h) :
    epochBdTaxaDens lam mu psi c rho (toTime t hw)
      = ENNReal.ofReal (Real.exp (logEpochBDTaxa (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
          (List.ofFn c) rho t)) := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  set x := rankHeights (gen t) (Fintype.card ι - 1) with hxdef
  have hL := sortedHeights_eq_ofFn hw ht hd
  have hxpos : ∀ j, 0 < x j := fun j => hpos _ (rankHeights_mem hw ht hd j)
  have hx : x ∈ posIncr (Fintype.card ι - 1) := ⟨strictMono_rankHeights hw ht hd, hxpos⟩
  have hR := (topHeight_spec hx).1
  have hG := epochRegGTail_pos h hs hR
  have hZ := epochBdTaxaNorm_pos h hs hn
  have hN := exp_logEpochBDTaxaNorm h hs hn
  rw [epochBdTaxaDens, rankTreeDens_toTime _ hw ht hd, ← hxdef, Set.indicator_of_mem hx,
    iidConst_eq hn, ← ENNReal.ofReal_prod_of_nonneg fun j _ => (lam_mul_g_pos h (hxpos j).le).le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => (lam_mul_g_pos h (hxpos j).le).le))]
  congr 1
  rw [logEpochBDTaxaNorm] at hN
  unfold logEpochBDTaxa
  simp only
  rw [hL, ← hxdef, leafCount_eq_card hw ht, getLastD_eq_topHeight, sumL_map_ofFn, logFact_eq,
    logBDTail_eq h hs hR, Finset.sum_congr rfl fun j _ => logBDBranch_eq h (hxpos j).le,
    Real.exp_sub, Real.exp_add, Real.exp_add, exp_const, Real.exp_sum,
    Finset.prod_congr rfl fun j _ => Real.exp_log (lam_mul_g_pos h (hxpos j).le), hN,
    Real.exp_log hG, mul_div_assoc]

end Dens

end HTree

end PhyloLean
