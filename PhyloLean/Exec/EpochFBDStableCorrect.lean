import PhyloLean.BirthDeath.Forward.EpochNonnegLaws
import PhyloLean.Exec.EpochBDCorrect
import PhyloLean.Exec.EpochFBDAgesCorrect
import PhyloLean.Exec.EpochFBDStable
import PhyloLean.Exec.FBDStableCorrect

/-!
# The stable fossilized birth-death programs with rates by epoch: the normalisers

Over `ℝ`, for the programs of `Exec/EpochFBDStable`. The lists they take are those of the library's
vectors; rounding is not covered. The laws are those of `BirthDeath/Forward/EpochNonnegLaws`, whose
sampling rates may be `0` in some epochs; for positive rates these are `epochSaPrior`,
`epochSaRootPrior` and `epochFbdAgesLaw`.

**The functions.** The program's `p₀`, `log g` and factor of a tip are the library's, and its
`logUInc` is the log of an increment of `u` (`exp_logUInc`): in one epoch this is `regI_sub`, and
over several the terms telescope.

**The polynomial.** A fossil at the age `s` acts on `Ψ(c + y')`, `c = u(s) + δ`, as
`(δ (ψ + w δ) + (ψ + 2 w δ) y' + w y'²) d/dy'` (`comp_agesStepOf`), so the steps of `Exec/FBDStable`
keep the invariant `LogCoefs` of `Exec/FBDStableCorrect` (`logCoefs_epochStableCoefs`). With all the
orders kept the sum over the orders from `1` is `Ψ(c + h) - Ψ(c)` (`exp_logEpochPsiInc`), the degree
of `Ψ` being at most `m + k` (`natDegree_agesPolyOf_le`).

| Theorem | Statement |
|---|---|
| `epochMissed_eq`, `epochSampPsi_eq`, `logBDG_eq`, `logEpochTip_eq` | `p₀`, `ψ`, `log g`, `log w` |
| `exp_logUInc` | **`exp (logUInc s X) = u(X) - u(s)`**, `X` an age above `s` or `∞` |
| `exp_logEpochPsiAt` | **`exp (logEpochPsiAt … X … e) = Ψ^{(e)}(u(X))`** |
| `exp_logEpochPsiInc` | **`exp (logEpochPsiInc … A B …) = Ψ(u(B)) - Ψ(u(A))`** |
| `exp_logEpochSumS` | **`exp (logEpochSumS …)` is `epochRegAgesSum`** at the oldest age |
| `epochRegFbdOriginNormS_eq`, `epochRegFbdRootNormS_eq`, `epochRegFbdAgesNormS_eq` | **the normalisers are the masses**, sampling rates `≥ 0` |
| `epochFbdOriginNormS_eq`, `epochFbdRootNormS_eq`, `epochFbdAgesNormS_eq` | the same for positive rates, as in `Exec/EpochFBDCorrect`, `Exec/EpochFBDAgesCorrect` |
| `logEpochFBDOriginNormS_eq`, `logEpochFBDRootNormS_eq`, `logEpochFBDAgesNormS_eq` | the values of the programs kept by coefficients |

Hypotheses for sampling rates `≥ 0`: `EpochRatesNonneg`, `0 < ρ`, a positive sampling rate at the
age of each fossil, ages `≥ 0` below the origin or the root age, distinct fossil ages and a sample
at the present. Given the root age also two taxa, and a positive mass: two samples at the present,
or taxa that can all be tips (`EpochTaxaSampled`). For positive rates the hypotheses are those of
the theorems for the programs kept by coefficients.

The densities at the tree are in `Exec/EpochFBDStableTreeCorrect`.
-/

open Polynomial MeasureTheory
open scoped Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

/-! ### The probability of no sample, in one epoch -/

section OneEpoch

variable {l m p r : ℝ}

theorem regSubz_eq (hl : 0 < l) (hp : 0 ≤ p) :
    (regSubz l m p : ℝ) = bdsC1 l m p - (l - m + p) := by
  have h2 := bdsC1_sq (m := m) hl.le hp
  have h0 := bdsC1_nonneg (lam := l) (mu := m) (psi := p)
  unfold regSubz
  rw [regC1x_eq hl hp, expLog_ofNat_four]
  by_cases h : l - m + p ≤ 0
  · rw [show (ExpLog.ble (l - m + p) 0) = true from decide_eq_true h]; rfl
  · rw [show (ExpLog.ble (l - m + p) 0) = false from decide_eq_false h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [div_eq_iff (by linarith)]
    linear_combination -h2

/-- The program's `p₀` in one epoch is the library's. -/
theorem regMissedx_eq (hl : 0 < l) (hp : 0 ≤ p) {t : ℝ} (hB : regB l m p r t ≠ 0) :
    (regMissedx l m p r (1 - r) t : ℝ) = regP0 l m p r t := by
  have hE := (Real.exp_pos (-(bdsC1 l m p * t / 2))).ne'
  have e1 : Real.exp (-(bdsC1 l m p * t))
      = Real.exp (-(bdsC1 l m p * t / 2)) * Real.exp (-(bdsC1 l m p * t / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hC := regC_sub (bdsC1 l m p) t
  unfold regMissedx
  simp only
  rw [regC1x_eq hl hp, regBx_eq hl hp, regSubz_eq hl hp, regBetax_eq, regSx_eq, expLog_exp,
    expLog_ofNat_two, regP0_eq_div (mul_nonneg hl.le hp) hl.ne' hB, e1,
    show (1 - r) * (Real.exp (-(bdsC1 l m p * t / 2)) * Real.exp (-(bdsC1 l m p * t / 2)))
        + ((1 - r) * (bdsC1 l m p - (l - m + p)) + 2 * (r * m)) *
          (Real.exp (-(bdsC1 l m p * t / 2)) * regS (bdsC1 l m p) t)
      = Real.exp (-(bdsC1 l m p * t / 2)) * ((1 - r) * Real.exp (-(bdsC1 l m p * t / 2))
        + ((1 - r) * (bdsC1 l m p - (l - m + p)) + 2 * (r * m)) * regS (bdsC1 l m p) t) by ring,
    mul_div_mul_left _ _ hE, ← hC]
  congr 1
  ring

end OneEpoch

/-! ### The tables -/

variable {k : ℕ} {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho : ℝ}

/-- The program's tables for the library's vectors. -/
noncomputable abbrev tablesOf (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ) :
    EpochTables ℝ :=
  epochTables (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho

/-- The row of the epoch `j` for `p₀`, in the library's terms. -/
noncomputable def sampRowOf (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ)
    (j : Fin (k + 1)) : SampRow ℝ :=
  ⟨epochStart c j, lam j, mu j, psi j, epochRegRho lam mu psi c rho j,
    1 - epochRegRho lam mu psi c rho j⟩

/-- The rows from the epoch `j` backwards. -/
theorem epochSampRowsFrom_drop (h : EpochRatesNonneg lam mu psi c rho) :
    ∀ (n j : ℕ) (hj : j + n = k),
    epochSampRowsFrom (epochStart c ⟨j, by omega⟩) (epochRegRho lam mu psi c rho ⟨j, by omega⟩)
        (1 - epochRegRho lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn lam).drop j) ((List.ofFn mu).drop j) ((List.ofFn psi).drop j)
        ((List.ofFn c).drop j)
      = (List.ofFn (sampRowOf lam mu psi c rho)).drop j
  | 0, j, hj => by
    have hk : j < k + 1 := by omega
    rw [drop_ofFn_cons hk lam, drop_ofFn_cons hk mu, drop_ofFn_cons hk psi,
      drop_ofFn_cons hk (sampRowOf lam mu psi c rho), drop_ofFn_nil (by omega) c,
      drop_ofFn_nil (by omega) (sampRowOf lam mu psi c rho)]
    rfl
  | n + 1, j, hj => by
    have hk : j < k + 1 := by omega
    have hk' : j < k := by omega
    have ih := epochSampRowsFrom_drop h n (j + 1) (by omega)
    rw [drop_ofFn_cons hk lam, drop_ofFn_cons hk mu, drop_ofFn_cons hk psi,
      drop_ofFn_cons hk (sampRowOf lam mu psi c rho), drop_ofFn_cons hk' c]
    unfold epochSampRowsFrom
    refine congrArg₂ List.cons rfl ?_
    rw [← ih]
    have hB := (h.regB_pos ⟨j, hk⟩ (h.dur_pos ⟨j, hk'⟩).le).ne'
    have r1 : epochRegRho lam mu psi c rho ⟨j + 1, by omega⟩ = _ :=
      epochRegRho_succ lam mu psi c rho ⟨j, hk'⟩
    rw [show (⟨j, hk'⟩ : Fin k).castSucc = ⟨j, hk⟩ from rfl] at hB r1
    dsimp only
    rw [regSampledx_eq (h.lam_pos ⟨j, hk⟩) (h.psi_nonneg ⟨j, hk⟩) hB,
      regMissedx_eq (h.lam_pos ⟨j, hk⟩) (h.psi_nonneg ⟨j, hk⟩) hB, r1, sub_sub_cancel]
    rfl

/-- The table for `p₀` is the list of the library's start values. -/
theorem epochSampRows_ofFn (h : EpochRatesNonneg lam mu psi c rho) :
    (tablesOf lam mu psi c rho).samp = List.ofFn (sampRowOf lam mu psi c rho) := by
  have h0 := epochSampRowsFrom_drop h k 0 (by omega)
  simp only [List.drop_zero] at h0
  exact h0

/-- From a row at or before the epoch of `t`, the program finds the row of the epoch of `t`. -/
theorem sampRowAt_drop (h : EpochRatesNonneg lam mu psi c rho) (t : ℝ) :
    ∀ (n j : ℕ) (hj : j + n = k), j ≤ (epoch c t : ℕ) →
    sampRowAt t (sampRowOf lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn (sampRowOf lam mu psi c rho)).drop (j + 1))
      = sampRowOf lam mu psi c rho (epoch c t)
  | 0, j, hj, hle => by
    rw [drop_ofFn_nil (by omega)]
    have h2 := (epoch c t).2
    exact congrArg (sampRowOf lam mu psi c rho)
      (Fin.ext (le_antisymm hle (by simp only; omega)))
  | n + 1, j, hj, hle => by
    have hk' : j < k := by omega
    have hiff := le_iff_lt_epoch (t := t) h.strictMono ⟨j, hk'⟩
    rw [drop_ofFn_cons (by omega : j + 1 < k + 1)]
    show (if decide (c ⟨j, hk'⟩ ≤ t) = true then _ else _) = _
    by_cases hc : c ⟨j, hk'⟩ ≤ t
    · rw [ite_eq_left (decide_eq_true hc)]
      exact sampRowAt_drop h t n (j + 1) (by omega) (hiff.1 hc)
    · rw [ite_eq_right (by simpa using hc)]
      have h1 : ¬ j < (epoch c t : ℕ) := fun h' => hc (hiff.2 h')
      exact congrArg (sampRowOf lam mu psi c rho) (Fin.ext (by simp only; omega))

/-- **The program's epoch of the age `t`, for `p₀`, is the library's.** -/
theorem sampAt_samp (h : EpochRatesNonneg lam mu psi c rho) (t : ℝ) :
    sampAt (tablesOf lam mu psi c rho).samp t = sampRowOf lam mu psi c rho (epoch c t) := by
  have e : List.ofFn (sampRowOf lam mu psi c rho) = sampRowOf lam mu psi c rho ⟨0, by omega⟩
      :: (List.ofFn (sampRowOf lam mu psi c rho)).drop (0 + 1) := by
    rw [← drop_ofFn_cons, List.drop_zero]
  rw [epochSampRows_ofFn h, e]
  exact sampRowAt_drop h t k 0 (by omega) (Nat.zero_le _)

/-! ### The functions of the process -/

/-- **`epochMissed` is `p₀`**, at ages `t ≥ 0`. -/
theorem epochMissed_eq (h : EpochRatesNonneg lam mu psi c rho) {t : ℝ} (ht : 0 ≤ t) :
    epochMissed (tablesOf lam mu psi c rho) t = epochRegP0 lam mu psi c rho t := by
  unfold epochMissed
  rw [sampAt_samp h]
  exact regMissedx_eq (h.lam_pos _) (h.psi_nonneg _) (h.regB_pos _ (h.sub_nonneg ht)).ne'

theorem epochSampPsi_eq (h : EpochRatesNonneg lam mu psi c rho) (t : ℝ) :
    epochSampPsi (tablesOf lam mu psi c rho) t = epochPsi psi c t := by
  unfold epochSampPsi
  rw [sampAt_samp h]
  rfl

/-- **`logBDG` is `log g`**, at ages `t ≥ 0`. -/
theorem logBDG_eq (h : EpochRatesNonneg lam mu psi c rho) {t : ℝ} (ht : 0 ≤ t) :
    logBDG (tablesOf lam mu psi c rho).bd t = Real.log (epochRegG lam mu psi c rho t) := by
  have h1 := logBDBranch_eq h ht
  have h2 : logBDBranch (tablesOf lam mu psi c rho).bd t
      = Real.log (bdAt (tablesOf lam mu psi c rho).bd t).lam
        + logBDG (tablesOf lam mu psi c rho).bd t := rfl
  have h3 : (bdAt (tablesOf lam mu psi c rho).bd t).lam = epochLam lam c t :=
    congrArg BDRow.lam (bdAt_epochBDRows h t)
  rw [Real.log_mul (show epochLam lam c t ≠ 0 from (h.lam_pos _).ne')
    (epochRegG_pos h ht).ne'] at h1
  rw [h3] at h2
  exact add_left_cancel (h2.symm.trans h1)

/-- **`logEpochTip` is the log of the factor of a tip**, without removal, where it is positive. -/
theorem logEpochTip_eq (h : EpochRatesNonneg lam mu psi c rho) {y : ℝ} (hy : 0 ≤ y)
    (hpos : 0 < saTipOf (epochPsi psi c) (epochRegP0 lam mu psi c rho) (epochRegG lam mu psi c rho)
      rho 0 y) :
    logEpochTip (tablesOf lam mu psi c rho) rho y
      = Real.log (saTipOf (epochPsi psi c) (epochRegP0 lam mu psi c rho)
        (epochRegG lam mu psi c rho) rho 0 y) := by
  have hg := epochRegG_pos h hy
  unfold logEpochTip
  unfold saTipOf at hpos ⊢
  by_cases h0 : y = 0
  · rw [show ExpLog.beq y (0 : ℝ) = true by simp [ExpLog.beq, h0], ite_eq_left rfl, ite_eq_left h0,
      expLog_ofNat_four, expLog_log]
  · rw [ite_eq_right h0] at hpos
    rw [show ExpLog.beq y (0 : ℝ) = false by simp [ExpLog.beq, h0], ite_eq_right (by simp),
      ite_eq_right h0, epochSampPsi_eq h, epochMissed_eq h hy, logBDG_eq h hy, expLog_log,
      expLog_log]
    simp only [zero_add, sub_zero, one_mul] at hpos ⊢
    have h1 : epochPsi psi c y * epochRegP0 lam mu psi c rho y ≠ 0 := fun e => by
      rw [e, zero_div] at hpos; exact hpos.false
    rw [Real.log_div h1 hg.ne', Real.log_mul (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h1)]

/-! ### The increments of `u` -/

/-- `u` at an age or at `∞`. -/
noncomputable def uEnd (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ) : Option ℝ → ℝ
  | some X => epochRegU lam mu psi c rho X
  | none => epochRegUInf lam mu psi c rho

/-- The age `s` is below `X`, an age or `∞`. -/
def Below (s : ℝ) : Option ℝ → Prop
  | some X => s < X
  | none => True

theorem Below.of_le {s s' : ℝ} {X : Option ℝ} (h : Below s X) (hs : s' ≤ s) : Below s' X := by
  cases X with
  | some X => exact hs.trans_lt h
  | none => trivial

/-- `u(s) < u(X)`. -/
theorem epochRegU_lt_uEnd (h : EpochRatesNonneg lam mu psi c rho) (hs : EpochSampled psi rho)
    {s : ℝ} (hs0 : 0 ≤ s) {X : Option ℝ} (hX : Below s X) :
    epochRegU lam mu psi c rho s < uEnd lam mu psi c rho X := by
  cases X with
  | some X => exact strictMonoOn_epochRegU h hs0 (hs0.trans (le_of_lt hX)) hX
  | none =>
    have h1 : 0 ≤ s + 1 := by linarith
    exact (strictMonoOn_epochRegU h hs0 h1 (lt_add_one s)).trans_le (epochRegU_mem h hs h1).2

private theorem exp_half_mul (a : ℝ) :
    Real.exp (-a) = Real.exp (-(a / 2)) * Real.exp (-(a / 2)) := by
  rw [← Real.exp_add]; ring_nf

/-- Within one epoch, up to an age. -/
theorem exp_logUPiece_some (h : EpochRatesNonneg lam mu psi c rho) (j : Fin (k + 1)) {s X : ℝ}
    (hs : s ∈ epochIcc c j) (hX : X ∈ epochIcc c j) (hsX : s < X) :
    Real.exp (logUPiece (bdRowOf lam mu psi c rho j) s (some X))
      = epochRegU lam mu psi c rho X - epochRegU lam mu psi c rho s := by
  have hw := epochRegWt_pos h j
  have ha : 0 ≤ s - epochStart c j := sub_nonneg.2 hs.1
  have hb : 0 ≤ X - epochStart c j := sub_nonneg.2 hX.1
  have hBa := h.regB_pos j ha
  have hBb := h.regB_pos j hb
  have hl := h.lam_pos j
  have hI := regI_sub _ _ hBa.ne' hBb.ne'
  have hS := regS_pos (bdsC1_nonneg (lam := lam j) (mu := mu j) (psi := psi j)) (sub_pos.2 hsX)
  rw [epochRegU_eq h hX, epochRegU_eq h hs]
  unfold logUPiece
  simp only [bdRowOf, expLog_log, expLog_ofNat_two, regBetax_eq, regSx_eq]
  rw [sub_sub_sub_cancel_right] at hI
  unfold regU
  generalize epochRegWt lam mu psi c rho j = w at *
  generalize epochRegRho lam mu psi c rho j = r at *
  have e : X - s = (X - epochStart c j) - (s - epochStart c j) := by ring
  generalize hda : s - epochStart c j = a at *
  generalize hdb : X - epochStart c j = b at *
  have hpos : 0 < lam j * (Real.exp (-(bdsC1 (lam j) (mu j) (psi j) * (X - s) / 2))
      * regS (bdsC1 (lam j) (mu j) (psi j)) (X - s))
      / (2 * (Real.exp (-(bdsC1 (lam j) (mu j) (psi j) * a / 2)) * regB (lam j) (mu j) (psi j) r a
        * (Real.exp (-(bdsC1 (lam j) (mu j) (psi j) * b / 2))
          * regB (lam j) (mu j) (psi j) r b))) := by positivity
  rw [Real.exp_add, Real.exp_add, Real.exp_log hw, Real.exp_log hpos]
  have e1 : Real.exp (-(bdsC1 (lam j) (mu j) (psi j) * a)) *
      Real.exp (-(bdsC1 (lam j) (mu j) (psi j) * (X - s) / 2))
      = Real.exp (-(bdsC1 (lam j) (mu j) (psi j) * a / 2)) *
        Real.exp (-(bdsC1 (lam j) (mu j) (psi j) * b / 2)) := by
    rw [e, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have h3 := (Real.exp_pos (-(bdsC1 (lam j) (mu j) (psi j) * a / 2))).ne'
  have h4 := (Real.exp_pos (-(bdsC1 (lam j) (mu j) (psi j) * b / 2))).ne'
  have e2 : epochRegUStart lam mu psi c rho j + w * (lam j * regI (lam j) (mu j) (psi j) r b)
      - (epochRegUStart lam mu psi c rho j + w * (lam j * regI (lam j) (mu j) (psi j) r a))
      = w * (lam j * (regI (lam j) (mu j) (psi j) r b - regI (lam j) (mu j) (psi j) r a)) := by ring
  rw [e2, hI]
  congr 1
  rw [← mul_div_assoc, mul_left_comm, ← mul_assoc (Real.exp _) (Real.exp _), e1]
  field_simp

/-- In the oldest epoch, up to `∞`. -/
theorem exp_logUPiece_none (h : EpochRatesNonneg lam mu psi c rho) (hsm : EpochSampled psi rho)
    {s : ℝ} (hs : s ∈ epochIcc c (Fin.last k)) :
    Real.exp (logUPiece (bdRowOf lam mu psi c rho (Fin.last k)) s none)
      = epochRegUInf lam mu psi c rho - epochRegU lam mu psi c rho s := by
  have hw := epochRegWt_pos h (Fin.last k)
  have ha : 0 ≤ s - epochStart c (Fin.last k) := sub_nonneg.2 hs.1
  have hBa := h.regB_pos (Fin.last k) ha
  have hl := h.lam_pos (Fin.last k)
  have hb := h.regCK_last_pos hsm
  have hI := regI_add_regGTail hb.ne' hBa.ne'
  rw [epochRegU_eq h hs, epochRegUInf, ← hI]
  unfold logUPiece
  simp only [bdRowOf, expLog_log, expLog_ofNat_two, regBetax_eq]
  unfold regU regGTail
  generalize epochRegWt lam mu psi c rho (Fin.last k) = w at *
  generalize epochRegRho lam mu psi c rho (Fin.last k) = r at *
  generalize s - epochStart c (Fin.last k) = a at *
  generalize lam (Fin.last k) = l at *
  generalize mu (Fin.last k) = m at *
  generalize psi (Fin.last k) = p at *
  rw [Real.exp_add, Real.exp_add, Real.exp_log hw, Real.exp_log (by positivity),
    exp_half_mul (bdsC1 l m p * a)]
  have h3 := (Real.exp_pos (-(bdsC1 l m p * a / 2))).ne'
  have hb' := hb.ne'
  have hB' := hBa.ne'
  have e : ∀ v x y : ℝ, v + w * (l * (x + y)) - (v + w * (l * x)) = w * (l * y) := by
    intros; ring
  rw [e]
  congr 1
  field_simp

private theorem bd_cons (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ) :
    List.ofFn (bdRowOf lam mu psi c rho) = bdRowOf lam mu psi c rho ⟨0, by omega⟩
      :: (List.ofFn (bdRowOf lam mu psi c rho)).drop (0 + 1) := by
  rw [← drop_ofFn_cons, List.drop_zero]

private theorem mem_epochIcc_of_eq (h : EpochRatesNonneg lam mu psi c rho) {s : ℝ} (hs0 : 0 ≤ s)
    {j : Fin (k + 1)} (hj : epoch c s = j) : s ∈ epochIcc c j := hj ▸ mem_epochIcc h.strictMono hs0

/-- From a row at or before the epoch of `s`, the program computes `log (u(X) - u(s))`. -/
theorem exp_logUIncFrom (h : EpochRatesNonneg lam mu psi c rho) (hsm : EpochSampled psi rho)
    (X : Option ℝ) : ∀ (n j : ℕ) (hj : j + n = k) (s : ℝ), 0 ≤ s → j ≤ (epoch c s : ℕ) →
    Below s X →
    Real.exp (logUIncFrom X s (bdRowOf lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn (bdRowOf lam mu psi c rho)).drop (j + 1)))
      = uEnd lam mu psi c rho X - epochRegU lam mu psi c rho s
  | 0, j, hj, s, hs0, hle, hX => by
    have h2 := (epoch c s).2
    have e : (⟨j, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simpa using hj)
    have hs : s ∈ epochIcc c (Fin.last k) := mem_epochIcc_of_eq h hs0 (Fin.ext (by
      simp only [Fin.val_last]; omega))
    rw [drop_ofFn_nil (by omega), e]
    unfold logUIncFrom
    cases X with
    | none => exact exp_logUPiece_none h hsm hs
    | some X =>
      refine exp_logUPiece_some h _ hs ⟨hs.1.trans (le_of_lt hX), fun i hi => ?_⟩ hX
      have := congrArg Fin.val hi
      simp only [Fin.val_last, Fin.val_castSucc] at this
      omega
  | n + 1, j, hj, s, hs0, hle, hX => by
    have hk' : j < k := by omega
    have hiff := le_iff_lt_epoch (t := s) h.strictMono ⟨j, hk'⟩
    rw [drop_ofFn_cons (by omega : j + 1 < k + 1)]
    unfold logUIncFrom
    by_cases hc : c ⟨j, hk'⟩ ≤ s
    · rw [show ExpLog.ble (bdRowOf lam mu psi c rho ⟨j + 1, by omega⟩).start s = true from
        decide_eq_true hc, ite_eq_left rfl]
      exact exp_logUIncFrom h hsm X n (j + 1) (by omega) s hs0 (hiff.1 hc) hX
    · rw [show ExpLog.ble (bdRowOf lam mu psi c rho ⟨j + 1, by omega⟩).start s = false from
        decide_eq_false hc, ite_eq_right (by simp)]
      have h1 : ¬ j < (epoch c s : ℕ) := fun h' => hc (hiff.2 h')
      have hs : s ∈ epochIcc c ⟨j, by omega⟩ :=
        mem_epochIcc_of_eq h hs0 (Fin.ext (by simp only; omega))
      have hcs : c ⟨j, hk'⟩ ∈ epochIcc c ⟨j, by omega⟩ :=
        ⟨hs.1.trans (not_le.1 hc).le, fun i hi => by
          rw [show i = ⟨j, hk'⟩ from Fin.ext (congrArg Fin.val hi).symm]⟩
      have hst : (bdRowOf lam mu psi c rho ⟨j + 1, by omega⟩).start = c ⟨j, hk'⟩ := rfl
      by_cases hE : endLe X (c ⟨j, hk'⟩) = true
      · rw [hst, ite_eq_left hE]
        cases X with
        | none => exact absurd hE (by simp [endLe])
        | some X =>
          have hXc : X ≤ c ⟨j, hk'⟩ := of_decide_eq_true hE
          exact exp_logUPiece_some h _ hs ⟨hs.1.trans (le_of_lt hX), fun i hi => by
            rwa [show i = ⟨j, hk'⟩ from Fin.ext (congrArg Fin.val hi).symm]⟩ hX
      · rw [hst, ite_eq_right hE]
        have hXc : Below (c ⟨j, hk'⟩) X := by
          cases X with
          | none => trivial
          | some X =>
            exact not_le.1 fun h' => hE (decide_eq_true h')
        have hc0 := (h.time_pos ⟨j, hk'⟩).le
        have ih := exp_logUIncFrom h hsm X n (j + 1) (by omega) (c ⟨j, hk'⟩) hc0
          ((le_iff_lt_epoch (t := c ⟨j, hk'⟩) h.strictMono ⟨j, hk'⟩).1 le_rfl) hXc
        rw [exp_logSumExp (by simp), List.map_cons, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_cons, List.sum_nil, ih, exp_logUPiece_some h _ hs hcs (not_le.1 hc)]
        ring

/-- **`logUInc` is the log of an increment of `u`**: for an age `s ≥ 0` below `X`, an age or `∞`. -/
theorem exp_logUInc (h : EpochRatesNonneg lam mu psi c rho) (hsm : EpochSampled psi rho) {s : ℝ}
    (hs0 : 0 ≤ s) {X : Option ℝ} (hX : Below s X) :
    Real.exp (logUInc (tablesOf lam mu psi c rho).bd s X)
      = uEnd lam mu psi c rho X - epochRegU lam mu psi c rho s := by
  show Real.exp (logUInc (epochBDRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c)
    rho) s X) = _
  rw [epochBDRows_ofFn h, bd_cons]
  exact exp_logUIncFrom h hsm X k 0 (by omega) s hs0 (Nat.zero_le _) hX

theorem logUInc_eq (h : EpochRatesNonneg lam mu psi c rho) (hsm : EpochSampled psi rho) {s : ℝ}
    (hs0 : 0 ≤ s) {X : Option ℝ} (hX : Below s X) :
    logUInc (tablesOf lam mu psi c rho).bd s X
      = Real.log (uEnd lam mu psi c rho X - epochRegU lam mu psi c rho s) := by
  rw [← exp_logUInc h hsm hs0 hX, Real.log_exp]

/-! ### The polynomial about a point -/

section Poly

variable {psiF p0 g u : ℝ → ℝ} {r : ℝ}

/-- A fossil at the age `s` on `Ψ` expanded about `u(s) + δ`. -/
theorem comp_agesStepOf (s : ℝ) (P : ℝ[X]) {c δ : ℝ} (hc : c = u s + δ) :
    (agesStepOf psiF p0 g u r 0 s P).comp (X + C c)
      = (C (δ * (psiF s + saTipOf psiF p0 g r 0 s * δ))
          + C (psiF s + 2 * (saTipOf psiF p0 g r 0 s * δ)) * X
          + C (saTipOf psiF p0 g r 0 s) * X ^ 2) * derivative (P.comp (X + C c)) := by
  have hD : derivative (P.comp (X + C c)) = (derivative P).comp (X + C c) := by
    simp [derivative_comp]
  rw [hD, hc]
  unfold agesStepOf
  simp only [mul_comp, add_comp, sub_comp, C_comp, X_comp, map_add, map_mul, map_ofNat, sub_zero,
    mul_one]
  ring

/-- A fossil raises the degree of `Ψ` by at most one. -/
theorem natDegree_agesStepOf_le (s : ℝ) (P : ℝ[X]) :
    (agesStepOf psiF p0 g u r 0 s P).natDegree ≤ P.natDegree + 1 := by
  unfold agesStepOf
  by_cases h0 : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h0]; simp
  · have h1 : (X - C (u s)).natDegree ≤ 1 := (natDegree_X_sub_C _).le
    have h2 : (C (psiF s * (1 - 0)) + C (saTipOf psiF p0 g r 0 s) * (X - C (u s))).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans h1))
    have h3 := natDegree_derivative_le P
    refine (natDegree_mul_le.trans
      (add_le_add (natDegree_mul_le.trans (add_le_add h1 h2)) h3)).trans ?_
    omega

/-- The degree of `Ψ` is at most the number of samples. -/
theorem natDegree_agesPolyOf_le (m : ℕ) (L : List ℝ) :
    (agesPolyOf psiF p0 g u r 0 m L).natDegree ≤ m + L.length := by
  induction L using List.reverseRecOn with
  | nil =>
    unfold agesPolyOf
    rw [List.foldl_nil, List.length_nil, add_zero]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le m)
  | append_singleton L s ih =>
    rw [agesPolyOf_append, List.length_append, List.length_singleton]
    exact (natDegree_agesStepOf_le s _).trans (by omega)

end Poly

/-- The polynomial of the ages with the functions by epoch. -/
noncomputable abbrev regPoly (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ) (m : ℕ)
    (L : List ℝ) : ℝ[X] :=
  agesPolyOf (epochPsi psi c) (epochRegP0 lam mu psi c rho) (epochRegG lam mu psi c rho)
    (epochRegU lam mu psi c rho) rho 0 m L

/-- The ages `L` of the fossils are positive, below `X`, and in epochs with a positive sampling
rate. -/
def FossilsBelow (psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (X : Option ℝ) (L : List ℝ) : Prop :=
  ∀ s ∈ L, 0 < s ∧ Below s X ∧ 0 < epochPsi psi c s

/-- The state after the fossil ages `L`. -/
theorem logCoefs_epochFoldl (h : EpochRatesNonneg lam mu psi c rho) (hsm : EpochSampled psi rho)
    {X : Option ℝ} {N : ℕ} (hN : 3 ≤ N) : ∀ L : List ℝ, FossilsBelow psi c X L →
      ∀ (P : ℝ[X]) (l : List ℝ),
      LogCoefs (P.comp (Polynomial.X + C (uEnd lam mu psi c rho X))).coeff (L.length + N) l →
      LogCoefs ((L.foldl (fun P s => agesStepOf (epochPsi psi c) (epochRegP0 lam mu psi c rho)
          (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho) rho 0 s P) P).comp
            (Polynomial.X + C (uEnd lam mu psi c rho X))).coeff N
        (L.foldl (epochStableStep (tablesOf lam mu psi c rho) rho X) (l, L.length + N)).1
  | [], _, _, _, hl => by simpa using hl
  | s :: L, hL, P, l, hl => by
    obtain ⟨hs, hX, hp⟩ := hL s List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons]
    have hδ := sub_pos.2 (epochRegU_lt_uEnd h hsm hs.le hX)
    set δ := uEnd lam mu psi c rho X - epochRegU lam mu psi c rho s with hδdef
    have hc : uEnd lam mu psi c rho X = epochRegU lam mu psi c rho s + δ := by rw [hδdef]; ring
    have hw := epochRegSaTip_nonneg h le_rfl zero_le_one hs.le
    have hp0 := (epochRegP0_mem_Icc h hs.le).1
    have hg := epochRegG_pos h hs.le
    have hlog := logUInc_eq h hsm hs.le hX
    have hcomp := comp_agesStepOf (psiF := epochPsi psi c) (p0 := epochRegP0 lam mu psi c rho)
      (g := epochRegG lam mu psi c rho) (r := rho) s P hc
    have hstep : epochStableStep (tablesOf lam mu psi c rho) rho X (l, (s :: L).length + N) s
        = ((epochStableStep (tablesOf lam mu psi c rho) rho X (l, (s :: L).length + N) s).1,
          L.length + N) := by
      refine Prod.ext rfl ?_
      show (s :: L).length + N - 1 = _
      rw [List.length_cons]; omega
    rw [hstep]
    refine logCoefs_epochFoldl h hsm hN L (fun x hx => hL x (List.mem_cons_of_mem _ hx)) _ _ ?_
    have hW : (s :: L).length + N - 1 = L.length + N := by rw [List.length_cons]; omega
    have hW4 : 4 ≤ (s :: L).length + N := by rw [List.length_cons]; omega
    have hpsi := epochSampPsi_eq (rho := rho) h s
    have hmis := epochMissed_eq h hs.le
    rw [← hW]
    unfold epochStableStep
    simp only [hpsi, hmis, hlog, ← hδdef, expLog_log, expLog_exp, expLog_ofNat_two]
    by_cases h0 : epochRegP0 lam mu psi c rho s = 0
    · have hw0 : saTipOf (epochPsi psi c) (epochRegP0 lam mu psi c rho)
          (epochRegG lam mu psi c rho) rho 0 s = 0 := by
        unfold saTipOf
        rw [ite_eq_right hs.ne', h0]; simp
      rw [ite_eq_left (show ExpLog.ble (epochRegP0 lam mu psi c rho s) 0 = true by
        simp [ExpLog.ble, h0]), ← Real.log_mul hδ.ne' hp.ne']
      refine hl.step0 hW4 (mul_pos hδ hp) hp fun j => ?_
      rw [hcomp, coeff_quad_mul_derivative, hw0]
      ring
    · have hp0' : 0 < epochRegP0 lam mu psi c rho s := lt_of_le_of_ne hp0 (Ne.symm h0)
      have hwpos : 0 < saTipOf (epochPsi psi c) (epochRegP0 lam mu psi c rho)
          (epochRegG lam mu psi c rho) rho 0 s :=
        saTipOf_pos hs.le (fun e => absurd e hs.ne') fun _ => ⟨hp, by simpa using hp0', hg⟩
      rw [ite_eq_right (show ¬ExpLog.ble (epochRegP0 lam mu psi c rho s) 0 = true by
        simpa [ExpLog.ble] using hp0'), logEpochTip_eq h hs.le hwpos, Real.exp_add,
        Real.exp_log hwpos, Real.exp_log hδ, ← Real.log_mul hδ.ne' (by positivity)]
      refine hl.step hW4 (by positivity) (by positivity) hwpos fun j => ?_
      rw [hcomp, coeff_quad_mul_derivative]

/-- **The program's list holds the logs of the coefficients of `Ψ` about `u(X)`**, of order below
`N`. -/
theorem logCoefs_epochStableCoefs (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho)
    {X : Option ℝ} (hX : Below 0 X) {m : ℕ} (hm : 1 ≤ m) {L : List ℝ} (hL : FossilsBelow psi c X L)
    {N : ℕ} (hN : 3 ≤ N) :
    LogCoefs ((regPoly lam mu psi c rho m L).comp
        (Polynomial.X + C (uEnd lam mu psi c rho X))).coeff N
      (epochStableCoefs (tablesOf lam mu psi c rho) rho X m L N) := by
  have hsm : EpochSampled psi rho := Or.inl hrho
  have hc := epochRegU_lt_uEnd h hsm le_rfl hX
  have he := exp_logUInc h hsm le_rfl hX
  rw [epochRegU_zero h] at hc
  rw [epochRegU_zero h, sub_zero] at he
  refine logCoefs_epochFoldl h hsm hN L hL _ _ ?_
  have hinit : (C (((m - 1)! : ℝ) * (4 * rho) ^ m) * Polynomial.X ^ m : ℝ[X]).comp
      (Polynomial.X + C (uEnd lam mu psi c rho X))
      = C ((m - 1)! * (4 * rho) ^ m) * (Polynomial.X + C (uEnd lam mu psi c rho X)) ^ m := by
    rw [mul_comp, C_comp, X_pow_comp]
  rw [hinit, expLog_exp, he]
  exact logCoefs_stableInit hrho hc hm (by omega)

/-- **`logEpochPsiAt` computes `Ψ^{(e)}(u(X))`**, `e ≤ 2`, for an order the program's list has. -/
theorem exp_logEpochPsiAt_of_lt (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho)
    {X : Option ℝ} (hX : Below 0 X) {m : ℕ} (hm : 1 ≤ m) {L : List ℝ} (hL : FossilsBelow psi c X L)
    {e : ℕ} (he : e < (epochStableCoefs (tablesOf lam mu psi c rho) rho X m L 3).length) :
    Real.exp (logEpochPsiAt (tablesOf lam mu psi c rho) rho X m L e)
      = (derivative^[e] (regPoly lam mu psi c rho m L)).eval (uEnd lam mu psi c rho X) := by
  have hfin := logCoefs_epochStableCoefs h hrho hX hm hL le_rfl
  have hf : (0 : ℝ) < (e ! : ℝ) := by positivity
  rw [logEpochPsiAt, Real.exp_add, hfin.exp_getD e he, logFact_eq, Real.exp_log hf,
    ← taylor_apply, taylor_coeff, ← factorial_smul_hasseDeriv]
  simp

/-- **`logEpochPsiAt` computes `Ψ(u(X))` and `Ψ'(u(X))`.** -/
theorem exp_logEpochPsiAt (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho)
    {X : Option ℝ} (hX : Below 0 X) {m : ℕ} (hm : 1 ≤ m) {L : List ℝ} (hL : FossilsBelow psi c X L)
    {e : ℕ} (he : e < 2) :
    Real.exp (logEpochPsiAt (tablesOf lam mu psi c rho) rho X m L e)
      = (derivative^[e] (regPoly lam mu psi c rho m L)).eval (uEnd lam mu psi c rho X) :=
  exp_logEpochPsiAt_of_lt h hrho hX hm hL
    (he.trans_le (logCoefs_epochStableCoefs h hrho hX hm hL le_rfl).two_le)

/-- The steps of the program keep three orders. -/
theorem three_le_length_foldl (E : EpochTables ℝ) (X : Option ℝ) : ∀ (L l : List ℝ),
    3 ≤ l.length → 3 ≤ (L.foldl (epochStableStep E rho X) (l, L.length + 3)).1.length
  | [], _, hl => hl
  | s :: L, l, hl => by
    rw [List.foldl_cons]
    have hstep : epochStableStep E rho X (l, (s :: L).length + 3) s
        = ((epochStableStep E rho X (l, (s :: L).length + 3) s).1, L.length + 3) := by
      refine Prod.ext rfl ?_
      show (s :: L).length + 3 - 1 = _
      rw [List.length_cons]; omega
    rw [hstep]
    refine three_le_length_foldl E X L _ ?_
    have hc : (s :: L).length = L.length + 1 := rfl
    unfold epochStableStep
    dsimp only
    split_ifs
    · simp only [stableStepL0, List.length_map, List.length_range]; omega
    · simp only [stableStepL, List.length_map, List.length_range]; omega

/-- **`logEpochPsiAt` computes `Ψ''(u(X))`**, with two samples at the present or where the value is
positive. -/
theorem exp_logEpochPsiAt_two (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho)
    {X : Option ℝ} (hX : Below 0 X) {m : ℕ} (hm : 1 ≤ m) {L : List ℝ} (hL : FossilsBelow psi c X L)
    (hc : 2 ≤ m ∨ 0 < (derivative^[2] (regPoly lam mu psi c rho m L)).eval
      (uEnd lam mu psi c rho X)) :
    Real.exp (logEpochPsiAt (tablesOf lam mu psi c rho) rho X m L 2)
      = (derivative^[2] (regPoly lam mu psi c rho m L)).eval (uEnd lam mu psi c rho X) := by
  refine exp_logEpochPsiAt_of_lt h hrho hX hm hL ?_
  rcases hc with hm2 | hpos
  · exact three_le_length_foldl _ X L _ (by simp [stableInit]; omega)
  · have hfin := logCoefs_epochStableCoefs h hrho hX hm hL le_rfl
    refine not_le.1 fun hle => ?_
    have h0 := hfin.eq_zero 2 hle (by norm_num)
    rw [← taylor_apply, taylor_coeff] at h0
    rw [← factorial_smul_hasseDeriv] at hpos
    simp [h0] at hpos

/-- **`logEpochPsiInc` computes `Ψ(u(B)) - Ψ(u(A))`** for an age `A` above the fossils and `B` above
`A`, an age or `∞`. -/
theorem exp_logEpochPsiInc (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho) {A : ℝ}
    (hA : 0 < A) {B : Option ℝ} (hAB : Below A B) {m : ℕ} (hm : 1 ≤ m) {L : List ℝ}
    (hL : FossilsBelow psi c (some A) L) :
    Real.exp (logEpochPsiInc (tablesOf lam mu psi c rho) rho A B m L)
      = (regPoly lam mu psi c rho m L).eval (uEnd lam mu psi c rho B)
        - (regPoly lam mu psi c rho m L).eval (epochRegU lam mu psi c rho A) := by
  have hsm : EpochSampled psi rho := Or.inl hrho
  have hfin := logCoefs_epochStableCoefs (X := some A) h hrho hA hm hL
    (by omega : 3 ≤ m + L.length + 3)
  have hh := epochRegU_lt_uEnd h hsm hA.le hAB
  have hlog := logUInc_eq h hsm hA.le hAB
  unfold logEpochPsiInc
  set l := epochStableCoefs (tablesOf lam mu psi c rho) rho (some A) m L (m + L.length + 3) with hl
  set P := regPoly lam mu psi c rho m L with hP
  have huA : uEnd lam mu psi c rho (some A) = epochRegU lam mu psi c rho A := rfl
  rw [huA] at hfin
  set a := epochRegU lam mu psi c rho A
  set b := uEnd lam mu psi c rho B
  set Q := P.comp (Polynomial.X + C a) with hQ
  have hdeg : Q.natDegree ≤ m + L.length := by
    rw [hQ, natDegree_comp, natDegree_X_add_C, mul_one]
    exact natDegree_agesPolyOf_le m L
  have hlen := hfin.two_le
  have hz : ∀ j, l.length ≤ j → Q.coeff j = 0 := fun j hj => by
    rcases Nat.lt_or_ge j (m + L.length + 3) with h1 | h1
    · exact hfin.eq_zero j hj h1
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hdeg' : Q.natDegree < l.length - 1 + 1 :=
    Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun j hj => hz j (by omega))
  have hb : P.eval b = Q.eval (b - a) := by rw [hQ]; simp
  have ha : P.eval a = Q.coeff 0 := by rw [coeff_zero_eq_eval_zero, hQ]; simp
  have hpos : 0 < b - a := sub_pos.2 hh
  rw [hb, ha, eval_eq_sum_range' hdeg', Finset.sum_range_succ', pow_zero, mul_one,
    add_sub_cancel_right]
  simp only [List.size_toArray]
  rw [exp_logSumExp (by simp; omega), List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i + 1 < l.length := by have := Finset.mem_range.1 hi; omega
  have hget : l.toArray.getD (i + 1) 0 = l.getD (i + 1) 0 := by
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]
  rw [Function.comp_apply, hget, Real.exp_add, hfin.exp_getD _ hi', expLog_ofNat, hlog,
    Real.exp_nat_mul, Real.exp_log hpos]

/-! ### The sum over the epochs -/

/-- The term of the epoch `j`, which ends at `B`, above the oldest age `a`. -/
theorem exp_logEpochPiece (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho) {m : ℕ}
    (hm : 1 ≤ m) {L : List ℝ} (hL : FossilsBelow psi c none L) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ s ∈ L, s ≤ a)
    (hroot : (regPoly lam mu psi c rho m L).eval (epochRegU lam mu psi c rho a) = 0)
    (j : Fin (k + 1)) {B : Option ℝ} (haB : Below a B) (hjB : Below (epochStart c j) B) :
    Real.exp (logEpochPiece (tablesOf lam mu psi c rho) rho m L a (bdRowOf lam mu psi c rho j) B)
      = ((regPoly lam mu psi c rho m L).eval (uEnd lam mu psi c rho B)
        - (regPoly lam mu psi c rho m L).eval
          (epochRegU lam mu psi c rho (max a (epochStart c j)))) / lam j := by
  have hl : Real.exp (Real.log (lam j)) = lam j := Real.exp_log (h.lam_pos j)
  unfold logEpochPiece
  rw [Real.exp_sub, expLog_log]
  change _ / Real.exp (Real.log (lam j)) = _
  rw [hl]
  congr 1
  change Real.exp (if decide (epochStart c j ≤ a) = true then _ else _) = _
  by_cases hc : epochStart c j ≤ a
  · rw [ite_eq_left (decide_eq_true hc), max_eq_left hc, hroot, sub_zero]
    exact exp_logEpochPsiAt h hrho (haB.of_le ha0) hm
      (fun s hs => ⟨(hL s hs).1, haB.of_le (ha s hs), (hL s hs).2.2⟩) two_pos
  · rw [ite_eq_right (by simpa using hc), max_eq_right (not_le.1 hc).le]
    exact exp_logEpochPsiInc h hrho (ha0.trans_lt (not_le.1 hc)) hjB hm
      fun s hs => ⟨(hL s hs).1, (ha s hs).trans_lt (not_le.1 hc), (hL s hs).2.2⟩

theorem logEpochPieces_ne_nil (E : EpochTables ℝ) (m : ℕ) (L : List ℝ) (a : ℝ) :
    ∀ (rs : List (BDRow ℝ)) (r : BDRow ℝ), logEpochPieces E rho m L a r rs ≠ []
  | [], r => by simp [logEpochPieces]
  | r' :: rs, r => by
    unfold logEpochPieces
    split_ifs
    · exact logEpochPieces_ne_nil E m L a rs r'
    · simp

/-- The program's terms from the epoch `j` backwards. -/
theorem sum_exp_logEpochPieces (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho) {m : ℕ}
    (hm : 1 ≤ m) {L : List ℝ} (hL : FossilsBelow psi c none L) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ s ∈ L, s ≤ a)
    (hroot : (regPoly lam mu psi c rho m L).eval (epochRegU lam mu psi c rho a) = 0) :
    ∀ (n j : ℕ) (hj : j + n = k),
    ((logEpochPieces (tablesOf lam mu psi c rho) rho m L a (bdRowOf lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn (bdRowOf lam mu psi c rho)).drop (j + 1))).map Real.exp).sum
      = ∑ i ∈ Finset.Ico j k, pieceTerm lam c (epochRegU lam mu psi c rho)
          (regPoly lam mu psi c rho m L) a i
        + ((regPoly lam mu psi c rho m L).eval (epochRegUInf lam mu psi c rho)
          - (regPoly lam mu psi c rho m L).eval
            (epochRegU lam mu psi c rho (max a (epochStart c (Fin.last k))))) / lam (Fin.last k)
  | 0, j, hj => by
    have e : (⟨j, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simpa using hj)
    rw [drop_ofFn_nil (by omega), e, Finset.Ico_eq_empty (by omega), Finset.sum_empty, zero_add]
    unfold logEpochPieces
    rw [List.map_cons, List.map_nil, List.sum_singleton]
    exact exp_logEpochPiece h hrho hm hL ha0 ha hroot (Fin.last k) (B := none) trivial trivial
  | n + 1, j, hj => by
    have hk' : j < k := by omega
    have ih := sum_exp_logEpochPieces h hrho hm hL ha0 ha hroot n (j + 1) (by omega)
    have hlt := epochStart_castSucc_lt h.strictMono h.time_pos ⟨j, hk'⟩
    rw [drop_ofFn_cons (by omega : j + 1 < k + 1), Finset.sum_eq_sum_Ico_succ_bot hk',
      add_assoc (pieceTerm lam c _ _ a j), ← ih, pieceTerm, dite_eq_left hk', logEpochPieces]
    change (List.map Real.exp (if decide (c ⟨j, hk'⟩ ≤ a) = true then _ else _)).sum = _
    by_cases hc : c ⟨j, hk'⟩ ≤ a
    · rw [ite_eq_left (decide_eq_true hc), max_eq_left hc, max_eq_left (hlt.le.trans hc), sub_self,
        zero_div, zero_add]
    · rw [ite_eq_right (by simpa using hc), List.map_cons, List.sum_cons,
        max_eq_right (not_le.1 hc).le]
      congr 1
      exact exp_logEpochPiece h hrho hm hL ha0 ha hroot ⟨j, by omega⟩ (B := some (c ⟨j, hk'⟩))
        (not_le.1 hc) hlt

/-- **`logEpochSumS` is the log of the sum over the epochs**, `∫_{T > a} g(T) Ψ'(u(T)) dT` for the
oldest age `a`. -/
theorem exp_logEpochSumS (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho) {m : ℕ}
    (hm : 1 ≤ m) {L : List ℝ} (hL : FossilsBelow psi c none L) (ha0 : 0 ≤ L.getLastD 0)
    (ha : ∀ s ∈ L, s ≤ L.getLastD 0) :
    Real.exp (logEpochSumS (tablesOf lam mu psi c rho) rho m L)
      = epochRegAgesSum lam mu psi c rho (L.getLastD 0) (regPoly lam mu psi c rho m L) := by
  have hroot : (regPoly lam mu psi c rho m L).eval
      (epochRegU lam mu psi c rho (L.getLastD 0)) = 0 :=
    agesPolyOf_eval_last (epochRegU_zero h) hm L
  have hbd : (tablesOf lam mu psi c rho).bd = bdRowOf lam mu psi c rho ⟨0, by omega⟩
      :: (List.ofFn (bdRowOf lam mu psi c rho)).drop (0 + 1) :=
    (epochBDRows_ofFn h).trans (bd_cons lam mu psi c rho)
  unfold logEpochSumS
  rw [hbd]
  dsimp only
  rw [exp_logSumExp (logEpochPieces_ne_nil _ _ _ _ _ _),
    sum_exp_logEpochPieces h hrho hm hL ha0 ha hroot k 0 (by omega), ← Finset.range_eq_Ico,
    Finset.sum_range, epochRegAgesSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pieceTerm, dite_eq_left i.2]

/-! ### The normalisers, sampling rates `≥ 0` -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The fossil ages of taxa with a positive sampling rate at the age of each fossil. -/
theorem fossilsBelow_fossilAges {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hp : ∀ i, 0 < d i → 0 < epochPsi psi c (d i)) {X : Option ℝ} (hX : ∀ i, Below (d i) X) :
    FossilsBelow psi c X (fossilAges d) := fun s hs => by
  obtain ⟨i, rfl, hi⟩ := exists_of_mem_fossilAges hs
  have h0 := lt_of_le_of_ne (hd0 i) (Ne.symm hi)
  exact ⟨h0, hX i, hp i h0⟩

private theorem exp_sub_nat_mul_log_two (x : ℝ) (n : ℕ) :
    Real.exp (x - (ExpLog.ofNat n : ℝ) * ExpLog.log (ExpLog.ofNat 2)) = Real.exp x / 2 ^ n := by
  rw [expLog_ofNat_two, expLog_log, expLog_ofNat, Real.exp_sub, Real.exp_nat_mul,
    Real.exp_log two_pos]

/-- **The stable normaliser given the origin is the mass of the law**, the sampling rates `0` or
more and positive at the age of each fossil: for a tree whose leaf ages are the ages `d` of the
taxa, `exp (logEpochFBDOriginNormS … T t)` is `epochRegSaMeasure … T d univ`. -/
theorem epochRegFbdOriginNormS_eq (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho) {T : ℝ}
    {t : HTree ℝ ι} {d : ι → ℝ} (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d)
    (hd0 : ∀ i, 0 ≤ d i) (hp : ∀ i, 0 < d i → 0 < epochPsi psi c (d i)) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDOriginNormS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho T t))
      = epochRegSaMeasure lam mu psi c rho 0 T d Set.univ := by
  have hT : 0 < T := (hd0 (Classical.arbitrary ι)).trans_lt (hdT _)
  have hg := epochRegG_pos h hT.le
  rw [epochRegSaMeasure_univ_eq_rec h le_rfl zero_le_one hd0 hdT hinj hm]
  congr 1
  unfold logEpochFBDOriginNormS originAgesRecOf
  simp only
  rw [exp_sub_nat_mul_log_two, Real.exp_add, logBDG_eq h hT.le, Real.exp_log hg, extantCount_eq ht,
    fossilAgesL_eq ht, leafCount_eq_card_of_ages ht,
    exp_logEpochPsiAt h hrho (X := some T) hT hm
      (fossilsBelow_fossilAges hd0 hp fun i => hdT i) one_lt_two]
  rfl

/-- **The stable normaliser given the root age is the mass of the law**, the sampling rates `0` or
more and positive at the age of each fossil; for two or more taxa, two of them at the present or all
of them able to be tips. -/
theorem epochRegFbdRootNormS_eq (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho)
    (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hp : ∀ i, 0 < d i → 0 < epochPsi psi c (d i)) (hdR : ∀ i, d i < height t)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d)
    (hc : 2 ≤ extantNum d ∨ EpochTaxaSampled mu psi c rho 0 d) :
    ENNReal.ofReal (Real.exp (logEpochFBDRootNormS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho t))
      = epochRegSaRootMeasure lam mu psi c rho 0 d (height t) Set.univ := by
  have hR : 0 < height t := (hd0 (Classical.arbitrary ι)).trans_lt (hdR _)
  have hrec := epochRegSaRootMeasure_univ_eq_rec h le_rfl zero_le_one hn hd0 hdR hinj hm
  have hc' : 2 ≤ extantNum d ∨ 0 < (derivative^[2] (regPoly lam mu psi c rho (extantNum d)
      (fossilAges d))).eval (uEnd lam mu psi c rho (some (height t))) := by
    refine hc.imp_right fun hd => ?_
    have hpos := pos_iff_ne_zero.2
      (saRootMeasureOf_univ_ne_zero h.saRateFns hd0 hdR (hd.tip_pos h le_rfl))
    change 0 < epochRegSaRootMeasure lam mu psi c rho 0 d (height t) Set.univ at hpos
    rw [hrec, ENNReal.ofReal_pos, rootAgesRecOf] at hpos
    exact (div_pos_iff_of_pos_right (by positivity)).1 hpos
  rw [hrec]
  congr 1
  unfold logEpochFBDRootNormS rootAgesRecOf
  simp only
  rw [exp_sub_nat_mul_log_two, extantCount_eq ht, fossilAgesL_eq ht, leafCount_eq_card_of_ages ht,
    exp_logEpochPsiAt_two h hrho (X := some (height t)) hR hm
      (fossilsBelow_fossilAges hd0 hp fun i => hdR i) hc']
  rfl

/-- **The stable normaliser with the origin integrated out is the mass of the law**, the sampling
rates `0` or more and positive at the age of each fossil. -/
theorem epochRegFbdAgesNormS_eq (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho)
    {t : HTree ℝ ι} {d : ι → ℝ} (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d)
    (hd0 : ∀ i, 0 ≤ d i) (hp : ∀ i, 0 < d i → 0 < epochPsi psi c (d i))
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDAgesNormS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho t))
      = epochRegFbdAgesNorm lam mu psi c rho 0 d := by
  rw [epochRegFbdAgesNorm_eq_rec h (Or.inl hrho) le_rfl zero_le_one hd0 hinj hm]
  congr 1
  unfold logEpochFBDAgesNormS epochRegFbdAgesRec
  rw [exp_sub_nat_mul_log_two, extantCount_eq ht, fossilAgesL_eq ht, leafCount_eq_card_of_ages ht,
    exp_logEpochSumS h hrho hm (fossilsBelow_fossilAges hd0 hp fun _ => trivial)
      (getLastD_nonneg _ (fossilAges_nonneg hd0)) fun s hs => by
        obtain ⟨i, rfl, -⟩ := exists_of_mem_fossilAges hs
        exact le_getLastD_fossilAges hd0 i]

/-! ### The normalisers, positive rates -/

/-- With positive rates every taxon can be a tip. -/
theorem epochTaxaSampled_of_pos (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {d : ι → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) : EpochTaxaSampled mu psi c rho 0 d :=
  ⟨hd0, fun _ _ => hrho, fun _ _ => h.psi_pos _, Or.inr (Or.inr (Or.inr h.mu_pos))⟩

theorem epochRegSaMeasure_eq (h : EpochRates lam mu psi c rho) (T : ℝ) (d : ι → ℝ) :
    epochRegSaMeasure lam mu psi c rho 0 T d = epochSaMeasure lam mu psi c rho 0 T d := by
  rw [epochRegSaMeasure, epochRegP0_eq_epochP0 h, epochRegG_eq_epochG h]; rfl

theorem epochRegSaRootMeasure_eq (h : EpochRates lam mu psi c rho) (d : ι → ℝ) (R : ℝ) :
    epochRegSaRootMeasure lam mu psi c rho 0 d R = epochSaRootMeasure lam mu psi c rho 0 d R := by
  rw [epochRegSaRootMeasure, epochRegP0_eq_epochP0 h, epochRegG_eq_epochG h]; rfl

theorem epochRegFbdAgesNorm_eq (h : EpochRates lam mu psi c rho) (d : ι → ℝ) :
    epochRegFbdAgesNorm lam mu psi c rho 0 d = epochFbdAgesNorm lam mu psi c rho 0 d := by
  rw [epochRegFbdAgesNorm, epochRegP0_eq_epochP0 h, epochRegG_eq_epochG h]; rfl

/-- **The stable normaliser given the origin is the library's** (`epochFbdOriginNorm_eq`, the same
hypotheses). -/
theorem epochFbdOriginNormS_eq (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {T : ℝ}
    {t : HTree ℝ ι} {d : ι → ℝ} (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d)
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDOriginNormS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho T t))
      = epochSaMeasure lam mu psi c rho 0 T d Set.univ := by
  rw [← epochRegSaMeasure_eq h]
  exact epochRegFbdOriginNormS_eq h.toNonneg hrho ht hd0 (fun _ _ => h.psi_pos _) hdT hinj hm

/-- **The stable normaliser given the root age is the library's** (`epochFbdRootNorm_eq`, the same
hypotheses). -/
theorem epochFbdRootNormS_eq (h : EpochRates lam mu psi c rho) (hrho : 0 < rho)
    (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < height t) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDRootNormS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho t))
      = epochSaRootMeasure lam mu psi c rho 0 d (height t) Set.univ := by
  rw [← epochRegSaRootMeasure_eq h]
  exact epochRegFbdRootNormS_eq h.toNonneg hrho hn ht hd0 (fun _ _ => h.psi_pos _) hdR hinj hm
    (Or.inr (epochTaxaSampled_of_pos h hrho hd0))

/-- **The stable normaliser with the origin integrated out is the library's**
(`epochFbdAgesNorm_eq`, the same hypotheses). -/
theorem epochFbdAgesNormS_eq (h : EpochRates lam mu psi c rho) (hrho : 0 < rho)
    {t : HTree ℝ ι} {d : ι → ℝ} (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d)
    (hd0 : ∀ i, 0 ≤ d i) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDAgesNormS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho t))
      = epochFbdAgesNorm lam mu psi c rho 0 d := by
  rw [← epochRegFbdAgesNorm_eq h]
  exact epochRegFbdAgesNormS_eq h.toNonneg hrho ht hd0 (fun _ _ => h.psi_pos _) hinj hm

/-! ### The programs kept by coefficients -/

/-- Two logs whose exponentials are the same mass are equal. -/
theorem eq_of_ofReal_exp_eq {a b : ℝ}
    (h : ENNReal.ofReal (Real.exp a) = ENNReal.ofReal (Real.exp b)) : a = b :=
  Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos a).le (Real.exp_pos b).le).1 h)

/-- **The stable normaliser given the origin is that of `Exec/EpochFBD`.** -/
theorem logEpochFBDOriginNormS_eq (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {T : ℝ}
    {t : HTree ℝ ι} {d : ι → ℝ} (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d)
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) :
    logEpochFBDOriginNormS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho T t
      = logEpochFBDOriginNorm (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c)
        rho T t :=
  eq_of_ofReal_exp_eq ((epochFbdOriginNormS_eq h hrho ht hd0 hdT hinj hm).trans
    (epochFbdOriginNorm_eq h hrho ht hd0 hdT hinj hm).symm)

/-- **The stable normaliser given the root age is that of `Exec/EpochFBD`.** -/
theorem logEpochFBDRootNormS_eq (h : EpochRates lam mu psi c rho) (hrho : 0 < rho)
    (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < height t) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) :
    logEpochFBDRootNormS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho t
      = logEpochFBDRootNorm (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho t :=
  eq_of_ofReal_exp_eq ((epochFbdRootNormS_eq h hrho hn ht hd0 hdR hinj hm).trans
    (epochFbdRootNorm_eq h hrho hn ht hd0 hdR hinj hm).symm)

/-- **The stable normaliser with the origin integrated out is that of `Exec/EpochFBDAges`.** -/
theorem logEpochFBDAgesNormS_eq (h : EpochRates lam mu psi c rho) (hrho : 0 < rho)
    {t : HTree ℝ ι} {d : ι → ℝ} (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d)
    (hd0 : ∀ i, 0 ≤ d i) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    logEpochFBDAgesNormS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho t
      = logEpochFBDAgesNorm (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho t :=
  eq_of_ofReal_exp_eq ((epochFbdAgesNormS_eq h hrho ht hd0 hinj hm).trans
    (epochFbdAgesNorm_eq h hrho ht hd0 hinj hm).symm)

end HTree

end PhyloLean
