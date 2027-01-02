import PhyloLean.Exec.EpochFBD
import PhyloLean.Exec.FBDCorrect
import PhyloLean.BirthDeath.Forward.EpochAgesCPP

/-!
# The programs of `Exec/EpochFBD.lean` compute the library's functions and normalisers

Over `ℝ`, for the fossilized birth-death prior with rates constant within epochs. The programs take
the rates and the change times as lists; here the lists are those of the library's vectors,
`List.ofFn lam`, `List.ofFn mu`, `List.ofFn psi` and `List.ofFn c`. The same code runs over `Float`;
rounding is not covered.

**The table.** `epochRows` is the list over the epochs `j` of `epochRowOf j`: the start of the
epoch, its rates and the start values `epochRho j`, `epochWt j`, `epochUStart j`
(`epochRows_ofFn`, by induction from the oldest epoch). The program takes as the epoch of an age `t`
the last row that starts at or before `t`; the library takes the number of change times `≤ t`. As
the change times increase these are the same epoch (`epochAt_epochRows`), at every age `t`, and so
the program's functions are the library's as functions on `ℝ` (`epochFbdP0_eq`, …).

**The polynomial.** The program's `Ψ` is `agesPolyOf` at the functions by epoch, with `u = epochU`
(`polyOf_epochAgesPolyL`), and the normalisers are those of `epochSaMeasure_univ_eq_rec` and
`epochSaRootMeasure_univ_eq_rec`.

| Theorem | Statement |
|---|---|
| `epochRows_ofFn` | the table is the list of the library's start values |
| `epochAt_epochRows` | the row of the age `t` is that of the epoch `epoch c t` |
| `epochFbdP0_eq`, `epochFbdG_eq`, `epochFbdU_eq` | `epochP0`, `epochG`, `epochU` |
| `epochFbdLam_eq`, `epochFbdPsi_eq` | `epochLam`, `epochPsi` |
| `epochFbdTip_eq` | the factor of a tip is `saTipOf` at the functions by epoch, `r = 0` |
| `polyOf_epochAgesPolyL` | **the program's `Ψ` is the library's** |
| `epochFbdOriginNorm_eq` | `exp (logEpochFBDOriginNorm … T t)` is `epochSaMeasure … T d univ` |
| `epochFbdRootNorm_eq` | the same given the root age: `epochSaRootMeasure … d (height t) univ` |

Hypotheses: `EpochRates` (positive rates, positive increasing change times, `0 ≤ ρ ≤ 1`), and for
the normalisers `0 < ρ`, ages `≥ 0` below the origin or the root age, distinct fossil ages and a
sample at the present. As `μ > 0` in every epoch, no more is needed for the normaliser given the
root age than two taxa.

The densities at the tree are in `Exec/EpochFBDTreeCorrect`.
-/

open Polynomial MeasureTheory

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

variable {k : ℕ} {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho : ℝ}

/-! ### The table of the epochs -/

/-- The row of the epoch `j` in the library's terms. -/
noncomputable def epochRowOf (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ)
    (j : Fin (k + 1)) : EpochRow ℝ :=
  ⟨epochStart c j, lam j, mu j, psi j, epochRho lam mu psi c rho j, epochWt lam mu psi c rho j,
    epochUStart lam mu psi c rho j⟩

theorem drop_ofFn_cons {β : Type} {n j : ℕ} (hj : j < n) (f : Fin n → β) :
    (List.ofFn f).drop j = f ⟨j, hj⟩ :: (List.ofFn f).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hj)]
  simp

theorem drop_ofFn_nil {β : Type} {n j : ℕ} (hj : n ≤ j) (f : Fin n → β) :
    (List.ofFn f).drop j = [] := List.drop_eq_nil_of_le (by simpa using hj)

theorem expLog_ofNat_four : (ExpLog.ofNat 4 : ℝ) = 4 := by
  show ((4 : ℕ) : ℝ) = 4
  norm_num

theorem expLog_ofNat_two : (ExpLog.ofNat 2 : ℝ) = 2 := by
  show ((2 : ℕ) : ℝ) = 2
  norm_num

/-- The rows from the epoch `j` backwards. -/
theorem epochRowsFrom_drop (h : EpochRates lam mu psi c rho) : ∀ (n j : ℕ) (hj : j + n = k),
    epochRowsFrom (epochStart c ⟨j, by omega⟩) (epochRho lam mu psi c rho ⟨j, by omega⟩)
        (epochWt lam mu psi c rho ⟨j, by omega⟩) (epochUStart lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn lam).drop j) ((List.ofFn mu).drop j) ((List.ofFn psi).drop j)
        ((List.ofFn c).drop j)
      = (List.ofFn (epochRowOf lam mu psi c rho)).drop j
  | 0, j, hj => by
    have hk : j < k + 1 := by omega
    rw [drop_ofFn_cons hk lam, drop_ofFn_cons hk mu, drop_ofFn_cons hk psi,
      drop_ofFn_cons hk (epochRowOf lam mu psi c rho), drop_ofFn_nil (by omega) c,
      drop_ofFn_nil (by omega) (epochRowOf lam mu psi c rho)]
    rfl
  | n + 1, j, hj => by
    have hk : j < k + 1 := by omega
    have hk' : j < k := by omega
    have ih := epochRowsFrom_drop h n (j + 1) (by omega)
    rw [drop_ofFn_cons hk lam, drop_ofFn_cons hk mu, drop_ofFn_cons hk psi,
      drop_ofFn_cons hk (epochRowOf lam mu psi c rho), drop_ofFn_cons hk' c, ← ih]
    refine congrArg₂ List.cons rfl ?_
    dsimp only
    rw [fbdP0_eq (h.lam_pos _) (h.psi_pos _), fbdG_eq (h.lam_pos _) (h.psi_pos _),
      fbdU_eq (h.lam_pos _) (h.psi_pos _), expLog_ofNat_four]
    rfl

/-- **The program's table is the list of the library's start values.** -/
theorem epochRows_ofFn (h : EpochRates lam mu psi c rho) :
    epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho
      = List.ofFn (epochRowOf lam mu psi c rho) := by
  have h0 := epochRowsFrom_drop h k 0 (by omega)
  simp only [List.drop_zero] at h0
  exact h0

/-- From a row at or before the epoch of `t`, the program finds the row of the epoch of `t`. -/
theorem epochRowAt_drop (h : EpochRates lam mu psi c rho) (t : ℝ) : ∀ (n j : ℕ) (hj : j + n = k),
    j ≤ (epoch c t : ℕ) →
    epochRowAt t (epochRowOf lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn (epochRowOf lam mu psi c rho)).drop (j + 1))
      = epochRowOf lam mu psi c rho (epoch c t)
  | 0, j, hj, hle => by
    rw [drop_ofFn_nil (by omega)]
    have h2 := (epoch c t).2
    exact congrArg (epochRowOf lam mu psi c rho)
      (Fin.ext (le_antisymm hle (by simp only; omega)))
  | n + 1, j, hj, hle => by
    have hk' : j < k := by omega
    have hiff := le_iff_lt_epoch (t := t) h.strictMono ⟨j, hk'⟩
    rw [drop_ofFn_cons (by omega : j + 1 < k + 1)]
    show (if decide (c ⟨j, hk'⟩ ≤ t) = true then _ else _) = _
    by_cases hc : c ⟨j, hk'⟩ ≤ t
    · rw [ite_eq_left (decide_eq_true hc)]
      exact epochRowAt_drop h t n (j + 1) (by omega) (hiff.1 hc)
    · rw [ite_eq_right (by simpa using hc)]
      have h1 : ¬ j < (epoch c t : ℕ) := fun h' => hc (hiff.2 h')
      exact congrArg (epochRowOf lam mu psi c rho) (Fin.ext (by simp only; omega))

/-- **The program's epoch of the age `t` is the library's**: the last row that starts at or before
`t` is that of the epoch whose index is the number of change times `≤ t`. -/
theorem epochAt_epochRows (h : EpochRates lam mu psi c rho) (t : ℝ) :
    epochAt (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) t
      = epochRowOf lam mu psi c rho (epoch c t) := by
  have e : List.ofFn (epochRowOf lam mu psi c rho) = epochRowOf lam mu psi c rho ⟨0, by omega⟩
      :: (List.ofFn (epochRowOf lam mu psi c rho)).drop (0 + 1) := by
    rw [← drop_ofFn_cons, List.drop_zero]
  rw [epochRows_ofFn h, e]
  exact epochRowAt_drop h t k 0 (by omega) (Nat.zero_le _)

/-! ### The functions of the process -/

theorem epochFbdP0_eq (h : EpochRates lam mu psi c rho) (t : ℝ) :
    epochFbdP0 (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) t
      = epochP0 lam mu psi c rho t := by
  unfold epochFbdP0
  rw [epochAt_epochRows h]
  exact fbdP0_eq (h.lam_pos _) (h.psi_pos _) _

theorem epochFbdG_eq (h : EpochRates lam mu psi c rho) (t : ℝ) :
    epochFbdG (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) t
      = epochG lam mu psi c rho t := by
  unfold epochFbdG
  rw [epochAt_epochRows h]
  exact congrArg (_ * ·) (fbdG_eq (h.lam_pos _) (h.psi_pos _) _)

theorem epochFbdU_eq (h : EpochRates lam mu psi c rho) (t : ℝ) :
    epochFbdU (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) t
      = epochU lam mu psi c rho t := by
  unfold epochFbdU
  rw [epochAt_epochRows h]
  exact congrArg (_ + _ * ·) (fbdU_eq (h.lam_pos _) (h.psi_pos _) _)

theorem epochFbdLam_eq (h : EpochRates lam mu psi c rho) (t : ℝ) :
    epochFbdLam (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) t
      = epochLam lam c t := by
  unfold epochFbdLam
  rw [epochAt_epochRows h]
  rfl

theorem epochFbdPsi_eq (h : EpochRates lam mu psi c rho) (t : ℝ) :
    epochFbdPsi (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) t
      = epochPsi psi c t := by
  unfold epochFbdPsi
  rw [epochAt_epochRows h]
  rfl

/-- The factor of a tip is the library's, without removal. -/
theorem epochFbdTip_eq (h : EpochRates lam mu psi c rho) (y : ℝ) :
    epochFbdTip (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) rho y
      = saTipOf (epochPsi psi c) (epochP0 lam mu psi c rho) (epochG lam mu psi c rho) rho 0 y := by
  unfold epochFbdTip saTipOf
  by_cases h0 : y = 0
  · have hb : ExpLog.beq y (0 : ℝ) = true := by simp [ExpLog.beq, h0]
    rw [hb, ite_eq_left rfl, ite_eq_left h0, expLog_ofNat_four]
  · have hb : ExpLog.beq y (0 : ℝ) = false := by simp [ExpLog.beq, h0]
    rw [hb, ite_eq_right (by simp), ite_eq_right h0, epochFbdP0_eq h, epochFbdG_eq h,
      epochFbdPsi_eq h]
    ring

/-! ### The polynomial -/

theorem polyOf_epochAgesStepL (h : EpochRates lam mu psi c rho) (s : ℝ) (p : List ℝ) :
    polyOf (epochAgesStepL
        (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) rho s p)
      = agesStepOf (epochPsi psi c) (epochP0 lam mu psi c rho) (epochG lam mu psi c rho)
          (epochU lam mu psi c rho) rho 0 s (polyOf p) := by
  unfold epochAgesStepL agesStepOf
  rw [polyOf_polyMulLin, polyOf_polyMulLin, polyOf_polyDeriv, epochFbdU_eq h, epochFbdTip_eq h,
    epochFbdPsi_eq h]
  simp only [map_neg, map_one, map_sub, map_mul, sub_zero, mul_one]
  ring

theorem polyOf_foldl_epochAgesStepL (h : EpochRates lam mu psi c rho) : ∀ L p : List ℝ,
    polyOf (L.foldl (fun p s => epochAgesStepL
        (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) rho s p) p)
      = L.foldl (fun P s => agesStepOf (epochPsi psi c) (epochP0 lam mu psi c rho)
          (epochG lam mu psi c rho) (epochU lam mu psi c rho) rho 0 s P) (polyOf p)
  | [], _ => rfl
  | s :: L, p => by
    rw [List.foldl_cons, List.foldl_cons, polyOf_foldl_epochAgesStepL h L,
      polyOf_epochAgesStepL h]

/-- **The program's `Ψ` is the library's**: its list of coefficients is the polynomial `agesPolyOf`
at the functions by epoch, with `u = epochU`. -/
theorem polyOf_epochAgesPolyL (h : EpochRates lam mu psi c rho) (m : ℕ) (L : List ℝ) :
    polyOf (epochAgesPolyL
        (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) rho m L)
      = agesPolyOf (epochPsi psi c) (epochP0 lam mu psi c rho) (epochG lam mu psi c rho)
          (epochU lam mu psi c rho) rho 0 m L := by
  unfold epochAgesPolyL agesPolyOf
  rw [polyOf_foldl_epochAgesStepL h, polyOf_replicate_append]
  congr 1
  have e : (ExpLog.ofNat (factN (m - 1)) : ℝ) * powN (ExpLog.ofNat 4 * rho) m
      = ((m - 1).factorial : ℝ) * (4 * rho) ^ m := by
    rw [expLog_ofNat_four, powN_eq, factN_eq]
    rfl
  rw [e, polyOf, polyOf, mul_zero, add_zero]
  ring

/-! ### The normalisers -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- `Ψ` of the tree's ages is that of the ages `d` of the taxa. -/
theorem polyOf_epochTreePoly (h : EpochRates lam mu psi c rho) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) :
    polyOf (epochTreePoly
        (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) rho t)
      = agesPolyOf (epochPsi psi c) (epochP0 lam mu psi c rho) (epochG lam mu psi c rho)
          (epochU lam mu psi c rho) rho 0 (extantNum d) (fossilAges d) := by
  rw [epochTreePoly, polyOf_epochAgesPolyL h, extantCount_eq ht, fossilAgesL_eq ht]

/-- **The program's normaliser given the origin is the library's**: for a tree whose leaf ages are
the ages `d` of the taxa, `exp (logEpochFBDOriginNorm … T t)` is the mass
`epochSaMeasure … T d univ`. -/
theorem epochFbdOriginNorm_eq (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {T : ℝ}
    {t : HTree ℝ ι} {d : ι → ℝ} (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d)
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDOriginNorm (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho T t))
      = epochSaMeasure lam mu psi c rho 0 T d Set.univ := by
  have hT : 0 ≤ T := (hd0 (Classical.arbitrary ι)).trans (hdT _).le
  have hg := epochG_pos h hT
  have hrec := epochSaMeasure_univ_eq_rec h le_rfl zero_le_one hd0 hdT hinj hm
  have hpos := pos_iff_ne_zero.2
    (epochSaMeasure_univ_ne_zero h le_rfl hd0 hdT fun e => absurd e hrho.ne')
  rw [hrec, ENNReal.ofReal_pos] at hpos
  rw [hrec]
  congr 1
  unfold epochOriginAgesRec originAgesRecOf at hpos ⊢
  set E := (derivative (agesPolyOf (epochPsi psi c) (epochP0 lam mu psi c rho)
    (epochG lam mu psi c rho) (epochU lam mu psi c rho) rho 0 (extantNum d) (fossilAges d))).eval
      (epochU lam mu psi c rho T) with hE
  have hEpos : 0 < E := by
    by_contra h'
    have : epochG lam mu psi c rho T * E / 2 ^ (Fintype.card ι - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hg.le (not_lt.1 h'))
        (by positivity)
    linarith
  unfold logEpochFBDOriginNorm
  simp only
  rw [← eval_polyOf, polyOf_polyDeriv, polyOf_epochTreePoly h ht, epochFbdU_eq h, ← hE,
    epochFbdG_eq h, leafCount_eq_card_of_ages ht, expLog_ofNat_two]
  show Real.exp (Real.log _ + Real.log _ - ((Fintype.card ι - 1 : ℕ) : ℝ) * Real.log 2) = _
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hg, Real.exp_log hEpos, Real.exp_nat_mul,
    Real.exp_log two_pos]

/-- **The program's normaliser given the root age is the library's**: for a tree on two or more
taxa whose leaf ages are the ages `d`, `exp (logEpochFBDRootNorm … t)` is the mass
`epochSaRootMeasure … d R univ`, `R` the height of the tree. -/
theorem epochFbdRootNorm_eq (h : EpochRates lam mu psi c rho) (hrho : 0 < rho)
    (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < height t) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDRootNorm (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho t))
      = epochSaRootMeasure lam mu psi c rho 0 d (height t) Set.univ := by
  have hrec := epochSaRootMeasure_univ_eq_rec h le_rfl zero_le_one hn hd0 hdR hinj hm
  have hpos := pos_iff_ne_zero.2
    (epochSaRootMeasure_univ_ne_zero h le_rfl hd0 hdR fun e => absurd e hrho.ne')
  rw [hrec, ENNReal.ofReal_pos] at hpos
  rw [hrec]
  congr 1
  unfold epochRootAgesRec rootAgesRecOf at hpos ⊢
  set E := (derivative (derivative (agesPolyOf (epochPsi psi c) (epochP0 lam mu psi c rho)
    (epochG lam mu psi c rho) (epochU lam mu psi c rho) rho 0 (extantNum d) (fossilAges d)))).eval
      (epochU lam mu psi c rho (height t)) with hE
  have hEpos : 0 < E := by
    by_contra h'
    have : E / 2 ^ (Fintype.card ι - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.1 h') (by positivity)
    linarith
  unfold logEpochFBDRootNorm
  simp only
  rw [← eval_polyOf, polyOf_polyDeriv, polyOf_polyDeriv, polyOf_epochTreePoly h ht,
    epochFbdU_eq h, ← hE, leafCount_eq_card_of_ages ht, expLog_ofNat_two]
  show Real.exp (Real.log _ - ((Fintype.card ι - 1 : ℕ) : ℝ) * Real.log 2) = _
  rw [Real.exp_sub, Real.exp_log hEpos, Real.exp_nat_mul, Real.exp_log two_pos]

end HTree

end PhyloLean
