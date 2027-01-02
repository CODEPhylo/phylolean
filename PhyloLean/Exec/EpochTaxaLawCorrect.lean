import PhyloLean.Exec.EpochTaxaLaw
import PhyloLean.Exec.EpochFBDStableCorrect
import PhyloLean.BirthDeath.Forward.EpochBDTaxaLaw

/-!
# The programs for the density of the taxa with rates by epoch are correct

Over `ℝ`:

| Theorem | Statement |
|---|---|
| `logEpochSampled_eq` | `logEpochSampled` is `log (1 - p₀(t))` |
| `epochBdTaxaOrigin_eq` | **`exp (logEpochBDTaxaOrigin … T t)` is the mass of `epochBdTaxaOriginLaw` at the number of taxa of the tree** |
| `epochBdTaxaRoot_eq` | **`exp (logEpochBDTaxaRoot … t)` is the mass of `epochBdTaxaRootAgeLaw` at the number of taxa of the tree** |
| `epochFbdTaxaOrigin_eq` | `exp (logEpochFBDTaxaOrigin … T t) = 2^{n-1}/n! · Z_T(d) / (1 - p₀(T))`: **the density of `epochFbdTaxaOriginLaw` at the ages `d`** (`epochFbdTaxaOriginLaw_eq_withDensity`) |
| `epochFbdTaxaRoot_eq` | `exp (logEpochFBDTaxaRoot … t) = 2^{n-1}/n! · g(R)² · Z_R(d) / (1 - p₀(R))²`: **the density of `epochFbdTaxaRootLaw` at the ages `d`** (`epochFbdTaxaRootLaw_eq_withDensity`) |

The serial sampling rates are `0` or more, and positive at the age of each fossil. Rounding is not
covered.
-/

open MeasureTheory
open scoped Nat ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {k : ℕ} {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho : ℝ}

theorem logEpochSampled_eq (h : EpochRatesNonneg lam mu psi c rho) {t : ℝ} (ht : 0 ≤ t) :
    logEpochSampled (tablesOf lam mu psi c rho) t
      = Real.log (1 - epochRegP0 lam mu psi c rho t) := by
  unfold logEpochSampled
  rw [sampAt_samp h]
  exact congrArg Real.log
    (regSampledx_eq (h.lam_pos _) (h.psi_nonneg _) (h.regB_pos _ (h.sub_nonneg ht)).ne')

private theorem epochBDU_tables (h : EpochRatesNonneg lam mu psi c rho) (t : ℝ) :
    epochBDU (tablesOf lam mu psi c rho).bd t = epochRegU lam mu psi c rho t := epochBDU_eq h t

private theorem exp_nat_mul_log {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.exp ((n : ℝ) * Real.log x) = x ^ n := by
  rw [← Real.log_pow, Real.exp_log (pow_pos hx n)]

private theorem tables_zero : epochTables (List.ofFn lam) (List.ofFn mu)
    ((List.ofFn lam).map fun _ => (0 : ℝ)) (List.ofFn c) rho = tablesOf lam mu (fun _ => 0) c rho := by
  rw [tablesOf, List.map_ofFn]; rfl

/-- **The program for the number of taxa given the origin is the law of the number of taxa**:
`(4 ρ)ⁿ g(T) u(T)^{n-1} / (1 - p₀(T))`. -/
theorem epochBdTaxaOrigin_eq [Nonempty ι] (h : EpochRatesNonneg lam mu (fun _ => 0) c rho)
    (hrho : 0 < rho) {T : ℝ} (hT : 0 < T) {t : HTree ℝ ι} (hw : WF t)
    (ht : tipSet t = Finset.univ) :
    ENNReal.ofReal (Real.exp (logEpochBDTaxaOrigin (List.ofFn lam) (List.ofFn mu) (List.ofFn c)
        rho T t))
      = epochBdTaxaOriginLaw lam mu c rho T {Fintype.card ι - 1} := by
  have h1 := one_sub_epochRegP0_pos h hrho hT
  have hg := epochRegG_pos h hT.le
  have hu := epochRegU_pos h hT
  have h4 : 0 < 4 * rho := by positivity
  have hc : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  rw [epochBdTaxaOriginLaw_singleton h hrho hT, hc]
  congr 1
  unfold logEpochBDTaxaOrigin
  simp only [tables_zero, logEpochSampled_eq h hT.le, logBDG_eq h hT.le, epochBDU_tables h,
    leafCount_eq_card hw ht, expLog_log, expLog_ofNat, Nat.cast_ofNat]
  rw [Real.exp_sub, Real.exp_add, Real.exp_add, exp_nat_mul_log h4, exp_nat_mul_log hu,
    Real.exp_log hg, Real.exp_log h1]

/-- **The program for the number of taxa given the root age is the law of the number of taxa**:
`(n - 1) (4 ρ)ⁿ g(R)² u(R)^{n-2} / (1 - p₀(R))²`, `R` the height of the tree. -/
theorem epochBdTaxaRoot_eq (hn : 2 ≤ Fintype.card ι)
    (h : EpochRatesNonneg lam mu (fun _ => 0) c rho) (hrho : 0 < rho) {t : HTree ℝ ι}
    (hR : 0 < height t) (hw : WF t) (ht : tipSet t = Finset.univ) :
    ENNReal.ofReal (Real.exp (logEpochBDTaxaRoot (List.ofFn lam) (List.ofFn mu) (List.ofFn c)
        rho t))
      = epochBdTaxaRootAgeLaw lam mu c rho (height t) {Fintype.card ι - 2} := by
  have h1 := one_sub_epochRegP0_pos h hrho hR
  have hg := epochRegG_pos h hR.le
  have hu := epochRegU_pos h hR
  have h4 : 0 < 4 * rho := by positivity
  have hc : Fintype.card ι - 2 + 2 = Fintype.card ι := Nat.sub_add_cancel hn
  have hc1 : ((Fintype.card ι - 2 : ℕ) : ℝ) + 1 = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    have : Fintype.card ι - 1 = Fintype.card ι - 2 + 1 := by omega
    rw [this]; push_cast; ring
  have hn1 : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card ι - 1)
  rw [epochBdTaxaRootAgeLaw_singleton h hrho hR, hc, hc1]
  congr 1
  unfold logEpochBDTaxaRoot
  simp only [tables_zero, logEpochSampled_eq h hR.le, logBDG_eq h hR.le, epochBDU_tables h,
    leafCount_eq_card hw ht, expLog_log, expLog_ofNat, Nat.cast_ofNat]
  rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
    exp_nat_mul_log h4, exp_nat_mul_log hu, Real.exp_log hg, Real.exp_log h1, Real.exp_log hn1]
  ring

section Ages

variable [Nonempty ι]

/-- **The program for the taxa given the origin is the density of the law of the taxa**:
`2^{n-1}/n! · Z_T(d) / (1 - p₀(T))`. -/
theorem epochFbdTaxaOrigin_eq (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho) {T : ℝ}
    {t : HTree ℝ ι} {d : ι → ℝ} (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d)
    (hd0 : ∀ i, 0 ≤ d i) (hp : ∀ i, 0 < d i → 0 < epochPsi psi c (d i)) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDTaxaOrigin (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho T t))
      = orientConst ι * epochRegSaMeasure lam mu psi c rho 0 T d Set.univ
          / ENNReal.ofReal (1 - epochRegP0 lam mu psi c rho T) := by
  have hT : 0 < T := (hd0 (Classical.arbitrary ι)).trans_lt (hdT _)
  have h1 := one_sub_epochRegP0_pos h hrho hT
  have hfac : (0 : ℝ) < ((Fintype.card ι)! : ℝ) := by positivity
  rw [← epochRegFbdOriginNormS_eq h hrho ht hd0 hp hdT hinj hm, orientConst_eq_ofReal,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos h1]
  congr 1
  unfold logEpochFBDTaxaOrigin
  simp only [logEpochSampled_eq h hT.le, leafCount_eq_card_of_ages ht, expLog_log, expLog_ofNat,
    Nat.cast_ofNat, logFact_eq]
  rw [Real.exp_sub, Real.exp_add, Real.exp_sub, exp_nat_mul_log two_pos, Real.exp_log hfac,
    Real.exp_log h1]

/-- **The program for the taxa given the root age is the density of the law of the taxa**:
`2^{n-1}/n! · g(R)² · Z_R(d) / (1 - p₀(R))²`, `R` the height of the tree. -/
theorem epochFbdTaxaRoot_eq (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho)
    (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hp : ∀ i, 0 < d i → 0 < epochPsi psi c (d i)) (hdR : ∀ i, d i < height t)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d)
    (hc : 2 ≤ extantNum d ∨ EpochTaxaSampled mu psi c rho 0 d) :
    ENNReal.ofReal (Real.exp (logEpochFBDTaxaRoot (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho t))
      = orientConst ι * (ENNReal.ofReal (epochRegG lam mu psi c rho (height t) ^ 2) *
          epochRegSaRootMeasure lam mu psi c rho 0 d (height t) Set.univ)
          / ENNReal.ofReal ((1 - epochRegP0 lam mu psi c rho (height t)) ^ 2) := by
  have hR : 0 < height t := (hd0 (Classical.arbitrary ι)).trans_lt (hdR _)
  have h1 := one_sub_epochRegP0_pos h hrho hR
  have hg := epochRegG_pos h hR.le
  have hfac : (0 : ℝ) < ((Fintype.card ι)! : ℝ) := by positivity
  rw [← epochRegFbdRootNormS_eq h hrho hn ht hd0 hp hdR hinj hm hc, orientConst_eq_ofReal,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  unfold logEpochFBDTaxaRoot
  simp only [logEpochSampled_eq h hR.le, logBDG_eq h hR.le, leafCount_eq_card_of_ages ht,
    expLog_log, expLog_ofNat, Nat.cast_ofNat, logFact_eq]
  rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_sub,
    exp_nat_mul_log two_pos, Real.exp_log hfac, Real.exp_log h1, Real.exp_log hg]
  ring

end Ages

end HTree

end PhyloLean
