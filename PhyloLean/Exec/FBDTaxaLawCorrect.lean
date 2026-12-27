import PhyloLean.Exec.FBDStableCorrect
import PhyloLean.Exec.FBDTaxaLaw
import PhyloLean.BirthDeath.Forward.FBDTaxaRoot

/-!
# The programs for the density of the taxa are the densities of the laws of the taxa

Over `ℝ`, for a tree whose leaf ages are the ages `d` of the taxa:

| Theorem | Statement |
|---|---|
| `bdsP0_nonneg` | `0 ≤ p₀(T)` |
| `fbdTaxaOrigin_eq` | `exp (logFBDTaxaOrigin λ μ ψ ρ T t) = 2^{n-1}/n! · Z_T(d) / (1 - p₀(T))`: the density of `fbdTaxaOriginLaw` at the ages `d` (`lintegral_fbdTaxaOriginPart`, `fbdTaxaOriginMeasure_univ_eq`) |
| `fbdTaxaRoot_eq` | `exp (logFBDTaxaRoot λ μ ψ ρ t) = 2^{n-1}/n! · g(R)² · Z_R(d) / (1 - p₀(R))²`: the density of `fbdTaxaRootLaw` at the ages `d` (`lintegral_fbdTaxaRootPart`, `fbdTaxaRootMeasure_univ_eq`) |

Rounding is not covered.
-/

open MeasureTheory
open scoped Nat ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho : ℝ}

/-- `p₀(T) ≥ 0`. -/
theorem bdsP0_nonneg (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 ≤ rho)
    (hrho1 : rho ≤ 1) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ bdsP0 lam mu psi rho T := by
  have hp := bdsrParams_zero hl hmu hpsi hrho hrho1
  rw [← bdsrExt_eq_bdsP0 hp hl hpsi hT]
  exact ENNReal.toReal_nonneg

namespace HTree

variable {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι]

/-- **The program for the taxa given the origin is the density of the law of the taxa**:
`2^{n-1}/n! · Z_T(d) / (1 - p₀(T))`. -/
theorem fbdTaxaOrigin_eq (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {T : ℝ} {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i, d i < T) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logFBDTaxaOrigin lam mu psi rho T t))
      = orientConst ι * fbdOriginAgesNorm lam mu psi rho 0 T d
          / (1 - ENNReal.ofReal (bdsP0 lam mu psi rho T)) := by
  have hT : 0 < T := lt_of_le_of_lt (hd0 (Classical.arbitrary ι)) (hdT _)
  have h1p : 0 < 1 - bdsP0 lam mu psi rho T := sub_pos.2 (bdsP0_lt_one hl hpsi hrho.le hT)
  have hfac : (0 : ℝ) < ((Fintype.card ι)! : ℝ) := by positivity
  have key : Real.exp (logFBDTaxaOrigin lam mu psi rho T t)
      = (2 : ℝ) ^ (Fintype.card ι - 1) / ((Fintype.card ι)! : ℝ)
          * Real.exp (logFBDOriginNorm lam mu psi rho T t) / (1 - bdsP0 lam mu psi rho T) := by
    rw [logFBDTaxaOrigin, logFBDOriginNormS_eq hl hmu hpsi hrho hrho1 ht hd0 hdT hinj hm]
    show Real.exp (((leafCount t - 1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) - logFact (leafCount t)
      + logFBDOriginNorm lam mu psi rho T t - Real.log (1 - fbdP0 lam mu psi rho T)) = _
    rw [logFact_eq, fbdP0_eq hl hpsi, leafCount_eq_card_of_ages ht, Real.exp_sub, Real.exp_add,
      Real.exp_sub, Real.exp_log h1p, Real.exp_log hfac, mul_comm (_ : ℝ) (Real.log _),
      Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    push_cast
    rfl
  rw [key, ENNReal.ofReal_div_of_pos h1p, ENNReal.ofReal_mul (by positivity),
    fbdOriginNorm_eq hl hmu hpsi hrho hrho1 ht hd0 hdT hinj hm,
    ENNReal.ofReal_sub _ (bdsP0_nonneg hl hmu hpsi hrho.le hrho1 hT.le), ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos hfac, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_natCast]
  rfl

/-- **The program for the taxa given the root age is the density of the law of the taxa**:
`2^{n-1}/n! · g(R)² · Z_R(d) / (1 - p₀(R))²`, `R` the height of the tree. -/
theorem fbdTaxaRoot_eq (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < height t) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) (hc : (rho < 1 ∨ 0 < mu) ∨ 2 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logFBDTaxaRoot lam mu psi rho t))
      = orientConst ι * ENNReal.ofReal (bdsG lam mu psi rho (height t) ^ 2)
          * fbdRootAgesNorm lam mu psi rho 0 (height t) d
          / ENNReal.ofReal ((1 - bdsP0 lam mu psi rho (height t)) ^ 2) := by
  have hR : 0 < height t := lt_of_le_of_lt (hd0 (Classical.arbitrary ι)) (hdR _)
  have h1p : 0 < 1 - bdsP0 lam mu psi rho (height t) :=
    sub_pos.2 (bdsP0_lt_one hl hpsi hrho.le hR)
  have hfac : (0 : ℝ) < ((Fintype.card ι)! : ℝ) := by positivity
  have hg : 0 < bdsG lam mu psi rho (height t) :=
    bdsG_pos (bdsC1_pos (mu := mu) hl hpsi) (bdsC2_gt (mu := mu) hl hpsi hrho.le) hR.le
  have key : Real.exp (logFBDTaxaRoot lam mu psi rho t)
      = (2 : ℝ) ^ (Fintype.card ι - 1) / ((Fintype.card ι)! : ℝ)
          * bdsG lam mu psi rho (height t) ^ 2
          * Real.exp (logFBDRootNorm lam mu psi rho t)
          / (1 - bdsP0 lam mu psi rho (height t)) ^ 2 := by
    rw [logFBDTaxaRoot, logFBDRootNormS_eq hl hmu hpsi hrho hrho1 hn ht hd0 hdR hinj hm hc]
    show Real.exp (((leafCount t - 1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) - logFact (leafCount t)
      + (Real.log (fbdG lam mu psi rho (height t)) + Real.log (fbdG lam mu psi rho (height t)))
      + logFBDRootNorm lam mu psi rho t
      - (Real.log (1 - fbdP0 lam mu psi rho (height t))
        + Real.log (1 - fbdP0 lam mu psi rho (height t)))) = _
    rw [logFact_eq, fbdP0_eq hl hpsi, fbdG_eq hl hpsi, leafCount_eq_card_of_ages ht, Real.exp_sub,
      Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log h1p,
      Real.exp_log hfac, Real.exp_log hg, mul_comm (_ : ℝ) (Real.log _), Real.exp_mul,
      Real.exp_log (by norm_num), Real.rpow_natCast]
    push_cast
    ring
  rw [key, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),
    fbdRootNorm_eq hl hmu hpsi hrho hrho1 hn ht hd0 hdR hinj hm hc,
    ENNReal.ofReal_div_of_pos hfac, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_natCast]
  rfl

end HTree

end PhyloLean
