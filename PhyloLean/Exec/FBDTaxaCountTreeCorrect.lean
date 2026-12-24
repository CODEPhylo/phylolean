import PhyloLean.Exec.FBDTaxaCountCorrect
import PhyloLean.Exec.FBDTreeCorrect
import PhyloLean.BirthDeath.Forward.FBDGivenAges

/-!
# The program given the numbers of extant and fossil taxa is the density of the law

`Exec/FBDTaxaCountCorrect` proves that the program's normaliser is the library's. Here the value of
`logFBDTaxaDens` at a tree is proved to be the log of the density of `fbdGivenTaxaLaw hp E`, the
fossilized birth-death law conditioned on the taxa, `E` extant, with the fossil ages random and the
origin integrated out.

**The density.** The law is one on the sampling ages `d` and the sampled-ancestor tree `p`. Against
`δ₀ + Leb` on each age, on the ages that are `0` exactly on `E`, and then `saRef d` on the trees,
it has the density `fbdGivenTaxaDens hp E (d, p) = 2^{n-1}/n! · fbdAgesDens d p / mass`
(`lintegral_fbdGivenTaxaLaw_dens`, from `lintegral_fbdGivenTaxaPiece_ages`).

**The constant.** The mass is `Z_{k,m} / C(n, m)` (`fbdGivenTaxaPiece_univ_eq`), so the factor
before `fbdAgesDens` is `2^{n-1} / (k! m! Z_{k,m})`: `exp (logFBDTaxaNorm λ μ ψ ρ t)` is the mass
over `2^{n-1}/n!` (`fbdTaxaNorm_eq`). `fbdAgesDens` at the program's tree is the product of its
factors (`fbdAgesDens_eq`).

| Object | Meaning |
|---|---|
| `fbdGivenTaxaDens hp E` | the density of `fbdGivenTaxaLaw hp E` |

| Theorem | Statement |
|---|---|
| `lintegral_fbdGivenTaxaLaw_dens` | **`fbdGivenTaxaLaw hp E` has the density `fbdGivenTaxaDens hp E`** |
| `fbdTaxaNorm_eq` | `2^{n-1}/n! · exp (logFBDTaxaNorm λ μ ψ ρ t)` is the mass `fbdGivenTaxaPiece hp E univ` |
| `fbdTaxaDens_eq` | **`exp (logFBDTaxaDens λ μ ψ ρ t) = fbdGivenTaxaDens hp E (d, p)`**, `p` the sampled-ancestor tree the program's tree stands for |

Hypotheses of `fbdTaxaDens_eq`: `λ, μ, ψ > 0`, `0 < ρ ≤ 1`, no removal (`r = 0`), two or more taxa,
a legal tree with distinct node heights, ages `d ≥ 0` at the leaves, `0` exactly on `E`, which is
nonempty.
-/

open MeasureTheory
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

section Density

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {lam mu psi rho r : ℝ}
  (hp : BdsrParams lam mu psi rho r)

/-- **The density of the law conditioned on the taxa**, `E` extant, at the ages `q.1` and the tree
`q.2`: `2^{n-1}/n!` times that of the tree at the ages, over the mass. -/
noncomputable def fbdGivenTaxaDens (E : Finset ι) (q : (ι → ℝ) × SATree ι) : ℝ≥0∞ :=
  orientConst ι * fbdAgesDens lam mu psi rho r q.1 q.2 / fbdGivenTaxaPiece hp E Set.univ

/-- **`fbdGivenTaxaLaw hp E` has the density `fbdGivenTaxaDens hp E`** against `δ₀ + Leb` on each
age, on the ages that are `0` exactly on `E`, and then `saRef d` on the trees, for `λ, ψ, ρ > 0`. -/
theorem lintegral_fbdGivenTaxaLaw_dens (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho)
    {E : Finset ι} (hE : E.Nonempty) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂fbdGivenTaxaLaw hp E
      = ∫⁻ d in agesPattern E, ∫⁻ p, fbdGivenTaxaDens hp E (d, p) * F (d, p) ∂saRef d
          ∂Measure.pi fun _ : ι => bdsTipRef := by
  have hO : orientConst ι ≠ ∞ := ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (by simp [Nat.factorial_ne_zero])
  have hM : (fbdGivenTaxaPiece hp E Set.univ)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (fbdGivenTaxaPiece_univ_pos hp hl hpsi hrho hE).ne'
  rw [fbdGivenTaxaLaw, lintegral_smul_measure, smul_eq_mul,
    lintegral_fbdGivenTaxaPiece_ages hp hl hpsi hE hF, ← mul_assoc,
    lintegral_indicator (measurableSet_agesPattern E),
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hM hO)]
  refine lintegral_congr fun d => ?_
  rw [fbdAgesMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_fbdAgesDens d)
      (g := fun p => F (d, p)) (hF.comp measurable_prodMk_left),
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hM hO)]
  refine lintegral_congr fun p => ?_
  simp only [fbdGivenTaxaDens, Pi.mul_apply, div_eq_mul_inv]
  ring

end Density

namespace HTree

variable {ι : Type} [DecidableEq ι] [Fintype ι] {lam mu psi rho : ℝ}

/-- **The program's normaliser given the taxa is the library's mass**: for a tree whose leaf ages
are the ages `d` of the taxa, `0` exactly on `E`,
`2^{n-1}/n! · exp (logFBDTaxaNorm λ μ ψ ρ t) = fbdGivenTaxaPiece hp E univ`. -/
theorem fbdTaxaNorm_eq [Nonempty ι] (hp : BdsrParams lam mu psi rho 0) (hlam : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 < rho) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) {E : Finset ι} (hE : E.Nonempty)
    (hdE : d ∈ agesPattern E) :
    orientConst ι * ENNReal.ofReal (Real.exp (logFBDTaxaNorm lam mu psi rho t))
      = fbdGivenTaxaPiece hp E Set.univ := by
  have hm : extantCount t = E.card := by
    rw [extantCount_eq ht, extantNum]
    congr 1; ext i; simpa using hdE i
  have hn : leafCount t = Fintype.card ι := leafCount_eq_card_of_ages ht
  have hEn : E.card ≤ Fintype.card ι := E.card_le_univ
  have hZ := logFossNorm_eq hp hlam hpsi hrho (Fintype.card ι - E.card) hE.card_pos
  have hP := fbdGivenTaxaPiece_univ_eq hp hE
  rw [← hZ] at hP
  set z := Real.exp (logFossNorm lam mu psi rho 0 (Fintype.card ι - E.card) E.card)
  have hexp : Real.exp (logFBDTaxaNorm lam mu psi rho t)
      = ((Fintype.card ι - E.card)! : ℝ) * (E.card ! : ℝ) * z / 2 ^ (Fintype.card ι - 1) := by
    show Real.exp (logFact (fossilCountL t) + logFact (extantCount t)
      + logFossNorm lam mu psi rho 0 (fossilCountL t) (extantCount t)
      - ((leafCount t - 1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ)) = _
    rw [fossilCountL, hm, hn, logFact_eq, logFact_eq, ← Real.log_pow, Real.exp_sub, Real.exp_add,
      Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity),
      Real.exp_log (by positivity)]
    push_cast; rfl
  have hC : ((Fintype.card ι).choose E.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hEn).ne'
  refine (ENNReal.mul_left_inj hC (ENNReal.natCast_ne_top _)).1 ?_
  rw [hP, hexp, orientConst,
    show (2 : ℝ≥0∞) ^ (Fintype.card ι - 1) / ((Fintype.card ι)! : ℝ≥0∞)
        = ENNReal.ofReal (2 ^ (Fintype.card ι - 1) / ((Fintype.card ι)! : ℝ)) by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le,
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Nat.cast_choose ℝ hEn]
  congr 1
  field_simp

/-- **The program is the density of the law conditioned on the taxa**: for a legal tree on two or
more taxa with sampled ancestors as zero-length leaves, distinct node heights, and leaf ages the
ages `d` of the taxa, `0` exactly on `E`, `exp (logFBDTaxaDens λ μ ψ ρ t)` is the density of
`fbdGivenTaxaLaw hp E` (`lintegral_fbdGivenTaxaLaw_dens`) at the ages and the sampled-ancestor tree
it forgets to. -/
theorem fbdTaxaDens_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (hp : BdsrParams lam mu psi rho 0)
    (hlam : 0 < lam) (hmu : 0 < mu) (hpsi : 0 < psi) (hrho : 0 < rho) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i ≤ height t)
    {E : Finset ι} (hE : E.Nonempty) (hdE : ∀ i, d i = 0 ↔ i ∈ E) :
    ENNReal.ofReal (Real.exp (logFBDTaxaDens lam mu psi rho t))
      = fbdGivenTaxaDens hp E (d, OrientedSATree.forget ⟨toOriented t, hl⟩) := by
  have ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d := by
    rw [leafHeights_eq_map_tips hl.2 hage, hl.1]
  have hR0 : 0 < height t := nodeHeights_pos hl.2 _ (height_mem_nodeHeights hn hl)
  have hG : 0 < bdsGTail lam mu psi rho (height t) :=
    bdsGTail_pos (bdsC1_pos hlam hpsi) (bdsC2_gt hlam hpsi hrho.le) hR0.le
  have hO0 : orientConst ι ≠ 0 := by simp [orientConst, ENNReal.div_eq_zero_iff]
  have hO : orientConst ι ≠ ∞ := ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (by simp [Nat.factorial_ne_zero])
  have hs : logFBDTaxaDens lam mu psi rho t + logFBDTaxaNorm lam mu psi rho t
      = logFBDAges lam mu psi rho t + logFBDAgesNorm lam mu psi rho t := by
    have hlog : Real.log (lam * fbdGTail lam mu psi rho (height t))
        = Real.log lam + Real.log (fbdGTail lam mu psi rho (height t)) :=
      Real.log_mul hlam.ne' (by rw [fbdGTail_eq hlam hpsi]; exact hG.ne')
    unfold logFBDTaxaDens logFBDTaxaNorm logFBDAges logFBDAgesNorm
    simp only [show ∀ x : ℝ, ExpLog.log x = Real.log x from fun _ => rfl, hlog]
    ring
  rw [fbdGivenTaxaDens, ← fbdTaxaNorm_eq hp hlam hpsi hrho ht hE hdE,
    ENNReal.mul_div_mul_left _ _ hO0 hO,
    fbdAgesDens_eq hn hlam hmu.le hpsi hrho hp.rho_le_one hl hdist hage hd0 hdR,
    ← exp_logFBDAges hlam hmu.le (Or.inr hmu) hpsi hrho hp.rho_le_one hl.2 hage hd0 hR0.le, ← hs]
  exact ofReal_exp_div _ _

end HTree

end PhyloLean
