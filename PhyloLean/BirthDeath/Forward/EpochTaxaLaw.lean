import PhyloLean.BirthDeath.Forward.TaxaLawOf
import PhyloLean.BirthDeath.Forward.FBDTaxaRoot
import PhyloLean.BirthDeath.Forward.EpochNonnegLaws

/-!
# The law of the taxa of the fossilized birth-death model with rates by epoch

The density of the tree and its sampling ages jointly, with rates constant within epochs, is a tree
prior times a law of the taxa (#112), as with constant rates (`FBDTaxaOrigin`, `FBDTaxaRoot`). The
tree priors are `epochRegSaPrior` given the origin and `epochRegSaRootPrior` given the root age; the
laws of the taxa, their number and their ages, are here.

**Given the origin `T`**, at `n` taxa with ages `d` in `[0, T]`, against `δ₀ + Leb` on each age, the
law of the taxa given a sample has the density `2^{n-1}/n! · Z_T(d) / (1 - p₀(T))`, with `Z_T(d)` the
mass by which the tree prior is normalised (`epochFbdTaxaOriginLaw`,
`epochFbdTaxaOriginLaw_eq_withDensity`). **Given the root age `R`** and a sample on each side of the
root it is `2^{n-1}/n! · g(R)² · Z_R(d) / (1 - p₀(R))²` (`epochFbdTaxaRootLaw`).

**They are probability measures**, and so are the joint laws of the taxa and the tree. With constant
rates that comes from the process, whose law is a probability measure. Here it is proved from the
density: its mass over the trees, the ages and the number of taxa is `1 - p₀(T)`, given the root age
`(1 - p₀(R))²` (`TaxaMassOf`), because `p₀` and `g` solve the equations of the process in every
epoch and are continuous at the change times. What is by definition and not by proof is that `p₀`
and `g` with rates by epoch belong to a process: no forward process with rates by epoch is
constructed here. With the same rates in every epoch the joint laws are the laws of the process with
constant rates (`epochFbdOriginLaws_const`, `epochFbdRootLaws_const`).

**Hypotheses.** `EpochRatesNonneg`: `λ_i > 0`, `μ_i ≥ 0`, `ψ_i ≥ 0`, increasing positive change times,
`ρ ≤ 1`. Besides, `ρ > 0`, the removal probability `0 ≤ r ≤ 1`, and a positive origin or root age.
`ρ > 0` is a hypothesis of the proof, as it is of the laws with constant rates. For the
identification with the laws of the process `ψ > 0`, a hypothesis of its density.

| Object | Meaning |
|---|---|
| `epochFbdTaxaOriginLaw`, `epochFbdTaxaRootLaw` | **the laws of the taxa given the origin, given the root age** |
| `epochFbdSampleOriginLaw`, `epochFbdSampleRootLaw` | the joint densities of the taxa and the tree, as measures |

| Theorem | Statement |
|---|---|
| `EpochRatesNonneg.saProcess` | `p₀` and `g` by epoch solve the equations of the process |
| `taxaMeasure_epochOriginFamily_univ`, `taxaMeasure_epochRootFamily_univ` | **the masses are `1 - p₀(T)` and `(1 - p₀(R))²`** |
| `isProbabilityMeasure_epochFbdTaxaOriginLaw`, `isProbabilityMeasure_epochFbdTaxaRootLaw` | **the laws of the taxa are probability measures** |
| `isProbabilityMeasure_epochFbdSampleOriginLaw`, `isProbabilityMeasure_epochFbdSampleRootLaw` | **the joint densities integrate to `1` over the taxa and the unoriented labelled trees** |
| `lintegral_epochFbdSampleOriginLaw`, `lintegral_epochFbdSampleRootLaw` | **the joint law is the law of the taxa composed with the tree prior** |
| `ae_isProbabilityMeasure_epochRegSaPrior`, `ae_isProbabilityMeasure_epochRegSaRootPrior` | at almost every taxa the tree prior is a probability measure |
| `epochFbdTaxaOriginLaw_eq_withDensity`, `epochFbdTaxaRootLaw_eq_withDensity` | the densities of the laws of the taxa |
| `epochFbdOriginLaws_const`, `epochFbdRootLaws_const`, `…_one` | **with the same rates in every epoch, or one epoch, the laws of the process with constant rates** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### The functions of age by epoch -/

section Functions

variable {k : ℕ} {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho rem : ℝ}

/-- The functions of age by epoch solve the equations of the process, off the change times. -/
theorem EpochRatesNonneg.saProcess (h : EpochRatesNonneg lam mu psi c rho) :
    SAProcess (epochLam lam c) (epochMu mu c) (epochPsi psi c) (epochRegP0 lam mu psi c rho)
      (epochRegG lam mu psi c rho) rho where
  p0_zero := epochRegP0_zero h
  g_zero := epochRegG_zero h
  p0_mem _ ht := epochRegP0_mem_Icc h ht
  continuousOn_p0 := continuousOn_epochRegP0 h
  measurable_p0 := measurable_epochRegP0 lam mu psi c rho
  measurable_psi := measurable_epochPsi psi c
  psi_nonneg _ _ := h.psi_nonneg _
  psi_le := ⟨∑ i, psi i, fun _ _ =>
    Finset.single_le_sum (fun i _ => h.psi_nonneg i) (Finset.mem_univ _)⟩
  deriv := by
    refine ⟨range c, countable_range c, fun t ht hct => ?_⟩
    have hc : ∀ i, c i ≠ t := fun i hi => hct ⟨i, hi⟩
    refine ⟨?_, hasDerivAt_epochRegP0 h ht.le hc, hasDerivAt_epochRegG h ht.le hc⟩
    exact (Filter.EventuallyEq.continuousAt (y := epochLam lam c t)
      ((epoch_eventuallyEq hc).mono fun s hs => by simp only [epochLam, hs]))

end Functions

/-! ### The laws -/

section Defs

variable {k : ℕ} (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho rem : ℝ)

/-- The density of the tree given the origin `T`, by the ages of `n + 1` taxa. -/
noncomputable def epochOriginFamily (T : ℝ) (n : ℕ) (d : Fin (n + 1) → ℝ) :
    Measure (SATree (Fin (n + 1))) := epochRegSaMeasure lam mu psi c rho rem T d

/-- The density of the tree given the root age `R`, by the ages of `n + 2` taxa, with the factor
`g(R)²` of the two lineages at the root. -/
noncomputable def epochRootFamily (R : ℝ) (n : ℕ) (d : Fin (n + 2) → ℝ) :
    Measure (SATree (Fin (n + 2))) :=
  ENNReal.ofReal (epochRegG lam mu psi c rho R ^ 2) • epochRegSaRootMeasure lam mu psi c rho rem d R

/-- **The law of the taxa given the origin `T` and a sample, rates by epoch**: the number of taxa
and their ages. -/
noncomputable def epochFbdTaxaOriginLaw (T : ℝ) : Measure (Σ n : ℕ, Fin (n + 1) → ℝ) :=
  taxaLaw (m := 1) (epochOriginFamily lam mu psi c rho rem T) T

/-- **The fossilized birth-death density of the taxa and the tree jointly, given the origin `T` and
a sample, rates by epoch**, `2^{n-1}/n! · epochRegSaDens T d t / (1 - p₀(T))`, as a measure. -/
noncomputable def epochFbdSampleOriginLaw (T : ℝ) :
    Measure (Σ n : ℕ, (Fin (n + 1) → ℝ) × SATree (Fin (n + 1))) :=
  sampleLaw (m := 1) (epochOriginFamily lam mu psi c rho rem T) T

/-- **The law of the taxa given the root age `R` and a sample on each side of the root, rates by
epoch**: the number of taxa and their ages. -/
noncomputable def epochFbdTaxaRootLaw (R : ℝ) : Measure (Σ n : ℕ, Fin (n + 2) → ℝ) :=
  taxaLaw (m := 2) (epochRootFamily lam mu psi c rho rem R) R

/-- **The fossilized birth-death density of the taxa and the tree jointly, given the root age `R`
and a sample on each side of the root, rates by epoch**, as a measure. -/
noncomputable def epochFbdSampleRootLaw (R : ℝ) :
    Measure (Σ n : ℕ, (Fin (n + 2) → ℝ) × SATree (Fin (n + 2))) :=
  sampleLaw (m := 2) (epochRootFamily lam mu psi c rho rem R) R

end Defs

section Laws

variable {k : ℕ} {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho rem T R : ℝ}

theorem agesFamily_epochOriginFamily (h : EpochRatesNonneg lam mu psi c rho) (n : ℕ) :
    AgesFamily (epochOriginFamily lam mu psi c rho rem T n) where
  ne_top d := (saMeasureOf_lt_top h.saRateFns d).ne
  measurable_lintegral hF := measurable_lintegral_saMeasureOf (measurable_epochLam lam c)
    (measurable_epochPsi psi c) (measurable_epochRegP0 lam mu psi c rho)
    (measurable_epochRegG lam mu psi c rho) T hF

theorem agesFamily_epochRootFamily (h : EpochRatesNonneg lam mu psi c rho) (n : ℕ) :
    AgesFamily (epochRootFamily lam mu psi c rho rem R n) where
  ne_top d := by
    rw [epochRootFamily, smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (saRootMeasureOf_lt_top (by simp) h.saRateFns d R).ne
  measurable_lintegral hF := by
    simp only [epochRootFamily, lintegral_smul_measure, smul_eq_mul]
    exact (measurable_lintegral_saRootMeasureOf (by simp) (measurable_epochLam lam c)
      (measurable_epochPsi psi c) (measurable_epochRegP0 lam mu psi c rho)
      (measurable_epochRegG lam mu psi c rho) R hF).const_mul _

/-- **The mass of the taxa given the origin is the probability of a sample, `1 - p₀(T)`.** -/
theorem taxaMeasure_epochOriginFamily_univ (h : EpochRatesNonneg lam mu psi c rho) (hr0 : 0 ≤ rem)
    (hr1 : rem ≤ 1) (hrho : 0 < rho) (hT : 0 < T) :
    taxaMeasure (m := 1) (epochOriginFamily lam mu psi c rho rem T) T univ
      = ENNReal.ofReal (1 - epochRegP0 lam mu psi c rho T) := by
  rw [taxaMeasure_univ]
  exact tsum_mass_saMeasureOf h.saRateFns h.saProcess h.saClock
    (measurable_epochRegU lam mu psi c rho) hT hr0 hr1 hrho

/-- **The mass of the taxa given the root age is the probability of a sample on each side of the
root, `(1 - p₀(R))²`.** -/
theorem taxaMeasure_epochRootFamily_univ (h : EpochRatesNonneg lam mu psi c rho) (hr0 : 0 ≤ rem)
    (hr1 : rem ≤ 1) (hrho : 0 < rho) (hR : 0 < R) :
    taxaMeasure (m := 2) (epochRootFamily lam mu psi c rho rem R) R univ
      = ENNReal.ofReal ((1 - epochRegP0 lam mu psi c rho R) ^ 2) := by
  rw [taxaMeasure_univ, ← tsum_mass_saRootMeasureOf (rem := rem) h.saRateFns h.saProcess h.saClock
    (measurable_epochRegU lam mu psi c rho) hR hr0 hr1 hrho]
  refine tsum_congr fun n => congrArg _ ?_
  simp only [epochRootFamily, smul_apply, smul_eq_mul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

/-- The probability of a sample is positive when `ρ > 0`. -/
theorem one_sub_epochRegP0_pos (h : EpochRatesNonneg lam mu psi c rho) (hrho : 0 < rho)
    (hT : 0 < T) : 0 < 1 - epochRegP0 lam mu psi c rho T :=
  sub_pos.2 (regP0_lt_one (h.lam_pos _) (h.psi_nonneg _) (h.epochRegRho_mem _).1
    (h.sub_nonneg hT.le) (Or.inl (h.epochRegRho_pos _ (Or.inl hrho))))

/-- **The law of the taxa given the origin is a probability measure**, for `λ_i > 0`, `μ_i ≥ 0`,
`ψ_i ≥ 0`, `0 < ρ ≤ 1`, `0 ≤ r ≤ 1` and `T > 0`. -/
theorem isProbabilityMeasure_epochFbdTaxaOriginLaw (h : EpochRatesNonneg lam mu psi c rho)
    (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) (hrho : 0 < rho) (hT : 0 < T) :
    IsProbabilityMeasure (epochFbdTaxaOriginLaw lam mu psi c rho rem T) := by
  have hm := taxaMeasure_epochOriginFamily_univ h hr0 hr1 hrho hT
  exact isProbabilityMeasure_taxaLaw (by
    rw [hm]; exact (ENNReal.ofReal_pos.2 (one_sub_epochRegP0_pos h hrho hT)).ne')
    (by rw [hm]; exact ENNReal.ofReal_ne_top)

/-- **The joint density of the taxa and the tree given the origin is a probability law**: with the
factors `2^{n-1}/n!` and `1 / (1 - p₀(T))` it integrates to `1` over the number of taxa, their ages
and the unoriented labelled trees. -/
theorem isProbabilityMeasure_epochFbdSampleOriginLaw (h : EpochRatesNonneg lam mu psi c rho)
    (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) (hrho : 0 < rho) (hT : 0 < T) :
    IsProbabilityMeasure (epochFbdSampleOriginLaw lam mu psi c rho rem T) := by
  have hm := taxaMeasure_epochOriginFamily_univ h hr0 hr1 hrho hT
  exact isProbabilityMeasure_sampleLaw (agesFamily_epochOriginFamily h) (by
    rw [hm]; exact (ENNReal.ofReal_pos.2 (one_sub_epochRegP0_pos h hrho hT)).ne')
    (by rw [hm]; exact ENNReal.ofReal_ne_top)

/-- **The joint law of the taxa and the tree given the origin is the law of the taxa composed with
the tree prior `epochRegSaPrior`.** -/
theorem lintegral_epochFbdSampleOriginLaw (h : EpochRatesNonneg lam mu psi c rho)
    {G : (Σ n : ℕ, (Fin (n + 1) → ℝ) × SATree (Fin (n + 1))) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂epochFbdSampleOriginLaw lam mu psi c rho rem T
      = ∫⁻ x, ∫⁻ t, G ⟨x.1, (x.2, t)⟩ ∂epochRegSaPrior lam mu psi c rho rem T x.2
          ∂epochFbdTaxaOriginLaw lam mu psi c rho rem T :=
  lintegral_sampleLaw (agesFamily_epochOriginFamily h) hG

/-- Almost every taxa have a tree prior that is a probability measure. -/
theorem ae_isProbabilityMeasure_epochRegSaPrior (h : EpochRatesNonneg lam mu psi c rho) :
    ∀ᵐ x ∂epochFbdTaxaOriginLaw lam mu psi c rho rem T,
      IsProbabilityMeasure (epochRegSaPrior lam mu psi c rho rem T x.2) :=
  ae_taxaLaw_isProbabilityMeasure (m := 1) (agesFamily_epochOriginFamily (rem := rem) (T := T) h)

/-- **The law of the taxa given the root age is a probability measure**, for `λ_i > 0`, `μ_i ≥ 0`,
`ψ_i ≥ 0`, `0 < ρ ≤ 1`, `0 ≤ r ≤ 1` and `R > 0`. -/
theorem isProbabilityMeasure_epochFbdTaxaRootLaw (h : EpochRatesNonneg lam mu psi c rho)
    (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) (hrho : 0 < rho) (hR : 0 < R) :
    IsProbabilityMeasure (epochFbdTaxaRootLaw lam mu psi c rho rem R) := by
  have hm := taxaMeasure_epochRootFamily_univ h hr0 hr1 hrho hR
  exact isProbabilityMeasure_taxaLaw (by
    rw [hm]; exact (ENNReal.ofReal_pos.2 (pow_pos (one_sub_epochRegP0_pos h hrho hR) 2)).ne')
    (by rw [hm]; exact ENNReal.ofReal_ne_top)

/-- **The joint density of the taxa and the tree given the root age is a probability law.** -/
theorem isProbabilityMeasure_epochFbdSampleRootLaw (h : EpochRatesNonneg lam mu psi c rho)
    (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) (hrho : 0 < rho) (hR : 0 < R) :
    IsProbabilityMeasure (epochFbdSampleRootLaw lam mu psi c rho rem R) := by
  have hm := taxaMeasure_epochRootFamily_univ h hr0 hr1 hrho hR
  exact isProbabilityMeasure_sampleLaw (agesFamily_epochRootFamily h) (by
    rw [hm]; exact (ENNReal.ofReal_pos.2 (pow_pos (one_sub_epochRegP0_pos h hrho hR) 2)).ne')
    (by rw [hm]; exact ENNReal.ofReal_ne_top)

/-- The constant factor `g(R)²` leaves the law of the tree given the taxa. -/
theorem epochRootFamily_normalised (h : EpochRatesNonneg lam mu psi c rho) (hR : 0 < R) (n : ℕ)
    (d : Fin (n + 2) → ℝ) :
    (epochRootFamily lam mu psi c rho rem R n d univ)⁻¹ • epochRootFamily lam mu psi c rho rem R n d
      = epochRegSaRootPrior lam mu psi c rho rem d R := by
  have hg : ENNReal.ofReal (epochRegG lam mu psi c rho R ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (pow_pos (epochRegG_pos h hR.le) 2)).ne'
  rw [epochRootFamily, smul_apply, smul_eq_mul, smul_smul,
    ENNReal.mul_inv (Or.inl hg) (Or.inl ENNReal.ofReal_ne_top), mul_right_comm,
    ENNReal.inv_mul_cancel hg ENNReal.ofReal_ne_top, one_mul]
  rfl

/-- **The joint law of the taxa and the tree given the root age is the law of the taxa composed
with the tree prior `epochRegSaRootPrior`.** -/
theorem lintegral_epochFbdSampleRootLaw (h : EpochRatesNonneg lam mu psi c rho) (hR : 0 < R)
    {G : (Σ n : ℕ, (Fin (n + 2) → ℝ) × SATree (Fin (n + 2))) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂epochFbdSampleRootLaw lam mu psi c rho rem R
      = ∫⁻ x, ∫⁻ t, G ⟨x.1, (x.2, t)⟩ ∂epochRegSaRootPrior lam mu psi c rho rem x.2 R
          ∂epochFbdTaxaRootLaw lam mu psi c rho rem R := by
  have e := lintegral_sampleLaw (m := 2) (T := R)
    (agesFamily_epochRootFamily (rem := rem) (R := R) h) hG
  simp only [epochRootFamily_normalised h hR] at e
  exact e

/-- Almost every taxa have a tree prior that is a probability measure. -/
theorem ae_isProbabilityMeasure_epochRegSaRootPrior (h : EpochRatesNonneg lam mu psi c rho)
    (hR : 0 < R) : ∀ᵐ x ∂epochFbdTaxaRootLaw lam mu psi c rho rem R,
      IsProbabilityMeasure (epochRegSaRootPrior lam mu psi c rho rem x.2 R) := by
  have e := ae_taxaLaw_isProbabilityMeasure (m := 2) (T := R)
    (agesFamily_epochRootFamily (rem := rem) (R := R) h)
  simp only [epochRootFamily_normalised h hR] at e
  exact e

/-- **The density of the law of the taxa given the origin**: at `n` taxa of ages `d`,
`2^{n-1}/n! · Z_T(d) / (1 - p₀(T))`, `Z_T(d)` the mass that normalises the tree prior, against
`δ₀ + Leb` on `[0, T]` for each age. -/
theorem epochFbdTaxaOriginLaw_eq_withDensity (h : EpochRatesNonneg lam mu psi c rho)
    (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) (hrho : 0 < rho) (hT : 0 < T) :
    epochFbdTaxaOriginLaw lam mu psi c rho rem T = Measure.sum fun n : ℕ =>
      ((Measure.pi fun _ : Fin (n + 1) => taxaRef T).withDensity fun d => orientConst (Fin (n + 1)) *
        epochRegSaMeasure lam mu psi c rho rem T d univ
          / ENNReal.ofReal (1 - epochRegP0 lam mu psi c rho T)).map (Sigma.mk n) := by
  rw [epochFbdTaxaOriginLaw, taxaLaw_eq_withDensity (agesFamily_epochOriginFamily h),
    taxaMeasure_epochOriginFamily_univ h hr0 hr1 hrho hT]
  rfl

/-- **The density of the law of the taxa given the root age**: at `n` taxa of ages `d`,
`2^{n-1}/n! · g(R)² · Z_R(d) / (1 - p₀(R))²`. -/
theorem epochFbdTaxaRootLaw_eq_withDensity (h : EpochRatesNonneg lam mu psi c rho)
    (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) (hrho : 0 < rho) (hR : 0 < R) :
    epochFbdTaxaRootLaw lam mu psi c rho rem R = Measure.sum fun n : ℕ =>
      ((Measure.pi fun _ : Fin (n + 2) => taxaRef R).withDensity fun d => orientConst (Fin (n + 2)) *
        (ENNReal.ofReal (epochRegG lam mu psi c rho R ^ 2) *
          epochRegSaRootMeasure lam mu psi c rho rem d R univ)
          / ENNReal.ofReal ((1 - epochRegP0 lam mu psi c rho R) ^ 2)).map (Sigma.mk n) := by
  rw [epochFbdTaxaRootLaw, taxaLaw_eq_withDensity (agesFamily_epochRootFamily h),
    taxaMeasure_epochRootFamily_univ h hr0 hr1 hrho hR]
  simp only [epochRootFamily, smul_apply, smul_eq_mul]

end Laws

/-! ### Constant rates -/

section Const

variable {lam mu psi rho r T R : ℝ}

/-- The measure of the taxa and the tree of the process with constant rates, from its density. -/
theorem sampleMeasure_saMeasure (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hT : 0 ≤ T) (hκ : ∀ n, AgesFamily fun d : Fin (n + 1) → ℝ => saMeasure lam mu psi rho r T d) :
    sampleMeasure (m := 1) (fun _ d => saMeasure lam mu psi rho r T d) T
        = fbdSampleOriginMeasure hp T ∧
      taxaMeasure (m := 1) (fun _ d => saMeasure lam mu psi rho r T d) T
        = fbdTaxaOriginMeasure hp T := by
  constructor
  · unfold sampleMeasure fbdSampleOriginMeasure
    refine congrArg _ (funext fun n => congrArg _ (Measure.ext_of_lintegral _ fun F hF => ?_))
    rw [lintegral_samplePart (hκ n) hF, lintegral_bdsrLabelled hp hl hpsi hT hF, pi_taxaRef]
  · unfold taxaMeasure fbdTaxaOriginMeasure
    refine congrArg _ (funext fun n => congrArg _ (Measure.ext_of_lintegral _ fun F hF => ?_))
    rw [lintegral_taxaPart (hκ n) hF, lintegral_fbdTaxaOriginPart hp hl hpsi hT hF, pi_taxaRef]
    rfl

theorem sampleMeasure_saRootMeasure (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hR : 0 < R) (hκ : ∀ n, AgesFamily fun d : Fin (n + 2) → ℝ =>
      ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) • saRootMeasure lam mu psi rho r d R) :
    sampleMeasure (m := 2) (fun _ d => ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) •
        saRootMeasure lam mu psi rho r d R) R = fbdSampleRootMeasure hp R ∧
      taxaMeasure (m := 2) (fun _ d => ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) •
        saRootMeasure lam mu psi rho r d R) R = fbdTaxaRootMeasure hp R := by
  constructor
  · unfold sampleMeasure fbdSampleRootMeasure
    refine congrArg _ (funext fun n => congrArg _ (Measure.ext_of_lintegral _ fun F hF => ?_))
    rw [lintegral_samplePart (hκ n) hF,
      lintegral_bdsrRootLabelled hp hl hpsi (by simp) hR hF, pi_taxaRef]
    simp only [lintegral_smul_measure, smul_eq_mul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · unfold taxaMeasure fbdTaxaRootMeasure
    refine congrArg _ (funext fun n => congrArg _ (Measure.ext_of_lintegral _ fun F hF => ?_))
    rw [lintegral_taxaPart (hκ n) hF,
      lintegral_fbdTaxaRootPart hp hl hpsi (by simp) hR hF, pi_taxaRef]
    simp only [smul_apply, smul_eq_mul, mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl

variable {k : ℕ} {c : Fin k → ℝ}

/-- For `λ, ψ > 0` the regular forms are Stadler's. -/
theorem regP0_regG_eq (hl : 0 < lam) (hpsi : 0 < psi) :
    regP0 lam mu psi rho = bdsP0 lam mu psi rho ∧ regG lam mu psi rho = bdsG lam mu psi rho :=
  ⟨funext fun t => regP0_eq_bdsP0 (bdsC1_pos hl hpsi).ne' t,
    funext fun t => regG_eq_bdsG (bdsC1_pos hl hpsi).ne' t⟩

theorem epochOriginFamily_const (h : EpochRatesNonneg (fun _ => lam) (fun _ => mu) (fun _ => psi) c
    rho) (hpsi : 0 < psi) :
    epochOriginFamily (fun _ => lam) (fun _ => mu) (fun _ => psi) c rho r T
      = fun _ d => saMeasure lam mu psi rho r T d := by
  funext n d
  rw [epochOriginFamily, epochRegSaMeasure, epochRegP0_const h, epochRegG_const h,
    (regP0_regG_eq (h.lam_pos 0) hpsi).1, (regP0_regG_eq (h.lam_pos 0) hpsi).2]
  rfl

theorem epochRootFamily_const (h : EpochRatesNonneg (fun _ => lam) (fun _ => mu) (fun _ => psi) c
    rho) (hpsi : 0 < psi) :
    epochRootFamily (fun _ => lam) (fun _ => mu) (fun _ => psi) c rho r R
      = fun _ d => ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) •
          saRootMeasure lam mu psi rho r d R := by
  funext n d
  rw [epochRootFamily, epochRegSaRootMeasure, epochRegP0_const h, epochRegG_const h,
    (regP0_regG_eq (h.lam_pos 0) hpsi).1, (regP0_regG_eq (h.lam_pos 0) hpsi).2]
  rfl

/-- **With the same rates in every epoch the laws given the origin are those of the process with
constant rates**: the law of the taxa is `fbdTaxaOriginLaw`, and the joint density of the taxa and
the tree is the law `fbdSampleOriginLaw` of the process. -/
theorem epochFbdOriginLaws_const (hp : BdsrParams lam mu psi rho r)
    (h : EpochRatesNonneg (fun _ => lam) (fun _ => mu) (fun _ => psi) c rho) (hpsi : 0 < psi)
    (hT : 0 ≤ T) :
    epochFbdTaxaOriginLaw (fun _ => lam) (fun _ => mu) (fun _ => psi) c rho r T
        = fbdTaxaOriginLaw hp T ∧
      epochFbdSampleOriginLaw (fun _ => lam) (fun _ => mu) (fun _ => psi) c rho r T
        = fbdSampleOriginLaw hp T := by
  have hκ := agesFamily_epochOriginFamily (rem := r) (T := T) h
  rw [epochOriginFamily_const h hpsi] at hκ
  have e := sampleMeasure_saMeasure hp (h.lam_pos 0) hpsi hT hκ
  rw [epochFbdTaxaOriginLaw, epochFbdSampleOriginLaw, epochOriginFamily_const h hpsi, taxaLaw,
    sampleLaw, e.1, e.2]
  exact ⟨rfl, rfl⟩

/-- **With the same rates in every epoch the laws given the root age are those of the process with
constant rates.** -/
theorem epochFbdRootLaws_const (hp : BdsrParams lam mu psi rho r)
    (h : EpochRatesNonneg (fun _ => lam) (fun _ => mu) (fun _ => psi) c rho) (hpsi : 0 < psi)
    (hR : 0 < R) :
    epochFbdTaxaRootLaw (fun _ => lam) (fun _ => mu) (fun _ => psi) c rho r R
        = fbdTaxaRootLaw hp R ∧
      epochFbdSampleRootLaw (fun _ => lam) (fun _ => mu) (fun _ => psi) c rho r R
        = fbdSampleRootLaw hp R := by
  have hκ := agesFamily_epochRootFamily (rem := r) (R := R) h
  rw [epochRootFamily_const h hpsi] at hκ
  have e := sampleMeasure_saRootMeasure hp (h.lam_pos 0) hpsi hR hκ
  rw [epochFbdTaxaRootLaw, epochFbdSampleRootLaw, epochRootFamily_const h hpsi, taxaLaw,
    sampleLaw, e.1, e.2]
  exact ⟨rfl, rfl⟩

/-- **One epoch: the laws given the origin are those of the process.** -/
theorem epochFbdOriginLaws_one {lam mu psi : Fin 1 → ℝ} {c : Fin 0 → ℝ}
    (hp : BdsrParams (lam 0) (mu 0) (psi 0) rho r) (h : EpochRatesNonneg lam mu psi c rho)
    (hpsi : 0 < psi 0) (hT : 0 ≤ T) :
    epochFbdTaxaOriginLaw lam mu psi c rho r T = fbdTaxaOriginLaw hp T ∧
      epochFbdSampleOriginLaw lam mu psi c rho r T = fbdSampleOriginLaw hp T := by
  have e : ∀ f : Fin 1 → ℝ, ∃ a, f = fun _ => a := fun f =>
    ⟨f 0, funext fun i => congrArg f (Subsingleton.elim i 0)⟩
  obtain ⟨l, rfl⟩ := e lam
  obtain ⟨m, rfl⟩ := e mu
  obtain ⟨p, rfl⟩ := e psi
  exact epochFbdOriginLaws_const hp h hpsi hT

/-- **One epoch: the laws given the root age are those of the process.** -/
theorem epochFbdRootLaws_one {lam mu psi : Fin 1 → ℝ} {c : Fin 0 → ℝ}
    (hp : BdsrParams (lam 0) (mu 0) (psi 0) rho r) (h : EpochRatesNonneg lam mu psi c rho)
    (hpsi : 0 < psi 0) (hR : 0 < R) :
    epochFbdTaxaRootLaw lam mu psi c rho r R = fbdTaxaRootLaw hp R ∧
      epochFbdSampleRootLaw lam mu psi c rho r R = fbdSampleRootLaw hp R := by
  have e : ∀ f : Fin 1 → ℝ, ∃ a, f = fun _ => a := fun f =>
    ⟨f 0, funext fun i => congrArg f (Subsingleton.elim i 0)⟩
  obtain ⟨l, rfl⟩ := e lam
  obtain ⟨m, rfl⟩ := e mu
  obtain ⟨p, rfl⟩ := e psi
  exact epochFbdRootLaws_const hp h hpsi hR

end Const

end PhyloLean
