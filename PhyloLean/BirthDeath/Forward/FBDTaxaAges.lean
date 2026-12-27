import PhyloLean.BirthDeath.Forward.FBDGivenAges

/-!
# The law of the ages of the taxa of the fossilized birth-death process

The density of the tree and its sampling ages jointly, which engines compute, is a tree prior times
a law of the taxa (#103, CODEPhylo/phylospec#207). The tree prior is the law conditioned on the taxa
and the ages (`FBDGivenAges`, PhyloSpec's `FossilizedBirthDeath`). This file has the other factor
with the origin integrated out: **the law of the fossil ages given the extant and the fossil taxa**.

The law conditioned on the taxa (`fbdGivenTaxaLaw hp E`, on the ages and the tree) has the ages as
its first coordinate. Their law is its marginal (`fbdTaxaAgesLaw`), a probability measure, with the
density `2^{n-1}/n! · Z_∞(d)` over the mass against `δ₀ + Leb` on each age, on the ages of the
pattern of `E` (`lintegral_fbdTaxaAgesLaw`), and the law conditioned on the taxa is the law of the
ages composed with the tree prior (`lintegral_fbdGivenTaxaLaw_eq_lintegral_ages`): to draw the ages
and the tree given the taxa, draw the ages, then the tree given the ages.

| Object | Meaning |
|---|---|
| `fbdTaxaAgesLaw hp E` | **the law of the ages given the taxa, the origin integrated out** |

| Theorem | Statement |
|---|---|
| `measurable_lintegral_fbdAgesMeasure`, `measurable_fbdAgesNorm`, `measurable_lintegral_fbdAgesLaw` | integrals against the measure and the law at the ages `d`, and `Z_∞(d)`, are measurable in `d` |
| `isProbabilityMeasure_fbdTaxaAgesLaw` | **the law of the ages is a probability measure** |
| `lintegral_fbdTaxaAgesLaw` | **its density is `2^{n-1}/n! · Z_∞(d)` over the mass** |
| `lintegral_fbdGivenTaxaLaw_eq_lintegral_ages` | **the law conditioned on the taxa is the law of the ages composed with the law conditioned on the taxa and the ages** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Integrals against the measure at the ages `d`, the origin integrated out, are measurable in
`d`. -/
theorem measurable_lintegral_fbdAgesMeasure {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun d => ∫⁻ t, F (d, t) ∂fbdAgesMeasure lam mu psi rho r d := by
  have hW := measurable_box_lintegral_saMeasure (lam := lam) (mu := mu) (psi := psi) (rho := rho)
    (r := r) hF
  have e : (fun d => ∫⁻ t, F (d, t) ∂fbdAgesMeasure lam mu psi rho r d)
      = fun d => ∫⁻ T in Ioi 0, (univ.pi fun _ : ι => Icc (0 : ℝ) T).indicator
          (fun d => ∫⁻ t, F (d, t) ∂saMeasure lam mu psi rho r T d) d := by
    funext d
    rw [lintegral_fbdAgesMeasure (φ := fun t => F (d, t)) d (hF.comp measurable_prodMk_left)]
    refine lintegral_congr fun T => ?_
    exact (box_indicator_eq d (fun T d => ∫⁻ t, F (d, t) ∂saMeasure lam mu psi rho r T d) T).symm
  rw [e]
  exact hW.lintegral_prod_left'

/-- `d ↦ Z_∞(d)` is measurable. -/
theorem measurable_fbdAgesNorm :
    Measurable fun d : ι → ℝ => fbdAgesNorm lam mu psi rho r d := by
  have h := measurable_lintegral_fbdAgesMeasure (lam := lam) (mu := mu) (psi := psi) (rho := rho)
    (r := r) (ι := ι) (F := fun _ => 1) measurable_const
  simpa only [lintegral_one, fbdAgesNorm] using h

/-- Integrals against the law at the ages `d`, the origin integrated out, are measurable in `d`. -/
theorem measurable_lintegral_fbdAgesLaw {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun d => ∫⁻ t, F (d, t) ∂fbdAgesLaw lam mu psi rho r d := by
  have e : (fun d => ∫⁻ t, F (d, t) ∂fbdAgesLaw lam mu psi rho r d)
      = fun d => (fbdAgesNorm lam mu psi rho r d)⁻¹ *
          ∫⁻ t, F (d, t) ∂fbdAgesMeasure lam mu psi rho r d := by
    funext d
    rw [fbdAgesLaw, lintegral_smul_measure, smul_eq_mul]
  rw [e]
  exact measurable_fbdAgesNorm.inv.mul (measurable_lintegral_fbdAgesMeasure hF)

variable (hp : BdsrParams lam mu psi rho r)

/-- **The law of the ages given the taxa, the origin integrated out**: the ages under the law
conditioned on the taxa, the `m = card E` extant and the `n - m` fossil labels fixed. -/
noncomputable def fbdTaxaAgesLaw (E : Finset ι) : Measure (ι → ℝ) :=
  (fbdGivenTaxaLaw hp E).map Prod.fst

/-- **The law of the ages is a probability measure**, for `λ, ψ, ρ > 0` and an extant taxon. -/
theorem isProbabilityMeasure_fbdTaxaAgesLaw (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho)
    {E : Finset ι} (hE : E.Nonempty) : IsProbabilityMeasure (fbdTaxaAgesLaw hp E) := by
  have := isProbabilityMeasure_fbdGivenTaxaLaw hp hl hrho hE
    (fbdGivenTaxaPiece_univ_pos hp hl hpsi hrho hE)
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr this

/-- **The density of the law of the ages**: `2^{n-1}/n! · Z_∞(d)` over the mass of the law
conditioned on the taxa, against `δ₀ + Leb` on each age, on the ages of the pattern of `E`. -/
theorem lintegral_fbdTaxaAgesLaw (hl : 0 < lam) (hpsi : 0 < psi) {E : Finset ι} (hE : E.Nonempty)
    {g : (ι → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ d, g d ∂fbdTaxaAgesLaw hp E
      = (fbdGivenTaxaPiece hp E univ)⁻¹ * (orientConst ι * ∫⁻ d, (agesPattern E).indicator
          (fun d => fbdAgesNorm lam mu psi rho r d * g d) d
            ∂Measure.pi fun _ : ι => bdsTipRef) := by
  rw [fbdTaxaAgesLaw, lintegral_map hg measurable_fst,
    lintegral_fbdGivenTaxaLaw_ages hp hl hpsi hE (F := fun p => g p.1) (hg.comp measurable_fst)]
  refine congrArg (fun x => _ * (orientConst ι * x)) (lintegral_congr fun d => ?_)
  by_cases h : d ∈ agesPattern E
  · simp only [indicator_of_mem h, lintegral_const]
    by_cases h0 : fbdAgesNorm lam mu psi rho r d = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [fbdAgesLaw, smul_apply, smul_eq_mul, ← fbdAgesNorm,
        ENNReal.inv_mul_cancel h0 (fbdAgesNorm_ne_top hl hpsi hp.rho_nonneg d), mul_one]
  · simp only [indicator_of_notMem h]

/-- **The law conditioned on the taxa is the law of the ages composed with the tree prior**: an
integral against the law conditioned on the taxa is the integral, over the ages under their law, of
the integral against the law conditioned on the taxa and the ages. -/
theorem lintegral_fbdGivenTaxaLaw_eq_lintegral_ages (hl : 0 < lam) (hpsi : 0 < psi)
    {E : Finset ι} (hE : E.Nonempty) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdGivenTaxaLaw hp E
      = ∫⁻ d, ∫⁻ t, F (d, t) ∂fbdAgesLaw lam mu psi rho r d ∂fbdTaxaAgesLaw hp E := by
  rw [lintegral_fbdGivenTaxaLaw_ages hp hl hpsi hE hF,
    lintegral_fbdTaxaAgesLaw hp hl hpsi hE (measurable_lintegral_fbdAgesLaw hF)]

end PhyloLean
