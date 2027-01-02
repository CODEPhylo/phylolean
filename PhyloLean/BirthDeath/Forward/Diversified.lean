import PhyloLean.BirthDeath.Diversified
import PhyloLean.BirthDeath.Forward.BDTaxaOrigin

/-!
# The birth-death prior under diversified sampling, from the forward process

The laws of `BirthDeath/Diversified.lean` derived from the forward birth-death process with every
species sampled at the present (`bdsLaw` and `bdsLabelled` with no sampling through time and
sampling probability `1`), for every birth rate `λ > 0` and death rate `μ ≥ 0`. The process from a
lineage at `T`, given that it has `m` species at the present, and then diversified sampling of `n`
of them, gives the tree the law `bdDivPrior λ μ m T`; with the improper uniform prior on `T`, and
the weight `P_T(m)` of the `m` species, it gives `bdDivTaxaPrior λ μ m`.

| Theorem | Statement |
|---|---|
| `lintegral_bdDivPrior_bdsLabelled` | **given the origin: the forward process given `m` species, then diversified sampling** |
| `lintegral_bdDivTaxaPrior_origin` | **given `m` and `n` only: the mixture of the laws given the origin, weighted by `P_T(m)`** |
| `lintegral_bdDivTaxaPrior_eq_bdsLabelled` | **the same, from the labelled tree of the forward process** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
  [Nonempty κ] {lam mu : ℝ}

/-- **The prior given the origin, from the forward process**: the labelled tree of the process from
a lineage at `T`, restricted to `card κ` species at the present and normalised by the probability of
that many, and then diversified sampling. -/
theorem lintegral_bdDivPrior_bdsLabelled (hn : 2 ≤ Fintype.card ι)
    (hm : Fintype.card ι ≤ Fintype.card κ) (hp : BdsParams lam mu 0 1) (hl : 0 < lam) {T : ℝ}
    (hT : 0 < T) {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂bdDivPrior lam mu (Fintype.card κ) T
      = (∫⁻ p, ∫⁻ u, F u ∂diversify ι p.2 ∂bdsLabelled (ι := κ) hp T) /
          bdsLabelled (ι := κ) hp T univ := by
  have h0 := (bdsLaw_count_card_pos (ι := κ) hp hl one_pos hT).ne'
  have ht : bdsLaw hp T {a : Planar | a.count = Fintype.card κ} ≠ ∞ := by
    rw [bdsLaw_count_card hp hl hT.le]; exact ENNReal.ofReal_ne_top
  have h1 := lintegral_bdsLabelled_psi_zero (ι := κ) hp hl one_pos hT
    ((measurable_lintegral_diversify hF).comp measurable_snd)
  simp only [Function.comp_apply] at h1
  rw [bdsLabelled_univ, ENNReal.eq_div_iff h0 ht, h1, ← bdPrior_bind_diversify hn hm hl hT,
    Measure.lintegral_bind measurable_diversify.aemeasurable hF.aemeasurable]

/-- **The prior given the numbers of species and of taxa is the prior given the origin, the origin
integrated out**: the mixture over `T` uniform on `(0, ∞)`, weighted by the probability `P_T(m)` of
`m = card κ` species at the present, normalised. -/
@[cites gernhard2008
  "the improper uniform prior on the time of origin, for the species of which the taxa are sampled"]
theorem lintegral_bdDivTaxaPrior_origin (hn : 2 ≤ Fintype.card ι)
    (hm : Fintype.card ι ≤ Fintype.card κ) (hp : BdsParams lam mu 0 1) (hl : 0 < lam)
    {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂bdDivTaxaPrior lam mu (Fintype.card κ)
      = (∫⁻ T in Ioi 0, bdsLaw hp T {a : Planar | a.count = Fintype.card κ} *
            ∫⁻ u, F u ∂bdDivPrior lam mu (Fintype.card κ) T) /
          ∫⁻ T in Ioi 0, bdsLaw hp T {a : Planar | a.count = Fintype.card κ} := by
  rw [← bdTaxaPrior_bind_diversify hn hm hl,
    Measure.lintegral_bind measurable_diversify.aemeasurable hF.aemeasurable,
    lintegral_bdTaxaPrior_origin (hn.trans hm) hp hl one_pos (measurable_lintegral_diversify hF)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
  rw [← bdPrior_bind_diversify hn hm hl hT,
    Measure.lintegral_bind measurable_diversify.aemeasurable hF.aemeasurable]

/-- **The same from the labelled tree of the forward process**: an origin uniform on `(0, ∞)`, the
process restricted to `card κ` species at the present, diversified sampling, and normalised. -/
theorem lintegral_bdDivTaxaPrior_eq_bdsLabelled (hn : 2 ≤ Fintype.card ι)
    (hm : Fintype.card ι ≤ Fintype.card κ) (hp : BdsParams lam mu 0 1) (hl : 0 < lam)
    {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂bdDivTaxaPrior lam mu (Fintype.card κ)
      = (∫⁻ T in Ioi 0, ∫⁻ p, ∫⁻ u, F u ∂diversify ι p.2 ∂bdsLabelled (ι := κ) hp T) /
          ∫⁻ T in Ioi 0, bdsLabelled (ι := κ) hp T univ := by
  rw [← bdTaxaPrior_bind_diversify hn hm hl,
    Measure.lintegral_bind measurable_diversify.aemeasurable hF.aemeasurable,
    lintegral_bdTaxaPrior_eq_bdsLabelled (hn.trans hm) hp hl one_pos
      (measurable_lintegral_diversify hF)]

end PhyloLean
