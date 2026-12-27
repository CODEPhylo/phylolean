import PhyloLean.BirthDeath.Forward.ExtantOnly
import PhyloLean.BirthDeath.Forward.FBDTaxaOrigin

/-!
# The taxa law of the birth-death process, given the origin

A density of the birth-death process that ranges over trees with different numbers of tips is a
tree prior given the taxa composed with a law of the taxa (#103). With no sampling through time
every taxon is at the present, so the taxa law is a law of their number alone. The tree prior is
the birth-death prior given the origin and the number of taxa, `bdPrior` (`ExtantOnly`:
`bdPrior_eq_bdsLabelled`). This file has the other factor: **the law of the number of taxa given
the origin and a sampled tip**, for every `λ > 0`, `μ ≥ 0` and `ρ ∈ (0, 1]`, `λ = μ` included.

**The law.** From a lineage at the origin `T`, the number of sampled tips is `k + 1` with the
probability `P_T(k + 1) = W'(T) W(T)^k / λ` (`bdsLaw_count_psi_zero`). The measure of the number
of taxa on the event of a sampled tip (`bdTaxaOriginMeasure`, on `k`, the number of taxa less
one) has these masses, the total `1 - p₀(T)` with Kendall's `p₀` (`bdTaxaOriginMeasure_univ`,
`bdTaxaOriginMeasure_univ_eq`), and dividing by it gives the law (`bdTaxaOriginLaw`), a probability
measure: the number of taxa given survival to a sample.

**The product.** The labelled law of the process on the event of a sampled tip
(`bdSampleOriginMeasure`, on the number of taxa and the tree) is the measure of the number of taxa
composed with the birth-death prior (`lintegral_bdSampleOriginMeasure`), and so the law of the
process given a sampled tip is the taxa law composed with the tree prior
(`lintegral_bdSampleOriginLaw`): the density of the tree and its number of tips jointly, given the
origin and survival, is `P_T(n) / (1 - p₀(T))` times the density of `bdPrior`.

| Object | Meaning |
|---|---|
| `bdTaxaOriginMeasure hp T` | the measure of the number of taxa on the event of a sampled tip |
| `bdTaxaOriginLaw hp T` | **the law of the number of taxa given the origin and a sampled tip** |
| `bdSampleOriginMeasure hp T`, `bdSampleOriginLaw hp T` | the labelled law of the process on that event, and given it: the number of taxa and the tree |

| Theorem | Statement |
|---|---|
| `lintegral_bdTaxaOriginMeasure`, `bdTaxaOriginMeasure_apply_singleton` | the measure has the mass `P_T(k + 1)` at `k` |
| `bdTaxaOriginMeasure_univ`, `bdTaxaOriginMeasure_univ_eq` | **its mass is the probability of a sampled tip, `1 - p₀(T)`** |
| `isProbabilityMeasure_bdTaxaOriginLaw` | **the taxa law is a probability measure**, for `λ, ρ, T > 0` |
| `lintegral_bdSampleOriginMeasure`, `lintegral_bdSampleOriginLaw` | **the law of the process given a sampled tip is the taxa law composed with the birth-death prior** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu rho : ℝ} (hp : BdsParams lam mu 0 rho)

/-- The measure of the number of taxa on the event of a sampled tip, from a lineage at the origin
`T` with no sampling through time: the mass `P_T(k + 1)` at `k`, the number of taxa less one. -/
noncomputable def bdTaxaOriginMeasure (T : ℝ) : Measure ℕ :=
  Measure.sum fun k => bdsLaw hp T {a : Planar | a.count = k + 1} • Measure.dirac k

/-- Integrals against the measure of the number of taxa. -/
theorem lintegral_bdTaxaOriginMeasure (T : ℝ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ k, g k ∂bdTaxaOriginMeasure hp T
      = ∑' k, bdsLaw hp T {a : Planar | a.count = k + 1} * g k := by
  rw [bdTaxaOriginMeasure, lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- The measure has the mass `P_T(k + 1)` at `k`. -/
theorem bdTaxaOriginMeasure_apply_singleton (T : ℝ) (k : ℕ) :
    bdTaxaOriginMeasure hp T {k} = bdsLaw hp T {a : Planar | a.count = k + 1} := by
  rw [← lintegral_indicator_one (measurableSet_singleton k), lintegral_bdTaxaOriginMeasure,
    tsum_eq_single k fun j hj => by
      rw [indicator_of_notMem (by simpa using hj), mul_zero]]
  rw [indicator_of_mem (mem_singleton k), Pi.one_apply, mul_one]

/-- **The mass of the measure of the number of taxa is the probability of a sampled tip.** -/
theorem bdTaxaOriginMeasure_univ (T : ℝ) :
    bdTaxaOriginMeasure hp T univ = bdsLaw hp T {a : Planar | 1 ≤ a.count} := by
  have hU : {a : Planar | 1 ≤ a.count} = ⋃ n : ℕ, {a : Planar | a.count = n + 1} := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ⟨a.count - 1, by omega⟩, fun ⟨n, h⟩ => by omega⟩
  rw [← lintegral_one, lintegral_bdTaxaOriginMeasure, hU,
    measure_iUnion (fun i j hij => Set.disjoint_left.2 fun a (hi : a.count = i + 1)
      (hj : a.count = j + 1) => hij (by omega)) fun n => measurableSet_count _]
  simp

/-- **The mass of the measure of the number of taxa is `1 - p₀(T)`**, with Kendall's `p₀`. -/
theorem bdTaxaOriginMeasure_univ_eq (hl : 0 < lam) (hr : 0 < rho) {T : ℝ} (hT : 0 ≤ T) :
    bdTaxaOriginMeasure hp T univ = 1 - ENNReal.ofReal (bdP0 lam mu rho T) := by
  have hc : {a : Planar | 1 ≤ a.count} = Planar.noSampleᶜ := by
    ext a
    simp only [mem_ofPred_eq, mem_compl_iff, Planar.noSample]
    omega
  rw [bdTaxaOriginMeasure_univ, hc, prob_compl_eq_one_sub Planar.measurableSet_noSample,
    ← bdsExt_psi_zero hp hl hr hT, bdsExt,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsExtE_le_one hp T))]
  rfl

/-- **The law of the number of taxa given the origin `T` and a sampled tip**: the measure of the
number of taxa divided by the probability of a sampled tip. -/
noncomputable def bdTaxaOriginLaw (T : ℝ) : Measure ℕ :=
  (bdTaxaOriginMeasure hp T univ)⁻¹ • bdTaxaOriginMeasure hp T

/-- **The taxa law is a probability measure**, for `λ, ρ, T > 0`. -/
theorem isProbabilityMeasure_bdTaxaOriginLaw (hl : 0 < lam) (hr : 0 < rho) {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (bdTaxaOriginLaw hp T) := by
  have hpos : 0 < bdTaxaOriginMeasure hp T univ := by
    rw [bdTaxaOriginMeasure_univ]
    refine lt_of_lt_of_le (bdsLaw_count_card_pos (ι := Fin 1) hp hl hr hT)
      (measure_mono fun a ha => ?_)
    have h1 : a.count = Fintype.card (Fin 1) := ha
    rw [Fintype.card_fin] at h1
    exact h1.ge
  have htop : bdTaxaOriginMeasure hp T univ ≠ ∞ := by
    rw [bdTaxaOriginMeasure_univ]
    exact measure_ne_top _ _
  exact ⟨by rw [bdTaxaOriginLaw, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' htop]⟩

/-- The labelled law of the process on the event of a sampled tip, from a lineage at the origin
`T`: the number of taxa and the labelled tree. -/
noncomputable def bdSampleOriginMeasure (T : ℝ) : Measure (Σ k : ℕ, TimeTree (Fin (k + 1))) :=
  Measure.sum fun k => ((bdsLabelled (ι := Fin (k + 1)) hp T).map Prod.snd).map (Sigma.mk k)

/-- **The labelled law of the process on the event of a sampled tip is the measure of the number
of taxa composed with the birth-death prior.** -/
theorem lintegral_bdSampleOriginMeasure (hl : 0 < lam) (hr : 0 < rho) {T : ℝ} (hT : 0 < T)
    {G : (Σ k : ℕ, TimeTree (Fin (k + 1))) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂bdSampleOriginMeasure hp T
      = ∫⁻ k, ∫⁻ t, G ⟨k, t⟩ ∂bdPrior (ι := Fin (k + 1)) lam mu rho T
          ∂bdTaxaOriginMeasure hp T := by
  rw [bdSampleOriginMeasure, lintegral_sum_measure, lintegral_bdTaxaOriginMeasure]
  refine tsum_congr fun k => ?_
  have hGk : Measurable fun t : TimeTree (Fin (k + 1)) => G ⟨k, t⟩ :=
    hG.comp (measurable_sigmaMk' k)
  rw [(measurableEmbedding_sigmaMk k).lintegral_map, lintegral_map hGk measurable_snd,
    lintegral_bdsLabelled_psi_zero hp hl hr hT
      (F := fun p => G ⟨k, p.2⟩) (hGk.comp measurable_snd),
    Fintype.card_fin]

/-- **The law of the process given the origin `T` and a sampled tip**: the number of taxa and the
labelled tree. -/
noncomputable def bdSampleOriginLaw (T : ℝ) : Measure (Σ k : ℕ, TimeTree (Fin (k + 1))) :=
  (bdTaxaOriginMeasure hp T univ)⁻¹ • bdSampleOriginMeasure hp T

/-- **The law of the process given a sampled tip is the taxa law composed with the tree prior**:
the birth-death density of the tree and its number of tips jointly, given the origin and survival
to a sample, is the birth-death prior given the origin and the number of taxa times the law of the
number of taxa. -/
theorem lintegral_bdSampleOriginLaw (hl : 0 < lam) (hr : 0 < rho) {T : ℝ} (hT : 0 < T)
    {G : (Σ k : ℕ, TimeTree (Fin (k + 1))) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂bdSampleOriginLaw hp T
      = ∫⁻ k, ∫⁻ t, G ⟨k, t⟩ ∂bdPrior (ι := Fin (k + 1)) lam mu rho T
          ∂bdTaxaOriginLaw hp T := by
  rw [bdSampleOriginLaw, bdTaxaOriginLaw, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_bdSampleOriginMeasure hp hl hr hT hG]

end PhyloLean
