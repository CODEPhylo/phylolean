import PhyloLean.BirthDeath.Forward.FBDTaxaOrigin
import PhyloLean.BirthDeath.Forward.RootAgesKernelSA

/-!
# The law of the taxa of the fossilized birth-death process, given the root age

The density of the tree and its sampling ages jointly, which engines compute, is a tree prior times
a law of the taxa (#103, CODEPhylo/phylospec#207). The tree prior is the law conditioned on the taxa
and the ages (`FBDGivenAges`: given the root age `R`, `fbdRootAgesLaw R d = saRootPrior d R`). This
file has the other factor given the root age: **the law of the number of taxa and their ages, given
a sample on each side of the root**. `FBDTaxaOrigin` has it given the origin.

**The taxa.** A value is a number of taxa `n + 2` and an age for each, `Σ n, Fin (n + 2) → ℝ`: there
are at least two, one on each side of the root, and under the process the labels are uniformly
random.

**The law.** Two lineages at the root age `R` evolve independently. On the event that both leave
samples, `n` in all, labelled uniformly at random, the ages are the first coordinate of
`bdsrRootLabelled hp R`; their measure (`fbdTaxaRootPart`) has the density
`2^{n-1}/n! · g(R)² · Z_R(d)` on `[0, R]ⁿ` against `δ₀ + Leb` on each age
(`lintegral_fbdTaxaRootPart`). Summed over the number of taxa (`fbdTaxaRootMeasure`) the mass is the
probability that both lineages leave samples, `(1 - p₀(R))²` (`fbdTaxaRootMeasure_univ`,
`fbdTaxaRootMeasure_univ_eq`), and dividing by it gives the law (`fbdTaxaRootLaw`), a probability
measure.

**The product.** The labelled law of the two lineages on the event that both leave samples
(`fbdSampleRootMeasure`) is the measure of the taxa composed with the tree prior
(`lintegral_fbdSampleRootMeasure`), and so the law of the process given a sample on each side of
the root is the law of the taxa composed with the tree prior (`lintegral_fbdSampleRootLaw`). With
the density of the taxa this is the usual fossilized birth-death density given the root age and a
sample on each side: at `n` taxa with ages `d` and the tree `t`,
`2^{n-1}/n! · g(R)² · saRootDens d R t / (1 - p₀(R))²`.

| Object | Meaning |
|---|---|
| `fbdTaxaRootPart hp R` | the measure of the ages on the event that both lineages leave samples, `card ι` in all, labelled uniformly at random |
| `fbdTaxaRootMeasure hp R` | the measure of the taxa, their number and ages, on the event that both lineages leave samples |
| `fbdTaxaRootLaw hp R` | **the law of the taxa given the root age and a sample on each side** |
| `fbdSampleRootMeasure hp R`, `fbdSampleRootLaw hp R` | the labelled law of the two lineages on that event, and given it: the taxa and the tree |

| Theorem | Statement |
|---|---|
| `lintegral_fbdTaxaRootPart` | **the density of the ages of `n` taxa is `2^{n-1}/n! · g(R)² · Z_R(d)` on `[0, R]ⁿ`** |
| `fbdTaxaRootPart_univ` | its mass is the probability that both lineages leave samples, `n` in all |
| `lintegral_bdsrRootLabelled_eq_lintegral_taxa` | **at `n` taxa, the labelled law of the two lineages is the measure of the ages composed with the tree prior** |
| `fbdTaxaRootMeasure_univ`, `fbdTaxaRootMeasure_univ_eq` | **the mass of the measure of the taxa is `(1 - p₀(R))²`** |
| `isProbabilityMeasure_fbdTaxaRootLaw` | **the law of the taxa is a probability measure**, for `λ, ψ, ρ, R > 0` |
| `lintegral_fbdSampleRootMeasure`, `lintegral_fbdSampleRootLaw` | **the law of the process given a sample on each side of the root is the law of the taxa composed with the tree prior** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-! ### The ages of a given number of taxa -/

section Part

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable (hp : BdsrParams lam mu psi rho r)

/-- The measure of the ages on the event that the two lineages at the root age `R` both leave
samples, `card ι` in all, labelled uniformly at random. -/
noncomputable def fbdTaxaRootPart (R : ℝ) : Measure (ι → ℝ) :=
  (bdsrRootLabelled (ι := ι) hp R).map Prod.fst

/-- **The density of the ages of `n` taxa**: `2^{n-1}/n! · g(R)² · Z_R(d)` on `[0, R]ⁿ`, against
`δ₀ + Leb` on each age. -/
theorem lintegral_fbdTaxaRootPart (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι)
    {R : ℝ} (hR : 0 < R) {g : (ι → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ d, g d ∂fbdTaxaRootPart (ι := ι) hp R
      = orientConst ι * (ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R,
            fbdRootAgesNorm lam mu psi rho r R d * g d ∂Measure.pi fun _ : ι => bdsTipRef) := by
  rw [fbdTaxaRootPart, lintegral_map hg measurable_fst,
    lintegral_bdsrRootLabelled hp hl hpsi hn hR (F := fun p => g p.1) (hg.comp measurable_fst)]
  refine congrArg (fun x => orientConst ι * (_ * x)) (lintegral_congr fun d => ?_)
  simp only [lintegral_const]
  rw [fbdRootAgesNorm, mul_comm]

/-- The mass of the measure of the ages is the probability that both lineages leave samples, `n`
in all. -/
theorem fbdTaxaRootPart_univ (R : ℝ) :
    fbdTaxaRootPart (ι := ι) hp R univ
      = ((bdsrLaw hp R).prod (bdsrLaw hp R)) (Planar.bothCount (Fintype.card ι)) := by
  rw [fbdTaxaRootPart, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    bdsrRootLabelled_univ]

/-- **At `n` taxa, the labelled law of the two lineages is the measure of the ages composed with the
tree prior**: an integral against the law of the ages and the tree is the integral, over the ages,
of the integral against the law conditioned on the taxa and the ages. -/
theorem lintegral_bdsrRootLabelled_eq_lintegral_taxa (hl : 0 < lam) (hpsi : 0 < psi)
    (hn : 2 ≤ Fintype.card ι) {R : ℝ} (hR : 0 < R) {F : (ι → ℝ) × SATree ι → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p, F p ∂bdsrRootLabelled hp R
      = ∫⁻ d, ∫⁻ t, F (d, t) ∂fbdRootAgesLaw lam mu psi rho r R d
          ∂fbdTaxaRootPart (ι := ι) hp R := by
  have hg : Measurable fun d => ∫⁻ t, F (d, t) ∂fbdRootAgesLaw lam mu psi rho r R d := by
    have e : (fun d => ∫⁻ t, F (d, t) ∂fbdRootAgesLaw lam mu psi rho r R d)
        = fun d => (saRootMeasure lam mu psi rho r d R univ)⁻¹ *
            ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d R := by
      funext d
      rw [fbdRootAgesLaw, saRootPrior, lintegral_smul_measure, smul_eq_mul]
    rw [e]
    exact (measurable_saRootMeasure_ages hn R MeasurableSet.univ).inv.mul
      (measurable_lintegral_saRootMeasure hn R hF)
  rw [lintegral_fbdTaxaRootPart hp hl hpsi hn hR hg,
    lintegral_bdsrRootLabelled_eq_saRootPrior hp hl hpsi hn hR hF]
  rfl

end Part

/-! ### The number of taxa and their ages -/

section Taxa

variable (hp : BdsrParams lam mu psi rho r)

/-- The measure of the taxa, their number `n + 2` and their ages, on the event that the two
lineages at the root age `R` both leave samples: the sum over the number of taxa of the measures of
the ages. -/
noncomputable def fbdTaxaRootMeasure (R : ℝ) : Measure (Σ n : ℕ, Fin (n + 2) → ℝ) :=
  Measure.sum fun n => (fbdTaxaRootPart (ι := Fin (n + 2)) hp R).map (Sigma.mk n)

/-- **The mass of the measure of the taxa is the probability that both lineages leave samples.** -/
theorem fbdTaxaRootMeasure_univ (R : ℝ) :
    fbdTaxaRootMeasure hp R univ = ((bdsrLaw hp R).prod (bdsrLaw hp R)) Planar.both := by
  rw [fbdTaxaRootMeasure, Measure.sum_apply _ MeasurableSet.univ,
    ← tsum_bothCount_inter _ Planar.measurableSet_both subset_rfl]
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply (measurable_sigmaMk' n) MeasurableSet.univ, preimage_univ,
    fbdTaxaRootPart_univ, Fintype.card_fin]
  have hsub : Planar.bothCount (n + 2) ⊆ Planar.both := inter_subset_right
  rw [inter_eq_left.2 hsub]

/-- **The mass of the measure of the taxa is `(1 - p₀(R))²`.** -/
theorem fbdTaxaRootMeasure_univ_eq (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 ≤ R) :
    fbdTaxaRootMeasure hp R univ = ENNReal.ofReal ((1 - bdsP0 lam mu psi rho R) ^ 2) := by
  rw [fbdTaxaRootMeasure_univ, bdsrLaw_prod_both hp hl hpsi hR]

/-- **The law of the taxa given the root age `R` and a sample on each side of the root**: the
number of taxa and their ages, the measure of the taxa divided by the probability that both
lineages leave samples. -/
noncomputable def fbdTaxaRootLaw (R : ℝ) : Measure (Σ n : ℕ, Fin (n + 2) → ℝ) :=
  (fbdTaxaRootMeasure hp R univ)⁻¹ • fbdTaxaRootMeasure hp R

/-- **The law of the taxa is a probability measure**, for `λ, ψ, ρ, R > 0`. -/
theorem isProbabilityMeasure_fbdTaxaRootLaw (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho)
    {R : ℝ} (hR : 0 < R) : IsProbabilityMeasure (fbdTaxaRootLaw hp R) := by
  have hpos : 0 < fbdTaxaRootMeasure hp R univ := by
    have e : Planar.both = Planar.noSampleᶜ ×ˢ Planar.noSampleᶜ := Set.ext fun z => Iff.rfl
    have h1 : 0 < bdsrLaw hp R Planar.noSampleᶜ := by
      refine lt_of_lt_of_le (bdsrLaw_countExt_pos hp hl hpsi hrho 1 1 le_rfl le_rfl R hR)
        (measure_mono fun a ha => ?_)
      have hc : a.count = 1 := ha.1
      show ¬ a.count = 0
      omega
    rw [fbdTaxaRootMeasure_univ, e, Measure.prod_prod]
    exact ENNReal.mul_pos h1.ne' h1.ne'
  have htop : fbdTaxaRootMeasure hp R univ ≠ ∞ := by
    rw [fbdTaxaRootMeasure_univ]
    exact measure_ne_top _ _
  exact ⟨by rw [fbdTaxaRootLaw, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' htop]⟩

/-- The labelled law of the two lineages at the root age `R` on the event that both leave samples:
the number of taxa, their ages and the sampled-ancestor tree. -/
noncomputable def fbdSampleRootMeasure (R : ℝ) :
    Measure (Σ n : ℕ, (Fin (n + 2) → ℝ) × SATree (Fin (n + 2))) :=
  Measure.sum fun n => (bdsrRootLabelled (ι := Fin (n + 2)) hp R).map (Sigma.mk n)

/-- **The labelled law of the two lineages on the event that both leave samples is the measure of
the taxa composed with the tree prior.** -/
theorem lintegral_fbdSampleRootMeasure (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 < R)
    {G : (Σ n : ℕ, (Fin (n + 2) → ℝ) × SATree (Fin (n + 2))) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂fbdSampleRootMeasure hp R
      = ∫⁻ x, ∫⁻ t, G ⟨x.1, (x.2, t)⟩ ∂fbdRootAgesLaw lam mu psi rho r R x.2
          ∂fbdTaxaRootMeasure hp R := by
  rw [fbdSampleRootMeasure, fbdTaxaRootMeasure, lintegral_sum_measure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [(measurableEmbedding_sigmaMk n).lintegral_map, (measurableEmbedding_sigmaMk n).lintegral_map]
  exact lintegral_bdsrRootLabelled_eq_lintegral_taxa hp hl hpsi (by simp) hR
    (F := fun p => G ⟨n, p⟩) (hG.comp (measurable_sigmaMk' n))

/-- **The law of the process given the root age `R` and a sample on each side of the root**: the
number of taxa, their ages and the sampled-ancestor tree, the taxa labelled uniformly at random. -/
noncomputable def fbdSampleRootLaw (R : ℝ) :
    Measure (Σ n : ℕ, (Fin (n + 2) → ℝ) × SATree (Fin (n + 2))) :=
  (fbdTaxaRootMeasure hp R univ)⁻¹ • fbdSampleRootMeasure hp R

/-- **The law of the process given a sample on each side of the root is the law of the taxa
composed with the tree prior**: the fossilized birth-death density of the tree and its sampling
ages jointly, given the root age, is the tree prior conditioned on the taxa and their ages times
the law of the taxa. -/
theorem lintegral_fbdSampleRootLaw (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 < R)
    {G : (Σ n : ℕ, (Fin (n + 2) → ℝ) × SATree (Fin (n + 2))) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂fbdSampleRootLaw hp R
      = ∫⁻ x, ∫⁻ t, G ⟨x.1, (x.2, t)⟩ ∂fbdRootAgesLaw lam mu psi rho r R x.2
          ∂fbdTaxaRootLaw hp R := by
  rw [fbdSampleRootLaw, fbdTaxaRootLaw, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_fbdSampleRootMeasure hp hl hpsi hR hG]

end Taxa

end PhyloLean
