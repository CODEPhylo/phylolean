import PhyloLean.BirthDeath.Forward.FBDGivenAges

/-!
# The law of the taxa of the fossilized birth-death process, given the origin

The density of the tree and its sampling ages jointly, which engines compute, is a tree prior times
a law of the taxa (#103, CODEPhylo/phylospec#207). The tree prior is the law conditioned on the taxa
and the ages (`FBDGivenAges`: given the origin `T`, `fbdOriginAgesLaw T d = saPrior T d`). This file
has the other factor given the origin: **the law of the number of taxa and their ages, given a
sample**.

**The taxa.** A value is a number of taxa `n + 1` and an age for each, `Σ n, Fin (n + 1) → ℝ`: the
taxa are labelled `0, …, n`, and under the process the labels are uniformly random.

**The law.** From a lineage at the origin `T`, on the event of `n` samples labelled uniformly at
random, the ages are the first coordinate of `bdsrLabelled hp T`; their measure
(`fbdTaxaOriginPart`) has the mass `P_T(N = n)` and the density `2^{n-1}/n! · Z_T(d)` on `[0, T]ⁿ`
against `δ₀ + Leb` on each age (`lintegral_fbdTaxaOriginPart`). Summed over the number of taxa
(`fbdTaxaOriginMeasure`) the mass is the probability of a sample, `1 - p₀(T)`
(`fbdTaxaOriginMeasure_univ`, `fbdTaxaOriginMeasure_univ_eq`), and dividing by it gives the law
(`fbdTaxaOriginLaw`), a probability measure.

**The product.** The labelled law of the process on the event of a sample
(`fbdSampleOriginMeasure`, on the number of taxa, their ages and the tree) is the measure of the
taxa composed with the tree prior (`lintegral_fbdSampleOriginMeasure`), and so the law of the
process given a sample is the law of the taxa composed with the tree prior
(`lintegral_fbdSampleOriginLaw`): to draw the taxa and the tree given a sample, draw the taxa, then
the tree given the taxa and their ages. With the density of the taxa this is the usual
fossilized birth-death density given a sample: at `n` taxa with ages `d` and the tree `t`,
`2^{n-1}/n! · saDens T d t / (1 - p₀(T))`.

| Object | Meaning |
|---|---|
| `fbdTaxaOriginPart hp T` | the measure of the ages on the event of `card ι` samples, labelled uniformly at random |
| `fbdTaxaOriginMeasure hp T` | the measure of the taxa, their number and ages, on the event of a sample |
| `fbdTaxaOriginLaw hp T` | **the law of the taxa given the origin and a sample** |
| `fbdSampleOriginMeasure hp T`, `fbdSampleOriginLaw hp T` | the labelled law of the process on the event of a sample, and given a sample: the taxa and the tree |

| Theorem | Statement |
|---|---|
| `measurable_sigmaMk'`, `measurableEmbedding_sigmaMk` | the inclusion of a summand of a sigma type is a measurable embedding |
| `lintegral_fbdTaxaOriginPart` | **the density of the ages of `n` taxa is `2^{n-1}/n! · Z_T(d)` on `[0, T]ⁿ`** |
| `fbdTaxaOriginPart_univ`, `fbdTaxaOriginPart_compl_box` | its mass is `P_T(N = n)`, and it is carried by `[0, T]ⁿ` |
| `lintegral_bdsrLabelled_eq_lintegral_taxa` | **at `n` taxa, the labelled law of the process is the measure of the ages composed with the tree prior** |
| `fbdTaxaOriginMeasure_univ`, `fbdTaxaOriginMeasure_univ_eq` | **the mass of the measure of the taxa is the probability of a sample, `1 - p₀(T)`** |
| `isProbabilityMeasure_fbdTaxaOriginLaw` | **the law of the taxa is a probability measure**, for `λ, ψ, ρ, T > 0` |
| `lintegral_fbdSampleOriginMeasure`, `lintegral_fbdSampleOriginLaw` | **the law of the process given a sample is the law of the taxa composed with the tree prior** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### Summands of a sigma type -/

section Sigma

variable {α : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)]

/-- The inclusion of a summand of a sigma type is measurable. -/
theorem measurable_sigmaMk' (a : α) : Measurable (Sigma.mk a : β a → Sigma β) :=
  measurable_iff_le_map.2 (iInf_le _ a)

/-- The inclusion of a summand of a sigma type is a measurable embedding. -/
theorem measurableEmbedding_sigmaMk (a : α) :
    MeasurableEmbedding (Sigma.mk a : β a → Sigma β) := by
  classical
  refine ⟨sigma_mk_injective, measurable_sigmaMk' a, fun {s} hs => ?_⟩
  refine MeasurableSpace.measurableSet_iInf.2 fun b => ?_
  rw [MeasurableSpace.map_def]
  by_cases h : b = a
  · subst h
    rwa [preimage_image_eq _ sigma_mk_injective]
  · have he : Sigma.mk b ⁻¹' (Sigma.mk a '' s) = ∅ := by
      ext x
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨y, _, hy⟩
      exact h (congrArg Sigma.fst hy).symm
    rw [he]
    exact MeasurableSet.empty

end Sigma

variable {lam mu psi rho r : ℝ}

/-! ### The ages of a given number of taxa -/

section Part

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable (hp : BdsrParams lam mu psi rho r)

/-- The measure of the ages on the event of `card ι` samples, labelled uniformly at random, from a
lineage at the origin `T`. -/
noncomputable def fbdTaxaOriginPart (T : ℝ) : Measure (ι → ℝ) :=
  (bdsrLabelled (ι := ι) hp T).map Prod.fst

/-- **The density of the ages of `n` taxa**: `2^{n-1}/n! · Z_T(d)` on `[0, T]ⁿ`, against `δ₀ + Leb`
on each age. -/
theorem lintegral_fbdTaxaOriginPart (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ} (hT : 0 ≤ T)
    {g : (ι → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ d, g d ∂fbdTaxaOriginPart (ι := ι) hp T
      = orientConst ι * ∫⁻ d in univ.pi fun _ => Icc 0 T,
          fbdOriginAgesNorm lam mu psi rho r T d * g d ∂Measure.pi fun _ : ι => bdsTipRef := by
  rw [fbdTaxaOriginPart, lintegral_map hg measurable_fst,
    lintegral_bdsrLabelled hp hl hpsi hT (F := fun p => g p.1) (hg.comp measurable_fst)]
  refine congrArg (fun x => orientConst ι * x) (lintegral_congr fun d => ?_)
  simp only [lintegral_const]
  rw [fbdOriginAgesNorm, mul_comm]

/-- The mass of the measure of the ages is the probability of `n` samples. -/
theorem fbdTaxaOriginPart_univ (T : ℝ) :
    fbdTaxaOriginPart (ι := ι) hp T univ
      = bdsrLaw hp T {a : Planar | a.count = Fintype.card ι} := by
  rw [fbdTaxaOriginPart, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    bdsrLabelled_univ]

/-- The measure of the ages is carried by `[0, T]ⁿ`. -/
theorem fbdTaxaOriginPart_compl_box (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ} (hT : 0 ≤ T) :
    fbdTaxaOriginPart (ι := ι) hp T (univ.pi fun _ => Icc 0 T)ᶜ = 0 := by
  have hB : MeasurableSet (univ.pi fun _ : ι => Icc (0 : ℝ) T) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [← lintegral_indicator_one hB.compl,
    lintegral_fbdTaxaOriginPart hp hl hpsi hT (measurable_one.indicator hB.compl),
    setLIntegral_congr_fun hB (g := fun _ => 0) fun d hd => by
      have hn : d ∉ (univ.pi fun _ : ι => Icc (0 : ℝ) T)ᶜ := fun h => h hd
      rw [indicator_of_notMem hn, mul_zero]]
  simp

/-- **At `n` taxa, the labelled law of the process is the measure of the ages composed with the
tree prior**: an integral against the law of the ages and the tree is the integral, over the ages,
of the integral against the law conditioned on the taxa and the ages. -/
theorem lintegral_bdsrLabelled_eq_lintegral_taxa (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ}
    (hT : 0 ≤ T) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂bdsrLabelled hp T
      = ∫⁻ d, ∫⁻ t, F (d, t) ∂fbdOriginAgesLaw lam mu psi rho r T d
          ∂fbdTaxaOriginPart (ι := ι) hp T := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have hB : MeasurableSet (univ.pi fun _ : ι => Icc (0 : ℝ) T) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hW : ∀ {G : (ι → ℝ) × SATree ι → ℝ≥0∞}, Measurable G →
      Measurable fun d => (univ.pi fun _ : ι => Icc (0 : ℝ) T).indicator
        (fun d => ∫⁻ t, G (d, t) ∂saMeasure lam mu psi rho r T d) d := fun hG =>
    (measurable_box_lintegral_saMeasure (lam := lam) (mu := mu) (psi := psi) (rho := rho) (r := r)
      hG).comp measurable_prodMk_left
  set g' : (ι → ℝ) → ℝ≥0∞ := fun d =>
    ((univ.pi fun _ : ι => Icc (0 : ℝ) T).indicator
        (fun d => ∫⁻ _t, (1 : ℝ≥0∞) ∂saMeasure lam mu psi rho r T d) d)⁻¹ *
      (univ.pi fun _ : ι => Icc (0 : ℝ) T).indicator
        (fun d => ∫⁻ t, F (d, t) ∂saMeasure lam mu psi rho r T d) d with hg'def
  have hg' : Measurable g' := (hW (G := fun _ => 1) measurable_const).inv.mul (hW hF)
  have hae : (fun d => ∫⁻ t, F (d, t) ∂fbdOriginAgesLaw lam mu psi rho r T d)
      =ᵐ[fbdTaxaOriginPart (ι := ι) hp T] g' := by
    have hin : ∀ᵐ d ∂fbdTaxaOriginPart (ι := ι) hp T, d ∈ univ.pi fun _ : ι => Icc (0 : ℝ) T := by
      rw [ae_iff]
      exact fbdTaxaOriginPart_compl_box hp hl hpsi hT
    filter_upwards [hin] with d hd
    simp only [hg'def, indicator_of_mem hd, lintegral_one]
    rw [fbdOriginAgesLaw, saPrior, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_congr_ae hae, lintegral_fbdTaxaOriginPart hp hl hpsi hT hg',
    lintegral_bdsrLabelled hp hl hpsi hT hF]
  refine congrArg (fun x => orientConst ι * x) (setLIntegral_congr_fun hB fun d hd => ?_)
  simp only [hg'def, indicator_of_mem hd, lintegral_one]
  have h := lintegral_saMeasure_eq_mul (r := r) hl hc1 hc2 T d (fun t => F (d, t))
  rw [saPrior, lintegral_smul_measure, smul_eq_mul] at h
  exact h

end Part

/-! ### The number of taxa and their ages -/

section Taxa

variable (hp : BdsrParams lam mu psi rho r)

/-- The measure of the taxa, their number `n + 1` and their ages, on the event of a sample, from a
lineage at the origin `T`: the sum over the number of taxa of the measures of the ages. -/
noncomputable def fbdTaxaOriginMeasure (T : ℝ) : Measure (Σ n : ℕ, Fin (n + 1) → ℝ) :=
  Measure.sum fun n => (fbdTaxaOriginPart (ι := Fin (n + 1)) hp T).map (Sigma.mk n)

/-- **The mass of the measure of the taxa is the probability of a sample.** -/
theorem fbdTaxaOriginMeasure_univ (T : ℝ) :
    fbdTaxaOriginMeasure hp T univ = bdsrLaw hp T {a : Planar | 1 ≤ a.count} := by
  have hU : {a : Planar | 1 ≤ a.count} = ⋃ n : ℕ, {a : Planar | a.count = n + 1} := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ⟨a.count - 1, by omega⟩, fun ⟨n, h⟩ => by omega⟩
  rw [fbdTaxaOriginMeasure, Measure.sum_apply _ MeasurableSet.univ, hU,
    measure_iUnion (fun i j hij => Set.disjoint_left.2 fun a (hi : a.count = i + 1)
      (hj : a.count = j + 1) => hij (by omega)) fun n => measurableSet_count _]
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply (measurable_sigmaMk' n) MeasurableSet.univ, preimage_univ,
    fbdTaxaOriginPart_univ, Fintype.card_fin]

/-- **The mass of the measure of the taxa is `1 - p₀(T)`.** -/
theorem fbdTaxaOriginMeasure_univ_eq (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ} (hT : 0 ≤ T) :
    fbdTaxaOriginMeasure hp T univ = 1 - ENNReal.ofReal (bdsP0 lam mu psi rho T) := by
  have hc : {a : Planar | 1 ≤ a.count} = Planar.noSampleᶜ := by
    ext a
    simp only [mem_ofPred_eq, mem_compl_iff, Planar.noSample]
    omega
  rw [fbdTaxaOriginMeasure_univ, hc, prob_compl_eq_one_sub Planar.measurableSet_noSample,
    bdsrLaw_noSample_eq hp hl hpsi hT]

/-- **The law of the taxa given the origin `T` and a sample**: the number of taxa and their ages,
the measure of the taxa divided by the probability of a sample. -/
noncomputable def fbdTaxaOriginLaw (T : ℝ) : Measure (Σ n : ℕ, Fin (n + 1) → ℝ) :=
  (fbdTaxaOriginMeasure hp T univ)⁻¹ • fbdTaxaOriginMeasure hp T

/-- **The law of the taxa is a probability measure**, for `λ, ψ, ρ, T > 0`. -/
theorem isProbabilityMeasure_fbdTaxaOriginLaw (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho)
    {T : ℝ} (hT : 0 < T) : IsProbabilityMeasure (fbdTaxaOriginLaw hp T) := by
  have hpos : 0 < fbdTaxaOriginMeasure hp T univ := by
    rw [fbdTaxaOriginMeasure_univ]
    refine lt_of_lt_of_le (bdsrLaw_countExt_pos hp hl hpsi hrho 1 1 le_rfl le_rfl T hT)
      (measure_mono fun a ha => ?_)
    have h1 : a.count = 1 := ha.1
    exact h1.ge
  have htop : fbdTaxaOriginMeasure hp T univ ≠ ∞ := by
    rw [fbdTaxaOriginMeasure_univ]
    exact measure_ne_top _ _
  exact ⟨by rw [fbdTaxaOriginLaw, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' htop]⟩

/-- The labelled law of the process on the event of a sample, from a lineage at the origin `T`: the
number of taxa, their ages and the sampled-ancestor tree. -/
noncomputable def fbdSampleOriginMeasure (T : ℝ) :
    Measure (Σ n : ℕ, (Fin (n + 1) → ℝ) × SATree (Fin (n + 1))) :=
  Measure.sum fun n => (bdsrLabelled (ι := Fin (n + 1)) hp T).map (Sigma.mk n)

/-- **The labelled law of the process on the event of a sample is the measure of the taxa composed
with the tree prior.** -/
theorem lintegral_fbdSampleOriginMeasure (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ} (hT : 0 ≤ T)
    {G : (Σ n : ℕ, (Fin (n + 1) → ℝ) × SATree (Fin (n + 1))) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂fbdSampleOriginMeasure hp T
      = ∫⁻ x, ∫⁻ t, G ⟨x.1, (x.2, t)⟩ ∂fbdOriginAgesLaw lam mu psi rho r T x.2
          ∂fbdTaxaOriginMeasure hp T := by
  rw [fbdSampleOriginMeasure, fbdTaxaOriginMeasure, lintegral_sum_measure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [(measurableEmbedding_sigmaMk n).lintegral_map, (measurableEmbedding_sigmaMk n).lintegral_map]
  exact lintegral_bdsrLabelled_eq_lintegral_taxa hp hl hpsi hT (F := fun p => G ⟨n, p⟩)
    (hG.comp (measurable_sigmaMk' n))

/-- **The law of the process given the origin `T` and a sample**: the number of taxa, their ages
and the sampled-ancestor tree, the taxa labelled uniformly at random. -/
noncomputable def fbdSampleOriginLaw (T : ℝ) :
    Measure (Σ n : ℕ, (Fin (n + 1) → ℝ) × SATree (Fin (n + 1))) :=
  (fbdTaxaOriginMeasure hp T univ)⁻¹ • fbdSampleOriginMeasure hp T

/-- **The law of the process given a sample is the law of the taxa composed with the tree prior**:
the fossilized birth-death density of the tree and its sampling ages jointly is the tree prior
conditioned on the taxa and their ages times the law of the taxa. -/
theorem lintegral_fbdSampleOriginLaw (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ} (hT : 0 ≤ T)
    {G : (Σ n : ℕ, (Fin (n + 1) → ℝ) × SATree (Fin (n + 1))) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂fbdSampleOriginLaw hp T
      = ∫⁻ x, ∫⁻ t, G ⟨x.1, (x.2, t)⟩ ∂fbdOriginAgesLaw lam mu psi rho r T x.2
          ∂fbdTaxaOriginLaw hp T := by
  rw [fbdSampleOriginLaw, fbdTaxaOriginLaw, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_fbdSampleOriginMeasure hp hl hpsi hT hG]

end Taxa

end PhyloLean
