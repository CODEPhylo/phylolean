import PhyloLean.Substitution.ParamLik
import PhyloLean.Coalescent.ParamKernel

/-!
# The joint posterior of the tree and the model parameters

A Bayesian phylogenetic model with parameters `φ` in a measurable space `Φ`: a prior on `Φ` with
density `g` on a measure `ν`, a constant population size `θ φ`, and a substitution model with rate
matrix `Q φ` and root distribution `π φ`. The tree is drawn from the coalescent at `θ φ`, and the
alignment from the substitution process on the tree. The joint posterior of the parameters and the
tree given the alignment is then `ν × refMeasure s` with the density

  `g φ · treeDens (θ φ) s t₀ t · seqLik (Q φ) (π φ) x t / Z`,

the product of the prior, the tree prior and the likelihood that a Bayesian phylogenetics program
evaluates. The evidence `Z` is the integral of the numerator, and the marginal posteriors of the
parameters and of the tree integrate out the other.

| Object | Meaning |
|---|---|
| `jointPrior ν g θ s t₀` | the joint prior of the parameters and the tree: `ν.withDensity g ⊗ₘ coalKernel θ s t₀` |
| `jointLik Q π x z` | the likelihood of the alignment `x` at the parameters and tree `z` |

| Theorem | Statement |
|---|---|
| `isProbabilityMeasure_jointLaw_param` | the joint law of parameters, tree and alignment is a probability measure |
| `jointPosterior_eq_withDensity` | **the joint posterior is `ν × refMeasure s` with density `g · treeDens · seqLik / Z`** |
| `evidence_jointPrior` | `Z = ∫ g φ ∫ treeDens (θ φ) t · seqLik d(refMeasure s) dν` |
| `map_fst_withDensity_prod`, `map_snd_withDensity_prod` | the marginals of a density on a product |
| `jointPosterior_map_fst`, `jointPosterior_map_snd` | the marginal posteriors of the parameters and of the tree |
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### Marginals of a density on a product -/

section Marginals

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The first marginal of a density on a product integrates out the second coordinate. -/
theorem map_fst_withDensity_prod (ν : Measure α) [SFinite ν] (μ : Measure β) [SFinite μ]
    {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    ((ν.prod μ).withDensity F).map Prod.fst = ν.withDensity fun a => ∫⁻ b, F (a, b) ∂μ := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA, ← Set.prod_univ, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hF.aemeasurable]

/-- The second marginal of a density on a product integrates out the first coordinate. -/
theorem map_snd_withDensity_prod (ν : Measure α) [SFinite ν] (μ : Measure β) [SFinite μ]
    {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    ((ν.prod μ).withDensity F).map Prod.snd = μ.withDensity fun b => ∫⁻ a, F (a, b) ∂ν := by
  ext B hB
  rw [Measure.map_apply measurable_snd hB, withDensity_apply _ (measurable_snd hB),
    withDensity_apply _ hB, ← Set.univ_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm _ hF.aemeasurable]

end Marginals

/-! ### The model -/

variable {Φ : Type*} [MeasurableSpace Φ] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The joint prior of the parameters and the tree. -/
noncomputable def jointPrior (ν : Measure Φ) (g : Φ → ℝ≥0∞) (θ : Φ → ℝ) (s : ι → ℝ) (t₀ : ℝ) :
    Measure (Φ × TimeTree ι) :=
  ν.withDensity g ⊗ₘ coalKernel θ s t₀

/-- The likelihood of the alignment `x` at the parameters and the tree. -/
noncomputable def jointLik {m : ℕ} (Q : Φ → Matrix S S ℝ) (π : Φ → S → ℝ) (x : Fin m → ι → S)
    (z : Φ × TimeTree ι) : ℝ≥0∞ :=
  seqLik (Q z.1) (π z.1) x z.2

/-- The density of the joint prior. -/
theorem jointPrior_eq_withDensity {ν : Measure Φ} [SFinite ν] {g : Φ → ℝ≥0∞} (hg : Measurable g)
    {θ : Φ → ℝ} (hθm : Measurable θ) (s : ι → ℝ) (t₀ : ℝ) :
    jointPrior ν g θ s t₀
      = (ν.prod (refMeasure s)).withDensity fun z => g z.1 * treeDens (θ z.1) s t₀ z.2 :=
  compProd_coalKernel_eq_withDensity hg hθm s t₀

/-- The joint prior is a probability measure. -/
theorem isProbabilityMeasure_jointPrior {ν : Measure Φ} {g : Φ → ℝ≥0∞}
    [IsProbabilityMeasure (ν.withDensity g)] {θ : Φ → ℝ} (hθm : Measurable θ)
    (hθ : ∀ φ, 0 < θ φ) (s : ι → ℝ) (t₀ : ℝ) :
    IsProbabilityMeasure (jointPrior ν g θ s t₀) := by
  have : Fact (Measurable θ) := ⟨hθm⟩
  have : Fact (∀ φ, 0 < θ φ) := ⟨hθ⟩
  unfold jointPrior
  infer_instance

/-- For almost every parameter and tree, the likelihoods of all the alignments sum to `1`. -/
theorem ae_sum_jointLik {m : ℕ} {ν : Measure Φ} {g : Φ → ℝ≥0∞} {θ : Φ → ℝ}
    (hθm : Measurable θ) (hθ : ∀ φ, 0 < θ φ) (s : ι → ℝ) (t₀ : ℝ) {Q : Φ → Matrix S S ℝ}
    (hQm : ∀ i j, Measurable fun φ => Q φ i j) (hQ : ∀ φ, IsRateMatrix (Q φ)) {π : Φ → S → ℝ}
    (hπm : ∀ a, Measurable fun φ => π φ a) (hπ0 : ∀ φ a, 0 ≤ π φ a)
    (hπ1 : ∀ φ, ∑ a, π φ a = 1) :
    ∀ᵐ z ∂jointPrior ν g θ s t₀, ∑ x : Fin m → ι → S, jointLik Q π x z = 1 := by
  refine Measure.ae_compProd_of_ae_ae ?_ (Filter.Eventually.of_forall fun φ => ?_)
  · exact measurableSet_eq_fun (Finset.measurable_sum _ fun x _ =>
      measurable_seqLik_param hQm hπm x) measurable_const
  · rw [coalKernel_apply hθm hθ s t₀ φ (isConstRate_constRate (θ φ) (hθ φ))]
    filter_upwards [ae_treePrior (Λ := constRate (θ φ) (hθ φ)) s t₀] with t ht
    exact sum_seqLik (hQ φ) (hπ0 φ) (hπ1 φ) ht.1

/-- **The joint law of the parameters, the tree and the alignment is a probability measure.** -/
theorem isProbabilityMeasure_jointLaw_param {m : ℕ} {ν : Measure Φ} {g : Φ → ℝ≥0∞}
    [IsProbabilityMeasure (ν.withDensity g)] {θ : Φ → ℝ} (hθm : Measurable θ)
    (hθ : ∀ φ, 0 < θ φ) (s : ι → ℝ) (t₀ : ℝ) {Q : Φ → Matrix S S ℝ}
    (hQm : ∀ i j, Measurable fun φ => Q φ i j) (hQ : ∀ φ, IsRateMatrix (Q φ)) {π : Φ → S → ℝ}
    (hπm : ∀ a, Measurable fun φ => π φ a) (hπ0 : ∀ φ a, 0 ≤ π φ a)
    (hπ1 : ∀ φ, ∑ a, π φ a = 1) :
    IsProbabilityMeasure (jointLaw (jointPrior ν g θ s t₀)
      (jointLik Q π : (Fin m → ι → S) → Φ × TimeTree ι → ℝ≥0∞)) := by
  have := isProbabilityMeasure_jointPrior (ν := ν) (g := g) hθm hθ s t₀
  exact isProbabilityMeasure_jointLaw
    (fun x => (measurable_seqLik_param hQm hπm x).aemeasurable)
    (ae_sum_jointLik hθm hθ s t₀ hQm hQ hπm hπ0 hπ1)

/-- **The joint posterior of the parameters and the tree**: `ν × refMeasure s` with the density
`g φ · treeDens (θ φ) s t₀ t · seqLik (Q φ) (π φ) x t` over the evidence. -/
theorem jointPosterior_eq_withDensity {m : ℕ} {ν : Measure Φ} [SFinite ν] {g : Φ → ℝ≥0∞}
    (hg : Measurable g) {θ : Φ → ℝ} (hθm : Measurable θ) (s : ι → ℝ) (t₀ : ℝ)
    {Q : Φ → Matrix S S ℝ} (hQm : ∀ i j, Measurable fun φ => Q φ i j) {π : Φ → S → ℝ}
    (hπm : ∀ a, Measurable fun φ => π φ a) (x : Fin m → ι → S) :
    posterior (jointPrior ν g θ s t₀) (jointLik Q π) x
      = (ν.prod (refMeasure s)).withDensity fun z =>
          (evidence (jointPrior ν g θ s t₀) (jointLik Q π) x)⁻¹ *
            (g z.1 * treeDens (θ z.1) s t₀ z.2 * seqLik (Q z.1) (π z.1) x z.2) :=
  posterior_eq_withDensity (jointPrior_eq_withDensity hg hθm s t₀)
    ((hg.comp measurable_fst).mul (measurable_treeDens_param hθm s t₀))
    (measurable_seqLik_param hQm hπm x)

/-- **The evidence** is the integral over the parameters of the prior density times the integral
over tree space of the tree density times the likelihood. -/
theorem evidence_jointPrior {m : ℕ} {ν : Measure Φ} [SFinite ν] {g : Φ → ℝ≥0∞}
    (hg : Measurable g) {θ : Φ → ℝ} (hθm : Measurable θ) (s : ι → ℝ) (t₀ : ℝ)
    {Q : Φ → Matrix S S ℝ} (hQm : ∀ i j, Measurable fun φ => Q φ i j) {π : Φ → S → ℝ}
    (hπm : ∀ a, Measurable fun φ => π φ a) (x : Fin m → ι → S) :
    evidence (jointPrior ν g θ s t₀) (jointLik Q π) x
      = ∫⁻ φ, g φ * ∫⁻ t, treeDens (θ φ) s t₀ t * seqLik (Q φ) (π φ) x t ∂refMeasure s ∂ν := by
  have hf := measurable_treeDens_param hθm s t₀ (ι := ι)
  have hl := measurable_seqLik_param hQm hπm x (ι := ι)
  have hd : Measurable fun z : Φ × TimeTree ι => g z.1 * treeDens (θ z.1) s t₀ z.2 :=
    (hg.comp measurable_fst).mul hf
  have e : (jointLik Q π x : Φ × TimeTree ι → ℝ≥0∞)
      = fun z => seqLik (Q z.1) (π z.1) x z.2 := rfl
  rw [evidence, e, jointPrior_eq_withDensity hg hθm s t₀,
    lintegral_withDensity_eq_lintegral_mul _ hd hl,
    lintegral_prod _ (hd.mul hl).aemeasurable]
  refine lintegral_congr fun φ => ?_
  have h : Measurable fun t : TimeTree ι => treeDens (θ φ) s t₀ t * seqLik (Q φ) (π φ) x t :=
    (measurable_treeDens (θ φ) s t₀).mul (measurable_seqLik (Q φ) (π φ) x)
  rw [← lintegral_const_mul _ h]
  refine lintegral_congr fun t => ?_
  rw [Pi.mul_apply, mul_assoc]

/-- **The marginal posterior of the parameters**: `ν` with the density
`g φ ∫ treeDens (θ φ) t · seqLik d(refMeasure s) / Z`. -/
theorem jointPosterior_map_fst {m : ℕ} {ν : Measure Φ} [SFinite ν] {g : Φ → ℝ≥0∞}
    (hg : Measurable g) {θ : Φ → ℝ} (hθm : Measurable θ) (s : ι → ℝ) (t₀ : ℝ)
    {Q : Φ → Matrix S S ℝ} (hQm : ∀ i j, Measurable fun φ => Q φ i j) {π : Φ → S → ℝ}
    (hπm : ∀ a, Measurable fun φ => π φ a) (x : Fin m → ι → S) :
    (posterior (jointPrior ν g θ s t₀) (jointLik Q π) x).map Prod.fst
      = ν.withDensity fun φ => ∫⁻ t,
          (evidence (jointPrior ν g θ s t₀) (jointLik Q π) x)⁻¹ *
            (g φ * treeDens (θ φ) s t₀ t * seqLik (Q φ) (π φ) x t) ∂refMeasure s := by
  rw [jointPosterior_eq_withDensity hg hθm s t₀ hQm hπm x]
  exact map_fst_withDensity_prod ν (refMeasure s) (measurable_const.mul
    (((hg.comp measurable_fst).mul (measurable_treeDens_param hθm s t₀)).mul
      (measurable_seqLik_param hQm hπm x)))

/-- **The marginal posterior of the tree**: `refMeasure s` with the density
`∫ g φ treeDens (θ φ) t · seqLik dν / Z`. -/
theorem jointPosterior_map_snd {m : ℕ} {ν : Measure Φ} [SFinite ν] {g : Φ → ℝ≥0∞}
    (hg : Measurable g) {θ : Φ → ℝ} (hθm : Measurable θ) (s : ι → ℝ) (t₀ : ℝ)
    {Q : Φ → Matrix S S ℝ} (hQm : ∀ i j, Measurable fun φ => Q φ i j) {π : Φ → S → ℝ}
    (hπm : ∀ a, Measurable fun φ => π φ a) (x : Fin m → ι → S) :
    (posterior (jointPrior ν g θ s t₀) (jointLik Q π) x).map Prod.snd
      = (refMeasure s).withDensity fun t => ∫⁻ φ,
          (evidence (jointPrior ν g θ s t₀) (jointLik Q π) x)⁻¹ *
            (g φ * treeDens (θ φ) s t₀ t * seqLik (Q φ) (π φ) x t) ∂ν := by
  rw [jointPosterior_eq_withDensity hg hθm s t₀ hQm hπm x]
  exact map_snd_withDensity_prod ν (refMeasure s) (measurable_const.mul
    (((hg.comp measurable_fst).mul (measurable_treeDens_param hθm s t₀)).mul
      (measurable_seqLik_param hQm hπm x)))

end PhyloLean
