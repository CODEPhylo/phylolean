import PhyloLean.Substitution.Measurable
import PhyloLean.Coalescent.VaryingDensity

/-!
# The posterior on tree space

Bayes' theorem for a prior `μ` and data taking finitely many values: the likelihood `lik x t` of
the data `x` given `t`, summing to `1` over the data for almost every `t`, makes the joint law of
`t` and the data, and the posterior given the data `x` is the prior reweighted by `lik x` and
normalised by the evidence `∫ lik x dμ`. When the prior has a density on a reference measure, so
does the posterior: the prior density times the likelihood, over the evidence.

For phylogenetics: the prior is the coalescent `treePrior`, the data an alignment of `m` sites with
a state at every tip, and the likelihood Felsenstein's likelihood of the alignment. The posterior
on tree space is then `refMeasure s` with density `treeDens · alignmentLik / Z`.

| Object | Meaning |
|---|---|
| `jointLaw μ lik` | the joint law of the parameter and the data |
| `evidence μ lik x` | the marginal likelihood `∫ lik x dμ` of the data `x` |
| `posterior μ lik x` | the prior reweighted by `lik x`, over the evidence |
| `seqLik Q π x t` | Felsenstein's likelihood of the alignment `x` on the time-tree `t` |

| Theorem | Statement |
|---|---|
| `jointLaw_prod` | `P(t ∈ A, data ∈ B) = ∑_{x ∈ B} ∫_A lik x dμ` |
| `isProbabilityMeasure_jointLaw`, `sum_evidence` | the joint law is a probability measure, and the evidences sum to `1` |
| `posterior_eq_cond` | **Bayes' theorem**: `posterior x A = P(t ∈ A, data = x) / P(data = x)` |
| `posterior_eq_withDensity` | a prior density `f` on `ν` gives the posterior density `f · lik x / Z` on `ν` |
| `sum_seqLik` | Felsenstein's likelihoods of all alignments sum to `1` on a tree with all the tips |
| `posterior_treePrior_eq_withDensity` | **the posterior on tree space is `refMeasure s` with density `treeDens θ s t₀ · seqLik / Z`** |
| `posterior_treePrior_eq_withDensity_var` | the same for a varying population size, with `treeDensOf (varStepDens Λ)` |
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### Bayes' theorem with finitely many data -/

section Bayes

variable {X D : Type*} [MeasurableSpace X] [MeasurableSpace D] [MeasurableSingletonClass D]
  [Fintype D]

/-- The joint law of the parameter, drawn from `μ`, and the data, drawn with probabilities
`lik · t` given the parameter `t`. -/
noncomputable def jointLaw (μ : Measure X) (lik : D → X → ℝ≥0∞) : Measure (X × D) :=
  Measure.sum fun x => (μ.withDensity (lik x)).map fun t => (t, x)

/-- **The joint law**: `P(t ∈ A, data ∈ B) = ∑_{x ∈ B} ∫_A lik x dμ`. -/
theorem jointLaw_prod (μ : Measure X) (lik : D → X → ℝ≥0∞) {A : Set X} (hA : MeasurableSet A)
    (B : Set D) :
    jointLaw μ lik (A ×ˢ B) = ∑ x, B.indicator (fun x => ∫⁻ t in A, lik x t ∂μ) x := by
  have hAB : MeasurableSet (A ×ˢ B) := hA.prod (Set.toFinite B).measurableSet
  rw [jointLaw, Measure.sum_apply _ hAB, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hm : Measurable fun t : X => (t, x) := by fun_prop
  rw [Measure.map_apply hm hAB]
  by_cases hx : x ∈ B
  · have e : (fun t => (t, x)) ⁻¹' (A ×ˢ B) = A := by ext t; simp [hx]
    rw [e, withDensity_apply _ hA, Set.indicator_of_mem hx]
  · have e : (fun t => (t, x)) ⁻¹' (A ×ˢ B) = ∅ := by ext t; simp [hx]
    rw [e, measure_empty, Set.indicator_of_notMem hx]

/-- The evidence, or marginal likelihood, of the data `x`. -/
noncomputable def evidence (μ : Measure X) (lik : D → X → ℝ≥0∞) (x : D) : ℝ≥0∞ :=
  ∫⁻ t, lik x t ∂μ

theorem jointLaw_prod_singleton (μ : Measure X) (lik : D → X → ℝ≥0∞) {A : Set X}
    (hA : MeasurableSet A) (x : D) :
    jointLaw μ lik (A ×ˢ {x}) = ∫⁻ t in A, lik x t ∂μ := by
  rw [jointLaw_prod μ lik hA, Finset.sum_eq_single x]
  · rw [Set.indicator_of_mem (Set.mem_singleton x)]
  · intro y _ hy; rw [Set.indicator_of_notMem hy]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- The probability of the data `x` is its evidence. -/
theorem jointLaw_univ_singleton (μ : Measure X) (lik : D → X → ℝ≥0∞) (x : D) :
    jointLaw μ lik (Set.univ ×ˢ {x}) = evidence μ lik x := by
  rw [jointLaw_prod_singleton μ lik MeasurableSet.univ, Measure.restrict_univ, evidence]

/-- **The evidences sum to `1`.** -/
theorem sum_evidence {μ : Measure X} [IsProbabilityMeasure μ] {lik : D → X → ℝ≥0∞}
    (hlik : ∀ x, AEMeasurable (lik x) μ) (hsum : ∀ᵐ t ∂μ, ∑ x, lik x t = 1) :
    ∑ x, evidence μ lik x = 1 := by
  unfold evidence
  rw [← lintegral_finsetSum' _ fun x _ => hlik x, lintegral_congr_ae hsum, lintegral_one,
    measure_univ]

theorem isProbabilityMeasure_jointLaw {μ : Measure X} [IsProbabilityMeasure μ]
    {lik : D → X → ℝ≥0∞} (hlik : ∀ x, AEMeasurable (lik x) μ)
    (hsum : ∀ᵐ t ∂μ, ∑ x, lik x t = 1) : IsProbabilityMeasure (jointLaw μ lik) := by
  constructor
  rw [← Set.univ_prod_univ, jointLaw_prod μ lik MeasurableSet.univ]
  simp only [Set.indicator_univ, Measure.restrict_univ]
  exact sum_evidence hlik hsum

/-- The posterior given the data `x`: the prior reweighted by the likelihood, over the evidence. -/
noncomputable def posterior (μ : Measure X) (lik : D → X → ℝ≥0∞) (x : D) : Measure X :=
  (evidence μ lik x)⁻¹ • μ.withDensity (lik x)

/-- **Bayes' theorem**: the posterior is the conditional law of the parameter given the data. -/
theorem posterior_eq_cond (μ : Measure X) (lik : D → X → ℝ≥0∞) {A : Set X}
    (hA : MeasurableSet A) (x : D) :
    posterior μ lik x A = jointLaw μ lik (A ×ˢ {x}) / jointLaw μ lik (Set.univ ×ˢ {x}) := by
  rw [jointLaw_prod_singleton μ lik hA, jointLaw_univ_singleton, posterior, smul_apply,
    withDensity_apply _ hA, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The posterior is a probability measure when the data have positive, finite evidence. -/
theorem isProbabilityMeasure_posterior {μ : Measure X} {lik : D → X → ℝ≥0∞} {x : D}
    (h0 : evidence μ lik x ≠ 0) (htop : evidence μ lik x ≠ ∞) :
    IsProbabilityMeasure (posterior μ lik x) := by
  constructor
  rw [posterior, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

/-- **The posterior density.** If the prior is `ν` with density `f`, the posterior given `x` is
`ν` with density `f · lik x` over the evidence. -/
theorem posterior_eq_withDensity {μ ν : Measure X} {f : X → ℝ≥0∞} (hμ : μ = ν.withDensity f)
    (hf : Measurable f) {lik : D → X → ℝ≥0∞} {x : D} (hlik : Measurable (lik x)) :
    posterior μ lik x
      = ν.withDensity fun t => (evidence μ lik x)⁻¹ * (f t * lik x t) := by
  rw [posterior, hμ, ← withDensity_mul ν hf hlik, ← withDensity_smul _ (hf.mul hlik)]
  rfl

end Bayes

/-! ### Felsenstein's likelihood of an alignment -/

section Phylo

variable {S : Type*} [Fintype S] [DecidableEq S] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Felsenstein's likelihood of the alignment `x` (a state at every tip, at each of `m` sites) on
the time-tree `t`, as an extended nonnegative real. -/
noncomputable def seqLik {m : ℕ} (Q : Matrix S S ℝ) (π : S → ℝ) (x : Fin m → ι → S)
    (t : TimeTree ι) : ℝ≥0∞ :=
  ENNReal.ofReal (TimeTree.alignmentLik Q π (fun k => tipIndicator (x k)) t)

theorem measurable_seqLik {m : ℕ} (Q : Matrix S S ℝ) (π : S → ℝ) (x : Fin m → ι → S) :
    Measurable (seqLik Q π x) :=
  ENNReal.measurable_ofReal.comp (TimeTree.measurable_alignmentLik Q π _)

/-- The likelihood of the data at a single site is nonnegative. -/
theorem likelihood_tipIndicator_nonneg {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ0 : ∀ s, 0 ≤ π s) (x : ι → S) (t : TimeTree ι) :
    0 ≤ TimeTree.likelihood Q π (tipIndicator x) t := by
  obtain ⟨o, ho, rfl⟩ := TimeTree.exists_rep t
  rw [TimeTree.likelihood_mk, OrientedTimeTree.likelihood_tipIndicator]
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · exact OrientedTimeTree.labelProb_nonneg hQ hπ0 ho a
  · exact le_rfl

/-- On a time-tree with all the tips, the likelihoods of all the data at a site sum to `1`. -/
theorem sum_likelihood_tipIndicator' {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ1 : ∑ s, π s = 1) {t : TimeTree ι} (ht : t.tips = Finset.univ) :
    ∑ x : ι → S, TimeTree.likelihood Q π (tipIndicator x) t = 1 := by
  obtain ⟨o, ho, rfl⟩ := TimeTree.exists_rep t
  simp only [TimeTree.likelihood_mk]
  exact OrientedTimeTree.sum_likelihood_tipIndicator hQ hπ1 ho ht

/-- **The likelihoods of all the alignments sum to `1`** on a time-tree with all the tips. -/
theorem sum_seqLik {m : ℕ} {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) {t : TimeTree ι} (ht : t.tips = Finset.univ) :
    ∑ x : Fin m → ι → S, seqLik Q π x t = 1 := by
  unfold seqLik TimeTree.alignmentLik
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ =>
    Finset.prod_nonneg fun k _ => likelihood_tipIndicator_nonneg hQ hπ0 (x k) t]
  have e : ∑ x : Fin m → ι → S, ∏ k, TimeTree.likelihood Q π (tipIndicator (x k)) t
      = ∏ _k : Fin m, ∑ x : ι → S, TimeTree.likelihood Q π (tipIndicator x) t := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [e, sum_likelihood_tipIndicator' hQ hπ1 ht, Finset.prod_const_one, ENNReal.ofReal_one]

variable [Nonempty ι] [MeasurableSpace S] [MeasurableSingletonClass S]

theorem ae_sum_seqLik {m : ℕ} {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ) :
    ∀ᵐ t ∂treePrior Λ s t₀, ∑ x : Fin m → ι → S, seqLik Q π x t = 1 := by
  filter_upwards [ae_treePrior (Λ := Λ) s t₀] with t ht
  exact sum_seqLik hQ hπ0 hπ1 ht.1

/-- The joint law of the time-tree, drawn from the coalescent, and the alignment, drawn from the
substitution process on it, is a probability measure. -/
theorem isProbabilityMeasure_jointLaw_treePrior {m : ℕ} {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q)
    {π : S → ℝ} (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ) :
    IsProbabilityMeasure (jointLaw (treePrior Λ s t₀)
      (seqLik Q π : (Fin m → ι → S) → TimeTree ι → ℝ≥0∞)) :=
  isProbabilityMeasure_jointLaw (fun x => (measurable_seqLik Q π x).aemeasurable)
    (ae_sum_seqLik hQ hπ0 hπ1 Λ s t₀)

/-- **The posterior on tree space**, for a constant population size `θ`: the reference measure
`refMeasure s` with density `treeDens θ s t₀ · seqLik / Z`. -/
theorem posterior_treePrior_eq_withDensity {m : ℕ} {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ}
    (hΛ : IsConstRate Λ θ) (s : ι → ℝ) (t₀ : ℝ) (Q : Matrix S S ℝ) (π : S → ℝ)
    (x : Fin m → ι → S) :
    posterior (treePrior Λ s t₀) (seqLik Q π) x
      = (refMeasure s).withDensity fun t =>
          (evidence (treePrior Λ s t₀) (seqLik Q π) x)⁻¹ *
            (treeDens θ s t₀ t * seqLik Q π x t) :=
  posterior_eq_withDensity (treePrior_eq_withDensity hθ hΛ s t₀) (measurable_treeDens θ s t₀)
    (measurable_seqLik Q π x)

/-- **The posterior on tree space, for a varying population size**: the reference measure
`refMeasure s` with density `treeDensOf (varStepDens Λ) s t₀ · seqLik / Z`. -/
theorem posterior_treePrior_eq_withDensity_var {m : ℕ} {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ)
    (s : ι → ℝ) (t₀ : ℝ) (Q : Matrix S S ℝ) (π : S → ℝ) (x : Fin m → ι → S) :
    posterior (treePrior Λ s t₀) (seqLik Q π) x
      = (refMeasure s).withDensity fun t =>
          (evidence (treePrior Λ s t₀) (seqLik Q π) x)⁻¹ *
            (treeDensOf (varStepDens Λ) s t₀ t * seqLik Q π x t) :=
  posterior_eq_withDensity (treePrior_eq_withDensity_var hΛ s t₀)
    (measurable_treeDensOf (fun 𝒜 p => measurable_varStepDens Λ 𝒜 p) s t₀)
    (measurable_seqLik Q π x)

end Phylo

end PhyloLean
