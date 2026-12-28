import PhyloLean.PointProcess.PoissonTaxa
import PhyloLean.Coalescent.TreeLaw
import PhyloLean.Coalescent.Measurability

/-!
# The coalescent of taxa sampled by a Poisson process

The Poisson taxa law (`poissonTaxaLaw`) composed with the coalescent: the number of taxa and their
ages are a Poisson process with intensity `s` on the window `[0, T]`, the taxa labelled uniformly
at random, and given the taxa and their ages the tree is the coalescent of those dated taxa
(`treePrior`), for any time change `Λ`, that is any population history.

A tree has at least one taxon, and the Poisson process leaves none with probability `e^{-L}`,
`L = ∫₀ᵀ s`. The law here is given at least one taxon: a value is the number of taxa less one, their
ages and the tree, in `Σ n, (Fin (n + 1) → ℝ) × TimeTree (Fin (n + 1))`.

| Statement | Declaration |
|---|---|
| the coalescent is measurable in the ages of the taxa, a Markov kernel | `measurable_treePrior`, `treePriorKernel` |
| the measure at `n + 1` taxa: the Poisson measure of the ages, then the coalescent | `poissonCoalPart` |
| the measure of the taxa and the tree, with the mass `1 - e^{-L}` | `poissonCoalMeasure`, `poissonCoalMeasure_univ` |
| **the law**, a probability measure for `0 < L < ∞` | `poissonCoalLaw`, `isProbabilityMeasure_poissonCoalLaw` |
| an integral against it: over the taxa under the Poisson measure, of the integral against the coalescent | `lintegral_poissonCoalLaw` |
| its law of the taxa is the Poisson taxa law given at least one taxon | `lintegral_poissonCoalLaw_taxa` |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat

namespace PhyloLean

section Kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem measurable_startGen : Measurable (startGen : (ι → ℝ) → Gen ι) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  unfold startGen
  by_cases h : i = j
  · simpa [h] using measurable_pi_apply j
  · simp [h]

variable [Nonempty ι]

/-- The coalescent of dated taxa is measurable in their ages. -/
theorem measurable_treePrior (Λ : ℝ ≃o ℝ) (t₀ : ℝ) :
    Measurable fun s : ι → ℝ => treePrior Λ s t₀ := by
  have hf : Measurable fun x : (ι → ℝ) × (Fin (Fintype.card ι - 1) → Sym2 (Finset ι) → ℝ) =>
      treeOfGen (run Λ (Fintype.card ι - 1) (singletons ι) (startGen x.1) t₀ x.2) :=
    measurable_treeOfGen.comp ((measurable_run Λ _ _).comp
      ((measurable_startGen.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))
  have e : (fun s : ι → ℝ => treePrior Λ s t₀) = fun s =>
      ((Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι))).map (Prod.mk s)).map
        fun x : (ι → ℝ) × (Fin (Fintype.card ι - 1) → Sym2 (Finset ι) → ℝ) =>
          treeOfGen (run Λ (Fintype.card ι - 1) (singletons ι) (startGen x.1) t₀ x.2) := by
    funext s
    rw [Measure.map_map hf measurable_prodMk_left, treePrior, prior, coal,
      Measure.map_map measurable_treeOfGen (measurable_run_clocks Λ _ _ _ _)]
    rfl
  rw [e]
  exact (Measure.measurable_map _ hf).comp Measurable.map_prodMk_left

/-- The coalescent as a kernel from the ages of the taxa to the tree. -/
noncomputable def treePriorKernel (Λ : ℝ ≃o ℝ) (t₀ : ℝ) : Kernel (ι → ℝ) (TimeTree ι) :=
  ⟨fun s => treePrior Λ s t₀, measurable_treePrior Λ t₀⟩

@[simp] theorem treePriorKernel_apply (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (s : ι → ℝ) :
    treePriorKernel Λ t₀ s = treePrior Λ s t₀ := rfl

instance (Λ : ℝ ≃o ℝ) (t₀ : ℝ) : IsMarkovKernel (treePriorKernel (ι := ι) Λ t₀) :=
  ⟨fun s => by rw [treePriorKernel_apply]; infer_instance⟩

end Kernel

variable (s : ℝ → ℝ≥0∞) (T : ℝ) (Λ : ℝ ≃o ℝ)

/-- The measure of the ages of `n + 1` taxa sampled by a Poisson process and their coalescent
tree. -/
noncomputable def poissonCoalPart (n : ℕ) : Measure ((Fin (n + 1) → ℝ) × TimeTree (Fin (n + 1))) :=
  poissonTaxaPart s T (n + 1) ⊗ₘ treePriorKernel Λ 0

/-- The measure of the taxa, their ages and their coalescent tree, at least one taxon sampled. -/
noncomputable def poissonCoalMeasure :
    Measure (Σ n : ℕ, (Fin (n + 1) → ℝ) × TimeTree (Fin (n + 1))) :=
  Measure.sum fun n => (poissonCoalPart s T Λ n).map (Sigma.mk n)

/-- **The coalescent of taxa sampled by a Poisson process**, given at least one taxon: the Poisson
taxa law composed with the coalescent of the dated taxa. -/
noncomputable def poissonCoalLaw : Measure (Σ n : ℕ, (Fin (n + 1) → ℝ) × TimeTree (Fin (n + 1))) :=
  (poissonCoalMeasure s T Λ univ)⁻¹ • poissonCoalMeasure s T Λ

variable {s T}

theorem isFiniteMeasure_poissonTaxaPart (hΛ : sampMass s T ≠ ∞) (n : ℕ) :
    IsFiniteMeasure (poissonTaxaPart s T n) :=
  ⟨by rw [poissonTaxaPart_univ hΛ]; exact ENNReal.ofReal_lt_top⟩

theorem lintegral_poissonCoalPart (hΛ : sampMass s T ≠ ∞) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) × TimeTree (Fin (n + 1)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂poissonCoalPart s T Λ n
      = ∫⁻ a, ∫⁻ t, F (a, t) ∂treePrior Λ a 0 ∂poissonTaxaPart s T (n + 1) := by
  have := isFiniteMeasure_poissonTaxaPart hΛ (n + 1)
  rw [poissonCoalPart, Measure.lintegral_compProd hF]
  rfl

/-- An integral against the measure: the sum over the number of taxa of the integral over their
ages under the Poisson measure of the integral against the coalescent of those dated taxa. -/
theorem lintegral_poissonCoalMeasure (hΛ : sampMass s T ≠ ∞)
    {F : (Σ n : ℕ, (Fin (n + 1) → ℝ) × TimeTree (Fin (n + 1))) → ℝ≥0∞}
    (hF : ∀ n, Measurable fun y => F ⟨n, y⟩) :
    ∫⁻ x, F x ∂poissonCoalMeasure s T Λ
      = ∑' n, ∫⁻ a, ∫⁻ t, F ⟨n, (a, t)⟩ ∂treePrior Λ a 0 ∂poissonTaxaPart s T (n + 1) := by
  rw [poissonCoalMeasure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [(measurableEmbedding_sigmaMk n).lintegral_map, lintegral_poissonCoalPart Λ hΛ n (hF n)]

/-- The mass of the measure is the probability of at least one taxon, `1 - e^{-L}`. -/
theorem poissonCoalMeasure_univ (hΛ : sampMass s T ≠ ∞) :
    poissonCoalMeasure s T Λ univ = 1 - ENNReal.ofReal (Real.exp (-(sampMass s T).toReal)) := by
  rw [← lintegral_one, lintegral_poissonCoalMeasure Λ hΛ fun _ => measurable_const]
  simp only [lintegral_one, measure_univ]
  have h1 := (isProbabilityMeasure_poissonTaxaLaw hΛ).measure_univ
  rw [← lintegral_one, lintegral_poissonTaxaLaw (fun _ => 1)] at h1
  simp only [lintegral_one] at h1
  rw [tsum_eq_zero_add' CompleteLattice.summable] at h1
  have h0 : poissonTaxaPart s T 0 univ = ENNReal.ofReal (Real.exp (-(sampMass s T).toReal)) := by
    rw [poissonTaxaPart_univ hΛ]; simp
  rw [h0] at h1
  exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top (by rw [add_comm]; exact h1)

theorem poissonCoalMeasure_univ_ne_zero (hΛ : sampMass s T ≠ ∞) (h0 : sampMass s T ≠ 0) :
    poissonCoalMeasure s T Λ univ ≠ 0 := by
  rw [poissonCoalMeasure_univ Λ hΛ]
  refine (tsub_pos_of_lt ?_).ne'
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
  rw [Real.exp_lt_one_iff, neg_lt_zero]
  exact ENNReal.toReal_pos h0 hΛ

theorem poissonCoalMeasure_univ_ne_top (hΛ : sampMass s T ≠ ∞) :
    poissonCoalMeasure s T Λ univ ≠ ∞ := by
  rw [poissonCoalMeasure_univ Λ hΛ]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self

/-- The law is a probability measure when the expected number of taxa is positive and finite. -/
theorem isProbabilityMeasure_poissonCoalLaw (hΛ : sampMass s T ≠ ∞) (h0 : sampMass s T ≠ 0) :
    IsProbabilityMeasure (poissonCoalLaw s T Λ) :=
  ⟨by rw [poissonCoalLaw, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (poissonCoalMeasure_univ_ne_zero Λ hΛ h0)
      (poissonCoalMeasure_univ_ne_top Λ hΛ)]⟩

/-- **The law is the Poisson taxa law composed with the coalescent**: an integral against it is
the integral over the number of taxa and their ages, under the Poisson measure divided by the
probability `1 - e^{-L}` of at least one taxon, of the integral against the coalescent of those
dated taxa. -/
theorem lintegral_poissonCoalLaw (hΛ : sampMass s T ≠ ∞)
    {F : (Σ n : ℕ, (Fin (n + 1) → ℝ) × TimeTree (Fin (n + 1))) → ℝ≥0∞}
    (hF : ∀ n, Measurable fun y => F ⟨n, y⟩) :
    ∫⁻ x, F x ∂poissonCoalLaw s T Λ
      = (1 - ENNReal.ofReal (Real.exp (-(sampMass s T).toReal)))⁻¹ *
          ∑' n, ∫⁻ a, ∫⁻ t, F ⟨n, (a, t)⟩ ∂treePrior Λ a 0 ∂poissonTaxaPart s T (n + 1) := by
  rw [poissonCoalLaw, lintegral_smul_measure, smul_eq_mul, poissonCoalMeasure_univ Λ hΛ,
    lintegral_poissonCoalMeasure Λ hΛ hF]

/-- The law of the taxa under it is the Poisson taxa law given at least one taxon, whatever the
population history. -/
theorem lintegral_poissonCoalLaw_taxa (hΛ : sampMass s T ≠ ∞)
    {G : (Σ n : ℕ, Fin (n + 1) → ℝ) → ℝ≥0∞} (hG : ∀ n, Measurable fun a => G ⟨n, a⟩) :
    ∫⁻ x, G ⟨x.1, x.2.1⟩ ∂poissonCoalLaw s T Λ
      = (1 - ENNReal.ofReal (Real.exp (-(sampMass s T).toReal)))⁻¹ *
          ∑' n, ∫⁻ a, G ⟨n, a⟩ ∂poissonTaxaPart s T (n + 1) := by
  rw [lintegral_poissonCoalLaw Λ hΛ (F := fun x => G ⟨x.1, x.2.1⟩)
    fun n => (hG n).comp measurable_fst]
  simp only [lintegral_const, measure_univ, mul_one]

end PhyloLean
