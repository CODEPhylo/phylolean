import PhyloLean.PointProcess.ArrivalsTaxa

/-!
# The Poisson taxa law given a taxon at the origin

One taxon is at the age `0`, and the others are a Poisson process with intensity `s` on the window
`[0, T]`, the taxa labelled uniformly at random: the Poisson process given a point at `0`, which
for a Poisson process is the process with that point added. The number of taxa is one more than a
Poisson number, so there is always a taxon, the youngest is at the age `0`, and the intensity is
needed on `[0, T]` only.

It is generative: the window is given, and the number of taxa and their ages are drawn. The
arrivals taxa law (`arrivalsTaxaLaw`) starts at the youngest taxon too, and is given the number of
taxa in place of the window.

| Statement | Declaration |
|---|---|
| the measure at `n + 1` taxa: the youngest at `0` with a label uniform at random, the others Poisson | `poissonOriginPart` |
| its density: `e^{-L}/(n+1)! · ∏ s(tᵢ)` over the taxa but the youngest | `lintegral_poissonOriginPart` |
| **the law**, a probability measure for `L < ∞` | `poissonOriginLaw`, `isProbabilityMeasure_poissonOriginLaw` |
| the number of taxa is one more than a Poisson number | `poissonOriginLaw_count` |
| composed with the coalescent, a probability measure | `poissonOriginCoalLaw`, `isProbabilityMeasure_poissonOriginCoalLaw`, `lintegral_poissonOriginCoalLaw` |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat

namespace PhyloLean

variable (s : ℝ → ℝ≥0∞) (T : ℝ)

/-- The measure of the ages of `n + 1` taxa, the youngest at the age `0` with a label uniform at
random and the other `n` sampled by a Poisson process with intensity `s` on `[0, T]`. -/
noncomputable def poissonOriginPart (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (n + 1), (poissonTaxaPart s T n).map (j.insertNth 0)

/-- **The Poisson taxa law given a taxon at the origin**: a taxon at the age `0` and the others a
Poisson process on `[0, T]`, the taxa labelled uniformly at random. The value `⟨n, t⟩` is `n + 1`
taxa with the ages `t`. -/
noncomputable def poissonOriginLaw : Measure (Σ n : ℕ, Fin (n + 1) → ℝ) :=
  Measure.sum fun n => (poissonOriginPart s T n).map (Sigma.mk n)

variable {s T}

/-- An integral against the measure at `n + 1` taxa: the mean over the label of the youngest of
the integral over the ages of the others. -/
theorem lintegral_poissonOriginPart' (n : ℕ) {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t ∂poissonOriginPart s T n
      = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : Fin (n + 1), ∫⁻ v, F (j.insertNth 0 v) ∂poissonTaxaPart s T n := by
  rw [poissonOriginPart, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
  congr 1
  exact Finset.sum_congr rfl fun j _ => lintegral_map hF (measurable_insertNth j 0)

/-- **The density at `n + 1` taxa**: `e^{-L}/(n+1)! · ∏ᵢ s(tᵢ)` over the taxa but the youngest, on
`[0, T]^n`, summed over the label of the youngest. -/
theorem lintegral_poissonOriginPart (hs : Measurable s) (hΛ : sampMass s T ≠ ∞) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t ∂poissonOriginPart s T n
      = ENNReal.ofReal (Real.exp (-(sampMass s T).toReal)) * (((n + 1) ! : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ j : Fin (n + 1), ∫⁻ v in univ.pi fun _ : Fin n => Icc (0 : ℝ) T,
            (∏ i, s (v i)) * F (j.insertNth 0 v) := by
  rw [lintegral_poissonOriginPart' n hF]
  have h : ∀ j : Fin (n + 1), ∫⁻ v, F (j.insertNth 0 v) ∂poissonTaxaPart s T n
      = ENNReal.ofReal (Real.exp (-(sampMass s T).toReal)) * ((n ! : ℕ) : ℝ≥0∞)⁻¹ *
          ∫⁻ v in univ.pi fun _ : Fin n => Icc (0 : ℝ) T, (∏ i, s (v i)) * F (j.insertNth 0 v) :=
    fun j => lintegral_poissonTaxaPart hs hΛ n (hF.comp (measurable_insertNth j 0))
  simp only [h]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
  ring

theorem poissonOriginPart_univ (n : ℕ) :
    poissonOriginPart s T n univ = poissonTaxaPart s T n univ := by
  rw [← lintegral_one, lintegral_poissonOriginPart' n measurable_const]
  simp only [lintegral_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]

/-- Integrals against the law. -/
theorem lintegral_poissonOriginLaw (G : (Σ n : ℕ, Fin (n + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ x, G x ∂poissonOriginLaw s T = ∑' n, ∫⁻ t, G ⟨n, t⟩ ∂poissonOriginPart s T n := by
  rw [poissonOriginLaw, lintegral_sum_measure]
  exact tsum_congr fun n => (measurableEmbedding_sigmaMk n).lintegral_map _

/-- The law is a probability measure when the expected number of further taxa is finite. -/
theorem isProbabilityMeasure_poissonOriginLaw (hΛ : sampMass s T ≠ ∞) :
    IsProbabilityMeasure (poissonOriginLaw s T) := by
  refine ⟨?_⟩
  have h1 := (isProbabilityMeasure_poissonTaxaLaw hΛ).measure_univ
  rw [← lintegral_one, lintegral_poissonTaxaLaw (fun _ => 1)] at h1
  rw [← lintegral_one, lintegral_poissonOriginLaw (fun _ => 1)]
  simp only [lintegral_one] at h1 ⊢
  simpa only [poissonOriginPart_univ] using h1

/-- **The number of taxa is one more than a Poisson number**: `n + 1` taxa have the probability
`e^{-L} Lⁿ / n!`. -/
theorem poissonOriginLaw_count (hΛ : sampMass s T ≠ ∞) (n : ℕ) :
    poissonOriginLaw s T {x | x.1 = n}
      = ENNReal.ofReal (Real.exp (-(sampMass s T).toReal) * (sampMass s T).toReal ^ n / (n ! : ℝ)) := by
  have hS : MeasurableSet {x : Σ n : ℕ, Fin (n + 1) → ℝ | x.1 = n} := by
    have : {x : Σ n : ℕ, Fin (n + 1) → ℝ | x.1 = n} = range (Sigma.mk n) := by
      ext ⟨k, t⟩
      constructor
      · rintro (rfl : k = n); exact ⟨t, rfl⟩
      · rintro ⟨t', h⟩; exact (congrArg Sigma.fst h).symm
    rw [this]; exact (measurableEmbedding_sigmaMk n).measurableSet_range
  rw [← lintegral_indicator_one hS, lintegral_poissonOriginLaw]
  show ∑' k, ∫⁻ t, ({x : Σ n : ℕ, Fin (n + 1) → ℝ | x.1 = n}).indicator (fun _ => (1 : ℝ≥0∞)) ⟨k, t⟩
    ∂poissonOriginPart s T k = _
  rw [tsum_eq_single n]
  · have : (fun t : Fin (n + 1) → ℝ =>
        ({x : Σ n : ℕ, Fin (n + 1) → ℝ | x.1 = n}).indicator (fun _ => (1 : ℝ≥0∞)) ⟨n, t⟩) = fun _ => 1 := by
      funext t; simp
    rw [this, lintegral_one, poissonOriginPart_univ, poissonTaxaPart_univ hΛ]
  · intro k hk
    have : (fun t : Fin (k + 1) → ℝ =>
        ({x : Σ n : ℕ, Fin (n + 1) → ℝ | x.1 = n}).indicator (fun _ => (1 : ℝ≥0∞)) ⟨k, t⟩) = fun _ => 0 := by
      funext t; simp [hk]
    rw [this, lintegral_zero]

/-! ### Composed with the coalescent -/

variable (s T) (Λ : ℝ ≃o ℝ)

/-- **The coalescent of taxa sampled by a Poisson process back from a taxon at the origin**: the
law of the number of taxa, their ages and the tree. -/
noncomputable def poissonOriginCoalLaw :
    Measure (Σ n : ℕ, (Fin (n + 1) → ℝ) × TimeTree (Fin (n + 1))) :=
  Measure.sum fun n => ((poissonOriginPart s T n) ⊗ₘ treePriorKernel Λ 0).map (Sigma.mk n)

variable {s T}

theorem isFiniteMeasure_poissonOriginPart (hΛ : sampMass s T ≠ ∞) (n : ℕ) :
    IsFiniteMeasure (poissonOriginPart s T n) :=
  ⟨by rw [poissonOriginPart_univ, poissonTaxaPart_univ hΛ]; exact ENNReal.ofReal_lt_top⟩

/-- **The law is the taxa law composed with the coalescent**: an integral against it is the
integral over the taxa under the Poisson taxa law given a taxon at the origin of the integral
against the coalescent of those dated taxa. -/
theorem lintegral_poissonOriginCoalLaw (hΛ : sampMass s T ≠ ∞)
    {F : (Σ n : ℕ, (Fin (n + 1) → ℝ) × TimeTree (Fin (n + 1))) → ℝ≥0∞}
    (hF : ∀ n, Measurable fun y => F ⟨n, y⟩) :
    ∫⁻ x, F x ∂poissonOriginCoalLaw s T Λ
      = ∑' n, ∫⁻ a, ∫⁻ t, F ⟨n, (a, t)⟩ ∂treePrior Λ a 0 ∂poissonOriginPart s T n := by
  rw [poissonOriginCoalLaw, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  have := isFiniteMeasure_poissonOriginPart hΛ n
  rw [(measurableEmbedding_sigmaMk n).lintegral_map, Measure.lintegral_compProd (hF n)]
  rfl

theorem isProbabilityMeasure_poissonOriginCoalLaw (hΛ : sampMass s T ≠ ∞) :
    IsProbabilityMeasure (poissonOriginCoalLaw s T Λ) := by
  refine ⟨?_⟩
  have h1 := (isProbabilityMeasure_poissonOriginLaw hΛ).measure_univ
  rw [← lintegral_one, lintegral_poissonOriginLaw (fun _ => 1)] at h1
  rw [← lintegral_one, lintegral_poissonOriginCoalLaw Λ hΛ fun _ => measurable_const]
  simpa only [lintegral_one, measure_univ] using h1

end PhyloLean
