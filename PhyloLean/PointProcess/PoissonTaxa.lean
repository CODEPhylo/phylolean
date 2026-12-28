import PhyloLean.BirthDeath.Forward.FBDTaxaOrigin

/-!
# The Poisson taxa law: taxa sampled by a Poisson process

A taxa law is a law of the number of taxa and their sampling ages (#103). The coalescent on dated
taxa has none: it is given the taxa and their ages. The sampling models proposed for it give it
one, and they have one form: the sampling ages are a Poisson process on a window `[0, T]` with an
intensity `s(t)`, a function of time through the population size. This file has that law for any
measurable intensity.

**The taxa.** A value is a number of taxa `n` and an age for each, `Σ n, Fin n → ℝ`; under the
process the labels are uniformly random. No taxon is a possible value.

**The law.** With `Λ = ∫₀ᵀ s`, the measure at `n` taxa (`poissonTaxaPart`) is `e^{-Λ} / n!` times
the product of the intensity measure over the taxa: the ages have the density
`e^{-Λ} / n! · ∏ᵢ s(tᵢ)` on `[0, T]ⁿ` against Lebesgue measure (`lintegral_poissonTaxaPart`), and
the mass is the Poisson probability `e^{-Λ} Λⁿ / n!` (`poissonTaxaPart_univ`). The sum over the
number of taxa (`poissonTaxaLaw`) is a probability measure when `Λ` is finite
(`isProbabilityMeasure_poissonTaxaLaw`).

The density of the ages in increasing order, the form in which a Poisson process is usually
written, is `e^{-Λ} ∏ᵢ s(tᵢ)`: `n!` times the density here, the number of labellings of the taxa.

| Object | Meaning |
|---|---|
| `sampMeasure s T` | the intensity measure: `s` on `[0, T]` |
| `sampMass s T` | `Λ = ∫₀ᵀ s` |
| `poissonTaxaPart s T n` | the measure of the ages of `n` taxa, labelled uniformly at random |
| `poissonTaxaLaw s T` | **the Poisson taxa law** |

| Theorem | Statement |
|---|---|
| `poissonTaxaPart_univ` | the mass at `n` taxa is `e^{-Λ} Λⁿ / n!` |
| `lintegral_poissonTaxaPart` | **the density of the ages of `n` taxa is `e^{-Λ} / n! · ∏ᵢ s(tᵢ)` on `[0, T]ⁿ`** |
| `lintegral_poissonTaxaLaw` | integrals against the law, number of taxa by number of taxa |
| `poissonTaxaLaw_count` | **the number of taxa is Poisson with mean `Λ`** |
| `isProbabilityMeasure_poissonTaxaLaw` | **the Poisson taxa law is a probability measure**, for `Λ < ∞` |

**The intensities in the literature.**

| Intensity | Source |
|---|---|
| `constIntensity c` | a constant rate of sampling |
| `preferentialIntensity β₀ β₁ N`, `e^{β₀} N(t)^{β₁}` | preferential sampling, Karcher et al. (2016): "an inhomogeneous Poisson process in a fixed sampling window" |
| `epochIntensity β N`, `β(t) N(t)` | the epoch sampling skyline, Parag et al. (2020): a rate `βᵢ Nⱼ`, `β` constant on an epoch |

Each gives a probability measure on a window on which the intensity is bounded
(`isProbabilityMeasure_poissonTaxaLaw_const`, `_preferential`, `_epoch`). The intensity with
covariates of Karcher et al. (2020), `log s = β₀ + β₁ log N + ∑ βₖ fₖ + (∑ δₖ fₖ) log N`, is an
intensity like any other and is not named here.

**Not this law.** The window here is fixed. The sampling likelihoods as written and implemented
integrate the intensity between the youngest and the oldest sample, a window that depends on the
taxa (the exponent of Karcher et al. 2016 runs from the most recent sample; `BNPRSamplingLikelihood`
of BEAST X from the youngest to the oldest tip; Parag et al. 2020 assume no sampling before the
oldest sample). On a window set by the taxa the expression is not the density of this law, and
whether it is the density of a probability law, of which event, is not proved here.
-/

open MeasureTheory Set
open scoped ENNReal Nat

namespace PhyloLean

variable (s : ℝ → ℝ≥0∞) (T : ℝ)

/-- The intensity measure of the sampling: the density `s` on the window `[0, T]`. -/
noncomputable def sampMeasure : Measure ℝ := (volume.restrict (Icc 0 T)).withDensity s

/-- `Λ = ∫₀ᵀ s`, the expected number of taxa. -/
noncomputable def sampMass : ℝ≥0∞ := ∫⁻ t in Icc 0 T, s t

theorem sampMeasure_univ : sampMeasure s T univ = sampMass s T := by
  rw [sampMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, sampMass]

/-- The measure of the ages of `n` taxa sampled by a Poisson process with intensity `s` on
`[0, T]`, the taxa labelled uniformly at random. -/
noncomputable def poissonTaxaPart (n : ℕ) : Measure (Fin n → ℝ) :=
  (ENNReal.ofReal (Real.exp (-(sampMass s T).toReal)) * ((n ! : ℕ) : ℝ≥0∞)⁻¹) •
    Measure.pi fun _ : Fin n => sampMeasure s T

/-- **The Poisson taxa law**: the number of taxa and their ages, sampled by a Poisson process
with intensity `s` on `[0, T]`. -/
noncomputable def poissonTaxaLaw : Measure (Σ n : ℕ, Fin n → ℝ) :=
  Measure.sum fun n => (poissonTaxaPart s T n).map (Sigma.mk n)

variable {s T}

theorem isFiniteMeasure_sampMeasure (hΛ : sampMass s T ≠ ∞) : IsFiniteMeasure (sampMeasure s T) :=
  ⟨by rw [sampMeasure_univ]; exact lt_top_iff_ne_top.2 hΛ⟩

/-- The mass at `n` taxa is the Poisson probability `e^{-Λ} Λⁿ / n!`. -/
theorem poissonTaxaPart_univ (hΛ : sampMass s T ≠ ∞) (n : ℕ) :
    poissonTaxaPart s T n univ
      = ENNReal.ofReal (Real.exp (-(sampMass s T).toReal) * (sampMass s T).toReal ^ n / (n ! : ℝ)) := by
  have := isFiniteMeasure_sampMeasure hΛ
  rw [poissonTaxaPart, smul_apply, smul_eq_mul, Measure.pi_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, sampMeasure_univ]
  have hL : sampMass s T = ENNReal.ofReal (sampMass s T).toReal := (ENNReal.ofReal_toReal hΛ).symm
  have hf : (0 : ℝ) < (n ! : ℝ) := by positivity
  rw [mul_div_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_div_of_pos hf,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← hL, ENNReal.ofReal_natCast, div_eq_mul_inv]
  ring

/-- **The density of the ages of `n` taxa**: `e^{-Λ} / n! · ∏ᵢ s(tᵢ)` on `[0, T]ⁿ`, against
Lebesgue measure. -/
theorem lintegral_poissonTaxaPart (hs : Measurable s) (hΛ : sampMass s T ≠ ∞) (n : ℕ) {G : (Fin n → ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ t, G t ∂poissonTaxaPart s T n
      = ENNReal.ofReal (Real.exp (-(sampMass s T).toReal)) * ((n ! : ℕ) : ℝ≥0∞)⁻¹ *
          ∫⁻ t in univ.pi fun _ : Fin n => Icc (0 : ℝ) T, (∏ i, s (t i)) * G t := by
  have hprod : Measurable fun t : Fin n → ℝ => ∏ i, s (t i) :=
    Finset.measurable_prod _ fun i _ => hs.comp (measurable_pi_apply i)
  have hfin : IsFiniteMeasure ((volume.restrict (Icc 0 T)).withDensity s) :=
    isFiniteMeasure_sampMeasure hΛ
  rw [poissonTaxaPart, lintegral_smul_measure, smul_eq_mul]
  congr 1
  simp only [sampMeasure]
  rw [pi_withDensity' (volume.restrict (Icc 0 T)) hs,
    lintegral_withDensity_eq_lintegral_mul _ hprod hG, volume_pi, Measure.restrict_pi_pi]
  rfl

/-- Integrals against the Poisson taxa law. -/
theorem lintegral_poissonTaxaLaw (G : (Σ n : ℕ, Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ x, G x ∂poissonTaxaLaw s T = ∑' n, ∫⁻ t, G ⟨n, t⟩ ∂poissonTaxaPart s T n := by
  rw [poissonTaxaLaw, lintegral_sum_measure]
  exact tsum_congr fun n => (measurableEmbedding_sigmaMk n).lintegral_map _

/-- **The number of taxa is Poisson with mean `Λ`.** -/
theorem poissonTaxaLaw_count (hΛ : sampMass s T ≠ ∞) (n : ℕ) :
    poissonTaxaLaw s T {x | x.1 = n}
      = ENNReal.ofReal (Real.exp (-(sampMass s T).toReal) * (sampMass s T).toReal ^ n / (n ! : ℝ)) := by
  have hS : MeasurableSet {x : Σ n : ℕ, Fin n → ℝ | x.1 = n} := by
    have : {x : Σ n : ℕ, Fin n → ℝ | x.1 = n} = range (Sigma.mk n) := by
      ext ⟨k, t⟩
      constructor
      · rintro (rfl : k = n); exact ⟨t, rfl⟩
      · rintro ⟨t', h⟩; exact (congrArg Sigma.fst h).symm
    rw [this]
    exact (measurableEmbedding_sigmaMk n).measurableSet_range
  rw [← lintegral_indicator_one hS, lintegral_poissonTaxaLaw,
    tsum_eq_single n fun k hk => by
      have : ∀ t : Fin k → ℝ, ({x : Σ n : ℕ, Fin n → ℝ | x.1 = n}.indicator 1 ⟨k, t⟩ : ℝ≥0∞) = 0 :=
        fun t => indicator_of_notMem (by simpa using hk) _
      simp [this]]
  have : ∀ t : Fin n → ℝ, ({x : Σ n : ℕ, Fin n → ℝ | x.1 = n}.indicator 1 ⟨n, t⟩ : ℝ≥0∞) = 1 :=
    fun t => indicator_of_mem (by simp) _
  simp only [this, lintegral_one]
  exact poissonTaxaPart_univ hΛ n

/-- **The Poisson taxa law is a probability measure**, when the expected number of taxa is
finite. -/
theorem isProbabilityMeasure_poissonTaxaLaw (hΛ : sampMass s T ≠ ∞) :
    IsProbabilityMeasure (poissonTaxaLaw s T) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_poissonTaxaLaw (fun _ => 1)]
  simp only [lintegral_one, poissonTaxaPart_univ hΛ]
  set L := (sampMass s T).toReal
  have hsum : HasSum (fun n : ℕ => Real.exp (-L) * L ^ n / (n ! : ℝ)) 1 := by
    have h := (NormedSpace.expSeries_div_hasSum_exp L).mul_left (Real.exp (-L))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    simpa [mul_div_assoc] using h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

/-! ### The intensities in the literature -/

/-- An intensity bounded on the window has a finite expected number of taxa. -/
theorem sampMass_ne_top_of_le {c : ℝ≥0∞} (hc : c ≠ ∞) (h : ∀ t ∈ Icc 0 T, s t ≤ c) :
    sampMass s T ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Icc h)
  rw [setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top

/-- A constant intensity `c`: the taxa are sampled at a constant rate, whatever the population. -/
noncomputable def constIntensity (c : ℝ) : ℝ → ℝ≥0∞ := fun _ => ENNReal.ofReal c

/-- **Preferential sampling** (Karcher et al. 2016): the intensity `e^{β₀} N(t)^{β₁}`, a power of
the population size. `β₁ = 0` is a constant intensity, and `β₁ = 1` an intensity proportional to
the population size. -/
noncomputable def preferentialIntensity (β₀ β₁ : ℝ) (N : ℝ → ℝ) : ℝ → ℝ≥0∞ :=
  fun t => ENNReal.ofReal (Real.exp β₀ * N t ^ β₁)

/-- **The epoch sampling skyline** (Parag et al. 2020): the intensity `β(t) N(t)`, proportional to
the population size with a proportion `β` that is constant on each epoch. -/
noncomputable def epochIntensity (β N : ℝ → ℝ) : ℝ → ℝ≥0∞ :=
  fun t => ENNReal.ofReal (β t * N t)

theorem measurable_constIntensity (c : ℝ) : Measurable (constIntensity c) := measurable_const

theorem measurable_preferentialIntensity (β₀ β₁ : ℝ) {N : ℝ → ℝ} (hN : Measurable N) :
    Measurable (preferentialIntensity β₀ β₁ N) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul (hN.pow_const β₁))

theorem measurable_epochIntensity {β N : ℝ → ℝ} (hβ : Measurable β) (hN : Measurable N) :
    Measurable (epochIntensity β N) :=
  ENNReal.measurable_ofReal.comp (hβ.mul hN)

/-- With no dependence on the population size, preferential sampling is a constant intensity. -/
theorem preferentialIntensity_zero (β₀ : ℝ) (N : ℝ → ℝ) :
    preferentialIntensity β₀ 0 N = constIntensity (Real.exp β₀) := by
  funext t
  simp [preferentialIntensity, constIntensity]

/-- At `β₁ = 1`, preferential sampling is the epoch sampling skyline with one epoch. -/
theorem preferentialIntensity_one (β₀ : ℝ) (N : ℝ → ℝ) :
    preferentialIntensity β₀ 1 N = epochIntensity (fun _ => Real.exp β₀) N := by
  funext t
  simp [preferentialIntensity, epochIntensity]

/-- The expected number of taxa at a constant intensity: `c T`. -/
theorem sampMass_constIntensity (c : ℝ) (T : ℝ) :
    sampMass (constIntensity c) T = ENNReal.ofReal c * ENNReal.ofReal T := by
  unfold sampMass constIntensity
  rw [setLIntegral_const, Real.volume_Icc, sub_zero]

/-- **The Poisson taxa law at a constant intensity is a probability measure.** -/
theorem isProbabilityMeasure_poissonTaxaLaw_const (c T : ℝ) :
    IsProbabilityMeasure (poissonTaxaLaw (constIntensity c) T) :=
  isProbabilityMeasure_poissonTaxaLaw
    (by rw [sampMass_constIntensity]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

/-- **The Poisson taxa law of preferential sampling is a probability measure**, for a population
size bounded above and below on the window: `a ≤ N(t) ≤ b` with `0 < a`. -/
theorem isProbabilityMeasure_poissonTaxaLaw_preferential (β₀ β₁ : ℝ) {N : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hN : ∀ t ∈ Icc 0 T, a ≤ N t ∧ N t ≤ b) :
    IsProbabilityMeasure (poissonTaxaLaw (preferentialIntensity β₀ β₁ N) T) := by
  refine isProbabilityMeasure_poissonTaxaLaw (sampMass_ne_top_of_le
    (c := ENNReal.ofReal (Real.exp β₀ * max (a ^ β₁) (b ^ β₁))) ENNReal.ofReal_ne_top fun t ht => ?_)
  obtain ⟨h1, h2⟩ := hN t ht
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rcases le_total 0 β₁ with hβ | hβ
  · exact (Real.rpow_le_rpow (ha.le.trans h1) h2 hβ).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha h1 hβ).trans (le_max_left _ _)

/-- **The Poisson taxa law of the epoch sampling skyline is a probability measure**, for a
proportion and a population size bounded on the window. -/
theorem isProbabilityMeasure_poissonTaxaLaw_epoch {β N : ℝ → ℝ} {b : ℝ}
    (h : ∀ t ∈ Icc 0 T, β t * N t ≤ b) :
    IsProbabilityMeasure (poissonTaxaLaw (epochIntensity β N) T) :=
  isProbabilityMeasure_poissonTaxaLaw (sampMass_ne_top_of_le (c := ENNReal.ofReal b)
    ENNReal.ofReal_ne_top fun t ht => ENNReal.ofReal_le_ofReal (h t ht))

end PhyloLean
