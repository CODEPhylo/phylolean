import PhyloLean.Cites
import PhyloLean.Coalescent.VaryingDensity

/-!
# Population functions

PhyloSpec's population functions give the population size `N(u)` at each age `u ≥ 0` (the height
above the present). Pairs of lineages coalesce at rate `1 / N(u)`, so a population function means
the coalescent with the intensity `I(t) = ∫₀ᵗ du / N(u)` as its time change (`VaryingDensity.lean`).

A `SizeFun` is a size with the local properties that make the intensity continuous and strictly
increasing, with derivative `1 / N` outside a countable set: measurable, bounded below by a
positive constant on each `[0, T]`, continuous at all but countably many ages. Below `0` the size is
taken to be `N(0)`, which changes nothing for samples at ages `≥ 0`. A `PopFun` is a `SizeFun` whose
intensity also diverges, `I(t) → ∞`: exactly what makes it an order isomorphism of `ℝ`
(`PopFun.timeChange`), the time change of a coalescent in which every pair coalesces eventually.
Griffiths and Tavaré (1994, p. 404) assume `Λ(∞) = ∞` so that the sample traces back to a common
ancestor with probability one (here `popNorm_popFun`); the converse, that a bounded intensity leaves
the coalescent incomplete with positive probability, is `popNorm_lt_one`.
A `SizeFun` whose intensity stays bounded gives a coalescent that may never complete; its
conditioning on completion is in `PopulationDensity.lean`.

PhyloSpec's population functions, with their sizes at the age `u`:

| PhyloSpec | Here | `N(u)` |
|---|---|---|
| `constantPopulationFunction(populationSize)` | `constant θ` | `θ` |
| `exponentialPopulationFunction(populationSize, growthRate)` | `exponential N₀ g` | `N₀ e^{-g u}` |
| `exponentialPopulationFunction(…, ancestralPopulationSize)` | `exponentialAsym N₀ g N_A` | `N_A + (N₀ - N_A) e^{-g u}` |
| `logisticPopulationFunction(inflectionAge, carryingCapacity, growthRate)` | `logistic t₅₀ K g` | `K / (1 + e^{g (u - t₅₀)})` |
| `expansionPopulationFunction(populationSize, growthRate, transitionAge)` | `expansion N_C g x` | `N_C e^{-g (u - x)⁺}` |
| `expansionPopulationFunction(…, ancestralPopulationSize)` | `exponentialPlateauAsym N_C g x N_A` | `N_A + (N_C - N_A) e^{-g (u - x)⁺}` |
| `compoundPopulationFunction(functions, changeTimes)` | `compound f c` | `f_i(u)` on the `i`-th epoch, `i` the number of change times `≤ u` |
| `SkylineCoalescent(populationSizes, changeTimes)` | `skyline θ c` | `θ_i` on the `i`-th epoch |

The `SizeFun` versions take any real growth rate (with `g ≥ 0` or `N_A ≤ N₀` when there is an
ancestral size, see below); the `PopFun` versions need the intensity to diverge: `g ≥ 0` for the
exponential and exponential-plateau sizes, any `g` for the logistic (`N ≤ K`), and for a compound the oldest
piece (`compound_tendsto_iff`): a negative growth rate is harmless in an epoch that an older one
follows. The pieces of a compound are evaluated at the age itself, not shifted to the start of their
epoch.

**Negative growth rates.** With `g < 0` an exponential size gives no coalescent that completes.
Without an ancestral size, or with `N_A < N₀`, the intensity stays bounded
(`intensity_exponential_lt_of_neg`, `intensity_exponentialAsym_le_of_neg`), so there is no `PopFun`
and no time change `ℝ ≃o ℝ` with this size (`not_tendsto_intensity_exponential_neg`,
`not_exists_popFun_exponential_neg`, `not_exists_orderIso_exponential_neg`): two lineages fail to
coalesce with probability `exp(-1 / (|g| N₀)) > 0` (`expMeasure_never_coalesce_exponential_neg`).
With `N_A > N₀` the size reaches `0` at a finite age (`exponentialAsym_eq_zero_of_neg`) and is no
size at all (`not_exists_sizeFun_exponentialAsym_neg`). With `N_A = N₀` it is the constant `N₀`.

| Object | Meaning |
|---|---|
| `SizeFun` | a size: measurable, locally bounded below by a positive constant, continuous off a countable set |
| `PopFun` | a `SizeFun` whose intensity diverges |
| `f.rate u` | `1 / N(max u 0)`, the coalescence rate of a pair |
| `f.intensity t` | `∫₀ᵗ f.rate` |
| `PopFun.timeChange f` | the intensity as an order isomorphism of `ℝ` |
| `epoch c u` | the number of change times `c i ≤ u` |

| Theorem | Statement |
|---|---|
| `PopFun.timeChange_apply` | **`f.timeChange t = ∫₀ᵗ du / N(u)` for `t ≥ 0`** |
| `PopFun.exists_deriv_timeChange` | the derivative of the time change is `1 / N` outside a countable set |
| `SizeFun.tendsto_intensity_of_le` | a size bounded above on `[0, ∞)` has a diverging intensity |
| `timeChange_constant` | **the constant size `θ` has the time change `constRate θ`** |
| `integral_inv_exp_size` | `∫₀ᵗ du / (N₀ e^{-g u}) = (e^{g t} - 1) / (g N₀)` for `g ≠ 0` |
| `integral_inv_logistic_size` | `∫₀ᵗ (1 + e^{g (u - t₅₀)}) / K du = (t + (e^{g (t - t₅₀)} - e^{-g t₅₀}) / g) / K` for `g ≠ 0` |
| `SizeFun.compound_tendsto_iff` | **a compound size has a diverging intensity iff its oldest piece does** |
| `not_tendsto_intensity_exponential_neg` | **with `g < 0` the intensity of `N₀ e^{-g u}` does not diverge** |
| `expMeasure_never_coalesce_exponential_neg` | **with `g < 0` two lineages never coalesce with probability `exp(-1 / (|g| N₀))`** |
-/

open MeasureTheory ProbabilityTheory Finset Set Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

/-! ### Sizes -/

/-- A population size at the ages `u ≥ 0`: measurable, bounded below by a positive constant on
each `[0, T]`, and continuous at all but countably many positive ages. -/
structure SizeFun where
  /-- The population size at the age `u ≥ 0`. -/
  N : ℝ → ℝ
  measurable : Measurable N
  bddBelow : ∀ T, ∃ c > 0, ∀ u ∈ Icc (0 : ℝ) T, c ≤ N u
  contOff : ∃ S : Set ℝ, S.Countable ∧ ∀ u, 0 < u → u ∉ S → ContinuousAt N u

namespace SizeFun

variable (f : SizeFun)

/-- The coalescence rate of a pair at the age `u`, `1 / N(u)`, extended below `0` by its value
at `0`. -/
noncomputable def rate (u : ℝ) : ℝ := (f.N (max u 0))⁻¹

theorem rate_of_nonneg {u : ℝ} (hu : 0 ≤ u) : f.rate u = (f.N u)⁻¹ := by
  rw [rate, max_eq_left hu]

theorem rate_of_nonpos {u : ℝ} (hu : u ≤ 0) : f.rate u = (f.N 0)⁻¹ := by
  rw [rate, max_eq_right hu]

theorem N_pos {u : ℝ} (hu : 0 ≤ u) : 0 < f.N u := by
  obtain ⟨c, hc, h⟩ := f.bddBelow u
  exact hc.trans_le (h u ⟨hu, le_rfl⟩)

theorem rate_pos (u : ℝ) : 0 < f.rate u := inv_pos.2 (f.N_pos (le_max_right u 0))

theorem measurable_rate : Measurable f.rate :=
  (f.measurable.comp (measurable_id.max measurable_const)).inv

/-- The rate is bounded on every half-line `(-∞, b]`. -/
theorem exists_rate_le (b : ℝ) : ∃ C, ∀ u ≤ b, f.rate u ≤ C := by
  obtain ⟨c, hc, h⟩ := f.bddBelow (max b 0)
  exact ⟨c⁻¹, fun u hu => inv_anti₀ hc (h _ ⟨le_max_right _ _, max_le_max hu le_rfl⟩)⟩

theorem intervalIntegrable_rate (a b : ℝ) : IntervalIntegrable f.rate volume a b := by
  obtain ⟨C, hC⟩ := f.exists_rate_le (max a b)
  refine (Measure.integrableOn_of_bounded (M := C) (measure_Icc_lt_top (a := min a b)
    (b := max a b)).ne f.measurable_rate.aestronglyMeasurable ?_).intervalIntegrable
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_of_nonneg (f.rate_pos u).le]
  exact hC u hu.2

/-- The intensity `∫₀ᵗ du / N(u)`. -/
noncomputable def intensity (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, f.rate u

theorem intensity_eq {t : ℝ} (ht : 0 ≤ t) : f.intensity t = ∫ u in (0 : ℝ)..t, (f.N u)⁻¹ :=
  intervalIntegral.integral_congr fun u hu => by
    rw [uIcc_of_le ht] at hu
    exact f.rate_of_nonneg hu.1

theorem intensity_of_nonpos {t : ℝ} (ht : t ≤ 0) : f.intensity t = t * (f.N 0)⁻¹ := by
  rw [intensity, intervalIntegral.integral_congr (g := fun _ => (f.N 0)⁻¹) fun u hu => by
    rw [uIcc_of_ge ht] at hu
    exact f.rate_of_nonpos hu.2, intervalIntegral.integral_const, smul_eq_mul, sub_zero]

theorem intensity_sub (a b : ℝ) : f.intensity b - f.intensity a = ∫ u in a..b, f.rate u := by
  rw [intensity, intensity, ← intervalIntegral.integral_add_adjacent_intervals
    (f.intervalIntegrable_rate 0 a) (f.intervalIntegrable_rate a b), add_sub_cancel_left]

theorem strictMono_intensity : StrictMono f.intensity := fun a b hab => by
  rw [← sub_pos, intensity_sub]
  exact intervalIntegral.intervalIntegral_pos_of_pos (f.intervalIntegrable_rate a b) f.rate_pos hab

theorem continuous_intensity : Continuous f.intensity :=
  intervalIntegral.continuous_primitive (fun a b => f.intervalIntegrable_rate a b) 0

theorem measurable_intensity : Measurable f.intensity := f.continuous_intensity.measurable

theorem tendsto_intensity_atBot : Tendsto f.intensity atBot atBot :=
  Tendsto.congr' ((eventually_le_atBot 0).mono fun _ ht => (f.intensity_of_nonpos ht).symm)
    (tendsto_id.atBot_mul_const (inv_pos.2 (f.N_pos le_rfl)))

/-- The rate is continuous outside a countable set. -/
theorem exists_continuousAt_rate :
    ∃ S : Set ℝ, S.Countable ∧ ∀ σ ∉ S, ContinuousAt f.rate σ := by
  obtain ⟨S, hS, hc⟩ := f.contOff
  refine ⟨insert 0 S, hS.insert 0, fun σ hσ => ?_⟩
  rcases lt_trichotomy σ 0 with h | h | h
  · have : f.rate =ᶠ[𝓝 σ] fun _ => (f.N 0)⁻¹ :=
      (eventually_lt_nhds h).mono fun u hu => f.rate_of_nonpos hu.le
    exact continuousAt_const.congr this.symm
  · exact absurd (by rw [h]; exact mem_insert 0 S) hσ
  · have h1 : ContinuousAt (fun u => f.N (max u 0)) σ :=
      ContinuousAt.comp_of_eq (hc σ h fun h' => hσ (mem_insert_of_mem 0 h'))
        (continuous_id.max continuous_const).continuousAt (max_eq_left h.le)
    exact h1.inv₀ (f.N_pos (le_max_right σ 0)).ne'

theorem hasDerivAt_intensity {σ : ℝ} (hσ : ContinuousAt f.rate σ) :
    HasDerivAt f.intensity (f.rate σ) σ :=
  intervalIntegral.integral_hasDerivAt_right (f.intervalIntegrable_rate 0 σ)
    f.measurable_rate.stronglyMeasurable.stronglyMeasurableAtFilter hσ

/-- A size bounded above on `[0, ∞)` has a diverging intensity: `∫₀ᵗ du / N(u) ≥ t / M`. -/
theorem tendsto_intensity_of_le {M : ℝ} (hM : ∀ u, 0 ≤ u → f.N u ≤ M) :
    Tendsto f.intensity atTop atTop := by
  have hM0 : 0 < M := (f.N_pos le_rfl).trans_le (hM 0 le_rfl)
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun t ht => ?_)
    (tendsto_id.atTop_mul_const (inv_pos.2 hM0))
  have h := intervalIntegral.integral_mono_on ht intervalIntegrable_const
    (f.intervalIntegrable_rate 0 t) (f := fun _ => M⁻¹) fun u hu => by
      rw [f.rate_of_nonneg hu.1]
      exact inv_anti₀ (f.N_pos hu.1) (hM u hu.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  exact h

/-- A size that is continuous and positive on `[0, ∞)`. -/
noncomputable def ofContinuous (N : ℝ → ℝ) (hc : Continuous N) (hpos : ∀ u, 0 ≤ u → 0 < N u) :
    SizeFun where
  N := N
  measurable := hc.measurable
  bddBelow T := by
    by_cases hT : 0 ≤ T
    · obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) hc.continuousOn
      exact ⟨N x, hpos x hx.1, fun u hu => isMinOn_iff.1 hmin u hu⟩
    · exact ⟨1, one_pos, fun u hu => absurd (hu.1.trans hu.2) hT⟩
  contOff := ⟨∅, countable_empty, fun _ _ _ => hc.continuousAt⟩

@[simp] theorem ofContinuous_N (N : ℝ → ℝ) (hc : Continuous N) (hpos : ∀ u, 0 ≤ u → 0 < N u) :
    (ofContinuous N hc hpos).N = N := rfl

end SizeFun

/-! ### Population functions and their time change -/

/-- A population function: a size whose intensity `∫₀ᵗ du / N(u)` diverges. -/
structure PopFun extends SizeFun where
  tendsto : Tendsto (fun t => ∫ u in (0 : ℝ)..t, (N u)⁻¹) atTop atTop

/-- A size whose intensity diverges is a population function. -/
noncomputable def SizeFun.toPopFun (f : SizeFun) (h : Tendsto f.intensity atTop atTop) : PopFun :=
  { f with tendsto := h.congr' ((eventually_ge_atTop 0).mono fun _ ht => f.intensity_eq ht) }

@[simp] theorem SizeFun.toPopFun_toSizeFun (f : SizeFun) (h : Tendsto f.intensity atTop atTop) :
    (f.toPopFun h).toSizeFun = f := rfl

/-- A size bounded above on `[0, ∞)` is a population function. -/
noncomputable def SizeFun.toPopFunOfLe (f : SizeFun) (M : ℝ) (hM : ∀ u, 0 ≤ u → f.N u ≤ M) :
    PopFun :=
  f.toPopFun (f.tendsto_intensity_of_le hM)

namespace PopFun

variable (f : PopFun)

theorem tendsto_intensity_atTop : Tendsto f.intensity atTop atTop :=
  f.tendsto.congr' ((eventually_ge_atTop 0).mono fun _ ht => (f.intensity_eq ht).symm)

/-- **The time change of a population function**: the intensity `t ↦ ∫₀ᵗ du / N(u)`, an order
isomorphism of `ℝ`. -/
noncomputable def timeChange : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective f.intensity f.strictMono_intensity
    (f.continuous_intensity.surjective f.tendsto_intensity_atTop f.tendsto_intensity_atBot)

theorem timeChange_apply' (t : ℝ) : f.timeChange t = f.intensity t := rfl

/-- **The time change is the intensity `∫₀ᵗ du / N(u)`.** -/
theorem timeChange_apply {t : ℝ} (ht : 0 ≤ t) :
    f.timeChange t = ∫ u in (0 : ℝ)..t, (f.N u)⁻¹ := f.intensity_eq ht

theorem hasDerivAt_timeChange {σ : ℝ} (hσ : ContinuousAt f.rate σ) :
    HasDerivAt f.timeChange (f.rate σ) σ :=
  f.hasDerivAt_intensity hσ

/-- **The derivative of the time change is `1 / N`**, outside a countable set. -/
theorem exists_deriv_timeChange :
    ∃ S : Set ℝ, S.Countable ∧ ∀ σ ∉ S, deriv f.timeChange σ = f.rate σ := by
  obtain ⟨S, hS, hc⟩ := f.exists_continuousAt_rate
  exact ⟨S, hS, fun σ hσ => (f.hasDerivAt_timeChange (hc σ hσ)).deriv⟩

theorem diffOffCountable_timeChange : DiffOffCountable f.timeChange := by
  obtain ⟨S, hS, hc⟩ := f.exists_continuousAt_rate
  exact ⟨S, hS, fun σ hσ => (f.hasDerivAt_timeChange (hc σ hσ)).differentiableAt⟩

theorem ae_deriv_timeChange : ∀ᵐ σ, deriv f.timeChange σ = f.rate σ := by
  obtain ⟨S, hS, h⟩ := f.exists_deriv_timeChange
  exact (measure_eq_zero_iff_ae_notMem.1 (hS.measure_zero volume)).mono h

end PopFun

/-! ### The constant size -/

namespace SizeFun

/-- PhyloSpec's `constantPopulationFunction(populationSize = θ)`. -/
noncomputable def constant (θ : ℝ) (hθ : 0 < θ) : SizeFun :=
  ofContinuous (fun _ => θ) continuous_const fun _ _ => hθ

@[simp] theorem constant_N (θ : ℝ) (hθ : 0 < θ) (u : ℝ) : (constant θ hθ).N u = θ := rfl

theorem intensity_constant (θ : ℝ) (hθ : 0 < θ) (t : ℝ) :
    (constant θ hθ).intensity t = θ⁻¹ * t := by
  simp only [intensity, rate, constant_N, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

end SizeFun

/-- The constant population function `θ`. -/
noncomputable def PopFun.constant (θ : ℝ) (hθ : 0 < θ) : PopFun :=
  (SizeFun.constant θ hθ).toPopFunOfLe θ fun _ _ => le_rfl

@[simp] theorem PopFun.constant_N (θ : ℝ) (hθ : 0 < θ) (u : ℝ) :
    (PopFun.constant θ hθ).N u = θ := rfl

/-- **The constant size `θ` has the time change `constRate θ`**, so the coalescent with the
population function `constant θ` is the one with the constant size `θ`. -/
theorem timeChange_constant (θ : ℝ) (hθ : 0 < θ) :
    (PopFun.constant θ hθ).timeChange = constRate θ hθ := by
  ext t
  rw [PopFun.timeChange_apply', constRate_apply]
  exact SizeFun.intensity_constant θ hθ t

/-! ### Exponential sizes -/

theorem inv_exp_size (N₀ g u : ℝ) : (N₀ * Real.exp (-g * u))⁻¹ = Real.exp (g * u) / N₀ := by
  rw [mul_inv, ← Real.exp_neg, neg_mul, neg_neg, div_eq_mul_inv, mul_comm]

/-- **The intensity of an exponential size**: `∫₀ᵗ du / (N₀ e^{-g u}) = (e^{g t} - 1) / (g N₀)`
for `g ≠ 0`. -/
theorem integral_inv_exp_size {N₀ : ℝ} (hN₀ : N₀ ≠ 0) {g : ℝ} (hg : g ≠ 0) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, (N₀ * Real.exp (-g * u))⁻¹ = (Real.exp (g * t) - 1) / (g * N₀) := by
  simp_rw [inv_exp_size]
  have hd : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt (fun u => Real.exp (g * u) / (g * N₀))
      (Real.exp (g * u) / N₀) u := fun u _ => by
    refine ((((hasDerivAt_id u).const_mul g).exp).div_const (g * N₀)).congr_deriv ?_
    field_simp
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous
    fun u => Real.exp (g * u) / N₀).intervalIntegrable 0 t), mul_zero, Real.exp_zero, sub_div]

namespace SizeFun

/-- PhyloSpec's `exponentialPopulationFunction(populationSize = N₀, growthRate = g)`: the size
`N₀ e^{-g u}`, for any real `g`. -/
noncomputable def exponential (N₀ g : ℝ) (hN₀ : 0 < N₀) : SizeFun :=
  ofContinuous (fun u => N₀ * Real.exp (-g * u)) (by fun_prop) fun _ _ =>
    mul_pos hN₀ (Real.exp_pos _)

@[simp] theorem exponential_N (N₀ g : ℝ) (hN₀ : 0 < N₀) (u : ℝ) :
    (exponential N₀ g hN₀).N u = N₀ * Real.exp (-g * u) := rfl

theorem intensity_exponential {N₀ g : ℝ} (hN₀ : 0 < N₀) (hg : g ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (exponential N₀ g hN₀).intensity t = (Real.exp (g * t) - 1) / (g * N₀) := by
  rw [intensity_eq _ ht]
  exact integral_inv_exp_size hN₀.ne' hg t

/-- The size `N_A + (N₀ - N_A) e^{-g v}` is positive at `v ≥ 0` when `g ≥ 0` or `N_A ≤ N₀`. -/
theorem asym_pos {N₀ N_A g v : ℝ} (hN₀ : 0 < N₀) (hA : 0 < N_A) (h : 0 ≤ g ∨ N_A ≤ N₀)
    (hv : 0 ≤ v) : 0 < N_A + (N₀ - N_A) * Real.exp (-g * v) := by
  have he := Real.exp_pos (-g * v)
  rcases h with hg | h
  · have he1 : Real.exp (-g * v) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith
  · nlinarith

/-- The size `N_A + (N₀ - N_A) e^{-g v}` is at most `max N₀ N_A` at `v ≥ 0` when `g ≥ 0`. -/
theorem asym_le {N₀ N_A g v : ℝ} (hg : 0 ≤ g) (hv : 0 ≤ v) :
    N_A + (N₀ - N_A) * Real.exp (-g * v) ≤ max N₀ N_A := by
  have he := Real.exp_pos (-g * v)
  have he1 : Real.exp (-g * v) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h1 := le_max_left N₀ N_A
  have h2 := le_max_right N₀ N_A
  nlinarith

/-- PhyloSpec's `exponentialPopulationFunction(populationSize = N₀, growthRate = g,
ancestralPopulationSize = N_A)`: the size `N_A + (N₀ - N_A) e^{-g u}`, which tends to `N_A` back in
time when `g > 0`. It is a size when `g ≥ 0` or `N_A ≤ N₀`. -/
noncomputable def exponentialAsym (N₀ g N_A : ℝ) (hN₀ : 0 < N₀) (hA : 0 < N_A)
    (h : 0 ≤ g ∨ N_A ≤ N₀) : SizeFun :=
  ofContinuous (fun u => N_A + (N₀ - N_A) * Real.exp (-g * u)) (by fun_prop) fun _ hu =>
    asym_pos hN₀ hA h hu

@[simp] theorem exponentialAsym_N (N₀ g N_A : ℝ) (hN₀ : 0 < N₀) (hA : 0 < N_A)
    (h : 0 ≤ g ∨ N_A ≤ N₀) (u : ℝ) :
    (exponentialAsym N₀ g N_A hN₀ hA h).N u = N_A + (N₀ - N_A) * Real.exp (-g * u) := rfl

/-- **The exponential-plateau size**, PhyloSpec's `expansionPopulationFunction(populationSize = N_C,
growthRate = g, transitionAge = x)`: `N_C` up to the age `x`, then `N_C e^{-g (u - x)}`; forward in
time, exponential growth and then a plateau at `N_C`. It is not named after PhyloSpec's component:
Expansion, in GENIE and BEAST X where it was defined, is exponential growth from an ancestral size,
which is `exponentialAsym` (CODEPhylo/phylospec#222). -/
noncomputable def exponentialPlateau (N_C g x : ℝ) (hC : 0 < N_C) : SizeFun :=
  ofContinuous (fun u => N_C * Real.exp (-g * max (u - x) 0)) (by fun_prop) fun _ _ =>
    mul_pos hC (Real.exp_pos _)

@[simp] theorem exponentialPlateau_N (N_C g x : ℝ) (hC : 0 < N_C) (u : ℝ) :
    (exponentialPlateau N_C g x hC).N u = N_C * Real.exp (-g * max (u - x) 0) := rfl

theorem exponentialPlateau_N_of_le {N_C g x : ℝ} (hC : 0 < N_C) {u : ℝ} (hu : u ≤ x) :
    (exponentialPlateau N_C g x hC).N u = N_C := by
  simp [max_eq_right (sub_nonpos.2 hu)]

theorem exponentialPlateau_N_of_ge {N_C g x : ℝ} (hC : 0 < N_C) {u : ℝ} (hu : x ≤ u) :
    (exponentialPlateau N_C g x hC).N u = N_C * Real.exp (-g * (u - x)) := by
  simp [max_eq_left (sub_nonneg.2 hu)]

/-- PhyloSpec's `expansionPopulationFunction(…, ancestralPopulationSize = N_A)`: `N_C` up to the
age `x`, then `N_A + (N_C - N_A) e^{-g (u - x)}`. -/
noncomputable def exponentialPlateauAsym (N_C g x N_A : ℝ) (hC : 0 < N_C) (hA : 0 < N_A)
    (h : 0 ≤ g ∨ N_A ≤ N_C) : SizeFun :=
  ofContinuous (fun u => N_A + (N_C - N_A) * Real.exp (-g * max (u - x) 0)) (by fun_prop)
    fun _ _ => asym_pos hC hA h (le_max_right _ _)

@[simp] theorem exponentialPlateauAsym_N (N_C g x N_A : ℝ) (hC : 0 < N_C) (hA : 0 < N_A)
    (h : 0 ≤ g ∨ N_A ≤ N_C) (u : ℝ) :
    (exponentialPlateauAsym N_C g x N_A hC hA h).N u
      = N_A + (N_C - N_A) * Real.exp (-g * max (u - x) 0) := rfl

theorem exponentialPlateauAsym_N_of_le {N_C g x N_A : ℝ} (hC : 0 < N_C) (hA : 0 < N_A)
    (h : 0 ≤ g ∨ N_A ≤ N_C) {u : ℝ} (hu : u ≤ x) :
    (exponentialPlateauAsym N_C g x N_A hC hA h).N u = N_C := by
  simp [max_eq_right (sub_nonpos.2 hu)]

theorem exponentialPlateauAsym_N_of_ge {N_C g x N_A : ℝ} (hC : 0 < N_C) (hA : 0 < N_A)
    (h : 0 ≤ g ∨ N_A ≤ N_C) {u : ℝ} (hu : x ≤ u) :
    (exponentialPlateauAsym N_C g x N_A hC hA h).N u = N_A + (N_C - N_A) * Real.exp (-g * (u - x)) := by
  simp [max_eq_left (sub_nonneg.2 hu)]

end SizeFun

namespace PopFun

/-- The exponential population function, `N₀ e^{-g u}` with `g ≥ 0`. -/
noncomputable def exponential (N₀ g : ℝ) (hN₀ : 0 < N₀) (hg : 0 ≤ g) : PopFun :=
  (SizeFun.exponential N₀ g hN₀).toPopFunOfLe N₀ fun u hu => by
    have : Real.exp (-g * u) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    simp only [SizeFun.exponential_N]
    nlinarith

@[simp] theorem exponential_N (N₀ g : ℝ) (hN₀ : 0 < N₀) (hg : 0 ≤ g) (u : ℝ) :
    (exponential N₀ g hN₀ hg).N u = N₀ * Real.exp (-g * u) := rfl

/-- **The time change of the exponential population function**: `(e^{g t} - 1) / (g N₀)`. -/
theorem timeChange_exponential {N₀ g : ℝ} (hN₀ : 0 < N₀) (hg : 0 < g) {t : ℝ} (ht : 0 ≤ t) :
    (exponential N₀ g hN₀ hg.le).timeChange t = (Real.exp (g * t) - 1) / (g * N₀) :=
  SizeFun.intensity_exponential hN₀ hg.ne' ht

/-- The exponential population function with an ancestral size, `g ≥ 0`. -/
noncomputable def exponentialAsym (N₀ g N_A : ℝ) (hN₀ : 0 < N₀) (hA : 0 < N_A) (hg : 0 ≤ g) :
    PopFun :=
  (SizeFun.exponentialAsym N₀ g N_A hN₀ hA (Or.inl hg)).toPopFunOfLe (max N₀ N_A)
    fun _ hu => SizeFun.asym_le hg hu

@[simp] theorem exponentialAsym_N (N₀ g N_A : ℝ) (hN₀ : 0 < N₀) (hA : 0 < N_A) (hg : 0 ≤ g)
    (u : ℝ) : (exponentialAsym N₀ g N_A hN₀ hA hg).N u = N_A + (N₀ - N_A) * Real.exp (-g * u) :=
  rfl

/-- The exponential-plateau population function, `g ≥ 0`. -/
noncomputable def exponentialPlateau (N_C g x : ℝ) (hC : 0 < N_C) (hg : 0 ≤ g) : PopFun :=
  (SizeFun.exponentialPlateau N_C g x hC).toPopFunOfLe N_C fun u _ => by
    have : Real.exp (-g * max (u - x) 0) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [le_max_right (u - x) 0])
    simp only [SizeFun.exponentialPlateau_N]
    nlinarith

@[simp] theorem exponentialPlateau_N (N_C g x : ℝ) (hC : 0 < N_C) (hg : 0 ≤ g) (u : ℝ) :
    (exponentialPlateau N_C g x hC hg).N u = N_C * Real.exp (-g * max (u - x) 0) := rfl

/-- The exponential-plateau population function with an ancestral size, `g ≥ 0`. -/
noncomputable def exponentialPlateauAsym (N_C g x N_A : ℝ) (hC : 0 < N_C) (hA : 0 < N_A) (hg : 0 ≤ g) :
    PopFun :=
  (SizeFun.exponentialPlateauAsym N_C g x N_A hC hA (Or.inl hg)).toPopFunOfLe (max N_C N_A)
    fun _ _ => SizeFun.asym_le hg (le_max_right _ _)

@[simp] theorem exponentialPlateauAsym_N (N_C g x N_A : ℝ) (hC : 0 < N_C) (hA : 0 < N_A) (hg : 0 ≤ g)
    (u : ℝ) : (exponentialPlateauAsym N_C g x N_A hC hA hg).N u
      = N_A + (N_C - N_A) * Real.exp (-g * max (u - x) 0) := rfl

end PopFun

/-! ### The logistic size -/

theorem inv_logistic_size (K g t₅₀ u : ℝ) :
    (K / (1 + Real.exp (g * (u - t₅₀))))⁻¹ = (1 + Real.exp (g * (u - t₅₀))) / K := inv_div _ _

/-- **The intensity of the logistic size**: for `g ≠ 0`,
`∫₀ᵗ (1 + e^{g (u - t₅₀)}) / K du = (t + (e^{g (t - t₅₀)} - e^{-g t₅₀}) / g) / K`. -/
theorem integral_inv_logistic_size (K t₅₀ : ℝ) {g : ℝ} (hg : g ≠ 0) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, (K / (1 + Real.exp (g * (u - t₅₀))))⁻¹
      = (t + (Real.exp (g * (t - t₅₀)) - Real.exp (-g * t₅₀)) / g) / K := by
  simp_rw [inv_logistic_size]
  have hd : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt (fun u => (u + Real.exp (g * (u - t₅₀)) / g) / K)
      ((1 + Real.exp (g * (u - t₅₀))) / K) u := fun u _ => by
    refine (((hasDerivAt_id u).add ((((hasDerivAt_id u).sub_const t₅₀).const_mul g).exp.div_const
      g)).div_const K).congr_deriv ?_
    field_simp
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous
    fun u => (1 + Real.exp (g * (u - t₅₀))) / K).intervalIntegrable 0 t)]
  rw [show g * (0 - t₅₀) = -g * t₅₀ by ring]
  ring

/-- With `g = 0` the logistic size is `K / 2`: the intensity is `2 t / K`. -/
theorem integral_inv_logistic_size_zero (K t₅₀ t : ℝ) :
    ∫ u in (0 : ℝ)..t, (K / (1 + Real.exp (0 * (u - t₅₀))))⁻¹ = 2 * t / K := by
  simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [inv_div]
  ring

namespace SizeFun

/-- PhyloSpec's `logisticPopulationFunction(inflectionAge = t₅₀, carryingCapacity = K,
growthRate = g)`: the size `K / (1 + e^{g (u - t₅₀)})`, for any real `g`. -/
noncomputable def logistic (t₅₀ K g : ℝ) (hK : 0 < K) : SizeFun :=
  ofContinuous (fun u => K / (1 + Real.exp (g * (u - t₅₀))))
    (Continuous.div continuous_const (by fun_prop : Continuous fun u => 1 + Real.exp (g * (u - t₅₀)))
      fun _ => (add_pos one_pos (Real.exp_pos _)).ne')
    fun _ _ => div_pos hK (add_pos one_pos (Real.exp_pos _))

@[simp] theorem logistic_N (t₅₀ K g : ℝ) (hK : 0 < K) (u : ℝ) :
    (logistic t₅₀ K g hK).N u = K / (1 + Real.exp (g * (u - t₅₀))) := rfl

theorem logistic_N_le (t₅₀ K g : ℝ) (hK : 0 < K) (u : ℝ) : (logistic t₅₀ K g hK).N u ≤ K := by
  rw [logistic_N, div_le_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (g * (u - t₅₀))]

end SizeFun

/-- The logistic population function, for any growth rate: the size is at most `K`. -/
@[cites slatkin1991 pybus2002 xiang_genier
  "the parametric population functions"
  "Slatkin and Hudson for exponential growth. Logistic and expansion growth, three parameters \
  each, are among the models of the program GENIE (Pybus and Rambaut 2002, Fig. 1a); the paper \
  defers their formulas to the GENIE manual, and they are read here from the R port genieR \
  (Xiang and Frost, `R/loglik.R`). Expansion is exponential growth from an ancestral size, `N₀(α \
  + (1 - α) e^{-r u})`, as in BEAST X's `Expansion`: here `exponentialAsym` with `N_A = α N₀`. \
  Logistic growth is `N₀(1 + c)/(1 + c e^{r u})`: here `logistic t₅₀ K g`, the same curve with \
  `K = N₀(1 + c)` and `c = e^{-g t₅₀}`. PhyloSpec's `expansionPopulationFunction` is another \
  function despite its name, growth until `transitionAge` and a constant size since (here \
  `exponentialPlateau`, `exponentialPlateauAsym`, named for that history); without an ancestral \
  size it is GENIE's piecewise logistic growth (`plog` in genieR). Pybus, Rambaut and Harvey \
  (2000, p. 1430) fit only the constant size and exponential growth; their logistic growth is a \
  simulated scenario (Fig. 1d) with no formula"
  with PhyloLean.PopFun.exponential PhyloLean.PopFun.exponentialAsym PhyloLean.PopFun.exponentialPlateau PhyloLean.PopFun.exponentialPlateauAsym]
noncomputable def PopFun.logistic (t₅₀ K g : ℝ) (hK : 0 < K) : PopFun :=
  (SizeFun.logistic t₅₀ K g hK).toPopFunOfLe K fun u _ => SizeFun.logistic_N_le t₅₀ K g hK u

@[simp] theorem PopFun.logistic_N (t₅₀ K g : ℝ) (hK : 0 < K) (u : ℝ) :
    (PopFun.logistic t₅₀ K g hK).N u = K / (1 + Real.exp (g * (u - t₅₀))) := rfl

/-- **The time change of the logistic population function**, for `g ≠ 0` and `t ≥ 0`:
`(t + (e^{g (t - t₅₀)} - e^{-g t₅₀}) / g) / K`. -/
theorem timeChange_logistic (t₅₀ K : ℝ) {g : ℝ} (hK : 0 < K) (hg : g ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (PopFun.logistic t₅₀ K g hK).timeChange t
      = (t + (Real.exp (g * (t - t₅₀)) - Real.exp (-g * t₅₀)) / g) / K := by
  rw [PopFun.timeChange_apply _ ht]
  exact integral_inv_logistic_size K t₅₀ hg t

theorem timeChange_logistic_zero (t₅₀ K : ℝ) (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t) :
    (PopFun.logistic t₅₀ K 0 hK).timeChange t = 2 * t / K := by
  rw [PopFun.timeChange_apply _ ht]
  exact integral_inv_logistic_size_zero K t₅₀ t

/-! ### Compound sizes and the skyline -/

/-- The epoch of the age `u` for the change times `c`: the number of change times `≤ u`. For
change times in increasing order, `u` is in the epoch `j` when `c (j - 1) ≤ u < c j`
(`epoch_of_lt`). -/
noncomputable def epoch {k : ℕ} (c : Fin k → ℝ) (u : ℝ) : Fin (k + 1) :=
  ⟨#{i | c i ≤ u}, Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin k))⟩

theorem epoch_eq_last {k : ℕ} {c : Fin k → ℝ} {u : ℝ} (h : ∀ i, c i ≤ u) :
    epoch c u = Fin.last k := by
  ext
  simp [epoch, Finset.filter_true_of_mem fun i _ => h i]

theorem epoch_of_lt {k : ℕ} {c : Fin k → ℝ} (j : Fin k) (hc : StrictMono c) {u : ℝ}
    (h1 : ∀ i : Fin k, i < j → c i ≤ u) (h2 : u < c j) : (epoch c u).1 = j.1 := by
  simp only [epoch]
  have : ({i | c i ≤ u} : Finset (Fin k)) = Finset.Iio j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    refine ⟨fun hi => ?_, h1 i⟩
    by_contra hij
    exact absurd (hi.trans_lt h2) (not_lt.2 (hc.monotone (not_lt.1 hij)))
  rw [this, Fin.card_Iio]

theorem measurable_epoch_param (k : ℕ) :
    Measurable fun z : (Fin k → ℝ) × ℝ => epoch z.1 z.2 := by
  have h : Measurable fun z : (Fin k → ℝ) × ℝ => ∑ i, (if z.1 i ≤ z.2 then 1 else 0 : ℕ) :=
    Finset.measurable_sum _ fun i _ => Measurable.ite
      (measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd)
      measurable_const measurable_const
  have e : (fun z : (Fin k → ℝ) × ℝ => epoch z.1 z.2)
      = (fun n : ℕ => (if hn : n < k + 1 then ⟨n, hn⟩ else 0 : Fin (k + 1))) ∘
        fun z => ∑ i, (if z.1 i ≤ z.2 then 1 else 0 : ℕ) := by
    funext z
    simp only [Function.comp_apply, ← card_filter]
    split
    · rfl
    · exact absurd (epoch z.1 z.2).2 ‹_›
  rw [e]
  exact (measurable_of_countable _).comp h

theorem measurable_epoch {k : ℕ} (c : Fin k → ℝ) : Measurable (epoch c) :=
  (measurable_epoch_param k).comp (measurable_const.prodMk measurable_id)

/-- The epoch is locally constant away from the change times. -/
theorem epoch_eventuallyEq {k : ℕ} {c : Fin k → ℝ} {u : ℝ} (hu : ∀ i, c i ≠ u) :
    epoch c =ᶠ[𝓝 u] fun _ => epoch c u := by
  have h : ∀ᶠ v in 𝓝 u, ∀ i, (c i ≤ v ↔ c i ≤ u) := eventually_all.2 fun i => by
    rcases (hu i).lt_or_gt with h | h
    · exact (eventually_gt_nhds h).mono fun v hv => iff_of_true hv.le h.le
    · exact (eventually_lt_nhds h).mono fun v hv => iff_of_false (not_le.2 hv) (not_le.2 h)
  refine h.mono fun v hv => Fin.ext ?_
  simp only [epoch]
  rw [Finset.filter_congr fun i _ => hv i]

namespace SizeFun

/-- PhyloSpec's `compoundPopulationFunction(functions = f, changeTimes = c)`: the size `f i` on the
`i`-th epoch, each piece evaluated at the age itself (not shifted to the start of its epoch). -/
noncomputable def compound {k : ℕ} (f : Fin (k + 1) → SizeFun) (c : Fin k → ℝ) : SizeFun where
  N u := (f (epoch c u)).N u
  measurable := by
    have h : Measurable fun z : Fin (k + 1) × ℝ => (f z.1).N z.2 :=
      measurable_from_prod_countable_right fun j => (f j).measurable
    exact h.comp ((measurable_epoch c).prodMk measurable_id)
  bddBelow T := by
    choose b hb hle using fun j => (f j).bddBelow T
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min b
    exact ⟨b j₀, hb j₀, fun u hu => (hj₀ _).trans (hle _ u hu)⟩
  contOff := by
    choose S hS hc using fun j => (f j).contOff
    refine ⟨(⋃ j, S j) ∪ range c, (countable_iUnion hS).union (countable_range c),
      fun u hu hnot => ?_⟩
    have hne : ∀ i, c i ≠ u := fun i h => hnot (Or.inr ⟨i, h⟩)
    have hj : u ∉ S (epoch c u) := fun h => hnot (Or.inl (mem_iUnion.2 ⟨_, h⟩))
    refine (hc (epoch c u) u hu hj).congr ?_
    exact (epoch_eventuallyEq hne).mono fun v hv => by simp only [hv]

@[simp] theorem compound_N {k : ℕ} (f : Fin (k + 1) → SizeFun) (c : Fin k → ℝ) (u : ℝ) :
    (compound f c).N u = (f (epoch c u)).N u := rfl

/-- After every change time, the compound size is its oldest piece. -/
theorem compound_N_of_le {k : ℕ} (f : Fin (k + 1) → SizeFun) {c : Fin k → ℝ} {u : ℝ}
    (h : ∀ i, c i ≤ u) : (compound f c).N u = (f (Fin.last k)).N u := by
  rw [compound_N, epoch_eq_last h]

/-- The intensity of a compound size differs from that of its oldest piece by a constant after
every change time and `0`. -/
theorem compound_intensity_eq {k : ℕ} (f : Fin (k + 1) → SizeFun) (c : Fin k → ℝ) :
    ∃ b C, ∀ t, b ≤ t →
      (compound f c).intensity t = (f (Fin.last k)).intensity t + C := by
  set b : ℝ := ∑ i, |c i| with hb
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hcb : ∀ i, c i ≤ b := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (mem_univ i))
  refine ⟨b, (compound f c).intensity b - (f (Fin.last k)).intensity b, fun t ht => ?_⟩
  have h1 := (compound f c).intensity_sub b t
  have h2 := (f (Fin.last k)).intensity_sub b t
  have h3 : ∫ u in b..t, (compound f c).rate u = ∫ u in b..t, (f (Fin.last k)).rate u :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le ht] at hu
      rw [rate_of_nonneg _ (hb0.trans hu.1), rate_of_nonneg _ (hb0.trans hu.1),
        compound_N_of_le f fun i => (hcb i).trans hu.1]
  linarith

/-- **A compound size has a diverging intensity iff its oldest piece does**: the pieces of the more
recent epochs may be any sizes, such as exponential ones with a negative growth rate. -/
theorem compound_tendsto_iff {k : ℕ} (f : Fin (k + 1) → SizeFun) (c : Fin k → ℝ) :
    Tendsto (compound f c).intensity atTop atTop ↔
      Tendsto (f (Fin.last k)).intensity atTop atTop := by
  obtain ⟨b, C, h⟩ := compound_intensity_eq f c
  have he : (compound f c).intensity =ᶠ[atTop] fun t => (f (Fin.last k)).intensity t + C :=
    (eventually_ge_atTop b).mono h
  rw [tendsto_congr' he]
  exact ⟨fun h' => by simpa using tendsto_atTop_add_const_right _ (-C) h',
    tendsto_atTop_add_const_right _ C⟩

/-- PhyloSpec's `SkylineCoalescent(populationSizes = θ, changeTimes = c)` size: `θ i` on the `i`-th
epoch. -/
noncomputable def skyline {k : ℕ} (θ : Fin (k + 1) → ℝ) (hθ : ∀ i, 0 < θ i) (c : Fin k → ℝ) :
    SizeFun :=
  compound (fun i => constant (θ i) (hθ i)) c

@[simp] theorem skyline_N {k : ℕ} (θ : Fin (k + 1) → ℝ) (hθ : ∀ i, 0 < θ i) (c : Fin k → ℝ)
    (u : ℝ) : (skyline θ hθ c).N u = θ (epoch c u) := rfl

end SizeFun

/-- A compound population function: its oldest piece has a diverging intensity. -/
noncomputable def PopFun.compound {k : ℕ} (f : Fin (k + 1) → SizeFun) (c : Fin k → ℝ)
    (h : Tendsto (f (Fin.last k)).intensity atTop atTop) : PopFun :=
  (SizeFun.compound f c).toPopFun ((SizeFun.compound_tendsto_iff f c).2 h)

/-- The skyline population function: `θ i` on the `i`-th epoch. -/
noncomputable def PopFun.skyline {k : ℕ} (θ : Fin (k + 1) → ℝ) (hθ : ∀ i, 0 < θ i)
    (c : Fin k → ℝ) : PopFun :=
  PopFun.compound (fun i => SizeFun.constant (θ i) (hθ i)) c
    (SizeFun.tendsto_intensity_of_le _ (M := θ (Fin.last k)) fun _ _ => le_rfl)

@[simp] theorem PopFun.skyline_N {k : ℕ} (θ : Fin (k + 1) → ℝ) (hθ : ∀ i, 0 < θ i)
    (c : Fin k → ℝ) (u : ℝ) : (PopFun.skyline θ hθ c).N u = θ (epoch c u) := rfl

theorem PopFun.skyline_toSizeFun {k : ℕ} (θ : Fin (k + 1) → ℝ) (hθ : ∀ i, 0 < θ i)
    (c : Fin k → ℝ) : (PopFun.skyline θ hθ c).toSizeFun = SizeFun.skyline θ hθ c := rfl

/-! ### Negative growth rates -/

/-- A size whose intensity is bounded on `[0, ∞)` has no diverging intensity. -/
theorem not_tendsto_of_bounded {N : ℝ → ℝ} {C : ℝ}
    (hC : ∀ t, 0 ≤ t → ∫ u in (0 : ℝ)..t, (N u)⁻¹ ≤ C) :
    ¬ Tendsto (fun t => ∫ u in (0 : ℝ)..t, (N u)⁻¹) atTop atTop := fun h => by
  obtain ⟨t, h1, h2⟩ := ((h.eventually_gt_atTop C).and (eventually_ge_atTop 0)).exists
  exact absurd (hC t h2) (not_le.2 h1)

/-- A size whose intensity is bounded on `[0, ∞)` is the size of no population function. -/
theorem not_exists_popFun_of_bounded {N : ℝ → ℝ} {C : ℝ}
    (hC : ∀ t, 0 ≤ t → ∫ u in (0 : ℝ)..t, (N u)⁻¹ ≤ C) :
    ¬ ∃ f : PopFun, ∀ u, 0 ≤ u → f.N u = N u := by
  rintro ⟨f, hf⟩
  refine not_tendsto_of_bounded hC (f.tendsto.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_))
  exact intervalIntegral.integral_congr fun u hu => by
    rw [uIcc_of_le ht] at hu
    rw [hf u hu.1]

/-- A size whose intensity is bounded on `[0, ∞)` is the intensity of no time change `ℝ ≃o ℝ`. -/
theorem not_exists_orderIso_of_bounded {N : ℝ → ℝ} {C : ℝ}
    (hC : ∀ t, 0 ≤ t → ∫ u in (0 : ℝ)..t, (N u)⁻¹ ≤ C) :
    ¬ ∃ Λ : ℝ ≃o ℝ, ∀ t, 0 ≤ t → Λ t = ∫ u in (0 : ℝ)..t, (N u)⁻¹ := by
  rintro ⟨Λ, hΛ⟩
  set t := Λ.symm (max (C + 1) (Λ 0))
  have ht : Λ t = max (C + 1) (Λ 0) := Λ.apply_symm_apply _
  have ht0 : 0 ≤ t := by
    rw [← Λ.le_iff_le, ht]; exact le_max_right _ _
  have := hC t ht0
  rw [← hΛ t ht0, ht] at this
  linarith [le_max_left (C + 1) (Λ 0)]

/-- With `g < 0` the intensity of `N₀ e^{-g u}` stays below `1 / (|g| N₀)`. -/
theorem intensity_exponential_lt_of_neg {N₀ g : ℝ} (hN₀ : 0 < N₀) (hg : g < 0) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, (N₀ * Real.exp (-g * u))⁻¹ < (-g * N₀)⁻¹ := by
  rw [integral_inv_exp_size hN₀.ne' hg.ne t]
  have hp : 0 < -g * N₀ := by nlinarith
  rw [show g * N₀ = -(-g * N₀) by ring, div_neg, ← neg_div, neg_sub,
    div_lt_iff₀ hp, inv_mul_cancel₀ hp.ne']
  linarith [Real.exp_pos (g * t)]

/-- With `g < 0` the intensity of `N₀ e^{-g u}` is bounded by `1 / (|g| N₀)`. -/
theorem intensity_exponential_le_of_neg {N₀ g : ℝ} (hN₀ : 0 < N₀) (hg : g < 0) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, (N₀ * Real.exp (-g * u))⁻¹ ≤ (-g * N₀)⁻¹ :=
  (intensity_exponential_lt_of_neg hN₀ hg t).le

/-- With `g < 0` the intensity of `N₀ e^{-g u}` tends to `1 / (|g| N₀)`. -/
theorem tendsto_intensity_exponential_of_neg {N₀ g : ℝ} (hN₀ : 0 < N₀) (hg : g < 0) :
    Tendsto (fun t => ∫ u in (0 : ℝ)..t, (N₀ * Real.exp (-g * u))⁻¹) atTop
      (𝓝 (-g * N₀)⁻¹) := by
  simp_rw [integral_inv_exp_size hN₀.ne' hg.ne]
  have h : Tendsto (fun t => Real.exp (g * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hg)
  have h2 := (h.sub_const 1).div_const (g * N₀)
  convert h2 using 2
  have : g * N₀ ≠ 0 := mul_ne_zero hg.ne hN₀.ne'
  field_simp
  ring

/-- **With a negative growth rate the exponential size gives no coalescent that completes**: for
`g < 0` the intensity of `N₀ e^{-g u}` does not diverge. -/
theorem not_tendsto_intensity_exponential_neg {N₀ g : ℝ} (hN₀ : 0 < N₀) (hg : g < 0) :
    ¬ Tendsto (fun t => ∫ u in (0 : ℝ)..t, (N₀ * Real.exp (-g * u))⁻¹) atTop atTop :=
  not_tendsto_of_bounded fun t _ => intensity_exponential_le_of_neg hN₀ hg t

/-- With `g < 0` no population function has the size `N₀ e^{-g u}`. -/
theorem not_exists_popFun_exponential_neg {N₀ g : ℝ} (hN₀ : 0 < N₀) (hg : g < 0) :
    ¬ ∃ f : PopFun, ∀ u, 0 ≤ u → f.N u = N₀ * Real.exp (-g * u) :=
  not_exists_popFun_of_bounded fun t _ => intensity_exponential_le_of_neg hN₀ hg t

/-- With `g < 0` no time change `ℝ ≃o ℝ` has the intensity of `N₀ e^{-g u}`. -/
theorem not_exists_orderIso_exponential_neg {N₀ g : ℝ} (hN₀ : 0 < N₀) (hg : g < 0) :
    ¬ ∃ Λ : ℝ ≃o ℝ, ∀ t, 0 ≤ t → Λ t = ∫ u in (0 : ℝ)..t, (N₀ * Real.exp (-g * u))⁻¹ :=
  not_exists_orderIso_of_bounded fun t _ => intensity_exponential_le_of_neg hN₀ hg t

/-- With `g < 0` and an ancestral size `0 ≤ N_A < N₀`, the intensity of
`N_A + (N₀ - N_A) e^{-g u}` is bounded by `1 / (|g| (N₀ - N_A))`. -/
theorem intensity_exponentialAsym_le_of_neg {N₀ N_A g : ℝ} (hA : 0 ≤ N_A) (hAN : N_A < N₀)
    (hg : g < 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, (N_A + (N₀ - N_A) * Real.exp (-g * u))⁻¹ ≤ (-g * (N₀ - N_A))⁻¹ := by
  have hD : 0 < N₀ - N_A := sub_pos.2 hAN
  have hc1 : Continuous fun u => N_A + (N₀ - N_A) * Real.exp (-g * u) := by fun_prop
  have hc2 : Continuous fun u => (N₀ - N_A) * Real.exp (-g * u) := by fun_prop
  have hp : ∀ u, 0 < (N₀ - N_A) * Real.exp (-g * u) := fun u => mul_pos hD (Real.exp_pos _)
  have hle := intervalIntegral.integral_mono_on
    (f := fun u => (N_A + (N₀ - N_A) * Real.exp (-g * u))⁻¹)
    (g := fun u => ((N₀ - N_A) * Real.exp (-g * u))⁻¹) (μ := volume) ht
    ((hc1.continuousOn.inv₀ fun u _ => by linarith [hp u]).intervalIntegrable)
    ((hc2.continuousOn.inv₀ fun u _ => (hp u).ne').intervalIntegrable)
    fun u _ => inv_anti₀ (hp u) (by linarith)
  exact hle.trans (intensity_exponential_le_of_neg hD hg t)

/-- With `g < 0` and `0 ≤ N_A < N₀`, no population function has the size
`N_A + (N₀ - N_A) e^{-g u}`. -/
theorem not_exists_popFun_exponentialAsym_neg {N₀ N_A g : ℝ} (hA : 0 ≤ N_A) (hAN : N_A < N₀)
    (hg : g < 0) :
    ¬ ∃ f : PopFun, ∀ u, 0 ≤ u → f.N u = N_A + (N₀ - N_A) * Real.exp (-g * u) :=
  not_exists_popFun_of_bounded fun _ ht => intensity_exponentialAsym_le_of_neg hA hAN hg ht

/-- With `g < 0` and an ancestral size `N_A > N₀ > 0`, the size `N_A + (N₀ - N_A) e^{-g u}` reaches
`0` at the age `log (N_A / (N_A - N₀)) / |g|`. -/
theorem exponentialAsym_eq_zero_of_neg {N₀ N_A g : ℝ} (hN₀ : 0 < N₀) (hAN : N₀ < N_A)
    (hg : g < 0) :
    ∃ u, 0 ≤ u ∧ N_A + (N₀ - N_A) * Real.exp (-g * u) = 0 := by
  have hD : 0 < N_A - N₀ := sub_pos.2 hAN
  have hq : 1 ≤ N_A / (N_A - N₀) := by rw [le_div_iff₀ hD]; linarith
  refine ⟨Real.log (N_A / (N_A - N₀)) / -g, div_nonneg (Real.log_nonneg hq) (by linarith), ?_⟩
  have hg' : -g ≠ 0 := by linarith
  rw [show -g * (Real.log (N_A / (N_A - N₀)) / -g) = Real.log (N_A / (N_A - N₀)) by
      rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hg', Real.exp_log (by positivity)]
  field_simp
  ring

/-- With `g < 0` and `N_A > N₀ > 0`, `N_A + (N₀ - N_A) e^{-g u}` is the size of no `SizeFun`. -/
theorem not_exists_sizeFun_exponentialAsym_neg {N₀ N_A g : ℝ} (hN₀ : 0 < N₀) (hAN : N₀ < N_A)
    (hg : g < 0) :
    ¬ ∃ f : SizeFun, ∀ u, 0 ≤ u → f.N u = N_A + (N₀ - N_A) * Real.exp (-g * u) := by
  rintro ⟨f, hf⟩
  obtain ⟨u, hu, h0⟩ := exponentialAsym_eq_zero_of_neg hN₀ hAN hg
  exact (f.N_pos hu).ne' ((hf u hu).trans h0)

/-- With `N_A = N₀` the size is the constant `N₀`, whatever the growth rate. -/
theorem exponentialAsym_self (N₀ g u : ℝ) : N₀ + (N₀ - N₀) * Real.exp (-g * u) = N₀ := by
  ring

/-- **With a negative growth rate two lineages may never coalesce.** Two lineages sampled at the
present coalesce at the age `t` with `∫₀ᵗ du / N(u) = E`, `E` a mean-one exponential clock. With
`N(u) = N₀ e^{-g u}` and `g < 0`, the clock rings at no age iff `E ≥ 1 / (|g| N₀)`, which has
probability `exp(-1 / (|g| N₀)) > 0`. -/
theorem expMeasure_never_coalesce_exponential_neg {N₀ g : ℝ} (hN₀ : 0 < N₀) (hg : g < 0) :
    {x : ℝ | ∀ t, 0 ≤ t → ∫ u in (0 : ℝ)..t, (N₀ * Real.exp (-g * u))⁻¹ < x}
        = Ici (-g * N₀)⁻¹ ∧
      expMeasure 1 {x : ℝ | ∀ t, 0 ≤ t → ∫ u in (0 : ℝ)..t, (N₀ * Real.exp (-g * u))⁻¹ < x}
        = ENNReal.ofReal (Real.exp (-(-g * N₀)⁻¹)) ∧
      0 < ENNReal.ofReal (Real.exp (-(-g * N₀)⁻¹)) := by
  have hI : 0 < (-g * N₀)⁻¹ := inv_pos.2 (by nlinarith)
  have hS : {x : ℝ | ∀ t, 0 ≤ t → ∫ u in (0 : ℝ)..t, (N₀ * Real.exp (-g * u))⁻¹ < x}
      = Ici (-g * N₀)⁻¹ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Ici]
    refine ⟨fun h => ?_, fun h t _ => (intensity_exponential_lt_of_neg hN₀ hg t).trans_le h⟩
    by_contra hx
    obtain ⟨t, h1, h2⟩ := (((tendsto_intensity_exponential_of_neg hN₀ hg).eventually
      (eventually_gt_nhds (not_le.1 hx))).and (eventually_ge_atTop 0)).exists
    exact absurd (h t h2) (not_lt.2 h1.le)
  refine ⟨hS, ?_, ENNReal.ofReal_pos.2 (Real.exp_pos _)⟩
  rw [hS, ← measure_congr (Ioi_ae_eq_Ici (μ := expMeasure 1))]
  have h := expMeasure_survival one_pos 0 (-g * N₀)⁻¹
  simp only [zero_add, one_mul, sub_zero, max_eq_left hI.le, div_one] at h
  exact h

end PhyloLean
