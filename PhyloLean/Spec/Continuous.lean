import PhyloLean.Spec.Attr
import PhyloLean.Spec.Distribution
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The continuous distributions on one real

PhyloSpec's `Normal`, `LogNormal` (both overloads), `Gamma`, `Exponential`, `Beta`, `Uniform` and
`Cauchy`, as `PSDistribution`s. The densities are Mathlib's (`gaussianPDF`, `gammaPDF`,
`exponentialPDF`, `betaPDF`, `cauchyPDF`), and so is the proof that each integrates to `1`; this file
moves them to PhyloSpec's types of values (`PositiveReal` for `Gamma`, `Exponential` and
`LogNormal`, `Probability` for `Beta`), whose reference measure is Lebesgue measure on the subtype
(`posRef`, `unitRef`), and proves the densities measurable jointly in the arguments, which a
binding needs and Mathlib does not state (through `Γ`, continuous on the positive reals,
`continuous_Gamma_pos`). `LogNormal` is not in Mathlib: its density is the Gaussian's at `log x`
over `x`, which integrates to `1` by the change of variables `x = e^y` (`lintegral_logNormalPDF`).
The overload `LogNormal(mean, logSd)` is `LogNormal(logMean, logSd)` at
`logMean = log mean - logSd² / 2`, which makes `mean` the mean of the law. `Uniform(lower, upper)`
needs `lower < upper` (PhyloSpec: `lower ≤ upper`; at `lower = upper` the law is a point mass, with
no density against Lebesgue measure).

The display theorems write each density in textbook form.

| Binding | PhyloSpec |
|---|---|
| `normal` | `Normal(mean, sd)` |
| `logNormal`, `logNormalMean` | `LogNormal(logMean, logSd)`, `LogNormal(mean, logSd)` |
| `gammaDist` | `Gamma(shape, rate)` |
| `exponential` | `Exponential(rate)` |
| `betaDist` | `Beta(alpha, beta)` |
| `uniform` | `Uniform(lower, upper)` |
| `cauchy` | `Cauchy(location, scale)` |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

/-! ### Reference measures on the subtypes -/

/-- Lebesgue measure on the positive reals. -/
noncomputable def posRef : Measure PositiveReal := Measure.comap Subtype.val volume

/-- Lebesgue measure on `[0, 1]`. -/
noncomputable def unitRef : Measure Probability := Measure.comap Subtype.val volume

theorem measurableEmbedding_pos : MeasurableEmbedding (Subtype.val : PositiveReal → ℝ) :=
  MeasurableEmbedding.subtype_coe (s := Ioi (0 : ℝ)) measurableSet_Ioi

instance : LocallyCompactSpace PositiveReal :=
  (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace

instance : IsFiniteMeasureOnCompacts posRef :=
  .comap' _ continuous_subtype_val measurableEmbedding_pos

instance : IsFiniteMeasureOnCompacts unitRef :=
  .comap' _ continuous_subtype_val (MeasurableEmbedding.subtype_coe measurableSet_Icc)

instance : SFinite posRef := inferInstance

instance : SFinite unitRef := inferInstance

theorem lintegral_posRef (f : ℝ → ℝ≥0∞) : ∫⁻ x, f x ∂posRef = ∫⁻ x in Ioi 0, f x :=
  lintegral_subtype_comap (s := Ioi (0 : ℝ)) measurableSet_Ioi f

theorem lintegral_unitRef (f : ℝ → ℝ≥0∞) : ∫⁻ x, f x ∂unitRef = ∫⁻ x in Icc 0 1, f x :=
  lintegral_subtype_comap measurableSet_Icc f

/-- `Γ` is continuous on the positive reals. -/
theorem continuous_Gamma_pos : Continuous fun a : PositiveReal => Real.Gamma a := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  have hne : ∀ m : ℕ, (a : ℝ) ≠ -m := fun m h => by
    have := a.2
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact (Real.differentiableAt_Gamma hne).continuousAt.comp continuous_subtype_val.continuousAt

theorem measurable_Gamma_pos {X : Type*} [MeasurableSpace X] {f : X → PositiveReal}
    (hf : Measurable f) : Measurable fun x => Real.Gamma (f x) :=
  continuous_Gamma_pos.measurable.comp hf

/-! ### Normal -/

/-- The variance `sd²` as Mathlib's `ℝ≥0`. -/
def sqNN (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

@[simp] theorem coe_sqNN (σ : ℝ) : (sqNN σ : ℝ) = σ ^ 2 := rfl

theorem sqNN_ne_zero {σ : ℝ} (hσ : σ ≠ 0) : sqNN σ ≠ 0 := fun h => by
  have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h
  simp only [coe_sqNN, NNReal.coe_zero] at this
  exact pow_ne_zero 2 hσ this

/-- **PhyloSpec's `Normal(mean, sd)`**: Mathlib's `gaussianPDF mean sd²` on Lebesgue measure. -/
@[phylospec "phylospec.distributions.Normal" "mean,sd" ""]
noncomputable def normal : PSDistribution (ℝ × PositiveReal) ℝ where
  ref := volume
  dens a x := gaussianPDF a.1 (sqNN a.2) x
  measurable_dens := by
    refine ENNReal.measurable_ofReal.comp ?_
    simp only [gaussianPDFReal, coe_sqNN]
    fun_prop
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_gaussianPDF_eq_one _ (sqNN_ne_zero a.2.2.ne')⟩

@[phylospec_law normal
  r"Normal with mean $\mu$ and standard deviation $\sigma > 0$: Mathlib's `gaussianReal μ σ²`.
    Random: the value; given: $\mu$ and $\sigma$."
  r"Lebesgue measure on $\mathbb{R}$."
  r"None: Mathlib proves that the density integrates to $1$ (`lintegral_gaussianPDF_eq_one`)."]
theorem normal_law (a : ℝ × PositiveReal) : normal.law a = gaussianReal a.1 (sqNN a.2) := by
  rw [gaussianReal_of_var_ne_zero _ (sqNN_ne_zero a.2.2.ne')]
  rfl

/-- **The density of `Normal(μ, σ)`.** -/
@[phylospec_display normal]
theorem normal_density (μ : ℝ) (σ : PositiveReal) (x : ℝ) :
    normal.dens (μ, σ) x
      = ENNReal.ofReal (1 / (σ * Real.sqrt (2 * Real.pi)) * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))) := by
  show ENNReal.ofReal (gaussianPDFReal μ (sqNN σ) x) = _
  rw [gaussianPDFReal_def]
  simp only [coe_sqNN]
  congr 2
  rw [show 2 * Real.pi * (σ : ℝ) ^ 2 = (σ : ℝ) ^ 2 * (2 * Real.pi) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq σ.2.le, one_div]

/-! ### LogNormal -/

/-- The density of the log-normal law: the Gaussian's at `log x`, over `x`. -/
noncomputable def logNormalPDF (μ σ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianPDFReal μ (sqNN σ) (Real.log x) / x)

/-- **The log-normal density integrates to `1`**, by the change of variables `x = e^y`. -/
theorem lintegral_logNormalPDF (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∫⁻ x in Ioi 0, logNormalPDF μ σ x = 1 := by
  have himg : Real.exp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ]
  have e : ∀ y, ENNReal.ofReal |Real.exp y| * logNormalPDF μ σ (Real.exp y)
      = gaussianPDF μ (sqNN σ) y := fun y => by
    rw [logNormalPDF, Real.log_exp, abs_of_pos (Real.exp_pos y), ← ENNReal.ofReal_mul
      (Real.exp_pos y).le, mul_div_cancel₀ _ (Real.exp_pos y).ne', gaussianPDF]
  simp_rw [e]
  exact lintegral_gaussianPDF_eq_one μ (sqNN_ne_zero hσ)

/-- **PhyloSpec's `LogNormal(logMean, logSd)`**: the law of `e^Y` for `Y` normal with mean
`logMean` and standard deviation `logSd`. -/
@[phylospec "phylospec.distributions.LogNormal" "logMean,logSd" ""]
noncomputable def logNormal : PSDistribution (ℝ × PositiveReal) PositiveReal where
  ref := posRef
  dens a x := logNormalPDF a.1 a.2 x
  measurable_dens := by
    refine ENNReal.measurable_ofReal.comp ?_
    simp only [gaussianPDFReal_def, coe_sqNN]
    have h1 : Measurable fun p : (ℝ × PositiveReal) × PositiveReal => ((p.2 : ℝ)) :=
      measurable_subtype_coe.comp measurable_snd
    have h2 : Measurable fun p : (ℝ × PositiveReal) × PositiveReal => ((p.1.2 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
    have h3 : Measurable fun p : (ℝ × PositiveReal) × PositiveReal => p.1.1 :=
      measurable_fst.comp measurable_fst
    exact ((((h2.pow_const 2).const_mul _).sqrt.inv).mul
      ((((h1.log.sub h3).pow_const 2).neg.div ((h2.pow_const 2).const_mul 2)).exp)).div h1
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_posRef (logNormalPDF a.1 a.2)).trans
      (lintegral_logNormalPDF a.1 a.2.2.ne')⟩

@[phylospec_law logNormal
  r"Log-normal: $X = e^Y$ with $Y$ normal of mean $\mu$ (`logMean`) and standard deviation
    $\sigma > 0$ (`logSd`). Random: the value; given: $\mu$ and $\sigma$."
  r"Lebesgue measure on the positive reals."
  r"None: the density integrates to $1$ by the change of variables $x = e^y$ from Mathlib's
    Gaussian (`lintegral_logNormalPDF`)."]
theorem logNormal_law (a : ℝ × PositiveReal) :
    logNormal.law a = posRef.withDensity fun x => logNormalPDF a.1 a.2 x := rfl

/-- **The density of `LogNormal(μ, σ)`.** -/
@[phylospec_display logNormal]
theorem logNormal_density (μ : ℝ) (σ : PositiveReal) (x : PositiveReal) :
    logNormal.dens (μ, σ) x
      = ENNReal.ofReal (1 / (x * σ * Real.sqrt (2 * Real.pi))
          * Real.exp (-(Real.log x - μ) ^ 2 / (2 * σ ^ 2))) := by
  show ENNReal.ofReal (gaussianPDFReal μ (sqNN σ) (Real.log x) / x) = _
  rw [gaussianPDFReal_def]
  simp only [coe_sqNN]
  congr 1
  rw [show 2 * Real.pi * (σ : ℝ) ^ 2 = (σ : ℝ) ^ 2 * (2 * Real.pi) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq σ.2.le]
  field_simp

/-- `logMean = log mean - logSd² / 2`. -/
noncomputable def logMeanOf (a : PositiveReal × PositiveReal) : ℝ × PositiveReal :=
  (Real.log a.1 - (a.2 : ℝ) ^ 2 / 2, a.2)

/-- **PhyloSpec's `LogNormal(mean, logSd)`**: `LogNormal(logMean, logSd)` at
`logMean = log mean - logSd² / 2`, so that `mean` is the mean. -/
@[phylospec "phylospec.distributions.LogNormal" "mean,logSd" ""]
noncomputable def logNormalMean : PSDistribution (PositiveReal × PositiveReal) PositiveReal :=
  logNormal.comap logMeanOf (by
    unfold logMeanOf
    exact ((measurable_subtype_coe.comp measurable_fst).log.sub
      ((measurable_subtype_coe.comp measurable_snd).pow_const 2 |>.div_const 2)).prodMk
      measurable_snd)

@[phylospec_law logNormalMean
  r"Log-normal with mean `mean` $= m$ and log standard deviation $\sigma$: `LogNormal(logMean, logSd)`
    at $\mu = \log m - \sigma^2 / 2$, since the mean of $e^Y$ is $e^{\mu + \sigma^2 / 2}$. Random:
    the value; given: $m$ and $\sigma$."
  r"Lebesgue measure on the positive reals."
  r"None, as for `LogNormal(logMean, logSd)`."]
theorem logNormalMean_law (a : PositiveReal × PositiveReal) :
    logNormalMean.law a = logNormal.law (logMeanOf a) := rfl

/-- **The density of `LogNormal(mean = m, logSd = σ)`**. -/
@[phylospec_display logNormalMean]
theorem logNormalMean_density (m σ : PositiveReal) (x : PositiveReal) :
    logNormalMean.dens (m, σ) x
      = ENNReal.ofReal (1 / (x * σ * Real.sqrt (2 * Real.pi))
          * Real.exp (-(Real.log x - (Real.log m - σ ^ 2 / 2)) ^ 2 / (2 * σ ^ 2))) :=
  logNormal_density _ σ x

/-! ### Gamma and Exponential -/

theorem gammaPDF_pos_eq (a r : ℝ) {x : ℝ} (hx : 0 < x) :
    gammaPDF a r x = ENNReal.ofReal (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) := by
  rw [gammaPDF, gammaPDFReal, ite_eq_left hx.le]

/-- **PhyloSpec's `Gamma(shape, rate)`**: Mathlib's `gammaPDF shape rate`, on the positive reals. -/
@[phylospec "phylospec.distributions.Gamma" "shape,rate" ""]
noncomputable def gammaDist : PSDistribution (PositiveReal × PositiveReal) PositiveReal where
  ref := posRef
  dens a x := gammaPDF a.1 a.2 x
  measurable_dens := by
    have e : Function.uncurry (fun (a : PositiveReal × PositiveReal) (x : PositiveReal) =>
        gammaPDF a.1 a.2 x) = fun p => ENNReal.ofReal ((p.1.2 : ℝ) ^ (p.1.1 : ℝ) /
          Real.Gamma p.1.1 * (p.2 : ℝ) ^ ((p.1.1 : ℝ) - 1) * Real.exp (-((p.1.2 : ℝ) * p.2))) := by
      funext p; exact gammaPDF_pos_eq _ _ p.2.2
    rw [e]
    have ha : Measurable fun p : (PositiveReal × PositiveReal) × PositiveReal => ((p.1.1 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
    have hr : Measurable fun p : (PositiveReal × PositiveReal) × PositiveReal => ((p.1.2 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
    have hx : Measurable fun p : (PositiveReal × PositiveReal) × PositiveReal => ((p.2 : ℝ)) :=
      measurable_subtype_coe.comp measurable_snd
    exact ENNReal.measurable_ofReal.comp ((((hr.pow ha).div
      (measurable_Gamma_pos (measurable_fst.comp measurable_fst))).mul
      (hx.pow (ha.sub_const 1))).mul (hr.mul hx).neg.exp)
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_posRef,
      setLIntegral_congr Ioi_ae_eq_Ici, setLIntegral_eq_of_support_subset]
    · exact lintegral_gammaPDF_eq_one a.1.2 a.2.2
    · intro x hx
      by_contra h
      simp only [mem_Ici, not_le] at h
      exact hx (by rw [gammaPDF, gammaPDFReal, ite_eq_right (not_le.2 h), ENNReal.ofReal_zero])⟩

@[phylospec_law gammaDist
  r"Gamma with shape $\alpha > 0$ and rate $\beta > 0$: Mathlib's `gammaMeasure α β`. Random: the
    value; given: $\alpha$ and $\beta$."
  r"Lebesgue measure on the positive reals."
  r"None: Mathlib proves that the density integrates to $1$ (`lintegral_gammaPDF_eq_one`)."]
theorem gammaDist_law (a : PositiveReal × PositiveReal) :
    gammaDist.law a = posRef.withDensity fun x => gammaPDF a.1 a.2 x := rfl

/-- **The density of `Gamma(α, β)`.** -/
@[phylospec_display gammaDist]
theorem gammaDist_density (α β : PositiveReal) (x : PositiveReal) :
    gammaDist.dens (α, β) x
      = ENNReal.ofReal (β ^ (α : ℝ) / Real.Gamma α * x ^ ((α : ℝ) - 1) * Real.exp (-(β * x))) :=
  gammaPDF_pos_eq _ _ x.2

/-- **PhyloSpec's `Exponential(rate)`**: Mathlib's `exponentialPDF rate`, on the positive reals. -/
@[phylospec "phylospec.distributions.Exponential" "rate" ""]
noncomputable def exponential : PSDistribution PositiveReal PositiveReal :=
  gammaDist.comap (fun r => (⟨1, one_pos⟩, r)) (measurable_const.prodMk measurable_id)

@[phylospec_law exponential
  r"Exponential with rate $r > 0$: Mathlib's `expMeasure r`, the gamma law of shape $1$. Random:
    the value; given: $r$."
  r"Lebesgue measure on the positive reals."
  r"None: Mathlib proves that the density integrates to $1$ (`lintegral_exponentialPDF_eq_one`)."]
theorem exponential_law (r : PositiveReal) :
    exponential.law r = posRef.withDensity fun x => exponentialPDF r x := rfl

/-- **The density of `Exponential(r)`.** -/
@[phylospec_display exponential]
theorem exponential_density (r : PositiveReal) (x : PositiveReal) :
    exponential.dens r x = ENNReal.ofReal (r * Real.exp (-(r * x))) := by
  show gammaPDF 1 r x = _
  rw [gammaPDF_pos_eq _ _ x.2]
  simp

/-! ### Beta -/

/-- **PhyloSpec's `Beta(alpha, beta)`**: Mathlib's `betaPDF alpha beta`, on `[0, 1]`. -/
@[phylospec "phylospec.distributions.Beta" "alpha,beta" ""]
noncomputable def betaDist : PSDistribution (PositiveReal × PositiveReal) Probability where
  ref := unitRef
  dens a x := betaPDF a.1 a.2 x
  measurable_dens := by
    refine ENNReal.measurable_ofReal.comp ?_
    simp only [betaPDFReal, ProbabilityTheory.beta]
    have ha : Measurable fun p : (PositiveReal × PositiveReal) × Probability => ((p.1.1 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
    have hb : Measurable fun p : (PositiveReal × PositiveReal) × Probability => ((p.1.2 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
    have hx : Measurable fun p : (PositiveReal × PositiveReal) × Probability => ((p.2 : ℝ)) :=
      measurable_subtype_coe.comp measurable_snd
    have hab : Measurable fun p : (PositiveReal × PositiveReal) × Probability =>
        Real.Gamma ((p.1.1 : ℝ) + p.1.2) :=
      measurable_Gamma_pos (f := fun p : (PositiveReal × PositiveReal) × Probability =>
        (⟨(p.1.1 : ℝ) + p.1.2, add_pos p.1.1.2 p.1.2.2⟩ : PositiveReal))
        (ha.add hb).subtype_mk
    have hS : MeasurableSet {p : (PositiveReal × PositiveReal) × Probability |
        0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} :=
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) hx).inter
        (measurableSet_lt hx (measurable_const (a := (1 : ℝ))))
    refine Measurable.ite hS ?_ measurable_const
    exact ((measurable_const.div (((measurable_Gamma_pos (measurable_fst.comp measurable_fst)).mul
      (measurable_Gamma_pos (measurable_snd.comp measurable_fst))).div hab)).mul
      (hx.pow (ha.sub_const 1))).mul ((measurable_const.sub hx).pow (hb.sub_const 1))
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_unitRef,
      setLIntegral_eq_of_support_subset]
    · exact lintegral_betaPDF_eq_one a.1.2 a.2.2
    · intro x hx
      by_contra h
      apply hx
      rw [betaPDF, betaPDFReal, ite_eq_right fun h' => h ⟨h'.1.le, h'.2.le⟩, ENNReal.ofReal_zero]⟩

@[phylospec_law betaDist
  r"Beta with shapes $\alpha > 0$ and $\beta > 0$: Mathlib's `betaMeasure α β`. Random: the value;
    given: $\alpha$ and $\beta$."
  r"Lebesgue measure on $[0, 1]$; the density is $0$ at the end points, a null set."
  r"None: Mathlib proves that the density integrates to $1$ (`lintegral_betaPDF_eq_one`)."]
theorem betaDist_law (a : PositiveReal × PositiveReal) :
    betaDist.law a = unitRef.withDensity fun x => betaPDF a.1 a.2 x := rfl

/-- **The density of `Beta(α, β)`**, inside `(0, 1)`. -/
@[phylospec_display betaDist]
theorem betaDist_density (α β : PositiveReal) (x : Probability) (h0 : 0 < (x : ℝ))
    (h1 : (x : ℝ) < 1) :
    betaDist.dens (α, β) x
      = ENNReal.ofReal (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)
          * x ^ ((α : ℝ) - 1) * (1 - x) ^ ((β : ℝ) - 1)) := by
  show ENNReal.ofReal (betaPDFReal α β x) = _
  rw [betaPDFReal, ite_eq_left ⟨h0, h1⟩, ProbabilityTheory.beta, one_div, inv_div]

/-! ### Uniform -/

/-- The arguments of `Uniform`: `lower < upper`. -/
abbrev UniformArgs : Type := {p : ℝ × ℝ // p.1 < p.2}

/-- **PhyloSpec's `Uniform(lower, upper)`**: the density `1 / (upper - lower)` on
`[lower, upper]`. -/
@[phylospec "phylospec.distributions.Uniform" "lower,upper" ""]
noncomputable def uniform : PSDistribution UniformArgs ℝ where
  ref := volume
  dens a x := ENNReal.ofReal (if a.1.1 ≤ x ∧ x ≤ a.1.2 then 1 / (a.1.2 - a.1.1) else 0)
  measurable_dens := by
    refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ ?_ measurable_const)
    · have hl : Measurable fun p : UniformArgs × ℝ => p.1.1.1 :=
        measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)
      have hu : Measurable fun p : UniformArgs × ℝ => p.1.1.2 :=
        measurable_snd.comp (measurable_subtype_coe.comp measurable_fst)
      exact (measurableSet_le hl measurable_snd).inter (measurableSet_le measurable_snd hu)
    · exact measurable_const.div ((measurable_snd.comp (measurable_subtype_coe.comp
        measurable_fst)).sub (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)))
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have e : (fun x : ℝ => ENNReal.ofReal (if a.1.1 ≤ x ∧ x ≤ a.1.2 then 1 / (a.1.2 - a.1.1) else 0))
        = (Icc a.1.1 a.1.2).indicator fun _ => ENNReal.ofReal (1 / (a.1.2 - a.1.1)) := by
      funext x
      by_cases h : a.1.1 ≤ x ∧ x ≤ a.1.2
      · rw [ite_eq_left h, indicator_of_mem (show x ∈ Icc a.1.1 a.1.2 from h)]
      · rw [ite_eq_right h, indicator_of_notMem (show x ∉ Icc a.1.1 a.1.2 from h), ENNReal.ofReal_zero]
    rw [e, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by have := a.2; positivity), one_div,
      inv_mul_cancel₀ (sub_pos.2 a.2).ne', ENNReal.ofReal_one]⟩

@[phylospec_law uniform
  r"Uniform on $[a, b]$, $a$ = `lower` $<$ $b$ = `upper`. Random: the value; given: $a$ and $b$.
    PhyloSpec allows $a = b$, a point mass, which has no density against Lebesgue measure."
  r"Lebesgue measure on $\mathbb{R}$."
  r"None: the density integrates to $(b - a) / (b - a) = 1$."]
theorem uniform_law (a : UniformArgs) :
    uniform.law a = volume.withDensity fun x =>
      ENNReal.ofReal (if a.1.1 ≤ x ∧ x ≤ a.1.2 then 1 / (a.1.2 - a.1.1) else 0) := rfl

/-- **The density of `Uniform(a, b)`.** -/
@[phylospec_display uniform]
theorem uniform_density (a b : ℝ) (h : a < b) (x : ℝ) :
    uniform.dens ⟨(a, b), h⟩ x = ENNReal.ofReal (if a ≤ x ∧ x ≤ b then 1 / (b - a) else 0) := rfl

/-! ### Cauchy -/

/-- A positive real as Mathlib's `ℝ≥0`. -/
def nnOf (γ : PositiveReal) : ℝ≥0 := ⟨γ, γ.2.le⟩

@[simp] theorem coe_nnOf (γ : PositiveReal) : (nnOf γ : ℝ) = γ := rfl

theorem nnOf_ne_zero (γ : PositiveReal) : nnOf γ ≠ 0 := fun h => γ.2.ne' (by
  simpa using congrArg (fun z : ℝ≥0 => (z : ℝ)) h)

/-- **PhyloSpec's `Cauchy(location, scale)`**: Mathlib's `cauchyPDF location scale`. -/
@[phylospec "phylospec.distributions.Cauchy" "location,scale" ""]
noncomputable def cauchy : PSDistribution (ℝ × PositiveReal) ℝ where
  ref := volume
  dens a x := cauchyPDF a.1 (nnOf a.2) x
  measurable_dens := by
    refine ENNReal.measurable_ofReal.comp ?_
    simp only [cauchyPDFReal, coe_nnOf]
    have hg : Measurable fun p : (ℝ × PositiveReal) × ℝ => ((p.1.2 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
    exact (measurable_const.mul hg).mul (((measurable_snd.sub
      (measurable_fst.comp measurable_fst)).pow_const 2).add (hg.pow_const 2)).inv
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_cauchyPDF_eq_one _ (nnOf_ne_zero a.2)⟩

@[phylospec_law cauchy
  r"Cauchy with location $x_0$ and scale $\gamma > 0$: Mathlib's `cauchyMeasure x₀ γ`. Random: the
    value; given: $x_0$ and $\gamma$."
  r"Lebesgue measure on $\mathbb{R}$."
  r"None: Mathlib proves that the density integrates to $1$ (`lintegral_cauchyPDF_eq_one`)."]
theorem cauchy_law (a : ℝ × PositiveReal) :
    cauchy.law a = cauchyMeasure a.1 (nnOf a.2) := by
  rw [cauchyMeasure_of_scale_ne_zero _ (nnOf_ne_zero a.2)]
  rfl

/-- **The density of `Cauchy(x₀, γ)`.** -/
@[phylospec_display cauchy]
theorem cauchy_density (x₀ : ℝ) (γ : PositiveReal) (x : ℝ) :
    cauchy.dens (x₀, γ) x = ENNReal.ofReal (γ / (Real.pi * ((x - x₀) ^ 2 + γ ^ 2))) := by
  show ENNReal.ofReal (cauchyPDFReal x₀ (nnOf γ) x) = _
  simp only [cauchyPDFReal, coe_nnOf]
  congr 1
  field_simp

end PhyloLean.Spec
