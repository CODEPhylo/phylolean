import PhyloLean.Spec.Continuous
import PhyloLean.Spec.Attr

/-!
# `ExponentialMarkovChain`

PhyloSpec's `ExponentialMarkovChain(initialMean, numValues)`: `numValues` positive values, the
first exponential with the mean `initialMean` and each next exponential with the previous value as
its mean (the prior on the population sizes of the classic Bayesian skyline). The density against
Lebesgue measure on the positive reals in each coordinate is

    ∏_i (1 / x_{i-1}) e^{-x_i / x_{i-1}},   x_{-1} = initialMean.

It integrates to `1` (`lintegral_chainDens`): the first value has Mathlib's exponential law
(`lintegral_gammaPDF_eq_one` at shape `1`), and, given it, the rest is the chain started at it.

| Theorem | Statement |
|---|---|
| `lintegral_expMeanDens` | the exponential density of the mean `m` integrates to `1` |
| `lintegral_chainDens` | so does the density of the chain |
| `exponentialMarkovChain_density` | the density as a product |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PhyloLean.Spec

/-- The exponential density of the mean `m` at `x`: `(1/m) e^{-x/m}`. -/
noncomputable def expMeanDens (m x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (m⁻¹ * Real.exp (-(x / m)))

theorem measurable_expMeanDens : Measurable fun p : ℝ × ℝ => expMeanDens p.1 p.2 :=
  ENNReal.measurable_ofReal.comp (measurable_fst.inv.mul
    (Real.measurable_exp.comp (measurable_snd.div measurable_fst).neg))

/-- **The exponential density of a positive mean integrates to `1`** on the positive reals. -/
theorem lintegral_expMeanDens {m : ℝ} (hm : 0 < m) :
    ∫⁻ x : PositiveReal, expMeanDens m x ∂posRef = 1 := by
  have : IsProbabilityMeasure (gammaDist.law (⟨1, one_pos⟩, ⟨m⁻¹, inv_pos.2 hm⟩)) :=
    gammaDist.isProb _
  have h : (gammaDist.law (⟨1, one_pos⟩, ⟨m⁻¹, inv_pos.2 hm⟩)) univ = 1 := measure_univ
  rw [gammaDist_law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [← h]
  refine lintegral_congr fun x => ?_
  show _ = gammaPDF 1 m⁻¹ x
  rw [gammaPDF_pos_eq _ _ x.2, expMeanDens]
  congr 1
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
  congr 2
  ring

/-- The density of the chain of `k` values started at the mean `m`. -/
noncomputable def chainDens : (k : ℕ) → ℝ → (Fin k → PositiveReal) → ℝ≥0∞
  | 0, _, _ => 1
  | k + 1, m, x => expMeanDens m (x 0) * chainDens k (x 0) (Fin.tail x)

theorem measurable_chainDens : ∀ k : ℕ,
    Measurable fun p : ℝ × (Fin k → PositiveReal) => chainDens k p.1 p.2
  | 0 => measurable_const
  | k + 1 => by
    have h0 : Measurable fun p : ℝ × (Fin (k + 1) → PositiveReal) => ((p.2 0 : PositiveReal) : ℝ) :=
      measurable_subtype_coe.comp ((measurable_pi_apply 0).comp measurable_snd)
    have ht : Measurable fun p : ℝ × (Fin (k + 1) → PositiveReal) => Fin.tail p.2 :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply i.succ).comp measurable_snd
    have h1 : Measurable fun p : ℝ × (Fin (k + 1) → PositiveReal) =>
        expMeanDens p.1 (p.2 0) := by
      have hg : Measurable fun p : ℝ × (Fin (k + 1) → PositiveReal) =>
          (p.1, ((p.2 0 : PositiveReal) : ℝ)) := measurable_fst.prodMk h0
      have h := measurable_expMeanDens.comp hg
      exact h
    have h2 : Measurable fun p : ℝ × (Fin (k + 1) → PositiveReal) =>
        chainDens k (p.2 0) (Fin.tail p.2) := by
      have hg : Measurable fun p : ℝ × (Fin (k + 1) → PositiveReal) =>
          (((p.2 0 : PositiveReal) : ℝ), Fin.tail p.2) := h0.prodMk ht
      have h := (measurable_chainDens k).comp hg
      exact h
    have e : (fun p : ℝ × (Fin (k + 1) → PositiveReal) => chainDens (k + 1) p.1 p.2)
        = fun p => expMeanDens p.1 (p.2 0) * chainDens k (p.2 0) (Fin.tail p.2) := by
      funext p; simp only [chainDens]
    rw [e]
    exact h1.mul h2

/-- **The density of the chain integrates to `1`**, from any positive initial mean. -/
theorem lintegral_chainDens : ∀ (k : ℕ) {m : ℝ}, 0 < m →
    ∫⁻ x, chainDens k m x ∂Measure.pi (fun _ : Fin k => posRef) = 1
  | 0, m, _ => by
    simp only [chainDens, lintegral_const, Measure.pi_univ, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
  | k + 1, m, hm => by
    set g : (Fin (k + 1) → PositiveReal) → ℝ≥0∞ := chainDens (k + 1) m
    have hg : Measurable g := by
      have hc : Measurable fun x : Fin (k + 1) → PositiveReal => (m, x) :=
        measurable_const.prodMk measurable_id
      have h := (measurable_chainDens (k + 1)).comp hc
      exact h
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => PositiveReal) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => posRef) 0
    rw [← (hmp.symm e).lintegral_comp hg,
      lintegral_prod (fun z => g (e.symm z)) (hg.comp e.symm.measurable).aemeasurable]
    have hpt : ∀ (a : PositiveReal) (y : Fin k → PositiveReal),
        g (e.symm (a, y)) = expMeanDens m a * chainDens k a y := by
      intro a y
      have hy : e.symm (a, y) = Fin.cons a y := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hy]
      simp only [g, chainDens, Fin.cons_zero, Fin.tail_cons]
    simp_rw [hpt]
    have hin : ∀ a : PositiveReal, ∫⁻ y, expMeanDens m a * chainDens k a y
        ∂Measure.pi (fun _ : Fin k => posRef) = expMeanDens m a := by
      intro a
      have hc : Measurable fun y : Fin k → PositiveReal => ((a : ℝ), y) :=
        measurable_const.prodMk measurable_id
      have h : Measurable fun y : Fin k → PositiveReal => chainDens k a y := by
        have h' := (measurable_chainDens k).comp hc
        exact h'
      rw [lintegral_const_mul _ h, lintegral_chainDens k a.2, mul_one]
    simp_rw [hin]
    exact lintegral_expMeanDens hm

/-- **PhyloSpec's `ExponentialMarkovChain(initialMean, numValues)`** with `numValues = k`: each value
exponential with the previous value as its mean, the first with the mean `initialMean`. -/
@[phylospec "phylospec.distributions.ExponentialMarkovChain" "initialMean" "numValues"]
noncomputable def exponentialMarkovChain (k : ℕ) :
    PSDistribution PositiveReal (Fin k → PositiveReal) where
  ref := Measure.pi fun _ => posRef
  dens m x := chainDens k m x
  measurable_dens := by
    have h := (measurable_chainDens k).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd :
        Measurable fun p : PositiveReal × (Fin k → PositiveReal) => ((p.1 : ℝ), p.2))
    exact h
  dens_ne_top m x := by
    induction k generalizing m with
    | zero => exact ENNReal.one_ne_top
    | succ k ih =>
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ih ⟨_, (x 0).2⟩ (Fin.tail x))
  isProb m := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_chainDens k m.2⟩

/-- The mean of the value `i` of the chain: `initialMean` for the first, else the value before. -/
noncomputable def chainPrev {k : ℕ} (m : ℝ) (x : Fin k → PositiveReal) (i : Fin k) : ℝ :=
  if h : (i : ℕ) = 0 then m else x ⟨i - 1, by omega⟩

@[phylospec_law exponentialMarkovChain
  r"A chain of $k$ = `numValues` positive values: $x_0$ is exponential with the mean $m$ =
    `initialMean`, and each $x_i$ is exponential with the mean $x_{i-1}$, given the values before.
    Random: the values; given: $m > 0$ and $k$."
  r"Lebesgue measure on the positive reals in each coordinate."
  r"None: integrating out the last value leaves the chain one shorter, and the first value has
    Mathlib's exponential law (`lintegral_chainDens`, from `lintegral_gammaPDF_eq_one` at shape
    $1$)."]
theorem exponentialMarkovChain_law (k : ℕ) (m : PositiveReal) :
    (exponentialMarkovChain k).law m = (Measure.pi fun _ => posRef).withDensity (chainDens k m) :=
  rfl

theorem chainDens_eq_prod : ∀ (k : ℕ) (m : ℝ) (x : Fin k → PositiveReal),
    chainDens k m x = ∏ i, ENNReal.ofReal ((chainPrev m x i)⁻¹ * Real.exp (-(x i / chainPrev m x i)))
  | 0, _, _ => rfl
  | k + 1, m, x => by
    rw [chainDens, chainDens_eq_prod k, Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hp : chainPrev (x 0) (Fin.tail x) i = chainPrev m x i.succ := by
      have hs : ((i.succ : Fin (k + 1)) : ℕ) ≠ 0 := by simp
      by_cases h : (i : ℕ) = 0
      · have h0 : (⟨(i.succ : ℕ) - 1, by omega⟩ : Fin (k + 1)) = 0 := by ext; simp [h]
        simp only [chainPrev, h, hs, dite_true, dite_false, h0]
      · have h1 : (⟨(i : ℕ) - 1, by omega⟩ : Fin k).succ = ⟨(i.succ : ℕ) - 1, by omega⟩ := by
          ext; simp; omega
        simp only [chainPrev, h, hs, dite_false, Fin.tail, h1]
    rw [hp]
    rfl

/-- **The density of `ExponentialMarkovChain(m, k)`**: `∏_i (1/x_{i-1}) e^{-x_i/x_{i-1}}`, with
`x_{-1} = m`. -/
@[phylospec_display exponentialMarkovChain]
theorem exponentialMarkovChain_density (k : ℕ) (m : PositiveReal) (x : Fin k → PositiveReal) :
    (exponentialMarkovChain k).dens m x
      = ∏ i, ENNReal.ofReal (1 / chainPrev m x i * Real.exp (-(x i / chainPrev m x i))) := by
  rw [show (exponentialMarkovChain k).dens m x = chainDens k m x from rfl, chainDens_eq_prod]
  simp only [one_div]

/-- The mean of the first value is `initialMean`. -/
@[phylospec_display exponentialMarkovChain]
theorem exponentialMarkovChain_prev_zero (k : ℕ) (m : ℝ) (x : Fin (k + 1) → PositiveReal) :
    chainPrev m x 0 = m :=
  rfl

/-- The mean of each later value is the value before. -/
@[phylospec_display exponentialMarkovChain]
theorem exponentialMarkovChain_prev_succ (k : ℕ) (m : ℝ) (x : Fin (k + 1) → PositiveReal)
    (i : Fin k) : chainPrev m x i.succ = x i.castSucc := by
  have hs : ((i.succ : Fin (k + 1)) : ℕ) ≠ 0 := by simp
  simp only [chainPrev, hs, dite_false]
  congr 2

end PhyloLean.Spec
