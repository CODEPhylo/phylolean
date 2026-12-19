import PhyloLean.Spec.Continuous
import PhyloLean.Spec.Bindings
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# The discrete distributions

PhyloSpec's `Poisson`, `Binomial`, `Geometric`, `Bernoulli`, `Categorical`, `DiscreteUniform` and
`Multinomial`, as
`PSDistribution`s on counting measure. For `Poisson`, `Binomial` and `Geometric` the density at `k`
is the mass Mathlib's law (`poissonMeasure`, `binomial`, `geometricMeasure`) gives to `{k}`, so the
law is Mathlib's (`count_withDensity_singleton`: on a countable space, counting measure with the
density `x ↦ μ {x}` is `μ`), and so is its normalisation. `Bernoulli`, `Categorical` and
`DiscreteUniform` are finite sums.

Domains. `Geometric(p)` counts the failures before the first success, and needs `p > 0`: at `p = 0`
there is no first success and no law (Mathlib puts a point mass at `0` there; here it is excluded,
PhyloSpec allows it). `Bernoulli(p)` has `p ∈ [0, 1]` (PhyloSpec types it `Real`,
CODEPhylo/phylospec#189). `Categorical(probabilities)` is on the positive integers, `1, …, K` for
`K` categories, the probabilities a point of the simplex (`Simplex K`).
`DiscreteUniform(lower, upper)` is on the integers `lower, …, upper`.

| Binding | PhyloSpec |
|---|---|
| `poisson` | `Poisson(rate)` |
| `binomialDist` | `Binomial(numTrials, p)` |
| `geometric` | `Geometric(p)`, the number of failures before the first success |
| `bernoulli` | `Bernoulli(p)` |
| `categorical K` | `Categorical(probabilities)` with `K` categories |
| `discreteUniform` | `DiscreteUniform(lower, upper)` |
| `multinomialDist K` | `Multinomial(numTrials, numEvents = K, probabilities)`, the vector of counts |
| `uniformComposition k` | `RandomComposition(total, numParts = k + 1)`, uniform on the compositions of `total` |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

/-- **On a countable space, counting measure with the density `x ↦ μ {x}` is `μ`.** -/
theorem count_withDensity_singleton {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (μ : Measure X) :
    Measure.count.withDensity (fun x => μ {x}) = μ := by
  conv_rhs => rw [← Measure.sum_smul_dirac μ]
  rw [Measure.count, withDensity_sum]
  congr 1
  funext x
  rw [dirac_withDensity]

/-- A distribution on a countable space with the density `x ↦ μ a {x}`, for probability laws
`μ a` whose singleton masses are measurable in `a`. -/
noncomputable def ofSingletons {Args X : Type*} [MeasurableSpace Args] [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] (μ : Args → Measure X)
    [∀ a, IsProbabilityMeasure (μ a)] (hμ : ∀ x, Measurable fun a => μ a {x}) :
    PSDistribution Args X where
  ref := Measure.count
  dens a x := μ a {x}
  measurable_dens := measurable_from_prod_countable_left hμ
  dens_ne_top _ _ := measure_ne_top _ _
  isProb a := by rw [count_withDensity_singleton]; infer_instance

theorem ofSingletons_law {Args X : Type*} [MeasurableSpace Args] [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] (μ : Args → Measure X)
    [∀ a, IsProbabilityMeasure (μ a)] (hμ : ∀ x, Measurable fun a => μ a {x}) (a : Args) :
    (ofSingletons μ hμ).law a = μ a :=
  count_withDensity_singleton (μ a)

/-! ### Poisson -/

/-- **PhyloSpec's `Poisson(rate)`**: Mathlib's `poissonMeasure rate`. -/
@[phylospec "phylospec.distributions.Poisson" "rate" ""]
noncomputable def poisson : PSDistribution PositiveReal ℕ :=
  ofSingletons (fun r => poissonMeasure (nnOf r)) fun k => by
    simp only [poissonMeasure_singleton, coe_nnOf]
    exact ENNReal.measurable_ofReal.comp (((measurable_subtype_coe.neg.exp).mul
      (measurable_subtype_coe.pow_const k)).div_const _)

@[phylospec_law poisson
  r"Poisson with rate $r > 0$: Mathlib's `poissonMeasure r`. Random: the count; given: $r$."
  r"Counting measure on $\{0, 1, 2, \dots\}$: the density is the probability of each count."
  r"None: Mathlib proves that the probabilities sum to $1$ (`hasSum_one_poissonMeasure`)."]
theorem poisson_law (r : PositiveReal) : poisson.law r = poissonMeasure (nnOf r) :=
  ofSingletons_law _ _ r

/-- **The probability of the count `k` under `Poisson(r)`.** -/
@[phylospec_display poisson]
theorem poisson_density (r : PositiveReal) (k : ℕ) :
    poisson.dens r k = ENNReal.ofReal (Real.exp (-r) * r ^ k / k.factorial) := by
  show poissonMeasure (nnOf r) {k} = _
  rw [poissonMeasure_singleton, coe_nnOf]

/-! ### Binomial -/

theorem measurable_binomial_singleton (k : ℕ) :
    Measurable fun a : ℕ × Probability => binomial a.1 a.2 {k} := by
  have e : (fun a : ℕ × Probability => binomial a.1 a.2 {k})
      = fun a => ENNReal.ofReal ((a.1.choose k : ℝ) * (a.2 : ℝ) ^ k * (1 - (a.2 : ℝ)) ^ (a.1 - k)) :=
    funext fun a => binomial_singleton a.1 k a.2
  rw [e]
  have hp : Measurable fun p : Probability => (p : ℝ) := measurable_subtype_coe
  have h : Measurable fun z : Probability × ℕ =>
      ENNReal.ofReal ((z.2.choose k : ℝ) * (z.1 : ℝ) ^ k * (1 - (z.1 : ℝ)) ^ (z.2 - k)) :=
    measurable_from_prod_countable_left fun n =>
      ENNReal.measurable_ofReal.comp ((measurable_const (a := (n.choose k : ℝ))).mul
        (hp.pow_const k) |>.mul ((measurable_const (a := (1 : ℝ)) |>.sub hp).pow_const (n - k)))
  have h2 := h.comp (measurable_swap (α := ℕ) (β := Probability))
  exact h2

/-- **PhyloSpec's `Binomial(numTrials, p)`**: Mathlib's `binomial numTrials p`. -/
@[phylospec "phylospec.distributions.Binomial" "numTrials,p" ""]
noncomputable def binomialDist : PSDistribution (ℕ × Probability) ℕ :=
  ofSingletons (fun a => binomial a.1 a.2) measurable_binomial_singleton

@[phylospec_law binomialDist
  r"Binomial: the number of successes in $n$ (`numTrials`) independent trials, each a success with
    probability $p$; Mathlib's `binomial n p`. Random: the count; given: $n$ and $p$. $n = 0$ is
    allowed (the count is $0$)."
  r"Counting measure on $\{0, 1, 2, \dots\}$."
  r"None: Mathlib's `binomial n p` is a probability law."]
theorem binomialDist_law (a : ℕ × Probability) : binomialDist.law a = binomial a.1 a.2 :=
  ofSingletons_law _ _ a

/-- **The probability of `k` successes under `Binomial(n, p)`.** -/
@[phylospec_display binomialDist]
theorem binomialDist_density (n : ℕ) (p : Probability) (k : ℕ) :
    binomialDist.dens (n, p) k
      = ENNReal.ofReal (n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k)) :=
  binomial_singleton n k p

/-! ### Geometric -/

/-- A positive probability as a point of `[0, 1]`. -/
def toUnit (p : PosProbability) : Probability := ⟨p.1, p.2.1.le, p.2.2⟩

theorem toUnit_ne_zero (p : PosProbability) : toUnit p ≠ 0 := fun h => p.2.1.ne' (by
  simpa [toUnit] using congrArg (fun z : Probability => (z : ℝ)) h)

/-- **PhyloSpec's `Geometric(p)`**: the number of failures before the first success, Mathlib's
`geometricMeasure p`, for `p > 0`. -/
@[phylospec "phylospec.distributions.Geometric" "p" ""]
noncomputable def geometric : PSDistribution PosProbability ℕ :=
  ofSingletons (fun p => geometricMeasure (toUnit p)) fun k => by
    have e : (fun p : PosProbability => geometricMeasure (toUnit p) {k})
        = fun p : PosProbability => ENNReal.ofReal ((1 - (p : ℝ)) ^ k * (p : ℝ)) := by
      funext p
      rw [geometricMeasure_singleton (toUnit_ne_zero p)]
      rfl
    rw [e]
    have hp : Measurable fun p : PosProbability => (p : ℝ) := measurable_subtype_coe
    exact ENNReal.measurable_ofReal.comp (((measurable_const.sub hp).pow_const k).mul hp)

@[phylospec_law geometric
  r"Geometric: the number of failures before the first success in independent trials, each a
    success with probability $p > 0$; Mathlib's `geometricMeasure p`. Random: the count; given:
    $p$. PhyloSpec allows $p = 0$, where there is no first success and no law."
  r"Counting measure on $\{0, 1, 2, \dots\}$."
  r"None: Mathlib proves that the probabilities sum to $1$ (`hasSum_one_geometricMeasure`)."]
theorem geometric_law (p : PosProbability) : geometric.law p = geometricMeasure (toUnit p) :=
  ofSingletons_law _ _ p

/-- **The probability of `k` failures before the first success under `Geometric(p)`.** -/
@[phylospec_display geometric]
theorem geometric_density (p : PosProbability) (k : ℕ) :
    geometric.dens p k = ENNReal.ofReal ((1 - (p : ℝ)) ^ k * p) := by
  show geometricMeasure (toUnit p) {k} = _
  rw [geometricMeasure_singleton (toUnit_ne_zero p)]
  rfl

/-! ### Bernoulli -/

/-- **PhyloSpec's `Bernoulli(p)`**: `true` with probability `p`, `false` with probability
`1 - p`. -/
@[phylospec "phylospec.distributions.Bernoulli" "p" ""]
noncomputable def bernoulli : PSDistribution Probability Bool where
  ref := Measure.count
  dens p b := ENNReal.ofReal (if b then (p : ℝ) else 1 - p)
  measurable_dens := measurable_from_prod_countable_left fun b => by
    cases b
    · exact ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_subtype_coe)
    · exact ENNReal.measurable_ofReal.comp measurable_subtype_coe
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb p := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype, Fintype.sum_bool, ite_eq_left rfl, ite_eq_right (by decide),
      ← ENNReal.ofReal_add p.2.1 (sub_nonneg.2 p.2.2), add_sub_cancel, ENNReal.ofReal_one]⟩

@[phylospec_law bernoulli
  r"Bernoulli: `true` with probability $p$ and `false` with probability $1 - p$. Random: the
    value; given: $p \in [0, 1]$ (PhyloSpec types $p$ as `Real`; outside $[0, 1]$ there is no
    law)."
  r"Counting measure on $\{\mathrm{false}, \mathrm{true}\}$."
  r"None: $p + (1 - p) = 1$."]
theorem bernoulli_law_singleton (p : Probability) (b : Bool) :
    bernoulli.law p {b} = ENNReal.ofReal (if b then (p : ℝ) else 1 - p) := by
  rw [PSDistribution.law, withDensity_apply _ (measurableSet_singleton b), lintegral_singleton]
  simp only [bernoulli, Measure.count_singleton, mul_one]

/-- **The probability of `b` under `Bernoulli(p)`.** -/
@[phylospec_display bernoulli]
theorem bernoulli_density (p : Probability) (b : Bool) :
    bernoulli.dens p b = ENNReal.ofReal (if b then (p : ℝ) else 1 - p) := rfl

/-! ### Categorical -/

/-- PhyloSpec's `Simplex` with `K` entries: probabilities that sum to `1`. -/
abbrev Simplex (K : ℕ) : Type := {q : Fin K → ℝ // (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}

/-- The probability of the category `n` (`1, …, K`), `0` past `K`. -/
noncomputable def catProb {K : ℕ} (q : Fin K → ℝ) (n : PositiveInteger) : ℝ :=
  if h : n.1 ≤ K then q ⟨n.1 - 1, by have := n.2; omega⟩ else 0

/-- **PhyloSpec's `Categorical(probabilities)`** with `K` categories: the category `n ∈ {1, …, K}`
with probability `probabilities[n - 1]`. -/
@[phylospec "phylospec.distributions.Categorical" "probabilities" ""]
noncomputable def categorical (K : ℕ) : PSDistribution (Simplex K) PositiveInteger where
  ref := Measure.count
  dens q n := ENNReal.ofReal (catProb q.1 n)
  measurable_dens := measurable_from_prod_countable_left fun n => by
    show Measurable fun q : Simplex K => ENNReal.ofReal (catProb q.1 n)
    unfold catProb
    split_ifs
    · exact ENNReal.measurable_ofReal.comp ((measurable_pi_apply _).comp measurable_subtype_coe)
    · exact measurable_const
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb q := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
    let e : Fin K ↪ PositiveInteger := ⟨fun i => ⟨i.1 + 1, Nat.succ_pos _⟩, fun i j h => by
      simpa [Fin.ext_iff] using congrArg Subtype.val h⟩
    have he : ∀ i : Fin K, ((e i : PositiveInteger) : ℕ) = i.1 + 1 := fun _ => rfl
    rw [tsum_eq_sum (s := Finset.univ.map e), Finset.sum_map]
    · have h : ∀ i : Fin K, ENNReal.ofReal (catProb q.1 (e i)) = ENNReal.ofReal (q.1 i) := fun i => by
        unfold catProb
        rw [dite_eq_left (by rw [he]; omega)]
        congr 2
      simp_rw [h]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => q.2.1 i, q.2.2, ENNReal.ofReal_one]
    · intro n hn
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hn
      rw [catProb, dite_eq_right, ENNReal.ofReal_zero]
      intro hK
      apply hn ⟨n.1 - 1, by have := n.2; omega⟩
      apply Subtype.ext
      rw [he]
      have := n.2
      simp only
      omega⟩

@[phylospec_law categorical
  r"Categorical with $K$ categories: the category $n \in \{1, \dots, K\}$ with probability
    $q_{n-1}$, $q$ = `probabilities` a point of the simplex. Random: the category; given: $q$."
  r"Counting measure on the positive integers; the density is $0$ past $K$."
  r"None: the probabilities sum to $1$."]
theorem categorical_law_singleton (K : ℕ) (q : Simplex K) (n : PositiveInteger) :
    (categorical K).law q {n} = ENNReal.ofReal (catProb q.1 n) := by
  rw [PSDistribution.law, withDensity_apply _ (measurableSet_singleton n), lintegral_singleton]
  simp only [categorical, Measure.count_singleton, mul_one]

/-- **The probability of the category `n ≤ K` under `Categorical(q)`**: `q_{n-1}`. -/
@[phylospec_display categorical]
theorem categorical_density (K : ℕ) (q : Fin K → ℝ) (hq : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1)
    (n : PositiveInteger) (hn : n.1 ≤ K) :
    (categorical K).dens ⟨q, hq⟩ n = ENNReal.ofReal (q ⟨n.1 - 1, by have := n.2; omega⟩) := by
  show ENNReal.ofReal (catProb q n) = _
  rw [catProb, dite_eq_left hn]

/-! ### DiscreteUniform -/

/-- The arguments of `DiscreteUniform`: `lower ≤ upper`. -/
abbrev DiscreteUniformArgs : Type := {p : ℤ × ℤ // p.1 ≤ p.2}

/-- **PhyloSpec's `DiscreteUniform(lower, upper)`**: each integer of `lower, …, upper` with
probability `1 / (upper - lower + 1)`. -/
@[phylospec "phylospec.distributions.DiscreteUniform" "lower,upper" ""]
noncomputable def discreteUniform : PSDistribution DiscreteUniformArgs ℤ where
  ref := Measure.count
  dens a z := ENNReal.ofReal (if a.1.1 ≤ z ∧ z ≤ a.1.2 then 1 / ((a.1.2 - a.1.1 + 1 : ℤ) : ℝ) else 0)
  measurable_dens := measurable_of_countable _
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_eq_sum (s := Finset.Icc a.1.1 a.1.2)]
    · have h : ∀ z ∈ Finset.Icc a.1.1 a.1.2, ENNReal.ofReal (if a.1.1 ≤ z ∧ z ≤ a.1.2 then
          1 / ((a.1.2 - a.1.1 + 1 : ℤ) : ℝ) else 0)
          = ENNReal.ofReal (1 / ((a.1.2 - a.1.1 + 1 : ℤ) : ℝ)) := fun z hz => by
        rw [ite_eq_left (Finset.mem_Icc.1 hz)]
      rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
      have hpos : (0 : ℤ) < a.1.2 - a.1.1 + 1 := by have := a.2; omega
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have : (((a.1.2 + 1 - a.1.1).toNat : ℕ) : ℝ) = ((a.1.2 - a.1.1 + 1 : ℤ) : ℝ) := by
        rw [show a.1.2 + 1 - a.1.1 = a.1.2 - a.1.1 + 1 by ring]
        exact_mod_cast Int.toNat_of_nonneg hpos.le
      rw [this, mul_one_div_cancel (by exact_mod_cast hpos.ne'), ENNReal.ofReal_one]
    · intro z hz
      rw [ite_eq_right (fun h => hz (Finset.mem_Icc.2 h)), ENNReal.ofReal_zero]⟩

@[phylospec_law discreteUniform
  r"Discrete uniform on the integers $a$ = `lower`, …, $b$ = `upper`, $a \le b$: each with
    probability $1 / (b - a + 1)$. Random: the integer; given: $a$ and $b$."
  r"Counting measure on the integers."
  r"None: $b - a + 1$ values, each of probability $1 / (b - a + 1)$."]
theorem discreteUniform_law_singleton (a : DiscreteUniformArgs) (z : ℤ) :
    discreteUniform.law a {z}
      = ENNReal.ofReal (if a.1.1 ≤ z ∧ z ≤ a.1.2 then 1 / ((a.1.2 - a.1.1 + 1 : ℤ) : ℝ) else 0) := by
  rw [PSDistribution.law, withDensity_apply _ (measurableSet_singleton z), lintegral_singleton]
  simp only [discreteUniform, Measure.count_singleton, mul_one]

/-- **The probability of `z` under `DiscreteUniform(a, b)`.** -/
@[phylospec_display discreteUniform]
theorem discreteUniform_density (a b : ℤ) (h : a ≤ b) (z : ℤ) :
    discreteUniform.dens ⟨(a, b), h⟩ z
      = ENNReal.ofReal (if a ≤ z ∧ z ≤ b then 1 / ((b - a + 1 : ℤ) : ℝ) else 0) := rfl


/-! ### Multinomial -/

/-- The probability of the counts `k` (of the `K` events) in `n` trials with the event
probabilities `q`: the multinomial coefficient times `∏ q_i ^ k_i` if the counts sum to `n`, else
`0`. -/
noncomputable def multinomialProb {K : ℕ} (n : ℕ) (q : Fin K → ℝ) (k : Fin K → ℕ) : ℝ :=
  if ∑ i, k i = n then (Nat.multinomial Finset.univ k : ℝ) * ∏ i, q i ^ k i else 0

/-- **PhyloSpec's `Multinomial(numTrials, numEvents, probabilities)`** with `K` = `numEvents`
events: the counts of the events in `numTrials` independent trials. -/
@[phylospec "phylospec.distributions.Multinomial" "numTrials,probabilities" "numEvents"]
noncomputable def multinomialDist (K : ℕ) : PSDistribution (ℕ × Simplex K) (Fin K → ℕ) where
  ref := Measure.count
  dens a k := ENNReal.ofReal (multinomialProb a.1 a.2.1 k)
  measurable_dens := by
    refine measurable_from_prod_countable_left fun k => ?_
    show Measurable fun a : ℕ × Simplex K => ENNReal.ofReal (multinomialProb a.1 a.2.1 k)
    have h : Measurable fun z : Simplex K × ℕ => ENNReal.ofReal (multinomialProb z.2 z.1.1 k) :=
      measurable_from_prod_countable_left fun n => by
        show Measurable fun q : Simplex K => ENNReal.ofReal (multinomialProb n q.1 k)
        unfold multinomialProb
        split_ifs
        · have hq : Measurable fun q : Simplex K => ∏ i, q.1 i ^ k i :=
            Finset.measurable_prod (f := fun i (q : Simplex K) => q.1 i ^ k i) Finset.univ
              fun i _ => ((measurable_pi_apply i).comp measurable_subtype_coe).pow_const _
          exact ENNReal.measurable_ofReal.comp (measurable_const.mul hq)
        · exact measurable_const
    exact h.comp measurable_swap
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_eq_sum (s := Finset.univ.piAntidiag a.1)]
    · have hnn : ∀ k ∈ Finset.univ.piAntidiag a.1, 0 ≤ multinomialProb a.1 a.2.1 k := fun k _ => by
        unfold multinomialProb
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (a.2.2.1 i) _)
        · exact le_rfl
      rw [← ENNReal.ofReal_sum_of_nonneg hnn]
      have e : ∑ k ∈ Finset.univ.piAntidiag a.1, multinomialProb a.1 a.2.1 k
          = (∑ i, a.2.1 i) ^ a.1 := by
        rw [Finset.sum_pow_eq_sum_piAntidiag]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [multinomialProb, ite_eq_left (by simpa using (Finset.mem_piAntidiag.1 hk).1)]
      rw [e, a.2.2.2, one_pow, ENNReal.ofReal_one]
    · intro k hk
      rw [multinomialProb, ite_eq_right fun h => hk (by simp [h]), ENNReal.ofReal_zero]⟩

@[phylospec_law multinomialDist
  r"Multinomial: the counts $k_1, \dots, k_K$ of $K$ (`numEvents`) events in $n$ (`numTrials`)
    independent trials, each the event $i$ with probability $q_i$ ($q$ = `probabilities`, a point
    of the simplex). The value is the vector of counts (PhyloSpec types it `NonNegativeInteger`, CODEPhylo/phylospec#212).
    Random: the counts; given: $n$ and $q$; data: $K$."
  r"Counting measure on the count vectors $\{0, 1, 2, \dots\}^K$; the density is $0$ unless the
    counts sum to $n$."
  r"None: the multinomial theorem, $(q_1 + \dots + q_K)^n = 1$ (`Finset.sum_pow_eq_sum_piAntidiag`)."]
theorem multinomialDist_law_singleton (K : ℕ) (a : ℕ × Simplex K) (k : Fin K → ℕ) :
    (multinomialDist K).law a {k} = ENNReal.ofReal (multinomialProb a.1 a.2.1 k) := by
  rw [PSDistribution.law, withDensity_apply _ (measurableSet_singleton k), lintegral_singleton]
  simp only [multinomialDist, Measure.count_singleton, mul_one]

/-- **The probability of the counts `k` summing to `n`**: `n! / (k_1! ⋯ k_K!) · ∏ q_i ^ k_i`. -/
@[phylospec_display multinomialDist]
theorem multinomialDist_density (K n : ℕ) (q : Fin K → ℝ) (hq : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1)
    (k : Fin K → ℕ) (hk : ∑ i, k i = n) :
    (multinomialDist K).dens (n, ⟨q, hq⟩) k
      = ENNReal.ofReal ((n.factorial / ∏ i, ((k i).factorial : ℝ)) * ∏ i, q i ^ k i) := by
  show ENNReal.ofReal (multinomialProb n q k) = _
  rw [multinomialProb, ite_eq_left hk]
  have hs := Nat.multinomial_spec Finset.univ k
  rw [hk] at hs
  have hp : (∏ i, ((k i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have e : (Nat.multinomial Finset.univ k : ℝ) = n.factorial / ∏ i, ((k i).factorial : ℝ) := by
    rw [eq_div_iff hp, mul_comm]
    exact_mod_cast hs
  rw [e]


/-! ### `RandomComposition` -/

/-- The compositions of `n` into `K` parts: the vectors of `K` positive integers summing to `n`. -/
noncomputable def compositionsOf (K n : ℕ) : Finset (Fin K → PositiveInteger) :=
  (Finset.Nat.antidiagonalTuple K n).preimage (fun x i => (x i : ℕ))
    (Function.Injective.injOn fun _ _ h => funext fun i => Subtype.ext (congrFun h i))

theorem mem_compositionsOf {K n : ℕ} {x : Fin K → PositiveInteger} :
    x ∈ compositionsOf K n ↔ ∑ i, (x i : ℕ) = n := by
  rw [compositionsOf, Finset.mem_preimage, Finset.Nat.mem_antidiagonalTuple]

/-- The number of compositions of `n` into `K` positive parts. -/
noncomputable def numCompositions (K n : ℕ) : ℕ := (compositionsOf K n).card

/-- **There is a composition of `n` into `k + 1` parts when `k + 1 ≤ n`**: `(1, …, 1, n - k)`. -/
theorem numCompositions_pos {k n : ℕ} (h : k + 1 ≤ n) : 0 < numCompositions (k + 1) n := by
  refine Finset.card_pos.2 ⟨fun i => if i = Fin.last k then ⟨n - k, by omega⟩ else ⟨1, one_pos⟩, ?_⟩
  rw [mem_compositionsOf, Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_lt_last _ |>.ne, ite_false, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

open Finset in
/-- **Stars and bars**: there are `binom(n - 1, k)` compositions of `n` into `k + 1` positive parts.
Subtracting `1` from every part is a bijection onto the `k + 1` natural numbers summing to
`n - (k + 1)`, which Mathlib counts (`Finset.card_finsuppAntidiag_nat_eq_choose`). -/
theorem numCompositions_eq_choose {k n : ℕ} (h : k + 1 ≤ n) :
    numCompositions (k + 1) n = (n - 1).choose k := by
  have hc : Finset.card ((univ : Finset (Fin (k + 1))).finsuppAntidiag (n - (k + 1)))
      = (n - 1).choose k := by
    rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin,
      show k + 1 + (n - (k + 1)) - 1 = n - 1 by omega,
      show n - (k + 1) = (n - 1) - k by omega, Nat.choose_symm (by omega)]
  rw [← hc, numCompositions]
  refine Finset.card_nbij' (fun x => Finsupp.equivFunOnFinite.symm fun i => (x i : ℕ) - 1)
    (fun y i => ⟨y i + 1, Nat.succ_pos _⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_coe, mem_compositionsOf] at hx
    rw [mem_coe, mem_finsuppAntidiag]
    refine ⟨?_, by simp⟩
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    have h1 : ∑ i, ((x i : ℕ) - 1 + 1) = ∑ i, (x i : ℕ) :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (x i).2
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  · intro y hy
    rw [mem_coe, mem_finsuppAntidiag] at hy
    rw [mem_coe, mem_compositionsOf]
    have h2 : ∑ i, ((y i : ℕ) + 1) = ∑ i, y i + (k + 1) := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have h3 : ∑ i, y i = n - (k + 1) := hy.1
    show ∑ i, (y i + 1) = n
    omega
  · intro x _; funext i; exact Subtype.ext (by simp [Nat.sub_add_cancel (x i).2])
  · intro y _; ext i; simp

/-- The arguments of `RandomComposition` with `k + 1` parts: a total of at least `k + 1`. -/
abbrev CompositionArgs (k : ℕ) : Type := {n : ℤ // (k : ℤ) + 1 ≤ n}

/-- **PhyloSpec's `RandomComposition(total, numParts)`** with `numParts = k + 1`: the uniform law on
the compositions of `total` into `k + 1` positive parts. -/
@[phylospec "phylospec.distributions.RandomComposition" "total" "numParts"]
noncomputable def uniformComposition (k : ℕ) :
    PSDistribution (CompositionArgs k) (Fin (k + 1) → PositiveInteger) where
  ref := Measure.count
  dens a x := if x ∈ compositionsOf (k + 1) a.1.toNat
    then ((numCompositions (k + 1) a.1.toNat : ℝ≥0∞))⁻¹ else 0
  measurable_dens := measurable_from_prod_countable_left fun _ => measurable_of_countable _
  dens_ne_top a x := by
    have hpos := numCompositions_pos (k := k) (n := a.1.toNat) (by have := a.2; omega)
    split_ifs
    · exact ENNReal.inv_ne_top.2 (by exact_mod_cast hpos.ne')
    · exact ENNReal.zero_ne_top
  isProb a := ⟨by
    have hpos := numCompositions_pos (k := k) (n := a.1.toNat) (by have := a.2; omega)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_eq_sum (s := compositionsOf (k + 1) a.1.toNat)
        (fun x hx => by simp only [hx, ite_false])]
    rw [Finset.sum_ite_of_true (fun x hx => hx), Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _)⟩

@[phylospec_law uniformComposition
  r"The uniform law on the compositions of $n$ = `total` into $k + 1$ = `numParts` positive
    integers, the vectors $(x_0, \dots, x_k)$ of positive integers with $\sum_i x_i = n$: each has
    the probability $1 / N_{k+1}(n)$, $N_{k+1}(n) = \binom{n-1}{k}$ the number of compositions
    (`numCompositions`; stars and bars, `numCompositions_eq_choose`). Random: the vector; given:
    $n$ and $k$, with $k + 1 \le n$ (PhyloSpec's constraint `numParts ≤ total`). PhyloSpec calls it
    `RandomComposition`; renaming it `UniformComposition` is CODEPhylo/phylospec#213."
  r"Counting measure on the vectors of $k + 1$ positive integers."
  r"None: the density is $1 / N_{k+1}(n)$ on the $N_{k+1}(n)$ compositions, and $N_{k+1}(n) > 0$
    (`numCompositions_pos`: $(1, \dots, 1, n - k)$ is one)."]
theorem uniformComposition_law_singleton (k : ℕ) (a : CompositionArgs k)
    (x : Fin (k + 1) → PositiveInteger) :
    (uniformComposition k).law a {x}
      = if ∑ i, (x i : ℕ) = a.1.toNat then ((numCompositions (k + 1) a.1.toNat : ℝ≥0∞))⁻¹ else 0 := by
  rw [PSDistribution.law, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  simp only [uniformComposition, Measure.count_singleton, mul_one, mem_compositionsOf]

/-- **The density of `RandomComposition(n, k + 1)`**: `1 / binom(n - 1, k)` on the compositions. -/
@[phylospec_display uniformComposition]
theorem uniformComposition_density (k n : ℕ) (h : (k : ℤ) + 1 ≤ (n : ℤ))
    (x : Fin (k + 1) → PositiveInteger) :
    (uniformComposition k).dens ⟨(n : ℤ), h⟩ x
      = if ∑ i, (x i : ℕ) = n then 1 / ((n - 1).choose k : ℝ≥0∞) else 0 := by
  show (if x ∈ compositionsOf (k + 1) (n : ℤ).toNat
    then ((numCompositions (k + 1) (n : ℤ).toNat : ℝ≥0∞))⁻¹ else 0) = _
  simp only [Int.toNat_natCast, mem_compositionsOf, one_div,
    numCompositions_eq_choose (k := k) (n := n) (by omega)]

end PhyloLean.Spec
