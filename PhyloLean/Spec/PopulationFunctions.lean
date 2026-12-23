import PhyloLean.Cites
import PhyloLean.Spec.Bindings
import PhyloLean.Coalescent.PopulationDensity

/-!
# PhyloSpec's coalescent with a population function

`Coalescent(populationSize: PopulationFunction, taxa)` with the population function `f` (a
`SizeFun`, `Coalescent/PopulationFunction.lean`) and the sampling ages `s` of the taxa means
**the coalescent with the size `f`, conditioned on completion**, `coalescentCond f s 0`: the
density `popDens f s 0 / popNorm f s 0` on `refMeasure s` (`Coalescent/PopulationDensity.lean`).
When the intensity `∫₀ᵗ du / N(u)` diverges (`f` a `PopFun`) nothing is conditioned and this is
`treePrior f.timeChange s 0` (`coalescentCond_eq_treePrior`); when it stays bounded, as for an
exponential size with a negative growth rate, the conditioning is what makes it a probability law.

For parametric population functions with a fixed shape the binding is a `PSDistribution`
(`popCoalescent F`), whose density `popDens / popNorm` is jointly measurable in the parameters and
the tree:

| PhyloSpec | Binding | Arguments |
|---|---|---|
| `Coalescent(constantPopulationFunction(populationSize))` | `constantCoalescent s` | `PositiveReal` |
| `Coalescent(exponentialPopulationFunction(populationSize, growthRate))` | `exponentialCoalescent s` | `PositiveReal × ℝ` |
| `Coalescent(exponentialPopulationFunction(…, ancestralPopulationSize))` | `exponentialAsymCoalescent s` | `ExpAsymArgs`: `g ≥ 0` or `N_A ≤ N₀` |
| `Coalescent(logisticPopulationFunction(inflectionAge, carryingCapacity, growthRate))` | `logisticCoalescent s` | `NonNegativeReal × PositiveReal × ℝ` |
| `Coalescent(expansionPopulationFunction(populationSize, growthRate, transitionAge))` | `exponentialPlateauCoalescent s` | `PositiveReal × ℝ × NonNegativeReal` |
| `Coalescent(expansionPopulationFunction(…, ancestralPopulationSize))` | `exponentialPlateauAsymCoalescent s` | `ExponentialPlateauAsymArgs`: `g ≥ 0` or `N_A ≤ N_C` |
| `SkylineCoalescent(populationSizes, changeTimes, taxa)`, `k + 1` epochs | `skylineCoalescent k s` | `SkylineArgs k`: increasing change times |
| `Coalescent(compoundPopulationFunction(…))`, any `SizeFun` | `coalescentCond f s 0` | law level only |

The classic skyline, `SkylineCoalescent(populationSizes, groupSizes, taxa)`, has epochs that end at
coalescences, so no population function of time: it is `classicSkylineCoalescent`
(`Spec/ClassicSkyline.lean`).

**Argument types.** The growth rates are any real numbers: a negative rate is meaningful through
the conditioning. The one exclusion is an ancestral size above the present one with a negative
growth rate, `N_A > N₀`, `g < 0`: that size reaches `0` at a finite age
(`exponentialAsym_eq_zero_of_neg`) and is no size at all, so the arguments are the subtypes
`ExpAsymArgs` and `ExponentialPlateauAsymArgs` with `g ≥ 0 ∨ N_A ≤ N₀`. PhyloSpec's own constraints
(`growthRate > 0` and `N_A < N_C` for `expansionPopulationFunction`) are stronger than needed and not imposed.

**Engines** compute `popDens` without the factor `1 / popNorm`. For `g ≥ 0` (and for the logistic
and skyline sizes, and every `PopFun`) `popNorm = 1` and the two agree; for an exponential or
exponential-plateau size with `g < 0` they differ by `popNorm < 1`, a function of the parameters.

**Tagged** with `@[phylospec]`, the population function as a nested generator, as in
`"populationSize=phylospec.functions.coalescent.exponentialPopulationFunction(populationSize,…)"`:
`lake exe phylospec-map` exports the bindings and `scripts/check-phylospec-map.py` matches the
generator's arguments as well as the distribution's. The compound function stays at the law level: a `PSDistribution` needs
one measurable parameter space, and a vector of population functions of arbitrary shapes has none.

| Theorem | Statement |
|---|---|
| `popCoalescent_law` | **the law at `a` is `coalescentCond (F a) s 0`** |
| `popCoalescent_law_popFun` | for a population function it is `treePrior G.timeChange s 0` |
| `exponentialCoalescent_law_of_nonneg` | with `g ≥ 0`, the coalescent with the time change of `N₀ e^{-g u}` |
| `logisticCoalescent_law`, `skylineCoalescent_law` | the coalescent with the logistic or skyline time change |
| `coalescentCond_constant`, `constantCoalescent_law` | **the constant population function agrees with `Coalescent(populationSize: PositiveReal)`** |
| `skylineCoalescent_zero` | **`SkylineCoalescent` with one epoch is `Coalescent(populationSize: PositiveReal)`** |
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-! ### The generic binding -/

section Generic

variable {Φ : Type*} [MeasurableSpace Φ]

/-- **PhyloSpec's `Coalescent(populationSize: F a, taxa)`** for a family `F` of sizes with a fixed
shape and parameters `a`: the coalescent conditioned on completion, with the density
`popDens (F a) s 0 / popNorm (F a) s 0` on `refMeasure s`. -/
noncomputable def popCoalescent (F : Φ → SizeFun)
    (hF : Measurable fun z : Φ × ℝ => (F z.1).N z.2) (s : ι → NonNegativeReal) :
    PSDistribution Φ (TimeTree ι) where
  ref := refMeasure fun i => (s i : ℝ)
  dens a t := (popNorm (F a) (fun i => (s i : ℝ)) 0)⁻¹ * popDens (F a) (fun i => (s i : ℝ)) 0 t
  measurable_dens := by
    have hd := measurable_popDens_param hF (fun i => (s i : ℝ)) 0
    have hZ : Measurable fun a => popNorm (F a) (fun i => (s i : ℝ)) 0 :=
      hd.lintegral_prod_right' (ν := refMeasure fun i => (s i : ℝ))
    exact (hZ.comp measurable_fst).inv.mul hd
  dens_ne_top a t := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (popNorm_ne_zero _ _ _))
    (popDens_ne_top _ _ _ _)
  isProb a := by
    rw [← coalescentCond_eq_withDensity]
    infer_instance

/-- **The law of `Coalescent(populationSize: F a)` is the coalescent with the size `F a`,
conditioned on completion.** -/
theorem popCoalescent_law (F : Φ → SizeFun) (hF : Measurable fun z : Φ × ℝ => (F z.1).N z.2)
    (s : ι → NonNegativeReal) (a : Φ) :
    (popCoalescent F hF s).law a = coalescentCond (F a) (fun i => (s i : ℝ)) 0 :=
  (coalescentCond_eq_withDensity _ _ _).symm

/-- When `F a` is a population function, the law is the coalescent with its time change. -/
theorem popCoalescent_law_popFun (F : Φ → SizeFun)
    (hF : Measurable fun z : Φ × ℝ => (F z.1).N z.2) (s : ι → NonNegativeReal) {a : Φ}
    (G : PopFun) (h : F a = G.toSizeFun) :
    (popCoalescent F hF s).law a = treePrior G.timeChange (fun i => (s i : ℝ)) 0 := by
  rw [popCoalescent_law, h, coalescentCond_eq_treePrior]

end Generic

/-- **The constant population function agrees with `Coalescent(populationSize: PositiveReal)`.** -/
theorem coalescentCond_constant (s : ι → NonNegativeReal) (θ : PositiveReal) :
    coalescentCond (SizeFun.constant θ.1 θ.2) (fun i => (s i : ℝ)) 0 = (coalescent s).law θ := by
  rw [coalescent_law, ← timeChange_constant θ.1 θ.2, ← coalescentCond_eq_treePrior]
  rfl

/-! ### Constant -/

/-- **`Coalescent(constantPopulationFunction(populationSize = θ))`**: the conditioned coalescent
with the constant size `θ`, whose law is that of `Coalescent(populationSize: PositiveReal)`
(`constantCoalescent_law`). -/
@[phylospec "phylospec.distributions.tree.Coalescent"
  "populationSize=phylospec.functions.coalescent.\
    constantPopulationFunction(populationSize)" "taxa",
  cites kingman1982a kingman1982b rodrigo1999 drummond2002]
noncomputable def constantCoalescent (s : ι → NonNegativeReal) :
    PSDistribution PositiveReal (TimeTree ι) :=
  popCoalescent (fun θ : PositiveReal => SizeFun.constant θ.1 θ.2)
    (by
      show Measurable fun z : PositiveReal × ℝ => (z.1 : ℝ)
      exact measurable_subtype_coe.comp measurable_fst)
    s

/-- **`Coalescent(constantPopulationFunction(θ))` has the law of `Coalescent(θ)`**. -/
@[phylospec_law constantCoalescent
  r"$t$ is a time-tree on the $n$ taxa, sampled at the ages $s_a \ge 0$ (data, `taxa`): a labelled
    ranked tree and the coalescence heights $x_0 < x_1 < \dots < x_{n-2}$ in order of rank
    (`rankHeights`), each above the sampling ages of the tips below it; the formula holds at every
    such tree with distinct coalescence heights, where the density is positive (`SampledAt`,
    `Coalescent/Support.lean`). $\tau_0 < \tau_1 < \cdots < \tau_m$ are $0$, the sampling ages and the
    coalescence heights, without repeats, in increasing order (`eventTime`, `eventCount`), so
    $\tau_0 = 0$: at most $2n$ points ($0$, $n$ sampling ages, $n - 1$ coalescences), so $m \le 2n -
    1$, and $m = n - 1$ with every tip at the present. The sum is over all the $m$ intervals between
    consecutive events, those that end at a sampling age included; $k_i$ is the number of lineages
    in $(\tau_i, \tau_{i+1})$: the tips sampled by $\tau_i$ less the coalescences by $\tau_i$
    (`intervalLineages`). The product has one factor $1/N(x_j)$ for each of the $n - 1$
    coalescences. Every pair of lineages coalesces at rate $1/N(u)$ at the age $u$: in the time of
    the intensity $I$ it is the standard coalescent. The density is defined coalescence by
    coalescence (`popDens`, `popStepDens_eq`); `popDens_eq_intervals` turns it into the sum over
    intervals. Random: the ranked tree and the heights; given: the parameters of $N$ and the
    sampling ages. With the constant size the law is that of `Coalescent(populationSize:
    PositiveReal)` (`coalescent`, `coalescentCond_constant`)."
  r"`refMeasure s`: the sum over the labelled ranked trees of Lebesgue measure $dx_0 \cdots
    dx_{n-2}$ on the heights in order of rank that are valid for the sampling ages, carried to tree
    space."
  r"$Z = 1$: the intensity diverges, so the coalescent completes (`popNorm_popFun`); the law is that
    of `coalescent s` at $\theta$ (`coalescentCond_constant`)."]
theorem constantCoalescent_law (s : ι → NonNegativeReal) (θ : PositiveReal) :
    (constantCoalescent s).law θ = (coalescent s).law θ := by
  rw [constantCoalescent, popCoalescent_law, coalescentCond_constant]

/-! ### Exponential -/

/-- **`Coalescent(exponentialPopulationFunction(populationSize = N₀, growthRate = g))`**, for any
real `g`. -/
@[phylospec "phylospec.distributions.tree.Coalescent"
  "populationSize=phylospec.functions.coalescent.\
    exponentialPopulationFunction(populationSize,growthRate)" "taxa",
  cites kingman1982b slatkin1991 griffiths1994 drummond2002]
noncomputable def exponentialCoalescent (s : ι → NonNegativeReal) :
    PSDistribution (PositiveReal × ℝ) (TimeTree ι) :=
  popCoalescent (fun a : PositiveReal × ℝ => SizeFun.exponential a.1.1 a.2 a.1.2)
    (by
      show Measurable fun z : (PositiveReal × ℝ) × ℝ => z.1.1.1 * Real.exp (-z.1.2 * z.2)
      exact (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).mul
        (Real.measurable_exp.comp (((measurable_snd.comp measurable_fst).neg).mul measurable_snd)))
    s

@[phylospec_law exponentialCoalescent
  r"$t$ is a time-tree on the $n$ taxa, sampled at the ages $s_a \ge 0$ (data, `taxa`): a labelled
    ranked tree and the coalescence heights $x_0 < x_1 < \dots < x_{n-2}$ in order of rank
    (`rankHeights`), each above the sampling ages of the tips below it; the formula holds at every
    such tree with distinct coalescence heights, where the density is positive (`SampledAt`,
    `Coalescent/Support.lean`). $\tau_0 < \tau_1 < \cdots < \tau_m$ are $0$, the sampling ages and the
    coalescence heights, without repeats, in increasing order (`eventTime`, `eventCount`), so
    $\tau_0 = 0$: at most $2n$ points ($0$, $n$ sampling ages, $n - 1$ coalescences), so $m \le 2n -
    1$, and $m = n - 1$ with every tip at the present. The sum is over all the $m$ intervals between
    consecutive events, those that end at a sampling age included; $k_i$ is the number of lineages
    in $(\tau_i, \tau_{i+1})$: the tips sampled by $\tau_i$ less the coalescences by $\tau_i$
    (`intervalLineages`). The product has one factor $1/N(x_j)$ for each of the $n - 1$
    coalescences. Every pair of lineages coalesces at rate $1/N(u)$ at the age $u$: in the time of
    the intensity $I$ it is the standard coalescent. The density is defined coalescence by
    coalescence (`popDens`, `popStepDens_eq`); `popDens_eq_intervals` turns it into the sum over
    intervals. Random: the ranked tree and the heights; given: the parameters of $N$ and the
    sampling ages. $N_0 > 0$ is the size at the present and $g \in \mathbb R$ the growth rate
    (`SizeFun.exponential`); a closed form of $I$ is `integral_inv_exp_size`, and $I(t) = t/N_0$ at
    $g = 0$."
  r"`refMeasure s`: the sum over the labelled ranked trees of Lebesgue measure $dx_0 \cdots
    dx_{n-2}$ on the heights in order of rank that are valid for the sampling ages, carried to tree
    space."
  r"$Z$ (`popNorm`) is the integral over the reference measure of the density without the factor
    $1/Z$: the probability that the coalescent with the size $N$ completes, $0 < Z \le 1$
    (`popNorm_pos`, `popNorm_le_one`). The law is the coalescent conditioned on completion
    (`coalescentCond`). With at least two tips, $Z = 1$ exactly when $I_\infty =
    \lim_{t\to\infty} I(t) = \infty$ (`popNorm_eq_one_iff`). In general $Z$ has no closed form: it is
    $P(T_{\mathrm{MRCA}} < I_\infty)$ under the standard coalescent with the tips at the ages
    $I(s_a)$ (`popNorm_eq`), and with every tip at the present $Z = P(E_1 + \dots + E_{n-1} <
    I_\infty)$, the $E_j$ independent exponential with the rates $\binom{n-j+1}{2}$
    (`popNorm_eq_coalWaits`). Here: $g \ge 0$ gives $I_\infty = \infty$ and $Z = 1$
    (`exponentialCoalescent_law_of_nonneg`); $g < 0$ gives $I_\infty = 1/(|g| N_0)$
    (`intensityLim_exponential_of_neg`) and $Z < 1$, with two tips at the present $Z = 1 -
    e^{-1/(|g| N_0)}$ (`popNorm_exponential_two`)."]
theorem exponentialCoalescent_law (s : ι → NonNegativeReal) (a : PositiveReal × ℝ) :
    (exponentialCoalescent s).law a
      = coalescentCond (SizeFun.exponential a.1.1 a.2 a.1.2) (fun i => (s i : ℝ)) 0 :=
  popCoalescent_law _ _ s a

/-- With `g ≥ 0`, the coalescent with the time change of `N₀ e^{-g u}`. -/
theorem exponentialCoalescent_law_of_nonneg (s : ι → NonNegativeReal) (a : PositiveReal × ℝ)
    (hg : 0 ≤ a.2) :
    (exponentialCoalescent s).law a
      = treePrior (PopFun.exponential a.1.1 a.2 a.1.2 hg).timeChange (fun i => (s i : ℝ)) 0 :=
  popCoalescent_law_popFun _ _ s _ rfl

/-- The arguments of the exponential population function with an ancestral size:
`(N₀, g, N_A)` with `g ≥ 0` or `N_A ≤ N₀` (excluded: `N_A > N₀` with `g < 0`, where the size reaches
`0`). -/
abbrev ExpAsymArgs : Type := {a : PositiveReal × ℝ × PositiveReal // 0 ≤ a.2.1 ∨ a.2.2.1 ≤ a.1.1}

/-- **`Coalescent(exponentialPopulationFunction(populationSize = N₀, growthRate = g,
ancestralPopulationSize = N_A))`**. -/
@[phylospec "phylospec.distributions.tree.Coalescent"
  "populationSize=phylospec.functions.coalescent.\
    exponentialPopulationFunction(populationSize,growthRate,ancestralPopulationSize)" "taxa",
  cites griffiths1994 pybus2002 drummond2002]
noncomputable def exponentialAsymCoalescent (s : ι → NonNegativeReal) :
    PSDistribution ExpAsymArgs (TimeTree ι) :=
  popCoalescent (fun a : ExpAsymArgs =>
      SizeFun.exponentialAsym a.1.1.1 a.1.2.1 a.1.2.2.1 a.1.1.2 a.1.2.2.2 a.2)
    (by
      show Measurable fun z : ExpAsymArgs × ℝ =>
        z.1.1.2.2.1 + (z.1.1.1.1 - z.1.1.2.2.1) * Real.exp (-z.1.1.2.1 * z.2)
      have h0 : Measurable fun z : ExpAsymArgs × ℝ => z.1.1 :=
        measurable_subtype_coe.comp measurable_fst
      have hA : Measurable fun z : ExpAsymArgs × ℝ => (z.1.1.2.2.1 : ℝ) :=
        measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp h0))
      have hN : Measurable fun z : ExpAsymArgs × ℝ => (z.1.1.1.1 : ℝ) :=
        measurable_subtype_coe.comp (measurable_fst.comp h0)
      have hg : Measurable fun z : ExpAsymArgs × ℝ => z.1.1.2.1 :=
        measurable_fst.comp (measurable_snd.comp h0)
      exact hA.add ((hN.sub hA).mul (Real.measurable_exp.comp (hg.neg.mul measurable_snd))))
    s

@[phylospec_law exponentialAsymCoalescent
  r"$t$ is a time-tree on the $n$ taxa, sampled at the ages $s_a \ge 0$ (data, `taxa`): a labelled
    ranked tree and the coalescence heights $x_0 < x_1 < \dots < x_{n-2}$ in order of rank
    (`rankHeights`), each above the sampling ages of the tips below it; the formula holds at every
    such tree with distinct coalescence heights, where the density is positive (`SampledAt`,
    `Coalescent/Support.lean`). $\tau_0 < \tau_1 < \cdots < \tau_m$ are $0$, the sampling ages and the
    coalescence heights, without repeats, in increasing order (`eventTime`, `eventCount`), so
    $\tau_0 = 0$: at most $2n$ points ($0$, $n$ sampling ages, $n - 1$ coalescences), so $m \le 2n -
    1$, and $m = n - 1$ with every tip at the present. The sum is over all the $m$ intervals between
    consecutive events, those that end at a sampling age included; $k_i$ is the number of lineages
    in $(\tau_i, \tau_{i+1})$: the tips sampled by $\tau_i$ less the coalescences by $\tau_i$
    (`intervalLineages`). The product has one factor $1/N(x_j)$ for each of the $n - 1$
    coalescences. Every pair of lineages coalesces at rate $1/N(u)$ at the age $u$: in the time of
    the intensity $I$ it is the standard coalescent. The density is defined coalescence by
    coalescence (`popDens`, `popStepDens_eq`); `popDens_eq_intervals` turns it into the sum over
    intervals. Random: the ranked tree and the heights; given: the parameters of $N$ and the
    sampling ages. $N_0 > 0$ is the size at the present, $N_A > 0$ the ancestral size and $g \in
    \mathbb R$ the growth rate, with $g \ge 0$ or $N_A \le N_0$ (`ExpAsymArgs`): with $g < 0$ and
    $N_A > N_0$ the size reaches $0$ (`exponentialAsym_eq_zero_of_neg`)."
  r"`refMeasure s`: the sum over the labelled ranked trees of Lebesgue measure $dx_0 \cdots
    dx_{n-2}$ on the heights in order of rank that are valid for the sampling ages, carried to tree
    space."
  r"$Z$ (`popNorm`) is the integral over the reference measure of the density without the factor
    $1/Z$: the probability that the coalescent with the size $N$ completes, $0 < Z \le 1$
    (`popNorm_pos`, `popNorm_le_one`). The law is the coalescent conditioned on completion
    (`coalescentCond`). With at least two tips, $Z = 1$ exactly when $I_\infty =
    \lim_{t\to\infty} I(t) = \infty$ (`popNorm_eq_one_iff`). In general $Z$ has no closed form: it is
    $P(T_{\mathrm{MRCA}} < I_\infty)$ under the standard coalescent with the tips at the ages
    $I(s_a)$ (`popNorm_eq`), and with every tip at the present $Z = P(E_1 + \dots + E_{n-1} <
    I_\infty)$, the $E_j$ independent exponential with the rates $\binom{n-j+1}{2}$
    (`popNorm_eq_coalWaits`). Here: $g \ge 0$ or $N_A = N_0$ gives a bounded size, so $I_\infty =
    \infty$ and $Z = 1$; $g < 0$ with $N_A < N_0$ gives a bounded intensity
    (`intensity_exponentialAsym_le_of_neg`), $I_\infty < \infty$ and $Z < 1$."]
theorem exponentialAsymCoalescent_law (s : ι → NonNegativeReal) (a : ExpAsymArgs) :
    (exponentialAsymCoalescent s).law a = coalescentCond
      (SizeFun.exponentialAsym a.1.1.1 a.1.2.1 a.1.2.2.1 a.1.1.2 a.1.2.2.2 a.2)
      (fun i => (s i : ℝ)) 0 :=
  popCoalescent_law _ _ s a

/-! ### Logistic -/

/-- **`Coalescent(logisticPopulationFunction(inflectionAge = t₅₀, carryingCapacity = K,
growthRate = g))`**, for any real `g`. -/
@[phylospec "phylospec.distributions.tree.Coalescent"
  "populationSize=phylospec.functions.coalescent.\
    logisticPopulationFunction(inflectionAge,carryingCapacity,growthRate)" "taxa",
  cites griffiths1994 pybus2002 drummond2002]
noncomputable def logisticCoalescent (s : ι → NonNegativeReal) :
    PSDistribution (NonNegativeReal × PositiveReal × ℝ) (TimeTree ι) :=
  popCoalescent (fun a : NonNegativeReal × PositiveReal × ℝ =>
      SizeFun.logistic a.1.1 a.2.1.1 a.2.2 a.2.1.2)
    (by
      show Measurable fun z : (NonNegativeReal × PositiveReal × ℝ) × ℝ =>
        (z.1.2.1.1 : ℝ) / (1 + Real.exp (z.1.2.2 * (z.2 - z.1.1.1)))
      have hK : Measurable fun z : (NonNegativeReal × PositiveReal × ℝ) × ℝ => (z.1.2.1.1 : ℝ) :=
        measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
      have hg : Measurable fun z : (NonNegativeReal × PositiveReal × ℝ) × ℝ => z.1.2.2 :=
        measurable_snd.comp (measurable_snd.comp measurable_fst)
      have ht : Measurable fun z : (NonNegativeReal × PositiveReal × ℝ) × ℝ => (z.1.1.1 : ℝ) :=
        measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
      exact hK.div (measurable_const.add (Real.measurable_exp.comp
        (hg.mul (measurable_snd.sub ht)))))
    s

/-- The logistic size is a population function for every growth rate: nothing is conditioned. -/
@[phylospec_law logisticCoalescent
  r"$t$ is a time-tree on the $n$ taxa, sampled at the ages $s_a \ge 0$ (data, `taxa`): a labelled
    ranked tree and the coalescence heights $x_0 < x_1 < \dots < x_{n-2}$ in order of rank
    (`rankHeights`), each above the sampling ages of the tips below it; the formula holds at every
    such tree with distinct coalescence heights, where the density is positive (`SampledAt`,
    `Coalescent/Support.lean`). $\tau_0 < \tau_1 < \cdots < \tau_m$ are $0$, the sampling ages and the
    coalescence heights, without repeats, in increasing order (`eventTime`, `eventCount`), so
    $\tau_0 = 0$: at most $2n$ points ($0$, $n$ sampling ages, $n - 1$ coalescences), so $m \le 2n -
    1$, and $m = n - 1$ with every tip at the present. The sum is over all the $m$ intervals between
    consecutive events, those that end at a sampling age included; $k_i$ is the number of lineages
    in $(\tau_i, \tau_{i+1})$: the tips sampled by $\tau_i$ less the coalescences by $\tau_i$
    (`intervalLineages`). The product has one factor $1/N(x_j)$ for each of the $n - 1$
    coalescences. Every pair of lineages coalesces at rate $1/N(u)$ at the age $u$: in the time of
    the intensity $I$ it is the standard coalescent. The density is defined coalescence by
    coalescence (`popDens`, `popStepDens_eq`); `popDens_eq_intervals` turns it into the sum over
    intervals. Random: the ranked tree and the heights; given: the parameters of $N$ and the
    sampling ages. $t_{50} \ge 0$ is the inflection age, $K > 0$ the carrying capacity and $g \in
    \mathbb R$ the growth rate (`SizeFun.logistic`); a closed form of $I$ is
    `integral_inv_logistic_size`, and $I(t) = 2t/K$ at $g = 0$."
  r"`refMeasure s`: the sum over the labelled ranked trees of Lebesgue measure $dx_0 \cdots
    dx_{n-2}$ on the heights in order of rank that are valid for the sampling ages, carried to tree
    space."
  r"$Z = 1$ for every $g$: $N \le K$, so the intensity diverges and the coalescent completes; the
    law is the coalescent with the time change $I$, nothing conditioned (`logisticCoalescent_law`,
    `popNorm_popFun`)."]
theorem logisticCoalescent_law (s : ι → NonNegativeReal) (a : NonNegativeReal × PositiveReal × ℝ) :
    (logisticCoalescent s).law a = treePrior
      (PopFun.logistic a.1.1 a.2.1.1 a.2.2 a.2.1.2).timeChange (fun i => (s i : ℝ)) 0 :=
  popCoalescent_law_popFun _ _ s _ rfl

/-! ### Exponential plateau: PhyloSpec's `expansionPopulationFunction`

Named here for its history forward in time, exponential growth and then a plateau. Expansion, as
GENIE and BEAST X defined it, is exponential growth from an ancestral size: `exponentialAsymCoalescent`
above (CODEPhylo/phylospec#222). -/

/-- **`Coalescent(expansionPopulationFunction(populationSize = N_C, growthRate = g,
transitionAge = x))`**, for any real `g`. -/
@[phylospec "phylospec.distributions.tree.Coalescent"
  "populationSize=phylospec.functions.coalescent.\
    expansionPopulationFunction(populationSize,growthRate,transitionAge)" "taxa",
  cites griffiths1994 pybus2002 drummond2002]
noncomputable def exponentialPlateauCoalescent (s : ι → NonNegativeReal) :
    PSDistribution (PositiveReal × ℝ × NonNegativeReal) (TimeTree ι) :=
  popCoalescent (fun a : PositiveReal × ℝ × NonNegativeReal =>
      SizeFun.exponentialPlateau a.1.1 a.2.1 a.2.2.1 a.1.2)
    (by
      show Measurable fun z : (PositiveReal × ℝ × NonNegativeReal) × ℝ =>
        (z.1.1.1 : ℝ) * Real.exp (-z.1.2.1 * max (z.2 - z.1.2.2.1) 0)
      have hN : Measurable fun z : (PositiveReal × ℝ × NonNegativeReal) × ℝ => (z.1.1.1 : ℝ) :=
        measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
      have hg : Measurable fun z : (PositiveReal × ℝ × NonNegativeReal) × ℝ => z.1.2.1 :=
        measurable_fst.comp (measurable_snd.comp measurable_fst)
      have hx : Measurable fun z : (PositiveReal × ℝ × NonNegativeReal) × ℝ => (z.1.2.2.1 : ℝ) :=
        measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
      exact hN.mul (Real.measurable_exp.comp (hg.neg.mul ((measurable_snd.sub hx).max
        measurable_const))))
    s

@[phylospec_law exponentialPlateauCoalescent
  r"$t$ is a time-tree on the $n$ taxa, sampled at the ages $s_a \ge 0$ (data, `taxa`): a labelled
    ranked tree and the coalescence heights $x_0 < x_1 < \dots < x_{n-2}$ in order of rank
    (`rankHeights`), each above the sampling ages of the tips below it; the formula holds at every
    such tree with distinct coalescence heights, where the density is positive (`SampledAt`,
    `Coalescent/Support.lean`). $\tau_0 < \tau_1 < \cdots < \tau_m$ are $0$, the sampling ages and the
    coalescence heights, without repeats, in increasing order (`eventTime`, `eventCount`), so
    $\tau_0 = 0$: at most $2n$ points ($0$, $n$ sampling ages, $n - 1$ coalescences), so $m \le 2n -
    1$, and $m = n - 1$ with every tip at the present. The sum is over all the $m$ intervals between
    consecutive events, those that end at a sampling age included; $k_i$ is the number of lineages
    in $(\tau_i, \tau_{i+1})$: the tips sampled by $\tau_i$ less the coalescences by $\tau_i$
    (`intervalLineages`). The product has one factor $1/N(x_j)$ for each of the $n - 1$
    coalescences. Every pair of lineages coalesces at rate $1/N(u)$ at the age $u$: in the time of
    the intensity $I$ it is the standard coalescent. The density is defined coalescence by
    coalescence (`popDens`, `popStepDens_eq`); `popDens_eq_intervals` turns it into the sum over
    intervals. Random: the ranked tree and the heights; given: the parameters of $N$ and the
    sampling ages. $N_C > 0$ is the size from the present back to the transition age $t_x \ge 0$,
    and $g \in \mathbb R$ the growth rate beyond it (`SizeFun.exponentialPlateau`); $(u - t_x)^+ = \max(u -
    t_x, 0)$."
  r"`refMeasure s`: the sum over the labelled ranked trees of Lebesgue measure $dx_0 \cdots
    dx_{n-2}$ on the heights in order of rank that are valid for the sampling ages, carried to tree
    space."
  r"$Z$ (`popNorm`) is the integral over the reference measure of the density without the factor
    $1/Z$: the probability that the coalescent with the size $N$ completes, $0 < Z \le 1$
    (`popNorm_pos`, `popNorm_le_one`). The law is the coalescent conditioned on completion
    (`coalescentCond`). With at least two tips, $Z = 1$ exactly when $I_\infty =
    \lim_{t\to\infty} I(t) = \infty$ (`popNorm_eq_one_iff`). In general $Z$ has no closed form: it is
    $P(T_{\mathrm{MRCA}} < I_\infty)$ under the standard coalescent with the tips at the ages
    $I(s_a)$ (`popNorm_eq`), and with every tip at the present $Z = P(E_1 + \dots + E_{n-1} <
    I_\infty)$, the $E_j$ independent exponential with the rates $\binom{n-j+1}{2}$
    (`popNorm_eq_coalWaits`). Here: $g \ge 0$ gives $Z = 1$ (`exponentialPlateauCoalescent_law_of_nonneg`);
    with $g < 0$ the size grows without bound into the past, $I_\infty < \infty$ and $Z < 1$."]
theorem exponentialPlateauCoalescent_law (s : ι → NonNegativeReal)
    (a : PositiveReal × ℝ × NonNegativeReal) :
    (exponentialPlateauCoalescent s).law a
      = coalescentCond (SizeFun.exponentialPlateau a.1.1 a.2.1 a.2.2.1 a.1.2) (fun i => (s i : ℝ)) 0 :=
  popCoalescent_law _ _ s a

theorem exponentialPlateauCoalescent_law_of_nonneg (s : ι → NonNegativeReal)
    (a : PositiveReal × ℝ × NonNegativeReal) (hg : 0 ≤ a.2.1) :
    (exponentialPlateauCoalescent s).law a = treePrior
      (PopFun.exponentialPlateau a.1.1 a.2.1 a.2.2.1 a.1.2 hg).timeChange (fun i => (s i : ℝ)) 0 :=
  popCoalescent_law_popFun _ _ s _ rfl

/-- The arguments of the exponential-plateau population function with an ancestral size:
`(N_C, g, x, N_A)` with `g ≥ 0` or `N_A ≤ N_C`. -/
abbrev ExponentialPlateauAsymArgs : Type :=
  {a : PositiveReal × ℝ × NonNegativeReal × PositiveReal // 0 ≤ a.2.1 ∨ a.2.2.2.1 ≤ a.1.1}

/-- **`Coalescent(expansionPopulationFunction(populationSize = N_C, growthRate = g,
transitionAge = x, ancestralPopulationSize = N_A))`**. -/
@[phylospec "phylospec.distributions.tree.Coalescent"
  "populationSize=phylospec.functions.coalescent.\
    expansionPopulationFunction(populationSize,growthRate,transitionAge,ancestralPopulationSize)" "taxa",
  cites griffiths1994 pybus2002 drummond2002]
noncomputable def exponentialPlateauAsymCoalescent (s : ι → NonNegativeReal) :
    PSDistribution ExponentialPlateauAsymArgs (TimeTree ι) :=
  popCoalescent (fun a : ExponentialPlateauAsymArgs =>
      SizeFun.exponentialPlateauAsym a.1.1.1 a.1.2.1 a.1.2.2.1.1 a.1.2.2.2.1 a.1.1.2 a.1.2.2.2.2 a.2)
    (by
      show Measurable fun z : ExponentialPlateauAsymArgs × ℝ => z.1.1.2.2.2.1 +
        (z.1.1.1.1 - z.1.1.2.2.2.1) * Real.exp (-z.1.1.2.1 * max (z.2 - z.1.1.2.2.1.1) 0)
      have h0 : Measurable fun z : ExponentialPlateauAsymArgs × ℝ => z.1.1 :=
        measurable_subtype_coe.comp measurable_fst
      have hA : Measurable fun z : ExponentialPlateauAsymArgs × ℝ => (z.1.1.2.2.2.1 : ℝ) :=
        measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp h0)))
      have hN : Measurable fun z : ExponentialPlateauAsymArgs × ℝ => (z.1.1.1.1 : ℝ) :=
        measurable_subtype_coe.comp (measurable_fst.comp h0)
      have hg : Measurable fun z : ExponentialPlateauAsymArgs × ℝ => z.1.1.2.1 :=
        measurable_fst.comp (measurable_snd.comp h0)
      have hx : Measurable fun z : ExponentialPlateauAsymArgs × ℝ => (z.1.1.2.2.1.1 : ℝ) :=
        measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp
          (measurable_snd.comp h0)))
      exact hA.add ((hN.sub hA).mul (Real.measurable_exp.comp (hg.neg.mul
        ((measurable_snd.sub hx).max measurable_const)))))
    s

@[phylospec_law exponentialPlateauAsymCoalescent
  r"$t$ is a time-tree on the $n$ taxa, sampled at the ages $s_a \ge 0$ (data, `taxa`): a labelled
    ranked tree and the coalescence heights $x_0 < x_1 < \dots < x_{n-2}$ in order of rank
    (`rankHeights`), each above the sampling ages of the tips below it; the formula holds at every
    such tree with distinct coalescence heights, where the density is positive (`SampledAt`,
    `Coalescent/Support.lean`). $\tau_0 < \tau_1 < \cdots < \tau_m$ are $0$, the sampling ages and the
    coalescence heights, without repeats, in increasing order (`eventTime`, `eventCount`), so
    $\tau_0 = 0$: at most $2n$ points ($0$, $n$ sampling ages, $n - 1$ coalescences), so $m \le 2n -
    1$, and $m = n - 1$ with every tip at the present. The sum is over all the $m$ intervals between
    consecutive events, those that end at a sampling age included; $k_i$ is the number of lineages
    in $(\tau_i, \tau_{i+1})$: the tips sampled by $\tau_i$ less the coalescences by $\tau_i$
    (`intervalLineages`). The product has one factor $1/N(x_j)$ for each of the $n - 1$
    coalescences. Every pair of lineages coalesces at rate $1/N(u)$ at the age $u$: in the time of
    the intensity $I$ it is the standard coalescent. The density is defined coalescence by
    coalescence (`popDens`, `popStepDens_eq`); `popDens_eq_intervals` turns it into the sum over
    intervals. Random: the ranked tree and the heights; given: the parameters of $N$ and the
    sampling ages. $N_C > 0$ is the size from the present back to the transition age $t_x \ge 0$,
    $N_A > 0$ the ancestral size and $g \in \mathbb R$ the growth rate, with $g \ge 0$ or $N_A \le
    N_C$ (`ExponentialPlateauAsymArgs`); $(u - t_x)^+ = \max(u - t_x, 0)$."
  r"`refMeasure s`: the sum over the labelled ranked trees of Lebesgue measure $dx_0 \cdots
    dx_{n-2}$ on the heights in order of rank that are valid for the sampling ages, carried to tree
    space."
  r"$Z$ (`popNorm`) is the integral over the reference measure of the density without the factor
    $1/Z$: the probability that the coalescent with the size $N$ completes, $0 < Z \le 1$
    (`popNorm_pos`, `popNorm_le_one`). The law is the coalescent conditioned on completion
    (`coalescentCond`). With at least two tips, $Z = 1$ exactly when $I_\infty =
    \lim_{t\to\infty} I(t) = \infty$ (`popNorm_eq_one_iff`). In general $Z$ has no closed form: it is
    $P(T_{\mathrm{MRCA}} < I_\infty)$ under the standard coalescent with the tips at the ages
    $I(s_a)$ (`popNorm_eq`), and with every tip at the present $Z = P(E_1 + \dots + E_{n-1} <
    I_\infty)$, the $E_j$ independent exponential with the rates $\binom{n-j+1}{2}$
    (`popNorm_eq_coalWaits`). Here: $g \ge 0$ or $N_A = N_C$ gives a bounded size and $Z = 1$; with
    $g < 0$ and $N_A < N_C$ the size grows without bound into the past, $I_\infty < \infty$ and $Z <
    1$."]
theorem exponentialPlateauAsymCoalescent_law (s : ι → NonNegativeReal) (a : ExponentialPlateauAsymArgs) :
    (exponentialPlateauAsymCoalescent s).law a = coalescentCond
      (SizeFun.exponentialPlateauAsym a.1.1.1 a.1.2.1 a.1.2.2.1.1 a.1.2.2.2.1 a.1.1.2 a.1.2.2.2.2 a.2)
      (fun i => (s i : ℝ)) 0 :=
  popCoalescent_law _ _ s a

/-! ### Skyline -/

/-- The arguments of `SkylineCoalescent` with `k + 1` epochs: the sizes `θ₀, …, θ_k` and the
change times `c₁ < … < c_k`, positive. -/
abbrev SkylineArgs (k : ℕ) : Type :=
  {a : (Fin (k + 1) → PositiveReal) × (Fin k → PositiveReal) // StrictMono fun i => (a.2 i : ℝ)}

/-- The skyline size of the arguments. -/
noncomputable def skylineSize {k : ℕ} (a : SkylineArgs k) : SizeFun :=
  SizeFun.skyline (fun i => (a.1.1 i : ℝ)) (fun i => (a.1.1 i).2) fun i => (a.1.2 i : ℝ)

theorem measurable_skylineSize (k : ℕ) :
    Measurable fun z : SkylineArgs k × ℝ => (skylineSize z.1).N z.2 := by
  show Measurable fun z : SkylineArgs k × ℝ =>
    ((z.1.1.1 (epoch (fun i => (z.1.1.2 i : ℝ)) z.2) : PositiveReal) : ℝ)
  have hc : Measurable fun z : SkylineArgs k × ℝ => fun i => (z.1.1.2 i : ℝ) :=
    measurable_pi_iff.2 fun i => measurable_subtype_coe.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst)))
  have he : Measurable fun z : SkylineArgs k × ℝ => epoch (fun i => (z.1.1.2 i : ℝ)) z.2 :=
    (measurable_epoch_param k).comp (hc.prodMk measurable_snd)
  have hθ : Measurable fun w : SkylineArgs k × Fin (k + 1) => ((w.1.1.1 w.2 : PositiveReal) : ℝ) :=
    measurable_from_prod_countable_left fun j => measurable_subtype_coe.comp
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_subtype_coe))
  exact hθ.comp (f := fun z : SkylineArgs k × ℝ => (z.1, epoch (fun i => (z.1.1.2 i : ℝ)) z.2))
    (measurable_fst.prodMk he)

/-- **PhyloSpec's `SkylineCoalescent(populationSizes = θ, changeTimes = c, taxa)`** with `k + 1`
epochs: the coalescent with the size `θ_i` on the `i`-th epoch. -/
@[phylospec "phylospec.distributions.tree.SkylineCoalescent" "populationSizes,changeTimes" "taxa",
  cites griffiths1994 gill2013]
noncomputable def skylineCoalescent (k : ℕ) (s : ι → NonNegativeReal) :
    PSDistribution (SkylineArgs k) (TimeTree ι) :=
  popCoalescent skylineSize (measurable_skylineSize k) s

/-- The law of `SkylineCoalescent` is the coalescent with the skyline time change. -/
@[phylospec_law skylineCoalescent
  r"$t$ is a time-tree on the $n$ taxa, sampled at the ages $s_a \ge 0$ (data, `taxa`): a labelled
    ranked tree and the coalescence heights $x_0 < x_1 < \dots < x_{n-2}$ in order of rank
    (`rankHeights`), each above the sampling ages of the tips below it; the formula holds at every
    such tree with distinct coalescence heights, where the density is positive (`SampledAt`,
    `Coalescent/Support.lean`). $\tau_0 < \tau_1 < \cdots < \tau_m$ are $0$, the sampling ages and the
    coalescence heights, without repeats, in increasing order (`eventTime`, `eventCount`), so
    $\tau_0 = 0$: at most $2n$ points ($0$, $n$ sampling ages, $n - 1$ coalescences), so $m \le 2n -
    1$, and $m = n - 1$ with every tip at the present. The sum is over all the $m$ intervals between
    consecutive events, those that end at a sampling age included; $k_i$ is the number of lineages
    in $(\tau_i, \tau_{i+1})$: the tips sampled by $\tau_i$ less the coalescences by $\tau_i$
    (`intervalLineages`). The product has one factor $1/N(x_j)$ for each of the $n - 1$
    coalescences. Every pair of lineages coalesces at rate $1/N(u)$ at the age $u$: in the time of
    the intensity $I$ it is the standard coalescent. The density is defined coalescence by
    coalescence (`popDens`, `popStepDens_eq`); `popDens_eq_intervals` turns it into the sum over
    intervals. Random: the ranked tree and the heights; given: the parameters of $N$ and the
    sampling ages. The epochs have the sizes $\theta_0, \theta_1, \dots > 0$ (`populationSizes`) and
    the change times $0 < c_0 < c_1 < \cdots$ (`changeTimes`), one fewer than the sizes. $e(u)$ is
    the number of change times $c_i \le u$ (`epoch`): the size is $\theta_0$ before $c_0$ and
    $\theta_{i+1}$ from $c_i$ on, up to the next change time (`SizeFun.skyline`). $I$ is piecewise
    linear, with the slope $1/\theta_i$ on the epoch of the size $\theta_i$."
  r"`refMeasure s`: the sum over the labelled ranked trees of Lebesgue measure $dx_0 \cdots
    dx_{n-2}$ on the heights in order of rank that are valid for the sampling ages, carried to tree
    space."
  r"$Z = 1$: the size is bounded, so the intensity diverges and the coalescent completes; the law is
    the coalescent with the time change $I$, nothing conditioned (`skylineCoalescent_law`,
    `popNorm_popFun`)."]
theorem skylineCoalescent_law (k : ℕ) (s : ι → NonNegativeReal) (a : SkylineArgs k) :
    (skylineCoalescent k s).law a = treePrior (PopFun.skyline (fun i => (a.1.1 i : ℝ))
      (fun i => (a.1.1 i).2) fun i => (a.1.2 i : ℝ)).timeChange (fun i => (s i : ℝ)) 0 :=
  popCoalescent_law_popFun _ _ s _ rfl

/-- With one epoch the skyline size is the constant size `θ₀`. -/
theorem skylineSize_zero (a : SkylineArgs 0) :
    skylineSize a = SizeFun.constant (a.1.1 0 : ℝ) (a.1.1 0).2 := by
  have hN : (skylineSize a).N = (SizeFun.constant (a.1.1 0 : ℝ) (a.1.1 0).2).N := by
    funext u
    show ((a.1.1 (epoch (fun i => (a.1.2 i : ℝ)) u) : PositiveReal) : ℝ) = (a.1.1 0 : ℝ)
    rw [Subsingleton.elim (α := Fin 1) (epoch (fun i => (a.1.2 i : ℝ)) u) 0]
  generalize skylineSize a = f at hN
  generalize SizeFun.constant (a.1.1 0 : ℝ) (a.1.1 0).2 = g at hN
  cases f; cases g; cases hN; rfl

/-- **The two overloads agree**: `SkylineCoalescent(populationSizes = [θ₀], changeTimes = [])`,
one epoch and no change time, is `Coalescent(populationSize = θ₀)`, at every vector of sampling
ages. Both laws are measures on `TimeTree ι` and are equal as measures. -/
theorem skylineCoalescent_zero (s : ι → NonNegativeReal) (a : SkylineArgs 0) :
    (skylineCoalescent 0 s).law a = (coalescent s).law (a.1.1 0) := by
  rw [skylineCoalescent, popCoalescent_law, skylineSize_zero, coalescentCond_constant]

end PhyloLean.Spec
