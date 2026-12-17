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
| `Coalescent(expansionPopulationFunction(populationSize, growthRate, transitionAge))` | `expansionCoalescent s` | `PositiveReal × ℝ × NonNegativeReal` |
| `Coalescent(expansionPopulationFunction(…, ancestralPopulationSize))` | `expansionAsymCoalescent s` | `ExpansionAsymArgs`: `g ≥ 0` or `N_A ≤ N_C` |
| `SkylineCoalescent(populationSizes, changeTimes, taxa)`, `k + 1` epochs | `skylineCoalescent k s` | `SkylineArgs k`: increasing change times |
| `Coalescent(compoundPopulationFunction(…))`, any `SizeFun` | `coalescentCond f s 0` | law level only |

**Argument types.** The growth rates are any real numbers: a negative rate is meaningful through
the conditioning. The one exclusion is an ancestral size above the present one with a negative
growth rate, `N_A > N₀`, `g < 0`: that size reaches `0` at a finite age
(`exponentialAsym_eq_zero_of_neg`) and is no size at all, so the arguments are the subtypes
`ExpAsymArgs` and `ExpansionAsymArgs` with `g ≥ 0 ∨ N_A ≤ N₀`. PhyloSpec's own constraints
(`growthRate > 0` and `N_A < N_C` for the expansion) are stronger than needed and not imposed.

**Engines** compute `popDens` without the factor `1 / popNorm`. For `g ≥ 0` (and for the logistic
and skyline sizes, and every `PopFun`) `popNorm = 1` and the two agree; for an exponential or
expansion size with `g < 0` they differ by `popNorm < 1`, a function of the parameters.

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
    constantPopulationFunction(populationSize)" "taxa"]
noncomputable def constantCoalescent (s : ι → NonNegativeReal) :
    PSDistribution PositiveReal (TimeTree ι) :=
  popCoalescent (fun θ : PositiveReal => SizeFun.constant θ.1 θ.2)
    (by
      show Measurable fun z : PositiveReal × ℝ => (z.1 : ℝ)
      exact measurable_subtype_coe.comp measurable_fst)
    s

/-- **`Coalescent(constantPopulationFunction(θ))` has the law of `Coalescent(θ)`**. -/
theorem constantCoalescent_law (s : ι → NonNegativeReal) (θ : PositiveReal) :
    (constantCoalescent s).law θ = (coalescent s).law θ := by
  rw [constantCoalescent, popCoalescent_law, coalescentCond_constant]

/-! ### Exponential -/

/-- **`Coalescent(exponentialPopulationFunction(populationSize = N₀, growthRate = g))`**, for any
real `g`. -/
@[phylospec "phylospec.distributions.tree.Coalescent"
  "populationSize=phylospec.functions.coalescent.\
    exponentialPopulationFunction(populationSize,growthRate)" "taxa"]
noncomputable def exponentialCoalescent (s : ι → NonNegativeReal) :
    PSDistribution (PositiveReal × ℝ) (TimeTree ι) :=
  popCoalescent (fun a : PositiveReal × ℝ => SizeFun.exponential a.1.1 a.2 a.1.2)
    (by
      show Measurable fun z : (PositiveReal × ℝ) × ℝ => z.1.1.1 * Real.exp (-z.1.2 * z.2)
      exact (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).mul
        (Real.measurable_exp.comp (((measurable_snd.comp measurable_fst).neg).mul measurable_snd)))
    s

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
    exponentialPopulationFunction(populationSize,growthRate,ancestralPopulationSize)" "taxa"]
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
    logisticPopulationFunction(inflectionAge,carryingCapacity,growthRate)" "taxa"]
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
theorem logisticCoalescent_law (s : ι → NonNegativeReal) (a : NonNegativeReal × PositiveReal × ℝ) :
    (logisticCoalescent s).law a = treePrior
      (PopFun.logistic a.1.1 a.2.1.1 a.2.2 a.2.1.2).timeChange (fun i => (s i : ℝ)) 0 :=
  popCoalescent_law_popFun _ _ s _ rfl

/-! ### Expansion -/

/-- **`Coalescent(expansionPopulationFunction(populationSize = N_C, growthRate = g,
transitionAge = x))`**, for any real `g`. -/
@[phylospec "phylospec.distributions.tree.Coalescent"
  "populationSize=phylospec.functions.coalescent.\
    expansionPopulationFunction(populationSize,growthRate,transitionAge)" "taxa"]
noncomputable def expansionCoalescent (s : ι → NonNegativeReal) :
    PSDistribution (PositiveReal × ℝ × NonNegativeReal) (TimeTree ι) :=
  popCoalescent (fun a : PositiveReal × ℝ × NonNegativeReal =>
      SizeFun.expansion a.1.1 a.2.1 a.2.2.1 a.1.2)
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

theorem expansionCoalescent_law (s : ι → NonNegativeReal)
    (a : PositiveReal × ℝ × NonNegativeReal) :
    (expansionCoalescent s).law a
      = coalescentCond (SizeFun.expansion a.1.1 a.2.1 a.2.2.1 a.1.2) (fun i => (s i : ℝ)) 0 :=
  popCoalescent_law _ _ s a

theorem expansionCoalescent_law_of_nonneg (s : ι → NonNegativeReal)
    (a : PositiveReal × ℝ × NonNegativeReal) (hg : 0 ≤ a.2.1) :
    (expansionCoalescent s).law a = treePrior
      (PopFun.expansion a.1.1 a.2.1 a.2.2.1 a.1.2 hg).timeChange (fun i => (s i : ℝ)) 0 :=
  popCoalescent_law_popFun _ _ s _ rfl

/-- The arguments of the expansion population function with an ancestral size:
`(N_C, g, x, N_A)` with `g ≥ 0` or `N_A ≤ N_C`. -/
abbrev ExpansionAsymArgs : Type :=
  {a : PositiveReal × ℝ × NonNegativeReal × PositiveReal // 0 ≤ a.2.1 ∨ a.2.2.2.1 ≤ a.1.1}

/-- **`Coalescent(expansionPopulationFunction(populationSize = N_C, growthRate = g,
transitionAge = x, ancestralPopulationSize = N_A))`**. -/
@[phylospec "phylospec.distributions.tree.Coalescent"
  "populationSize=phylospec.functions.coalescent.\
    expansionPopulationFunction(populationSize,growthRate,transitionAge,ancestralPopulationSize)" "taxa"]
noncomputable def expansionAsymCoalescent (s : ι → NonNegativeReal) :
    PSDistribution ExpansionAsymArgs (TimeTree ι) :=
  popCoalescent (fun a : ExpansionAsymArgs =>
      SizeFun.expansionAsym a.1.1.1 a.1.2.1 a.1.2.2.1.1 a.1.2.2.2.1 a.1.1.2 a.1.2.2.2.2 a.2)
    (by
      show Measurable fun z : ExpansionAsymArgs × ℝ => z.1.1.2.2.2.1 +
        (z.1.1.1.1 - z.1.1.2.2.2.1) * Real.exp (-z.1.1.2.1 * max (z.2 - z.1.1.2.2.1.1) 0)
      have h0 : Measurable fun z : ExpansionAsymArgs × ℝ => z.1.1 :=
        measurable_subtype_coe.comp measurable_fst
      have hA : Measurable fun z : ExpansionAsymArgs × ℝ => (z.1.1.2.2.2.1 : ℝ) :=
        measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp h0)))
      have hN : Measurable fun z : ExpansionAsymArgs × ℝ => (z.1.1.1.1 : ℝ) :=
        measurable_subtype_coe.comp (measurable_fst.comp h0)
      have hg : Measurable fun z : ExpansionAsymArgs × ℝ => z.1.1.2.1 :=
        measurable_fst.comp (measurable_snd.comp h0)
      have hx : Measurable fun z : ExpansionAsymArgs × ℝ => (z.1.1.2.2.1.1 : ℝ) :=
        measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp
          (measurable_snd.comp h0)))
      exact hA.add ((hN.sub hA).mul (Real.measurable_exp.comp (hg.neg.mul
        ((measurable_snd.sub hx).max measurable_const)))))
    s

theorem expansionAsymCoalescent_law (s : ι → NonNegativeReal) (a : ExpansionAsymArgs) :
    (expansionAsymCoalescent s).law a = coalescentCond
      (SizeFun.expansionAsym a.1.1.1 a.1.2.1 a.1.2.2.1.1 a.1.2.2.2.1 a.1.1.2 a.1.2.2.2.2 a.2)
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
@[phylospec "phylospec.distributions.tree.SkylineCoalescent" "populationSizes,changeTimes" "taxa"]
noncomputable def skylineCoalescent (k : ℕ) (s : ι → NonNegativeReal) :
    PSDistribution (SkylineArgs k) (TimeTree ι) :=
  popCoalescent skylineSize (measurable_skylineSize k) s

/-- The law of `SkylineCoalescent` is the coalescent with the skyline time change. -/
theorem skylineCoalescent_law (k : ℕ) (s : ι → NonNegativeReal) (a : SkylineArgs k) :
    (skylineCoalescent k s).law a = treePrior (PopFun.skyline (fun i => (a.1.1 i : ℝ))
      (fun i => (a.1.1 i).2) fun i => (a.1.2 i : ℝ)).timeChange (fun i => (s i : ℝ)) 0 :=
  popCoalescent_law_popFun _ _ s _ rfl

end PhyloLean.Spec
