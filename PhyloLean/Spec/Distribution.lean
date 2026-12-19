import PhyloLean.Probability.DensityKernel
import Mathlib.Topology.UnitInterval

/-!
# PhyloSpec distributions: a reference measure and a density

The formal meaning of a PhyloSpec distribution, as engines use it: a reference measure on the space
of values (Lebesgue, counting, or `refMeasure s` on time-trees) and a density on it, finite and
measurable jointly in the arguments and the value, whose law at every argument is a probability
measure. The density is what an engine computes; the law is the measure it means.

The reference measure does not depend on the arguments that are random in a model, so the joint
law of arguments and value has the product density (`compProd_eq_withDensity`): this is the step
that `Spec/Model.lean` iterates over a whole model. Arguments that are data, such as the taxa and their sampling
times, are parameters of the definition instead.

| Object | Meaning |
|---|---|
| `PositiveReal`, `NonNegativeReal`, `Probability` | PhyloSpec's numeric types, as subtypes of `ℝ` |
| `PSDistribution Args T` | a distribution on `T` with arguments `Args`: `ref`, `dens` and their properties |
| `D.law a` | the law at the argument `a`, `ref.withDensity (dens a)` |
| `D.kernel` | the distribution as a Markov kernel from its arguments |
| `D.comap f` | the distribution with its arguments computed by `f`: an overload by reparameterisation |

| Theorem | Statement |
|---|---|
| `kernel_apply`, `isMarkovKernel_kernel` | the kernel is the law at each argument, and Markov |
| `compProd_eq_withDensity` | **the joint law of arguments with density `g` and the value has the density `g a · dens a x`** |
| `law_comap` | a reparameterised overload has the law of the original at the computed argument |
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PhyloLean.Spec

/-! ### Numeric types -/

/-- PhyloSpec's `PositiveReal` (and the aliases `Rate`, ...). -/
abbrev PositiveReal : Type := {x : ℝ // 0 < x}

/-- PhyloSpec's `NonNegativeReal` (and the alias `Age`). -/
abbrev NonNegativeReal : Type := {x : ℝ // 0 ≤ x}

/-- PhyloSpec's `PositiveInteger`. -/
abbrev PositiveInteger : Type := {n : ℕ // 0 < n}

/-- PhyloSpec's `Probability`. -/
abbrev Probability : Type := unitInterval

/-! ### Distributions -/

/-- A PhyloSpec distribution on `T` with arguments in `Args`: a reference measure, and a finite
density measurable jointly in the arguments and the value, with a probability law at every
argument. -/
structure PSDistribution (Args T : Type*) [MeasurableSpace Args] [MeasurableSpace T] where
  /-- The reference measure. -/
  ref : Measure T
  [sFinite : SFinite ref]
  /-- The density, what an engine computes. -/
  dens : Args → T → ℝ≥0∞
  measurable_dens : Measurable (Function.uncurry dens)
  dens_ne_top : ∀ a x, dens a x ≠ ∞
  isProb : ∀ a, IsProbabilityMeasure (ref.withDensity (dens a))

namespace PSDistribution

variable {Args Args' T : Type*} [MeasurableSpace Args] [MeasurableSpace Args'] [MeasurableSpace T]
  (D : PSDistribution Args T)

attribute [instance] PSDistribution.sFinite

/-- The law at the argument `a`. -/
noncomputable def law (a : Args) : Measure T := D.ref.withDensity (D.dens a)

instance (a : Args) : IsProbabilityMeasure (D.law a) := D.isProb a

/-- The distribution as a kernel from its arguments. -/
noncomputable def kernel : Kernel Args T := densKernel D.ref D.dens

theorem kernel_apply (a : Args) : D.kernel a = D.law a :=
  densKernel_apply D.measurable_dens a

instance isMarkovKernel_kernel : IsMarkovKernel D.kernel :=
  isMarkovKernel_densKernel D.measurable_dens D.isProb

/-- **The joint law of the arguments and the value**: when the arguments have the law `ν` with
density `g`, the joint law is `ν × ref` with the density `g a · dens a x`. -/
theorem compProd_eq_withDensity {ν : Measure Args} [SFinite ν] {g : Args → ℝ≥0∞}
    (hg : Measurable g) :
    ν.withDensity g ⊗ₘ D.kernel = (ν.prod D.ref).withDensity fun z => g z.1 * D.dens z.1 z.2 :=
  compProd_densKernel_eq_withDensity D.dens_ne_top hg D.measurable_dens

/-- The distribution with its arguments computed from other arguments by `f`: an overload of a
PhyloSpec generator that reparameterises another. -/
noncomputable def comap (f : Args' → Args) (hf : Measurable f) : PSDistribution Args' T where
  ref := D.ref
  dens a := D.dens (f a)
  measurable_dens := D.measurable_dens.comp (hf.prodMap measurable_id)
  dens_ne_top a := D.dens_ne_top (f a)
  isProb a := D.isProb (f a)

/-- A reparameterised overload has the law of the original at the computed argument. -/
theorem law_comap (f : Args' → Args) (hf : Measurable f) (a : Args') :
    (D.comap f hf).law a = D.law (f a) := rfl

end PSDistribution

end PhyloLean.Spec
