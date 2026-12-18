import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.WithDensity

/-!
# Priors with a density, as kernels in their parameters

A family of priors `μ.withDensity (D φ)` on a space `X`, indexed by parameters `φ` in a measurable
space `Φ`, with the density `D` measurable jointly in the parameters and the point. As a kernel
from `Φ` to `X` it composes with a prior on the parameters: when that prior is `ν` with density
`g`, the joint prior of parameters and point is `ν × μ` with the density `g φ · D φ x`. The
coalescent (`coalKernel`) and the birth-death prior (`bdKernel`) are of this form, with `μ` the
reference measure on tree space.

| Object | Meaning |
|---|---|
| `densKernel μ D` | the kernel `φ ↦ μ.withDensity (D φ)` |

| Theorem | Statement |
|---|---|
| `densKernel_apply` | at `φ` it is `μ.withDensity (D φ)` |
| `isSFiniteKernel_densKernel` | it is s-finite when `μ` is and `D` is finite |
| `isMarkovKernel_densKernel` | it is Markov when each `μ.withDensity (D φ)` is a probability measure |
| `compProd_densKernel_eq_withDensity` | **`ν.withDensity g ⊗ₘ densKernel μ D = (ν × μ).withDensity (g φ · D φ x)`** |
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PhyloLean

variable {Φ X : Type*} [MeasurableSpace Φ] [MeasurableSpace X]

/-- The kernel `φ ↦ μ.withDensity (D φ)`. -/
noncomputable def densKernel (μ : Measure X) [SFinite μ] (D : Φ → X → ℝ≥0∞) : Kernel Φ X :=
  Kernel.withDensity (Kernel.const Φ μ) D

variable {μ : Measure X} {D : Φ → X → ℝ≥0∞}

theorem densKernel_apply [SFinite μ] (hD : Measurable (Function.uncurry D)) (φ : Φ) :
    densKernel μ D φ = μ.withDensity (D φ) := by
  rw [densKernel, Kernel.withDensity_apply _ hD, Kernel.const_apply]

instance isSFiniteKernel_densKernel [SFinite μ] [h : Fact (∀ φ x, D φ x ≠ ∞)] :
    IsSFiniteKernel (densKernel μ D) := by
  unfold densKernel
  exact Kernel.IsSFiniteKernel.withDensity _ h.out

theorem isMarkovKernel_densKernel [SFinite μ] (hD : Measurable (Function.uncurry D))
    (h : ∀ φ, IsProbabilityMeasure (μ.withDensity (D φ))) : IsMarkovKernel (densKernel μ D) :=
  ⟨fun φ => by rw [densKernel_apply hD]; exact h φ⟩

/-- **The joint prior of the parameters and the point.** If the prior on the parameters is `ν`
with density `g`, the joint prior `ν.withDensity g ⊗ₘ densKernel μ D` is `ν × μ` with the density
`g φ · D φ x`. -/
theorem compProd_densKernel_eq_withDensity [SFinite μ] (hDf : ∀ φ x, D φ x ≠ ∞)
    {ν : Measure Φ} [SFinite ν] {g : Φ → ℝ≥0∞} (hg : Measurable g)
    (hD : Measurable (Function.uncurry D)) :
    ν.withDensity g ⊗ₘ densKernel μ D = (ν.prod μ).withDensity fun z => g z.1 * D z.1 z.2 := by
  have : Fact (∀ φ x, D φ x ≠ ∞) := ⟨hDf⟩
  ext A hA
  rw [Measure.compProd_apply hA, lintegral_withDensity_eq_lintegral_mul _ hg
      (Kernel.measurable_kernel_prodMk_left hA), withDensity_apply _ hA,
    ← lintegral_indicator hA]
  have hm : Measurable (A.indicator fun z : Φ × X => g z.1 * D z.1 z.2) :=
    Measurable.indicator ((hg.comp measurable_fst).mul hD) hA
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun φ => ?_
  have hft : Measurable fun x : X => D φ x := hD.comp measurable_prodMk_left
  rw [Pi.mul_apply, densKernel, Kernel.withDensity_apply' _ hD, Kernel.const_apply,
    ← lintegral_const_mul _ hft, ← lintegral_indicator (measurable_prodMk_left hA)]
  refine lintegral_congr fun t => ?_
  by_cases ht : (φ, t) ∈ A
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show t ∈ Prod.mk φ ⁻¹' A from ht)]
  · rw [Set.indicator_of_notMem ht,
      Set.indicator_of_notMem (show t ∉ Prod.mk φ ⁻¹' A from ht)]

end PhyloLean
