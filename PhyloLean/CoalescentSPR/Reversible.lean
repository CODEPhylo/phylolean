import PhyloLean.CoalescentSPR.Kernel
import PhyloLean.Probability.MarkovMixing

/-!
# The coalescent subtree prune and regraft is reversible

The kernel `stepKernel Λ t₀` of `Kernel.lean` is reversible with respect to the coalescent with
dated tips, for any population size history: integration against it is the self-adjoint operator
`stepOp`. So the coalescent is stationary for the chain.

| Theorem | Statement |
|---|---|
| `isReversible_stepKernel` | **the kernel is reversible with respect to the coalescent** |
| `stepKernel_psd` | the kernel is positive semidefinite |
| `law_withDensity` | the law after `k` steps from the density `ρ` against the prior has density `P^k ρ` |
| `law_prior` | **the prior is stationary** |
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean.CoalescentSPR

open PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section

variable (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ)

/-- Integration against the kernel is the operator `stepOp`. -/
theorem kernelOp_stepKernel (hn : 2 ≤ Fintype.card ι) {f : Gen ι → ℝ} (hf : BM f) :
    kernelOp (stepKernel Λ t₀) f = stepOp Λ t₀ f :=
  funext fun G => integral_stepMeasure Λ t₀ hn G hf

/-- `∫⁻ x in A, P x B dπ = ∫ 1_A (P 1_B) dπ`. -/
theorem setLIntegral_stepKernel (hn : 2 ≤ Fintype.card ι) {A B : Set (Gen ι)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ G in A, stepKernel Λ t₀ G B ∂prior Λ s t₀
      = ENNReal.ofReal (∫ G, A.indicator (fun _ => (1 : ℝ)) G
          * stepOp Λ t₀ (B.indicator fun _ => (1 : ℝ)) G ∂prior Λ s t₀) := by
  have hP := (BM.indicator (ι := ι) hB).stepOp Λ t₀
  have h0 : ∀ G, 0 ≤ stepOp Λ t₀ (B.indicator fun _ => (1 : ℝ)) G :=
    stepOp_nonneg Λ t₀ hn (BM.indicator hB) fun G => by by_cases h : G ∈ B <;> simp [h]
  simp_rw [stepKernel_real Λ t₀ hn _ hB]
  rw [← ofReal_integral_eq_lintegral_ofReal (hP.integrable _).restrict (Eventually.of_forall h0),
    ← integral_indicator hA]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun G => ?_)
  by_cases h : G ∈ A <;> simp [h]

/-- **The kernel is reversible with respect to the prior.** -/
theorem isReversible_stepKernel (hn : 2 ≤ Fintype.card ι) :
    (stepKernel Λ t₀).IsReversible (prior Λ s t₀) := by
  intro A B hA hB
  rw [setLIntegral_stepKernel Λ s t₀ hn hA hB, setLIntegral_stepKernel Λ s t₀ hn hB hA,
    stepOp_symm Λ s t₀ (by omega) (BM.indicator hB) (BM.indicator hA)]

/-- The kernel is positive semidefinite in `L²` of the prior. -/
theorem stepKernel_psd (hn : 2 ≤ Fintype.card ι) :
    ∀ f : Gen ι → ℝ, BddMeas f → 0 ≤ ∫ G, f G * kernelOp (stepKernel Λ t₀) f G ∂prior Λ s t₀ := by
  intro f hf
  rw [kernelOp_stepKernel Λ t₀ hn hf]
  exact stepOp_psd Λ s t₀ hn hf

/-- The law after `k` steps from the density `ρ` against the prior has density `P^k ρ`. -/
theorem law_withDensity (hn : 2 ≤ Fintype.card ι) {ρ : Gen ι → ℝ} (hρ : BM ρ)
    (h0 : ∀ G, 0 ≤ ρ G) (k : ℕ) :
    law (stepKernel Λ t₀) ((prior Λ s t₀).withDensity fun G => ENNReal.ofReal (ρ G)) k
      = (prior Λ s t₀).withDensity fun G =>
          ENNReal.ofReal ((kernelOp (stepKernel Λ t₀))^[k] ρ G) :=
  haveI := isMarkovKernel_stepKernel Λ t₀ hn
  PhyloLean.law_withDensity (isReversible_stepKernel Λ s t₀ hn) hρ h0 k

/-- **The prior is stationary for the chain.** -/
theorem law_prior (hn : 2 ≤ Fintype.card ι) (k : ℕ) :
    law (stepKernel Λ t₀) (prior Λ s t₀) k = prior Λ s t₀ := by
  have := isMarkovKernel_stepKernel Λ t₀ hn
  have hinv := (isReversible_stepKernel Λ s t₀ hn).invariant
  induction k with
  | zero => rfl
  | succ k ih => rw [law, ih, hinv.def]

end

end PhyloLean.CoalescentSPR
