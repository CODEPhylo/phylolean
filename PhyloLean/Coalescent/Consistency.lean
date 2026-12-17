import PhyloLean.Coalescent.Invariants
import PhyloLean.Coalescent.Markov

/-!
# Sampling consistency: the statement

`Reached 𝒜 T t₀`: the conditions satisfied by every state reached from the start.
`SamplingConsistency Λ`: the coalescent from a state is the coalescent of the system without the
block `X`, with `X` attached by the rule of the heat-bath move. This is property (E) of the paper,
the sampling consistency of the coalescent.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A state as reached from the start: valid blocks, and the coalescence heights within a block
are not above the current time. -/
structure Reached (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) : Prop extends Valid 𝒜 where
  past : ∀ Z ∈ 𝒜, ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → T i j ≤ t₀

/-- Property (E): sampling consistency of the coalescent with dated tips. -/
def SamplingConsistency (ι : Type*) [Fintype ι] [DecidableEq ι] (Λ : ℝ ≃o ℝ) : Prop :=
  ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (X : Finset ι),
    Reached 𝒜 T t₀ → 𝒜.card = k + 2 → X ∈ 𝒜 →
    ∀ F : Gen ι → ℝ≥0∞, Measurable F →
      ∫⁻ G, F G ∂coal Λ (k + 1) 𝒜 T t₀ =
        ∫⁻ R, ∫⁻ E, F (reattach Λ Finset.univ X R (birth T X t₀) E) ∂clocks (Finset ι)
          ∂coal Λ k (𝒜.erase X) T t₀

end PhyloLean
