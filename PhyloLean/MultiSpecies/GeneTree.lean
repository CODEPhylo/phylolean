import PhyloLean.MultiSpecies.Density
import PhyloLean.Coalescent.VaryingDensity
import PhyloLean.Coalescent.TreeDensity

/-!
# The multispecies coalescent as a law of the gene tree

`msc t s` is the law of the matrix of heights of the gene tips (`MultiSpecies/Model.lean`). Its
image under `treeOfGen` is a law on time-trees, `mscTree t s`: the gene tree. Here are the objects
its density on tree space is stated with.

Seen in the order of time, the gene tree grows one coalescence at a time, as the coalescent of one
population does, with the pairs of lineages in the several branches of the species tree all
competing: from the blocks `𝒜`, the matrix `T` and the height `t₀` of the last coalescence, the next
one is of the pair `p` at the height `σ` with the density `mscStep t 𝒜 T t₀ p σ`, the density of `p`
merging at `σ` in the branch it is in times the probability that no pair of any branch merges before.
A block is in a branch when its tips are gene tips of species below the branch; it can merge there
from the bottom of the branch to its top.

| Object | Meaning |
|---|---|
| `blocksIn 𝒜 C` | the blocks of `𝒜` with their tips in `C` |
| `SpeciesTree.WellFormed` | each speciation is above its daughters, and the species carry disjoint sets of gene tips |
| `SpeciesTree.low` | a height at or below the bottom of every branch |
| `SpeciesTree.surv t top 𝒜 T t₀ σ` | the probability that no pair merges by `σ` in the branches of `t`, the branch above `t` ending at `top` |
| `SpeciesTree.stepUntil t top 𝒜 T t₀ p σ` | the density of the next coalescence, of `p` at `σ`, in the branches of `t` |
| `mscStep t 𝒜 T t₀ p σ` | the same for the whole species tree, whose root branch has no top |
| `mscTree t s` | **the law of the gene tree** |
| `mscDens t s` | **its density**: `treeDensOf (mscStep t) s t.low`, the product of `mscStep` along the coalescences of the gene tree in order of height |
-/

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The blocks of `𝒜` with their tips in `C`. -/
def blocksIn (𝒜 : Finset (Finset ι)) (C : Finset ι) : Finset (Finset ι) := 𝒜.filter (· ⊆ C)

namespace SpeciesTree

/-- A well-formed species tree: each speciation is above the bottoms of the branches of its
daughters, and the two daughters carry disjoint sets of gene tips. -/
def WellFormed : SpeciesTree ι → Prop
  | leaf _ _ _ => True
  | node h _ l r => l.bottom < h ∧ r.bottom < h ∧ Disjoint l.tips r.tips ∧ l.WellFormed ∧ r.WellFormed

/-- Every branch has a time change that is differentiable outside a countable set. -/
def Diff : SpeciesTree ι → Prop
  | leaf _ _ Λ => DiffOffCountable Λ
  | node _ Λ l r => DiffOffCountable Λ ∧ l.Diff ∧ r.Diff

/-- A height at or below the bottom of every branch. -/
noncomputable def low : SpeciesTree ι → ℝ
  | leaf _ b _ => b
  | node h _ l r => min h (min l.low r.low)

/-- The probability that no pair of blocks merges by the height `σ` in the branches of `t`, the
branch above `t` ending at `top`, from the blocks `𝒜`, the matrix `T` and the height `t₀`. -/
noncomputable def surv : SpeciesTree ι → ℝ → Finset (Finset ι) → Gen ι → ℝ → ℝ → ℝ≥0∞
  | leaf A b Λ, top, 𝒜, T, t₀, σ => survUntil Λ (min σ top) (blocksIn 𝒜 A) T (max t₀ b)
  | node h Λ l r, top, 𝒜, T, t₀, σ =>
    surv l h 𝒜 T t₀ σ * surv r h 𝒜 T t₀ σ *
      survUntil Λ (min σ top) (blocksIn 𝒜 (l.tips ∪ r.tips)) T (max t₀ h)

open Classical in
/-- The density of the next coalescence, of the pair `p` at the height `σ`, in the branches of `t`,
the branch above `t` ending at `top`: the density of `p` merging at `σ` in its branch, times the
probability that no pair of another branch merges before. -/
noncomputable def stepUntil : SpeciesTree ι → ℝ → Finset (Finset ι) → Gen ι → ℝ →
    Sym2 (Finset ι) → ℝ → ℝ≥0∞
  | leaf A b Λ, top, 𝒜, T, t₀, p, σ =>
    if p ∈ pairsOf (blocksIn 𝒜 A) ∧ σ ≤ top then varStepDens Λ (blocksIn 𝒜 A) T (max t₀ b) p σ
    else 0
  | node h Λ l r, top, 𝒜, T, t₀, p, σ =>
    stepUntil l h 𝒜 T t₀ p σ * surv r h 𝒜 T t₀ σ + surv l h 𝒜 T t₀ σ * stepUntil r h 𝒜 T t₀ p σ
      + surv l h 𝒜 T t₀ σ * surv r h 𝒜 T t₀ σ *
        (if p ∈ pairsOf (blocksIn 𝒜 (l.tips ∪ r.tips)) ∧ σ ≤ top then
          varStepDens Λ (blocksIn 𝒜 (l.tips ∪ r.tips)) T (max t₀ h) p σ else 0)

end SpeciesTree

open Classical in
/-- **The density of the next coalescence under the multispecies coalescent**: of the pair `p` at
the height `σ`, from the blocks `𝒜`, the matrix `T` and the height `t₀` of the last coalescence. The
root branch has no top. -/
noncomputable def mscStep : SpeciesTree ι → Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ →
    ℝ≥0∞
  | .leaf A b Λ, 𝒜, T, t₀, p, σ =>
    if p ∈ pairsOf (blocksIn 𝒜 A) then varStepDens Λ (blocksIn 𝒜 A) T (max t₀ b) p σ else 0
  | .node h Λ l r, 𝒜, T, t₀, p, σ =>
    l.stepUntil h 𝒜 T t₀ p σ * r.surv h 𝒜 T t₀ σ + l.surv h 𝒜 T t₀ σ * r.stepUntil h 𝒜 T t₀ p σ
      + l.surv h 𝒜 T t₀ σ * r.surv h 𝒜 T t₀ σ *
        (if p ∈ pairsOf (blocksIn 𝒜 (l.tips ∪ r.tips)) then
          varStepDens Λ (blocksIn 𝒜 (l.tips ∪ r.tips)) T (max t₀ h) p σ else 0)

/-- **The multispecies coalescent as a law of the gene tree**: the time-tree of the gene tips,
sampled at the heights `s`, in the species tree `t`. -/
noncomputable def mscTree [Nonempty ι] (t : SpeciesTree ι) (s : ι → ℝ) : Measure (TimeTree ι) :=
  (msc t s).map treeOfGen

instance [Nonempty ι] (t : SpeciesTree ι) (s : ι → ℝ) : IsProbabilityMeasure (mscTree t s) := by
  unfold mscTree
  exact (Measure.isProbabilityMeasure_map_iff measurable_treeOfGen.aemeasurable).2 inferInstance

/-- **The density of the gene tree under the multispecies coalescent**, with respect to the
reference measure `refMeasure s` on time-trees: the product of `mscStep t` along the coalescences of
the gene tree in order of height. -/
noncomputable def mscDens (t : SpeciesTree ι) (s : ι → ℝ) : TimeTree ι → ℝ≥0∞ :=
  treeDensOf (mscStep t) s t.low

end PhyloLean
