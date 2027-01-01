import PhyloLean.MultiSpecies.FirstEvent
import PhyloLean.Coalescent.HistoryExpansion

/-!
# The multispecies coalescent is a density on tree space

The law of the gene tree in a species tree, `mscTree t s`, is the reference measure on time-trees
with the density `mscDens t s`: the product, along the coalescences of the gene tree in order of
height, of the density `mscStep t` of the next coalescence. The model is defined branch by branch
of the species tree (`msc`); in the order of time it is a sum over histories
(`lintegral_msc_histories`), and such a sum is a density on tree space
(`map_treeOfGen_eq_withDensity_of_histories`).

With a constant population size on each branch the density is the product over the branches of
`N^{-c} exp(-(1/N) ∫ C(k(u), 2) du)`, and `0` for a gene tree that does not fit in the species tree
(`HTree.mscDens_eq`, `Exec/MSCCorrect.lean`).

| Theorem | Statement |
|---|---|
| `mscTree_eq_withDensity` | **`mscTree t s = (refMeasure s).withDensity (mscDens t s)`**, for a well-formed species tree whose species carry all the gene tips |
| `lintegral_mscDens` | the density integrates to `1` |
-/

open MeasureTheory
open scoped ENNReal

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The multispecies coalescent is a density on tree space.** For a well-formed species tree
whose species carry all the gene tips, with a time change on each branch that is differentiable
outside a countable set, the law of the gene tree sampled at the heights `s` is the reference
measure `refMeasure s` with the density `mscDens t s`. -/
@[cites rannala2003
  "the density of a gene tree in a species tree under the multispecies coalescent"
  with PhyloLean.mscTree]
theorem mscTree_eq_withDensity (t : SpeciesTree ι) (hw : t.WellFormed) (hd : t.Diff)
    (ht : t.tips = Finset.univ) (s : ι → ℝ) :
    mscTree t s = (refMeasure s).withDensity (mscDens t s) :=
  map_treeOfGen_eq_withDensity_of_histories (fun 𝒜 p => measurable_mscStep t 𝒜 p)
    (fun _ _ _ _ _ h => mscStep_ne_zero t h) s t.low (msc t s)
    fun _ hF => lintegral_msc_histories t hw hd ht s hF

/-- The density of the gene tree integrates to `1` over tree space. -/
theorem lintegral_mscDens (t : SpeciesTree ι) (hw : t.WellFormed) (hd : t.Diff)
    (ht : t.tips = Finset.univ) (s : ι → ℝ) :
    ∫⁻ g, mscDens t s g ∂refMeasure s = 1 := by
  have h := congrArg (fun μ : Measure (TimeTree ι) => μ Set.univ)
    (mscTree_eq_withDensity t hw hd ht s)
  simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h.symm

end PhyloLean
