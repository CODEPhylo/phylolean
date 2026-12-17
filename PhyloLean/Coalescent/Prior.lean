import PhyloLean.Coalescent.Genealogy
import PhyloLean.Probability.Clocks

/-!
# The coalescent with dated tips

| Object | Meaning |
|---|---|
| `coal Λ k 𝒜 T t₀` | law of the genealogy after `k` coalescences from the state `(𝒜, T, t₀)` |
| `prior Λ s t₀` | the coalescent on the tips `ι` with sampling times `s`, started at time `t₀` |
| `properSets ι` | the proper nonempty sets of tips, the candidate tip sets of non-root subtrees |
-/

open MeasureTheory ProbabilityTheory Finset

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The law of the genealogy after `k` coalescences from the state `(𝒜, T, t₀)`. -/
noncomputable def coal (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    Measure (Gen ι) :=
  (Measure.pi fun _ : Fin k => clocks (Sym2 (Finset ι))).map (run Λ k 𝒜 T t₀)

/-- The coalescent with dated tips: tip `i` joins at time `max t₀ (s i)`, and each pair of
lineages present merges at the rate given by the time change `Λ`: a clock started at `a` rings at
`ring Λ a E`. For a constant population size `θ` take `Λ = constRate θ`, giving rate `1/θ`. -/
noncomputable def prior (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ) : Measure (Gen ι) :=
  coal Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀

/-- The candidate tip sets of non-root subtrees. -/
def properSets (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (Finset ι) :=
  Finset.univ.filter fun B => B.Nonempty ∧ B ≠ Finset.univ

end PhyloLean
