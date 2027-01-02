import PhyloLean.BirthDeath.Forward.EpochFBDGivenAges
import PhyloLean.BirthDeath.Forward.OrientedSALaws

/-!
# The fossilized birth-death law with rates by epoch and no origin on the oriented tree space

`epochFbdAgesLaw` (`BirthDeath/Forward/EpochFBDGivenAges`), the law given the taxa and the ages with
the origin integrated out, is a law on sampled-ancestor trees. Oriented uniformly at random
(`orientLaw`) it is a law on the oriented trees that engines store, as the law given the origin is
(`BirthDeath/Forward/EpochOrientedSA`) and as `fbdAgesLaw` is for constant rates
(`BirthDeath/Forward/OrientedSALaws`).

| Theorem | Statement |
|---|---|
| `orientLaw_epochFbdAgesLaw` | **`epochFbdAgesLaw` has density `epochFbdAgesDens ∘ forget / (Z · 2 ^ (n - 1))` against `orientedSARef d`** |
| `map_forget_orientLaw_epochFbdAgesLaw` | **it pushes forward to `epochFbdAgesLaw`** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PhyloLean

namespace OrientedSATree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {k : ℕ} {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho r : ℝ}

/-- **The fossilized birth-death law with rates by epoch, given the taxa and the ages, the origin
integrated out, oriented uniformly, has density `epochFbdAgesDens ∘ forget / (Z · 2 ^ (n - 1))`
against `orientedSARef d`.** -/
theorem orientLaw_epochFbdAgesLaw {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    orientLaw (epochFbdAgesLaw lam mu psi c rho r d) = (orientedSARef d).withDensity fun o =>
      (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * ((epochFbdAgesNorm lam mu psi c rho r d)⁻¹ *
        epochFbdAgesDens lam mu psi c rho r d (forget o)) := by
  rw [epochFbdAgesLaw_eq_withDensity,
    orientLaw_withDensity hd ((measurable_epochFbdAgesDens lam mu psi c rho r d).const_smul _)]
  rfl

/-- **…and it pushes forward to the law on sampled-ancestor trees.** -/
theorem map_forget_orientLaw_epochFbdAgesLaw {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (orientLaw (epochFbdAgesLaw lam mu psi c rho r d)).map forget
      = epochFbdAgesLaw lam mu psi c rho r d := by
  rw [epochFbdAgesLaw_eq_withDensity]
  exact map_forget_orientLaw_withDensity hd _

end OrientedSATree

end PhyloLean
