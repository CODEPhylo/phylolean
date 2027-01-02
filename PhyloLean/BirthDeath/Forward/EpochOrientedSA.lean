import PhyloLean.BirthDeath.EpochSampledAncestors
import PhyloLean.BirthDeath.Forward.OrientedSALaws

/-!
# The fossilized birth-death priors with rates by epoch on the oriented tree space

The laws of `BirthDeath/EpochSampledAncestors.lean` are laws on sampled-ancestor trees. Oriented
uniformly at random (`orientLaw`) they are laws on the oriented trees that engines store, as the
constant-rate laws are (`BirthDeath/Forward/OrientedSALaws.lean`).

| Theorem | Statement |
|---|---|
| `orientLaw_epochSaPrior`, `map_forget_orientLaw_epochSaPrior` | **`epochSaPrior` has density `epochSaDens ∘ forget / (Z · 2 ^ (n - 1))` against `orientedSARef s`**, and pushes forward to itself |
| `ae_saRootRef_forget` | the trees of the reference measure given the root age are the image of each of their orientations |
| `map_forget_orientLaw_epochSaRootPrior` | **`epochSaRootPrior`, oriented uniformly, pushes forward to it** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PhyloLean

namespace OrientedSATree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {k : ℕ} {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho r T : ℝ}

/-- **The fossilized birth-death prior with rates by epoch, given the origin and the ages, oriented
uniformly, has density `epochSaDens ∘ forget / (Z · 2 ^ (n - 1))` against `orientedSARef s`.** -/
theorem orientLaw_epochSaPrior {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    orientLaw (epochSaPrior lam mu psi c rho r T s) = (orientedSARef s).withDensity fun o =>
      (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ *
        (epochSaDens lam mu psi c rho r T s (forget o)
          / epochSaMeasure lam mu psi c rho r T s univ) := by
  have hm : Measurable fun p => epochSaDens lam mu psi c rho r T s p
      / epochSaMeasure lam mu psi c rho r T s univ :=
    (measurable_saDensOf (measurable_epochLam lam c) (measurable_epochG lam mu psi c rho)
      s).div_const _
  rw [epochSaPrior_eq_withDensity, orientLaw_withDensity hs hm]

theorem map_forget_orientLaw_epochSaPrior {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    (orientLaw (epochSaPrior lam mu psi c rho r T s)).map forget
      = epochSaPrior lam mu psi c rho r T s := by
  rw [epochSaPrior_eq_withDensity]
  exact map_forget_orientLaw_withDensity hs _

/-- **The trees of the reference measure given the root age are the image of each of their
orientations**, for nonnegative sampling times. -/
theorem ae_saRootRef_forget {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (R : ℝ) :
    ∀ᵐ p ∂saRootRef s R, ∀ ε, forget (orientSA ε p) = p := by
  classical
  unfold saRootRef
  rw [Measure.ae_sum_iff]
  intro A
  rw [Measure.ae_sum_iff]
  intro τ
  split_ifs with hfit
  · have hm : Measurable (saTreeOfRoot s A τ.1 R) :=
      (measurable_saTreeOfRoot_joint s A τ.1).comp (measurable_const.prodMk measurable_id)
    have hV : MeasurableSet {y : Fin (Fintype.card ι - 2) → ℝ |
        rootHeights R y ∈ validHeights (saTimes s A) τ.1} :=
      (measurable_rootHeights.comp (measurable_const.prodMk measurable_id))
        (measurableSet_validHeights _ τ.1)
    rw [ae_map_iff hm.aemeasurable measurableSet_forget_orientSA, ae_restrict_iff' hV]
    filter_upwards [ae_saRootHeightMeasure_anc s hfit R] with y hW hx
    exact fun ε => (orientSA_spec hfit.1 hs hx hW ε).2.2
  · simp

/-- **The fossilized birth-death prior with rates by epoch, given the root age, oriented uniformly,
pushes forward to it.** -/
theorem map_forget_orientLaw_epochSaRootPrior {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (R : ℝ) :
    (orientLaw (epochSaRootPrior lam mu psi c rho r s R)).map forget
      = epochSaRootPrior lam mu psi c rho r s R := by
  rw [epochSaRootPrior_eq_withDensity]
  exact map_forget_orientLaw (withDensity_absolutelyContinuous _ _ (ae_saRootRef_forget hs R))

end OrientedSATree

end PhyloLean
