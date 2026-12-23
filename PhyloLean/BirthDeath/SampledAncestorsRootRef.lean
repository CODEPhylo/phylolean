import PhyloLean.BirthDeath.SampledAncestorsRootAge

/-!
# The reference measure of sampled-ancestor trees with the root at a given age

The law of `BirthDeath/SampledAncestorsRootAge` puts the root at `R`, so it is singular for the
reference measure `saRef s` of `BirthDeath/SampledAncestors`, under which the root height is
Lebesgue. Its reference measure is `saRootRef s R`: the sum over the ancestors `A` and the ranked
trees that carry `A` below the root of the measure `saRootHeightMeasure s A τ` on the heights below
the root (Lebesgue on the free heights, the point mass at `s a` on the height of the parent of each
ancestor `a`), on the heights that are valid with `R` on top, carried to the trees. Against it
`saRootMeasure s R` has the density `saRootTreeDens s`, a function of the tree alone.

| Object | Meaning |
|---|---|
| `saRootRef s R` | the reference measure on the sampled-ancestor trees with the root at `R` |
| `saRootTreeDens s` | the density: the factor of the taxa times `saRootH`, as a function of the tree |

| Theorem | Statement |
|---|---|
| `saRootTreeDens_saTreeOfRoot` | at the tree with heights `y` below the root at `R`, valid, it is `saTaxa · saRootH` at `rootHeights R y` |
| `saRootMeasure_eq_withDensity` | **`saRootMeasure s R` is `saRootRef s R` with the density `saRootTreeDens s`** |
| `saRootPrior_eq_withDensity` | **the prior given the root age has the density `saRootTreeDens s` over the total mass** |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- **The reference measure on the sampled-ancestor trees with the root at `R`**, sampling times
`s`: for each set of ancestors `A` and each ranked tree that carries `A` below its root, the
measure `saRootHeightMeasure` on the heights below the root that are valid with `R` on top, carried
to the trees. -/
noncomputable def saRootRef [Nonempty ι] (s : ι → ℝ) (R : ℝ) : Measure (SATree ι) :=
  Measure.sum fun A : Finset ι => Measure.sum fun τ : RankedTrees ι =>
    if FitsAncestorsRoot τ.1 A then
      ((saRootHeightMeasure s A τ.1).restrict
        {y | rootHeights R y ∈ validHeights (saTimes s A) τ.1}).map (saTreeOfRoot s A τ.1 R)
    else 0

variable (lam mu psi rho rem : ℝ)

/-- **The density of the fossilized birth-death model given the root age**, as a function of the
sampled-ancestor tree: the factor of the taxa times the factor `saRootH` of the branching vertices
below the root. -/
noncomputable def saRootTreeDens (s : ι → ℝ) (p : SATree ι) : ℝ≥0∞ :=
  rankTreeDens (fun τ x => saTaxa lam mu psi rho rem s p.1 * saRootH lam mu psi rho p.1 τ x) p.2

variable {lam mu psi rho rem}

theorem measurable_saRootTreeDens (s : ι → ℝ) :
    Measurable (saRootTreeDens lam mu psi rho rem s) :=
  measurable_from_prod_countable_right fun A =>
    measurable_rankTreeDens (g := fun τ x => saTaxa lam mu psi rho rem s A *
      saRootH lam mu psi rho A τ x) fun τ => measurable_const.mul (measurable_saRootH A τ)

/-- The density at the tree with the root at `R` and the valid heights `y` below it. -/
theorem saRootTreeDens_saTreeOfRoot [Nonempty ι] (s : ι → ℝ) (A : Finset ι) (τ : RankedTrees ι)
    {R : ℝ} {y : Fin (Fintype.card ι - 2) → ℝ}
    (hy : rootHeights R y ∈ validHeights (saTimes s A) τ.1) :
    saRootTreeDens lam mu psi rho rem s (saTreeOfRoot s A τ.1 R y)
      = saTaxa lam mu psi rho rem s A * saRootH lam mu psi rho A τ.1 (rootHeights R y) :=
  rankTreeDens_treeOfHeights (g := fun τ x => saTaxa lam mu psi rho rem s A *
    saRootH lam mu psi rho A τ x) τ hy

/-- **`saRootMeasure s R` is the reference measure `saRootRef s R` with the density
`saRootTreeDens s`.** -/
theorem saRootMeasure_eq_withDensity [Nonempty ι] (s : ι → ℝ) (R : ℝ) :
    saRootMeasure lam mu psi rho rem s R
      = (saRootRef s R).withDensity (saRootTreeDens lam mu psi rho rem s) := by
  classical
  unfold saRootMeasure saRootRef
  rw [withDensity_sum]
  congr 1
  funext A
  rw [withDensity_sum]
  congr 1
  funext τ
  split_ifs
  · have hV : MeasurableSet {y : Fin (Fintype.card ι - 2) → ℝ |
        rootHeights R y ∈ validHeights (saTimes s A) τ.1} :=
      (measurable_rootHeights.comp (measurable_const.prodMk measurable_id))
        (measurableSet_validHeights _ τ.1)
    rw [withDensity_map_eq (measurable_saTreeOfRoot s A τ.1 R) (measurable_saRootTreeDens s)]
    congr 1
    have e : saRootDens lam mu psi rho rem s A τ.1 R
        = {y | rootHeights R y ∈ validHeights (saTimes s A) τ.1}.indicator fun y =>
          saTaxa lam mu psi rho rem s A * saRootH lam mu psi rho A τ.1 (rootHeights R y) := rfl
    rw [e, withDensity_indicator hV]
    refine withDensity_congr_ae ((ae_restrict_iff' hV).2 (Filter.Eventually.of_forall fun y hy => ?_))
    exact (saRootTreeDens_saTreeOfRoot s A τ hy).symm
  · simp

/-- **The fossilized birth-death prior given the root age has the density `saRootTreeDens s` over
the total mass**, with respect to `saRootRef s R`. -/
theorem saRootPrior_eq_withDensity [Nonempty ι] (s : ι → ℝ) (R : ℝ) :
    saRootPrior lam mu psi rho rem s R
      = (saRootRef s R).withDensity fun p =>
          saRootTreeDens lam mu psi rho rem s p / saRootMeasure lam mu psi rho rem s R univ := by
  have e : (fun p => saRootTreeDens lam mu psi rho rem s p
      / saRootMeasure lam mu psi rho rem s R univ)
      = (saRootMeasure lam mu psi rho rem s R univ)⁻¹ • saRootTreeDens lam mu psi rho rem s := by
    funext p
    rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [e, withDensity_smul _ (measurable_saRootTreeDens s), ← saRootMeasure_eq_withDensity]
  rfl

end PhyloLean
