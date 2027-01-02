import PhyloLean.BirthDeath.Forward.EpochBDLaws
import PhyloLean.Spec.Oriented

/-!
# The birth-death priors with rates by epoch on oriented trees

The laws `epochBdPrior`, `epochBdRootPrior`, `epochBdTaxaPrior` of `BirthDeath/Forward/EpochBDLaws`,
all taxa at the present, with the orientation of the tree uniform. The laws given the origin and
given the taxa only are densities against `orientedSARef 0`, the unoriented density over
`2 ^ (n - 1)`. The law given the root age fixes the root height and has no density against it; it is
written out on the heights below the root. Forgetting the orientation gives each law back.

| Theorem | Statement |
|---|---|
| `orientLaw_epochBdPrior` | **the density against `orientedSARef 0`** |
| `orientLaw_epochBdTaxaPrior` | **the density against `orientedSARef 0`** |
| `orientLaw_epochBdRootPrior` | the law given the root age, orientation by orientation |
| `map_forget_orientLaw_epochBdPrior`, `…RootPrior`, `…TaxaPrior` | **forgetting the orientation** |
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PhyloLean

namespace OrientedSATree

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho : ℝ}

private theorem measurable_depth (h : EpochRatesNonneg lam mu psi c rho) (T : ℝ) :
    Measurable (bdDepthOf (epochLam lam c) (epochRegG lam mu psi c rho)
      (epochRegU lam mu psi c rho) T) := measurable_bdDepthOf h.saRateFns T

omit [Nonempty ι] in
theorem measurable_epochBdTaxaDens (h : EpochRatesNonneg lam mu psi c rho) :
    Measurable (epochBdTaxaDens (ι := ι) lam mu psi c rho) := by
  refine measurable_rankTreeDens fun _ => Measurable.indicator ((measurable_const.mul
    (Finset.measurable_prod _ fun j _ => h.saRateFns.measurable_ofReal_mul.comp
      (measurable_pi_apply j))).mul (ENNReal.measurable_ofReal.comp
        (((measurable_epochRegGTail lam mu psi c rho).comp measurable_topHeight).div_const _)))
    (measurableSet_posIncr _)

/-- **The law given the origin, oriented uniformly**, as a density against `orientedSARef 0`. -/
theorem orientLaw_epochBdPrior (h : EpochRatesNonneg lam mu psi c rho) (T : ℝ) :
    orientLaw ((epochBdPrior (ι := ι) lam mu psi c rho T).map (Prod.mk ∅))
      = (orientedSARef fun _ : ι => (0 : ℝ)).withDensity fun o =>
        (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * emptyDens (iidDens (bdDepthOf (epochLam lam c)
          (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho) T)) (forget o) := by
  rw [epochBdPrior_eq_withDensity]
  exact orientLaw_map_empty (fun _ => le_rfl) (measurable_iidDens (measurable_depth h T))

theorem map_forget_orientLaw_epochBdPrior (h : EpochRatesNonneg lam mu psi c rho) (T : ℝ) :
    (orientLaw ((epochBdPrior (ι := ι) lam mu psi c rho T).map (Prod.mk ∅))).map forget
      = (epochBdPrior lam mu psi c rho T).map (Prod.mk ∅) := by
  rw [epochBdPrior_eq_withDensity]
  exact map_forget_orientLaw_map_empty (fun _ => le_rfl)
    (measurable_iidDens (measurable_depth h T))

/-- **The law given the taxa only, oriented uniformly**, as a density against `orientedSARef 0`. -/
theorem orientLaw_epochBdTaxaPrior (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) :
    orientLaw ((epochBdTaxaPrior (ι := ι) lam mu psi c rho).map (Prod.mk ∅))
      = (orientedSARef fun _ : ι => (0 : ℝ)).withDensity fun o =>
        (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ *
          emptyDens (epochBdTaxaDens lam mu psi c rho) (forget o) := by
  rw [epochBdTaxaPrior_eq_withDensity h hs]
  exact orientLaw_map_empty (fun _ => le_rfl) (measurable_epochBdTaxaDens h)

theorem map_forget_orientLaw_epochBdTaxaPrior (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) :
    (orientLaw ((epochBdTaxaPrior (ι := ι) lam mu psi c rho).map (Prod.mk ∅))).map forget
      = (epochBdTaxaPrior lam mu psi c rho).map (Prod.mk ∅) := by
  rw [epochBdTaxaPrior_eq_withDensity h hs]
  exact map_forget_orientLaw_map_empty (fun _ => le_rfl) (measurable_epochBdTaxaDens h)

/-- **The law given the root age, oriented uniformly**: for each orientation of each ranked tree,
the density of the heights below the root over `2 ^ (n - 1)`. -/
theorem orientLaw_epochBdRootPrior (h : EpochRatesNonneg lam mu psi c rho) (R : ℝ) :
    orientLaw ((epochBdRootPrior (ι := ι) lam mu psi c rho R).map (Prod.mk ∅))
      = Measure.sum fun ε : Fin (Fintype.card ι - 1) → Bool =>
        Measure.sum fun r : RankedTrees ι =>
          ((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).withDensity fun y =>
            (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * rootDens (ι := ι) (bdDepthOf (epochLam lam c)
              (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho) R) y).map fun y =>
              orientSA ε ((∅ : Finset ι),
                treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights R y)) :=
  orientLaw_rootIidPrior (measurable_depth h R) R

theorem map_forget_orientLaw_epochBdRootPrior (h : EpochRatesNonneg lam mu psi c rho) {R : ℝ}
    (hR : 0 < R) :
    (orientLaw ((epochBdRootPrior (ι := ι) lam mu psi c rho R).map (Prod.mk ∅))).map
        (fun o => (forget o).2) = epochBdRootPrior lam mu psi c rho R :=
  map_forget_orientLaw_rootIidPrior (measurable_depth h R) hR fun _ hx => bdDepthOf_of_ge hx

end OrientedSATree

end PhyloLean
