import PhyloLean.BirthDeath.Forward.RootJointSA

/-!
# The fossilized birth-death law given the root age, as a kernel in the sampling ages

`saRootPrior d R` is the law of the sampled-ancestor tree of `n ≥ 2` samples given the root age `R`
and the sampling ages `d` (`SampledAncestorsRootAge`), the conditional law of the forward process
(`lintegral_bdsrRootLabelled_eq_saRootPrior`, `RootBridgeSA`). It is measurable in the sampling
ages, so `d ↦ saRootPrior d R` is a kernel. Here too are the two indicators in which the densities
written out over a ranked tree (`FBDAgesWritten`) name the sampled ancestors, and the parameters of
the process without removal.

| Object | Meaning |
|---|---|
| `saRootAgesKernel … R` | `d ↦ saRootPrior d R`, the law given the sampling ages as a kernel in the sampling ages |
| `saAncestor A i` | `1` if the taxon `i` is a sampled ancestor, `0` if it is a tip |
| `saAncestorNode τ A j` | `1` if the vertex of rank `j` is a sampled ancestor, `0` if it is a branching |

| Theorem | Statement |
|---|---|
| `measurable_lintegral_saRootMeasure`, `measurable_saRootMeasure_ages` | integrals against `saRootMeasure d R`, and its values, are measurable in `d` |
| `bdsrParams_zero` | `λ, ψ > 0`, `μ ≥ 0`, `ρ ∈ [0, 1]` and removal probability `0` are parameters of the process |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-! ### Measurability in the sampling ages -/

section Ages

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Integrals against `saRootMeasure d R` are measurable in the sampling ages `d`. -/
theorem measurable_lintegral_saRootMeasure (hn : 2 ≤ Fintype.card ι) (R : ℝ)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun d => ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d R := by
  classical
  have e : (fun d => ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d R)
      = fun d => ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          ∫⁻ y, saRootDens lam mu psi rho r d A τ.1 R y * F (d, saTreeOfRoot d A τ.1 R y)
            ∂saRootHeightMeasure d A τ.1
        else 0 := by
    funext d
    rw [lintegral_saRootMeasure d R (φ := fun t => F (d, t)) (hF.comp measurable_prodMk_left)]
  rw [e]
  refine Finset.measurable_sum _ fun A _ => Finset.measurable_sum _ fun τ _ => ?_
  split_ifs with hfit
  · exact measurable_lintegral_saRootHeightMeasure hn hfit
      (Ψ := fun z => saRootDens lam mu psi rho r z.1 A τ.1 R z.2 *
        F (z.1, saTreeOfRoot z.1 A τ.1 R z.2))
      ((measurable_saRootDens_comp measurable_const measurable_const measurable_const
        measurable_const measurable_const measurable_const measurable_fst measurable_snd A τ.1).mul
        (hF.comp (measurable_fst.prodMk
          (measurable_saTreeOfRoot_comp measurable_const measurable_fst measurable_snd A τ.1))))
  · exact measurable_const

/-- `saRootMeasure d R S` is measurable in the sampling ages `d`. -/
theorem measurable_saRootMeasure_ages (hn : 2 ≤ Fintype.card ι) (R : ℝ) {S : Set (SATree ι)}
    (hS : MeasurableSet S) :
    Measurable fun d : ι → ℝ => saRootMeasure lam mu psi rho r d R S := by
  have h := measurable_lintegral_saRootMeasure (lam := lam) (mu := mu) (psi := psi) (rho := rho)
    (r := r) hn R (F := fun p : (ι → ℝ) × SATree ι => S.indicator 1 p.2)
    ((measurable_one.indicator hS).comp measurable_snd)
  simp only [lintegral_indicator_one hS] at h
  exact h

variable (lam mu psi rho r) in
/-- **The law given the sampling ages as a kernel in the sampling ages**: `d ↦ saRootPrior d R`, the fossilized birth-death
prior of the tree given the sampling ages `d` and the root age `R`, for two or more samples. -/
noncomputable def saRootAgesKernel (hn : 2 ≤ Fintype.card ι) (R : ℝ) :
    Kernel (ι → ℝ) (SATree ι) where
  toFun d := saRootPrior lam mu psi rho r d R
  measurable' := Measure.measurable_of_measurable_coe _ fun S hS => by
    simp only [saRootPrior, smul_apply, smul_eq_mul]
    exact (measurable_saRootMeasure_ages hn R MeasurableSet.univ).inv.mul
      (measurable_saRootMeasure_ages hn R hS)

theorem saRootAgesKernel_apply (hn : 2 ≤ Fintype.card ι) (R : ℝ) (d : ι → ℝ) :
    saRootAgesKernel lam mu psi rho r hn R d = saRootPrior lam mu psi rho r d R := rfl

instance (hn : 2 ≤ Fintype.card ι) (R : ℝ) :
    IsFiniteKernel (saRootAgesKernel (ι := ι) lam mu psi rho r hn R) :=
  ⟨⟨1, ENNReal.one_lt_top, fun d => by
    rw [saRootAgesKernel_apply, saRootPrior, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _⟩⟩

end Ages

/-! ### The process without removal, and its sampled ancestors -/

/-- Parameters of the fossilized birth-death process: `λ, ψ > 0`, `μ ≥ 0`, `ρ ∈ [0, 1]`, removal
probability `0`. -/
theorem bdsrParams_zero (hl : 0 < lam) (hm : 0 ≤ mu) (hpsi : 0 < psi) (h0 : 0 ≤ rho)
    (h1 : rho ≤ 1) : BdsrParams lam mu psi rho 0 :=
  { lam_nonneg := hl.le
    mu_nonneg := hm
    psi_nonneg := hpsi.le
    rate_pos := by unfold bdsRate; linarith
    rho_nonneg := h0
    rho_le_one := h1
    r_nonneg := le_rfl
    r_le_one := zero_le_one }

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- `aᵢ`: `1` if the taxon `i` is a sampled ancestor, `0` if it is a tip. -/
def saAncestor (A : Finset ι) (i : ι) : ℕ := if i ∈ A then 1 else 0

/-- `bⱼ`: `1` if the vertex of rank `j` is a sampled ancestor (the parent of the tip of a taxon of
`A`) rather than a branching, `0` otherwise. -/
noncomputable def saAncestorNode (τ : RankedTree ι) (A : Finset ι) (j : ℕ) : ℕ :=
  if j ∈ A.image (parentRank τ) then 1 else 0

end PhyloLean
