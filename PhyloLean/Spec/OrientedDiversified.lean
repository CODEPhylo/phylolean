import PhyloLean.BirthDeath.Diversified
import PhyloLean.Spec.Oriented

/-!
# The birth-death priors under diversified sampling on oriented trees

The laws `bdDivPrior`, `bdDivRootPrior`, `bdDivTaxaPrior` of `BirthDeath/Diversified`, with the
orientation of the tree uniform. The laws given the origin, and given the numbers of species and of
taxa only, are densities against `orientedSARef 0`, the unoriented density over `2 ^ (n - 1)`. The
law given the root age fixes the root height and has no density against it; it is written out on the
heights below the root. Forgetting the orientation gives each law back.

| Theorem | Statement |
|---|---|
| `orientLaw_bdDivPrior` | **the density against `orientedSARef 0`** |
| `orientLaw_bdDivTaxaPrior` | **the density against `orientedSARef 0`** |
| `orientLaw_bdDivRootPrior` | the law given the root age, orientation by orientation |
| `map_forget_orientLaw_bdDivPrior`, `…RootPrior`, `…TaxaPrior` | **forgetting the orientation** |
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PhyloLean

namespace OrientedSATree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {b d : ℝ}

/-- **The law given the origin, oriented uniformly**, as a density against `orientedSARef 0`. -/
theorem orientLaw_bdDivPrior (b d : ℝ) (m : ℕ) (T : ℝ) :
    orientLaw ((bdDivPrior (ι := ι) b d m T).map (Prod.mk ∅))
      = (orientedSARef fun _ : ι => (0 : ℝ)).withDensity fun o =>
        (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * emptyDens (bdDivDens b d m T) (forget o) :=
  orientLaw_map_empty (fun _ => le_rfl) (measurable_bdDivDens m T)

theorem map_forget_orientLaw_bdDivPrior (b d : ℝ) (m : ℕ) (T : ℝ) :
    (orientLaw ((bdDivPrior (ι := ι) b d m T).map (Prod.mk ∅))).map forget
      = (bdDivPrior b d m T).map (Prod.mk ∅) :=
  map_forget_orientLaw_map_empty (fun _ => le_rfl) (measurable_bdDivDens m T)

/-- **The law given the numbers of species and of taxa only, oriented uniformly**, as a density
against `orientedSARef 0`. -/
theorem orientLaw_bdDivTaxaPrior (b d : ℝ) (m : ℕ) :
    orientLaw ((bdDivTaxaPrior (ι := ι) b d m).map (Prod.mk ∅))
      = (orientedSARef fun _ : ι => (0 : ℝ)).withDensity fun o =>
        (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * emptyDens (bdDivTaxaDens b d m) (forget o) :=
  orientLaw_map_empty (fun _ => le_rfl) (measurable_bdDivTaxaDens m)

theorem map_forget_orientLaw_bdDivTaxaPrior (b d : ℝ) (m : ℕ) :
    (orientLaw ((bdDivTaxaPrior (ι := ι) b d m).map (Prod.mk ∅))).map forget
      = (bdDivTaxaPrior b d m).map (Prod.mk ∅) :=
  map_forget_orientLaw_map_empty (fun _ => le_rfl) (measurable_bdDivTaxaDens m)

/-- **The law given the root age, oriented uniformly**: for each orientation of each ranked tree,
the density of the heights below the root over `2 ^ (n - 1)`. -/
theorem orientLaw_bdDivRootPrior (b d : ℝ) (m : ℕ) (A : ℝ) :
    orientLaw ((bdDivRootPrior (ι := ι) b d m A).map (Prod.mk ∅))
      = Measure.sum fun ε : Fin (Fintype.card ι - 1) → Bool =>
        Measure.sum fun r : RankedTrees ι =>
          ((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).withDensity fun y =>
            (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * bdDivRootDens (ι := ι) b d m A y).map fun y =>
              orientSA ε ((∅ : Finset ι),
                treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights A y)) := by
  ext S hS
  have hT : ∀ r : RankedTrees ι, Measurable fun y : Fin (Fintype.card ι - 2) → ℝ =>
      treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights A y) :=
    fun r => measurable_treeOfRootHeights' r.1 A
  have hm : ∀ (ε : Fin (Fintype.card ι - 1) → Bool) (r : RankedTrees ι),
      Measurable fun y : Fin (Fintype.card ι - 2) → ℝ => orientSA ε ((∅ : Finset ι),
        treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights A y)) :=
    fun ε r => (measurable_orientSA ε).comp (measurable_prodMk_left.comp (hT r))
  have hS' : ∀ ε : Fin (Fintype.card ι - 1) → Bool,
      MeasurableSet (Prod.mk (∅ : Finset ι) ⁻¹' (orientSA ε ⁻¹' S)) :=
    fun ε => measurable_prodMk_left ((measurable_orientSA ε) hS)
  rw [orientLaw, smul_apply, Measure.sum_apply _ hS, Measure.sum_apply _ hS, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun ε => ?_
  rw [Measure.map_apply (measurable_orientSA ε) hS, Measure.map_apply measurable_prodMk_left
    ((measurable_orientSA ε) hS), bdDivRootPrior, Measure.sum_apply _ (hS' ε),
    Measure.sum_apply _ hS, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun r => ?_
  rw [Measure.map_apply (hT r) (hS' ε), Measure.map_apply (hm ε r) hS,
    withDensity_apply _ ((hT r) (hS' ε)), withDensity_apply _ ((hm ε r) hS),
    ← lintegral_const_mul _ (measurable_bdDivRootDens m A)]
  rfl

omit [Nonempty ι] in
/-- Where the density of the law given the root age is positive, the heights below the root are
positive, increasing and below it. -/
theorem bdDivRootDens_ne_zero {m : ℕ} {A : ℝ} {y : Fin (Fintype.card ι - 2) → ℝ}
    (hy : bdDivRootDens (ι := ι) b d m A y ≠ 0) : y ∈ posIncr _ ∧ ∀ j, y j < A := by
  have hP : y ∈ posIncr _ := by
    by_contra h; exact hy (Set.indicator_of_notMem h _)
  refine ⟨hP, fun j => lt_of_not_ge fun hj => hy ?_⟩
  rw [bdDivRootDens, Set.indicator_of_mem hP, Finset.prod_eq_zero (Finset.mem_univ j)
    (bdDepth_of_ge hj), mul_zero, zero_mul]

/-- **The law given the root age, oriented uniformly, forgets to the law.** -/
theorem map_forget_orientLaw_bdDivRootPrior (b d : ℝ) (m : ℕ) {A : ℝ} (hA : 0 < A) :
    (orientLaw ((bdDivRootPrior (ι := ι) b d m A).map (Prod.mk ∅))).map (fun o => (forget o).2)
      = bdDivRootPrior b d m A := by
  have hS : MeasurableSet {t : TimeTree ι |
      ∀ ε, forget (orientSA ε ((∅ : Finset ι), t)) = ((∅ : Finset ι), t)} :=
    measurable_prodMk_left (measurableSet_forget_orientSA (ι := ι))
  have hae0 : ∀ᵐ t ∂bdDivRootPrior (ι := ι) b d m A,
      ∀ ε, forget (orientSA ε ((∅ : Finset ι), t)) = ((∅ : Finset ι), t) := by
    rw [bdDivRootPrior, Measure.ae_sum_iff]
    intro r
    refine (ae_map_iff (measurable_treeOfRootHeights' r.1 A).aemeasurable hS).2 ?_
    rw [ae_withDensity_iff (measurable_bdDivRootDens m A)]
    refine Filter.Eventually.of_forall fun y hy ε => ?_
    obtain ⟨hP, hyR⟩ := bdDivRootDens_ne_zero hy
    have hx := posIncr_subset_validHeights r (rootHeights_mem_posIncr hA hP hyR)
    have e : saTimes (fun _ : ι => (0 : ℝ)) ∅ = fun _ => 0 := by
      funext i; simp [saTimes]
    have h := (orientSA_spec (fitsAncestors_empty r.1) (d := fun _ : ι => (0 : ℝ))
      (fun _ => le_rfl) (x := rootHeights A y) (by rw [e]; exact hx) (by simp) ε).2.2
    rw [e] at h
    exact h
  have h : (fun o : OrientedSATree ι => (forget o).2) = Prod.snd ∘ forget := rfl
  have hae : ∀ᵐ p ∂(bdDivRootPrior (ι := ι) b d m A).map (Prod.mk (∅ : Finset ι)),
      ∀ ε, forget (orientSA ε p) = p :=
    (ae_map_iff measurable_prodMk_left.aemeasurable measurableSet_forget_orientSA).2 hae0
  rw [h, ← Measure.map_map measurable_snd measurable_forget, map_forget_orientLaw hae,
    Measure.map_map measurable_snd measurable_prodMk_left]
  exact Measure.map_id

end OrientedSATree

end PhyloLean
