import PhyloLean.Spec.Vector

/-!
# `WeightedDirichlet`: the Dirichlet law scaled onto a hyperplane

PhyloSpec's `WeightedDirichlet(concentration, weights, mean)` draws `q` from
`Dirichlet(concentration)` and returns `x_i = m W q_i / w_i`, `W = ∑ w` the total weight and `m` the
mean (default `1`), so that the weighted mean `∑ w_i x_i / W` is `m`. Its values lie on the
hyperplane `H = {x : x_i > 0, ∑ w_i x_i = m W}`, which moves with `w` and `m`.

**The weights and the mean are indices of the binding, not random arguments**, as the coalescent
takes its sampling ages (`coalescent s`): `weightedDirichlet k w m` is a distribution in the
concentrations alone. For fixed `w` and `m` the hyperplane is fixed, and the law has a density on
it against a fixed reference measure (`hyperplaneRef w m`): Lebesgue measure on the first `k`
coordinates `(x_0, …, x_{k-1})`, the last being `x_k = (m W - ∑_{i<k} w_i x_i) / w_k`, as
`Dirichlet`'s reference measure is Lebesgue measure on the first `k` coordinates of the simplex
(`simplexRef`). No reference measure dominates the laws at two different hyperplanes, so a prior on
the weights or the mean would need a different construction.

The density at `x` is the Dirichlet density at the point `q_i = w_i x_i / ∑_j w_j x_j` of the
simplex (on `H`, `q_i = w_i x_i / (m W)`, the inverse of PhyloSpec's map) times the constant
Jacobian `c = ∏_{i<k} w_i / (m W)` of `x ↦ (q_0, …, q_{k-1})`.

| Theorem | Statement |
|---|---|
| `weightedProportion_pos`, `sum_weightedProportion` | `q_i > 0` and `∑ q = 1` |
| `withDensity_hyperplaneRef_eq_map` | **the measure with this density is the image of `Dirichlet(α)` under PhyloSpec's map** (the linear change of variables `u_i = m W y_i / w_i`, Jacobian `1 / c`) |
| `weightedDirichlet_law`, `weightedDirichlet_law_eq_map` | the law as reference measure and density, and as PhyloSpec defines it |
| `ae_weightedDirichlet_mem_hyperplane` | almost every value is on `H` |
| `weightedDirichletCounts_law` | the overload with positive integer weights: the same law at the weights cast to reals |
| `weightedDirichlet_density`, `_proportion`, `_jacobian` | the display theorems |

The normalisation is Dirichlet's (`dirichlet`, from the Dirichlet integral `lintegral_dirKernel`),
carried by the change of variables: nothing is assumed.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

variable {k : ℕ}

/-! ### The point of the simplex and the Jacobian -/

/-- The share `q_i = w_i x_i / ∑_j w_j x_j` of the weighted total: the point of the simplex that
PhyloSpec's map sends to `x`, when `x` is on the hyperplane. -/
noncomputable def weightedProportion (w x : Fin (k + 1) → PositiveReal) (i : Fin (k + 1)) : ℝ :=
  (w i : ℝ) * x i / ∑ j, (w j : ℝ) * x j

theorem weightedTotal_pos (w x : Fin (k + 1) → PositiveReal) : 0 < ∑ j, (w j : ℝ) * x j :=
  Finset.sum_pos (fun j _ => mul_pos (w j).2 (x j).2) Finset.univ_nonempty

theorem weightedProportion_pos (w x : Fin (k + 1) → PositiveReal) (i : Fin (k + 1)) :
    0 < weightedProportion w x i :=
  div_pos (mul_pos (w i).2 (x i).2) (weightedTotal_pos w x)

theorem sum_weightedProportion (w x : Fin (k + 1) → PositiveReal) :
    ∑ i, weightedProportion w x i = 1 := by
  simp only [weightedProportion, ← Finset.sum_div]
  exact div_self (weightedTotal_pos w x).ne'

/-- `q` as a point of the simplex. -/
noncomputable def weightedProportions (w x : Fin (k + 1) → PositiveReal) : Simplex (k + 1) :=
  ⟨weightedProportion w x, fun i => (weightedProportion_pos w x i).le, sum_weightedProportion w x⟩

theorem measurable_weightedProportions (w : Fin (k + 1) → PositiveReal) :
    Measurable (weightedProportions w) := by
  have hc : ∀ j, Measurable fun x : Fin (k + 1) → PositiveReal => (w j : ℝ) * (x j : ℝ) :=
    fun j => (measurable_subtype_coe.comp (measurable_pi_apply j)).const_mul _
  have hs : Measurable fun x : Fin (k + 1) → PositiveReal => ∑ j, (w j : ℝ) * (x j : ℝ) :=
    Finset.measurable_sum (f := fun j (x : Fin (k + 1) → PositiveReal) => (w j : ℝ) * (x j : ℝ))
      _ fun j _ => hc j
  exact (measurable_pi_iff.2 fun i => (hc i).div hs).subtype_mk

/-- The total weight `W = ∑ w`. -/
noncomputable def totalWeight (w : Fin (k + 1) → PositiveReal) : ℝ := ∑ j, (w j : ℝ)

theorem totalWeight_pos (w : Fin (k + 1) → PositiveReal) : 0 < totalWeight w :=
  Finset.sum_pos (fun j _ => (w j).2) Finset.univ_nonempty

/-- The Jacobian `c = ∏_{i<k} w_i / (m W)` of `(x_0, …, x_{k-1}) ↦ (q_0, …, q_{k-1})` on the
hyperplane. -/
noncomputable def weightedDirichletJacobian (w : Fin (k + 1) → PositiveReal) (m : PositiveReal) :
    ℝ :=
  ∏ i : Fin k, (w i.castSucc : ℝ) / (m * ∑ j, (w j : ℝ))

/-! ### PhyloSpec's map and the reference measure -/

/-- A real number as a positive one: itself if positive, `1` otherwise (only ever used off the
support). -/
noncomputable def posOrOne (t : ℝ) : PositiveReal :=
  ⟨if 0 < t then t else 1, by split_ifs with h; exacts [h, one_pos]⟩

theorem posOrOne_of_pos {t : ℝ} (h : 0 < t) : (posOrOne t : ℝ) = t := ite_eq_left h

theorem measurable_posOrOne : Measurable posOrOne :=
  (Measurable.ite measurableSet_Ioi measurable_id measurable_const).subtype_mk

/-- **PhyloSpec's map** `x_i = m W q_i / w_i` from the simplex (on its boundary, where some
`q_i = 0`, a fixed point instead; the Dirichlet law does not charge it). -/
noncomputable def weightedScale (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    (q : Simplex (k + 1)) : Fin (k + 1) → PositiveReal :=
  fun i => posOrOne (m * totalWeight w * q.1 i / w i)

theorem measurable_weightedScale (w : Fin (k + 1) → PositiveReal) (m : PositiveReal) :
    Measurable (weightedScale w m) :=
  measurable_pi_iff.2 fun i => measurable_posOrOne.comp
    ((((measurable_pi_apply i).comp measurable_subtype_coe).const_mul _).div_const _)

/-- The region of the first `k` coordinates of the hyperplane: `u_i > 0` and
`∑_{i<k} w_i u_i < m W`, so that the last coordinate is positive too. -/
def hyperplaneRegion (w : Fin (k + 1) → PositiveReal) (m : PositiveReal) : Set (Fin k → ℝ) :=
  {u | (∀ i, 0 < u i) ∧ ∑ i, (w i.castSucc : ℝ) * u i < m * totalWeight w}

theorem measurableSet_hyperplaneRegion (w : Fin (k + 1) → PositiveReal) (m : PositiveReal) :
    MeasurableSet (hyperplaneRegion w m) := by
  have : hyperplaneRegion w m
      = (⋂ i, {u : Fin k → ℝ | 0 < u i}) ∩ {u | ∑ i, (w i.castSucc : ℝ) * u i < m * totalWeight w} := by
    ext u; simp only [hyperplaneRegion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [this]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (measurableSet_lt (Finset.measurable_sum (f := fun i (u : Fin k → ℝ) =>
      (w i.castSucc : ℝ) * u i) _ fun i _ => (measurable_pi_apply i).const_mul _) measurable_const)

/-- The last coordinate of the point of the hyperplane with the first coordinates `u`:
`(m W - ∑_{i<k} w_i u_i) / w_k`. -/
noncomputable def hyperplaneLast (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    (u : Fin k → ℝ) : ℝ :=
  (m * totalWeight w - ∑ i, (w i.castSucc : ℝ) * u i) / w (Fin.last k)

/-- The point `(u, hyperplaneLast u)` of the hyperplane (coordinates that are not positive, off the
region, replaced by `1`). -/
noncomputable def hyperplaneLift (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    (u : Fin k → ℝ) : Fin (k + 1) → PositiveReal :=
  fun i => posOrOne ((Fin.snoc u (hyperplaneLast w m u) : Fin (k + 1) → ℝ) i)

theorem measurable_hyperplaneLift (w : Fin (k + 1) → PositiveReal) (m : PositiveReal) :
    Measurable (hyperplaneLift w m) := by
  have hl : Measurable (hyperplaneLast w m) :=
    (measurable_const.sub (Finset.measurable_sum (f := fun i (u : Fin k → ℝ) =>
      (w i.castSucc : ℝ) * u i) _ fun i _ => (measurable_pi_apply i).const_mul _)).div_const _
  refine measurable_pi_iff.2 fun i => measurable_posOrOne.comp ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact hl
  · simp only [Fin.snoc_castSucc]; exact measurable_pi_apply j

/-- **The reference measure of `WeightedDirichlet` at the weights `w` and the mean `m`**: Lebesgue
measure on the first `k` coordinates of the hyperplane `∑ w_i x_i = m W`, the last coordinate
determined by them. -/
noncomputable def hyperplaneRef (w : Fin (k + 1) → PositiveReal) (m : PositiveReal) :
    Measure (Fin (k + 1) → PositiveReal) :=
  (volume.restrict (hyperplaneRegion w m)).map (hyperplaneLift w m)

instance (w : Fin (k + 1) → PositiveReal) (m : PositiveReal) : SFinite (hyperplaneRef w m) := by
  unfold hyperplaneRef; infer_instance

/-- The density of `WeightedDirichlet`: the Dirichlet density at `q = weightedProportions w x`
times the Jacobian `c`. -/
noncomputable def weightedDirichletPDFReal (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    (α x : Fin (k + 1) → PositiveReal) : ℝ :=
  dirichletPDFReal (fun i => (α i : ℝ)) (weightedProportions w x).1 * weightedDirichletJacobian w m

theorem measurable_weightedDirichletPDFReal (w : Fin (k + 1) → PositiveReal) (m : PositiveReal) :
    Measurable fun p : (Fin (k + 1) → PositiveReal) × (Fin (k + 1) → PositiveReal) =>
      weightedDirichletPDFReal w m p.1 p.2 :=
  (measurable_dirichletPDFReal.comp
    (measurable_fst.prodMk ((measurable_weightedProportions w).comp measurable_snd))).mul_const _

theorem measurable_weightedDirichletPDFReal_right (w : Fin (k + 1) → PositiveReal)
    (m : PositiveReal) (α : Fin (k + 1) → PositiveReal) :
    Measurable (weightedDirichletPDFReal w m α) :=
  (measurable_dirichletPDFReal.comp
    ((measurable_const (a := α)).prodMk (measurable_weightedProportions w))).mul_const _

/-! ### The change of variables -/

/-- The scaling `y_i ↦ m W y_i / w_i` of the first `k` coordinates, from the simplex to the
hyperplane. -/
noncomputable def hyperplaneScaling (w : Fin (k + 1) → PositiveReal) (m : PositiveReal) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  Matrix.toLin' (Matrix.diagonal fun i => m * totalWeight w / w i.castSucc)

theorem hyperplaneScaling_apply (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    (y : Fin k → ℝ) (i : Fin k) :
    hyperplaneScaling w m y i = m * totalWeight w / w i.castSucc * y i := by
  simp [hyperplaneScaling, Matrix.mulVec_diagonal]

theorem det_hyperplaneScaling (w : Fin (k + 1) → PositiveReal) (m : PositiveReal) :
    LinearMap.det (hyperplaneScaling w m) = ∏ i : Fin k, m * totalWeight w / w i.castSucc := by
  rw [hyperplaneScaling, LinearMap.det_toLin', Matrix.det_diagonal]

theorem det_hyperplaneScaling_mul_jacobian (w : Fin (k + 1) → PositiveReal) (m : PositiveReal) :
    LinearMap.det (hyperplaneScaling w m) * weightedDirichletJacobian w m = 1 := by
  rw [det_hyperplaneScaling, weightedDirichletJacobian, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  have h1 := (w i.castSucc).2
  have h2 := mul_pos m.2 (totalWeight_pos w)
  rw [totalWeight] at h2
  rw [totalWeight]
  field_simp
  exact div_self h2.ne'

theorem mem_hyperplaneRegion_scaling (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    (y : Fin k → ℝ) : hyperplaneScaling w m y ∈ hyperplaneRegion w m ↔ y ∈ dirRegion k 1 := by
  have hM := mul_pos m.2 (totalWeight_pos w)
  have hd : ∀ i : Fin k, 0 < (m : ℝ) * totalWeight w / w i.castSucc :=
    fun i => div_pos hM (w i.castSucc).2
  have hs : ∑ i, (w i.castSucc : ℝ) * hyperplaneScaling w m y i = m * totalWeight w * ∑ i, y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hyperplaneScaling_apply]
    have := (w i.castSucc).2
    field_simp
  simp only [hyperplaneRegion, dirRegion, mem_ofPred_eq]
  rw [hs]
  simp only [hyperplaneScaling_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => (pos_iff_pos_of_mul_pos (h1 i)).1 (hd i), (mul_lt_iff_lt_one_right hM).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => mul_pos (hd i) (h1 i), mul_lt_of_lt_one_right hM h2⟩

/-- On the region, the lift of the scaled coordinates is PhyloSpec's map at the point of the
simplex. -/
theorem hyperplaneLift_scaling (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    {y : Fin k → ℝ} (hy : y ∈ dirRegion k 1) :
    hyperplaneLift w m (hyperplaneScaling w m y) = weightedScale w m (simplexLift y) := by
  have hc : (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 := ⟨fun i => (hy.1 i).le, hy.2.le⟩
  funext i
  simp only [hyperplaneLift, weightedScale, simplexLift, dite_eq_left hc]
  congr 1
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last, hyperplaneLast]
    have hs : ∑ i, (w i.castSucc : ℝ) * hyperplaneScaling w m y i
        = m * totalWeight w * ∑ i, y i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hyperplaneScaling_apply]
      have := (w i.castSucc).2
      field_simp
    rw [hs]
    ring
  · simp only [Fin.snoc_castSucc, hyperplaneScaling_apply]
    ring

/-- At an interior point of the simplex, the share of PhyloSpec's map is the point itself. -/
theorem weightedProportions_weightedScale (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    (q : Simplex (k + 1)) (hq : ∀ i, 0 < q.1 i) :
    weightedProportions w (weightedScale w m q) = q := by
  have hM := mul_pos m.2 (totalWeight_pos w)
  have hx : ∀ i, ((weightedScale w m q i : PositiveReal) : ℝ) = m * totalWeight w * q.1 i / w i :=
    fun i => posOrOne_of_pos (div_pos (mul_pos hM (hq i)) (w i).2)
  have hwx : ∀ i, (w i : ℝ) * (weightedScale w m q i : ℝ) = m * totalWeight w * q.1 i := by
    intro i; rw [hx]; have := (w i).2; field_simp
  apply Subtype.ext
  funext i
  simp only [weightedProportions, weightedProportion, hwx, ← Finset.mul_sum, q.2.2, mul_one]
  exact mul_div_cancel_left₀ _ hM.ne'

/-- **The change of variables** `u = D y`, `D` the scaling `y_i ↦ m W y_i / w_i`: an integral over
the region of the hyperplane is `det D` times the integral over the Dirichlet region of the
integrand at PhyloSpec's map. -/
theorem lintegral_hyperplaneRegion (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    {F : (Fin (k + 1) → PositiveReal) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u in hyperplaneRegion w m, F (hyperplaneLift w m u)
      = ENNReal.ofReal (LinearMap.det (hyperplaneScaling w m))
        * ∫⁻ y in dirRegion k 1, F (weightedScale w m (simplexLift y)) := by
  have hδ : 0 < LinearMap.det (hyperplaneScaling w m) := by
    rw [det_hyperplaneScaling]
    exact Finset.prod_pos fun i _ => div_pos (mul_pos m.2 (totalWeight_pos w)) (w i.castSucc).2
  have hD : Measurable (hyperplaneScaling w m) :=
    (hyperplaneScaling w m).continuous_of_finiteDimensional.measurable
  have hG : Measurable ((hyperplaneRegion w m).indicator fun u => F (hyperplaneLift w m u)) :=
    (hF.comp (measurable_hyperplaneLift w m)).indicator (measurableSet_hyperplaneRegion w m)
  have hcv : ∫⁻ y, (hyperplaneRegion w m).indicator (fun u => F (hyperplaneLift w m u))
      (hyperplaneScaling w m y)
      = ENNReal.ofReal |(LinearMap.det (hyperplaneScaling w m))⁻¹|
        * ∫⁻ u, (hyperplaneRegion w m).indicator (fun u => F (hyperplaneLift w m u)) u := by
    rw [← lintegral_map hG hD, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hδ.ne',
      lintegral_smul_measure, smul_eq_mul]
  have hpt : ∀ y, (hyperplaneRegion w m).indicator (fun u => F (hyperplaneLift w m u))
      (hyperplaneScaling w m y)
      = (dirRegion k 1).indicator (fun y => F (weightedScale w m (simplexLift y))) y := by
    intro y
    by_cases hy : y ∈ dirRegion k 1
    · rw [indicator_of_mem ((mem_hyperplaneRegion_scaling w m y).2 hy), indicator_of_mem hy,
        hyperplaneLift_scaling w m hy]
    · rw [indicator_of_notMem (fun h => hy ((mem_hyperplaneRegion_scaling w m y).1 h)),
        indicator_of_notMem hy]
  simp_rw [hpt] at hcv
  rw [← lintegral_indicator (measurableSet_hyperplaneRegion w m),
    ← lintegral_indicator (measurableSet_dirRegion k 1), hcv, ← mul_assoc,
    ← ENNReal.ofReal_mul hδ.le, abs_of_pos (inv_pos.2 hδ), mul_inv_cancel₀ hδ.ne',
    ENNReal.ofReal_one, one_mul]

/-- **The measure with the density of `WeightedDirichlet` on the hyperplane is the image of
`Dirichlet(α)` under PhyloSpec's map** `x_i = m W q_i / w_i`. The linear change of variables
`u_i = m W y_i / w_i` of the first `k` coordinates (`lintegral_hyperplaneRegion`) has the Jacobian
`∏_{i<k} m W / w_i = 1 / c`, and sends the Dirichlet region onto the region of the hyperplane. -/
theorem withDensity_hyperplaneRef_eq_map (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    (α : Fin (k + 1) → PositiveReal) :
    (hyperplaneRef w m).withDensity (fun x => ENNReal.ofReal (weightedDirichletPDFReal w m α x))
      = ((dirichlet k).law α).map (weightedScale w m) := by
  have hf : Measurable fun x => ENNReal.ofReal (weightedDirichletPDFReal w m α x) :=
    ENNReal.measurable_ofReal.comp (measurable_weightedDirichletPDFReal_right w m α)
  have hg : Measurable fun q : Simplex (k + 1) =>
      ENNReal.ofReal (dirichletPDFReal (fun i => (α i : ℝ)) q.1) :=
    (ENNReal.measurable_ofReal.comp measurable_dirichletPDFReal).comp
      (measurable_const.prodMk measurable_id)
  have hT := measurable_weightedScale w m
  ext S hS
  rw [withDensity_apply _ hS, Measure.map_apply hT hS, dirichlet_law,
    withDensity_apply _ (hT hS), ← lintegral_indicator hS, ← lintegral_indicator (hT hS),
    hyperplaneRef, lintegral_map (hf.indicator hS) (measurable_hyperplaneLift w m), simplexRef,
    lintegral_map (hg.indicator (hT hS)) measurable_simplexLift,
    lintegral_hyperplaneRegion w m (hf.indicator hS),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (measurableSet_dirRegion k 1) fun y hy => ?_
  have hc : (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 := ⟨fun i => (hy.1 i).le, hy.2.le⟩
  have hq : ∀ i, 0 < (simplexLift y).1 i := fun i => by
    simp only [simplexLift, dite_eq_left hc]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; linarith [hy.2]
    · simp only [Fin.snoc_castSucc]; exact hy.1 j
  have hδ : 0 ≤ LinearMap.det (hyperplaneScaling w m) := by
    rw [det_hyperplaneScaling]
    exact Finset.prod_nonneg fun i _ => (div_pos (mul_pos m.2 (totalWeight_pos w)) (w i.castSucc).2).le
  by_cases hS' : weightedScale w m (simplexLift y) ∈ S
  · have hS'' : simplexLift y ∈ weightedScale w m ⁻¹' S := hS'
    rw [indicator_of_mem hS', indicator_of_mem hS'', weightedDirichletPDFReal,
      weightedProportions_weightedScale w m _ hq, ← ENNReal.ofReal_mul hδ]
    congr 1
    rw [mul_comm (dirichletPDFReal _ _), ← mul_assoc, det_hyperplaneScaling_mul_jacobian, one_mul]
  · have hS'' : simplexLift y ∉ weightedScale w m ⁻¹' S := hS'
    rw [indicator_of_notMem hS', indicator_of_notMem hS'', mul_zero]

/-! ### The binding -/

/-- **PhyloSpec's `WeightedDirichlet(concentration, weights, mean)`** with `K = k + 1` entries, at
fixed weights `w` and mean `m`, both positive: a distribution in the concentrations `α` on the
positive vectors, against `hyperplaneRef w m`. The weights and the mean are **indices** of the
binding, not random arguments: the values lie on the hyperplane `∑ w_i x_i = m ∑ w`, which moves
with them, so no fixed reference measure dominates the laws at different weights or means, and a
prior on the weights or the mean would need a different construction. PhyloSpec's default mean is
`1` (`weightedDirichlet k w 1`). -/
@[phylospec "phylospec.distributions.WeightedDirichlet" "concentration" "weights,mean"]
noncomputable def weightedDirichlet (k : ℕ) (weights : Fin (k + 1) → PositiveReal)
    (mean : PositiveReal) :
    PSDistribution (Fin (k + 1) → PositiveReal) (Fin (k + 1) → PositiveReal) where
  ref := hyperplaneRef weights mean
  dens α x := ENNReal.ofReal (weightedDirichletPDFReal weights mean α x)
  measurable_dens := ENNReal.measurable_ofReal.comp (measurable_weightedDirichletPDFReal _ _)
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb α := by
    rw [withDensity_hyperplaneRef_eq_map]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_weightedScale _ _).aemeasurable).2
      inferInstance

@[phylospec_law weightedDirichlet
  r"Weighted Dirichlet with $K = k + 1$ entries (the length of `concentration`): $x_i = m W q_i /
    w_i$, $q$ Dirichlet with the concentrations $\alpha_i > 0$, $w_i > 0$ the weights, $W =
    \sum_i w_i$ and $m > 0$ the mean (default $1$), so that $\sum_i w_i x_i = m W$. The density on
    that hyperplane is the Dirichlet density at $q_i = w_i x_i / \sum_j w_j x_j$ times the
    Jacobian $c = \prod_{i<k} w_i / (m W)$, and the law is PhyloSpec's image of the Dirichlet law
    (`weightedDirichlet_law_eq_map`). Random: $x$; given: $\alpha$. The weights and the mean are
    indices of the binding (data), because the hyperplane moves with them: a prior on them would
    need a different construction."
  r"Lebesgue measure on the first $k$ coordinates $(x_0, \dots, x_{k-1})$ of the hyperplane, the
    last being $x_k = (m W - \sum_{i<k} w_i x_i) / w_k$ (`hyperplaneRef`)."
  r"None: Dirichlet's normalisation (the Dirichlet integral, `lintegral_dirKernel`), carried by
    the linear change of variables $u_i = m W y_i / w_i$ of Jacobian $1 / c$
    (`withDensity_hyperplaneRef_eq_map`)."]
theorem weightedDirichlet_law (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    (α : Fin (k + 1) → PositiveReal) :
    (weightedDirichlet k w m).law α = (hyperplaneRef w m).withDensity fun x =>
      ENNReal.ofReal (weightedDirichletPDFReal w m α x) := rfl

/-- **The law of `WeightedDirichlet` is PhyloSpec's definition**: the image of `Dirichlet(α)` under
`x_i = m W q_i / w_i`. -/
theorem weightedDirichlet_law_eq_map (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    (α : Fin (k + 1) → PositiveReal) :
    (weightedDirichlet k w m).law α = ((dirichlet k).law α).map (weightedScale w m) :=
  withDensity_hyperplaneRef_eq_map w m α

/-- **Almost every value is on the hyperplane** `∑ w_i x_i = m ∑ w`. -/
theorem ae_weightedDirichlet_mem_hyperplane (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    (α : Fin (k + 1) → PositiveReal) :
    ∀ᵐ x ∂(weightedDirichlet k w m).law α, ∑ i, (w i : ℝ) * x i = m * ∑ i, (w i : ℝ) := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have hm : MeasurableSet {x : Fin (k + 1) → PositiveReal | ∑ i, (w i : ℝ) * x i = m * ∑ i, (w i : ℝ)} :=
    measurableSet_eq_fun (Finset.measurable_sum (f := fun i (x : Fin (k + 1) → PositiveReal) =>
      (w i : ℝ) * (x i : ℝ)) _ fun i _ =>
      (measurable_subtype_coe.comp (measurable_pi_apply i)).const_mul _) measurable_const
  show ∀ᵐ x ∂hyperplaneRef w m, _
  rw [hyperplaneRef, ae_map_iff (measurable_hyperplaneLift w m).aemeasurable hm,
    ae_restrict_iff' (measurableSet_hyperplaneRegion w m)]
  refine Filter.Eventually.of_forall fun u hu => ?_
  have hlast : 0 < hyperplaneLast w m u :=
    div_pos (sub_pos.2 hu.2) (w (Fin.last k)).2
  rw [Fin.sum_univ_castSucc]
  simp only [hyperplaneLift, Fin.snoc_castSucc, Fin.snoc_last, posOrOne_of_pos (hu.1 _)]
  rw [posOrOne_of_pos hlast, hyperplaneLast]
  have := (w (Fin.last k)).2
  rw [← totalWeight]
  field_simp
  ring

/-- **PhyloSpec's `WeightedDirichlet(concentration, weights, mean)` with positive integer
weights** (such as the site counts of the partitions): `weightedDirichlet` at the weights cast to
reals. -/
@[phylospec "phylospec.distributions.WeightedDirichlet" "concentration" "weights,mean"]
noncomputable def weightedDirichletCounts (k : ℕ) (weights : Fin (k + 1) → PositiveInteger)
    (mean : PositiveReal) :
    PSDistribution (Fin (k + 1) → PositiveReal) (Fin (k + 1) → PositiveReal) :=
  weightedDirichlet k (fun i => ⟨(weights i : ℝ), Nat.cast_pos.2 (weights i).2⟩) mean

@[phylospec_law weightedDirichletCounts
  r"As `weightedDirichlet`, at the weights $w_i$ positive integers (PhyloSpec's example: the site
    counts of the partitions), cast to reals. The weights and the mean are indices of the binding
    (data)."
  r"`hyperplaneRef` at the weights cast to reals: Lebesgue measure on the first $k$ coordinates of
    the hyperplane $\sum_i w_i x_i = m \sum_i w_i$."
  r"None: as `weightedDirichlet`."]
theorem weightedDirichletCounts_law (w : Fin (k + 1) → PositiveInteger) (m : PositiveReal)
    (α : Fin (k + 1) → PositiveReal) :
    (weightedDirichletCounts k w m).law α
      = (hyperplaneRef (fun i => ⟨(w i : ℝ), Nat.cast_pos.2 (w i).2⟩) m).withDensity fun x =>
        ENNReal.ofReal (weightedDirichletPDFReal (fun i => ⟨(w i : ℝ), Nat.cast_pos.2 (w i).2⟩) m α x) :=
  rfl

/-! ### Display -/

/-- **The density of `WeightedDirichlet(α, w, m)`**: the Dirichlet density at `q` times `c`. -/
@[phylospec_display weightedDirichlet]
theorem weightedDirichlet_density (w : Fin (k + 1) → PositiveReal) (m : PositiveReal)
    (α x : Fin (k + 1) → PositiveReal) :
    (weightedDirichlet k w m).dens α x
      = ENNReal.ofReal (Real.Gamma (∑ i, (α i : ℝ)) / (∏ i, Real.Gamma (α i : ℝ))
          * (∏ i, weightedProportion w x i ^ ((α i : ℝ) - 1)) * weightedDirichletJacobian w m) := by
  show ENNReal.ofReal (dirichletPDFReal _ (weightedProportion w x) * _) = _
  rw [dirichletPDFReal, ite_eq_left (weightedProportion_pos w x)]

/-- The density of the overload with positive integer weights. -/
@[phylospec_display weightedDirichletCounts]
theorem weightedDirichletCounts_density (w : Fin (k + 1) → PositiveInteger) (m : PositiveReal)
    (α x : Fin (k + 1) → PositiveReal) :
    (weightedDirichletCounts k w m).dens α x
      = ENNReal.ofReal (Real.Gamma (∑ i, (α i : ℝ)) / (∏ i, Real.Gamma (α i : ℝ))
          * (∏ i, weightedProportion (fun i => ⟨(w i : ℝ), Nat.cast_pos.2 (w i).2⟩) x i
              ^ ((α i : ℝ) - 1))
          * weightedDirichletJacobian (fun i => ⟨(w i : ℝ), Nat.cast_pos.2 (w i).2⟩) m) :=
  weightedDirichlet_density _ m α x

/-- The point `q` of the simplex. -/
@[phylospec_display weightedDirichlet weightedDirichletCounts]
theorem weightedDirichlet_proportion (w x : Fin (k + 1) → PositiveReal) (i : Fin (k + 1)) :
    weightedProportion w x i = (w i : ℝ) * x i / ∑ j, (w j : ℝ) * x j := rfl

/-- The Jacobian `c`. -/
@[phylospec_display weightedDirichlet weightedDirichletCounts]
theorem weightedDirichlet_jacobian (w : Fin (k + 1) → PositiveReal) (m : PositiveReal) :
    weightedDirichletJacobian w m = ∏ i : Fin k, (w i.castSucc : ℝ) / (m * ∑ j, (w j : ℝ)) := rfl

end PhyloLean.Spec
