import PhyloLean.BirthDeath.SampledAncestors
import PhyloLean.BirthDeath.SamplingRootAge

/-!
# The fossilized birth-death prior on sampled-ancestor trees, conditioned on the root age

The model of `BirthDeath/SampledAncestors` conditioned on the age `R` of the root rather than on
the origin, as `BirthDeath/SamplingRootAge` does for the model with removal: the factor
`g T · λ g R` of the origin and the root is dropped, and the law of the tree given `R` and the
sampling times is the normalisation of

  `∏_{a ∈ A} ψ (1 - r) / 2 · ∏_{tips} saTip (s i) · ∏_{branching j below the root} λ g (x j)`

on the sampled-ancestor trees with the root at `R` (`saRootMeasure`, `saRootPrior`). The root is a
branching vertex: a ranked tree carries `A` below its root (`FitsAncestorsRoot`) when it carries
`A` and no ancestor's parent is the root (with every taxon younger than `R`, no ancestor can be).
It is the conditional law of the forward process given the sampling times and a birth at the root
at `R` (`BirthDeath/Forward/RootSA`, `lintegral_bdsrLabelled_eq_saRootPrior`).
At `r = 0` this is the law PhyloSpec's `FossilizedBirthDeath` with `rootAge` is bound to, conditioned
on the root age, the taxa and their ages (`Spec/Bindings`, `fbdGivenAges`). The law given the root age
and the number of samples, the ages random, is `fbdTreeLaw` (`Forward/RootCountSA`).

| Object | Meaning |
|---|---|
| `saRootCoord`, `saRootHeightMeasure` | the measure on the heights below the root |
| `saRootH A τ x`, `saRootDens s A τ R y` | the factor of the branching vertices below the root; the density of the heights below the root at `R` |
| `saTreeOfRoot s A τ R y` | the sampled-ancestor tree with root at `R` and heights `y` below it |
| `saRootMeasure s R`, `saRootPrior s R` | **the prior conditioned on the root age `R` and the sampling times** |
| `saRootKernel` | the prior as a kernel in `(λ, μ, ψ, ρ, r, R)` |

| Theorem | Statement |
|---|---|
| `saRootMeasure_lt_top`, `saRootMeasure_univ_ne_zero` | the total mass is finite, and positive when the root is above every taxon and every taxon has a positive factor |
| `isProbabilityMeasure_saRootPrior` | **so the prior conditioned on the root age is a probability measure** |
| `saRootMeasure_one`, `saRootPrior_one` | **at `r = 1` it is `bdsRootPrior`, carried to the trees with no sampled ancestor** |
| `isMarkovKernel_saRootKernel` | a Markov kernel in the parameters |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The measure on the height of the interior vertex of rank `j` below the root: `saCoord`. -/
noncomputable def saRootCoord (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι)
    (j : Fin (Fintype.card ι - 2)) : Measure ℝ :=
  saCoord s A τ ⟨j, by have := j.isLt; omega⟩

instance sigmaFinite_saRootCoord (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι)
    (j : Fin (Fintype.card ι - 2)) : SigmaFinite (saRootCoord s A τ j) := by
  unfold saRootCoord; infer_instance

/-- The measure on the heights below the root: Lebesgue measure on the free heights, the point
mass at `s a` on the height of the parent of each ancestor `a`. -/
noncomputable def saRootHeightMeasure (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) :
    Measure (Fin (Fintype.card ι - 2) → ℝ) :=
  Measure.pi (saRootCoord s A τ)

instance (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) :
    SigmaFinite (saRootHeightMeasure s A τ) := by
  unfold saRootHeightMeasure; infer_instance

theorem saRootHeightMeasure_empty (s : ι → ℝ) (τ : RankedTree ι) :
    saRootHeightMeasure s ∅ τ = volume := by
  unfold saRootHeightMeasure saRootCoord
  rw [volume_pi]
  congr

/-- A ranked tree carries the ancestors `A` below its root: it carries them (`FitsAncestors`) and
no ancestor is the root. -/
def FitsAncestorsRoot (τ : RankedTree ι) (A : Finset ι) : Prop :=
  FitsAncestors τ A ∧ ∀ a ∈ A, parentRank τ a < Fintype.card ι - 2

theorem fitsAncestorsRoot_empty (τ : RankedTree ι) : FitsAncestorsRoot τ ∅ :=
  ⟨fitsAncestors_empty τ, by simp⟩

variable (lam mu psi rho rem : ℝ)

/-- The factor of the branching vertices below the root, `∏_j λ g (x j)` over the interior
vertices below the root that are not the parent of an ancestor, on positive increasing heights. -/
noncomputable def saRootH (A : Finset ι) (τ : RankedTree ι)
    (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  (posIncr (Fintype.card ι - 1)).indicator (fun x =>
    ∏ j : Fin (Fintype.card ι - 2), if j.val ∈ A.image (parentRank τ) then 1
      else ENNReal.ofReal (lam * bdsG lam mu psi rho (lowerHeights x j))) x

/-- The density of the heights below the root at `R`, for the ancestors `A` and the ranked tree
`τ`: the factor of the taxa times `saRootH`, on valid heights. -/
noncomputable def saRootDens (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) (R : ℝ)
    (y : Fin (Fintype.card ι - 2) → ℝ) : ℝ≥0∞ :=
  (validHeights (saTimes s A) τ).indicator
    (fun x => saTaxa lam mu psi rho rem s A * saRootH lam mu psi rho A τ x) (rootHeights R y)

/-- The sampled-ancestor tree with ancestors `A`, ranked tree `τ`, root at `R` and heights `y`
below it. -/
noncomputable def saTreeOfRoot [Nonempty ι] (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι)
    (R : ℝ) (y : Fin (Fintype.card ι - 2) → ℝ) : SATree ι :=
  (A, treeOfHeights (saTimes s A) τ (rootHeights R y))

open Classical in
/-- The sampled-ancestor trees with the root at `R`, valid heights for the sampling times `s`, and
the density `saRootDens`. -/
noncomputable def saRootMeasure [Nonempty ι] (s : ι → ℝ) (R : ℝ) : Measure (SATree ι) :=
  Measure.sum fun A : Finset ι => Measure.sum fun τ : RankedTrees ι =>
    if FitsAncestorsRoot τ.1 A then
      ((saRootHeightMeasure s A τ.1).withDensity (saRootDens lam mu psi rho rem s A τ.1 R)).map
        (saTreeOfRoot s A τ.1 R)
    else 0

/-- **The fossilized birth-death prior conditioned on the root age `R`** and the sampling times
`s`, with removal probability `r`: the normalisation of `saRootMeasure s R`. -/
noncomputable def saRootPrior [Nonempty ι] (s : ι → ℝ) (R : ℝ) : Measure (SATree ι) :=
  (saRootMeasure lam mu psi rho rem s R univ)⁻¹ • saRootMeasure lam mu psi rho rem s R

variable {lam mu psi rho rem}

theorem measurable_saTreeOfRoot_joint [Nonempty ι] (s : ι → ℝ) (A : Finset ι)
    (τ : RankedTree ι) :
    Measurable fun p : ℝ × (Fin (Fintype.card ι - 2) → ℝ) => saTreeOfRoot s A τ p.1 p.2 :=
  measurable_prodMk_left.comp ((measurable_treeOfHeights _ τ).comp measurable_rootHeights)

theorem measurable_saTreeOfRoot [Nonempty ι] (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι)
    (R : ℝ) : Measurable (saTreeOfRoot s A τ R) :=
  (measurable_saTreeOfRoot_joint s A τ).comp (measurable_const.prodMk measurable_id)

theorem measurable_saRootH (A : Finset ι) (τ : RankedTree ι) :
    Measurable (saRootH lam mu psi rho A τ) := by
  unfold saRootH
  refine Measurable.indicator (Finset.measurable_prod _ fun j _ => ?_) (measurableSet_posIncr _)
  split_ifs
  · exact measurable_const
  · exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_bdsG.comp
      ((measurable_pi_apply j).comp measurable_lowerHeights)))

theorem measurable_saRootDens_joint (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) :
    Measurable fun p : ℝ × (Fin (Fintype.card ι - 2) → ℝ) =>
      saRootDens lam mu psi rho rem s A τ p.1 p.2 :=
  ((measurable_const.mul (measurable_saRootH A τ)).indicator
    (measurableSet_validHeights _ τ)).comp measurable_rootHeights

theorem measurable_saRootDens (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) (R : ℝ) :
    Measurable (saRootDens lam mu psi rho rem s A τ R) :=
  (measurable_saRootDens_joint s A τ).comp (measurable_const.prodMk measurable_id)

open Classical in
/-- The mass of a set of sampled-ancestor trees, ancestor set by ancestor set and ranked tree by
ranked tree. -/
theorem saRootMeasure_apply [Nonempty ι] (s : ι → ℝ) (R : ℝ) {S : Set (SATree ι)}
    (hS : MeasurableSet S) :
    saRootMeasure lam mu psi rho rem s R S = ∑ A : Finset ι, ∑ τ : RankedTrees ι,
      if FitsAncestorsRoot τ.1 A then
        ∫⁻ y, {y | saTreeOfRoot s A τ.1 R y ∈ S}.indicator
          (saRootDens lam mu psi rho rem s A τ.1 R) y ∂saRootHeightMeasure s A τ.1
      else 0 := by
  rw [saRootMeasure, Measure.sum_apply _ hS, tsum_fintype]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Measure.sum_apply _ hS, tsum_fintype]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs
  · have hm := measurable_saTreeOfRoot s A τ.1 R
    rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), ← lintegral_indicator (hm hS)]
    rfl
  · simp

/-! ### Finite and positive mass -/

theorem saRootCoord_Icc_lt_top (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι)
    (j : Fin (Fintype.card ι - 2)) (a b : ℝ) : saRootCoord s A τ j (Icc a b) < ∞ :=
  saCoord_Icc_lt_top _ _ _ _ _ _

/-- **The total mass is finite.** -/
theorem saRootMeasure_lt_top [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (hl : 0 < lam)
    (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) (s : ι → ℝ) (R : ℝ) :
    saRootMeasure lam mu psi rho rem s R univ < ∞ := by
  set m := Fintype.card ι - 2
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max R 0)).exists_bound_of_continuousOn
    ((continuous_bdsG_on hc1 hc2).mono fun x hx => hx.1)
  set box := Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) (max R 0)
  rw [saRootMeasure_apply s R MeasurableSet.univ]
  refine ENNReal.sum_lt_top.2 fun A _ => ENNReal.sum_lt_top.2 fun τ _ => ?_
  split_ifs
  · set K : ℝ≥0∞ := saTaxa lam mu psi rho rem s A * (1 + ENNReal.ofReal (lam * M)) ^ m
    have hbound : ∀ y, {y | saTreeOfRoot s A τ.1 R y ∈ univ}.indicator
        (saRootDens lam mu psi rho rem s A τ.1 R) y ≤ box.indicator (fun _ => K) y := by
      intro y
      simp only [mem_univ, ofPred_true, indicator_univ]
      unfold saRootDens
      by_cases hv : rootHeights R y ∈ validHeights (saTimes s A) τ.1
      · rw [indicator_of_mem hv]
        unfold saRootH
        by_cases hx : rootHeights R y ∈ posIncr (Fintype.card ι - 1)
        · obtain ⟨hR, hP, hyR⟩ := (rootHeights_mem_posIncr_iff hn).1 hx
          have hyb : y ∈ box := fun j _ => ⟨(hP.2 j).le, (hyR j).le.trans (le_max_left _ _)⟩
          rw [indicator_of_mem hx, indicator_of_mem hyb, lowerHeights_rootHeights]
          refine mul_le_mul' le_rfl ?_
          calc (∏ j : Fin m, if j.val ∈ A.image (parentRank τ.1) then 1
                  else ENNReal.ofReal (lam * bdsG lam mu psi rho (y j)))
              ≤ ∏ _j : Fin m, (1 + ENNReal.ofReal (lam * M)) := by
                refine Finset.prod_le_prod fun j _ => ?_
                split_ifs
                · exact le_self_add
                · refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                    ((le_abs_self _).trans (by simpa using hM (y j) (hyb j (mem_univ j))))
                      hl.le)).trans le_add_self
            _ = _ := by simp
        · rw [indicator_of_notMem hx, mul_zero]; exact bot_le
      · rw [indicator_of_notMem hv]; exact bot_le
    calc ∫⁻ y, {y | saTreeOfRoot s A τ.1 R y ∈ univ}.indicator
            (saRootDens lam mu psi rho rem s A τ.1 R) y ∂saRootHeightMeasure s A τ.1
        ≤ ∫⁻ y, box.indicator (fun _ => K) y ∂saRootHeightMeasure s A τ.1 := lintegral_mono hbound
      _ < ∞ := by
        rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
          saRootHeightMeasure, Measure.pi_pi]
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.prod_lt_top fun i _ => ?_)
          (ENNReal.pow_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)))
          (ENNReal.prod_lt_top fun j _ => saRootCoord_Icc_lt_top _ _ _ _ _ _)
        split_ifs <;> exact ENNReal.ofReal_lt_top
  · simp

/-- The density with no ancestors is the constant of the tips times a density that does not
depend on the tips. -/
theorem saRootDens_empty (s : ι → ℝ) (τ : RankedTree ι) (R : ℝ) (y) :
    saRootDens lam mu psi rho rem s ∅ τ R y
      = (∏ i, ENNReal.ofReal (saTip lam mu psi rho rem (s i))) *
        (validHeights s τ).indicator (saRootH lam mu psi rho ∅ τ) (rootHeights R y) := by
  unfold saRootDens
  rw [saTimes_empty, saTaxa_empty]
  by_cases hv : rootHeights R y ∈ validHeights s τ
  · rw [indicator_of_mem hv, indicator_of_mem hv]
  · rw [indicator_of_notMem hv, indicator_of_notMem hv, mul_zero]

theorem bdsRootDens_eq (s : ι → ℝ) (τ : RankedTree ι) (R : ℝ) (y) :
    bdsRootDens lam mu psi rho s τ R y
      = (∏ i, ENNReal.ofReal (bdsTip lam mu psi rho (s i))) *
        (validHeights s τ).indicator (saRootH lam mu psi rho ∅ τ) (rootHeights R y) := by
  unfold bdsRootDens bdsRootH saRootH
  by_cases hv : rootHeights R y ∈ validHeights s τ
  · rw [indicator_of_mem hv, indicator_of_mem hv]
    by_cases hx : rootHeights R y ∈ posIncr (Fintype.card ι - 1)
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      simp
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  · rw [indicator_of_notMem hv, indicator_of_notMem hv, mul_zero]

/-- **The total mass is positive** when the root is above every tip, the sampling times are
nonnegative, every tip has a positive factor, and `ψ > 0`. -/
theorem saRootMeasure_univ_ne_zero [Nonempty ι] (hl : 0 < lam)
    (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) (hp : 0 < psi) {s : ι → ℝ}
    (hs0 : ∀ i, 0 ≤ s i) {R : ℝ} (hsR : ∀ i, s i < R)
    (htip : ∀ i, 0 < saTip lam mu psi rho rem (s i)) :
    saRootMeasure lam mu psi rho rem s R univ ≠ 0 := by
  classical
  have hb := bdsRootMeasure_univ_ne_zero hl hc1 hc2 hs0 hsR fun i => bdsTip_pos hc1 hc2 (hs0 i)
    (fun h => by have := htip i; rw [h, saTip_zero] at this; linarith) fun _ => hp
  set Q := ∑ τ : RankedTrees ι, ∫⁻ y,
    (validHeights s τ.1).indicator (saRootH lam mu psi rho ∅ τ.1) (rootHeights R y)
  have hQ : Q ≠ 0 := by
    rw [bdsRootMeasure_apply s R MeasurableSet.univ] at hb
    simp only [mem_univ, ofPred_true, indicator_univ] at hb
    simp_rw [bdsRootDens_eq] at hb
    have hm : ∀ τ : RankedTrees ι, Measurable fun y =>
        (validHeights s τ.1).indicator (saRootH lam mu psi rho ∅ τ.1) (rootHeights R y) :=
      fun τ => ((measurable_saRootH ∅ τ.1).indicator (measurableSet_validHeights s τ.1)).comp
        (measurable_rootHeights.comp (measurable_const.prodMk measurable_id))
    simp_rw [lintegral_const_mul _ (hm _), ← Finset.mul_sum] at hb
    exact right_ne_zero_of_mul hb
  have h0 : (∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 (∅ : Finset ι) then
      ∫⁻ y, {y | saTreeOfRoot s ∅ τ.1 R y ∈ univ}.indicator
        (saRootDens lam mu psi rho rem s ∅ τ.1 R) y ∂saRootHeightMeasure s ∅ τ.1 else 0) ≠ 0 := by
    have hm : ∀ τ : RankedTrees ι, Measurable fun y =>
        (validHeights s τ.1).indicator (saRootH lam mu psi rho ∅ τ.1) (rootHeights R y) :=
      fun τ => ((measurable_saRootH ∅ τ.1).indicator (measurableSet_validHeights s τ.1)).comp
        (measurable_rootHeights.comp (measurable_const.prodMk measurable_id))
    simp only [fitsAncestorsRoot_empty, ↓reduceIte, mem_univ, ofPred_true, indicator_univ,
      saRootHeightMeasure_empty, saRootDens_empty]
    simp_rw [lintegral_const_mul _ (hm _), ← Finset.mul_sum]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => (ENNReal.ofReal_pos.2 (htip i)).ne') hQ
  rw [saRootMeasure_apply s R MeasurableSet.univ]
  exact fun hz => h0 (le_antisymm ((Finset.single_le_sum (f := fun A : Finset ι =>
    ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
      ∫⁻ y, {y | saTreeOfRoot s A τ.1 R y ∈ univ}.indicator
        (saRootDens lam mu psi rho rem s A τ.1 R) y ∂saRootHeightMeasure s A τ.1 else 0)
      (fun _ _ => bot_le) (Finset.mem_univ ∅)).trans hz.le) bot_le)

/-- **The fossilized birth-death prior conditioned on the root age is a probability measure**, for
two or more taxa sampled at nonnegative heights below the root, each with a positive factor, and
`ψ > 0`. -/
theorem isProbabilityMeasure_saRootPrior [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (hl : 0 < lam)
    (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) (hp : 0 < psi) {s : ι → ℝ}
    (hs0 : ∀ i, 0 ≤ s i) {R : ℝ} (hsR : ∀ i, s i < R)
    (htip : ∀ i, 0 < saTip lam mu psi rho rem (s i)) :
    IsProbabilityMeasure (saRootPrior lam mu psi rho rem s R) :=
  ⟨by rw [saRootPrior, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (saRootMeasure_univ_ne_zero hl hc1 hc2 hp hs0 hsR htip)
      (saRootMeasure_lt_top hn hl hc1 hc2 s R).ne]⟩

/-! ### The check `r = 1` -/

/-- **With `r = 1`, the measure conditioned on the root age is Stadler's with removal**, on the
trees with no sampled ancestor. -/
theorem saRootMeasure_one [Nonempty ι] (s : ι → ℝ) (R : ℝ) :
    saRootMeasure lam mu psi rho 1 s R = (bdsRootMeasure lam mu psi rho s R).map (Prod.mk ∅) := by
  classical
  ext S hS
  rw [saRootMeasure_apply s R hS, Measure.map_apply measurable_prodMk_left hS,
    bdsRootMeasure_apply s R (measurable_prodMk_left hS), Finset.sum_eq_single (∅ : Finset ι)]
  · refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [fitsAncestorsRoot_empty, ↓reduceIte, saRootHeightMeasure_empty]
    congr 1
    funext y
    simp only [saTreeOfRoot, saTimes_empty, Set.mem_preimage]
    congr 1
    funext y
    rw [saRootDens_empty, bdsRootDens_eq, saTip_one]
  · intro A _ hA
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hA
    refine Finset.sum_eq_zero fun τ _ => ?_
    have h0 : saRootDens lam mu psi rho 1 s A τ.1 R = 0 := by
      funext y
      have ht : saTaxa lam mu psi rho 1 s A = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
      simp [saRootDens, ht]
    simp [h0]
  · simp

/-- **With `r = 1`, the fossilized birth-death prior conditioned on the root age is
`bdsRootPrior`**, carried to the sampled-ancestor trees with no sampled ancestor. -/
theorem saRootPrior_one [Nonempty ι] (s : ι → ℝ) (R : ℝ) :
    saRootPrior lam mu psi rho 1 s R = (bdsRootPrior lam mu psi rho s R).map (Prod.mk ∅) := by
  unfold saRootPrior bdsRootPrior
  rw [saRootMeasure_one, Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    Set.preimage_univ, Measure.map_smul]
  exact measurable_prodMk_left.aemeasurable

/-! ### A kernel in the parameters -/

section Kernel

variable {Φ : Type*} [MeasurableSpace Φ] {lamF muF psiF rhoF remF RF : Φ → ℝ}

theorem measurable_bdsP0_comp {α : Type*} [MeasurableSpace α] {L M P Q f : α → ℝ}
    (hL : Measurable L) (hM : Measurable M) (hP : Measurable P) (hQ : Measurable Q)
    (hf : Measurable f) : Measurable fun a => bdsP0 (L a) (M a) (P a) (Q a) (f a) := by
  unfold bdsP0 bdsB' bdsB bdsC2 bdsC1
  fun_prop

theorem measurable_saTip_param (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (y : ℝ) :
    Measurable fun φ => ENNReal.ofReal (saTip (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) y) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold saTip
  by_cases h : y = 0
  · simp only [h, ↓reduceIte]; exact measurable_const.mul hr
  · simp only [h, ↓reduceIte]
    exact (hp.mul (hrem.add ((measurable_const.sub hrem).mul
      (measurable_bdsP0_comp hl hm hp hr measurable_const)))).div
      (measurable_bdsG_comp hl hm hp hr measurable_const)

theorem measurable_saTaxa_param (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (s : ι → ℝ)
    (A : Finset ι) :
    Measurable fun φ => saTaxa (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) s A := by
  unfold saTaxa
  refine Finset.measurable_prod _ fun i _ => ?_
  split_ifs
  · exact ENNReal.measurable_ofReal.comp ((hp.mul (measurable_const.sub hrem)).div_const 2)
  · exact measurable_saTip_param hl hm hp hr hrem (s i)

theorem measurable_saRootDens_param (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF)
    (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) :
    Measurable fun q : Φ × (Fin (Fintype.card ι - 2) → ℝ) =>
      saRootDens (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) (remF q.1) s A τ (RF q.1) q.2 := by
  have hx : Measurable fun q : Φ × (Fin (Fintype.card ι - 2) → ℝ) =>
      rootHeights (RF q.1) q.2 :=
    measurable_rootHeights.comp ((hR.comp measurable_fst).prodMk measurable_snd)
  have hH : Measurable fun q : Φ × (Fin (Fintype.card ι - 2) → ℝ) =>
      saRootH (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) A τ (rootHeights (RF q.1) q.2) := by
    have e : (fun q : Φ × (Fin (Fintype.card ι - 2) → ℝ) =>
        saRootH (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) A τ (rootHeights (RF q.1) q.2))
        = {q : Φ × (Fin (Fintype.card ι - 2) → ℝ) |
            rootHeights (RF q.1) q.2 ∈ posIncr (Fintype.card ι - 1)}.indicator fun q =>
          ∏ j : Fin (Fintype.card ι - 2), if j.val ∈ A.image (parentRank τ) then 1
            else ENNReal.ofReal (lamF q.1 * bdsG (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1)
              (lowerHeights (rootHeights (RF q.1) q.2) j)) := by
      funext q; simp only [saRootH, Set.indicator, Set.mem_ofPred_eq]
    rw [e]
    refine Measurable.indicator (Finset.measurable_prod _ fun j _ => ?_)
      (hx (measurableSet_posIncr _))
    split_ifs
    · exact measurable_const
    · exact ENNReal.measurable_ofReal.comp ((hl.comp measurable_fst).mul (measurable_bdsG_comp
        (hl.comp measurable_fst) (hm.comp measurable_fst) (hp.comp measurable_fst)
        (hr.comp measurable_fst) ((measurable_pi_apply j).comp (measurable_lowerHeights.comp hx))))
  have e : (fun q : Φ × (Fin (Fintype.card ι - 2) → ℝ) =>
      saRootDens (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) (remF q.1) s A τ (RF q.1) q.2)
      = {q : Φ × (Fin (Fintype.card ι - 2) → ℝ) |
          rootHeights (RF q.1) q.2 ∈ validHeights (saTimes s A) τ}.indicator fun q =>
        saTaxa (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) (remF q.1) s A *
          saRootH (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) A τ (rootHeights (RF q.1) q.2) := by
    funext q; simp only [saRootDens, Set.indicator, Set.mem_ofPred_eq]
  rw [e]
  exact (((measurable_saTaxa_param hl hm hp hr hrem s A).comp measurable_fst).mul hH).indicator
    (hx (measurableSet_validHeights _ τ))

theorem measurable_saRootMeasure_apply [Nonempty ι] (hl : Measurable lamF)
    (hm : Measurable muF) (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF)
    (hR : Measurable RF) (s : ι → ℝ) {S : Set (SATree ι)} (hS : MeasurableSet S) :
    Measurable fun φ =>
      saRootMeasure (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) s (RF φ) S := by
  classical
  simp_rw [saRootMeasure_apply s _ hS]
  refine Finset.measurable_sum _ fun A _ => Finset.measurable_sum _ fun τ _ => ?_
  split_ifs
  · have hset : MeasurableSet {q : Φ × (Fin (Fintype.card ι - 2) → ℝ) |
        saTreeOfRoot s A τ.1 (RF q.1) q.2 ∈ S} :=
      ((measurable_saTreeOfRoot_joint s A τ.1).comp
        ((hR.comp measurable_fst).prodMk measurable_snd)) hS
    exact ((measurable_saRootDens_param hl hm hp hr hrem hR s A τ.1).indicator
      hset).lintegral_prod_right'
  · exact measurable_const

/-- **The fossilized birth-death prior conditioned on the root age, as a kernel in its
parameters** `φ ↦ (λ, μ, ψ, ρ, r, R)`, for the sampling times `s`. -/
noncomputable def saRootKernel [Nonempty ι] (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF)
    (s : ι → ℝ) : Kernel Φ (SATree ι) where
  toFun φ := saRootPrior (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) s (RF φ)
  measurable' := Measure.measurable_of_measurable_coe _ fun S hS => by
    simp only [saRootPrior, smul_apply, smul_eq_mul]
    exact (measurable_saRootMeasure_apply hl hm hp hr hrem hR s MeasurableSet.univ).inv.mul
      (measurable_saRootMeasure_apply hl hm hp hr hrem hR s hS)

theorem saRootKernel_apply [Nonempty ι] (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF)
    (s : ι → ℝ) (φ : Φ) :
    saRootKernel (ι := ι) hl hm hp hr hrem hR s φ
      = saRootPrior (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) s (RF φ) := rfl

theorem isMarkovKernel_saRootKernel [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (hl : Measurable lamF) (hm : Measurable muF) (hp : Measurable psiF) (hr : Measurable rhoF)
    (hrem : Measurable remF) (hR : Measurable RF) {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i)
    (hl0 : ∀ φ, 0 < lamF φ) (hp0 : ∀ φ, 0 < psiF φ) (hc1 : ∀ φ, 0 < bdsC1 (lamF φ) (muF φ) (psiF φ))
    (hc2 : ∀ φ, -1 < bdsC2 (lamF φ) (muF φ) (psiF φ) (rhoF φ)) (hsR : ∀ φ i, s i < RF φ)
    (htip : ∀ φ i, 0 < saTip (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (s i)) :
    IsMarkovKernel (saRootKernel (ι := ι) hl hm hp hr hrem hR s) :=
  ⟨fun φ => isProbabilityMeasure_saRootPrior hn (hl0 φ) (hc1 φ) (hc2 φ) (hp0 φ) hs0 (hsR φ)
    (htip φ)⟩

end Kernel

end PhyloLean
