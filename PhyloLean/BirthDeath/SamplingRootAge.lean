import PhyloLean.BirthDeath.RootAge
import PhyloLean.BirthDeath.SamplingPositive
import PhyloLean.BirthDeath.SamplingKernel

/-!
# The birth-death-sampling prior with removal, conditioned on the root age

The birth-death-sampling model of `BirthDeath/Sampling` with the tips sampled at the heights `s`,
conditioned on the age `R` of the root rather than on the time of origin. It is Stadler's model with
removal: a sampled lineage is removed, so every sample is a tip. PhyloSpec has no component for it.
PhyloSpec's `FossilizedBirthDeath` samples without removal (sampled ancestors), and its law differs
even on trees without sampled ancestors (a fossil tip has the factor `ψ p₀(s)` rather than `ψ`).
Sampling without removal is `saRootPrior` at `r = 0`, on sampled-ancestor trees
(`BirthDeath/SampledAncestorsRootAge`). In Stadler's density
`g T · ∏_j λ g (x j) · ∏_i tip (s i)` the factor of the origin and of the root, `g T · λ g R`,
depends only on `T` and `R`, so given `R` (and the sampling times) the law of the tree is the
normalisation of

  `∏_i tip (s i) · ∏_{j below the root} λ g (x j)`

on the trees with the root at `R` and valid heights for the sampling times. This is
`bdsRootMeasure s R` and its normalisation `bdsRootPrior s R`.

Every positive increasing vector of heights above every sampling time is valid
(`posIncr_subset_validHeights` with `mem_validHeights_of_zero`), so the total mass is positive as
soon as the root is above every tip, for every `R`.

| Object | Meaning |
|---|---|
| `bdsRootH s x` | the factor of the tips and the nodes below the root, at heights `x` in order of rank |
| `bdsRootMeasure s R` | the trees with the root at `R`, valid heights for `s`, and density `bdsRootH s` |
| `bdsRootPrior s R` | **its normalisation: the prior conditioned on the root age `R` and the sampling times** |
| `bdsRootFactor T R` | the factor `g T · λ g R` of the origin and the root, for `R < T` |

| Theorem | Statement |
|---|---|
| `bdsRootMeasure_lt_top`, `bdsRootMeasure_univ_ne_zero` | the total mass is finite, and positive when the root is above every tip |
| `isProbabilityMeasure_bdsRootPrior` | **so the prior conditioned on the root age is a probability measure** |
| `ae_bdsRootPrior` | almost surely its root is at `R` |
| `bdsMeasure_eq_lintegral` | **Stadler's measure with origin `T` is the root height, with density `bdsRootFactor T R` times the mass of `bdsRootMeasure s R`, followed by `bdsRootPrior s R`** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (lam mu psi rho : ℝ)

/-- The factor of the tips and of the nodes below the root, at positive increasing heights `x` in
order of rank: `∏_i tip (s i) · ∏_{j below the root} λ g (x j)`. -/
noncomputable def bdsRootH (s : ι → ℝ) (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  (posIncr (Fintype.card ι - 1)).indicator (fun x =>
    (∏ i, ENNReal.ofReal (bdsTip lam mu psi rho (s i))) *
      ∏ j, ENNReal.ofReal (lam * bdsG lam mu psi rho (lowerHeights x j))) x

/-- The density of the heights below the root at `R`, for the ranked tree `r`. -/
noncomputable def bdsRootDens (s : ι → ℝ) (r : RankedTree ι) (R : ℝ)
    (y : Fin (Fintype.card ι - 2) → ℝ) : ℝ≥0∞ :=
  (validHeights s r).indicator (bdsRootH lam mu psi rho s) (rootHeights R y)

/-- The trees with the root at `R` and valid heights for the sampling times `s`, with the density
`bdsRootH s`. -/
noncomputable def bdsRootMeasure [Nonempty ι] (s : ι → ℝ) (R : ℝ) : Measure (TimeTree ι) :=
  Measure.sum fun r : RankedTrees ι =>
    ((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).withDensity
      (bdsRootDens lam mu psi rho s r.1 R)).map fun y => treeOfHeights s r.1 (rootHeights R y)

/-- **The birth-death-sampling prior conditioned on the root age `R`** and the sampling times
`s`: the normalisation of `bdsRootMeasure s R`. -/
noncomputable def bdsRootPrior [Nonempty ι] (s : ι → ℝ) (R : ℝ) : Measure (TimeTree ι) :=
  (bdsRootMeasure lam mu psi rho s R univ)⁻¹ • bdsRootMeasure lam mu psi rho s R

/-- The factor of the origin at `T` and of the root at `R`, `g T · λ g R`, for `0 < R < T`. -/
noncomputable def bdsRootFactor (T R : ℝ) : ℝ≥0∞ :=
  (Ioo 0 T).indicator (fun R => ENNReal.ofReal (bdsG lam mu psi rho T) *
    ENNReal.ofReal (lam * bdsG lam mu psi rho R)) R

variable {lam mu psi rho}

theorem measurable_bdsRootH (s : ι → ℝ) : Measurable (bdsRootH (ι := ι) lam mu psi rho s) :=
  (measurable_const.mul (Finset.measurable_prod _ fun j _ => ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_bdsG.comp ((measurable_pi_apply j).comp
      measurable_lowerHeights))))).indicator (measurableSet_posIncr _)

theorem measurable_treeOfRootHeightsS [Nonempty ι] (s : ι → ℝ) (r : RankedTree ι) :
    Measurable fun p : ℝ × (Fin (Fintype.card ι - 2) → ℝ) =>
      treeOfHeights s r (rootHeights p.1 p.2) :=
  (measurable_treeOfHeights s r).comp measurable_rootHeights

theorem measurable_bdsRootDens_joint (s : ι → ℝ) (r : RankedTree ι) :
    Measurable fun p : ℝ × (Fin (Fintype.card ι - 2) → ℝ) =>
      bdsRootDens lam mu psi rho s r p.1 p.2 :=
  ((measurable_bdsRootH s).indicator (measurableSet_validHeights s r)).comp measurable_rootHeights

theorem measurable_bdsRootDens (s : ι → ℝ) (r : RankedTree ι) (R : ℝ) :
    Measurable (bdsRootDens lam mu psi rho s r R) :=
  (measurable_bdsRootDens_joint s r).comp (measurable_const.prodMk measurable_id)

/-- The mass of a set of trees, ranked tree by ranked tree. -/
theorem bdsRootMeasure_apply [Nonempty ι] (s : ι → ℝ) (R : ℝ) {S : Set (TimeTree ι)}
    (hS : MeasurableSet S) :
    bdsRootMeasure lam mu psi rho s R S = ∑ r : RankedTrees ι, ∫⁻ y,
      {y | treeOfHeights s r.1 (rootHeights R y) ∈ S}.indicator
        (bdsRootDens lam mu psi rho s r.1 R) y := by
  have hm : ∀ r : RankedTrees ι, Measurable fun y => treeOfHeights s r.1 (rootHeights R y) :=
    fun r => (measurable_treeOfRootHeightsS s r.1).comp (measurable_const.prodMk measurable_id)
  rw [bdsRootMeasure, Measure.sum_apply _ hS, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Measure.map_apply (hm r) hS, withDensity_apply _ (hm r hS), ← lintegral_indicator (hm r hS)]
  rfl

/-! ### Finite and positive mass -/

/-- **The total mass is finite.** -/
theorem bdsRootMeasure_lt_top [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (hl : 0 < lam)
    (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) (s : ι → ℝ) (R : ℝ) :
    bdsRootMeasure lam mu psi rho s R univ < ∞ := by
  set m := Fintype.card ι - 2
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max R 0)).exists_bound_of_continuousOn
    ((continuous_bdsG_on hc1 hc2).mono fun x hx => hx.1)
  set K : ℝ≥0∞ := (∏ i, ENNReal.ofReal (bdsTip lam mu psi rho (s i))) * ENNReal.ofReal (lam * M) ^ m
  set box := Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) (max R 0)
  have hbound : ∀ (r : RankedTrees ι) y, bdsRootDens lam mu psi rho s r.1 R y
      ≤ box.indicator (fun _ => K) y := by
    intro r y
    unfold bdsRootDens
    by_cases hv : rootHeights R y ∈ validHeights s r.1
    · rw [indicator_of_mem hv]
      unfold bdsRootH
      by_cases hx : rootHeights R y ∈ posIncr (Fintype.card ι - 1)
      · obtain ⟨hR, hP, hyR⟩ := (rootHeights_mem_posIncr_iff hn).1 hx
        have hyb : y ∈ box := fun j _ => ⟨(hP.2 j).le, (hyR j).le.trans (le_max_left _ _)⟩
        rw [indicator_of_mem hx, indicator_of_mem hyb, lowerHeights_rootHeights]
        refine mul_le_mul' le_rfl ?_
        calc ∏ j, ENNReal.ofReal (lam * bdsG lam mu psi rho (y j))
            ≤ ∏ _j : Fin m, ENNReal.ofReal (lam * M) :=
              Finset.prod_le_prod fun j _ => ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
                  (by simpa using hM (y j) (hyb j (mem_univ j)))) hl.le)
          _ = _ := by simp
      · rw [indicator_of_notMem hx]; exact bot_le
    · rw [indicator_of_notMem hv]; exact bot_le
  rw [bdsRootMeasure_apply s R MeasurableSet.univ]
  refine ENNReal.sum_lt_top.2 fun r _ => ?_
  simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ]
  calc ∫⁻ y, bdsRootDens lam mu psi rho s r.1 R y ≤ ∫⁻ y, box.indicator (fun _ => K) y :=
        lintegral_mono (hbound r)
    _ < ∞ := by
      rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
        volume_pi_pi]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) (ENNReal.prod_lt_top fun _ _ => by simp)

/-- **The total mass is positive** when the root is above every tip, the sampling times are
nonnegative and every tip has a positive factor. -/
theorem bdsRootMeasure_univ_ne_zero [Nonempty ι] (hl : 0 < lam)
    (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {s : ι → ℝ}
    (hs0 : ∀ i, 0 ≤ s i) {R : ℝ} (hsR : ∀ i, s i < R)
    (htip : ∀ i, 0 < bdsTip lam mu psi rho (s i)) :
    bdsRootMeasure lam mu psi rho s R univ ≠ 0 := by
  classical
  set m := Fintype.card ι - 2
  obtain ⟨r0⟩ := (nonempty_rankedTrees : Nonempty (RankedTrees ι))
  set c := Finset.univ.sup' Finset.univ_nonempty s
  have hcs : ∀ i, s i ≤ c := fun i => Finset.le_sup' s (Finset.mem_univ i)
  have hc0 : 0 ≤ c := (hs0 (Classical.arbitrary ι)).trans (hcs _)
  have hcR : c < R := (Finset.sup'_lt_iff _).2 fun i _ => hsR i
  have hR : 0 < R := hc0.trans_lt hcR
  -- an open set of increasing heights above every tip and below `R`
  set U := {y : Fin m → ℝ | (∀ i j, i < j → y i < y j) ∧ ∀ j, c < y j ∧ y j < R}
  have hUo : IsOpen U := by
    have e : U = (⋂ i, ⋂ j, {y : Fin m → ℝ | i < j → y i < y j}) ∩
        ⋂ j, ({y : Fin m → ℝ | c < y j} ∩ {y | y j < R}) := by
      ext y; simp [U, Set.mem_iInter]
    rw [e]
    refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_).inter
      (isOpen_iInter_of_finite fun j =>
        (isOpen_lt continuous_const (continuous_apply j)).inter
          (isOpen_lt (continuous_apply j) continuous_const))
    by_cases h : i < j
    · simpa [h] using isOpen_lt (continuous_apply i) (continuous_apply j)
    · simp [h]
  have hUne : U.Nonempty := by
    refine ⟨fun j => c + ((j : ℝ) + 1) * ((R - c) / (m + 1)), ?_, fun j => ⟨?_, ?_⟩⟩
    · intro i j hij
      have : (i : ℝ) < j := by exact_mod_cast hij
      have : 0 < (R - c) / (m + 1) := div_pos (by linarith) (by positivity)
      simp only; nlinarith
    · have : 0 < (R - c) / (m + 1) := div_pos (by linarith) (by positivity)
      simp only; nlinarith
    · have hj : (j : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
      have hk : (0 : ℝ) < m + 1 := by positivity
      have : ((j : ℝ) + 1) * ((R - c) / (m + 1)) < R - c := by
        rw [mul_div_assoc', div_lt_iff₀ hk]; nlinarith
      simp only; linarith
  have hUpos : 0 < volume U := hUo.measure_pos volume hUne
  -- on it the heights with `R` on top are valid and the density is positive
  have hpos : ∀ y ∈ U, bdsRootDens lam mu psi rho s r0.1 R y ≠ 0 := by
    intro y hy
    have hP : y ∈ posIncr m := ⟨fun i j hij => hy.1 i j hij, fun j => hc0.trans_lt (hy.2 j).1⟩
    have hx := rootHeights_mem_posIncr hR hP fun j => (hy.2 j).2
    have habove : ∀ i j, s i < rootHeights R y j := by
      intro i j
      unfold rootHeights
      split_ifs
      · exact (hcs i).trans_lt (hy.2 _).1
      · exact hsR i
    have hv := mem_validHeights_of_zero (posIncr_subset_validHeights r0 hx) habove
    unfold bdsRootDens bdsRootH
    rw [indicator_of_mem hv, indicator_of_mem hx, lowerHeights_rootHeights]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ =>
      (ENNReal.ofReal_pos.2 (htip i)).ne') (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    exact (ENNReal.ofReal_pos.2 (mul_pos hl (bdsG_pos hc1 hc2 (hP.2 j).le))).ne'
  have hint : ∫⁻ y in U, bdsRootDens lam mu psi rho s r0.1 R y ≠ 0 := by
    intro h0
    have := (setLIntegral_eq_zero_iff hUo.measurableSet (measurable_bdsRootDens s r0.1 R)).1 h0
    have hnull : volume U = 0 := by
      rw [ae_iff] at this
      refine measure_mono_null (fun y hy => ?_) this
      simp only [Set.mem_ofPred_eq, not_imp]
      exact ⟨hy, hpos y hy⟩
    exact hUpos.ne' hnull
  rw [bdsRootMeasure_apply s R MeasurableSet.univ]
  simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ]
  refine fun hz => hint (le_antisymm ?_ bot_le)
  rw [← hz]
  calc ∫⁻ y in U, bdsRootDens lam mu psi rho s r0.1 R y
      ≤ ∫⁻ y, bdsRootDens lam mu psi rho s r0.1 R y := setLIntegral_le_lintegral _ _
    _ ≤ _ := Finset.single_le_sum (f := fun r : RankedTrees ι =>
        ∫⁻ y, bdsRootDens lam mu psi rho s r.1 R y) (fun _ _ => bot_le) (Finset.mem_univ r0)

/-- **The birth-death-sampling prior conditioned on the root age is a probability measure**, for
two or more tips sampled at nonnegative heights below the root, each with a positive factor. -/
theorem isProbabilityMeasure_bdsRootPrior [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (hl : 0 < lam)
    (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {s : ι → ℝ}
    (hs0 : ∀ i, 0 ≤ s i) {R : ℝ} (hsR : ∀ i, s i < R)
    (htip : ∀ i, 0 < bdsTip lam mu psi rho (s i)) :
    IsProbabilityMeasure (bdsRootPrior lam mu psi rho s R) :=
  ⟨by rw [bdsRootPrior, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (bdsRootMeasure_univ_ne_zero hl hc1 hc2 hs0 hsR htip)
      (bdsRootMeasure_lt_top hn hl hc1 hc2 s R).ne]⟩

/-- **Almost surely the root is at `R`**: the tree has a ranked tree and heights in order of rank
with the top at `R`. -/
theorem ae_bdsRootMeasure [Nonempty ι] (s : ι → ℝ) (R : ℝ) :
    ∀ᵐ t ∂bdsRootMeasure lam mu psi rho s R, t ∈ ⋃ r : RankedTrees ι, rankedEvent r.1 (topAt R) := by
  have hS : MeasurableSet (⋃ r : RankedTrees ι, rankedEvent r.1 (topAt (ι := ι) R)) :=
    MeasurableSet.iUnion fun r => measurableSet_rankedEvent r.1 (measurableSet_topAt R)
  rw [bdsRootMeasure, Measure.ae_sum_iff]
  intro r
  have hm : Measurable fun y => treeOfHeights s r.1 (rootHeights R y) :=
    (measurable_treeOfRootHeightsS s r.1).comp (measurable_const.prodMk measurable_id)
  refine (ae_map_iff hm.aemeasurable hS).2 ?_
  rw [ae_withDensity_iff (measurable_bdsRootDens s r.1 R)]
  refine Filter.Eventually.of_forall fun y hy => ?_
  have hv : rootHeights R y ∈ validHeights s r.1 := by
    by_contra h; exact hy (indicator_of_notMem h _)
  obtain ⟨hd, h1, h2, e⟩ := exists_treeOfHeights hv
  exact Set.mem_iUnion.2 ⟨r, hd, h1, h2, e.symm ▸ rootHeights_mem_topAt R y⟩

theorem ae_bdsRootPrior [Nonempty ι] (s : ι → ℝ) (R : ℝ) :
    ∀ᵐ t ∂bdsRootPrior lam mu psi rho s R, t ∈ ⋃ r : RankedTrees ι, rankedEvent r.1 (topAt R) :=
  Measure.ae_smul_measure (ae_bdsRootMeasure s R) _

/-! ### Given its root height, Stadler's measure is the root-age prior -/

theorem measurable_bdsRootFactor (T : ℝ) : Measurable (bdsRootFactor lam mu psi rho T) :=
  (measurable_const.mul (ENNReal.measurable_ofReal.comp
    (measurable_const.mul measurable_bdsG))).indicator measurableSet_Ioo

/-- **Stadler's measure with origin `T`, split at the root**: the mass of a set of trees is the
integral over the root height `R` of the factor `g T · λ g R` of the origin and the root times the
mass under `bdsRootMeasure s R`. -/
theorem bdsMeasure_eq_lintegral [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (T : ℝ) (s : ι → ℝ)
    {S : Set (TimeTree ι)} (hS : MeasurableSet S) :
    bdsMeasure lam mu psi rho T s S
      = ∫⁻ R, bdsRootFactor lam mu psi rho T R * bdsRootMeasure lam mu psi rho s R S := by
  classical
  set tip := ∏ i, ENNReal.ofReal (bdsTip lam mu psi rho (s i))
  set Hf := fun x : Fin (Fintype.card ι - 1) → ℝ =>
    tip * bdsHeights lam mu psi rho T (Fintype.card ι - 1) x
  have hHf : Measurable Hf := measurable_const.mul (measurable_bdsHeights _)
  set J := fun (r : RankedTrees ι) (q : ℝ × (Fin (Fintype.card ι - 2) → ℝ)) =>
    (validHeights s r.1 ∩ {x | treeOfHeights s r.1 x ∈ S}).indicator Hf (rootHeights q.1 q.2)
  have hJ : ∀ r, Measurable (J r) := fun r =>
    (hHf.indicator ((measurableSet_validHeights s r.1).inter
      (measurable_treeOfHeights s r.1 hS))).comp measurable_rootHeights
  have point : ∀ (r : RankedTrees ι) (R : ℝ) (y : Fin (Fintype.card ι - 2) → ℝ),
      bdsRootFactor lam mu psi rho T R * {y | treeOfHeights s r.1 (rootHeights R y) ∈ S}.indicator
        (bdsRootDens lam mu psi rho s r.1 R) y = J r (R, y) := by
    intro r R y
    simp only [J, bdsRootDens, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_inter_iff]
    by_cases hS' : treeOfHeights s r.1 (rootHeights R y) ∈ S
    · by_cases hv : rootHeights R y ∈ validHeights s r.1
      · simp only [hS', hv, and_self, ↓reduceIte, Hf, bdsRootH, bdsHeights, Set.indicator_apply,
          Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hx : rootHeights R y ∈ posIncr (Fintype.card ι - 1)
        · obtain ⟨hR, hP, hyR⟩ := (rootHeights_mem_posIncr_iff hn).1 hx
          have ht : Fintype.card ι - 2 < Fintype.card ι - 1 := by omega
          have htop : rootHeights R y ⟨Fintype.card ι - 2, ht⟩ = R := by simp [rootHeights]
          have hlow : ∀ j : Fin (Fintype.card ι - 2),
              rootHeights R y ⟨j, by omega⟩ = y j := fun j => by simp [rootHeights, j.isLt]
          rw [lowerHeights_rootHeights]
          by_cases hRT : R < T
          · have hxT : ∀ j, rootHeights R y j < T := by
              intro j
              unfold rootHeights
              split_ifs
              · exact (hyR _).trans hRT
              · exact hRT
            simp only [hx, hxT, implies_true, and_self, ↓reduceIte, bdsRootFactor,
              indicator_of_mem (show R ∈ Ioo 0 T from ⟨hR, hRT⟩)]
            rw [prod_split_top (by omega : Fintype.card ι - 1 = Fintype.card ι - 2 + 1), htop]
            simp only [hlow]
            ring
          · have hxT : ¬ ∀ j, rootHeights R y j < T := fun h => hRT (htop ▸ h _)
            simp only [hxT, false_and, ↓reduceIte, mul_zero, bdsRootFactor,
              indicator_of_notMem (show R ∉ Ioo 0 T from fun h => hRT h.2), zero_mul]
        · simp [hx]
      · simp [hS', hv]
    · simp [hS']
  -- the right side
  have hR : ∀ R, bdsRootFactor lam mu psi rho T R * bdsRootMeasure lam mu psi rho s R S
      = ∑ r : RankedTrees ι, ∫⁻ y, J r (R, y) := by
    intro R
    rw [bdsRootMeasure_apply s R hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hm : Measurable fun y => {y | treeOfHeights s r.1 (rootHeights R y) ∈ S}.indicator
        (bdsRootDens lam mu psi rho s r.1 R) y :=
      (measurable_bdsRootDens s r.1 R).indicator
        ((measurable_treeOfRootHeightsS s r.1).comp (measurable_const.prodMk measurable_id) hS)
    rw [← lintegral_const_mul _ hm]
    exact lintegral_congr fun y => point r R y
  simp_rw [hR]
  rw [lintegral_finsetSum _ fun r _ => (hJ r).lintegral_prod_right']
  -- the left side
  unfold bdsMeasure bdsDens
  rw [withDensity_rankTreeDens_apply (g := fun _ x => Hf x) (fun _ => hHf) s hS]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← lintegral_indicator ((measurableSet_validHeights s r.1).inter
    (measurable_treeOfHeights s r.1 hS))]
  exact lintegral_split_top (by omega) (hHf.indicator ((measurableSet_validHeights s r.1).inter
    (measurable_treeOfHeights s r.1 hS)))

/-- **Conditioned on its root height `R`, Stadler's measure is the root-age prior**: the root
height has density `g T · λ g R` times the mass of `bdsRootMeasure s R`, and given it the tree has
the law `bdsRootPrior s R`. -/
theorem bdsMeasure_eq_lintegral_prior [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (hl : 0 < lam)
    (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) (T : ℝ) (s : ι → ℝ)
    {S : Set (TimeTree ι)} (hS : MeasurableSet S) :
    bdsMeasure lam mu psi rho T s S
      = ∫⁻ R, bdsRootFactor lam mu psi rho T R * bdsRootMeasure lam mu psi rho s R univ
          * bdsRootPrior lam mu psi rho s R S := by
  rw [bdsMeasure_eq_lintegral hn T s hS]
  refine lintegral_congr fun R => ?_
  rw [mul_assoc, bdsRootPrior, smul_apply, smul_eq_mul]
  congr 1
  by_cases h0 : bdsRootMeasure lam mu psi rho s R univ = 0
  · have : bdsRootMeasure lam mu psi rho s R S = 0 := measure_mono_null (subset_univ _) h0
    rw [this, h0, zero_mul]
  · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (bdsRootMeasure_lt_top hn hl hc1 hc2 s R).ne,
      one_mul]

/-! ### A kernel in the parameters -/

section Kernel

variable {Φ : Type*} [MeasurableSpace Φ] {lamF muF psiF rhoF RF : Φ → ℝ}

theorem measurable_bdsG_comp {α : Type*} [MeasurableSpace α] {L M P Q f : α → ℝ}
    (hL : Measurable L) (hM : Measurable M) (hP : Measurable P) (hQ : Measurable Q)
    (hf : Measurable f) : Measurable fun a => bdsG (L a) (M a) (P a) (Q a) (f a) := by
  unfold bdsG bdsB bdsC2 bdsC1
  fun_prop

theorem measurable_bdsTip_param (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (y : ℝ) :
    Measurable fun φ => ENNReal.ofReal (bdsTip (lamF φ) (muF φ) (psiF φ) (rhoF φ) y) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold bdsTip
  by_cases h : y = 0
  · simp only [h, ↓reduceIte]; exact measurable_const.mul hr
  · simp only [h, ↓reduceIte]
    exact hp.div (measurable_bdsG_comp hl hm hp hr measurable_const)

theorem measurable_bdsRootH_param (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (s : ι → ℝ) :
    Measurable fun q : Φ × (Fin (Fintype.card ι - 1) → ℝ) =>
      bdsRootH (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) s q.2 := by
  have e : (fun q : Φ × (Fin (Fintype.card ι - 1) → ℝ) =>
      bdsRootH (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) s q.2)
      = {q : Φ × (Fin (Fintype.card ι - 1) → ℝ) | q.2 ∈ posIncr _}.indicator fun q =>
        (∏ i, ENNReal.ofReal (bdsTip (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) (s i))) *
          ∏ j, ENNReal.ofReal (lamF q.1 * bdsG (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1)
            (lowerHeights q.2 j)) := by
    funext q; simp only [bdsRootH, Set.indicator, Set.mem_ofPred_eq]
  rw [e]
  refine Measurable.indicator ?_ (measurable_snd (measurableSet_posIncr _))
  refine (Finset.measurable_prod _ fun i _ =>
    (measurable_bdsTip_param hl hm hp hr (s i)).comp measurable_fst).mul
    (Finset.measurable_prod _ fun j _ => ENNReal.measurable_ofReal.comp
      ((hl.comp measurable_fst).mul (measurable_bdsG_comp (hl.comp measurable_fst)
        (hm.comp measurable_fst) (hp.comp measurable_fst) (hr.comp measurable_fst)
        ((measurable_pi_apply j).comp (measurable_lowerHeights.comp measurable_snd)))))

theorem measurable_bdsRootMeasure_apply [Nonempty ι] (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hR : Measurable RF) (s : ι → ℝ)
    {S : Set (TimeTree ι)} (hS : MeasurableSet S) :
    Measurable fun φ => bdsRootMeasure (lamF φ) (muF φ) (psiF φ) (rhoF φ) s (RF φ) S := by
  simp_rw [bdsRootMeasure_apply s _ hS]
  refine Finset.measurable_sum _ fun r _ => ?_
  have hpair : Measurable fun q : Φ × (Fin (Fintype.card ι - 2) → ℝ) => (RF q.1, q.2) :=
    (hR.comp measurable_fst).prodMk measurable_snd
  have hset : MeasurableSet {q : Φ × (Fin (Fintype.card ι - 2) → ℝ) |
      treeOfHeights s r.1 (rootHeights (RF q.1) q.2) ∈ S} :=
    ((measurable_treeOfRootHeightsS s r.1).comp hpair) hS
  have hx : Measurable fun q : Φ × (Fin (Fintype.card ι - 2) → ℝ) =>
      (q.1, rootHeights (RF q.1) q.2) :=
    measurable_fst.prodMk (measurable_rootHeights.comp hpair)
  have hdens : Measurable fun q : Φ × (Fin (Fintype.card ι - 2) → ℝ) =>
      bdsRootDens (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) s r.1 (RF q.1) q.2 := by
    have h1 := ((measurable_bdsRootH_param hl hm hp hr s).indicator
      (measurable_snd (measurableSet_validHeights s r.1))).comp hx
    convert h1 using 1
    funext q
    simp only [bdsRootDens, Function.comp_apply, Set.indicator]
    rfl
  exact (hdens.indicator hset).lintegral_prod_right'

/-- **The birth-death-sampling prior conditioned on the root age, as a kernel in its parameters**
`φ ↦ (λ, μ, ψ, ρ, R)`, for the sampling times `s`. -/
noncomputable def bdsRootKernel [Nonempty ι] (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hR : Measurable RF) (s : ι → ℝ) :
    Kernel Φ (TimeTree ι) where
  toFun φ := bdsRootPrior (lamF φ) (muF φ) (psiF φ) (rhoF φ) s (RF φ)
  measurable' := Measure.measurable_of_measurable_coe _ fun S hS => by
    simp only [bdsRootPrior, smul_apply, smul_eq_mul]
    exact (measurable_bdsRootMeasure_apply hl hm hp hr hR s MeasurableSet.univ).inv.mul
      (measurable_bdsRootMeasure_apply hl hm hp hr hR s hS)

theorem bdsRootKernel_apply [Nonempty ι] (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hR : Measurable RF) (s : ι → ℝ) (φ : Φ) :
    bdsRootKernel (ι := ι) hl hm hp hr hR s φ
      = bdsRootPrior (lamF φ) (muF φ) (psiF φ) (rhoF φ) s (RF φ) := rfl

theorem isMarkovKernel_bdsRootKernel [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (hl : Measurable lamF) (hm : Measurable muF) (hp : Measurable psiF) (hr : Measurable rhoF)
    (hR : Measurable RF) {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i)
    (hl0 : ∀ φ, 0 < lamF φ) (hc1 : ∀ φ, 0 < bdsC1 (lamF φ) (muF φ) (psiF φ))
    (hc2 : ∀ φ, -1 < bdsC2 (lamF φ) (muF φ) (psiF φ) (rhoF φ)) (hsR : ∀ φ i, s i < RF φ)
    (htip : ∀ φ i, 0 < bdsTip (lamF φ) (muF φ) (psiF φ) (rhoF φ) (s i)) :
    IsMarkovKernel (bdsRootKernel (ι := ι) hl hm hp hr hR s) :=
  ⟨fun φ => isProbabilityMeasure_bdsRootPrior hn (hl0 φ) (hc1 φ) (hc2 φ) hs0 (hsR φ) (htip φ)⟩

end Kernel

end PhyloLean
