import PhyloLean.BirthDeath.Forward.FBDTaxaLaw
import PhyloLean.BirthDeath.SAOrigin

/-!
# The density of the fossilized birth-death law on the taxa, the origin integrated out

`fbdTaxaLaw` (`FBDTaxaLaw`) has its density from the forward process as an integral over the
origin `T` of `saMeasure` with origin `T` (`lintegral_fbdTaxaLaw`). Here the origin is integrated
out, so that the density is written against reference measures that depend neither on the origin
nor on the sampling ages.

**Fixed reference measures.** For the ancestors `A` and a ranked tree `τ` carrying them, the box
integral of `saMeasure` is, after the swap of `SwapSA` (`lintegral_saHeightMeasure_swap`), an
integral against `pi (saTipRef A)` on the sampling ages (`δ₀ + Leb` for a tip, a dummy point mass
for an ancestor) and Lebesgue measure on the heights in order of rank, the ancestors' sampling ages
read off their parents' heights (`saSubst`) (`lintegral_box_saMeasure`). The origin then appears
only in the integrand `saIntegrand`, jointly measurable in it (`measurable_saIntegrand_origin`).

**The origin integrated.** In `saIntegrand` the origin `h` enters through the box `d ∈ [0, h]^ι`,
the bound `x_j < h` on the heights, and the factor `g(h)` of the edge above the root. With `M` the
largest age (`maxAge`), `∫_{h > 0} 1{d ≤ h, x < h} g(h) dh = bdsGTail M` (`lintegral_origin`,
`SAOrigin`), so (`lintegral_saIntegrand_origin`)

  `∫_{h > 0} saIntegrand h = taxaIntegrand`,

`saIntegrand` with `g(h) · 1{ages below h}` replaced by `bdsGTail` of the largest age. By Tonelli
(`lintegral_fbdTaxaLaw_tail`):

  `∫ F d fbdTaxaLaw = Zₙ⁻¹ · 2 ^ (n - 1) / n! · ∑_{A, τ carrying A} ∫ ∫ taxaIntegrand (1{extant} F)
      (saSubst τ A d y, y) dy d(pi (saTipRef A))(d)`.

| Object | Meaning |
|---|---|
| `maxAge d x` | the largest of `0`, the sampling ages and the heights |
| `saHeightProd A τ x` | `∏ λ g(x_j)` over the branching vertices |
| `saHeightsTail A τ d x` | `bdsGTail (maxAge d x) · saHeightProd` on positive increasing heights |
| `taxaIntegrand F A τ z` | **the integrand with the origin integrated out** |

| Theorem | Statement |
|---|---|
| `lintegral_box_saMeasure` | the box integral of `saMeasure` against fixed reference measures |
| `measurable_saIntegrand_origin` | `saIntegrand` is jointly measurable in the origin and the coordinates |
| `lintegral_origin` | `∫_{h > 0} 1{d ≤ h, x < h} g(h) dh = bdsGTail (maxAge d x)` |
| `lintegral_saIntegrand_origin` | `∫_{h > 0} saIntegrand h = taxaIntegrand` |
| `lintegral_fbdTaxaLaw_tail` | **the density of the law with the origin integrated out** |
-/

open MeasureTheory Set Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {lam mu psi rho r : ℝ}

/-! ### The largest age -/

/-- The largest of `0`, the sampling ages `d` and the heights `x`. -/
noncomputable def maxAge {k : ℕ} (d : ι → ℝ) (x : Fin k → ℝ) : ℝ :=
  Finset.univ.fold max (Finset.univ.fold max 0 d) x

theorem maxAge_lt_iff {k : ℕ} (d : ι → ℝ) (x : Fin k → ℝ) (h : ℝ) :
    maxAge d x < h ↔ 0 < h ∧ (∀ i, d i < h) ∧ ∀ j, x j < h := by
  simp only [maxAge, Finset.fold_max_lt, Finset.mem_univ, true_implies, and_assoc]

theorem maxAge_le_iff {k : ℕ} (d : ι → ℝ) (x : Fin k → ℝ) (h : ℝ) :
    maxAge d x ≤ h ↔ 0 ≤ h ∧ (∀ i, d i ≤ h) ∧ ∀ j, x j ≤ h := by
  simp only [maxAge, Finset.fold_max_le, Finset.mem_univ, true_implies, and_assoc]

theorem maxAge_nonneg {k : ℕ} (d : ι → ℝ) (x : Fin k → ℝ) : 0 ≤ maxAge d x := by
  simp only [maxAge, Finset.le_fold_max, le_refl, true_or]

theorem measurable_maxAge {k : ℕ} :
    Measurable fun z : (ι → ℝ) × (Fin k → ℝ) => maxAge z.1 z.2 :=
  measurable_fold_max _ (fun j => (measurable_pi_apply j).comp measurable_snd)
    (measurable_fold_max _ (fun i => (measurable_pi_apply i).comp measurable_fst) measurable_const)

/-! ### The origin integrated -/

variable (lam mu psi rho) in
/-- `∏ λ g(x_j)` over the vertices that are not the parent of an ancestor. -/
noncomputable def saHeightProd (A : Finset ι) (τ : RankedTree ι)
    (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  ∏ j : Fin (Fintype.card ι - 1), if j.val ∈ A.image (parentRank τ) then 1
    else ENNReal.ofReal (lam * bdsG lam mu psi rho (x j))

theorem measurable_saHeightProd (A : Finset ι) (τ : RankedTree ι) :
    Measurable (saHeightProd (ι := ι) lam mu psi rho A τ) := by
  unfold saHeightProd
  refine Finset.measurable_prod _ fun j _ => ?_
  split_ifs
  · exact measurable_const
  · refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    exact measurable_bdsG'.comp (measurable_pi_apply j)

variable (lam mu psi rho) in
/-- `bdsGTail (maxAge d x) · saHeightProd` on the positive increasing heights. -/
noncomputable def saHeightsTail (A : Finset ι) (τ : RankedTree ι) (d : ι → ℝ)
    (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  (posIncr _).indicator (fun x => ENNReal.ofReal (bdsGTail lam mu psi rho (maxAge d x)) *
    saHeightProd lam mu psi rho A τ x) x

variable (lam mu psi rho r) in
/-- **The integrand with the origin integrated out**: `saIntegrand` with the box `[0, h]^ι`
replaced by `[0, ∞)^ι` and `g(h) · 1{heights below h}` by `bdsGTail` of the largest age. -/
noncomputable def taxaIntegrand (F : (ι → ℝ) × SATree ι → ℝ≥0∞) (A : Finset ι)
    (τ : RankedTree ι) (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) : ℝ≥0∞ :=
  (univ.pi fun _ : ι => Ici (0 : ℝ)).indicator 1 z.1 *
    ((validHeights (saTimes z.1 A) τ).indicator 1 z.2 *
      (saTaxa lam mu psi rho r z.1 A * saHeightsTail lam mu psi rho A τ z.1 z.2 *
        F (z.1, (A, treeOfHeights (saTimes z.1 A) τ z.2))))

/-- **The origin integrated out**: for sampling ages `d ≥ 0` and heights `x`,
`∫_{h > 0} 1{d ≤ h, x < h} g(h) dh = bdsGTail (maxAge d x)`. -/
theorem lintegral_origin (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho)
    {k : ℕ} (d : ι → ℝ) (x : Fin k → ℝ) :
    ∫⁻ h in Ioi 0, {h : ℝ | (∀ i, d i ≤ h) ∧ ∀ j, x j < h}.indicator
        (fun h => ENNReal.ofReal (bdsG lam mu psi rho h)) h
      = ENNReal.ofReal (bdsGTail lam mu psi rho (maxAge d x)) := by
  set M := maxAge d x
  set S := {h : ℝ | (∀ i, d i ≤ h) ∧ ∀ j, x j < h}
  have hS : MeasurableSet S := by
    have : S = (⋂ i, Ici (d i)) ∩ ⋂ j, Ioi (x j) := by ext h; simp [S]
    rw [this]
    exact (MeasurableSet.iInter fun _ => measurableSet_Ici).inter
      (MeasurableSet.iInter fun _ => measurableSet_Ioi)
  have hg : Measurable fun h => ENNReal.ofReal (bdsG lam mu psi rho h) :=
    ENNReal.measurable_ofReal.comp measurable_bdsG'
  rw [lintegral_indicator hS, Measure.restrict_restrict hS]
  have h1 : Ioi M ⊆ S ∩ Ioi 0 := fun h hh => by
    obtain ⟨h0, hd, hx⟩ := (maxAge_lt_iff d x h).1 hh
    exact ⟨⟨fun i => (hd i).le, hx⟩, h0⟩
  have h2 : S ∩ Ioi 0 ⊆ Ici M := fun h hh =>
    (maxAge_le_iff d x h).2 ⟨(mem_Ioi.1 hh.2).le, hh.1.1, fun j => (hh.1.2 j).le⟩
  rw [← lintegral_bdsG_Ioi hc1 hc2 (maxAge_nonneg d x)]
  refine le_antisymm ?_ (lintegral_mono_set h1)
  calc ∫⁻ h in S ∩ Ioi 0, ENNReal.ofReal (bdsG lam mu psi rho h)
      ≤ ∫⁻ h in Ici M, ENNReal.ofReal (bdsG lam mu psi rho h) := lintegral_mono_set h2
    _ = _ := setLIntegral_congr Ioi_ae_eq_Ici.symm

/-! ### Fixed reference measures -/

open Classical in
/-- **The box integral of `saMeasure` against fixed reference measures**: for each ancestor set
`A` and ranked tree `τ` carrying it, `pi (saTipRef A)` on the sampling ages and Lebesgue measure on
the heights, the ancestors' sampling ages read off their parents' heights. -/
theorem lintegral_box_saMeasure (h : ℝ) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ d in univ.pi fun _ => Icc 0 h, ∫⁻ t, F (d, t) ∂saMeasure lam mu psi rho r h d
        ∂Measure.pi (fun _ : ι => bdsTipRef)
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ∫⁻ d, (∫⁻ y, saIntegrand lam mu psi rho r h F A τ.1 (saSubst τ.1 A d y, y))
            ∂Measure.pi (saTipRef A) else 0 := by
  have hJ : ∀ (A : Finset ι) (τ : RankedTree ι), Measurable (saIntegrand lam mu psi rho r h F A τ) :=
    fun A τ => measurable_saIntegrand h hF A τ
  have hR : ∀ d : ι → ℝ, (univ.pi fun _ : ι => Icc (0 : ℝ) h).indicator
      (fun d => ∫⁻ t, F (d, t) ∂saMeasure lam mu psi rho r h d) d
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ∫⁻ x, saIntegrand lam mu psi rho r h F A τ.1 (d, saFill τ.1 A A d x)
            ∂Measure.pi (saHeightRef τ.1 A) else 0 := by
    intro d
    have e1 : ∀ (A : Finset ι) (τ : RankedTree ι),
        ∫⁻ x, saIntegrand lam mu psi rho r h F A τ (d, saFill τ A A d x)
            ∂Measure.pi (saHeightRef τ A)
          = ∫⁻ x, saIntegrand lam mu psi rho r h F A τ (d, x) ∂saHeightMeasure d A τ :=
      fun A τ => (lintegral_saHeightMeasure_eq τ A d
        (F := fun x => saIntegrand lam mu psi rho r h F A τ (d, x))
        ((hJ A τ).comp measurable_prodMk_left)).symm
    simp only [e1]
    by_cases hd : d ∈ univ.pi fun _ : ι => Icc (0 : ℝ) h
    · rw [indicator_of_mem hd, lintegral_saMeasure h d (φ := fun t => F (d, t))
        (hF.comp measurable_prodMk_left)]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun τ _ => ?_
      split_ifs
      · refine lintegral_congr fun x => ?_
        rw [saIntegrand, indicator_of_mem hd, Pi.one_apply, one_mul]
      · rfl
    · rw [indicator_of_notMem hd]
      symm
      refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun τ _ => ?_
      split_ifs
      · rw [← lintegral_zero]
        refine lintegral_congr fun x => ?_
        rw [saIntegrand, indicator_of_notMem hd, zero_mul]
      · rfl
  have hmτ : ∀ (A : Finset ι) (τ : RankedTrees ι), Measurable fun d =>
      if FitsAncestors τ.1 A then ∫⁻ x, saIntegrand lam mu psi rho r h F A τ.1
        (d, saFill τ.1 A A d x) ∂Measure.pi (saHeightRef τ.1 A) else 0 := fun A τ => by
    by_cases hc : FitsAncestors τ.1 A
    · simp only [hc, ite_true]; exact measurable_lintegral_saIntegrand_saFill h hF A τ.1
    · simp only [hc, ite_false]; exact measurable_const
  rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
    lintegral_congr hR, lintegral_finsetSum _ fun A _ => Finset.measurable_sum _ fun τ _ => hmτ A τ]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [lintegral_finsetSum _ fun τ _ => hmτ A τ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hfit : FitsAncestors τ.1 A
  · simp only [hfit, ite_true]
    rw [← lintegral_saHeightMeasure_swap τ.1 A hfit (hJ A τ.1) fun d x ⟨j, hj⟩ =>
      saIntegrand_eq_zero h F A τ.1 (z := (d, x)) fun hmem => absurd (hmem.2 j) (not_lt.2 hj)]
    refine lintegral_congr fun d => ?_
    exact (lintegral_saHeightMeasure_eq τ.1 A d
      (F := fun x => saIntegrand lam mu psi rho r h F A τ.1 (d, x))
      ((hJ A τ.1).comp measurable_prodMk_left)).symm
  · simp only [hfit, ite_false, lintegral_zero]

/-- **`saIntegrand` is jointly measurable in the origin and the coordinates.** -/
theorem measurable_saIntegrand_origin {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F)
    (A : Finset ι) (τ : RankedTree ι) :
    Measurable fun q : ℝ × ((ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) =>
      saIntegrand lam mu psi rho r q.1 F A τ q.2 := by
  set Wbox := {q : ℝ × ((ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) |
    q.2.1 ∈ univ.pi fun _ : ι => Icc (0 : ℝ) q.1}
  set Wh := {q : ℝ × ((ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) |
    q.2.2 ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < q.1} ∩ posIncr _}
  have hWbox : MeasurableSet Wbox := by
    have : Wbox = ⋂ i, ({q | 0 ≤ q.2.1 i} ∩ {q | q.2.1 i ≤ q.1}) := by
      ext q; simp [Wbox, Pi.le_def, forall_and]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_le measurable_const ((measurable_pi_apply i).comp
        (measurable_fst.comp measurable_snd))).inter
      (measurableSet_le ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
        measurable_fst)
  have hWh : MeasurableSet Wh := by
    have : Wh = (⋂ j, {q | q.2.2 j < q.1}) ∩ ((Prod.snd ∘ Prod.snd) ⁻¹' posIncr _) := by
      ext q; simp [Wh]
    rw [this]
    exact (MeasurableSet.iInter fun j => measurableSet_lt ((measurable_pi_apply j).comp
      (measurable_snd.comp measurable_snd)) measurable_fst).inter
      ((measurable_snd.comp measurable_snd) (measurableSet_posIncr _))
  have hS : MeasurableSet {z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) |
      z.2 ∈ validHeights (saTimes z.1 A) τ} :=
    ((measurable_genOf_saTimes A τ) (measurableSet_rankedOfGen_eq_some τ)).inter
      (measurableSet_eq_fun ((measurable_rankHeights _).comp (measurable_genOf_saTimes A τ))
        measurable_snd)
  have e : (fun q : ℝ × ((ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) =>
      saIntegrand lam mu psi rho r q.1 F A τ q.2) = fun q =>
      Wbox.indicator 1 q * ({z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) |
          z.2 ∈ validHeights (saTimes z.1 A) τ}.indicator 1 q.2 *
        (saTaxa lam mu psi rho r q.2.1 A *
          Wh.indicator (fun q => ENNReal.ofReal (bdsG lam mu psi rho q.1) *
            saHeightProd lam mu psi rho A τ q.2.2) q *
          F (q.2.1, (A, treeOfHeights (saTimes q.2.1 A) τ q.2.2)))) := by
    funext q; rfl
  have h2 : Measurable fun q : ℝ × ((ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) =>
      saTaxa lam mu psi rho r q.2.1 A := by
    unfold saTaxa
    refine Finset.measurable_prod _ fun i _ => ?_
    split_ifs
    · exact measurable_const
    · exact ENNReal.measurable_ofReal.comp (measurable_saTip.comp
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
  rw [e]
  refine (measurable_one.indicator hWbox).mul (((measurable_one.indicator hS).comp measurable_snd).mul
    ((h2.mul
      (((ENNReal.measurable_ofReal.comp (measurable_bdsG'.comp measurable_fst)).mul
        ((measurable_saHeightProd A τ).comp (measurable_snd.comp measurable_snd))).indicator hWh)).mul
      (hF.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_const.prodMk ?_)))))
  exact measurable_treeOfGen.comp ((measurable_genOf_saTimes A τ).comp measurable_snd)

/-! ### The origin integrated out of the integrand -/

theorem measurableSet_originSet {k : ℕ} (d : ι → ℝ) (x : Fin k → ℝ) :
    MeasurableSet {h : ℝ | (∀ i, d i ≤ h) ∧ ∀ j, x j < h} := by
  have : {h : ℝ | (∀ i, d i ≤ h) ∧ ∀ j, x j < h} = (⋂ i, Ici (d i)) ∩ ⋂ j, Ioi (x j) := by
    ext h; simp
  rw [this]
  exact (MeasurableSet.iInter fun _ => measurableSet_Ici).inter
    (MeasurableSet.iInter fun _ => measurableSet_Ioi)

/-- **`∫_{h > 0} saIntegrand h = taxaIntegrand`**: the origin integrated out of the integrand. -/
theorem lintegral_saIntegrand_origin (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) (F : (ι → ℝ) × SATree ι → ℝ≥0∞) (A : Finset ι)
    (τ : RankedTree ι) (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) :
    ∫⁻ h in Ioi 0, saIntegrand lam mu psi rho r h F A τ z = taxaIntegrand lam mu psi rho r F A τ z := by
  set V := (validHeights (saTimes z.1 A) τ).indicator
    (1 : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞) z.2
  set Tx := saTaxa lam mu psi rho r z.1 A
  set P := saHeightProd lam mu psi rho A τ z.2
  set Fv := F (z.1, (A, treeOfHeights (saTimes z.1 A) τ z.2))
  set S := {h : ℝ | (∀ i, z.1 i ≤ h) ∧ ∀ j, z.2 j < h}
  by_cases hd : z.1 ∈ univ.pi fun _ : ι => Ici (0 : ℝ)
  · by_cases hy : z.2 ∈ posIncr (Fintype.card ι - 1)
    · have key : ∀ h, saIntegrand lam mu psi rho r h F A τ z
          = S.indicator (fun h => ENNReal.ofReal (bdsG lam mu psi rho h)) h * (V * (Tx * P * Fv)) := by
        intro h
        unfold saIntegrand saHeights
        by_cases hh : h ∈ S
        · have hbox : z.1 ∈ univ.pi fun _ : ι => Icc (0 : ℝ) h := fun i _ =>
            ⟨hd i (mem_univ i), hh.1 i⟩
          have hm : z.2 ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < h} ∩ posIncr _ :=
            ⟨hh.2, hy⟩
          rw [indicator_of_mem hbox, indicator_of_mem hm, indicator_of_mem hh]
          simp only [Pi.one_apply, one_mul, V, Tx, P, Fv, saHeightProd]
          ring
        · rw [indicator_of_notMem hh, zero_mul]
          by_cases hb : ∀ i, z.1 i ≤ h
          · have hm : z.2 ∉ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < h} ∩ posIncr _ :=
              fun hm => hh ⟨hb, hm.1⟩
            rw [indicator_of_notMem hm]; simp
          · have hbox : z.1 ∉ univ.pi fun _ : ι => Icc (0 : ℝ) h := fun hm =>
              hb fun i => (hm i (mem_univ i)).2
            rw [indicator_of_notMem hbox]; simp
      have hm : Measurable (S.indicator fun h => ENNReal.ofReal (bdsG lam mu psi rho h)) :=
        (ENNReal.measurable_ofReal.comp measurable_bdsG').indicator (measurableSet_originSet z.1 z.2)
      rw [lintegral_congr key, lintegral_mul_const _ hm, lintegral_origin hc1 hc2]
      unfold taxaIntegrand saHeightsTail
      rw [indicator_of_mem hd, indicator_of_mem hy]
      simp only [Pi.one_apply, one_mul, V, Tx, P, Fv]
      ring
    · have h0 : ∀ h, saIntegrand lam mu psi rho r h F A τ z = 0 := fun h =>
        saIntegrand_eq_zero h F A τ hy
      simp only [h0, lintegral_zero]
      unfold taxaIntegrand saHeightsTail
      rw [indicator_of_notMem hy]; simp
  · have h0 : ∀ h, saIntegrand lam mu psi rho r h F A τ z = 0 := fun h => by
      have hbox : z.1 ∉ univ.pi fun _ : ι => Icc (0 : ℝ) h := fun hm =>
        hd fun i _ => (hm i (mem_univ i)).1
      unfold saIntegrand; rw [indicator_of_notMem hbox]; simp
    simp only [h0, lintegral_zero]
    unfold taxaIntegrand
    rw [indicator_of_notMem hd]; simp

/-! ### The density -/

variable (hp : BdsrParams lam mu psi rho r)

open Classical in
/-- **The density of the fossilized birth-death law on the number of taxa, the origin integrated out**: for
`λ, ψ > 0`, against fixed reference measures (`pi (saTipRef A)` on the sampling ages, Lebesgue
measure on the heights in order of rank, for each ancestor set `A` and ranked tree `τ` carrying
it), with the integrand `taxaIntegrand`: sampling ages `≥ 0`, valid heights, `saTaxa`, the factor
`bdsGTail` of the largest age in place of the origin's `g(T)`, and `∏ λ g(xⱼ)` over the
branchings; on the trees with a sample at the present, over `Zₙ`. -/
theorem lintegral_fbdTaxaLaw_tail (hl : 0 < lam) (hpsi : 0 < psi)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdTaxaLaw hp
      = (fbdTaxaNorm hp (Fintype.card ι))⁻¹ * (orientConst ι *
          ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
            ∫⁻ d, (∫⁻ y, taxaIntegrand lam mu psi rho r (extantSet.indicator F) A τ.1
              (saSubst τ.1 A d y, y)) ∂Measure.pi (saTipRef A) else 0) := by
  have hFi := hF.indicator (measurableSet_extantSet (ι := ι))
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  -- the integrand as a function of the origin, the sampling ages and the heights
  have hf : ∀ (A : Finset ι) (τ : RankedTree ι),
      Measurable fun q : ℝ × ((ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) =>
        saIntegrand lam mu psi rho r q.1 (extantSet.indicator F) A τ
          (saSubst τ A q.2.1 q.2.2, q.2.2) := fun A τ =>
    (measurable_saIntegrand_origin hFi A τ).comp (measurable_fst.prodMk
      (((measurable_saSubst τ A).comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
  have hf' : ∀ (A : Finset ι) (τ : RankedTree ι),
      Measurable fun p : (ℝ × (ι → ℝ)) × (Fin (Fintype.card ι - 1) → ℝ) =>
        saIntegrand lam mu psi rho r p.1.1 (extantSet.indicator F) A τ
          (saSubst τ A p.1.2 p.2, p.2) := fun A τ =>
    (hf A τ).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hT : ∀ (A : Finset ι) (τ : RankedTrees ι), Measurable fun T =>
      if FitsAncestors τ.1 A then ∫⁻ d, (∫⁻ y, saIntegrand lam mu psi rho r T
        (extantSet.indicator F) A τ.1 (saSubst τ.1 A d y, y)) ∂Measure.pi (saTipRef A)
      else 0 := fun A τ => by
    by_cases hc : FitsAncestors τ.1 A
    · simp only [hc, ite_true]
      exact ((hf' A τ.1).lintegral_prod_right').lintegral_prod_right'
    · simp only [hc, ite_false]; exact measurable_const
  rw [lintegral_fbdTaxaLaw hp hl hpsi hF]
  congr 2
  simp_rw [lintegral_box_saMeasure (lam := lam) (mu := mu) (psi := psi) (rho := rho) (r := r) _ hFi]
  rw [lintegral_finsetSum _ fun A _ => Finset.measurable_sum _ fun τ _ => hT A τ]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [lintegral_finsetSum _ fun τ _ => hT A τ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hfit : FitsAncestors τ.1 A
  · simp only [hfit, ite_true]
    rw [lintegral_lintegral_swap ((hf' A τ.1).lintegral_prod_right').aemeasurable]
    refine lintegral_congr fun d => ?_
    have hg : Measurable fun p : ℝ × (Fin (Fintype.card ι - 1) → ℝ) =>
        (p.1, (d, p.2)) := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    have hm2 := (hf A τ.1).comp hg
    rw [lintegral_lintegral_swap (f := fun (T : ℝ) (y : Fin (Fintype.card ι - 1) → ℝ) =>
        saIntegrand lam mu psi rho r T (extantSet.indicator F) A τ.1 (saSubst τ.1 A d y, y))
      hm2.aemeasurable]
    exact lintegral_congr fun y => lintegral_saIntegrand_origin hc1 hc2 _ A τ.1 _
  · simp only [hfit, ite_false, lintegral_zero]

end PhyloLean
