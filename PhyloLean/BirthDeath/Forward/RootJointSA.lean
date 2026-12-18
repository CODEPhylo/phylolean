import PhyloLean.BirthDeath.Forward.RootBridgeSA

/-!
# The joint measure of the sampling times and the tree with the root at `R`

`saRootMeasure d R` of `BirthDeath/SampledAncestorsRootAge` is a measure on sampled-ancestor trees
for given sampling times `d`; its reference measure on the heights depends on `d` (an ancestor's
parent is pinned at the ancestor's sampling time). Integrated over `d` against `δ₀ + Leb` on
`[0, R]` it is a measure on the sampling times and the tree, written here over reference measures
that depend on neither `d` nor the parameters (`saRootJoint`): for the ancestors `A` and a ranked
tree, `δ₀ + Leb` for the sampling time of each taxon that is not an ancestor, Lebesgue measure for
each height below the root, and the ancestors' sampling times read off their parents' heights
(`saSubstRoot`). That form is measurable in the parameters `(λ, μ, ψ, ρ, r, R)` jointly, on sets
that may depend on the parameters (`measurable_saRootJoint_apply`).

| Object | Meaning |
|---|---|
| `saSubstRoot τ A d y` | the sampling times `d` with each ancestor's replaced by its parent's height, below the root |
| `saRootJointDens … R A τ` | the density: sampling times in `[0, R]`, times `saRootDens` |
| `saRootJointMap R A τ` | the sampling times and the sampled-ancestor tree |
| `saRootJoint … R` | the joint measure of the sampling times and the tree with the root a branching vertex at `R` |

| Theorem | Statement |
|---|---|
| `lintegral_saRootHeightMeasure_swap` | ancestors' sampling times against Lebesgue and their parents pinned, or the reverse, below the root |
| `lintegral_saRootJoint` | **`saRootJoint` is `saRootMeasure d R` integrated over the sampling times in `[0, R]`** |
| `saRootJoint_apply` | the mass of a set |
| `measurable_saRootJoint_apply` | **the joint measure is measurable in the parameters** |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {lam mu psi rho r : ℝ}

theorem indicator_one_ne_top {α : Type*} (s : Set α) (x : α) :
    s.indicator (1 : α → ℝ≥0∞) x ≠ ∞ := by
  by_cases h : x ∈ s <;> simp [h]

/-! ### The heights below the root: splitting off the top rank -/

/-- The sampling times `d`, with the sampling time of each ancestor replaced by the height of its
parent, a vertex below the root. -/
noncomputable def saSubstRoot (τ : RankedTree ι) (A : Finset ι) (d : ι → ℝ)
    (y : Fin (Fintype.card ι - 2) → ℝ) : ι → ℝ :=
  fun a => if h : a ∈ A ∧ parentRank τ a < Fintype.card ι - 2 then y ⟨parentRank τ a, h.2⟩
    else d a

theorem measurable_saSubstRoot (τ : RankedTree ι) (A : Finset ι) :
    Measurable fun z : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ) => saSubstRoot τ A z.1 z.2 := by
  rw [measurable_pi_iff]
  intro a
  unfold saSubstRoot
  split
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact (measurable_pi_apply _).comp measurable_fst

theorem saSubst_rootHeights {τ : RankedTree ι} {A : Finset ι} (hfit : FitsAncestorsRoot τ A)
    (d : ι → ℝ) (R : ℝ) (y : Fin (Fintype.card ι - 2) → ℝ) :
    saSubst τ A d (rootHeights R y) = saSubstRoot τ A d y := by
  funext a
  unfold saSubst saSubstRoot
  by_cases ha : a ∈ A
  · have h1 := hfit.2 a ha
    have h2 := hfit.1.1 a ha
    simp only [ha, h1, h2, and_self, ↓reduceDIte, rootHeights]
  · simp only [ha, false_and, ↓reduceDIte]

/-- With no ancestor at the root, the measure on the heights is Lebesgue measure on the root
height times the measure on the heights below it. -/
theorem lintegral_saHeightMeasure_top (hn : 2 ≤ Fintype.card ι) {τ : RankedTree ι}
    {A : Finset ι} (hfit : FitsAncestorsRoot τ A) (d : ι → ℝ)
    {G : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂saHeightMeasure d A τ
      = ∫⁻ R, ∫⁻ y, G (rootHeights R y) ∂saRootHeightMeasure d A τ := by
  classical
  have htop : saCoord d A τ ⟨Fintype.card ι - 2, by omega⟩ = volume := by
    have hno : ¬ ∃ a ∈ A, parentRank τ a
        = ((⟨Fintype.card ι - 2, by omega⟩ : Fin (Fintype.card ι - 1)) : ℕ) := by
      rintro ⟨a, ha, he⟩
      have := hfit.2 a ha
      simp only at he
      omega
    simp only [saCoord, hno, ↓reduceDIte]
  exact lintegral_pi_split_top (by omega : Fintype.card ι - 1 = Fintype.card ι - 2 + 1)
    (saCoord d A τ) htop hG

theorem lintegral_volume_top (hn : 2 ≤ Fintype.card ι)
    {G : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x = ∫⁻ R, ∫⁻ y : Fin (Fintype.card ι - 2) → ℝ, G (rootHeights R y) := by
  have h := lintegral_pi_split_top (by omega : Fintype.card ι - 1 = Fintype.card ι - 2 + 1)
    (fun _ : Fin (Fintype.card ι - 1) => (volume : Measure ℝ)) rfl hG
  rw [volume_pi, volume_pi]
  exact h

theorem lintegral_Icc_indicator_mul (c : ℝ≥0∞) :
    ∫⁻ R : ℝ, (Icc (1 : ℝ) 2).indicator 1 R * c = c := by
  rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_Icc),
    lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
  norm_num

/-- A function of the heights below the root, as a function of all the heights supported on root
heights in `[1, 2]`. -/
noncomputable def topSlab (Ψ : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ) → ℝ≥0∞)
    (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) : ℝ≥0∞ :=
  (Icc (1 : ℝ) 2).indicator 1 (topHeight z.2) * Ψ (z.1, lowerHeights z.2)

theorem measurable_topSlab {Ψ : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ) → ℝ≥0∞}
    (hΨ : Measurable Ψ) : Measurable (topSlab Ψ) :=
  ((measurable_one.indicator measurableSet_Icc).comp (measurable_topHeight.comp measurable_snd)).mul
    (hΨ.comp (measurable_fst.prodMk (measurable_lowerHeights.comp measurable_snd)))

theorem topSlab_rootHeights (hn : 2 ≤ Fintype.card ι)
    (Ψ : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ) → ℝ≥0∞) (d : ι → ℝ) (R : ℝ)
    (y : Fin (Fintype.card ι - 2) → ℝ) :
    topSlab Ψ (d, rootHeights R y) = (Icc (1 : ℝ) 2).indicator 1 R * Ψ (d, y) := by
  rw [topSlab, topHeight_rootHeights hn, lowerHeights_rootHeights]

theorem lintegral_topSlab (hn : 2 ≤ Fintype.card ι) {τ : RankedTree ι} {A : Finset ι}
    (hfit : FitsAncestorsRoot τ A) {Ψ : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ) → ℝ≥0∞}
    (hΨ : Measurable Ψ) (d : ι → ℝ) :
    ∫⁻ x, topSlab Ψ (d, x) ∂saHeightMeasure d A τ
      = ∫⁻ y, Ψ (d, y) ∂saRootHeightMeasure d A τ := by
  rw [lintegral_saHeightMeasure_top hn hfit d (G := fun x => topSlab Ψ (d, x))
    ((measurable_topSlab hΨ).comp measurable_prodMk_left),
    lintegral_congr fun R => lintegral_congr fun y => topSlab_rootHeights hn Ψ d R y,
    lintegral_congr fun R => lintegral_const_mul' _ _ (indicator_one_ne_top _ _),
    lintegral_Icc_indicator_mul]

/-- The integral over the heights below the root is measurable in the sampling times. -/
theorem measurable_lintegral_saRootHeightMeasure (hn : 2 ≤ Fintype.card ι) {τ : RankedTree ι}
    {A : Finset ι} (hfit : FitsAncestorsRoot τ A)
    {Ψ : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    Measurable fun d => ∫⁻ y, Ψ (d, y) ∂saRootHeightMeasure d A τ := by
  have e : (fun d => ∫⁻ y, Ψ (d, y) ∂saRootHeightMeasure d A τ)
      = fun d => ∫⁻ x, topSlab Ψ (d, saFill τ A A d x) ∂Measure.pi (saHeightRef τ A) := by
    funext d
    rw [← lintegral_topSlab hn hfit hΨ d]
    exact lintegral_saHeightMeasure_eq τ A d (F := fun x => topSlab Ψ (d, x))
      ((measurable_topSlab hΨ).comp measurable_prodMk_left)
  rw [e]
  exact Measurable.lintegral_prod_right' ((measurable_topSlab hΨ).comp
    (measurable_fst.prodMk (measurable_saFill τ A A)))

/-- **Sampling times of the ancestors against Lebesgue measure and their parents' heights pinned,
or the reverse, below a root that is a branching vertex.** -/
theorem lintegral_saRootHeightMeasure_swap (hn : 2 ≤ Fintype.card ι) (τ : RankedTree ι)
    (A : Finset ι) (hfit : FitsAncestorsRoot τ A)
    {Ψ : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ)
    (hpos : ∀ d y, (∃ j, y j ≤ 0) → Ψ (d, y) = 0) :
    ∫⁻ d, ∫⁻ y, Ψ (d, y) ∂saRootHeightMeasure d A τ ∂Measure.pi (fun _ : ι => bdsTipRef)
      = ∫⁻ d, ∫⁻ y, Ψ (saSubstRoot τ A d y, y) ∂volume ∂Measure.pi (saTipRef A) := by
  have hm := measurable_topSlab hΨ
  have hpos' : ∀ d x, (∃ j, x j ≤ 0) → topSlab Ψ (d, x) = 0 := by
    rintro d x ⟨j, hj⟩
    unfold topSlab
    by_cases hjl : (j : ℕ) < Fintype.card ι - 2
    · rw [hpos d (lowerHeights x) ⟨⟨j, hjl⟩, hj⟩, mul_zero]
    · have ht : topHeight x = x j := topHeight_eq x (by have := j.isLt; omega)
      rw [indicator_of_notMem (by rw [ht]; intro hI; linarith [hI.1]), zero_mul]
  have key := lintegral_saHeightMeasure_swap τ A hfit.1 hm hpos'
  have eR : ∀ d, ∫⁻ x, topSlab Ψ (saSubst τ A d x, x)
      = ∫⁻ y, Ψ (saSubstRoot τ A d y, y) := by
    intro d
    rw [lintegral_volume_top hn (G := fun x => topSlab Ψ (saSubst τ A d x, x))
      (hm.comp (((measurable_saSubst τ A).comp (measurable_const.prodMk measurable_id)).prodMk
        measurable_id)),
      lintegral_congr fun R => lintegral_congr fun y => by
        rw [topSlab_rootHeights hn, saSubst_rootHeights hfit],
      lintegral_congr fun R => lintegral_const_mul' _ _ (indicator_one_ne_top _ _),
      lintegral_Icc_indicator_mul]
  rw [← lintegral_congr fun d => lintegral_topSlab hn hfit hΨ d, key, lintegral_congr eR]

/-! ### Measurability in the parameters and the sampling times -/

section Comp

variable {α : Type*} [MeasurableSpace α] {L M P Q Rm Rr : α → ℝ} {s : α → ι → ℝ}
  {y : α → Fin (Fintype.card ι - 2) → ℝ}

theorem measurable_saTip_comp (hL : Measurable L) (hM : Measurable M) (hP : Measurable P)
    (hQ : Measurable Q) (hRm : Measurable Rm) {f : α → ℝ} (hf : Measurable f) :
    Measurable fun a => saTip (L a) (M a) (P a) (Q a) (Rm a) (f a) := by
  unfold saTip
  exact Measurable.ite (measurableSet_eq_fun hf measurable_const) (measurable_const.mul hQ)
    ((hP.mul (hRm.add ((measurable_const.sub hRm).mul
      (measurable_bdsP0_comp hL hM hP hQ hf)))).div (measurable_bdsG_comp hL hM hP hQ hf))

theorem measurable_saTaxa_comp (hL : Measurable L) (hM : Measurable M) (hP : Measurable P)
    (hQ : Measurable Q) (hRm : Measurable Rm) (hs : Measurable s) (A : Finset ι) :
    Measurable fun a => saTaxa (L a) (M a) (P a) (Q a) (Rm a) (s a) A := by
  unfold saTaxa
  refine Finset.measurable_prod _ fun i _ => ?_
  split_ifs
  · exact ENNReal.measurable_ofReal.comp ((hP.mul (measurable_const.sub hRm)).div_const 2)
  · exact ENNReal.measurable_ofReal.comp
      (measurable_saTip_comp hL hM hP hQ hRm ((measurable_pi_apply i).comp hs))

variable [Nonempty ι]

theorem measurableSet_validHeights_saTimes (A : Finset ι) (τ : RankedTree ι) :
    MeasurableSet {z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) |
      z.2 ∈ validHeights (saTimes z.1 A) τ} := by
  have hg := measurable_genOf_saTimes A τ
  exact (hg (measurableSet_rankedOfGen_eq_some τ)).inter
    (measurableSet_eq_fun ((measurable_rankHeights _).comp hg) measurable_snd)

theorem measurable_saRootDens_comp (hL : Measurable L) (hM : Measurable M) (hP : Measurable P)
    (hQ : Measurable Q) (hRm : Measurable Rm) (hR : Measurable Rr) (hs : Measurable s)
    (hy : Measurable y) (A : Finset ι) (τ : RankedTree ι) :
    Measurable fun a => saRootDens (L a) (M a) (P a) (Q a) (Rm a) (s a) A τ (Rr a) (y a) := by
  have hx : Measurable fun a => rootHeights (Rr a) (y a) :=
    measurable_rootHeights.comp (hR.prodMk hy)
  have hH : Measurable fun a =>
      saRootH (L a) (M a) (P a) (Q a) A τ (rootHeights (Rr a) (y a)) := by
    have e : (fun a => saRootH (L a) (M a) (P a) (Q a) A τ (rootHeights (Rr a) (y a)))
        = {a | rootHeights (Rr a) (y a) ∈ posIncr (Fintype.card ι - 1)}.indicator fun a =>
          ∏ j : Fin (Fintype.card ι - 2), if j.val ∈ A.image (parentRank τ) then 1
            else ENNReal.ofReal (L a * bdsG (L a) (M a) (P a) (Q a)
              (lowerHeights (rootHeights (Rr a) (y a)) j)) := by
      funext a; simp only [saRootH, Set.indicator, Set.mem_ofPred_eq]
    rw [e]
    refine Measurable.indicator (Finset.measurable_prod _ fun j _ => ?_)
      (hx (measurableSet_posIncr _))
    split_ifs
    · exact measurable_const
    · exact ENNReal.measurable_ofReal.comp (hL.mul (measurable_bdsG_comp hL hM hP hQ
        ((measurable_pi_apply j).comp (measurable_lowerHeights.comp hx))))
  have e : (fun a => saRootDens (L a) (M a) (P a) (Q a) (Rm a) (s a) A τ (Rr a) (y a))
      = {a | rootHeights (Rr a) (y a) ∈ validHeights (saTimes (s a) A) τ}.indicator fun a =>
        saTaxa (L a) (M a) (P a) (Q a) (Rm a) (s a) A *
          saRootH (L a) (M a) (P a) (Q a) A τ (rootHeights (Rr a) (y a)) := by
    funext a; simp only [saRootDens, Set.indicator, Set.mem_ofPred_eq]
  rw [e]
  exact ((measurable_saTaxa_comp hL hM hP hQ hRm hs A).mul hH).indicator
    ((hs.prodMk hx) (measurableSet_validHeights_saTimes A τ))

theorem measurable_saTreeOfRoot_comp (hR : Measurable Rr) (hs : Measurable s)
    (hy : Measurable y) (A : Finset ι) (τ : RankedTree ι) :
    Measurable fun a => saTreeOfRoot (s a) A τ (Rr a) (y a) :=
  measurable_prodMk_left.comp (measurable_treeOfGen.comp ((measurable_genOf_saTimes A τ).comp
    (hs.prodMk (measurable_rootHeights.comp (hR.prodMk hy)))))

theorem measurable_boxIndicator_comp (hR : Measurable Rr) (hs : Measurable s) :
    Measurable fun a => (univ.pi fun _ : ι => Icc (0 : ℝ) (Rr a)).indicator
      (1 : (ι → ℝ) → ℝ≥0∞) (s a) := by
  have hset : MeasurableSet {a | s a ∈ univ.pi fun _ : ι => Icc (0 : ℝ) (Rr a)} := by
    have : {a | s a ∈ univ.pi fun _ : ι => Icc (0 : ℝ) (Rr a)}
        = ⋂ i : ι, ({a | 0 ≤ s a i} ∩ {a | s a i ≤ Rr a}) := by
      ext a
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, Set.mem_iInter,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_le measurable_const ((measurable_pi_apply i).comp hs)).inter
        (measurableSet_le ((measurable_pi_apply i).comp hs) hR)
  have e : (fun a => (univ.pi fun _ : ι => Icc (0 : ℝ) (Rr a)).indicator
      (1 : (ι → ℝ) → ℝ≥0∞) (s a))
      = {a | s a ∈ univ.pi fun _ : ι => Icc (0 : ℝ) (Rr a)}.indicator 1 := by
    funext a
    by_cases ha : s a ∈ univ.pi fun _ : ι => Icc (0 : ℝ) (Rr a)
    · rw [indicator_of_mem ha, indicator_of_mem (show a ∈ {a | s a ∈ univ.pi fun _ : ι =>
        Icc (0 : ℝ) (Rr a)} from ha)]
      rfl
    · rw [indicator_of_notMem ha, indicator_of_notMem (show a ∉ {a | s a ∈ univ.pi fun _ : ι =>
        Icc (0 : ℝ) (Rr a)} from ha)]
  rw [e]
  exact measurable_one.indicator hset

end Comp

/-! ### The joint measure of the sampling times and the tree -/

section Joint

variable [Nonempty ι]

variable (lam mu psi rho r) in
/-- The density of the sampling times that are not ancestors' and the heights below the root, for
the ancestors `A` and the ranked tree `τ`: the ancestors' sampling times are their parents'
heights, the sampling times are in `[0, R]`, and the density is `saRootDens`. -/
noncomputable def saRootJointDens (R : ℝ) (A : Finset ι) (τ : RankedTree ι)
    (z : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ)) : ℝ≥0∞ :=
  (univ.pi fun _ : ι => Icc (0 : ℝ) R).indicator 1 (saSubstRoot τ A z.1 z.2) *
    saRootDens lam mu psi rho r (saSubstRoot τ A z.1 z.2) A τ R z.2

/-- The sampling times and the sampled-ancestor tree, for the ancestors `A`, the ranked tree `τ`
and the root age `R`. -/
noncomputable def saRootJointMap (R : ℝ) (A : Finset ι) (τ : RankedTree ι)
    (z : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ)) : (ι → ℝ) × SATree ι :=
  (saSubstRoot τ A z.1 z.2, saTreeOfRoot (saSubstRoot τ A z.1 z.2) A τ R z.2)

theorem measurable_saRootJointDens (R : ℝ) (A : Finset ι) (τ : RankedTree ι) :
    Measurable (saRootJointDens lam mu psi rho r R A τ) :=
  (measurable_boxIndicator_comp measurable_const (measurable_saSubstRoot τ A)).mul
    (measurable_saRootDens_comp measurable_const measurable_const measurable_const
      measurable_const measurable_const measurable_const (measurable_saSubstRoot τ A)
      measurable_snd A τ)

theorem measurable_saRootJointMap (R : ℝ) (A : Finset ι) (τ : RankedTree ι) :
    Measurable (saRootJointMap R A τ) :=
  (measurable_saSubstRoot τ A).prodMk
    (measurable_saTreeOfRoot_comp measurable_const (measurable_saSubstRoot τ A) measurable_snd A τ)

variable (lam mu psi rho r) in
open Classical in
/-- **The joint measure of the sampling times and the sampled-ancestor tree with the root a
branching vertex at `R`**, for `n = card ι` samples: for each set `A` of sampled ancestors and each
ranked tree carrying it below the root, the sampling times of the other taxa from `δ₀ + Leb` on
`[0, R]`, the heights of the vertices below the root from Lebesgue measure (an ancestor's sampling
time is the height of its parent), with the density `saRootDens`. It is `saRootMeasure d R`
integrated over the sampling times `d` (`lintegral_saRootJoint`). -/
noncomputable def saRootJoint (R : ℝ) : Measure ((ι → ℝ) × SATree ι) :=
  ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
    (((Measure.pi (saTipRef A)).prod (volume : Measure (Fin (Fintype.card ι - 2) → ℝ))).withDensity
      (saRootJointDens lam mu psi rho r R A τ.1)).map (saRootJointMap R A τ.1)
  else 0

theorem saRootDens_eq_zero_of_nonpos (hn : 2 ≤ Fintype.card ι) (s : ι → ℝ) (A : Finset ι)
    (τ : RankedTree ι) (R : ℝ) {y : Fin (Fintype.card ι - 2) → ℝ} (hy : ∃ j, y j ≤ 0) :
    saRootDens lam mu psi rho r s A τ R y = 0 := by
  obtain ⟨j, hj⟩ := hy
  have hx : rootHeights R y ∉ posIncr (Fintype.card ι - 1) := fun hx =>
    absurd (((rootHeights_mem_posIncr_iff hn).1 hx).2.1.2 j) (not_lt.2 hj)
  unfold saRootDens saRootH
  by_cases hv : rootHeights R y ∈ validHeights (saTimes s A) τ
  · rw [indicator_of_mem hv, indicator_of_notMem hx, mul_zero]
  · rw [indicator_of_notMem hv]

open Classical in
/-- **The joint measure is `saRootMeasure` integrated over the sampling times** in `[0, R]`,
against `δ₀ + Leb` on each. -/
theorem lintegral_saRootJoint (hn : 2 ≤ Fintype.card ι) (R : ℝ)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂saRootJoint lam mu psi rho r R
      = ∫⁻ d in univ.pi fun _ => Icc 0 R, ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d R
          ∂Measure.pi fun _ : ι => bdsTipRef := by
  set box : Set (ι → ℝ) := univ.pi fun _ : ι => Icc (0 : ℝ) R with hbox
  have hboxm : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  set Ψ : Finset ι → RankedTree ι → (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ) → ℝ≥0∞ :=
    fun A τ z => box.indicator 1 z.1 *
      (saRootDens lam mu psi rho r z.1 A τ R z.2 * F (z.1, saTreeOfRoot z.1 A τ R z.2)) with hΨdef
  have hΨ : ∀ A τ, Measurable (Ψ A τ) := fun A τ =>
    ((measurable_one.indicator hboxm).comp measurable_fst).mul
      ((measurable_saRootDens_comp measurable_const measurable_const measurable_const
        measurable_const measurable_const measurable_const measurable_fst measurable_snd A τ).mul
        (hF.comp (measurable_fst.prodMk
          (measurable_saTreeOfRoot_comp measurable_const measurable_fst measurable_snd A τ))))
  have hpos : ∀ A τ d y, (∃ j, y j ≤ 0) → Ψ A τ (d, y) = 0 := fun A τ d y hy => by
    simp only [hΨdef]
    rw [saRootDens_eq_zero_of_nonpos hn d A τ R hy, zero_mul, mul_zero]
  have hL : ∫⁻ p, F p ∂saRootJoint lam mu psi rho r R
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          ∫⁻ d, ∫⁻ y, Ψ A τ.1 (saSubstRoot τ.1 A d y, y) ∂volume ∂Measure.pi (saTipRef A)
        else 0 := by
    rw [saRootJoint, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with hfit
    · have hmap := measurable_saRootJointMap (ι := ι) R A τ.1
      have hdens := measurable_saRootJointDens (lam := lam) (mu := mu) (psi := psi) (rho := rho)
        (r := r) R A τ.1
      rw [lintegral_map hF hmap]
      refine (lintegral_withDensity_eq_lintegral_mul _ hdens (hF.comp hmap)).trans ?_
      rw [lintegral_prod _ (hdens.mul (hF.comp hmap)).aemeasurable]
      refine lintegral_congr fun d => lintegral_congr fun y => ?_
      simp only [Pi.mul_apply, saRootJointDens, saRootJointMap, hΨdef, hbox, Function.comp_apply]
      ring
    · simp
  have hRd : ∀ d : ι → ℝ, box.indicator
      (fun d => ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d R) d
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          ∫⁻ y, Ψ A τ.1 (d, y) ∂saRootHeightMeasure d A τ.1 else 0 := by
    intro d
    by_cases hd : d ∈ box
    · rw [indicator_of_mem hd, lintegral_saRootMeasure d R (φ := fun t => F (d, t))
        (hF.comp measurable_prodMk_left)]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun τ _ => ?_
      split_ifs
      · refine lintegral_congr fun y => ?_
        simp only [hΨdef]
        rw [indicator_of_mem hd, Pi.one_apply, one_mul]
      · rfl
    · rw [indicator_of_notMem hd]
      symm
      refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun τ _ => ?_
      split_ifs
      · rw [← lintegral_zero]
        refine lintegral_congr fun y => ?_
        simp only [hΨdef]
        rw [indicator_of_notMem hd, zero_mul]
      · rfl
  rw [hL, ← lintegral_indicator hboxm, lintegral_congr hRd, lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [lintegral_finsetSum]
    · refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs with hfit
      · exact (lintegral_saRootHeightMeasure_swap hn τ.1 A hfit (hΨ A τ.1) (hpos A τ.1)).symm
      · simp
    · intro τ _
      split_ifs with hfit
      · exact measurable_lintegral_saRootHeightMeasure hn hfit (hΨ A τ.1)
      · exact measurable_const
  · intro A _
    refine Finset.measurable_sum _ fun τ _ => ?_
    split_ifs with hfit
    · exact measurable_lintegral_saRootHeightMeasure hn hfit (hΨ A τ.1)
    · exact measurable_const

open Classical in
/-- The mass of a set under the joint measure. -/
theorem saRootJoint_apply (R : ℝ) {S : Set ((ι → ℝ) × SATree ι)} (hS : MeasurableSet S) :
    saRootJoint lam mu psi rho r R S = ∑ A : Finset ι, ∑ τ : RankedTrees ι,
      if FitsAncestorsRoot τ.1 A then
        ∫⁻ z, {z | saRootJointMap R A τ.1 z ∈ S}.indicator
          (saRootJointDens lam mu psi rho r R A τ.1) z
          ∂((Measure.pi (saTipRef A)).prod (volume : Measure (Fin (Fintype.card ι - 2) → ℝ)))
      else 0 := by
  rw [saRootJoint]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun τ _ => ?_
  split_ifs
  · have hm := measurable_saRootJointMap (ι := ι) R A τ.1
    rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), ← lintegral_indicator (hm hS)]
    rfl
  · simp

/-- **The joint measure is measurable in the parameters** `φ ↦ (λ, μ, ψ, ρ, r, R)`, on a set that
may itself depend on the parameters. -/
theorem measurable_saRootJoint_apply {Φ : Type*} [MeasurableSpace Φ]
    {lamF muF psiF rhoF remF RF : Φ → ℝ} (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF)
    {S : Set (Φ × ((ι → ℝ) × SATree ι))} (hS : MeasurableSet S) :
    Measurable fun φ => saRootJoint (ι := ι) (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ)
      {p | (φ, p) ∈ S} := by
  classical
  have e : (fun φ => saRootJoint (ι := ι) (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ)
      {p | (φ, p) ∈ S}) = fun φ => ∑ A : Finset ι, ∑ τ : RankedTrees ι,
      if FitsAncestorsRoot τ.1 A then
        ∫⁻ z, {z | (φ, saRootJointMap (RF φ) A τ.1 z) ∈ S}.indicator
          (saRootJointDens (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ) A τ.1) z
          ∂((Measure.pi (saTipRef A)).prod (volume : Measure (Fin (Fintype.card ι - 2) → ℝ)))
      else 0 :=
    funext fun φ => saRootJoint_apply (RF φ) (measurable_prodMk_left hS)
  rw [e]
  refine Finset.measurable_sum _ fun A _ => Finset.measurable_sum _ fun τ _ => ?_
  split_ifs
  · have hsub : Measurable fun q : Φ × ((ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ)) =>
        saSubstRoot τ.1 A q.2.1 q.2.2 := (measurable_saSubstRoot τ.1 A).comp measurable_snd
    have hy : Measurable fun q : Φ × ((ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ)) => q.2.2 :=
      measurable_snd.comp measurable_snd
    have hset : MeasurableSet {q : Φ × ((ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ)) |
        (q.1, saRootJointMap (RF q.1) A τ.1 q.2) ∈ S} :=
      (measurable_fst.prodMk
        (hsub.prodMk (measurable_saTreeOfRoot_comp (hR.comp measurable_fst) hsub hy A τ.1))) hS
    have hdens : Measurable fun q : Φ × ((ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ)) =>
        saRootJointDens (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) (remF q.1) (RF q.1) A τ.1 q.2 :=
      (measurable_boxIndicator_comp (hR.comp measurable_fst) hsub).mul
        (measurable_saRootDens_comp (hl.comp measurable_fst) (hm.comp measurable_fst)
          (hp.comp measurable_fst) (hr.comp measurable_fst) (hrem.comp measurable_fst)
          (hR.comp measurable_fst) hsub hy A τ.1)
    exact (hdens.indicator hset).lintegral_prod_right'
  · exact measurable_const

end Joint

end PhyloLean
