import PhyloLean.BirthDeath.EpochSampledAncestors

/-!
# The fossilized birth-death law with rates by epoch given the taxa and the ages, without the origin

The law of `fbdAgesLaw` (`BirthDeath/Forward/FBDGivenAges`) for birth, death and sampling rates that
are constant within epochs (`BirthDeath/Epochs`): the taxa and their sampling ages `d` are given,
and the origin is integrated out against Lebesgue measure on `(0, ∞)`.

**The definition is that of the constant-rate law.** The density of the trees is

  `∫_{T > 0} 1{d ∈ [0, T]^ι} D_T(p) dT`

against `saRef d`, with `D_T` the density given the origin `T`: `saDens T d` for constant rates,
`epochSaDens T d` by epoch. The law is the measure with this density, divided by its mass. So
integrating a function against the measure is integrating over the origin what it integrates to
against `epochSaMeasure T d` (`lintegral_epochFbdAgesMeasure`).

As in `BirthDeath/EpochSampledAncestors`, it is written first for arbitrary functions of age `λ`,
`ψ`, `p₀`, `g`. With constant `λ` and `ψ`, `p₀ = bdsP0` and `g = bdsG` the objects are those of
`FBDGivenAges`, by definition (`saAgesLawOf_const`).

**The mass is finite** when `∫_{T > 0} g(T) dT` is, for `λ` bounded: integrating first over the
origin and then over the heights bounds the mass by a sum of products of that integral and of
`∫ λ g`. With rates by epoch the integral is `epochGTail 0` (`integral_epochG_Ioi`); it is finite as
`g` is continuous on `[0, t_k]`, `t_k` the start of the oldest epoch, and decays exponentially above
`t_k`, at the rate `c₁` of the oldest epoch, whatever the sign of `λ_k - μ_k`. So positive rates are
enough.

**The mass is positive** when each sample has a positive factor as a tip. With `μ > 0` in every
epoch, as `EpochRates` has it, that holds for nonnegative ages when `ρ > 0`, and for positive ages
when `ρ = 0`.

| Object | Meaning |
|---|---|
| `saAgesDensOf … d`, `saAgesMeasureOf … d` | for functions of age: `∫_{T > 0} 1{d ≤ T} saDensOf T d dT`, and `saRef d` with this density |
| `saAgesNormOf … d`, `saAgesLawOf … d` | its mass, and the normalised law |
| `epochFbdAgesDens`, `epochFbdAgesMeasure`, `epochFbdAgesNorm` | the same with rates by epoch |
| `epochFbdAgesLaw … d` | **the law given the taxa and the ages, rates by epoch, the origin integrated out** |

| Theorem | Statement |
|---|---|
| `saAgesDensOf_const`, `saAgesMeasureOf_const`, `saAgesNormOf_const`, `saAgesLawOf_const` | constant functions: the objects of `FBDGivenAges` |
| `lintegral_saAgesMeasureOf`, `lintegral_epochFbdAgesMeasure` | `∫ φ ∂(measure) = ∫_{T > 0} 1{d ≤ T} ∫ φ ∂(measure given T) dT` |
| `saAgesNormOf_eq`, `epochFbdAgesNorm_eq` | the mass is the integral of the mass given the origin |
| `saAgesNormOf_ne_top`, `epochFbdAgesNorm_ne_top` | the mass is finite |
| `saAgesNormOf_pos`, `epochFbdAgesNorm_pos` | the mass is positive |
| `isProbabilityMeasure_epochFbdAgesLaw` | **the law is a probability measure** |
| `epochFbdAgesLaw_eq_withDensity` | **its density against `saRef d`** |
| `epochFbdAgesLaw_one`, `epochFbdAgesLaw_const` | **one epoch, or the same rates in every epoch: `fbdAgesLaw`** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Functions of age -/

section Defs

variable (lamF psiF p0 g : ℝ → ℝ) (rho rem : ℝ)

/-- The density of the trees at the ages `d`, the origin integrated out, for the functions of age
`λ, ψ, p₀, g`: `∫_{T > 0} 1{d ∈ [0, T]^ι} saDensOf T d dT`. -/
noncomputable def saAgesDensOf (d : ι → ℝ) (p : SATree ι) : ℝ≥0∞ :=
  ∫⁻ T in Ioi 0, (originsAbove d).indicator
    (fun T => saDensOf lamF psiF p0 g rho rem T d p) T

/-- `saRef d` with the density `saAgesDensOf d`: the measure on the trees at the ages `d`, the
origin integrated out. -/
noncomputable def saAgesMeasureOf [Nonempty ι] (d : ι → ℝ) : Measure (SATree ι) :=
  (saRef d).withDensity (saAgesDensOf lamF psiF p0 g rho rem d)

/-- The total mass of `saAgesMeasureOf d`. -/
noncomputable def saAgesNormOf [Nonempty ι] (d : ι → ℝ) : ℝ≥0∞ :=
  saAgesMeasureOf lamF psiF p0 g rho rem d univ

/-- **The law given the taxa and the ages `d`, the origin integrated out, for the functions of age
`λ, ψ, p₀, g`**: `saAgesMeasureOf d` divided by its mass. -/
noncomputable def saAgesLawOf [Nonempty ι] (d : ι → ℝ) : Measure (SATree ι) :=
  (saAgesNormOf lamF psiF p0 g rho rem d)⁻¹ • saAgesMeasureOf lamF psiF p0 g rho rem d

end Defs

/-! ### Constant rates -/

section Constant

variable (lam mu psi rho rem : ℝ)

/-- With constant rates the density is `fbdAgesDens`. -/
theorem saAgesDensOf_const (d : ι → ℝ) :
    saAgesDensOf (fun _ => lam) (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho)
      rho rem d = fbdAgesDens lam mu psi rho rem d := rfl

/-- With constant rates the measure is `fbdAgesMeasure`. -/
theorem saAgesMeasureOf_const [Nonempty ι] (d : ι → ℝ) :
    saAgesMeasureOf (fun _ => lam) (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho)
      rho rem d = fbdAgesMeasure lam mu psi rho rem d := rfl

/-- With constant rates the mass is `fbdAgesNorm`. -/
theorem saAgesNormOf_const [Nonempty ι] (d : ι → ℝ) :
    saAgesNormOf (fun _ => lam) (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho)
      rho rem d = fbdAgesNorm lam mu psi rho rem d := rfl

/-- **With constant rates the law is `fbdAgesLaw`.** -/
theorem saAgesLawOf_const [Nonempty ι] (d : ι → ℝ) :
    saAgesLawOf (fun _ => lam) (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho)
      rho rem d = fbdAgesLaw lam mu psi rho rem d := rfl

end Constant

/-! ### The mass, for functions of age -/

section Generic

variable {lamF psiF p0 g : ℝ → ℝ} {rho rem : ℝ}

/-- `saHeightsOf` is jointly measurable in the origin and the heights. -/
theorem measurable_saHeightsOf_joint (hl : Measurable lamF) (hg : Measurable g) (A : Finset ι)
    (τ : RankedTree ι) :
    Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) => saHeightsOf lamF g q.1 A τ q.2 := by
  have e : (fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) => saHeightsOf lamF g q.1 A τ q.2)
      = ((⋂ j, {q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) | q.2 j < q.1}) ∩
          Prod.snd ⁻¹' posIncr _).indicator fun q => ENNReal.ofReal (g q.1) *
        ∏ j : Fin (Fintype.card ι - 1), if j.val ∈ A.image (parentRank τ) then 1
          else ENNReal.ofReal (lamF (q.2 j) * g (q.2 j)) := by
    funext q
    by_cases hq : q.2 ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < q.1} ∩ posIncr _
    · rw [saHeightsOf, indicator_of_mem hq]
      refine Eq.symm (indicator_of_mem ?_ _)
      exact ⟨mem_iInter.2 hq.1, hq.2⟩
    · rw [saHeightsOf, indicator_of_notMem hq]
      refine Eq.symm (indicator_of_notMem ?_ _)
      exact fun h => hq ⟨mem_iInter.1 h.1, h.2⟩
  rw [e]
  refine Measurable.indicator (Measurable.mul ?_ (Finset.measurable_prod _ fun j _ => ?_)) ?_
  · exact ENNReal.measurable_ofReal.comp (hg.comp measurable_fst)
  · split_ifs
    · exact measurable_const
    · have hj : Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) => q.2 j :=
        (measurable_pi_apply j).comp measurable_snd
      exact ENNReal.measurable_ofReal.comp ((hl.comp hj).mul (hg.comp hj))
  · exact (MeasurableSet.iInter fun j => measurableSet_lt
      ((measurable_pi_apply j).comp measurable_snd) measurable_fst).inter
      (measurable_snd (measurableSet_posIncr _))

/-- `saDensOf` is jointly measurable in the origin and the tree. -/
theorem measurable_saDensOf_origin (hl : Measurable lamF) (hg : Measurable g) (d : ι → ℝ) :
    Measurable fun q : ℝ × SATree ι => saDensOf lamF psiF p0 g rho rem q.1 d q.2 := by
  refine measurable_param_saTree fun A => ?_
  simp only [saDensOf]
  exact measurable_rankTreeDens_param (g := fun (T : ℝ) τ x =>
    saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g T A τ x)
    fun τ => measurable_const.mul (measurable_saHeightsOf_joint hl hg A τ)

variable [Nonempty ι]

theorem measurable_saAgesDensOf_joint (hl : Measurable lamF) (hg : Measurable g) (d : ι → ℝ) :
    Measurable fun q : ℝ × SATree ι => (originsAbove d).indicator
      (fun T => saDensOf lamF psiF p0 g rho rem T d q.2) q.1 := by
  have e : (fun q : ℝ × SATree ι => (originsAbove d).indicator
        (fun T => saDensOf lamF psiF p0 g rho rem T d q.2) q.1)
      = (Prod.fst ⁻¹' originsAbove d).indicator
        fun q => saDensOf lamF psiF p0 g rho rem q.1 d q.2 := by
    funext q; rfl
  rw [e]
  exact (measurable_saDensOf_origin hl hg d).indicator
    (measurable_fst (measurableSet_originsAbove d))

theorem measurable_saAgesDensOf (hl : Measurable lamF) (hg : Measurable g) (d : ι → ℝ) :
    Measurable (saAgesDensOf lamF psiF p0 g rho rem d) :=
  (measurable_saAgesDensOf_joint hl hg d).lintegral_prod_left'

/-- **Integrals against the measure, the origin integrated out**:
`∫ φ ∂saAgesMeasureOf d = ∫_{T > 0} 1{d ∈ [0, T]^ι} ∫ φ ∂saMeasureOf T d dT`. -/
theorem lintegral_saAgesMeasureOf (hl : Measurable lamF) (hg : Measurable g) (d : ι → ℝ)
    {φ : SATree ι → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t, φ t ∂saAgesMeasureOf lamF psiF p0 g rho rem d
      = ∫⁻ T in Ioi 0, (originsAbove d).indicator
          (fun T => ∫⁻ t, φ t ∂saMeasureOf lamF psiF p0 g rho rem T d) T := by
  have hJ := measurable_saAgesDensOf_joint (psiF := psiF) (p0 := p0) (rho := rho) (rem := rem)
    hl hg d
  rw [saAgesMeasureOf, lintegral_withDensity_eq_lintegral_mul _ (measurable_saAgesDensOf hl hg d)
    hφ]
  simp only [Pi.mul_apply, saAgesDensOf]
  have hm : Measurable fun q : SATree ι × ℝ => (originsAbove d).indicator
      (fun T => saDensOf lamF psiF p0 g rho rem T d q.1) q.2 * φ q.1 :=
    (hJ.comp measurable_swap).mul (hφ.comp measurable_fst)
  calc ∫⁻ p, (∫⁻ T in Ioi 0, (originsAbove d).indicator
          (fun T => saDensOf lamF psiF p0 g rho rem T d p) T) * φ p ∂saRef d
      = ∫⁻ p, (∫⁻ T in Ioi 0, (originsAbove d).indicator
          (fun T => saDensOf lamF psiF p0 g rho rem T d p) T * φ p) ∂saRef d := by
        refine lintegral_congr fun p => ?_
        exact (lintegral_mul_const (f := fun T => (originsAbove d).indicator
          (fun T => saDensOf lamF psiF p0 g rho rem T d p) T) _
          (hJ.comp (measurable_id.prodMk measurable_const))).symm
    _ = ∫⁻ T in Ioi 0, ∫⁻ p, (originsAbove d).indicator
          (fun T => saDensOf lamF psiF p0 g rho rem T d p) T * φ p ∂saRef d :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun T => ?_
        by_cases hT : T ∈ originsAbove d
        · simp only [indicator_of_mem hT]
          rw [saMeasureOf, lintegral_withDensity_eq_lintegral_mul _ (measurable_saDensOf hl hg d)
            hφ]
          rfl
        · simp only [indicator_of_notMem hT, zero_mul, lintegral_zero]

/-- The mass is the integral over the origin of the mass given the origin. -/
theorem saAgesNormOf_eq (hl : Measurable lamF) (hg : Measurable g) (d : ι → ℝ) :
    saAgesNormOf lamF psiF p0 g rho rem d
      = ∫⁻ T in Ioi 0, (originsAbove d).indicator
          (fun T => saMeasureOf lamF psiF p0 g rho rem T d univ) T := by
  rw [saAgesNormOf, ← lintegral_one, lintegral_saAgesMeasureOf hl hg d measurable_const]
  simp only [lintegral_one]

/-- The mass given the origin is measurable in the origin. -/
theorem measurable_saMeasureOf_univ_origin (hl : Measurable lamF) (hg : Measurable g)
    (d : ι → ℝ) : Measurable fun T => saMeasureOf lamF psiF p0 g rho rem T d univ := by
  have e : (fun T => saMeasureOf lamF psiF p0 g rho rem T d univ)
      = fun T => ∫⁻ p, saDensOf lamF psiF p0 g rho rem T d p ∂saRef d := by
    funext T
    rw [saMeasureOf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [e]
  exact ((measurable_saDensOf_origin hl hg d).comp measurable_swap).lintegral_prod_left'

/-- `∫_{T > 0} saHeightsOf T ≤ ∫_{T > 0} g · ∏ⱼ fⱼ(xⱼ)`, `fⱼ = 1` at the parent of an ancestor and
`λ g` on `[0, ∞)` otherwise. -/
theorem lintegral_saHeightsOf_origin_le (hg : Measurable g) (A : Finset ι) (τ : RankedTree ι)
    (x : Fin (Fintype.card ι - 1) → ℝ) :
    ∫⁻ T in Ioi 0, saHeightsOf lamF g T A τ x
      ≤ (∫⁻ T in Ioi 0, ENNReal.ofReal (g T)) *
          ∏ j : Fin (Fintype.card ι - 1), (if j.val ∈ A.image (parentRank τ) then 1
            else (Ici (0 : ℝ)).indicator (fun y => ENNReal.ofReal (lamF y * g y)) (x j)) := by
  have hg' : Measurable fun T => ENNReal.ofReal (g T) := ENNReal.measurable_ofReal.comp hg
  rw [← lintegral_mul_const _ hg']
  refine lintegral_mono fun T => ?_
  unfold saHeightsOf
  by_cases h : x ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _
  · rw [indicator_of_mem h]
    refine mul_le_mul' le_rfl (Finset.prod_le_prod fun j _ => ?_)
    split_ifs
    · exact le_rfl
    · rw [indicator_of_mem (mem_Ici.2 (h.2.2 j).le)]
  · rw [indicator_of_notMem h]; exact bot_le

/-- **The mass with the origin integrated out is finite** when `∫_{T > 0} g` is. -/
theorem saAgesNormOf_ne_top (h : SARateFns lamF g) (hG : ∫⁻ T in Ioi 0, ENNReal.ofReal (g T) ≠ ∞)
    (d : ι → ℝ) : saAgesNormOf lamF psiF p0 g rho rem d ≠ ∞ := by
  classical
  have hlm := h.measurable_lam
  have hgm := h.measurable_g
  obtain ⟨L, hL⟩ := h.lam_le
  set f : Finset ι → RankedTree ι → Fin (Fintype.card ι - 1) → ℝ → ℝ≥0∞ := fun A τ j y =>
    if j.val ∈ A.image (parentRank τ) then 1
      else (Ici (0 : ℝ)).indicator (fun y => ENNReal.ofReal (lamF y * g y)) y
    with hfdef
  have hfm : ∀ A τ j, Measurable (f A τ j) := fun A τ j => by
    simp only [hfdef]
    split_ifs
    · exact measurable_const
    · exact (ENNReal.measurable_ofReal.comp (hlm.mul hgm)).indicator measurableSet_Ici
  have hfin : ∀ A τ j, ∫⁻ y, f A τ j y ∂saCoord d A τ j < ∞ := by
    intro A τ j
    unfold saCoord
    split_ifs with hc
    · rw [lintegral_dirac' _ (hfm A τ j)]
      have hj : j.val ∈ A.image (parentRank τ) := by
        obtain ⟨a, ha, he⟩ := hc; exact Finset.mem_image.2 ⟨a, ha, he⟩
      simp only [hfdef, hj, ↓reduceIte]
      exact ENNReal.one_lt_top
    · have hj : j.val ∉ A.image (parentRank τ) := by
        simp only [Finset.mem_image, not_exists, not_and]
        exact fun a ha he => hc ⟨a, ha, he⟩
      simp only [hfdef, hj, ite_false]
      rw [lintegral_indicator measurableSet_Ici, ← setLIntegral_congr Ioi_ae_eq_Ici]
      calc ∫⁻ y in Ioi 0, ENNReal.ofReal (lamF y * g y)
          ≤ ∫⁻ y in Ioi 0, ENNReal.ofReal L * ENNReal.ofReal (g y) := by
            refine setLIntegral_mono
              (measurable_const.mul (ENNReal.measurable_ofReal.comp hgm)) fun y hy => ?_
            have hy0 := (mem_Ioi.1 hy).le
            rw [← ENNReal.ofReal_mul ((h.lam_pos y hy0).le.trans (hL y hy0))]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (hL y hy0) (h.g_pos y hy0).le)
        _ = ENNReal.ofReal L * ∫⁻ y in Ioi 0, ENNReal.ofReal (g y) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hgm)
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.lt_top
  have hHm : ∀ A τ, Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) =>
      saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g q.1 A τ q.2 := fun A τ =>
    measurable_const.mul (measurable_saHeightsOf_joint hlm hgm A τ)
  rw [saAgesNormOf_eq hlm hgm, ← lt_top_iff_ne_top]
  calc ∫⁻ T in Ioi 0, (originsAbove d).indicator
          (fun T => saMeasureOf lamF psiF p0 g rho rem T d univ) T
      ≤ ∫⁻ T in Ioi 0, ∑ A : Finset ι, ∑ τ : RankedTrees ι, ∫⁻ x,
          saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g T A τ.1 x
            ∂saHeightMeasure d A τ.1 := by
        refine lintegral_mono fun T => (indicator_le_self _ _ T).trans ?_
        rw [saMeasureOf_univ hlm hgm]
        refine Finset.sum_le_sum fun A _ => ?_
        rw [saFiberOf_apply hlm hgm d A MeasurableSet.univ]
        refine Finset.sum_le_sum fun τ _ => ?_
        split_ifs
        · exact setLIntegral_le_lintegral _ _
        · exact bot_le
    _ = ∑ A : Finset ι, ∑ τ : RankedTrees ι, ∫⁻ x, saTaxaOf psiF p0 g rho rem d A *
          (∫⁻ T in Ioi 0, saHeightsOf lamF g T A τ.1 x) ∂saHeightMeasure d A τ.1 := by
        rw [lintegral_finsetSum _ fun A _ => Finset.measurable_sum _ fun τ _ =>
          (hHm A τ.1).lintegral_prod_right']
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [lintegral_finsetSum _ fun τ _ => (hHm A τ.1).lintegral_prod_right']
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [lintegral_lintegral_swap (hHm A τ.1).aemeasurable]
        refine lintegral_congr fun x => ?_
        exact lintegral_const_mul (f := fun T => saHeightsOf lamF g T A τ.1 x) _
          ((measurable_saHeightsOf_joint hlm hgm A τ.1).comp
            (measurable_id.prodMk measurable_const))
    _ ≤ ∑ A : Finset ι, ∑ τ : RankedTrees ι, ∫⁻ x, saTaxaOf psiF p0 g rho rem d A *
          ((∫⁻ T in Ioi 0, ENNReal.ofReal (g T)) * ∏ j, f A τ.1 j (x j))
            ∂saHeightMeasure d A τ.1 := by
        refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun τ _ =>
          lintegral_mono fun x => mul_le_mul_right ?_ _
        exact lintegral_saHeightsOf_origin_le hgm A τ.1 x
    _ < ∞ := by
        refine ENNReal.sum_lt_top.2 fun A _ => ENNReal.sum_lt_top.2 fun τ _ => ?_
        have hTx := saTaxaOf_ne_top (psiF := psiF) (p0 := p0) (g := g) (rho := rho) (rem := rem) d A
        rw [lintegral_const_mul' _ _ hTx, lintegral_const_mul' _ _ hG,
          saHeightMeasure, lintegral_pi_prod_fintype _ _ (hfm A τ.1)]
        exact ENNReal.mul_lt_top hTx.lt_top (ENNReal.mul_lt_top hG.lt_top
          (ENNReal.prod_lt_top fun j _ => hfin A τ.1 j))

/-- **The mass with the origin integrated out is positive**, for nonnegative ages that all have a
positive factor. -/
theorem saAgesNormOf_pos (h : SARateFns lamF g) {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (htip : ∀ i, 0 < saTipOf psiF p0 g rho rem (d i)) :
    0 < saAgesNormOf lamF psiF p0 g rho rem d := by
  set M : ℝ := 1 + ∑ i, d i with hMdef
  have hdM : ∀ i, d i < M := fun i => by
    have := Finset.single_le_sum (f := d) (fun j _ => hd0 j) (Finset.mem_univ i)
    rw [hMdef]; linarith
  have hM : 0 < M := (hd0 (Classical.arbitrary ι)).trans_lt (hdM _)
  have hm : Measurable fun T => (originsAbove d).indicator
      (fun T => saMeasureOf lamF psiF p0 g rho rem T d univ) T :=
    (measurable_saMeasureOf_univ_origin h.measurable_lam h.measurable_g d).indicator
      (measurableSet_originsAbove d)
  rw [saAgesNormOf_eq h.measurable_lam h.measurable_g, setLIntegral_pos_iff hm]
  refine lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top)
    (measure_mono fun T (hT : T ∈ Ioi M) => ?_)
  have hTO : T ∈ originsAbove d := fun i _ => ⟨hd0 i, ((hdM i).trans hT).le⟩
  refine ⟨?_, hM.trans hT⟩
  rw [Function.mem_support, indicator_of_mem hTO]
  exact saMeasureOf_univ_ne_zero h hd0 (fun i => (hdM i).trans hT) htip

/-- **The law given the taxa and the ages, the origin integrated out, is a probability measure**
when its mass is positive and `∫_{T > 0} g` is finite. -/
theorem isProbabilityMeasure_saAgesLawOf (h : SARateFns lamF g)
    (hG : ∫⁻ T in Ioi 0, ENNReal.ofReal (g T) ≠ ∞) {d : ι → ℝ}
    (hpos : 0 < saAgesNormOf lamF psiF p0 g rho rem d) :
    IsProbabilityMeasure (saAgesLawOf lamF psiF p0 g rho rem d) :=
  ⟨by rw [saAgesLawOf, smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hpos.ne' (saAgesNormOf_ne_top h hG d)⟩

/-- **The law has the density `saAgesDensOf d` over the total mass**, with respect to `saRef d`. -/
theorem saAgesLawOf_eq_withDensity (hl : Measurable lamF) (hg : Measurable g) (d : ι → ℝ) :
    saAgesLawOf lamF psiF p0 g rho rem d = (saRef d).withDensity
      ((saAgesNormOf lamF psiF p0 g rho rem d)⁻¹ • saAgesDensOf lamF psiF p0 g rho rem d) := by
  rw [withDensity_smul _ (measurable_saAgesDensOf hl hg d)]
  rfl

end Generic

/-! ### Rates constant within epochs -/

section Epoch

variable {k : ℕ}

section Defs

variable (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho rem : ℝ)

/-- The density of the trees at the ages `d` with rates constant within epochs, the origin
integrated out: `∫_{T > 0} 1{d ∈ [0, T]^ι} epochSaDens T d dT`, with removal probability `r`. -/
noncomputable def epochFbdAgesDens (d : ι → ℝ) : SATree ι → ℝ≥0∞ :=
  saAgesDensOf (epochLam lam c) (epochPsi psi c) (epochP0 lam mu psi c rho)
    (epochG lam mu psi c rho) rho rem d

theorem epochFbdAgesDens_apply (d : ι → ℝ) (p : SATree ι) :
    epochFbdAgesDens lam mu psi c rho rem d p = ∫⁻ T in Ioi 0, (originsAbove d).indicator
      (fun T => epochSaDens lam mu psi c rho rem T d p) T := rfl

variable [Nonempty ι]

theorem measurable_epochFbdAgesDens (d : ι → ℝ) :
    Measurable (epochFbdAgesDens lam mu psi c rho rem d) :=
  measurable_saAgesDensOf (measurable_epochLam lam c) (measurable_epochG lam mu psi c rho) d

/-- The measure on the trees at the ages `d` with rates constant within epochs, the origin
integrated out: `saRef d` with the density `epochFbdAgesDens d`, that is
`∫_{T > 0} 1{d ∈ [0, T]^ι} epochSaMeasure T d dT` (`lintegral_epochFbdAgesMeasure`). -/
noncomputable def epochFbdAgesMeasure (d : ι → ℝ) : Measure (SATree ι) :=
  saAgesMeasureOf (epochLam lam c) (epochPsi psi c) (epochP0 lam mu psi c rho)
    (epochG lam mu psi c rho) rho rem d

/-- The normaliser of the law given the taxa and the ages with rates constant within epochs, the
origin integrated out. -/
noncomputable def epochFbdAgesNorm (d : ι → ℝ) : ℝ≥0∞ :=
  epochFbdAgesMeasure lam mu psi c rho rem d univ

/-- **The fossilized birth-death law with rates constant within epochs, given the taxa and the ages
`d`, the origin integrated out**: `epochFbdAgesMeasure d` divided by its mass. -/
noncomputable def epochFbdAgesLaw (d : ι → ℝ) : Measure (SATree ι) :=
  (epochFbdAgesNorm lam mu psi c rho rem d)⁻¹ • epochFbdAgesMeasure lam mu psi c rho rem d

/-- **Integrals against the measure with rates by epoch, the origin integrated out**:
`∫ φ ∂epochFbdAgesMeasure d = ∫_{T > 0} 1{d ∈ [0, T]^ι} ∫ φ ∂epochSaMeasure T d dT`. -/
theorem lintegral_epochFbdAgesMeasure (d : ι → ℝ) {φ : SATree ι → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t, φ t ∂epochFbdAgesMeasure lam mu psi c rho rem d
      = ∫⁻ T in Ioi 0, (originsAbove d).indicator
          (fun T => ∫⁻ t, φ t ∂epochSaMeasure lam mu psi c rho rem T d) T :=
  lintegral_saAgesMeasureOf (measurable_epochLam lam c) (measurable_epochG lam mu psi c rho) d hφ

/-- The normaliser is the integral over the origin of the normaliser given the origin. -/
theorem epochFbdAgesNorm_eq (d : ι → ℝ) :
    epochFbdAgesNorm lam mu psi c rho rem d = ∫⁻ T in Ioi 0, (originsAbove d).indicator
      (fun T => epochSaMeasure lam mu psi c rho rem T d univ) T :=
  saAgesNormOf_eq (measurable_epochLam lam c) (measurable_epochG lam mu psi c rho) d

/-- **The law has the density `epochFbdAgesDens d` over the normaliser**, with respect to
`saRef d`. -/
theorem epochFbdAgesLaw_eq_withDensity (d : ι → ℝ) :
    epochFbdAgesLaw lam mu psi c rho rem d = (saRef d).withDensity
      ((epochFbdAgesNorm lam mu psi c rho rem d)⁻¹ • epochFbdAgesDens lam mu psi c rho rem d) :=
  saAgesLawOf_eq_withDensity (measurable_epochLam lam c) (measurable_epochG lam mu psi c rho) d

end Defs

section Mass

variable {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho rem : ℝ}

/-- `∫_{T > t} g` is `epochGTail t`, as an integral in `[0, ∞]`. -/
theorem lintegral_epochG_Ioi (h : EpochRates lam mu psi c rho) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ T in Ioi t, ENNReal.ofReal (epochG lam mu psi c rho T)
      = ENNReal.ofReal (epochGTail lam mu psi c rho t) := by
  rw [← integral_epochG_Ioi h ht, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_epochG_Ioi h ht) (ae_restrict_of_forall_mem measurableSet_Ioi
      fun T hT => (epochG_pos h (ht.trans (mem_Ioi.1 hT).le)).le)]

variable [Nonempty ι]

/-- **The normaliser is finite**, for all ages: the rates of the oldest epoch make `g` integrable
at infinity. -/
theorem epochFbdAgesNorm_ne_top (h : EpochRates lam mu psi c rho) (d : ι → ℝ) :
    epochFbdAgesNorm lam mu psi c rho rem d ≠ ∞ :=
  saAgesNormOf_ne_top h.saRateFns
    (by rw [lintegral_epochG_Ioi h le_rfl]; exact ENNReal.ofReal_ne_top) d

/-- **The normaliser is positive**, for nonnegative ages, all positive when `ρ = 0`. -/
theorem epochFbdAgesNorm_pos (h : EpochRates lam mu psi c rho) (hr0 : 0 ≤ rem) {d : ι → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hρ : rho = 0 → ∀ i, 0 < d i) :
    0 < epochFbdAgesNorm lam mu psi c rho rem d :=
  saAgesNormOf_pos h.saRateFns hd0 fun i => epochSaTip_pos h hr0 (hd0 i) fun e => hρ e i

/-- **The fossilized birth-death law with rates constant within epochs, given the taxa and the ages,
the origin integrated out, is a probability measure**, for nonnegative ages, all positive when
`ρ = 0`. -/
theorem isProbabilityMeasure_epochFbdAgesLaw (h : EpochRates lam mu psi c rho) (hr0 : 0 ≤ rem)
    {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hρ : rho = 0 → ∀ i, 0 < d i) :
    IsProbabilityMeasure (epochFbdAgesLaw lam mu psi c rho rem d) :=
  ⟨by rw [epochFbdAgesLaw, smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (epochFbdAgesNorm_pos h hr0 hd0 hρ).ne'
        (epochFbdAgesNorm_ne_top h d)⟩

end Mass

/-! ### Constant rates as a special case -/

section One

variable (lam mu psi : Fin 1 → ℝ) (c : Fin 0 → ℝ) (rho rem : ℝ)

/-- With one epoch the density is `fbdAgesDens`. -/
theorem epochFbdAgesDens_one (d : ι → ℝ) : epochFbdAgesDens lam mu psi c rho rem d
    = fbdAgesDens (lam 0) (mu 0) (psi 0) rho rem d := by
  rw [epochFbdAgesDens, epochP0_one, epochG_one, epochLam_one, epochPsi_one, saAgesDensOf_const]

/-- With one epoch the normaliser is `fbdAgesNorm`. -/
theorem epochFbdAgesNorm_one [Nonempty ι] (d : ι → ℝ) : epochFbdAgesNorm lam mu psi c rho rem d
    = fbdAgesNorm (lam 0) (mu 0) (psi 0) rho rem d := by
  rw [epochFbdAgesNorm, epochFbdAgesMeasure, epochP0_one, epochG_one, epochLam_one, epochPsi_one]
  rfl

/-- **With one epoch the law is `fbdAgesLaw`.** -/
theorem epochFbdAgesLaw_one [Nonempty ι] (d : ι → ℝ) : epochFbdAgesLaw lam mu psi c rho rem d
    = fbdAgesLaw (lam 0) (mu 0) (psi 0) rho rem d := by
  rw [epochFbdAgesLaw, epochFbdAgesNorm_one, epochFbdAgesMeasure, epochP0_one, epochG_one,
    epochLam_one, epochPsi_one]
  rfl

end One

section Const

variable {c : Fin k → ℝ} {rho rem l m p : ℝ}
  (h : EpochRates (fun _ => l) (fun _ => m) (fun _ => p) c rho)
include h

/-- With the same rates in every epoch the normaliser is `fbdAgesNorm`. -/
theorem epochFbdAgesNorm_const [Nonempty ι] (d : ι → ℝ) :
    epochFbdAgesNorm (fun _ => l) (fun _ => m) (fun _ => p) c rho rem d
      = fbdAgesNorm l m p rho rem d := by
  rw [epochFbdAgesNorm, epochFbdAgesMeasure, funext (epochP0_const h), funext (epochG_const h)]
  rfl

/-- **With the same rates in every epoch the law is `fbdAgesLaw`.** -/
theorem epochFbdAgesLaw_const [Nonempty ι] (d : ι → ℝ) :
    epochFbdAgesLaw (fun _ => l) (fun _ => m) (fun _ => p) c rho rem d
      = fbdAgesLaw l m p rho rem d := by
  rw [epochFbdAgesLaw, epochFbdAgesNorm_const h, epochFbdAgesMeasure, funext (epochP0_const h),
    funext (epochG_const h)]
  rfl

end Const

end Epoch

end PhyloLean
