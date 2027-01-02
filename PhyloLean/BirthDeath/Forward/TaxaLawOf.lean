import PhyloLean.BirthDeath.Forward.TaxaMassOf
import PhyloLean.BirthDeath.Forward.FBDTaxaOrigin
import PhyloLean.BirthDeath.Forward.RootAgesKernelSA

/-!
# A law of the taxa and a tree prior from one density

Given for each vector `d` of ages of `n` taxa a finite measure `κ d` on sampled-ancestor trees,
measurable in the ages (`AgesFamily`), `2^{n-1}/n! · κ d` against `δ₀ + Leb` on each age in `[0, T]`
is a measure of the ages and the tree, and, over the number of taxa, of the taxa and the tree
(`sampleMeasure`). The measure of the taxa alone (`taxaMeasure`) has the density
`2^{n-1}/n! · κ d univ`, and both have the same mass. Divided by it they are the law of the taxa and
the tree (`sampleLaw`) and the law of the taxa (`taxaLaw`), probability measures when the mass is
neither `0` nor `∞`, and **the first is the second composed with the normalised `κ d`, the tree
prior** (`lintegral_sampleLaw`). The fossilized birth-death densities for functions of age are such
families (`measurable_lintegral_saMeasureOf`, `measurable_lintegral_saRootMeasureOf`) (#112).

A value of the taxa is a number `n` and an age for each of `n + m` labelled taxa, `m = 1` given an
origin and `m = 2` given a root age.

| Object | Meaning |
|---|---|
| `AgesFamily κ` | `κ d` is finite, and its integrals are measurable in the ages |
| `taxaPart`, `samplePart` | the measures at a given number of taxa |
| `taxaMeasure`, `sampleMeasure` | the measures of the taxa, and of the taxa and the tree |
| `taxaLaw`, `sampleLaw` | **the same divided by the mass of the taxa** |

| Theorem | Statement |
|---|---|
| `measurable_lintegral_saMeasureOf`, `measurable_lintegral_saRootMeasureOf` | the fossilized birth-death measures are measurable in the ages |
| `isProbabilityMeasure_taxaLaw`, `isProbabilityMeasure_sampleLaw` | probability measures, for a mass that is positive and finite |
| `lintegral_sampleLaw` | **the law of the taxa and the tree is the law of the taxa composed with the tree prior** |
| `ae_taxaLaw_isProbabilityMeasure` | at almost every taxa the tree prior is a probability measure |
| `ae_taxaLaw` | almost surely the ages are in `[0, T)`, and distinct before the present |
| `taxaLaw_eq_withDensity` | the density of the law of the taxa |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lamF psiF p0 g : ℝ → ℝ} {rho rem : ℝ}

/-! ### Measurability in the sampling ages -/

section Ages

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem measurable_saTipOf (hpsi : Measurable psiF) (hp0 : Measurable p0) (hg : Measurable g) :
    Measurable (saTipOf psiF p0 g rho rem) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    ((hpsi.mul (measurable_const.add (measurable_const.mul hp0))).div hg)

theorem measurable_saTaxaOf (hpsi : Measurable psiF) (hp0 : Measurable p0) (hg : Measurable g)
    (A : Finset ι) : Measurable fun d : ι → ℝ => saTaxaOf psiF p0 g rho rem d A := by
  unfold saTaxaOf
  refine Finset.measurable_prod _ fun i _ => ?_
  split_ifs
  · exact (((hpsi.comp (measurable_pi_apply i)).mul_const _).div_const _).ennreal_ofReal
  · exact ((measurable_saTipOf hpsi hp0 hg).comp (measurable_pi_apply i)).ennreal_ofReal

/-- The heights valid for the sampling ages are a measurable set, jointly in both. -/
theorem measurableSet_validHeights_ages (A : Finset ι) (τ : RankedTree ι) :
    MeasurableSet {z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) |
      z.2 ∈ validHeights (saTimes z.1 A) τ} :=
  ((measurable_genOf_saTimes A τ) (measurableSet_rankedOfGen_eq_some τ)).inter
    (measurableSet_eq_fun ((measurable_rankHeights _).comp (measurable_genOf_saTimes A τ))
      measurable_snd)

variable (lamF psiF p0 g rho rem) in
/-- The integrand of `saMeasureOf T d` for the ancestors `A` and the ranked tree `τ`, as a function
of the sampling ages and the heights. -/
noncomputable def saIntegrandOf (T : ℝ) (F : (ι → ℝ) × SATree ι → ℝ≥0∞) (A : Finset ι)
    (τ : RankedTree ι) (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) : ℝ≥0∞ :=
  {z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) | z.2 ∈ validHeights (saTimes z.1 A) τ}.indicator
    (fun z => saTaxaOf psiF p0 g rho rem z.1 A * saHeightsOf lamF g T A τ z.2 *
      F (z.1, (A, treeOfHeights (saTimes z.1 A) τ z.2))) z

theorem measurable_saIntegrandOf (hl : Measurable lamF) (hpsi : Measurable psiF)
    (hp0 : Measurable p0) (hg : Measurable g) (T : ℝ) {F : (ι → ℝ) × SATree ι → ℝ≥0∞}
    (hF : Measurable F) (A : Finset ι) (τ : RankedTree ι) :
    Measurable (saIntegrandOf lamF psiF p0 g rho rem T F A τ) := by
  refine Measurable.indicator ((((measurable_saTaxaOf hpsi hp0 hg A).comp measurable_fst).mul
    ((measurable_saHeightsOf hl hg A τ).comp measurable_snd)).mul
      (hF.comp (measurable_fst.prodMk (measurable_const.prodMk ?_))))
    (measurableSet_validHeights_ages A τ)
  exact measurable_treeOfGen.comp (measurable_genOf_saTimes A τ)

open Classical in
/-- **The integral against `saMeasureOf T d`**, ancestor set by ancestor set and ranked tree by
ranked tree, against reference measures on the heights that do not depend on the ages. -/
theorem lintegral_saMeasureOf (hl : Measurable lamF) (hpsi : Measurable psiF)
    (hp0 : Measurable p0) (hg : Measurable g) (T : ℝ) {F : (ι → ℝ) × SATree ι → ℝ≥0∞}
    (hF : Measurable F) (d : ι → ℝ) :
    ∫⁻ t, F (d, t) ∂saMeasureOf lamF psiF p0 g rho rem T d
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ∫⁻ x, saIntegrandOf lamF psiF p0 g rho rem T F A τ.1 (d, saFill τ.1 A A d x)
            ∂Measure.pi (saHeightRef τ.1 A) else 0 := by
  have hd := measurable_saDensOf (psiF := psiF) (p0 := p0) (rho := rho) (rem := rem) (T := T) hl hg d
  have hφ : Measurable fun t => F (d, t) := hF.comp measurable_prodMk_left
  rw [saMeasureOf, lintegral_withDensity_eq_lintegral_mul _ hd hφ, saRef, lintegral_sum_measure,
    tsum_fintype]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [lintegral_map (hd.mul hφ) measurable_prodMk_left, saFiberRef, lintegral_sum_measure,
    tsum_fintype]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs with hτ
  · rw [← lintegral_saHeightMeasure_eq τ.1 A d
        (F := fun x => saIntegrandOf lamF psiF p0 g rho rem T F A τ.1 (d, x))
        ((measurable_saIntegrandOf hl hpsi hp0 hg T hF A τ.1).comp measurable_prodMk_left),
      lintegral_map (f := fun a => (saDensOf lamF psiF p0 g rho rem T d * fun t => F (d, t)) (A, a))
        ((hd.mul hφ).comp measurable_prodMk_left) (measurable_treeOfHeights _ τ.1),
      ← lintegral_indicator (measurableSet_validHeights _ τ.1)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ validHeights (saTimes d A) τ.1
    · rw [indicator_of_mem hx, saIntegrandOf, indicator_of_mem (by exact hx), Pi.mul_apply, saDensOf]
      simp only
      rw [rankTreeDens_treeOfHeights
        (g := fun τ x => saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g T A τ x) τ hx]
    · rw [indicator_of_notMem hx, saIntegrandOf, indicator_of_notMem (by exact hx)]
  · simp

/-- Integrals against `saMeasureOf T d` are measurable in the sampling ages `d`. -/
theorem measurable_lintegral_saMeasureOf (hl : Measurable lamF) (hpsi : Measurable psiF)
    (hp0 : Measurable p0) (hg : Measurable g) (T : ℝ) {F : (ι → ℝ) × SATree ι → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable fun d => ∫⁻ t, F (d, t) ∂saMeasureOf lamF psiF p0 g rho rem T d := by
  classical
  simp_rw [lintegral_saMeasureOf hl hpsi hp0 hg T hF]
  refine Finset.measurable_sum _ fun A _ => Finset.measurable_sum _ fun τ _ => ?_
  split_ifs
  · exact Measurable.lintegral_prod_right'
      (f := fun z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) =>
        saIntegrandOf lamF psiF p0 g rho rem T F A τ.1 (z.1, saFill τ.1 A A z.1 z.2))
      ((measurable_saIntegrandOf hl hpsi hp0 hg T hF A τ.1).comp
        (measurable_fst.prodMk (measurable_saFill τ.1 A A)))
  · exact measurable_const

/-- Integrals against `saRootMeasureOf d R` are measurable in the sampling ages `d`. -/
theorem measurable_lintegral_saRootMeasureOf (hn : 2 ≤ Fintype.card ι) (hl : Measurable lamF)
    (hpsi : Measurable psiF) (hp0 : Measurable p0) (hg : Measurable g) (R : ℝ)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun d => ∫⁻ t, F (d, t) ∂saRootMeasureOf lamF psiF p0 g rho rem d R := by
  classical
  have e : (fun d => ∫⁻ t, F (d, t) ∂saRootMeasureOf lamF psiF p0 g rho rem d R)
      = fun d => ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          ∫⁻ y, saRootDensOf lamF psiF p0 g rho rem d A τ.1 R y * F (d, saTreeOfRoot d A τ.1 R y)
            ∂saRootHeightMeasure d A τ.1
        else 0 := by
    funext d
    have hφ : Measurable fun t => F (d, t) := hF.comp measurable_prodMk_left
    rw [saRootMeasureOf, lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs
    · have hm := measurable_saTreeOfRoot d A τ.1 R
      rw [lintegral_map hφ hm, lintegral_withDensity_eq_lintegral_mul _
        (measurable_saRootDensOf hl hg d A τ.1 R) (g := fun y => F (d, saTreeOfRoot d A τ.1 R y))
        (hφ.comp hm)]
      rfl
    · simp
  rw [e]
  refine Finset.measurable_sum _ fun A _ => Finset.measurable_sum _ fun τ _ => ?_
  split_ifs with hfit
  · refine measurable_lintegral_saRootHeightMeasure hn hfit
      (Ψ := fun z => saRootDensOf lamF psiF p0 g rho rem z.1 A τ.1 R z.2 *
        F (z.1, saTreeOfRoot z.1 A τ.1 R z.2)) (Measurable.mul ?_ (hF.comp (measurable_fst.prodMk
          (measurable_saTreeOfRoot_comp measurable_const measurable_fst measurable_snd A τ.1))))
    have hx : Measurable fun z : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ) =>
        (z.1, rootHeights (ι := ι) R z.2) :=
      measurable_fst.prodMk (measurable_rootHeights.comp (measurable_const.prodMk measurable_snd))
    exact (((measurable_saTaxaOf hpsi hp0 hg A).comp measurable_fst).mul
      ((measurable_saRootHOf hl hg A τ.1).comp measurable_snd)).indicator
        (measurableSet_validHeights_ages A τ.1) |>.comp hx
  · exact measurable_const

end Ages

/-! ### A family of finite measures on trees, by the ages of the taxa -/

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A measure on trees for each vector of ages, finite, and measurable in the ages. -/
structure AgesFamily (κ : (ι → ℝ) → Measure (SATree ι)) : Prop where
  ne_top : ∀ d, κ d univ ≠ ∞
  measurable_lintegral : ∀ {F : (ι → ℝ) × SATree ι → ℝ≥0∞}, Measurable F →
    Measurable fun d => ∫⁻ t, F (d, t) ∂κ d

/-- The measure of the ages of the taxa `ι`, labelled uniformly at random: the density
`2^{n-1}/n! · κ d univ` on `[0, T]ⁿ`, against `δ₀ + Leb` on each age. -/
noncomputable def taxaPart (T : ℝ) (κ : (ι → ℝ) → Measure (SATree ι)) : Measure (ι → ℝ) :=
  orientConst ι • (Measure.pi fun _ : ι => taxaRef T).withDensity fun d => κ d univ

/-- The measure of the ages of the taxa `ι` and the tree: the ages against `δ₀ + Leb` on `[0, T]`,
and the tree against `2^{n-1}/n! · κ d`. -/
noncomputable def samplePart (T : ℝ) (κ : (ι → ℝ) → Measure (SATree ι)) :
    Measure ((ι → ℝ) × SATree ι) :=
  orientConst ι • (Measure.pi fun _ : ι => taxaRef T).bind fun d => (κ d).map (Prod.mk d)

variable {κ : (ι → ℝ) → Measure (SATree ι)} {T : ℝ}

theorem AgesFamily.measurable_univ (hκ : AgesFamily κ) : Measurable fun d => κ d univ := by
  have h := hκ.measurable_lintegral (F := fun _ => 1) measurable_const
  simpa only [lintegral_one] using h

theorem lintegral_taxaPart (hκ : AgesFamily κ) {G : (ι → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ d, G d ∂taxaPart T κ
      = orientConst ι * ∫⁻ d, κ d univ * G d ∂Measure.pi fun _ : ι => taxaRef T := by
  rw [taxaPart, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ hκ.measurable_univ hG]
  rfl

theorem taxaPart_univ : taxaPart T κ univ
    = orientConst ι * ∫⁻ d, κ d univ ∂Measure.pi fun _ : ι => taxaRef T := by
  rw [taxaPart, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul]

theorem lintegral_samplePart (hκ : AgesFamily κ) {F : (ι → ℝ) × SATree ι → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ p, F p ∂samplePart T κ
      = orientConst ι * ∫⁻ d, ∫⁻ t, F (d, t) ∂κ d ∂Measure.pi fun _ : ι => taxaRef T := by
  have hm : Measurable fun d => (κ d).map (Prod.mk d) := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have h := hκ.measurable_lintegral (F := S.indicator 1) (measurable_one.indicator hS)
    have e : (fun d => (κ d).map (Prod.mk d) S)
        = fun d => ∫⁻ t, S.indicator (1 : (ι → ℝ) × SATree ι → ℝ≥0∞) (d, t) ∂κ d := by
      funext d
      rw [Measure.map_apply measurable_prodMk_left hS,
        ← lintegral_indicator_one (measurable_prodMk_left hS)]
      rfl
    rw [e]; exact h
  rw [samplePart, lintegral_smul_measure, smul_eq_mul,
    Measure.lintegral_bind hm.aemeasurable hF.aemeasurable]
  exact congrArg _ (lintegral_congr fun d => lintegral_map hF measurable_prodMk_left)

/-- **The ages and the tree are the ages composed with the normalised law of the tree.** -/
theorem lintegral_samplePart_eq (hκ : AgesFamily κ) {F : (ι → ℝ) × SATree ι → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ p, F p ∂samplePart T κ
      = ∫⁻ d, ∫⁻ t, F (d, t) ∂((κ d univ)⁻¹ • κ d) ∂taxaPart T κ := by
  have h1 : Measurable fun d => (κ d univ)⁻¹ * ∫⁻ t, F (d, t) ∂κ d :=
    hκ.measurable_univ.inv.mul (hκ.measurable_lintegral hF)
  simp only [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_samplePart hκ hF, lintegral_taxaPart hκ h1]
  refine congrArg _ (lintegral_congr fun d => ?_)
  by_cases h0 : κ d univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h0]; simp
  · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (hκ.ne_top d), one_mul]

end Family

/-! ### The number of taxa and their ages -/

section Taxa

variable {m : ℕ} [∀ n, Nonempty (Fin (n + m))] {T : ℝ}
  (κ : ∀ n : ℕ, (Fin (n + m) → ℝ) → Measure (SATree (Fin (n + m))))

/-- The measure of the taxa, their number `n + m` and their ages. -/
noncomputable def taxaMeasure (T : ℝ) : Measure (Σ n : ℕ, Fin (n + m) → ℝ) :=
  Measure.sum fun n => (taxaPart T (κ n)).map (Sigma.mk n)

/-- The measure of the taxa, their number `n + m` and their ages, and the tree. -/
noncomputable def sampleMeasure (T : ℝ) :
    Measure (Σ n : ℕ, (Fin (n + m) → ℝ) × SATree (Fin (n + m))) :=
  Measure.sum fun n => (samplePart T (κ n)).map (Sigma.mk n)

/-- The measure of the taxa, divided by its mass. -/
noncomputable def taxaLaw (T : ℝ) : Measure (Σ n : ℕ, Fin (n + m) → ℝ) :=
  (taxaMeasure κ T univ)⁻¹ • taxaMeasure κ T

/-- The measure of the taxa and the tree, divided by the same mass. -/
noncomputable def sampleLaw (T : ℝ) :
    Measure (Σ n : ℕ, (Fin (n + m) → ℝ) × SATree (Fin (n + m))) :=
  (taxaMeasure κ T univ)⁻¹ • sampleMeasure κ T

variable {κ}

theorem taxaMeasure_univ : taxaMeasure κ T univ = ∑' n : ℕ, orientConst (Fin (n + m)) *
    ∫⁻ d, κ n d univ ∂Measure.pi fun _ : Fin (n + m) => taxaRef T := by
  rw [taxaMeasure, Measure.sum_apply _ MeasurableSet.univ]
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply (measurable_sigmaMk' n) MeasurableSet.univ, preimage_univ, taxaPart_univ]

theorem isProbabilityMeasure_taxaLaw (h0 : taxaMeasure κ T univ ≠ 0)
    (h1 : taxaMeasure κ T univ ≠ ∞) : IsProbabilityMeasure (taxaLaw κ T) :=
  ⟨by rw [taxaLaw, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]⟩

/-- **The law of the taxa and the tree is the law of the taxa composed with the law of the tree
given the taxa.** -/
theorem lintegral_sampleLaw (hκ : ∀ n, AgesFamily (κ n))
    {G : (Σ n : ℕ, (Fin (n + m) → ℝ) × SATree (Fin (n + m))) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x, G x ∂sampleLaw κ T
      = ∫⁻ x, ∫⁻ t, G ⟨x.1, (x.2, t)⟩ ∂((κ x.1 x.2 univ)⁻¹ • κ x.1 x.2) ∂taxaLaw κ T := by
  rw [sampleLaw, taxaLaw, lintegral_smul_measure, lintegral_smul_measure, sampleMeasure,
    taxaMeasure, lintegral_sum_measure, lintegral_sum_measure]
  refine congrArg _ (tsum_congr fun n => ?_)
  rw [(measurableEmbedding_sigmaMk n).lintegral_map, (measurableEmbedding_sigmaMk n).lintegral_map]
  exact lintegral_samplePart_eq (hκ n) (F := fun p => G ⟨n, p⟩) (hG.comp (measurable_sigmaMk' n))

theorem sampleMeasure_univ (hκ : ∀ n, AgesFamily (κ n)) :
    sampleMeasure κ T univ = taxaMeasure κ T univ := by
  rw [taxaMeasure_univ, sampleMeasure, Measure.sum_apply _ MeasurableSet.univ]
  refine tsum_congr fun n => ?_
  have h := lintegral_samplePart (T := T) (hκ n) (F := fun _ => 1) measurable_const
  simp only [lintegral_one] at h
  rw [Measure.map_apply (measurable_sigmaMk' n) MeasurableSet.univ, preimage_univ, h]

theorem isProbabilityMeasure_sampleLaw (hκ : ∀ n, AgesFamily (κ n))
    (h0 : taxaMeasure κ T univ ≠ 0) (h1 : taxaMeasure κ T univ ≠ ∞) :
    IsProbabilityMeasure (sampleLaw κ T) :=
  ⟨by rw [sampleLaw, smul_apply, smul_eq_mul, sampleMeasure_univ hκ,
    ENNReal.inv_mul_cancel h0 h1]⟩

/-- Almost surely the ages are in `[0, T]`, below `T`, and distinct before the present. -/
theorem ae_taxaLaw (hT : 0 < T) : ∀ᵐ x ∂taxaLaw κ T, (∀ i, x.2 i ∈ Icc 0 T) ∧ (∀ i, x.2 i < T) ∧
    ∀ i j, x.2 i = x.2 j → x.2 i ≠ 0 → i = j := by
  refine Measure.ae_smul_measure ?_ _
  rw [taxaMeasure, Measure.ae_sum_iff]
  intro n
  rw [(measurableEmbedding_sigmaMk n).ae_map_iff]
  exact Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le
    (ae_ages (ι := Fin (n + m)) hT)) _

/-- Almost surely the tree given the taxa has a law: the mass divided by is positive. -/
theorem ae_taxaLaw_isProbabilityMeasure (hκ : ∀ n, AgesFamily (κ n)) :
    ∀ᵐ x ∂taxaLaw κ T, IsProbabilityMeasure ((κ x.1 x.2 univ)⁻¹ • κ x.1 x.2) := by
  refine Measure.ae_smul_measure ?_ _
  rw [taxaMeasure, Measure.ae_sum_iff]
  intro n
  rw [(measurableEmbedding_sigmaMk n).ae_map_iff]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_withDensity_iff (hκ n).measurable_univ]
  exact Filter.Eventually.of_forall fun d h0 =>
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 ((hκ n).ne_top d)]⟩

/-- **The density of the law of the taxa**: at `n` taxa, `2^{n-1}/n! · κ d univ` divided by the mass,
against `δ₀ + Leb` on `[0, T]` for each age. -/
theorem taxaLaw_eq_withDensity (hκ : ∀ n, AgesFamily (κ n)) :
    taxaLaw κ T = Measure.sum fun n : ℕ => ((Measure.pi fun _ : Fin (n + m) => taxaRef T).withDensity
      fun d => orientConst (Fin (n + m)) * κ n d univ / taxaMeasure κ T univ).map (Sigma.mk n) := by
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  rw [taxaLaw, lintegral_smul_measure, lintegral_sum_measure]
  nth_rw 2 [taxaMeasure]
  rw [lintegral_sum_measure, smul_eq_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hGn : Measurable fun d : Fin (n + m) → ℝ => G ⟨n, d⟩ := hG.comp (measurable_sigmaMk' n)
  have hU := (hκ n).measurable_univ
  have hD : Measurable fun d => orientConst (Fin (n + m)) * κ n d univ / taxaMeasure κ T univ :=
    (hU.const_mul _).div_const _
  rw [(measurableEmbedding_sigmaMk n).lintegral_map, (measurableEmbedding_sigmaMk n).lintegral_map,
    lintegral_taxaPart (hκ n) hGn, lintegral_withDensity_eq_lintegral_mul _ hD hGn, ← mul_assoc]
  refine (lintegral_const_mul _ (show Measurable fun d => κ n d univ * G ⟨n, d⟩ from
    hU.mul hGn)).symm.trans (lintegral_congr fun d => ?_)
  rw [Pi.mul_apply, div_eq_mul_inv]
  ring

end Taxa

end PhyloLean
