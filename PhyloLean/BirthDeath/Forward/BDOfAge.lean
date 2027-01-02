import PhyloLean.BirthDeath.Forward.EpochAgesCPP
import PhyloLean.BirthDeath.Forward.EpochFBDGivenAges
import PhyloLean.BirthDeath.Forward.BDTaxaOrigin
import PhyloLean.BirthDeath.Forward.OrientedSALaws

/-!
# Birth-death priors for rates that depend on the age, all taxa at the present

The laws of a time-tree whose taxa are all at the present, for a birth rate `λ` and a function `g`
of the age, with `u(t) = ∫₀ᵗ λ g` (`SARateFns`, `SAClock`): given the origin, given the root age,
and with the origin integrated out. They are on `TimeTree ι`, with the reference measure
`refMeasure 0`, the space of the laws `bdPrior`, `bdRootPrior`, `bdTaxaPrior` of constant rates,
and they are built in the same way: a uniform ranked tree, and node heights independent with the
density `λ g / u(T)` on `(0, T)`.

**The same laws on sampled-ancestor trees.** With every sampling age `0` the laws of
`EpochSampledAncestors` and `EpochFBDGivenAges` for functions of age (`saPriorOf`, `saRootPriorOf`,
`saAgesLawOf`) are these, carried to the trees with no sampled ancestor (`saPriorOf_zero`,
`saRootPriorOf_zero`, `saAgesLawOf_zero`), whatever the serial sampling rate: a sampled ancestor of
age `0` would be a vertex of height `0`, and the vertices have positive heights.

**With the origin integrated out** the weight of the origin `T` is `g(T) u(T)^{n-1}`, which is, up
to a constant factor of `n` and `ρ`, the probability of `n` sampled taxa given the origin when `ψ =
0` (`bdCountW` for constant rates), and the origin is uniform on `(0, ∞)`.

| Object | Meaning |
|---|---|
| `bdDepthOf lamF g u T` | the density `λ g / u(T)` on `(0, T)` |
| `bdPriorOf … T` | **the law given the origin `T`** |
| `bdRootPriorOf … R` | **the law given the root age `R`** |
| `bdOriginGOf … T` | the density of `g(T) u(T)^{n-1} · bdPriorOf T` at the heights |
| `bdTaxaGOf` | its integral over `T` |
| `bdTaxaNormOf ι g u` | `∫_{T > 0} g(T) u(T)^{n-1} dT` |
| `bdTaxaPriorOf … ` | **the law given the taxa only, the origin integrated out** |

| Theorem | Statement |
|---|---|
| `isProbabilityMeasure_bdPriorOf`, `…_bdRootPriorOf` | **probability measures** |
| `isProbabilityMeasure_bdTaxaPriorOf` | **a probability measure** |
| `smul_bdPriorOf` | the density of `g(T) u(T)^{n-1} · bdPriorOf T` |
| `lintegral_bdTaxaPriorOf` | **`bdTaxaPriorOf` is the mixture of `bdPriorOf T` over the origin** |
| `bdTaxaGOf_eq` | its density at the heights: `∏ⱼ λ g(xⱼ) · ∫_R^∞ g` up to the constant |
| `saPriorOf_zero`, `saRootPriorOf_zero` | **the fossilized laws with every age `0`** |
| `saAgesLawOf_zero` | **the same, the origin integrated out** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Definitions -/

section Defs

variable (lamF g u : ℝ → ℝ)

/-- The density of a node height below `T`: `λ(x) g(x) / u(T)` on `(0, T)`. -/
noncomputable def bdDepthOf (T x : ℝ) : ℝ≥0∞ :=
  (Ioo 0 T).indicator (fun x => ENNReal.ofReal (lamF x * g x / u T)) x

/-- **The birth-death prior given the origin `T`, for functions of age**: a uniform ranked tree and
independent node heights with density `bdDepthOf T`. -/
noncomputable def bdPriorOf [Nonempty ι] (T : ℝ) : Measure (TimeTree ι) :=
  iidPrior (bdDepthOf lamF g u T)

/-- **The birth-death prior given the root age `R`, for functions of age.** -/
noncomputable def bdRootPriorOf [Nonempty ι] (R : ℝ) : Measure (TimeTree ι) :=
  rootIidPrior (bdDepthOf lamF g u R) R

/-- The density of `g(T) u(T)^{n-1} · bdPriorOf T` at the heights in order of rank. -/
noncomputable def bdOriginGOf (ι : Type*) [Fintype ι] [DecidableEq ι] (T : ℝ)
    (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  (posIncr (Fintype.card ι - 1)).indicator (fun x => iidConst ι * (ENNReal.ofReal (g T) *
    ∏ j, (Ioo 0 T).indicator (fun y => ENNReal.ofReal (lamF y * g y)) (x j))) x

/-- `bdOriginGOf`, integrated over the origin. -/
noncomputable def bdTaxaGOf (ι : Type*) [Fintype ι] [DecidableEq ι]
    (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  ∫⁻ T in Ioi 0, bdOriginGOf lamF g ι T x

/-- `∫_{T > 0} g(T) u(T)^{n-1} dT`. -/
noncomputable def bdTaxaNormOf (ι : Type*) [Fintype ι] (g u : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ T in Ioi 0, ENNReal.ofReal (g T * u T ^ (Fintype.card ι - 1))

/-- **The birth-death prior given the taxa only, the origin integrated out, for functions of
age.** -/
noncomputable def bdTaxaPriorOf [Nonempty ι] : Measure (TimeTree ι) :=
  (bdTaxaNormOf ι g u)⁻¹ • (refMeasure fun _ : ι => (0 : ℝ)).withDensity
    (rankTreeDens fun _ => bdTaxaGOf lamF g ι)

end Defs

variable {lamF g u : ℝ → ℝ}

theorem SARateFns.measurable_ofReal_g (h : SARateFns lamF g) :
    Measurable fun x => ENNReal.ofReal (g x) := ENNReal.measurable_ofReal.comp h.measurable_g

theorem SARateFns.measurable_ofReal_mul (h : SARateFns lamF g) :
    Measurable fun x => ENNReal.ofReal (lamF x * g x) :=
  ENNReal.measurable_ofReal.comp (h.measurable_lam.mul h.measurable_g)

/-! ### The density of a node height -/

theorem bdDepthOf_of_nonpos {T x : ℝ} (hx : x ≤ 0) : bdDepthOf lamF g u T x = 0 :=
  indicator_of_notMem (fun h => absurd (mem_Ioo.1 h).1 (not_lt.2 hx)) _

theorem bdDepthOf_of_ge {T x : ℝ} (hx : T ≤ x) : bdDepthOf lamF g u T x = 0 :=
  indicator_of_notMem (fun h => absurd (mem_Ioo.1 h).2 (not_lt.2 hx)) _

theorem measurable_bdDepthOf (h : SARateFns lamF g) (T : ℝ) :
    Measurable (bdDepthOf lamF g u T) :=
  (ENNReal.measurable_ofReal.comp ((h.measurable_lam.mul h.measurable_g).div_const _)).indicator
    measurableSet_Ioo

/-- `u > 0` above the present. -/
theorem SAClock.pos (hu : SAClock lamF g u) (h : SARateFns lamF g) {T : ℝ} (hT : 0 < T) :
    0 < u T := by
  have h1 := hu.lintegral_Ioo h le_rfl hT.le
  rw [hu.zero, sub_zero] at h1
  rw [← ENNReal.ofReal_pos, ← h1,
    setLIntegral_pos_iff h.measurable_ofReal_mul]
  have hsub : Ioo 0 T ⊆ (Function.support fun t => ENNReal.ofReal (lamF t * g t)) ∩ Ioo 0 T :=
    fun x hx => ⟨(ENNReal.ofReal_pos.2
      (mul_pos (h.lam_pos x hx.1.le) (h.g_pos x hx.1.le))).ne', hx⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.2 hT

theorem indicator_eq_mul_bdDepthOf {T : ℝ} (hT : 0 < u T) (y : ℝ) :
    (Ioo 0 T).indicator (fun y => ENNReal.ofReal (lamF y * g y)) y
      = ENNReal.ofReal (u T) * bdDepthOf lamF g u T y := by
  unfold bdDepthOf
  by_cases hy : y ∈ Ioo 0 T
  · rw [indicator_of_mem hy, indicator_of_mem hy, ← ENNReal.ofReal_mul hT.le,
      mul_div_cancel₀ _ hT.ne']
  · simp [indicator_of_notMem hy]

/-- **The density of a node height integrates to `1`.** -/
theorem isProbabilityMeasure_withDensity_bdDepthOf (h : SARateFns lamF g)
    (hu : SAClock lamF g u) {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (volume.withDensity (bdDepthOf lamF g u T)) := by
  have hp := hu.pos h hT
  have h0 := ENNReal.ofReal_pos.2 hp
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 := hu.lintegral_Ioo h le_rfl hT.le
  rw [hu.zero, sub_zero, ← lintegral_indicator measurableSet_Ioo] at h1
  simp_rw [indicator_eq_mul_bdDepthOf hp] at h1
  rw [lintegral_const_mul _ (measurable_bdDepthOf h T)] at h1
  exact (ENNReal.mul_eq_left h0.ne' ENNReal.ofReal_ne_top).1 h1

section Laws

variable [Nonempty ι]

/-- **The law given the origin is a probability measure.** -/
theorem isProbabilityMeasure_bdPriorOf (h : SARateFns lamF g) (hu : SAClock lamF g u) {T : ℝ}
    (hT : 0 < T) : IsProbabilityMeasure (bdPriorOf (ι := ι) lamF g u T) :=
  haveI := isProbabilityMeasure_withDensity_bdDepthOf h hu hT
  isProbabilityMeasure_iidPrior (measurable_bdDepthOf h T) fun _ hx => bdDepthOf_of_nonpos hx

/-- **The law given the root age is a probability measure.** -/
theorem isProbabilityMeasure_bdRootPriorOf (h : SARateFns lamF g) (hu : SAClock lamF g u) {R : ℝ}
    (hR : 0 < R) : IsProbabilityMeasure (bdRootPriorOf (ι := ι) lamF g u R) :=
  haveI := isProbabilityMeasure_withDensity_bdDepthOf h hu hR
  isProbabilityMeasure_rootIidPrior (measurable_bdDepthOf h R)
    (fun _ hx => bdDepthOf_of_nonpos hx) R

/-! ### The origin integrated out -/

omit [Nonempty ι] in
theorem measurable_bdOriginGOf (h : SARateFns lamF g) :
    Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) => bdOriginGOf lamF g ι q.1 q.2 := by
  have hw : Measurable fun y => ENNReal.ofReal (lamF y * g y) :=
    ENNReal.measurable_ofReal.comp (h.measurable_lam.mul h.measurable_g)
  have h1 : Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) =>
      iidConst ι * (ENNReal.ofReal (g q.1) *
        ∏ j, (Ioo 0 q.1).indicator (fun y => ENNReal.ofReal (lamF y * g y)) (q.2 j)) := by
    refine measurable_const.mul (((ENNReal.measurable_ofReal.comp h.measurable_g).comp
      measurable_fst).mul (Finset.measurable_prod _ fun j _ => ?_))
    have hj : Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) => q.2 j :=
      (measurable_pi_apply j).comp measurable_snd
    have hs : MeasurableSet ({q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) | 0 < q.2 j} ∩
        {q | q.2 j < q.1}) :=
      (measurableSet_lt measurable_const hj).inter (measurableSet_lt hj measurable_fst)
    exact (hw.comp hj).indicator hs
  exact h1.indicator ((measurableSet_posIncr _).preimage measurable_snd)

/-- **`g(T) u(T)^{n-1} · bdPriorOf T` has the density `bdOriginGOf T`.** -/
theorem smul_bdPriorOf (h : SARateFns lamF g) (hu : SAClock lamF g u) {T : ℝ} (hT : 0 < T) :
    ENNReal.ofReal (g T * u T ^ (Fintype.card ι - 1)) • bdPriorOf (ι := ι) lamF g u T
      = (refMeasure fun _ : ι => (0 : ℝ)).withDensity
          (rankTreeDens fun _ => bdOriginGOf lamF g ι T) := by
  have hp := hu.pos h hT
  rw [bdPriorOf, iidPrior, ← withDensity_smul _ (measurable_iidDens (measurable_bdDepthOf h T))]
  congr 1
  funext t
  simp only [iidDens, rankTreeDens, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  swap
  · simp
  set x := rankHeights t.toGen (Fintype.card ι - 1)
  unfold bdOriginGOf
  by_cases hx : x ∈ posIncr (Fintype.card ι - 1)
  swap
  · simp [indicator_of_notMem hx]
  rw [indicator_of_mem hx, indicator_of_mem hx]
  simp only [indicator_eq_mul_bdDepthOf hp]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_mul (h.g_pos T hT.le).le, ENNReal.ofReal_pow hp.le]
  ring

theorem measurable_bdTaxaGOf (h : SARateFns lamF g) : Measurable (bdTaxaGOf lamF g ι) :=
  (measurable_bdOriginGOf h).lintegral_prod_left'

/-- The mixture over the origin, before normalisation. -/
theorem lintegral_smul_bdPriorOf (h : SARateFns lamF g) (hu : SAClock lamF g u)
    {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ T in Ioi 0, ENNReal.ofReal (g T * u T ^ (Fintype.card ι - 1)) *
        ∫⁻ t, F t ∂bdPriorOf lamF g u T
      = ∫⁻ t, F t ∂(refMeasure fun _ : ι => (0 : ℝ)).withDensity
          (rankTreeDens fun _ => bdTaxaGOf lamF g ι) := by
  have hm : Measurable fun z : ℝ × TimeTree ι =>
      rankTreeDens (fun _ => bdOriginGOf lamF g ι z.1) z.2 :=
    measurable_rankTreeDens_param (g := fun T _ => bdOriginGOf lamF g ι T)
      fun _ => measurable_bdOriginGOf h
  have hD : ∀ T, Measurable (rankTreeDens (ι := ι) fun _ => bdOriginGOf lamF g ι T) := fun T =>
    hm.comp measurable_prodMk_left
  have hDT : ∀ t : TimeTree ι, Measurable fun T =>
      rankTreeDens (fun _ => bdOriginGOf lamF g ι T) t := fun t => hm.comp measurable_prodMk_right
  have hGT : ∀ x, Measurable fun T => bdOriginGOf lamF g ι T x := fun x =>
    (measurable_bdOriginGOf h).comp measurable_prodMk_right
  have h1 : ∀ T ∈ Ioi (0 : ℝ), ENNReal.ofReal (g T * u T ^ (Fintype.card ι - 1)) *
      ∫⁻ t, F t ∂bdPriorOf lamF g u T
        = ∫⁻ t, rankTreeDens (fun _ => bdOriginGOf lamF g ι T) t * F t
            ∂refMeasure fun _ : ι => (0 : ℝ) := by
    intro T hT
    rw [← smul_eq_mul, ← lintegral_smul_measure, smul_bdPriorOf h hu hT,
      lintegral_withDensity_eq_lintegral_mul _ (hD T) hF]
    rfl
  rw [setLIntegral_congr_fun measurableSet_Ioi h1,
    lintegral_lintegral_swap (hm.mul (hF.comp measurable_snd)).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_rankTreeDens fun _ => measurable_bdTaxaGOf h) hF]
  refine lintegral_congr fun t => ?_
  rw [lintegral_mul_const _ (hDT t), Pi.mul_apply]
  congr 1
  simp only [rankTreeDens]
  rw [lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · rfl
    · simp
  · intro r _
    split_ifs
    · exact hGT _
    · exact measurable_const

/-- **The law given the taxa only is the mixture of the laws given the origin**, the origin uniform
on `(0, ∞)` and weighted by `g(T) u(T)^{n-1}`. -/
theorem lintegral_bdTaxaPriorOf (h : SARateFns lamF g) (hu : SAClock lamF g u)
    {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t ∂bdTaxaPriorOf lamF g u
      = (bdTaxaNormOf ι g u)⁻¹ * ∫⁻ T in Ioi 0,
          ENNReal.ofReal (g T * u T ^ (Fintype.card ι - 1)) * ∫⁻ t, F t ∂bdPriorOf lamF g u T := by
  rw [lintegral_smul_bdPriorOf h hu hF, bdTaxaPriorOf, lintegral_smul_measure, smul_eq_mul]

omit [DecidableEq ι] [Nonempty ι] in
/-- The normaliser is finite when `∫ g` is. -/
theorem bdTaxaNormOf_ne_top (h : SARateFns lamF g) (hu : SAClock lamF g u)
    (hG : ∫⁻ T in Ioi 0, ENNReal.ofReal (g T) ≠ ∞) : bdTaxaNormOf ι g u ≠ ∞ := by
  obtain ⟨L, hL⟩ := h.lam_le
  set G := ∫⁻ T in Ioi 0, ENNReal.ofReal (g T)
  have hgm := h.measurable_ofReal_g
  have hL0 : 0 ≤ L := (h.lam_pos 0 le_rfl).le.trans (hL 0 le_rfl)
  have hub : ∀ T, 0 < T → ENNReal.ofReal (u T) ≤ ENNReal.ofReal L * G := by
    intro T hT
    have h1 := hu.lintegral_Ioo h le_rfl hT.le
    rw [hu.zero, sub_zero] at h1
    rw [← h1]
    calc ∫⁻ t in Ioo 0 T, ENNReal.ofReal (lamF t * g t)
        ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (lamF t * g t) := lintegral_mono_set Ioo_subset_Ioi_self
      _ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal L * ENNReal.ofReal (g t) := by
          refine setLIntegral_mono (measurable_const.mul hgm) fun t ht => ?_
          have ht0 := (mem_Ioi.1 ht).le
          rw [← ENNReal.ofReal_mul hL0]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hL t ht0) (h.g_pos t ht0).le)
      _ = ENNReal.ofReal L * G := lintegral_const_mul _ hgm
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hG (ENNReal.pow_ne_top
    (n := Fintype.card ι - 1) (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := L)) hG))) ?_
  rw [← lintegral_mul_const _ hgm]
  refine setLIntegral_mono (hgm.mul_const _) fun T hT => ?_
  rw [ENNReal.ofReal_mul (h.g_pos T (mem_Ioi.1 hT).le).le, ENNReal.ofReal_pow (hu.pos h hT).le]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (hub T hT) _)

omit [DecidableEq ι] [Nonempty ι] in
/-- The normaliser is positive. -/
theorem bdTaxaNormOf_pos (h : SARateFns lamF g) (hu : SAClock lamF g u) :
    0 < bdTaxaNormOf ι g u := by
  have hgm := h.measurable_ofReal_g
  have h1 := hu.pos h one_pos
  have hpos : 0 < ∫⁻ T in Ioo (1 : ℝ) 2, ENNReal.ofReal (g T) := by
    rw [setLIntegral_pos_iff hgm]
    have hsub : Ioo (1 : ℝ) 2 ⊆ (Function.support fun T => ENNReal.ofReal (g T)) ∩ Ioo 1 2 :=
      fun x hx => ⟨(ENNReal.ofReal_pos.2 (h.g_pos x (by linarith [hx.1]))).ne', hx⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by norm_num)
  have h2 : (∫⁻ T in Ioo (1 : ℝ) 2, ENNReal.ofReal (g T)) *
      ENNReal.ofReal (u 1) ^ (Fintype.card ι - 1) ≤ bdTaxaNormOf ι g u := by
    rw [← lintegral_mul_const _ hgm]
    calc ∫⁻ T in Ioo (1 : ℝ) 2, ENNReal.ofReal (g T) * ENNReal.ofReal (u 1) ^ (Fintype.card ι - 1)
        ≤ ∫⁻ T in Ioo (1 : ℝ) 2, ENNReal.ofReal (g T * u T ^ (Fintype.card ι - 1)) := by
          refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun T hT => ?_)
          have hT0 : (0 : ℝ) < T := by linarith [hT.1]
          rw [ENNReal.ofReal_mul (h.g_pos T hT0.le).le, ENNReal.ofReal_pow (hu.pos h hT0).le]
          exact mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal
            (hu.monotoneOn h (mem_Ici.2 zero_le_one) (mem_Ici.2 hT0.le) hT.1.le)) _)
      _ ≤ _ := lintegral_mono_set fun x hx => mem_Ioi.2 (by linarith [hx.1])
  exact lt_of_lt_of_le (ENNReal.mul_pos hpos.ne'
    (pow_ne_zero _ (ENNReal.ofReal_pos.2 h1).ne')) h2

/-- **The law given the taxa only is a probability measure** when `∫ g` is finite. -/
theorem isProbabilityMeasure_bdTaxaPriorOf (h : SARateFns lamF g) (hu : SAClock lamF g u)
    (hG : ∫⁻ T in Ioi 0, ENNReal.ofReal (g T) ≠ ∞) :
    IsProbabilityMeasure (bdTaxaPriorOf (ι := ι) lamF g u) := by
  constructor
  have h1 := lintegral_bdTaxaPriorOf (ι := ι) h hu (F := fun _ => 1) measurable_const
  rw [lintegral_one] at h1
  rw [h1]
  have h2 : ∫⁻ T in Ioi 0, ENNReal.ofReal (g T * u T ^ (Fintype.card ι - 1)) *
      ∫⁻ _ : TimeTree ι, 1 ∂bdPriorOf lamF g u T = bdTaxaNormOf ι g u := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
    have := isProbabilityMeasure_bdPriorOf (ι := ι) h hu hT
    simp only [lintegral_one, measure_univ, mul_one]
  rw [h2]
  exact ENNReal.inv_mul_cancel (bdTaxaNormOf_pos h hu).ne' (bdTaxaNormOf_ne_top h hu hG)

/-- **Its density against `refMeasure 0`.** -/
theorem bdTaxaPriorOf_eq_withDensity (h : SARateFns lamF g) :
    bdTaxaPriorOf (ι := ι) lamF g u = (refMeasure fun _ : ι => (0 : ℝ)).withDensity
      (rankTreeDens fun _ x => (bdTaxaNormOf ι g u)⁻¹ * bdTaxaGOf lamF g ι x) := by
  rw [bdTaxaPriorOf, ← withDensity_smul _ (measurable_rankTreeDens fun _ => measurable_bdTaxaGOf h)]
  congr 1
  funext t
  rw [rankTreeDens_const_mul, Pi.smul_apply, smul_eq_mul]

omit [Nonempty ι] in
/-- The top height is above the others, and `0` when there is no interior vertex. -/
theorem topHeight_spec {x : Fin (Fintype.card ι - 1) → ℝ} (hx : x ∈ posIncr _) :
    0 ≤ topHeight x ∧ ∀ T, 0 < T → ((∀ j, x j < T) ↔ topHeight x < T) := by
  unfold topHeight
  split_ifs with ht
  · refine ⟨(hx.2 _).le, fun T _ => ⟨fun h => h _, fun h j => lt_of_le_of_lt ?_ h⟩⟩
    exact hx.1.monotone (by
      rw [Fin.le_def]; have := j.isLt; show (j : ℕ) ≤ Fintype.card ι - 2; omega)
  · exact ⟨le_rfl, fun T hT => ⟨fun _ => hT, fun _ j => absurd j.isLt (by omega)⟩⟩

/-- **The density with the origin integrated out, at positive increasing heights with `R` on top**:
`iidConst ι · ∏ⱼ λ g(xⱼ) · ∫_R^∞ g`. -/
theorem bdTaxaGOf_eq (h : SARateFns lamF g) (x : Fin (Fintype.card ι - 1) → ℝ) :
    bdTaxaGOf lamF g ι x = (posIncr (Fintype.card ι - 1)).indicator (fun x =>
      iidConst ι * (∏ j, ENNReal.ofReal (lamF (x j) * g (x j))) *
        ∫⁻ T in Ioi (topHeight x), ENNReal.ofReal (g T)) x := by
  by_cases hx : x ∈ posIncr (Fintype.card ι - 1)
  swap
  · simp [bdTaxaGOf, bdOriginGOf, indicator_of_notMem hx]
  obtain ⟨hR0, hR⟩ := topHeight_spec hx
  have hgm := h.measurable_ofReal_g
  have key : ∀ T ∈ Ioi (0 : ℝ), bdOriginGOf lamF g ι T x = (Ioi (topHeight x)).indicator (fun T =>
      iidConst ι * (∏ j, ENNReal.ofReal (lamF (x j) * g (x j))) * ENNReal.ofReal (g T)) T := by
    intro T hT
    unfold bdOriginGOf
    rw [indicator_of_mem hx]
    by_cases hlt : topHeight x < T
    · rw [indicator_of_mem (mem_Ioi.2 hlt), Finset.prod_congr rfl fun j _ =>
        indicator_of_mem (show x j ∈ Ioo 0 T from ⟨hx.2 j, (hR T hT).2 hlt j⟩) _]
      ring
    · rw [indicator_of_notMem (by simpa using hlt)]
      obtain ⟨j, hj⟩ := not_forall.1 fun h' => hlt ((hR T hT).1 h')
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem
        (fun h' : x j ∈ Ioo 0 T => hj h'.2) _)]
      simp
  rw [bdTaxaGOf, setLIntegral_congr_fun measurableSet_Ioi key, indicator_of_mem hx,
    setLIntegral_indicator measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hR0),
    lintegral_const_mul _ hgm]

/-! ### The fossilized laws with every age `0` -/

section Zero

variable {psiF p0 : ℝ → ℝ} {rho rem : ℝ}

theorem rootConst_ne_zero : rootConst ι ≠ 0 :=
  ENNReal.div_ne_zero.2 ⟨by simp [Nat.factorial_ne_zero], by simp⟩

theorem rootConst_ne_top : rootConst ι ≠ ∞ := by
  have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
  exact ENNReal.div_ne_top (by simp) (by simp [Fintype.card_ne_zero])

omit [Nonempty ι] in
theorem saTaxaOf_zero_empty : saTaxaOf psiF p0 g rho rem (fun _ : ι => 0) ∅
    = ENNReal.ofReal (4 * rho) ^ Fintype.card ι := by
  rw [saTaxaOf_empty]
  simp [saTipOf_zero]

omit [Nonempty ι] in
private theorem isProbabilityMeasure_map_empty {μ : Measure (TimeTree ι)}
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.map (Prod.mk (∅ : Finset ι))) :=
  ⟨by rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

/-- A multiple of a probability measure, divided by its mass, is the probability measure. -/
theorem inv_univ_smul_eq {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure ν] {C : ℝ≥0∞} (hC : C ≠ 0) (hC' : C ≠ ∞) (h : μ = C • ν) :
    (μ univ)⁻¹ • μ = ν := by
  rw [h, smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul,
    ENNReal.inv_mul_cancel hC hC', one_smul]

/-- The constant between the fossilized measure at the ages `0` and `g(T) u(T)^{n-1}` times the
law given the origin. -/
noncomputable def zeroConst (ι : Type*) [Fintype ι] [DecidableEq ι] (rho : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * rho) ^ Fintype.card ι / iidConst ι

theorem zeroConst_ne_zero (hr : 0 < rho) : zeroConst ι rho ≠ 0 :=
  ENNReal.div_ne_zero.2 ⟨pow_ne_zero _ (ENNReal.ofReal_pos.2 (by linarith)).ne', iidConst_ne_top⟩

theorem zeroConst_ne_top : zeroConst ι rho ≠ ∞ :=
  ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) iidConst_ne_zero

/-- **The fossilized measure given the origin, with every sampling age `0`.** -/
theorem saMeasureOf_zero (h : SARateFns lamF g) (hu : SAClock lamF g u) {T : ℝ} (hT : 0 < T) :
    saMeasureOf lamF psiF p0 g rho rem T (fun _ : ι => 0)
      = (zeroConst ι rho * ENNReal.ofReal (g T * u T ^ (Fintype.card ι - 1))) •
          (bdPriorOf lamF g u T).map (Prod.mk ∅) := by
  classical
  have hA : ∀ A : Finset ι, A ≠ ∅ → (saFiberRef (fun _ : ι => (0 : ℝ)) A).withDensity
      (fun t => saDensOf lamF psiF p0 g rho rem T (fun _ => 0) (A, t)) = 0 := by
    intro A hA
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hA
    rw [← Measure.measure_univ_eq_zero, saFiberOf_apply h.measurable_lam h.measurable_g _ A
      MeasurableSet.univ]
    refine Finset.sum_eq_zero fun τ _ => ?_
    split_ifs with hfit
    swap
    · rfl
    refine le_antisymm ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)) bot_le
    rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
    filter_upwards [OrientedSATree.ae_saHeightMeasure_anc (fun _ : ι => (0 : ℝ)) hfit] with x hx
    have h0 := hx a ha (hfit.1 a ha)
    rw [saHeightsOf, indicator_of_notMem, mul_zero]
    exact fun hm => absurd (hm.2.2 ⟨_, hfit.1 a ha⟩) (by rw [h0]; exact lt_irrefl _)
  have hG : Measurable (rankTreeDens (ι := ι) fun _ => bdOriginGOf lamF g ι T) :=
    measurable_rankTreeDens fun _ => (measurable_bdOriginGOf h).comp measurable_prodMk_left
  have h0 : (saFiberRef (fun _ : ι => (0 : ℝ)) ∅).withDensity
      (fun t => saDensOf lamF psiF p0 g rho rem T (fun _ => 0) (∅, t))
        = (zeroConst ι rho * ENNReal.ofReal (g T * u T ^ (Fintype.card ι - 1))) •
            bdPriorOf lamF g u T := by
    rw [saFiberRef_empty, mul_smul, smul_bdPriorOf h hu hT, ← withDensity_smul _ hG]
    congr 1
    funext t
    rw [Pi.smul_apply, smul_eq_mul, ← rankTreeDens_const_mul, saDensOf]
    congr 1
    funext τ x
    rw [saTaxaOf_zero_empty, saHeightsOf, bdOriginGOf, zeroConst]
    by_cases hx : x ∈ posIncr (Fintype.card ι - 1)
    swap
    · rw [indicator_of_notMem (fun hm : x ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩
        posIncr _ => hx hm.2), indicator_of_notMem hx, mul_zero, mul_zero]
    rw [indicator_of_mem hx, ← mul_assoc, ENNReal.div_mul_cancel iidConst_ne_zero iidConst_ne_top]
    congr 1
    by_cases hT' : ∀ j, x j < T
    · rw [indicator_of_mem (show x ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩
        posIncr _ from ⟨hT', hx⟩)]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [indicator_of_mem (show x j ∈ Ioo 0 T from ⟨hx.2 j, hT' j⟩)]
      simp
    · rw [indicator_of_notMem (fun hm : x ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩
        posIncr _ => hT' hm.1)]
      obtain ⟨j, hj⟩ := not_forall.1 hT'
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem
        (fun h' : x j ∈ Ioo 0 T => hj h'.2) _), mul_zero]
  rw [saMeasureOf_eq_sum h.measurable_lam h.measurable_g, Measure.sum_fintype,
    Finset.sum_eq_single (∅ : Finset ι), h0, Measure.map_smul _ measurable_prodMk_left.aemeasurable]
  · intro A _ hne
    rw [hA A hne, Measure.map_zero]
  · simp

/-- **Given the origin, the fossilized law with every sampling age `0` is the birth-death law**,
carried to the trees with no sampled ancestor, for every serial sampling rate. -/
theorem saPriorOf_zero (h : SARateFns lamF g) (hu : SAClock lamF g u) (hr : 0 < rho) {T : ℝ}
    (hT : 0 < T) : saPriorOf lamF psiF p0 g rho rem T (fun _ : ι => 0)
      = (bdPriorOf lamF g u T).map (Prod.mk ∅) := by
  have := isProbabilityMeasure_bdPriorOf (ι := ι) h hu hT
  have : IsProbabilityMeasure ((bdPriorOf (ι := ι) lamF g u T).map (Prod.mk (∅ : Finset ι))) :=
    isProbabilityMeasure_map_empty
  exact inv_univ_smul_eq (mul_ne_zero (zeroConst_ne_zero hr) (ENNReal.ofReal_pos.2
    (mul_pos (h.g_pos T hT.le) (pow_pos (hu.pos h hT) _))).ne')
    (ENNReal.mul_ne_top zeroConst_ne_top ENNReal.ofReal_ne_top) (saMeasureOf_zero h hu hT)

/-- **The fossilized measure given the root age, with every sampling age `0`.** -/
theorem saRootMeasureOf_zero (hn : 2 ≤ Fintype.card ι) (h : SARateFns lamF g)
    (hu : SAClock lamF g u) {R : ℝ} (hR : 0 < R) :
    saRootMeasureOf lamF psiF p0 g rho rem (fun _ : ι => 0) R
      = (ENNReal.ofReal (4 * rho) ^ Fintype.card ι / rootConst ι *
          ENNReal.ofReal (u R) ^ (Fintype.card ι - 2)) •
          (bdRootPriorOf lamF g u R).map (Prod.mk ∅) := by
  classical
  have hp := hu.pos h hR
  have hdens : ∀ (τ : RankedTrees ι) (y : Fin (Fintype.card ι - 2) → ℝ),
      saRootDensOf lamF psiF p0 g rho rem (fun _ : ι => 0) ∅ τ.1 R y
        = ENNReal.ofReal (4 * rho) ^ Fintype.card ι / rootConst ι *
            ENNReal.ofReal (u R) ^ (Fintype.card ι - 2) *
              rootDens (ι := ι) (bdDepthOf lamF g u R) y := by
    intro τ y
    have hpr : ENNReal.ofReal (u R) ^ (Fintype.card ι - 2) * ∏ j, bdDepthOf lamF g u R (y j)
        = ∏ j, (Ioo 0 R).indicator (fun y => ENNReal.ofReal (lamF y * g y)) (y j) := by
      simp only [indicator_eq_mul_bdDepthOf hp]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hrhs : ENNReal.ofReal (4 * rho) ^ Fintype.card ι / rootConst ι *
            ENNReal.ofReal (u R) ^ (Fintype.card ι - 2) *
              rootDens (ι := ι) (bdDepthOf lamF g u R) y
        = ENNReal.ofReal (4 * rho) ^ Fintype.card ι *
            (posIncr (Fintype.card ι - 2)).indicator (fun y =>
            ∏ j, (Ioo 0 R).indicator (fun y => ENNReal.ofReal (lamF y * g y)) (y j)) y := by
      rw [rootDens]
      by_cases hy : y ∈ posIncr (Fintype.card ι - 2)
      · rw [indicator_of_mem hy, indicator_of_mem hy, ← hpr]
        calc _ = ENNReal.ofReal (4 * rho) ^ Fintype.card ι / rootConst ι * rootConst ι *
              (ENNReal.ofReal (u R) ^ (Fintype.card ι - 2) * ∏ j, bdDepthOf lamF g u R (y j)) := by
                ring
          _ = _ := by rw [ENNReal.div_mul_cancel rootConst_ne_zero rootConst_ne_top]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero, mul_zero]
    rw [hrhs, saRootDensOf, saTimes_empty]
    by_cases hx : rootHeights R y ∈ posIncr (Fintype.card ι - 1)
    · obtain ⟨-, hy, hyR⟩ := (rootHeights_mem_posIncr_iff hn).1 hx
      rw [indicator_of_mem (posIncr_subset_validHeights τ hx), saTaxaOf_zero_empty, saRootHOf,
        indicator_of_mem hx, indicator_of_mem hy]
      simp only [lowerHeights_rootHeights]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [indicator_of_mem (show y j ∈ Ioo 0 R from ⟨hy.2 j, hyR j⟩)]
      simp
    · have hl : (validHeights (fun _ : ι => (0 : ℝ)) τ.1).indicator (fun x =>
          saTaxaOf psiF p0 g rho rem (fun _ : ι => 0) ∅ * saRootHOf lamF g ∅ τ.1 x)
            (rootHeights R y) = 0 := by
        by_cases hv : rootHeights R y ∈ validHeights (fun _ : ι => (0 : ℝ)) τ.1
        · rw [indicator_of_mem hv, saRootHOf, indicator_of_notMem hx, mul_zero]
        · rw [indicator_of_notMem hv]
      rw [hl]
      by_cases hy : y ∈ posIncr (Fintype.card ι - 2)
      · rw [indicator_of_mem hy]
        obtain ⟨j, hj⟩ := not_forall.1 fun h' =>
          hx ((rootHeights_mem_posIncr_iff hn).2 ⟨hR, hy, h'⟩)
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem
          (fun h' : y j ∈ Ioo 0 R => hj h'.2) _), mul_zero]
      · rw [indicator_of_notMem hy, mul_zero]
  ext S hS
  rw [saRootMeasureOf_apply _ R hS, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_prodMk_left hS, bdRootPriorOf,
    rootIidPrior_apply (measurable_prodMk_left hS), Finset.sum_eq_single (∅ : Finset ι)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hm := (measurable_rootDens (ι := ι) (measurable_bdDepthOf (u := u) h R)).indicator
      (measurable_treeOfRootHeights' τ.1 R (measurable_prodMk_left (x := (∅ : Finset ι)) hS))
    simp only [fitsAncestorsRoot_empty, ↓reduceIte, saRootHeightMeasure_empty]
    refine Eq.trans (lintegral_congr fun y => ?_) (lintegral_const_mul _ hm)
    simp only [saTreeOfRoot, saTimes_empty, indicator_apply, mem_ofPred_eq, mem_preimage]
    split_ifs
    · exact hdens τ y
    · rw [mul_zero]
  · intro A _ hA
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hA
    refine Finset.sum_eq_zero fun τ _ => ?_
    split_ifs with hfit
    swap
    · rfl
    rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
    filter_upwards [OrientedSATree.ae_saRootHeightMeasure_anc (fun _ : ι => (0 : ℝ)) hfit R]
      with y hy
    have h0 := hy a ha (hfit.1.1 a ha)
    have hnot : rootHeights R y ∉ posIncr (Fintype.card ι - 1) := fun hm =>
      absurd (hm.2 ⟨_, hfit.1.1 a ha⟩) (by rw [h0]; exact lt_irrefl _)
    have hz : saRootDensOf lamF psiF p0 g rho rem (fun _ : ι => 0) A τ.1 R y = 0 := by
      rw [saRootDensOf]
      by_cases hv : rootHeights R y ∈ validHeights (saTimes (fun _ : ι => (0 : ℝ)) A) τ.1
      · rw [indicator_of_mem hv, saRootHOf, indicator_of_notMem hnot, mul_zero]
      · rw [indicator_of_notMem hv]
    simp only [indicator_apply, hz, ite_self]
  · simp

/-- **Given the root age, the fossilized law with every sampling age `0` is the birth-death law**,
carried to the trees with no sampled ancestor, for every serial sampling rate. -/
theorem saRootPriorOf_zero (hn : 2 ≤ Fintype.card ι) (h : SARateFns lamF g)
    (hu : SAClock lamF g u) (hr : 0 < rho) {R : ℝ} (hR : 0 < R) :
    saRootPriorOf lamF psiF p0 g rho rem (fun _ : ι => 0) R
      = (bdRootPriorOf lamF g u R).map (Prod.mk ∅) := by
  have := isProbabilityMeasure_bdRootPriorOf (ι := ι) h hu hR
  have : IsProbabilityMeasure ((bdRootPriorOf (ι := ι) lamF g u R).map (Prod.mk (∅ : Finset ι))) :=
    isProbabilityMeasure_map_empty
  refine inv_univ_smul_eq (mul_ne_zero (ENNReal.div_ne_zero.2
    ⟨pow_ne_zero _ (ENNReal.ofReal_pos.2 (by linarith)).ne', rootConst_ne_top⟩)
    (pow_ne_zero _ (ENNReal.ofReal_pos.2 (hu.pos h hR)).ne'))
    (ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      rootConst_ne_zero) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (saRootMeasureOf_zero hn h hu hR)

/-- **The fossilized measure with every age `0`, the origin integrated out.** -/
theorem saAgesMeasureOf_zero (h : SARateFns lamF g) (hu : SAClock lamF g u)
    (hG : ∫⁻ T in Ioi 0, ENNReal.ofReal (g T) ≠ ∞) :
    saAgesMeasureOf lamF psiF p0 g rho rem (fun _ : ι => 0)
      = (zeroConst ι rho * bdTaxaNormOf ι g u) • (bdTaxaPriorOf lamF g u).map (Prod.mk ∅) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hm : Measurable fun t : TimeTree ι => φ (∅, t) := hφ.comp measurable_prodMk_left
  rw [lintegral_saAgesMeasureOf h.measurable_lam h.measurable_g _ hφ, lintegral_smul_measure,
    lintegral_map hφ measurable_prodMk_left, lintegral_bdTaxaPriorOf h hu hm, smul_eq_mul,
    mul_assoc, ← mul_assoc (bdTaxaNormOf ι g u), ENNReal.mul_inv_cancel
      (bdTaxaNormOf_pos h hu).ne' (bdTaxaNormOf_ne_top h hu hG), one_mul,
    ← lintegral_const_mul' _ _ zeroConst_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
  have hmem : T ∈ originsAbove (fun _ : ι => (0 : ℝ)) := fun _ _ => ⟨le_rfl, (mem_Ioi.1 hT).le⟩
  rw [indicator_of_mem hmem, saMeasureOf_zero h hu hT, lintegral_smul_measure,
    lintegral_map hφ measurable_prodMk_left, smul_eq_mul, mul_assoc]

/-- **With the origin integrated out, the fossilized law with every age `0` is the birth-death law
given the taxa only**, carried to the trees with no sampled ancestor, for every serial sampling
rate. -/
theorem saAgesLawOf_zero (h : SARateFns lamF g) (hu : SAClock lamF g u) (hr : 0 < rho)
    (hG : ∫⁻ T in Ioi 0, ENNReal.ofReal (g T) ≠ ∞) :
    saAgesLawOf lamF psiF p0 g rho rem (fun _ : ι => 0)
      = (bdTaxaPriorOf lamF g u).map (Prod.mk ∅) := by
  have := isProbabilityMeasure_bdTaxaPriorOf (ι := ι) h hu hG
  have : IsProbabilityMeasure ((bdTaxaPriorOf (ι := ι) lamF g u).map (Prod.mk (∅ : Finset ι))) :=
    isProbabilityMeasure_map_empty
  exact inv_univ_smul_eq (mul_ne_zero (zeroConst_ne_zero hr) (bdTaxaNormOf_pos h hu).ne')
    (ENNReal.mul_ne_top zeroConst_ne_top (bdTaxaNormOf_ne_top h hu hG))
    (saAgesMeasureOf_zero h hu hG)

end Zero

end Laws

end PhyloLean
