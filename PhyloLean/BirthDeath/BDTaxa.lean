import PhyloLean.BirthDeath.YuleTaxa
import PhyloLean.BirthDeath.ParamKernel

/-!
# The birth-death prior conditioned on the number of taxa only

PhyloSpec's `BirthDeath(birthRate, deathRate, samplingProbability, taxa)` without a root age: the
birth-death process with sampling probability `ρ` at the present, conditioned on its number of
sampled tips `n`, with neither the time of origin nor the root age fixed. As for Yule
(`YuleTaxa.lean`), the time of origin `T` is taken with the improper uniform prior (Gernhard 2008).
Given `T`, the reconstructed tree has the density `p₁(T) ∏_j λ p₁(x_j)`, where
`p₁ = F' / (λ F²)` and `F = bdF` (Stadler 2009). Integrated over `T > R`, `R` the root height, the
origin's factor becomes `(1/F(R) - 1/F(∞)) / λ`, so the law of the tree given `n` has the density

  `n! / |𝓡ₙ| · (W∞ - W(R)) / W∞ⁿ · ∏_j F'(x_j) / F(x_j)²`

on the heights in order of rank, with `W = 1 - 1/F`, increasing from `0` to
`W∞ = ρλ / (ρλ + (μ - λ)⁺)`. It is a probability law for every `λ > 0`, `μ ≥ 0` and `ρ ∈ (0, 1]`:
when `λ > μ` (and when `λ = μ`) `W∞ = 1` and the origin's factor is `1/F(R)`; when `λ < μ`, `F`
stays bounded and `1/F(∞) > 0`. At `μ = 0`, `ρ = 1` it is `yuleTaxaPrior`'s density.

It is built as for Yule: a root height with the density
`n (n - 1) F'(R)/F(R)² · W(R)^(n-2) (W∞ - W(R)) / W∞ⁿ`, followed by the birth-death prior
conditioned on that root age (`bdRootPrior`). That this is the forward process given `n`, the origin
integrated out, is `lintegral_bdTaxaPrior_origin` in `Forward/BDTaxaOrigin`.

| Object | Meaning |
|---|---|
| `bdW b d ρ t`, `bdWInf b d ρ` | `W(t) = 1 - 1/F(t)` and its limit `W∞ = ρb / (ρb + (d - b)⁺)` |
| `bdRootReal k b d ρ R` | the root height density with `n = k + 2` tips |
| `bdTaxaRootLaw ι b d ρ` | the root height density, on `(0, ∞)` |
| `bdTaxaPrior b d ρ` | **the birth-death prior conditioned on the number of taxa** |
| `bdTaxaG`, `bdTaxaDens` | its density on `refMeasure 0` |

| Theorem | Statement |
|---|---|
| `tendsto_bdW` | `W(t) → W∞` |
| `integral_bdRootReal` | the root height density integrates to `1` |
| `isProbabilityMeasure_bdTaxaPrior` | it is a probability measure |
| `bdTaxaPrior_eq_withDensity` | **its density is `n!/|𝓡ₙ| · (W∞ - W(R))/W∞ⁿ · ∏_j F'(x_j)/F(x_j)²`** |
| `measurable_bdTaxaDens` | the density is measurable jointly in the rates, `ρ` and the tree |
| `bdTaxaPrior_yule` | **at `d = 0`, `ρ = 1` it is `yuleTaxaPrior`** |
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### `W` and its limit -/

/-- `W(t) = 1 - 1/F(t)`: the probability that a node depth of the coalescent point process is
below `t`. -/
noncomputable def bdW (b d ρ t : ℝ) : ℝ := 1 - 1 / bdF b d ρ t

/-- `W∞ = ρ b / (ρ b + (d - b)⁺)`, the limit of `W`. -/
noncomputable def bdWInf (b d ρ : ℝ) : ℝ := ρ * b / (ρ * b + max (d - b) 0)

variable {b d ρ : ℝ}

theorem bdWInf_pos (hρb : 0 < ρ * b) : 0 < bdWInf b d ρ :=
  div_pos hρb (add_pos_of_pos_of_nonneg hρb (le_max_right _ _))

theorem bdF_self (b ρ t : ℝ) : bdF b b ρ t = 1 + ρ * b * t := by
  simp [bdF]

theorem bdF_pos (hρb : 0 < ρ * b) {t : ℝ} (ht : 0 ≤ t) : 0 < bdF b d ρ t :=
  lt_of_lt_of_le one_pos (one_le_bdF hρb ht)

theorem bdW_nonneg (hρb : 0 < ρ * b) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ bdW b d ρ t := by
  have h1 := one_le_bdF (d := d) hρb ht
  unfold bdW
  have : 1 / bdF b d ρ t ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
  linarith

theorem bdW_pos (hρb : 0 < ρ * b) {t : ℝ} (ht : 0 < t) : 0 < bdW b d ρ t := by
  have h1 := one_lt_bdF (d := d) hρb ht
  unfold bdW
  have : 1 / bdF b d ρ t < 1 := by rw [div_lt_one (by linarith)]; exact h1
  linarith

theorem bdW_le_bdWInf (hρb : 0 < ρ * b) {t : ℝ} (ht : 0 ≤ t) : bdW b d ρ t ≤ bdWInf b d ρ := by
  have hF := one_le_bdF (d := d) hρb ht
  rcases le_or_gt d b with h | h
  · have hm : max (d - b) 0 = 0 := max_eq_right (by linarith)
    have hW : bdWInf b d ρ = 1 := by rw [bdWInf, hm, add_zero, div_self hρb.ne']
    rw [hW, bdW]
    have : 0 ≤ 1 / bdF b d ρ t := by positivity
    linarith
  · have hm : max (d - b) 0 = d - b := max_eq_left (by linarith)
    have hdb : 0 < d - b := by linarith
    -- `F(t) ≤ F(∞) = 1 + ρ b / (d - b)`
    have hle : bdF b d ρ t ≤ 1 + ρ * b / (d - b) := by
      rw [bdF_eq h.ne]
      have he : 0 < Real.exp ((b - d) * t) := Real.exp_pos _
      have : (Real.exp ((b - d) * t) - 1) / (b - d) ≤ 1 / (d - b) := by
        rw [show (Real.exp ((b - d) * t) - 1) / (b - d) = (1 - Real.exp ((b - d) * t)) / (d - b) by
          rw [div_eq_div_iff (by linarith) hdb.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) hdb.le
      have := mul_le_mul_of_nonneg_left this hρb.le
      rw [mul_one_div] at this
      linarith
    have h1 : 1 / (1 + ρ * b / (d - b)) ≤ 1 / bdF b d ρ t :=
      one_div_le_one_div_of_le (by linarith) hle
    have h2 : 1 - 1 / (1 + ρ * b / (d - b)) = bdWInf b d ρ := by
      rw [bdWInf, hm]; field_simp; ring
    rw [bdW]; linarith

/-- **`W(t) → W∞`.** -/
theorem tendsto_bdW (hρb : 0 < ρ * b) : Tendsto (bdW b d ρ) atTop (𝓝 (bdWInf b d ρ)) := by
  -- `1/F → 1/F(∞)`, `0` when `F → ∞`
  have hinf : ∀ F : ℝ → ℝ, Tendsto F atTop atTop → Tendsto (fun t => 1 - 1 / F t) atTop (𝓝 1) :=
    fun F hF => by
      have := (Filter.Tendsto.inv_tendsto_atTop hF).const_sub 1
      simpa [one_div] using this
  rcases lt_trichotomy b d with h | h | h
  · have hm : max (d - b) 0 = d - b := max_eq_left (by linarith)
    have hdb : 0 < d - b := by linarith
    have he : Tendsto (fun t => Real.exp ((b - d) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have hF : Tendsto (bdF b d ρ) atTop (𝓝 (1 + ρ * b * ((0 - 1) / (b - d)))) := by
      have := ((he.sub_const 1).div_const (b - d)).const_mul (ρ * b) |>.const_add 1
      exact this.congr fun t => (bdF_eq h.ne ρ t).symm
    have hne : 1 + ρ * b * ((0 - 1) / (b - d)) ≠ 0 := by
      rw [show (0 - 1) / (b - d) = 1 / (d - b) by rw [div_eq_div_iff (by linarith) hdb.ne']; ring]
      positivity
    have := (hF.inv₀ hne).const_sub 1
    have hv : 1 - (1 + ρ * b * ((0 - 1) / (b - d)))⁻¹ = bdWInf b d ρ := by
      rw [bdWInf, hm, show (0 - 1) / (b - d) = 1 / (d - b) by
        rw [div_eq_div_iff (by linarith) hdb.ne']; ring]
      field_simp
      ring
    rw [← hv]
    exact this.congr fun t => by simp [bdW, one_div]
  · subst h
    have hW : bdWInf b b ρ = 1 := by rw [bdWInf, sub_self, max_self, add_zero, div_self hρb.ne']
    rw [hW]
    refine hinf _ ?_
    have : Tendsto (fun t => 1 + ρ * b * t) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hρb)
    exact this.congr fun t => (bdF_self b ρ t).symm
  · have hm : max (d - b) 0 = 0 := max_eq_right (by linarith)
    have hW : bdWInf b d ρ = 1 := by rw [bdWInf, hm, add_zero, div_self hρb.ne']
    rw [hW]
    refine hinf _ ?_
    have hbd : 0 < b - d := by linarith
    have he : Tendsto (fun t => Real.exp ((b - d) * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hbd)
    have : Tendsto (fun t => 1 + ρ * b * ((Real.exp ((b - d) * t) - 1) / (b - d))) atTop atTop :=
      tendsto_atTop_add_const_left _ 1
        (((tendsto_atTop_add_const_right _ (-1) he).congr (fun t => by ring)).atTop_div_const hbd
          |>.const_mul_atTop hρb)
    exact this.congr fun t => (bdF_eq h.ne' ρ t).symm

theorem hasDerivAt_bdW (hρb : 0 < ρ * b) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (bdW b d ρ) (bdF' b d ρ t / bdF b d ρ t ^ 2) t := by
  have h := ((hasDerivAt_bdF b d ρ t).inv (bdF_pos hρb ht).ne').const_sub 1
  convert h using 1
  · funext s; simp [bdW, one_div]
  · ring

/-! ### The root height -/

/-- The density of the root height of the birth-death tree with `n = k + 2` tips conditioned on
`n` only: `(k + 2)(k + 1) F'(R)/F(R)² · W(R)^k (W∞ - W(R)) / W∞^(k + 2)`. -/
noncomputable def bdRootReal (k : ℕ) (b d ρ R : ℝ) : ℝ :=
  ((k : ℝ) + 2) * ((k : ℝ) + 1) * (bdF' b d ρ R / bdF b d ρ R ^ 2) * bdW b d ρ R ^ k *
    (bdWInf b d ρ - bdW b d ρ R) / bdWInf b d ρ ^ (k + 2)

/-- Its antiderivative, `((k + 2) W∞ W^(k + 1) - (k + 1) W^(k + 2)) / W∞^(k + 2)`. -/
noncomputable def bdRootCdf (k : ℕ) (b d ρ R : ℝ) : ℝ :=
  (((k : ℝ) + 2) * bdWInf b d ρ * bdW b d ρ R ^ (k + 1) - ((k : ℝ) + 1) * bdW b d ρ R ^ (k + 2)) /
    bdWInf b d ρ ^ (k + 2)

theorem hasDerivAt_bdRootCdf (k : ℕ) (hρb : 0 < ρ * b) {R : ℝ} (hR : 0 ≤ R) :
    HasDerivAt (bdRootCdf k b d ρ) (bdRootReal k b d ρ R) R := by
  have hW := hasDerivAt_bdW (d := d) hρb hR
  have h := (((hW.pow (k + 1)).const_mul (((k : ℝ) + 2) * bdWInf b d ρ)).sub
    ((hW.pow (k + 2)).const_mul ((k : ℝ) + 1))).div_const (bdWInf b d ρ ^ (k + 2))
  convert h using 1
  · funext y; simp only [bdRootCdf, Pi.sub_apply, Pi.pow_apply]
  · rw [show k + 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega]
    unfold bdRootReal
    push_cast
    ring

theorem bdRootReal_nonneg (k : ℕ) (hρb : 0 < ρ * b) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ bdRootReal k b d ρ R := by
  have h1 : 0 ≤ bdF' b d ρ R := by unfold bdF'; positivity
  have h2 := bdW_nonneg (d := d) hρb hR
  have h3 : 0 ≤ bdWInf b d ρ - bdW b d ρ R := by linarith [bdW_le_bdWInf (d := d) hρb hR]
  have h4 := bdWInf_pos (d := d) hρb
  unfold bdRootReal
  positivity

theorem tendsto_bdRootCdf (k : ℕ) (hρb : 0 < ρ * b) :
    Tendsto (bdRootCdf k b d ρ) atTop (𝓝 1) := by
  have hW := tendsto_bdW (d := d) hρb
  have hpos := bdWInf_pos (d := d) hρb
  have h := ((((hW.pow (k + 1)).const_mul (((k : ℝ) + 2) * bdWInf b d ρ)).sub
    ((hW.pow (k + 2)).const_mul ((k : ℝ) + 1))).div_const (bdWInf b d ρ ^ (k + 2)))
  have hv : (((k : ℝ) + 2) * bdWInf b d ρ * bdWInf b d ρ ^ (k + 1)
      - ((k : ℝ) + 1) * bdWInf b d ρ ^ (k + 2)) / bdWInf b d ρ ^ (k + 2) = 1 := by
    rw [show ((k : ℝ) + 2) * bdWInf b d ρ * bdWInf b d ρ ^ (k + 1)
        - ((k : ℝ) + 1) * bdWInf b d ρ ^ (k + 2) = bdWInf b d ρ ^ (k + 2) by ring,
      div_self (pow_ne_zero _ hpos.ne')]
  rw [hv] at h
  exact h

/-- **The root height density integrates to `1`.** -/
theorem integral_bdRootReal (k : ℕ) (hρb : 0 < ρ * b) :
    ∫ R in Ioi 0, bdRootReal k b d ρ R = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun R hR => hasDerivAt_bdRootCdf k hρb (mem_Ici.1 hR))
    (fun R hR => bdRootReal_nonneg k hρb (mem_Ioi.1 hR).le) (tendsto_bdRootCdf k hρb)]
  simp [bdRootCdf, bdW, bdF_zero]

theorem integrableOn_bdRootReal (k : ℕ) (hρb : 0 < ρ * b) :
    IntegrableOn (bdRootReal k b d ρ) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hR => hasDerivAt_bdRootCdf k hρb (mem_Ici.1 hR))
    (fun _ hR => bdRootReal_nonneg k hρb (mem_Ioi.1 hR).le) (tendsto_bdRootCdf k hρb)

theorem measurable_bdW_param :
    Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => bdW q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have hF : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => bdF q.1.1 q.1.2.1 q.1.2.2 q.2 :=
    (continuous_bdF_param.comp (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
      (continuous_fst.snd.snd.prodMk continuous_snd)))).measurable
  unfold bdW
  exact measurable_const.sub (measurable_const.div hF)

theorem measurable_bdF'_param :
    Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => bdF' q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  unfold bdF'; fun_prop

theorem measurable_bdF_param3 :
    Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => bdF q.1.1 q.1.2.1 q.1.2.2 q.2 :=
  (continuous_bdF_param.comp (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
    (continuous_fst.snd.snd.prodMk continuous_snd)))).measurable

theorem measurable_bdWInf_param : Measurable fun p : ℝ × ℝ × ℝ => bdWInf p.1 p.2.1 p.2.2 := by
  unfold bdWInf; fun_prop

theorem measurable_bdRootReal_param (k : ℕ) :
    Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => bdRootReal k q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have hW := measurable_bdW_param
  have hF := measurable_bdF_param3
  have hF' := measurable_bdF'_param
  have hI : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => bdWInf q.1.1 q.1.2.1 q.1.2.2 :=
    measurable_bdWInf_param.comp measurable_fst
  unfold bdRootReal
  exact ((((measurable_const.mul (hF'.div (hF.pow_const 2))).mul (hW.pow_const k)).mul
    (hI.sub hW)).div (hI.pow_const (k + 2)))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The density of the root height of the birth-death tree conditioned on its `n` tips only. -/
noncomputable def bdTaxaRootLaw (ι : Type*) [Fintype ι] (b d ρ R : ℝ) : ℝ≥0∞ :=
  (Ioi 0).indicator (fun R => ENNReal.ofReal (bdRootReal (Fintype.card ι - 2) b d ρ R)) R

theorem measurable_bdTaxaRootLaw (b d ρ : ℝ) : Measurable (bdTaxaRootLaw ι b d ρ) := by
  have h := (measurable_bdRootReal_param (Fintype.card ι - 2)).comp
    (measurable_const.prodMk measurable_id : Measurable fun R : ℝ => (((b, d, ρ) : ℝ × ℝ × ℝ), R))
  exact (ENNReal.measurable_ofReal.comp h).indicator measurableSet_Ioi

theorem isProbabilityMeasure_withDensity_bdTaxaRootLaw (hρb : 0 < ρ * b) :
    IsProbabilityMeasure (volume.withDensity (bdTaxaRootLaw ι b d ρ)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold bdTaxaRootLaw
  rw [lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_bdRootReal _ hρb)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun R hR =>
        bdRootReal_nonneg _ hρb (le_of_lt hR))),
    integral_bdRootReal _ hρb, ENNReal.ofReal_one]

/-! ### The prior -/

section Prior

variable [Nonempty ι]

/-- The birth-death root-age kernel at fixed rates, `R ↦ bdRootPrior b d ρ R`. -/
noncomputable def bdTaxaKernelR (b d ρ : ℝ) : Kernel ℝ (TimeTree ι) :=
  bdRootKernel (Φ := ℝ) (b := fun _ => b) (d := fun _ => d) (ρ := fun _ => ρ) (R := id)
    measurable_const measurable_const measurable_const measurable_id

/-- **PhyloSpec's `BirthDeath(birthRate, deathRate, samplingProbability, taxa)`: the birth-death
prior conditioned on the number of taxa only**, its root height with density `bdTaxaRootLaw`
followed by the birth-death prior conditioned on that root age. -/
noncomputable def bdTaxaPrior (b d ρ : ℝ) : Measure (TimeTree ι) :=
  (volume.withDensity (bdTaxaRootLaw ι b d ρ)).bind (bdTaxaKernelR b d ρ)

/-- **It is a probability measure.** -/
theorem isProbabilityMeasure_bdTaxaPrior (hρb : 0 < ρ * b) :
    IsProbabilityMeasure (bdTaxaPrior (ι := ι) b d ρ) := by
  have := isProbabilityMeasure_withDensity_bdTaxaRootLaw (ι := ι) (d := d) hρb
  constructor
  rw [bdTaxaPrior, Measure.bind_apply MeasurableSet.univ
    (bdTaxaKernelR b d ρ).measurable.aemeasurable]
  have h : ∀ᵐ R ∂volume.withDensity (bdTaxaRootLaw ι b d ρ),
      bdTaxaKernelR (ι := ι) b d ρ R univ = 1 := by
    rw [ae_withDensity_iff (measurable_bdTaxaRootLaw b d ρ)]
    refine Eventually.of_forall fun R hR => ?_
    have hR0 : 0 < R := by
      by_contra h; exact hR (indicator_of_notMem (fun h' => h h') _)
    have := isProbabilityMeasure_bdRootPrior (ι := ι) (d := d) hρb hR0
    show bdRootPrior (ι := ι) b d ρ R univ = 1
    exact measure_univ
  rw [lintegral_congr_ae h, lintegral_one, measure_univ]

/-- The density of the birth-death prior conditioned on the number of taxa, at heights `x` in order
of rank: `n!/|𝓡ₙ| · (W∞ - W(R))/W∞ⁿ · ∏_j F'(x_j)/F(x_j)²` at positive increasing `x`, `R` the
top. -/
noncomputable def bdTaxaG (b d ρ : ℝ) (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  (posIncr (Fintype.card ι - 1)).indicator (fun x => yuleConst ι *
    ENNReal.ofReal ((bdWInf b d ρ - bdW b d ρ (topHeight x)) / bdWInf b d ρ ^ Fintype.card ι) *
      ∏ j, ENNReal.ofReal (bdF' b d ρ (x j) / bdF b d ρ (x j) ^ 2)) x

/-- The density on tree space of the birth-death prior conditioned on the number of taxa. -/
noncomputable def bdTaxaDens (b d ρ : ℝ) : TimeTree ι → ℝ≥0∞ :=
  rankTreeDens fun _ => bdTaxaG b d ρ

theorem measurable_bdTaxaG :
    Measurable fun q : (ℝ × ℝ × ℝ) × (Fin (Fintype.card ι - 1) → ℝ) =>
      bdTaxaG (ι := ι) q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have ht : Measurable fun q : (ℝ × ℝ × ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => topHeight q.2 :=
    measurable_topHeight.comp measurable_snd
  have hI := measurable_bdWInf_param.comp
    (measurable_fst : Measurable fun q : (ℝ × ℝ × ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => q.1)
  have hWt := measurable_bdW_param.comp (measurable_fst.prodMk ht)
  have h1 : Measurable fun q : (ℝ × ℝ × ℝ) × (Fin (Fintype.card ι - 1) → ℝ) =>
      ENNReal.ofReal ((bdWInf q.1.1 q.1.2.1 q.1.2.2 - bdW q.1.1 q.1.2.1 q.1.2.2 (topHeight q.2)) /
        bdWInf q.1.1 q.1.2.1 q.1.2.2 ^ Fintype.card ι) :=
    ENNReal.measurable_ofReal.comp ((hI.sub hWt).div (hI.pow_const _))
  have h2 : ∀ j, Measurable fun q : (ℝ × ℝ × ℝ) × (Fin (Fintype.card ι - 1) → ℝ) =>
      ENNReal.ofReal (bdF' q.1.1 q.1.2.1 q.1.2.2 (q.2 j) / bdF q.1.1 q.1.2.1 q.1.2.2 (q.2 j) ^ 2) :=
    fun j => by
      have hj : Measurable fun q : (ℝ × ℝ × ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => (q.1, q.2 j) :=
        measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
      exact ENNReal.measurable_ofReal.comp ((measurable_bdF'_param.comp hj).div
        ((measurable_bdF_param3.comp hj).pow_const 2))
  have h : Measurable fun q : (ℝ × ℝ × ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => yuleConst ι *
      ENNReal.ofReal ((bdWInf q.1.1 q.1.2.1 q.1.2.2 - bdW q.1.1 q.1.2.1 q.1.2.2 (topHeight q.2)) /
        bdWInf q.1.1 q.1.2.1 q.1.2.2 ^ Fintype.card ι) *
      ∏ j, ENNReal.ofReal (bdF' q.1.1 q.1.2.1 q.1.2.2 (q.2 j) /
        bdF q.1.1 q.1.2.1 q.1.2.2 (q.2 j) ^ 2) :=
    (measurable_const.mul h1).mul (Finset.measurable_prod _ fun j _ => h2 j)
  exact h.indicator ((measurableSet_posIncr _).preimage measurable_snd)

/-- **The density is measurable jointly in the rates, the sampling probability and the tree.** -/
theorem measurable_bdTaxaDens :
    Measurable fun z : (ℝ × ℝ × ℝ) × TimeTree ι => bdTaxaDens (ι := ι) z.1.1 z.1.2.1 z.1.2.2 z.2 := by
  classical
  unfold bdTaxaDens rankTreeDens
  refine Finset.measurable_sum _ fun r _ => Measurable.ite ?_ ?_ measurable_const
  · exact measurable_snd (TimeTree.measurable_toGen (measurableSet_rankedOfGen_eq_some r.1))
  · have hp : Measurable fun z : (ℝ × ℝ × ℝ) × TimeTree ι =>
        (z.1, rankHeights z.2.toGen (Fintype.card ι - 1)) :=
      measurable_fst.prodMk ((measurable_rankHeights (ι := ι) (Fintype.card ι - 1)).comp
        (TimeTree.measurable_toGen.comp measurable_snd))
    have h := (measurable_bdTaxaG (ι := ι)).comp hp
    exact h

theorem bdTaxaDens_ne_top (b d ρ : ℝ) (t : TimeTree ι) : bdTaxaDens (ι := ι) b d ρ t ≠ ∞ := by
  have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
  unfold bdTaxaDens rankTreeDens
  refine ENNReal.sum_ne_top.2 fun r _ => ?_
  split_ifs
  · dsimp only
    unfold bdTaxaG
    by_cases h : rankHeights t.toGen (Fintype.card ι - 1) ∈ posIncr (Fintype.card ι - 1)
    · rw [Set.indicator_of_mem h]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.div_ne_top (by simp) (by simp [Fintype.card_ne_zero])) ENNReal.ofReal_ne_top)
        (ENNReal.prod_ne_top fun j _ => ENNReal.ofReal_ne_top)
    · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top
  · exact ENNReal.zero_ne_top

/-- **The density of the birth-death prior conditioned on the number of taxa** on `refMeasure 0`:
`n!/|𝓡ₙ| · (W∞ - W(R))/W∞ⁿ · ∏_j F'(x_j)/F(x_j)²` at positive increasing heights `x` with `R`
on top. -/
theorem bdTaxaPrior_eq_withDensity (hn : 2 ≤ Fintype.card ι) (hρb : 0 < ρ * b) :
    bdTaxaPrior (ι := ι) b d ρ
      = (refMeasure fun _ : ι => (0 : ℝ)).withDensity (bdTaxaDens b d ρ) := by
  rw [bdTaxaPrior, bdTaxaKernelR, bdRootKernel,
    bind_rootIidKernel (g := fun p => bdDepth b d ρ (id p)) hn (measurable_bdTaxaRootLaw b d ρ) _
      (fun _ hR => indicator_of_notMem (fun h => absurd (mem_Ioi.1 h) (not_lt.2 hR)) _)
      (fun R x hx => bdDepth_of_ge hx)]
  congr 1
  unfold rootJointDens bdTaxaDens
  congr 1
  funext r
  unfold bdTaxaG
  refine Set.indicator_congr fun x hx => ?_
  set m := Fintype.card ι - 2
  have hk : Fintype.card ι - 1 = m + 1 := by omega
  have ht : m < Fintype.card ι - 1 := by omega
  set R := topHeight x
  have hRx : R = x ⟨m, ht⟩ := by simp [R, topHeight, ht, m]
  have hR0 : 0 < R := hRx ▸ hx.2 _
  have hlR : ∀ j : Fin m, x ⟨j, by omega⟩ < R := fun j => hRx ▸
    hx.1 (show (⟨j, _⟩ : Fin (Fintype.card ι - 1)) < ⟨m, ht⟩ from (show (j : ℕ) < m from j.isLt))
  have hl0 : ∀ j : Fin m, 0 < x ⟨j, by omega⟩ := fun j => hx.2 _
  set u := bdW b d ρ R
  have hu : 0 < u := bdW_pos (d := d) hρb hR0
  have hI := bdWInf_pos (d := d) hρb
  have hIu : 0 ≤ bdWInf b d ρ - u := by linarith [bdW_le_bdWInf (d := d) hρb hR0.le]
  have hq : ∀ y : ℝ, 0 ≤ y → 0 ≤ bdF' b d ρ y / bdF b d ρ y ^ 2 := fun y hy => by
    have := bdF_pos (d := d) hρb hy
    unfold bdF'; positivity
  simp only [id]
  rw [prod_split_top hk, ← hRx]
  have hlow : ∀ j : Fin m, lowerHeights x j = x ⟨j, by omega⟩ := fun j => rfl
  simp only [hlow]
  have hdepth : ∀ j : Fin m, bdDepth b d ρ R (x ⟨j, by omega⟩)
      = ENNReal.ofReal (bdF' b d ρ (x ⟨j, by omega⟩) / bdF b d ρ (x ⟨j, by omega⟩) ^ 2 / u) :=
    fun j => indicator_of_mem (s := Ioo 0 R) ⟨hl0 j, hlR j⟩ _
  rw [Finset.prod_congr rfl fun (j : Fin m) _ => hdepth j, bdTaxaRootLaw, indicator_of_mem (mem_Ioi.2 hR0)]
  -- combine `u^m` with the `m` factors `1 / u`
  have hprod : ENNReal.ofReal u ^ m * ∏ j : Fin m,
      ENNReal.ofReal (bdF' b d ρ (x ⟨j, by omega⟩) / bdF b d ρ (x ⟨j, by omega⟩) ^ 2 / u)
      = ∏ j : Fin m, ENNReal.ofReal (bdF' b d ρ (x ⟨j, by omega⟩) / bdF b d ρ (x ⟨j, by omega⟩) ^ 2) := by
    rw [show ENNReal.ofReal u ^ m = ∏ _j : Fin m, ENNReal.ofReal u by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← ENNReal.ofReal_mul hu.le]
    congr 1
    field_simp
  have hn2 : m + 2 = Fintype.card ι := by omega
  have hroot : ENNReal.ofReal (bdRootReal m b d ρ R)
      = (((m + 2) * (m + 1) : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal ((bdWInf b d ρ - u) / bdWInf b d ρ ^ Fintype.card ι)
        * ENNReal.ofReal (bdF' b d ρ R / bdF b d ρ R ^ 2) * ENNReal.ofReal u ^ m := by
    rw [bdRootReal, ← ENNReal.ofReal_pow hu.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by have := hq R hR0.le; positivity), ← hn2]
    congr 1
    push_cast
    ring
  have hfact : (Fintype.card ι)! = (m + 2) * (m + 1) * m ! := by
    rw [show Fintype.card ι = m + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
  have e1 : ((Fintype.card ι - 2)! : ℝ≥0∞) = (m ! : ℝ≥0∞) := rfl
  rw [hroot, ← hprod, yuleConst, rootConst, hfact, e1, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul]
  push_cast
  ring

/-- `F = e^{b t}` at `d = 0`, `ρ = 1`. -/
theorem bdF_yule (hb : 0 < b) (t : ℝ) : bdF b 0 1 t = Real.exp (b * t) := by
  rw [bdF_eq (by simpa using hb.ne'), sub_zero, one_mul, mul_div_cancel₀ _ hb.ne']; ring

/-- At `d = 0`, `ρ = 1` the root height density is the Yule one. -/
theorem bdRootReal_yule (k : ℕ) (hb : 0 < b) (R : ℝ) :
    bdRootReal k b 0 1 R = yuleRootReal k b R := by
  have hI : bdWInf b 0 1 = 1 := by
    unfold bdWInf
    rw [max_eq_right (by linarith), add_zero, one_mul, div_self hb.ne']
  have hW : bdW b 0 1 R = 1 - Real.exp (-(b * R)) := by
    rw [bdW, bdF_yule hb, Real.exp_neg, one_div]
  have hF' : bdF' b 0 1 R / bdF b 0 1 R ^ 2 = b * Real.exp (-(b * R)) := by
    have h1 : Real.exp (b * R) ≠ 0 := (Real.exp_pos _).ne'
    rw [bdF', bdF_yule hb, sub_zero, one_mul, Real.exp_neg]
    field_simp
  rw [bdRootReal, yuleRootReal, hI, hW, hF', one_pow, div_one]
  ring

/-- **At death rate `0` and sampling probability `1`, the birth-death prior conditioned on the
number of taxa is the Yule prior conditioned on the number of taxa.** -/
theorem bdTaxaPrior_yule (hb : 0 < b) : bdTaxaPrior (ι := ι) b 0 1 = yuleTaxaPrior b := by
  have h : bdTaxaRootLaw ι b 0 1 = yuleRootLaw ι b := by
    funext R
    simp only [bdTaxaRootLaw, yuleRootLaw, bdRootReal_yule _ hb]
  rw [bdTaxaPrior, yuleTaxaPrior, h]
  rfl

end Prior

end PhyloLean
