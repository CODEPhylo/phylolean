import PhyloLean.Cites
import PhyloLean.BirthDeath.IidHeights

/-!
# Birth-death and Yule priors on time-trees

The constant-rate birth-death process with birth rate `b`, death rate `d` and sampling probability
`ρ` at the present, conditioned on its number of sampled tips and on its time of origin `T`: the
reconstructed tree has a uniform labelled ranked tree and node heights that are independent draws
of the node depth of a coalescent point process, conditioned to be below `T` (Gernhard 2008; Stadler
2009; Lambert and Stadler 2013). The node depth `H` has `P(H > t) = 1 / F t` with

  `F t = 1 + ρ b ∫₀ᵗ e^{(b - d) s} ds`,

so, conditioned on `H < T`, its density is `F' x / F x ^ 2 / (1 - 1 / F T)` on `(0, T)`, with
`F' x = ρ b e^{(b - d) x}`. Taking this as the law of the reconstructed tree is the theorem of
Lambert and Stadler; from the forward process it is `bdPrior_eq_bdsLabelled`
(`Forward/ExtantOnly`), for all rates.

The formula needs only `ρ b > 0`: the death rate may be larger than the birth rate, and `b = d`
is allowed. The Yule process is `d = 0`, `ρ = 1`, with density `b e^{-b x} / (1 - e^{-b T})`.

| Object | Meaning |
|---|---|
| `bdF b d ρ t` | `1 + ρ b ∫₀ᵗ e^{(b - d) s} ds`, the reciprocal of the probability that a node depth exceeds `t` |
| `bdDepth b d ρ T` | the density of a node depth conditioned to be below the origin `T` |
| `bdPrior b d ρ T` | the birth-death prior: a uniform ranked tree and node heights drawn independently from `bdDepth` |
| `yulePrior b T` | the Yule prior, `bdPrior b 0 1 T` |

| Theorem | Statement |
|---|---|
| `bdF_eq` | for `b ≠ d`, `bdF b d ρ t = 1 + ρ b (e^{(b - d) t} - 1) / (b - d)` |
| `lintegral_bdDepth` | **the node depth density integrates to `1`** |
| `yuleDepth_eq` | the Yule node depth density is `b e^{-b x} / (1 - e^{-b T})` on `(0, T)` |
| `isProbabilityMeasure_bdPrior` | **the birth-death prior is a probability measure** |
| `bdPrior_ranked` | **its ranked tree is uniform** |
| `bdPrior_rankedEvent` | the probability of the ranked tree `r` with heights in `A` is `n! / R · ∫_{A ∩ posIncr} ∏ bdDepth` |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### The node depth -/

/-- `1 + ρ b ∫₀ᵗ e^{(b - d) s} ds`: the reciprocal of the probability that the node depth of the
coalescent point process of the birth-death process exceeds `t`. -/
noncomputable def bdF (b d ρ t : ℝ) : ℝ := 1 + ρ * b * ∫ s in (0 : ℝ)..t, Real.exp ((b - d) * s)

/-- Its derivative, `ρ b e^{(b - d) t}`. -/
noncomputable def bdF' (b d ρ t : ℝ) : ℝ := ρ * b * Real.exp ((b - d) * t)

variable {b d ρ T : ℝ}

theorem continuous_exp_mul (c : ℝ) : Continuous fun s : ℝ => Real.exp (c * s) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

theorem hasDerivAt_bdF (b d ρ t : ℝ) : HasDerivAt (bdF b d ρ) (bdF' b d ρ t) t := by
  have h := ((continuous_exp_mul (b - d)).integral_hasStrictDerivAt 0 t).hasDerivAt
  exact (h.const_mul (ρ * b)).const_add 1

theorem continuous_bdF (b d ρ : ℝ) : Continuous (bdF b d ρ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_bdF b d ρ t).continuousAt

theorem continuous_bdF' (b d ρ : ℝ) : Continuous (bdF' b d ρ) :=
  continuous_const.mul (continuous_exp_mul _)

theorem bdF_zero (b d ρ : ℝ) : bdF b d ρ 0 = 1 := by simp [bdF]

theorem one_le_bdF (hρb : 0 < ρ * b) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ bdF b d ρ t := by
  unfold bdF
  have : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp ((b - d) * s) :=
    intervalIntegral.integral_nonneg ht fun s _ => (Real.exp_pos _).le
  nlinarith

theorem one_lt_bdF (hρb : 0 < ρ * b) {t : ℝ} (ht : 0 < t) : 1 < bdF b d ρ t := by
  unfold bdF
  have : 0 < ∫ s in (0 : ℝ)..t, Real.exp ((b - d) * s) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_exp_mul _).intervalIntegrable 0 t) (fun s _ => Real.exp_pos _) ht
  nlinarith [mul_pos hρb this]

/-- For `b ≠ d`, `bdF b d ρ t = 1 + ρ b (e^{(b - d) t} - 1) / (b - d)`. -/
theorem bdF_eq (hbd : b ≠ d) (ρ t : ℝ) :
    bdF b d ρ t = 1 + ρ * b * ((Real.exp ((b - d) * t) - 1) / (b - d)) := by
  have hr : b - d ≠ 0 := sub_ne_zero.2 hbd
  unfold bdF
  congr 2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => Real.exp ((b - d) * s) / (b - d)) (f' := fun s => Real.exp ((b - d) * s))
    (a := 0) (b := t) (fun s _ => by
      have := ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (b - d))).div_const
        (b - d)
      simpa [mul_comm, hr] using this)
    ((continuous_exp_mul _).intervalIntegrable 0 t)
  rw [h]
  simp [sub_div]

/-- The density of a node depth conditioned to be below the origin `T`:
`F' x / F x ^ 2 / (1 - 1 / F T)` on `(0, T)`, and `0` elsewhere. -/
noncomputable def bdDepth (b d ρ T : ℝ) (x : ℝ) : ℝ≥0∞ :=
  (Ioo 0 T).indicator
    (fun x => ENNReal.ofReal (bdF' b d ρ x / bdF b d ρ x ^ 2 / (1 - 1 / bdF b d ρ T))) x

theorem measurable_bdDepth (b d ρ T : ℝ) : Measurable (bdDepth b d ρ T) :=
  Measurable.indicator (ENNReal.measurable_ofReal.comp
    ((((continuous_bdF' b d ρ).measurable.div ((continuous_bdF b d ρ).measurable.pow_const 2))).div_const
      _)) measurableSet_Ioo

theorem bdDepth_of_nonpos {x : ℝ} (hx : x ≤ 0) : bdDepth b d ρ T x = 0 := by
  unfold bdDepth
  exact indicator_of_notMem (fun h => absurd (mem_Ioo.1 h).1 (not_lt.2 hx)) _

/-- **The node depth density integrates to `1`.** -/
theorem lintegral_bdDepth (hρb : 0 < ρ * b) (hT : 0 < T) : ∫⁻ x, bdDepth b d ρ T x = 1 := by
  set F := bdF b d ρ
  set c := 1 - 1 / F T with hc
  have hF1 : ∀ x ∈ Icc (0 : ℝ) T, 1 ≤ F x := fun x hx => one_le_bdF hρb hx.1
  have hc0 : 0 < c := by
    have := one_lt_bdF (d := d) hρb hT
    rw [hc, sub_pos, div_lt_one (by linarith)]; exact this
  have hcont : ContinuousOn (fun x => bdF' b d ρ x / F x ^ 2 / c) (Icc 0 T) :=
    (((continuous_bdF' b d ρ).continuousOn.div ((continuous_bdF b d ρ).pow 2).continuousOn
      fun x hx => pow_ne_zero _ (by linarith [hF1 x hx])).div_const c)
  have hint : IntegrableOn (fun x => bdF' b d ρ x / F x ^ 2 / c) (Ioo 0 T) :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  unfold bdDepth
  rw [lintegral_indicator measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(1 / F x) / c)]
    · rw [show F 0 = 1 from bdF_zero b d ρ]
      have : (-(1 / F T) / c - -(1 / 1) / c) = c / c := by rw [hc]; ring
      rw [this, div_self hc0.ne', ENNReal.ofReal_one]
    · intro x hx
      rw [uIcc_of_le hT.le] at hx
      have hFx : F x ≠ 0 := by linarith [hF1 x hx]
      have := (((hasDerivAt_bdF b d ρ x).inv hFx).neg).div_const c
      convert this using 1
      · funext y; simp [one_div, F]
      · rw [show bdF' b d ρ x = bdF' b d ρ x from rfl]; ring
    · exact (hcont.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have h1 := hF1 x (Ioo_subset_Icc_self hx)
    have h2 : 0 ≤ bdF' b d ρ x := mul_nonneg hρb.le (Real.exp_pos _).le
    exact div_nonneg (div_nonneg h2 (by positivity)) hc0.le

instance isProbabilityMeasure_bdDepth [Fact (0 < ρ * b)] [Fact (0 < T)] :
    IsProbabilityMeasure (volume.withDensity (bdDepth b d ρ T)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_bdDepth Fact.out Fact.out]⟩

/-- The Yule node depth density: `b e^{-b x} / (1 - e^{-b T})` on `(0, T)`. -/
theorem yuleDepth_eq (hb : 0 < b) (T x : ℝ) :
    bdDepth b 0 1 T x
      = (Ioo 0 T).indicator
          (fun x => ENNReal.ofReal (b * Real.exp (-(b * x)) / (1 - Real.exp (-(b * T))))) x := by
  have hF : ∀ t, bdF b 0 1 t = Real.exp (b * t) := fun t => by
    rw [bdF_eq (by simpa using hb.ne'), sub_zero, one_mul, mul_div_cancel₀ _ hb.ne']; ring
  unfold bdDepth bdF'
  congr 1
  funext y
  rw [hF, hF, sub_zero, one_mul, Real.exp_neg, Real.exp_neg, one_div]
  congr 1
  have h1 : Real.exp (b * y) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-! ### The priors -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The birth-death prior** with birth rate `b`, death rate `d`, sampling probability `ρ` at the
present and time of origin `T`, conditioned on the number of tips: a uniform labelled ranked tree,
and node heights drawn independently from `bdDepth b d ρ T`. -/
@[cites yang1997 stadler2009
  "incomplete sampling at the present, probability `ρ`"]
noncomputable def bdPrior (b d ρ T : ℝ) : Measure (TimeTree ι) := iidPrior (bdDepth b d ρ T)

/-- **The Yule prior** with birth rate `b` and time of origin `T`. -/
@[cites yule1925
  "the Yule process"]
noncomputable def yulePrior (b T : ℝ) : Measure (TimeTree ι) := bdPrior b 0 1 T

/-- **The birth-death prior is a probability measure.** -/
theorem isProbabilityMeasure_bdPrior (hρb : 0 < ρ * b) (hT : 0 < T) :
    IsProbabilityMeasure (bdPrior (ι := ι) b d ρ T) :=
  haveI : Fact (0 < ρ * b) := ⟨hρb⟩
  haveI : Fact (0 < T) := ⟨hT⟩
  isProbabilityMeasure_iidPrior (measurable_bdDepth b d ρ T) fun _ hx => bdDepth_of_nonpos hx

theorem isProbabilityMeasure_yulePrior (hb : 0 < b) (hT : 0 < T) :
    IsProbabilityMeasure (yulePrior (ι := ι) b T) :=
  isProbabilityMeasure_bdPrior (by simpa using hb) hT

/-- **The ranked tree of the birth-death prior is uniform.** -/
@[cites thompson1975 yang1997 gernhard2008 lambert2013
  "conditioned on the number of tips and the origin, node heights are iid with the node depth \
  density, the ranked tree uniform"
  "Thompson for Yule; the form of the density follows Lambert and Stadler"
  with PhyloLean.bdPrior PhyloLean.bdDepth]
theorem bdPrior_ranked (hρb : 0 < ρ * b) (hT : 0 < T) (r : RankedTrees ι) :
    bdPrior b d ρ T {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r.1}
      = ((Fintype.card (RankedTrees ι) : ℕ) : ℝ≥0∞)⁻¹ :=
  haveI : Fact (0 < ρ * b) := ⟨hρb⟩
  haveI : Fact (0 < T) := ⟨hT⟩
  iidPrior_ranked (measurable_bdDepth b d ρ T) (fun _ hx => bdDepth_of_nonpos hx) r

/-- The probability of the ranked tree `r` with heights in order of rank in `A`. -/
theorem bdPrior_rankedEvent (r : RankedTrees ι) {A : Set (Fin (Fintype.card ι - 1) → ℝ)}
    (hA : MeasurableSet A) :
    bdPrior b d ρ T (rankedEvent r.1 A)
      = iidConst ι * ∫⁻ x in A ∩ posIncr (Fintype.card ι - 1), ∏ j, bdDepth b d ρ T (x j) :=
  iidPrior_rankedEvent (measurable_bdDepth b d ρ T) r hA

end PhyloLean
