import PhyloLean.Cites
import PhyloLean.BirthDeath.Forward.Planar
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.LinearCombination

/-!
# The forward birth-death-sampling process

The birth-death-sampling process started from one lineage at height `h` above the present: the
lineage carries exponential clocks of rates `λ` (birth), `μ` (death) and `ψ` (sampling, which
removes the lineage). If no clock rings before the present it is sampled with probability `ρ`. A
birth starts two independent copies of the process. The outcome, after reconstruction, is a planar
tree with dated tips or nothing (`Planar`).

The law of the outcome is built from the first step. The first clock rings after an exponential
time `u` of rate `r = λ + μ + ψ`. If `u ≥ h` the lineage reaches the present. Otherwise the event
at height `h - u` is a birth, a death or a sampling, with probabilities `λ/r`, `μ/r` and `ψ/r`.
So the law `F h` is a fixed point of the operator `step`, and the truncations `F 0 = 0`,
`F (n + 1) = step (F n)` are the laws of the outcome on the event that every line of descent has
at most `n` events, which increase to the law of the process.

| Object | Meaning |
|---|---|
| `Kernel.scale c κ` | the kernel `a ↦ c • κ a` |
| `bdsPresent rho` | at the present: a tip with probability `ρ`, else nothing |
| `bdsEvent K` | at an event at height `y`: birth, death or sampling, with daughters drawn from `K` |
| `bdsStep K` | the first-step operator |
| `bdsTrunc n` | the law of the outcome with at most `n` events on every line of descent |
| `bdsLaw hp` | **the law of the reconstructed tree of the process**, the limit of the truncations |

| Theorem | Statement |
|---|---|
| `bdsStep_apply` | the first-step formula |
| `bdsTrunc_mono` | the truncations increase |
| `bdsTrunc_deficit` | **non-explosion**: the truncation at `n` misses mass at most `(2 r h)ⁿ / n!` |
| `isMarkovKernel_bdsLaw` | so the law is a probability measure at every height |
| `lintegral_bdsLaw` | integrals against the law are limits of integrals against the truncations |
| `bdsStep_bdsLaw` | **the law is the fixed point of the first-step operator** |

This builds the law of the reconstructed tree directly, rather than a measure on whole histories
of the process. The recursion is the Markov branching property, which is how the process is
defined: each lineage is an independent copy, and the first event is exponential. The
truncation at `n` is the law on the event that no line of descent has more than `n` events. The
number of such lines of length `n` has mean at most `(2 r h)ⁿ / n!`, which gives non-explosion.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The kernel `a ↦ c • κ a`. -/
noncomputable def scale (c : ℝ≥0∞) (κ : Kernel α β) : Kernel α β where
  toFun a := c • κ a
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [smul_apply, smul_eq_mul]
    exact (κ.measurable_coe hs).const_mul c

theorem scale_apply (c : ℝ≥0∞) (κ : Kernel α β) (a : α) : scale c κ a = c • κ a := rfl

instance isFiniteKernel_scale {c : ℝ≥0∞} [Fact (c ≠ ∞)] (κ : Kernel α β) [IsFiniteKernel κ] :
    IsFiniteKernel (scale c κ) :=
  ⟨⟨c * κ.bound, ENNReal.mul_lt_top (Ne.lt_top Fact.out) κ.bound_lt_top, fun a => by
      rw [scale_apply, smul_apply, smul_eq_mul]
      exact mul_le_mul_right (measure_le_bound κ a univ) c⟩⟩

end ProbabilityTheory.Kernel

namespace PhyloLean

open ProbabilityTheory

variable (lam mu psi rho : ℝ)

/-- The total rate of events. -/
noncomputable def bdsRate : ℝ := lam + mu + psi

instance (x : ℝ) : Fact (ENNReal.ofReal x ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩

/-- At the present: a tip at height `0` with probability `ρ`, else nothing. -/
noncomputable def bdsPresent : Measure Planar :=
  ENNReal.ofReal rho • Measure.dirac (Planar.tip 0) +
    ENNReal.ofReal (1 - rho) • Measure.dirac Planar.empty

/-- A birth at height `y`: two daughters drawn independently from `K y`, joined at `y`. -/
noncomputable def bdsBirth (K : Kernel ℝ Planar) : Kernel ℝ Planar :=
  (Kernel.deterministic id measurable_id ×ₖ (K ×ₖ K)).map fun z => Planar.join z.1 z.2.1 z.2.2

/-- An event at height `y`: a birth, a death or a sampling, with probabilities `λ/r`, `μ/r` and
`ψ/r`. -/
noncomputable def bdsEvent (K : Kernel ℝ Planar) : Kernel ℝ Planar :=
  Kernel.scale (ENNReal.ofReal (lam / bdsRate lam mu psi)) (bdsBirth K) +
    Kernel.scale (ENNReal.ofReal (mu / bdsRate lam mu psi)) (Kernel.const ℝ (Measure.dirac Planar.empty)) +
    Kernel.scale (ENNReal.ofReal (psi / bdsRate lam mu psi))
      (Kernel.deterministic Planar.tip Planar.measurable_tip)

theorem measurableSet_lt_fst : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
  measurableSet_lt measurable_snd measurable_fst

/-- After the first clock, at time `u` from the start at height `h`: an event at `h - u`, or the
present. -/
noncomputable def bdsAfter (K : Kernel ℝ Planar) : Kernel (ℝ × ℝ) Planar :=
  Kernel.piecewise measurableSet_lt_fst
    ((bdsEvent lam mu psi K).comap (fun p => p.1 - p.2) (by fun_prop))
    (Kernel.const _ (bdsPresent rho))

/-- **The first-step operator**: the first clock rings after an exponential time of rate `r`. -/
noncomputable def bdsStep (K : Kernel ℝ Planar) : Kernel ℝ Planar :=
  (Kernel.const ℝ (expMeasure (bdsRate lam mu psi)) ⊗ₖ bdsAfter lam mu psi rho K).map Prod.snd

/-- The truncations: `F 0 = 0` and `F (n + 1) = step (F n)`. -/
noncomputable def bdsTrunc : ℕ → Kernel ℝ Planar
  | 0 => 0
  | n + 1 => bdsStep lam mu psi rho (bdsTrunc n)

variable {lam mu psi rho}

instance : IsFiniteMeasure (bdsPresent rho) :=
  ⟨by simp [bdsPresent, ENNReal.add_lt_top]⟩

instance (r : ℝ) : SFinite (expMeasure r) := by
  unfold expMeasure gammaMeasure; infer_instance

instance isFiniteKernel_bdsBirth (K : Kernel ℝ Planar) [IsFiniteKernel K] :
    IsFiniteKernel (bdsBirth K) := by
  unfold bdsBirth; infer_instance

instance isFiniteKernel_bdsEvent (K : Kernel ℝ Planar) [IsFiniteKernel K] :
    IsFiniteKernel (bdsEvent lam mu psi K) := by
  unfold bdsEvent; infer_instance

instance isFiniteKernel_bdsAfter (K : Kernel ℝ Planar) [IsFiniteKernel K] :
    IsFiniteKernel (bdsAfter lam mu psi rho K) := by
  unfold bdsAfter; infer_instance

theorem bdsBirth_apply (K : Kernel ℝ Planar) [IsFiniteKernel K] (y : ℝ) {s : Set Planar}
    (hs : MeasurableSet s) :
    bdsBirth K y s = ((K y).prod (K y)) ((fun z : Planar × Planar => Planar.join y z.1 z.2) ⁻¹' s) := by
  rw [bdsBirth, Kernel.map_apply' _ Planar.measurable_join _ hs, Kernel.prod_apply, Kernel.prod_apply,
    Kernel.deterministic_apply, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left
      (Planar.measurable_join hs)]
  rfl

theorem bdsEvent_apply (K : Kernel ℝ Planar) (y : ℝ) (s : Set Planar) :
    bdsEvent lam mu psi K y s =
      ENNReal.ofReal (lam / bdsRate lam mu psi) * bdsBirth K y s +
        ENNReal.ofReal (mu / bdsRate lam mu psi) * Measure.dirac Planar.empty s +
        ENNReal.ofReal (psi / bdsRate lam mu psi) * Measure.dirac (Planar.tip y) s := by
  simp [bdsEvent, Kernel.scale_apply, Kernel.deterministic_apply]

/-- **The first-step formula.** -/
theorem bdsStep_apply (K : Kernel ℝ Planar) [IsFiniteKernel K] (h : ℝ) {s : Set Planar}
    (hs : MeasurableSet s) :
    bdsStep lam mu psi rho K h s = ∫⁻ u, (if u < h then bdsEvent lam mu psi K (h - u) s
      else bdsPresent rho s) ∂expMeasure (bdsRate lam mu psi) := by
  rw [bdsStep, Kernel.map_apply' _ measurable_snd _ hs, Kernel.compProd_apply (measurable_snd hs),
    Kernel.const_apply]
  refine lintegral_congr fun u => ?_
  simp only [bdsAfter, Kernel.piecewise_apply', mem_ofPred_eq, Kernel.comap_apply,
    Kernel.const_apply]
  rfl

/-! ### The truncations are sub-probability kernels, increasing in `n` -/

/-- The rates are non-negative, with a positive total, and `ρ` is a probability. -/
structure BdsParams (lam mu psi rho : ℝ) : Prop where
  lam_nonneg : 0 ≤ lam
  mu_nonneg : 0 ≤ mu
  psi_nonneg : 0 ≤ psi
  rate_pos : 0 < bdsRate lam mu psi
  rho_nonneg : 0 ≤ rho
  rho_le_one : rho ≤ 1

variable (hp : BdsParams lam mu psi rho)
include hp

theorem BdsParams.coeff_sum :
    ENNReal.ofReal (lam / bdsRate lam mu psi) + ENNReal.ofReal (mu / bdsRate lam mu psi) +
      ENNReal.ofReal (psi / bdsRate lam mu psi) = 1 := by
  have hr := hp.rate_pos
  have h1 := div_nonneg hp.lam_nonneg hr.le
  have h2 := div_nonneg hp.mu_nonneg hr.le
  have h3 := div_nonneg hp.psi_nonneg hr.le
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3, ← add_div, ← add_div,
    show lam + mu + psi = bdsRate lam mu psi from rfl, div_self hr.ne', ENNReal.ofReal_one]

theorem BdsParams.present_univ : bdsPresent rho univ = 1 := by
  simp only [bdsPresent, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp.rho_nonneg (by linarith [hp.rho_le_one]), add_sub_cancel,
    ENNReal.ofReal_one]

instance (r : ℝ) [Fact (0 < r)] : IsProbabilityMeasure (expMeasure r) :=
  isProbabilityMeasure_expMeasure Fact.out

omit hp in
theorem isFiniteKernel_of_le_one {K : Kernel ℝ Planar} (hK : ∀ y, K y univ ≤ 1) :
    IsFiniteKernel K :=
  ⟨⟨1, ENNReal.one_lt_top, hK⟩⟩

theorem bdsStep_univ_le {K : Kernel ℝ Planar} (hK : ∀ y, K y univ ≤ 1) (h : ℝ) :
    bdsStep lam mu psi rho K h univ ≤ 1 := by
  have := isFiniteKernel_of_le_one hK
  have : Fact (0 < bdsRate lam mu psi) := ⟨hp.rate_pos⟩
  rw [bdsStep_apply K h MeasurableSet.univ]
  calc ∫⁻ u, (if u < h then bdsEvent lam mu psi K (h - u) univ else bdsPresent rho univ)
        ∂expMeasure (bdsRate lam mu psi)
      ≤ ∫⁻ _, 1 ∂expMeasure (bdsRate lam mu psi) := lintegral_mono fun u => ?_
    _ = 1 := by simp
  split_ifs
  · rw [bdsEvent_apply, bdsBirth_apply K _ MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
      Measure.prod_prod, ← hp.coeff_sum]
    have h1 : K (h - u) univ * K (h - u) univ ≤ 1 := mul_le_one' (hK _) (hK _)
    gcongr
    · exact mul_le_of_le_one_right' h1
    · exact mul_le_of_le_one_right' prob_le_one
    · exact mul_le_of_le_one_right' prob_le_one
  · rw [hp.present_univ]

theorem bdsTrunc_univ_le (n : ℕ) (h : ℝ) : bdsTrunc lam mu psi rho n h univ ≤ 1 := by
  induction n generalizing h with
  | zero => simp [bdsTrunc]
  | succ n ih => exact bdsStep_univ_le hp ih h

theorem isFiniteKernel_bdsTrunc (n : ℕ) : IsFiniteKernel (bdsTrunc lam mu psi rho n) :=
  isFiniteKernel_of_le_one (bdsTrunc_univ_le hp n)

omit hp in
theorem bdsEvent_mono {K K' : Kernel ℝ Planar} [IsFiniteKernel K] [IsFiniteKernel K']
    (hKK : ∀ y, K y ≤ K' y) (y : ℝ) {s : Set Planar} (hs : MeasurableSet s) :
    bdsEvent lam mu psi K y s ≤ bdsEvent lam mu psi K' y s := by
  rw [bdsEvent_apply, bdsEvent_apply, bdsBirth_apply K _ hs, bdsBirth_apply K' _ hs]
  gcongr
  all_goals exact hKK _

omit hp in
/-- The first-step operator is monotone. -/
theorem bdsStep_mono {K K' : Kernel ℝ Planar} [IsFiniteKernel K] [IsFiniteKernel K']
    (hKK : ∀ y, K y ≤ K' y) (h : ℝ) : bdsStep lam mu psi rho K h ≤ bdsStep lam mu psi rho K' h := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [bdsStep_apply K h hs, bdsStep_apply K' h hs]
  refine lintegral_mono fun u => ?_
  split_ifs
  · exact bdsEvent_mono hKK _ hs
  · exact le_rfl

/-- **The truncations increase.** -/
theorem bdsTrunc_mono (n : ℕ) (h : ℝ) :
    bdsTrunc lam mu psi rho n h ≤ bdsTrunc lam mu psi rho (n + 1) h := by
  induction n generalizing h with
  | zero => exact Measure.zero_le _
  | succ n ih =>
    have := isFiniteKernel_bdsTrunc hp n
    have := isFiniteKernel_bdsTrunc hp (n + 1)
    exact bdsStep_mono ih h

/-! ### Non-explosion -/

omit hp in
theorem integral_deficit (c h : ℝ) (n : ℕ) :
    ∫ u in (0 : ℝ)..h, (c * (h - u)) ^ n / n.factorial
      = c ^ n * h ^ (n + 1) / (n + 1).factorial := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => (c * x) ^ n / n.factorial) h]
  simp only [sub_self, sub_zero]
  simp_rw [mul_pow, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow]
  push_cast [Nat.factorial_succ]
  field_simp
  ring

omit hp in
theorem lintegral_deficit {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) (n : ℕ) :
    ∫⁻ u in Ioc 0 h, ENNReal.ofReal (2 * r * ((2 * r * (h - u)) ^ n / n.factorial))
      = ENNReal.ofReal ((2 * r * h) ^ (n + 1) / (n + 1).factorial) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
        have : 0 ≤ h - u := by linarith [hu.2]
        positivity),
    ← intervalIntegral.integral_of_le hh, intervalIntegral.integral_const_mul, integral_deficit]
  congr 1
  ring

omit hp in
theorem exponentialPDF_le {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    exponentialPDF r u ≤ (Ici 0).indicator (fun _ => ENNReal.ofReal r) u := by
  by_cases hu : 0 ≤ u
  · rw [exponentialPDF_of_nonneg hu, indicator_of_mem (mem_Ici.2 hu)]
    refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hr ?_)
    exact Real.exp_le_one_iff.2 (by nlinarith)
  · rw [exponentialPDF_of_neg (not_le.1 hu)]; exact bot_le

omit hp in
/-- Before the first event: the density of the exponential law is at most its rate. -/
theorem lintegral_expMeasure_lt_le {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (h : ℝ) :
    ∫⁻ u, (Iio h).indicator (fun u => f (h - u)) u ∂expMeasure r
      ≤ ∫⁻ u in Ioc 0 h, ENNReal.ofReal r * f (h - u) := by
  have hm : Measurable fun u => (Iio h).indicator (fun u => f (h - u)) u :=
    (hf.comp (measurable_const.sub measurable_id)).indicator measurableSet_Iio
  have hpdf : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [show expMeasure r = volume.withDensity (exponentialPDF r) from rfl,
    lintegral_withDensity_eq_lintegral_mul _ hpdf hm, ← setLIntegral_congr Ico_ae_eq_Ioc,
    ← lintegral_indicator measurableSet_Ico]
  refine lintegral_mono fun u => ?_
  simp only [Pi.mul_apply]
  by_cases hu : u ∈ Ico 0 h
  · rw [indicator_of_mem hu, indicator_of_mem (mem_Iio.2 hu.2)]
    have := exponentialPDF_le hr u
    rw [indicator_of_mem (mem_Ici.2 hu.1)] at this
    exact mul_le_mul' this le_rfl
  · rw [indicator_of_notMem hu]
    by_cases h0 : 0 ≤ u
    · rw [indicator_of_notMem (fun h' => hu ⟨h0, h'⟩), mul_zero]
    · rw [exponentialPDF_of_neg (not_le.1 h0), zero_mul]

omit hp in
/-- With `m ≤ 1` and `1 ≤ m + c`: `a ≤ a m² + 2 c` for `a ≤ 1`, since `1 - m² ≤ 2 (1 - m)`. -/
theorem ennreal_deficit {a m c : ℝ≥0∞} (ha : a ≤ 1) (hm : m ≤ 1) (h : 1 ≤ m + c) :
    a ≤ a * (m * m) + 2 * c := by
  by_cases hc : 1 ≤ c
  · calc a ≤ 1 := ha
      _ ≤ 2 * c := le_trans (by norm_num) (mul_le_mul' le_rfl hc)
      _ ≤ _ := le_add_self
  · push Not at hc
    lift a to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top ha
    lift m to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hm
    lift c to NNReal using hc.ne_top
    norm_cast at *
    rw [← NNReal.coe_le_coe] at *
    push_cast at *
    have h0 := NNReal.coe_nonneg a
    have h1 := NNReal.coe_nonneg m
    -- a m² + 2c - a = 2 (1 - m)(1 - a) + a (1 - m)² + 2 (m + c - 1)
    have p1 := mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 ha)
    have p2 := mul_nonneg h0 (mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hm))
    linear_combination 2 * p1 + p2 + 2 * h

/-- **Non-explosion**: the truncation at `n` misses mass at most `(2 r h)ⁿ / n!`. -/
@[cites harris1963
  "the linear birth–death process does not explode"]
theorem bdsTrunc_deficit (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    1 ≤ bdsTrunc lam mu psi rho n h univ +
      ENNReal.ofReal ((2 * bdsRate lam mu psi * h) ^ n / n.factorial) := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    have := isFiniteKernel_bdsTrunc hp n
    have : Fact (0 < bdsRate lam mu psi) := ⟨hp.rate_pos⟩
    set r := bdsRate lam mu psi with hr_def
    have hr : 0 ≤ r := hp.rate_pos.le
    set K := bdsTrunc lam mu psi rho n with hK
    set c : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal ((2 * r * y) ^ n / n.factorial) with hc
    have hcm : Measurable c := by fun_prop
    set g : ℝ → ℝ≥0∞ := fun u => if u < h then bdsEvent lam mu psi K (h - u) univ
      else bdsPresent rho univ with hg
    have hpt : ∀ u, 1 ≤ g u + (Iio h).indicator (fun u => 2 * c (h - u)) u := by
      intro u
      simp only [hg]
      split_ifs with hu
      · rw [indicator_of_mem hu, bdsEvent_apply, bdsBirth_apply K _ MeasurableSet.univ,
          preimage_univ, ← univ_prod_univ, Measure.prod_prod,
          Measure.dirac_apply_of_mem (mem_univ _), Measure.dirac_apply_of_mem (mem_univ _)]
        have hk := ih (h := h - u) (by linarith)
        have ha : ENNReal.ofReal (lam / r) ≤ 1 := by
          rw [← hp.coeff_sum, add_assoc]; exact le_self_add
        have key := ennreal_deficit ha (bdsTrunc_univ_le hp n (h - u)) hk
        calc (1 : ℝ≥0∞) = _ := hp.coeff_sum.symm
          _ ≤ (ENNReal.ofReal (lam / r) * (K (h - u) univ * K (h - u) univ) + 2 * c (h - u)) +
              ENNReal.ofReal (mu / r) + ENNReal.ofReal (psi / r) := by gcongr
          _ = _ := by simp only [mul_one]; ring
      · rw [indicator_of_notMem hu, add_zero, hp.present_univ]
    have hgm : Measurable fun u => (Iio h).indicator (fun u => 2 * c (h - u)) u :=
      ((hcm.comp (measurable_const.sub measurable_id)).const_mul 2).indicator measurableSet_Iio
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂expMeasure r := by simp
      _ ≤ ∫⁻ u, (g u + (Iio h).indicator (fun u => 2 * c (h - u)) u) ∂expMeasure r :=
          lintegral_mono hpt
      _ = ∫⁻ u, g u ∂expMeasure r +
            ∫⁻ u, (Iio h).indicator (fun u => 2 * c (h - u)) u ∂expMeasure r :=
          lintegral_add_right _ hgm
      _ ≤ _ := by
          gcongr
          · rw [bdsTrunc, bdsStep_apply K h MeasurableSet.univ]
          · refine (lintegral_expMeasure_lt_le hr (f := fun y => 2 * c y) (by fun_prop) h).trans ?_
            rw [← lintegral_deficit hr hh n]
            refine setLIntegral_mono' measurableSet_Ioc fun u hu => le_of_eq ?_
            have : 0 ≤ (2 * r * (h - u)) ^ n / n.factorial := by
              have : 0 ≤ h - u := by linarith [hu.2]
              positivity
            simp only [hc]
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul hr]
            ring_nf

/-- Before the present nothing happens: the truncations at a negative height are the law at the
present. -/
theorem bdsTrunc_univ_of_neg (n : ℕ) {h : ℝ} (hh : h < 0) :
    bdsTrunc lam mu psi rho (n + 1) h univ = 1 := by
  have := isFiniteKernel_bdsTrunc hp n
  have : Fact (0 < bdsRate lam mu psi) := ⟨hp.rate_pos⟩
  have hnull : expMeasure (bdsRate lam mu psi) (Iio h) = 0 := by
    rw [show expMeasure (bdsRate lam mu psi) = volume.withDensity
      (exponentialPDF (bdsRate lam mu psi)) from rfl, withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos hh.le
  rw [bdsTrunc, bdsStep_apply _ h MeasurableSet.univ]
  calc ∫⁻ u, _ ∂expMeasure (bdsRate lam mu psi) = ∫⁻ _, 1 ∂expMeasure (bdsRate lam mu psi) := by
        refine lintegral_congr_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with u hu
        rw [ite_eq_right_iff.2 fun h' => absurd (mem_Iio.2 h') hu, hp.present_univ]
    _ = 1 := by simp

/-- **Non-explosion**: the total mass of the truncations tends to `1`. -/
theorem tendsto_bdsTrunc_univ (h : ℝ) :
    Filter.Tendsto (fun n => bdsTrunc lam mu psi rho n h univ) Filter.atTop (nhds 1) := by
  rcases lt_or_ge h 0 with hh | hh
  · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact bdsTrunc_univ_of_neg hp m hh
  · have hc := (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * bdsRate lam mu psi * h))
    have h0 := ENNReal.tendsto_ofReal hc
    rw [ENNReal.ofReal_zero] at h0
    have hc' := ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at hc'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hc' tendsto_const_nhds (fun n => ?_)
      (fun n => bdsTrunc_univ_le hp n h)
    exact tsub_le_iff_right.2 (bdsTrunc_deficit hp n hh)

/-! ### The law of the process -/

omit hp in
theorem measurable_sub_kernel {K K' : Kernel ℝ Planar} [IsFiniteKernel K]
    (hle : ∀ h, K h ≤ K' h) : Measurable fun h => K' h - K h := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [Measure.sub_apply hs (hle _)]
  exact (K'.measurable_coe hs).sub (K.measurable_coe hs)

/-- The increments of the truncations. -/
noncomputable def bdsInc (n : ℕ) : Kernel ℝ Planar where
  toFun h := bdsTrunc lam mu psi rho (n + 1) h - bdsTrunc lam mu psi rho n h
  measurable' := by
    have := isFiniteKernel_bdsTrunc hp n
    exact measurable_sub_kernel (bdsTrunc_mono hp n)

/-- **The law of the reconstructed tree of the birth-death-sampling process** started from one
lineage at height `h`: the limit of the truncations. -/
noncomputable def bdsLaw : Kernel ℝ Planar := Kernel.sum (bdsInc hp)

theorem sum_bdsInc (N : ℕ) (h : ℝ) :
    ∑ k ∈ Finset.range N, bdsInc hp k h = bdsTrunc lam mu psi rho N h := by
  induction N with
  | zero => simp [bdsTrunc]
  | succ N ih =>
    have := isFiniteKernel_bdsTrunc hp N
    rw [Finset.sum_range_succ, ih, add_comm]
    exact Measure.sub_add_cancel_of_le (bdsTrunc_mono hp N h)

/-- Integrals against the law are limits of integrals against the truncations. -/
theorem lintegral_bdsLaw (f : Planar → ℝ≥0∞) (h : ℝ) :
    ∫⁻ x, f x ∂bdsLaw hp h = ⨆ N, ∫⁻ x, f x ∂bdsTrunc lam mu psi rho N h := by
  rw [bdsLaw, Kernel.sum_apply, lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun N => ?_
  rw [← sum_bdsInc hp N h]
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, lintegral_add_measure, ih]

theorem bdsLaw_apply {s : Set Planar} (hs : MeasurableSet s) (h : ℝ) :
    bdsLaw hp h s = ⨆ N, bdsTrunc lam mu psi rho N h s := by
  have := lintegral_bdsLaw hp (s.indicator 1) h
  simp only [lintegral_indicator_one hs] at this
  exact this

theorem bdsTrunc_le_bdsLaw (N : ℕ) (h : ℝ) : bdsTrunc lam mu psi rho N h ≤ bdsLaw hp h :=
  Measure.le_iff.2 fun s hs => by
    rw [bdsLaw_apply hp hs]; exact le_iSup (fun N => bdsTrunc lam mu psi rho N h s) N

/-- **The law is a probability measure at every height**: the process does not explode. -/
instance isMarkovKernel_bdsLaw : IsMarkovKernel (bdsLaw hp) := by
  refine ⟨fun h => ⟨?_⟩⟩
  rw [bdsLaw_apply hp MeasurableSet.univ]
  exact le_antisymm (iSup_le fun N => bdsTrunc_univ_le hp N h)
    (le_of_tendsto' (tendsto_bdsTrunc_univ hp h)
      fun N => le_iSup (fun N => bdsTrunc lam mu psi rho N h univ) N)

/-! ### The law is the fixed point of the first step -/

theorem bdsTrunc_mono' {N N' : ℕ} (hN : N ≤ N') (h : ℝ) :
    bdsTrunc lam mu psi rho N h ≤ bdsTrunc lam mu psi rho N' h :=
  (monotone_nat_of_le_succ (f := fun N => bdsTrunc lam mu psi rho N h)
    fun n => bdsTrunc_mono hp n h) hN

omit hp in
theorem iSup_iSup_diag {f : ℕ → ℕ → ℝ≥0∞} (h1 : ∀ N, Monotone fun M => f M N)
    (h2 : ∀ M, Monotone (f M)) : ⨆ M, ⨆ N, f M N = ⨆ n, f n n :=
  le_antisymm (iSup₂_le fun M N => le_iSup_of_le (max M N)
      ((h1 N (le_max_left M N)).trans (h2 _ (le_max_right M N))))
    (iSup_le fun n => le_iSup₂_of_le n n le_rfl)

/-- The product of the law with itself is the limit of the products of the truncations. -/
theorem prod_bdsLaw (y : ℝ) {t : Set (Planar × Planar)} (ht : MeasurableSet t) :
    (bdsLaw hp y).prod (bdsLaw hp y) t
      = ⨆ n, (bdsTrunc lam mu psi rho n y).prod (bdsTrunc lam mu psi rho n y) t := by
  have hF := isFiniteKernel_bdsTrunc hp
  rw [Measure.prod_apply ht, lintegral_bdsLaw]
  simp_rw [bdsLaw_apply hp (measurable_prodMk_left ht)]
  have : ∀ M, ∫⁻ x, ⨆ N, bdsTrunc lam mu psi rho N y (Prod.mk x ⁻¹' t) ∂bdsTrunc lam mu psi rho M y
      = ⨆ N, ∫⁻ x, bdsTrunc lam mu psi rho N y (Prod.mk x ⁻¹' t) ∂bdsTrunc lam mu psi rho M y :=
    fun M => lintegral_iSup (fun N => measurable_measure_prodMk_left ht)
      fun N N' hN x => bdsTrunc_mono' hp hN y _
  simp_rw [this]
  refine (iSup_iSup_diag (f := fun M N => ∫⁻ x, bdsTrunc lam mu psi rho N y (Prod.mk x ⁻¹' t)
      ∂bdsTrunc lam mu psi rho M y)
    (fun N M M' hM => lintegral_mono' (bdsTrunc_mono' hp hM y) le_rfl)
    (fun M N N' hN => lintegral_mono fun x => bdsTrunc_mono' hp hN y _)).trans ?_
  exact iSup_congr fun n => (Measure.prod_apply ht).symm

theorem bdsEvent_bdsLaw (y : ℝ) {s : Set Planar} (hs : MeasurableSet s) :
    bdsEvent lam mu psi (bdsLaw hp) y s
      = ⨆ n, bdsEvent lam mu psi (bdsTrunc lam mu psi rho n) y s := by
  have hF := isFiniteKernel_bdsTrunc hp
  simp_rw [bdsEvent_apply, bdsBirth_apply _ _ hs]
  rw [prod_bdsLaw hp y (Planar.measurable_join_right y hs), ENNReal.mul_iSup, ENNReal.iSup_add,
    ENNReal.iSup_add]

/-- **The law of the process is the fixed point of the first-step operator.** -/
theorem bdsStep_bdsLaw : bdsStep lam mu psi rho (bdsLaw hp) = bdsLaw hp := by
  have hF := isFiniteKernel_bdsTrunc hp
  ext h s hs
  rw [bdsStep_apply _ h hs, bdsLaw_apply hp hs h]
  have hg : ∀ u, (if u < h then bdsEvent lam mu psi (bdsLaw hp) (h - u) s else bdsPresent rho s)
      = ⨆ n, (if u < h then bdsEvent lam mu psi (bdsTrunc lam mu psi rho n) (h - u) s
          else bdsPresent rho s) := by
    intro u
    split_ifs
    · exact bdsEvent_bdsLaw hp _ hs
    · exact iSup_const.symm
  simp_rw [hg]
  refine (lintegral_iSup (fun n => Measurable.ite measurableSet_Iio
      ((Kernel.measurable_coe _ hs).comp (measurable_const.sub measurable_id)) measurable_const)
    (fun n n' hn u => by
      dsimp only
      split_ifs
      · exact bdsEvent_mono (fun y => bdsTrunc_mono' hp hn y) _ hs
      · exact le_rfl)).trans ?_
  have e : ∀ n, ∫⁻ u, (if u < h then bdsEvent lam mu psi (bdsTrunc lam mu psi rho n) (h - u) s
      else bdsPresent rho s) ∂expMeasure (bdsRate lam mu psi)
      = bdsTrunc lam mu psi rho (n + 1) h s := fun n => (bdsStep_apply _ h hs).symm
  refine (iSup_congr e).trans ?_
  exact (Monotone.iSup_nat_add (f := fun n => bdsTrunc lam mu psi rho n h s)
    (fun n n' hn => bdsTrunc_mono' hp hn h s) 1)

end PhyloLean
