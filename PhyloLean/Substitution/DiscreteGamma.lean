import PhyloLean.Cites
import PhyloLean.Substitution.SiteRates
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The discretised gamma model of rate variation

Yang's (1994) discretised gamma: the rates of the sites follow a gamma law with shape `α` and rate
`α`, so with mean one, cut into `K` classes of equal probability `1 / K` at its quantiles
`0 = q 0 < q 1 < … < q (K - 1) < q K = ∞`; each class gets the weight `1 / K` and, as its rate, the
mean of the gamma law over the class. The rates then have mean one, so they make a mixture of rates
for `mixLik`, with invariant sites added by `IsRateMixture.withInvariant` (the "+Γ+I" model).

| Object | Meaning |
|---|---|
| `gammaDens α x` | the density of the gamma law of shape and rate `α`, `α^α x^(α-1) e^{-αx} / Γ(α)` on `x ≥ 0` |
| `gammaMass α t`, `gammaPartialMean α t` | `∫_0^t f` and `∫_0^t x f(x) dx` |
| `gammaCut α K c` | the quantile `q c`, for `0 < c < K`: `∫_0^{q c} f = c / K` |
| `gammaRates α K c` | `K ∫_{q c}^{q (c+1)} x f(x) dx`: the mean of the gamma law over class `c` |

| Theorem | Statement |
|---|---|
| `integral_gammaDens`, `integral_mul_gammaDens` | the gamma law of shape and rate `α` has mass one and mean one |
| `gammaMass_gammaCut` | the quantiles exist: `∫_0^{q c} f = c / K` |
| `gammaCut_strictMono` | the quantiles increase |
| `gammaRates_eq` | the rate of a class is `K` times the integral of `x f(x)` over the class |
| `isRateMixture_gammaRates` | **the discretised gamma, equal weights `1 / K` and these rates, is a mixture of rates of mean one** |
-/

open MeasureTheory Set Real Filter Topology ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### The gamma law of mean one -/

/-- The density of the gamma law with shape `α` and rate `α`, which has mean one. -/
noncomputable def gammaDens (α x : ℝ) : ℝ := gammaPDFReal α α x

variable {α : ℝ}

theorem gammaDens_nonneg (hα : 0 < α) (x : ℝ) : 0 ≤ gammaDens α x :=
  gammaPDFReal_nonneg hα hα x

theorem gammaDens_of_pos (x : ℝ) (hx : 0 < x) :
    gammaDens α x = α ^ α / Gamma α * (x ^ (α - 1) * exp (-(α * x))) := by
  simp [gammaDens, gammaPDFReal, hx.le, mul_assoc]

theorem integrableOn_rpow_mul_exp_neg (hα : 0 < α) {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun x : ℝ => x ^ s * exp (-(α * x))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos hα
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [rpow_one, neg_mul]

theorem integrableOn_gammaDens (hα : 0 < α) : IntegrableOn (gammaDens α) (Ioi 0) := by
  refine IntegrableOn.congr_fun (Integrable.const_mul
    (integrableOn_rpow_mul_exp_neg hα (s := α - 1) (by linarith)) (α ^ α / Gamma α))
    (fun x hx => ?_) measurableSet_Ioi
  exact (gammaDens_of_pos x hx).symm

theorem integrableOn_mul_gammaDens (hα : 0 < α) :
    IntegrableOn (fun x => x * gammaDens α x) (Ioi 0) := by
  refine IntegrableOn.congr_fun (Integrable.const_mul
    (integrableOn_rpow_mul_exp_neg hα (s := α) (by linarith)) (α ^ α / Gamma α))
    (fun x (hx : 0 < x) => ?_) measurableSet_Ioi
  rw [gammaDens_of_pos x hx]
  have : x ^ α = x * x ^ (α - 1) := by
    rw [← rpow_one_add' hx.le (by linarith)]
    · ring_nf
  rw [this]
  ring

/-- **The gamma law of shape and rate `α` has mass one.** -/
theorem integral_gammaDens (hα : 0 < α) : ∫ x in Ioi 0, gammaDens α x = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => gammaDens_of_pos (α := α) x (mem_Ioi.1 hx)),
    integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hα hα, one_div, inv_rpow hα.le]
  have hG : Gamma α ≠ 0 := (Gamma_pos_of_pos hα).ne'
  have hp : α ^ α ≠ 0 := (rpow_pos_of_pos hα _).ne'
  field_simp

/-- **The gamma law of shape and rate `α` has mean one.** -/
theorem integral_mul_gammaDens (hα : 0 < α) : ∫ x in Ioi 0, x * gammaDens α x = 1 := by
  have e : ∀ x ∈ Ioi (0 : ℝ), x * gammaDens α x
      = α ^ α / Gamma α * (x ^ (α + 1 - 1) * exp (-(α * x))) := by
    intro x (hx : 0 < x)
    rw [gammaDens_of_pos x hx, add_sub_cancel_right]
    have : x ^ α = x * x ^ (α - 1) := by
      rw [← rpow_one_add' hx.le (by linarith)]
      · ring_nf
    rw [this]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hα, Gamma_add_one hα.ne', one_div,
    inv_rpow hα.le, rpow_add_one hα.ne']
  have hG : Gamma α ≠ 0 := (Gamma_pos_of_pos hα).ne'
  have hp : α ^ α ≠ 0 := (rpow_pos_of_pos hα _).ne'
  field_simp

/-! ### Mass and partial mean from `0` -/

/-- The density, set to `0` off `(0, ∞)`. -/
noncomputable def gammaDens' (α : ℝ) : ℝ → ℝ := (Ioi 0).indicator (gammaDens α)

/-- `x` times the density, set to `0` off `(0, ∞)`. -/
noncomputable def gammaMoment' (α : ℝ) : ℝ → ℝ := (Ioi 0).indicator fun x => x * gammaDens α x

theorem integrable_gammaDens' (hα : 0 < α) : Integrable (gammaDens' α) :=
  (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_gammaDens hα)

theorem integrable_gammaMoment' (hα : 0 < α) : Integrable (gammaMoment' α) :=
  (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_mul_gammaDens hα)

theorem gammaDens'_nonneg (hα : 0 < α) (x : ℝ) : 0 ≤ gammaDens' α x :=
  indicator_nonneg (fun x _ => gammaDens_nonneg hα x) x

theorem gammaMoment'_nonneg (hα : 0 < α) (x : ℝ) : 0 ≤ gammaMoment' α x :=
  indicator_nonneg (fun x (hx : 0 < x) => mul_nonneg hx.le (gammaDens_nonneg hα x)) x

/-- The mass of the gamma law on `(0, t]`. -/
noncomputable def gammaMass (α t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, gammaDens' α x

/-- The partial mean of the gamma law on `(0, t]`: `∫_0^t x f(x) dx`. -/
noncomputable def gammaPartialMean (α t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, gammaMoment' α x

theorem continuous_gammaMass (hα : 0 < α) : Continuous (gammaMass α) :=
  intervalIntegral.continuous_primitive (fun _ _ => (integrable_gammaDens' hα).intervalIntegrable) 0

theorem tendsto_gammaMass (hα : 0 < α) : Tendsto (gammaMass α) atTop (𝓝 1) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 (integrable_gammaDens' hα).integrableOn
    tendsto_id
  have e : ∫ x in Ioi (0 : ℝ), gammaDens' α x = 1 := by
    rw [gammaDens', setIntegral_indicator measurableSet_Ioi, inter_self, integral_gammaDens hα]
  rw [e] at h
  exact h

/-- Both are increasing from `0`. -/
theorem gammaMass_mono (hα : 0 < α) {s t : ℝ} (hst : s ≤ t) :
    gammaMass α s ≤ gammaMass α t := by
  unfold gammaMass
  have h := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := s) (c := t)
    ((integrable_gammaDens' hα).intervalIntegrable) ((integrable_gammaDens' hα).intervalIntegrable)
  have := intervalIntegral.integral_nonneg (μ := volume) hst fun u _ => gammaDens'_nonneg hα u
  linarith

theorem gammaPartialMean_mono (hα : 0 < α) {s t : ℝ} (hst : s ≤ t) :
    gammaPartialMean α s ≤ gammaPartialMean α t := by
  unfold gammaPartialMean
  have h := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := s) (c := t)
    ((integrable_gammaMoment' hα).intervalIntegrable)
    ((integrable_gammaMoment' hα).intervalIntegrable)
  have := intervalIntegral.integral_nonneg (μ := volume) hst fun u _ => gammaMoment'_nonneg hα u
  linarith

theorem gammaPartialMean_le_one (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) : gammaPartialMean α t ≤ 1 := by
  unfold gammaPartialMean
  rw [intervalIntegral.integral_of_le ht]
  calc ∫ x in Ioc 0 t, gammaMoment' α x ≤ ∫ x in Ioi 0, gammaMoment' α x :=
        setIntegral_mono_set (integrable_gammaMoment' hα).integrableOn
          (ae_of_all _ (gammaMoment'_nonneg hα)) (Eventually.of_forall fun x (hx : x ∈ Ioc 0 t) => Ioc_subset_Ioi_self hx)
    _ = 1 := by
        rw [gammaMoment', setIntegral_indicator measurableSet_Ioi, inter_self,
          integral_mul_gammaDens hα]

/-! ### The quantiles -/

/-- **The quantiles exist**: every probability in `(0, 1)` is the mass of `(0, q]` for some
`q > 0`. -/
theorem exists_gammaQuantile (hα : 0 < α) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ q, 0 < q ∧ gammaMass α q = p := by
  obtain ⟨b, hb⟩ := ((tendsto_gammaMass hα).eventually (lt_mem_nhds hp1)).exists_forall_of_atTop
  set b' := max b 0
  have h0 : gammaMass α 0 = 0 := intervalIntegral.integral_same
  have hb' : p < gammaMass α b' := hb b' (le_max_left _ _)
  obtain ⟨q, hq, hqp⟩ := intermediate_value_Icc (le_max_right b 0)
    (continuous_gammaMass hα).continuousOn ⟨by rw [h0]; exact hp0.le, hb'.le⟩
  refine ⟨q, lt_of_le_of_ne hq.1 fun h => ?_, hqp⟩
  rw [← h, h0] at hqp
  exact hp0.ne' hqp.symm

theorem exists_gammaCut (hα : 0 < α) {K c : ℕ} (hc0 : 0 < c) (hcK : c < K) :
    ∃ q, 0 < q ∧ gammaMass α q = c / K :=
  exists_gammaQuantile hα (div_pos (by exact_mod_cast hc0) (by exact_mod_cast hc0.trans hcK))
    ((div_lt_one (by exact_mod_cast hc0.trans hcK)).2 (by exact_mod_cast hcK))

open Classical in
/-- The `c`-th of the `K`-quantiles of the gamma law, for `0 < c < K`; `0` otherwise. -/
noncomputable def gammaCut (α : ℝ) (K c : ℕ) : ℝ :=
  if h : 0 < α ∧ 0 < c ∧ c < K then Classical.choose (exists_gammaCut h.1 h.2.1 h.2.2) else 0

theorem gammaCut_spec (hα : 0 < α) {K c : ℕ} (hc0 : 0 < c) (hcK : c < K) :
    0 < gammaCut α K c ∧ gammaMass α (gammaCut α K c) = c / K := by
  have h : 0 < α ∧ 0 < c ∧ c < K := ⟨hα, hc0, hcK⟩
  simp only [gammaCut, h, and_self, ↓reduceDIte]
  exact Classical.choose_spec (exists_gammaCut hα hc0 hcK)

theorem gammaCut_of_not {K c : ℕ} (h : ¬ (0 < c ∧ c < K)) : gammaCut α K c = 0 := by
  unfold gammaCut
  split_ifs with h'
  · exact absurd ⟨h'.2.1, h'.2.2⟩ h
  · rfl

theorem gammaCut_zero (K : ℕ) : gammaCut α K 0 = 0 := gammaCut_of_not fun h => lt_irrefl 0 h.1

theorem gammaCut_nonneg (hα : 0 < α) (K c : ℕ) : 0 ≤ gammaCut α K c := by
  by_cases h : 0 < c ∧ c < K
  · exact (gammaCut_spec hα h.1 h.2).1.le
  · rw [gammaCut_of_not h]

/-- **The quantiles' masses**: `∫_0^{q c} f = c / K` for `0 < c < K`. -/
theorem gammaMass_gammaCut (hα : 0 < α) {K c : ℕ} (hc0 : 0 < c) (hcK : c < K) :
    gammaMass α (gammaCut α K c) = c / K :=
  (gammaCut_spec hα hc0 hcK).2

/-- **The quantiles increase.** -/
theorem gammaCut_strictMono (hα : 0 < α) {K c c' : ℕ} (hc0 : 0 < c) (hcc' : c < c')
    (hc'K : c' < K) : gammaCut α K c < gammaCut α K c' := by
  by_contra h
  push Not at h
  have h1 := gammaMass_mono hα h
  rw [gammaMass_gammaCut hα hc0 (hcc'.trans hc'K),
    gammaMass_gammaCut hα (hc0.trans hcc') hc'K] at h1
  have hK : (0 : ℝ) < K := by exact_mod_cast hc0.trans (hcc'.trans hc'K)
  have : (c' : ℝ) / K ≤ c / K := h1
  rw [div_le_div_iff_of_pos_right hK] at this
  exact absurd this (not_le.2 (by exact_mod_cast hcc'))

theorem gammaCut_mono (hα : 0 < α) {K c c' : ℕ} (hcc' : c ≤ c') (hc'K : c' < K) :
    gammaCut α K c ≤ gammaCut α K c' := by
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · rw [gammaCut_zero]
    exact gammaCut_nonneg hα K c'
  rcases hcc'.lt_or_eq with h | rfl
  · exact (gammaCut_strictMono hα hc0 h hc'K).le
  · exact le_rfl

/-! ### The rates -/

/-- The partial mean up to the `c`-th quantile; `1`, the whole mean, from `c = K` on. -/
noncomputable def gammaMeanAt (α : ℝ) (K c : ℕ) : ℝ :=
  if c < K then gammaPartialMean α (gammaCut α K c) else 1

/-- **The rates of the discretised gamma**: `K` times the integral of `x f(x)` over the `c`-th class
`(q c, q (c + 1)]`, which has probability `1 / K`: the mean of the gamma law over the class. -/
noncomputable def gammaRates (α : ℝ) (K : ℕ) (c : Fin K) : ℝ :=
  K * (gammaMeanAt α K (c + 1) - gammaMeanAt α K c)

theorem gammaMeanAt_zero (K : ℕ) (hK : 0 < K) : gammaMeanAt α K 0 = 0 := by
  simp only [gammaMeanAt, hK, ↓reduceIte, gammaCut_zero]
  exact intervalIntegral.integral_same

theorem gammaMeanAt_mono (hα : 0 < α) (K : ℕ) {c c' : ℕ} (hcc' : c ≤ c') :
    gammaMeanAt α K c ≤ gammaMeanAt α K c' := by
  unfold gammaMeanAt
  by_cases hc' : c' < K
  · simp only [lt_of_le_of_lt hcc' hc', hc', ↓reduceIte]
    exact gammaPartialMean_mono hα (gammaCut_mono hα hcc' hc')
  · simp only [hc', ↓reduceIte]
    split_ifs
    · exact gammaPartialMean_le_one hα (gammaCut_nonneg hα K c)
    · exact le_rfl

/-- The rate of a class that is not the last is `K ∫_{q c}^{q (c + 1)} x f(x) dx`. -/
theorem gammaRates_eq (hα : 0 < α) {K : ℕ} (c : Fin K) (hc : (c : ℕ) + 1 < K) :
    gammaRates α K c
      = K * ∫ x in gammaCut α K c..gammaCut α K (c + 1), gammaMoment' α x := by
  simp only [gammaRates, gammaMeanAt, hc, c.isLt, ↓reduceIte, gammaPartialMean]
  rw [intervalIntegral.integral_interval_sub_left
      (integrable_gammaMoment' hα).intervalIntegrable
      (integrable_gammaMoment' hα).intervalIntegrable]

/-- **The discretised gamma is a mixture of rates of mean one**: `K` classes of weight `1 / K`,
each with the mean of the gamma law of shape and rate `α` over the class as its rate. -/
@[cites yang1994
  "gamma-distributed rates across sites, discretised into `K` equal-probability classes with \
  their means as rates"
  with PhyloLean.gammaRates]
theorem isRateMixture_gammaRates (hα : 0 < α) {K : ℕ} (hK : 0 < K) :
    IsRateMixture (fun _ : Fin K => (1 : ℝ) / K) (gammaRates α K) where
  weight_nonneg _ := by positivity
  sum_weight := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rate_nonneg c := by
    unfold gammaRates
    exact mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.2 (gammaMeanAt_mono hα K (Nat.le_succ _)))
  mean_rate := by
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    have e : ∀ c : Fin K, 1 / (K : ℝ) * gammaRates α K c
        = gammaMeanAt α K (c + 1) - gammaMeanAt α K c := by
      intro c
      rw [gammaRates]
      field_simp
    simp_rw [e]
    rw [Fin.sum_univ_eq_sum_range (fun c => gammaMeanAt α K (c + 1) - gammaMeanAt α K c),
      Finset.sum_range_sub, gammaMeanAt_zero K hK]
    simp [gammaMeanAt]

end PhyloLean
