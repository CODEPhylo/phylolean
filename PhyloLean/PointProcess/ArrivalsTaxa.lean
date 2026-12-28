import PhyloLean.PointProcess.PoissonCoalescent
import PhyloLean.Coalescent.VaryingDensity
import PhyloLean.BirthDeath.Forward.Labelled

/-!
# The arrivals taxa law: the ages of a given number of taxa, sampled by a Poisson process

Sampling runs back from an age `a` as a Poisson process with the cumulative intensity `S`, an
order isomorphism of the line, so that the intensity is `S'` and its integral diverges. Given that
there are `m` further taxa, their ages are the first `m` arrivals after `a`, labelled uniformly at
random: the arrivals of a Poisson process of rate one after `S a`, carried back by `S`.

Its density is `1/m! · ∏ᵢ S'(tᵢ) · exp (-(S (max t) - S a))` on `(a, ∞)^m`: the intensity at each
age, and no sampling between `a` and the oldest. It is a law of the ages given the number of taxa,
where the Poisson taxa law on a fixed window (`poissonTaxaLaw`) is a law of the number too.

| Statement | Declaration |
|---|---|
| the latest of an age and a family of ages | `lastTime` |
| the first `m` arrivals of a Poisson process of rate one after `c`, labelled | `unitArrivals` |
| it is a probability measure: `∫ e^{-(max v - c)} dv = m!` over `(c, ∞)^m` | `lintegral_unitArrivals_dens`, `isProbabilityMeasure_unitArrivals` |
| **the arrivals taxa law**, a probability measure | `arrivalsLaw`, `isProbabilityMeasure_arrivalsLaw` |
| its density, for `S` differentiable off a countable set | `lintegral_arrivalsLaw` |
| the law of `n + 1` taxa, the youngest at `a` with a label uniform at random, a probability measure | `arrivalsTaxaLaw`, `isProbabilityMeasure_arrivalsTaxaLaw` |
-/

open MeasureTheory Set
open scoped ENNReal Nat

namespace PhyloLean

/-- The latest of the age `c` and the ages `v`. -/
def lastTime {m : ℕ} (c : ℝ) (v : Fin m → ℝ) : ℝ := Finset.univ.fold max c v

theorem lastTime_lt_iff {m : ℕ} {c : ℝ} {v : Fin m → ℝ} {x : ℝ} :
    lastTime c v < x ↔ c < x ∧ ∀ i, v i < x := by
  simp [lastTime, Finset.fold_max_lt]

theorem le_lastTime {m : ℕ} (c : ℝ) (v : Fin m → ℝ) : c ≤ lastTime c v := by
  simp [lastTime, Finset.le_fold_max]

theorem measurable_lastTime {m : ℕ} (c : ℝ) : Measurable (lastTime (m := m) c) := by
  refine measurable_of_Iio fun x => ?_
  have : lastTime (m := m) c ⁻¹' Iio x = {v | c < x} ∩ ⋂ i, {v | v i < x} := by
    ext v; simp [lastTime_lt_iff]
  rw [this]
  exact (MeasurableSet.const _).inter
    (MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const)

/-- An order isomorphism carries the latest age to the latest. -/
theorem apply_lastTime {m : ℕ} (S : ℝ ≃o ℝ) (a : ℝ) (t : Fin m → ℝ) :
    S (lastTime a t) = lastTime (S a) fun i => S (t i) := by
  refine eq_of_forall_gt_iff fun x => ?_
  rw [lastTime_lt_iff, ← S.lt_symm_apply, lastTime_lt_iff]
  simp [S.lt_symm_apply]

/-! ### Rate one -/

/-- The ages of the first `m` arrivals after `c` of a Poisson process of rate one, labelled
uniformly at random: the density `e^{-(max v - c)} / m!` on `(c, ∞)^m`. -/
noncomputable def unitArrivals (c : ℝ) (m : ℕ) : Measure (Fin m → ℝ) :=
  ((m ! : ℕ) : ℝ≥0∞)⁻¹ • (Measure.pi fun _ : Fin m => volume.restrict (Ioi c)).withDensity
    fun v => ENNReal.ofReal (Real.exp (-(lastTime c v - c)))

theorem measurable_unitDens (c : ℝ) (m : ℕ) :
    Measurable fun v : Fin m → ℝ => ENNReal.ofReal (Real.exp (-(lastTime c v - c))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_lastTime c).sub_const c).neg)

theorem lintegral_exp_neg_Ioi (L : ℝ) :
    ∫⁻ x in Ioi L, ENNReal.ofReal (Real.exp (-x)) = ENNReal.ofReal (Real.exp (-L)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi L)
    (ae_of_all _ fun x => (Real.exp_pos _).le), integral_exp_neg_Ioi]

theorem lintegral_exp_mul_pow (m : ℕ) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-y)) * ENNReal.ofReal y ^ m = (m ! : ℕ) := by
  have hint := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
  have hG := Real.Gamma_eq_integral (s := (m : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at hG
  have h1 : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-y)) * ENNReal.ofReal y ^ m
      = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-y) * y ^ ((m : ℝ) + 1 - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [add_sub_cancel_right, Real.rpow_natCast, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_pow (le_of_lt hy)]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hy) _)), ← hG]
  simp

/-- `∫ e^{-(max v - c)} dv = m!` over `(c, ∞)^m`. -/
theorem lintegral_unitArrivals_dens (c : ℝ) (m : ℕ) :
    (∫⁻ v, ENNReal.ofReal (Real.exp (-(lastTime c v - c)))
      ∂Measure.pi fun _ : Fin m => volume.restrict (Ioi c)) = (m ! : ℕ) := by
  have h1 : ∀ v : Fin m → ℝ, ENNReal.ofReal (Real.exp (-(lastTime c v - c)))
      = ∫⁻ x in Ioi c, ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (-x)) *
          ∏ i, (if v i < x then (1 : ℝ≥0∞) else 0) := by
    intro v
    have hset : ∀ x ∈ Ioi c, ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (-x)) *
          ∏ i, (if v i < x then (1 : ℝ≥0∞) else 0)
        = (Ioi (lastTime c v)).indicator
            (fun x => ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (-x))) x := by
      intro x hx
      by_cases h : lastTime c v < x
      · rw [indicator_of_mem (mem_Ioi.2 h)]
        have h' := (lastTime_lt_iff.1 h).2
        simp [h']
      · rw [indicator_of_notMem (by simpa using h)]
        have : ¬ ∀ i, v i < x := fun h' => h (lastTime_lt_iff.2 ⟨hx, h'⟩)
        obtain ⟨i, hi⟩ := not_forall.1 this
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hset, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi (le_lastTime c v)),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg_Ioi,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  simp only [h1]
  have hmeas : Measurable fun p : (Fin m → ℝ) × ℝ =>
      ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (-p.2)) *
        ∏ i, (if p.1 i < p.2 then (1 : ℝ≥0∞) else 0) :=
    (measurable_const.mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp measurable_snd.neg))).mul
      (Finset.measurable_prod _ fun i _ => Measurable.ite
        (measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) measurable_snd)
        measurable_const measurable_const)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have h2 : ∀ x : ℝ, (∫⁻ v : Fin m → ℝ, ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (-x)) *
        ∏ i, (if v i < x then (1 : ℝ≥0∞) else 0) ∂Measure.pi fun _ : Fin m => volume.restrict (Ioi c))
      = ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (x - c) ^ m := by
    intro x
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      PointProcess.lintegral_pi_prod m _ (fun _ y => if y < x then (1 : ℝ≥0∞) else 0)
        (fun _ => Measurable.ite measurableSet_Iio measurable_const measurable_const)]
    have h3 : ∫⁻ y in Ioi c, (if y < x then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal (x - c) := by
      have : (fun y : ℝ => if y < x then (1 : ℝ≥0∞) else 0) = (Iio x).indicator 1 := by
        funext y; simp [indicator]
      rw [this, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
        Iio_inter_Ioi, Real.volume_Ioo]
    simp [h3]
  simp only [h2]
  have h4 : ∫⁻ x in Ioi c, ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (-x)) *
        ENNReal.ofReal (x - c) ^ m
      = ∫⁻ x, (Ioi (0 : ℝ)).indicator
          (fun y => ENNReal.ofReal (Real.exp (-y)) * ENNReal.ofReal y ^ m) (x - c) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : c < x
    · rw [indicator_of_mem (mem_Ioi.2 hx), indicator_of_mem (mem_Ioi.2 (sub_pos.2 hx)),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3; ring
    · rw [indicator_of_notMem (by simpa using hx),
        indicator_of_notMem (by simpa using hx)]
  rw [h4, lintegral_sub_right_eq_self
    (fun x => (Ioi (0 : ℝ)).indicator (fun y => ENNReal.ofReal (Real.exp (-y)) * ENNReal.ofReal y ^ m) x) c,
    lintegral_indicator measurableSet_Ioi, lintegral_exp_mul_pow]

theorem isProbabilityMeasure_unitArrivals (c : ℝ) (m : ℕ) :
    IsProbabilityMeasure (unitArrivals c m) := by
  refine ⟨?_⟩
  rw [unitArrivals, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_unitArrivals_dens]
  exact ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (ENNReal.natCast_ne_top _)

/-! ### The cumulative intensity `S` -/

/-- **The arrivals taxa law**: the ages of `m` taxa, the first `m` arrivals after `a` of a Poisson
process with the cumulative intensity `S`, labelled uniformly at random. -/
noncomputable def arrivalsLaw (S : ℝ ≃o ℝ) (a : ℝ) (m : ℕ) : Measure (Fin m → ℝ) :=
  (unitArrivals (S a) m).map fun v i => S.symm (v i)

theorem measurable_comp_orderIso {m : ℕ} (S : ℝ ≃o ℝ) :
    Measurable fun (v : Fin m → ℝ) i => S (v i) :=
  measurable_pi_iff.2 fun i => S.continuous.measurable.comp (measurable_pi_apply i)

theorem isProbabilityMeasure_arrivalsLaw (S : ℝ ≃o ℝ) (a : ℝ) (m : ℕ) :
    IsProbabilityMeasure (arrivalsLaw S a m) := by
  have := isProbabilityMeasure_unitArrivals (S a) m
  exact (Measure.isProbabilityMeasure_map_iff (measurable_comp_orderIso S.symm).aemeasurable).2 this

/-- Lebesgue measure beyond `S a` is the measure with density `S'` beyond `a`, carried by `S`. -/
theorem restrict_Ioi_eq_map {S : ℝ ≃o ℝ} (hS : DiffOffCountable S) (a : ℝ) :
    (volume.restrict (Ioi (S a)) : Measure ℝ)
      = ((volume.restrict (Ioi a)).withDensity fun σ => ENNReal.ofReal (deriv S σ)).map S := by
  ext A hA
  have hm : Measurable fun σ => ENNReal.ofReal (deriv S σ) :=
    ENNReal.measurable_ofReal.comp (measurable_deriv S)
  rw [Measure.map_apply S.continuous.measurable hA,
    withDensity_apply _ (S.continuous.measurable hA),
    Measure.restrict_restrict (S.continuous.measurable hA), ← lintegral_indicator
      ((S.continuous.measurable hA).inter measurableSet_Ioi),
    Measure.restrict_apply hA, ← lintegral_indicator_one (hA.inter measurableSet_Ioi),
    lintegral_comp_timeChange hS]
  refine lintegral_congr fun σ => ?_
  by_cases h : S σ ∈ A ∧ a < σ
  · rw [indicator_of_mem (show S σ ∈ A ∩ Ioi (S a) from ⟨h.1, S.lt_iff_lt.2 h.2⟩),
      indicator_of_mem (show σ ∈ S ⁻¹' A ∩ Ioi a from h)]
    simp
  · rw [indicator_of_notMem (show S σ ∉ A ∩ Ioi (S a) from fun h' => h ⟨h'.1, S.lt_iff_lt.1 h'.2⟩),
      indicator_of_notMem (show σ ∉ S ⁻¹' A ∩ Ioi a from h)]
    simp

/-- **The density of the arrivals taxa law**: `1/m! · ∏ᵢ S'(tᵢ) · exp (-(S (max t) - S a))` on
`(a, ∞)^m`, against Lebesgue measure. -/
theorem lintegral_arrivalsLaw {S : ℝ ≃o ℝ} (hS : DiffOffCountable S) (a : ℝ) (m : ℕ)
    {F : (Fin m → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t ∂arrivalsLaw S a m
      = ((m ! : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ t, (∏ i, ENNReal.ofReal (deriv S (t i))) *
          (ENNReal.ofReal (Real.exp (-(S (lastTime a t) - S a))) * F t)
          ∂Measure.pi fun _ : Fin m => volume.restrict (Ioi a) := by
  have hm : Measurable fun σ => ENNReal.ofReal (deriv S σ) :=
    ENNReal.measurable_ofReal.comp (measurable_deriv S)
  have hinv := measurable_comp_orderIso (m := m) S.symm
  have hfwd := measurable_comp_orderIso (m := m) S
  have e1 := restrict_Ioi_eq_map hS a
  have hsf : SigmaFinite (((volume.restrict (Ioi a)).withDensity
      fun σ => ENNReal.ofReal (deriv S σ)).map S) := by rw [← e1]; infer_instance
  have e2 : (Measure.pi fun _ : Fin m => (volume.restrict (Ioi (S a)) : Measure ℝ))
      = (Measure.pi fun _ : Fin m => (volume.restrict (Ioi a)).withDensity
          fun σ => ENNReal.ofReal (deriv S σ)).map fun t i => S (t i) := by
    rw [Measure.pi_map_pi (fun _ => S.continuous.measurable.aemeasurable), ← e1]
  have key : ∀ (μ : Measure (Fin m → ℝ)) (g G : (Fin m → ℝ) → ℝ≥0∞), Measurable g → Measurable G →
      ∫⁻ x, G x ∂μ.withDensity g = ∫⁻ x, g x * G x ∂μ := fun μ g G hg hG => by
    rw [lintegral_withDensity_eq_lintegral_mul _ hg hG]; rfl
  have hH : Measurable fun v : Fin m → ℝ =>
      ENNReal.ofReal (Real.exp (-(lastTime (S a) v - S a))) * F fun i => S.symm (v i) :=
    (measurable_unitDens _ _).mul (hF.comp hinv)
  rw [arrivalsLaw, lintegral_map hF hinv, unitArrivals, lintegral_smul_measure, smul_eq_mul,
    key _ _ (fun v => F fun i => S.symm (v i)) (measurable_unitDens _ _) (hF.comp hinv), e2,
    lintegral_map hH hfwd, pi_withDensity' (volume.restrict (Ioi a)) hm]
  congr 1
  refine (key _ _ _ (Finset.measurable_prod _ fun i _ => hm.comp (measurable_pi_apply i))
    (hH.comp hfwd)).trans (lintegral_congr fun t => ?_)
  simp only [Function.comp, OrderIso.symm_apply_apply, ← apply_lastTime]

/-! ### The youngest taxon -/

theorem measurable_insertNth {n : ℕ} (j : Fin (n + 1)) (a : ℝ) :
    Measurable fun v : Fin n → ℝ => (j.insertNth a v : Fin (n + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simp
  · simpa using measurable_pi_apply k

/-- **The arrivals taxa law of `n + 1` taxa**: the youngest at the age `a`, the other `n` the first
`n` arrivals after it, the taxa labelled uniformly at random. -/
noncomputable def arrivalsTaxaLaw (S : ℝ ≃o ℝ) (a : ℝ) (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (n + 1), (arrivalsLaw S a n).map (j.insertNth a)

/-- An integral against it: the mean over the label of the youngest taxon of the integral over the
ages of the others. -/
theorem lintegral_arrivalsTaxaLaw (S : ℝ ≃o ℝ) (a : ℝ) (n : ℕ) {F : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ t, F t ∂arrivalsTaxaLaw S a n
      = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : Fin (n + 1), ∫⁻ v, F (j.insertNth a v) ∂arrivalsLaw S a n := by
  rw [arrivalsTaxaLaw, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
  congr 1
  exact Finset.sum_congr rfl fun j _ => lintegral_map hF (measurable_insertNth j a)

theorem isProbabilityMeasure_arrivalsTaxaLaw (S : ℝ ≃o ℝ) (a : ℝ) (n : ℕ) :
    IsProbabilityMeasure (arrivalsTaxaLaw S a n) := by
  have := isProbabilityMeasure_arrivalsLaw S a n
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_arrivalsTaxaLaw S a n measurable_const]
  simp only [lintegral_one, measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

end PhyloLean
