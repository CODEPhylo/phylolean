import PhyloLean.Exec.DatedCorrect
import PhyloLean.Spec.PopulationFunctions
import PhyloLean.Spec.Display
import PhyloLean.Spec.ClassicSkyline

/-!
# The reference log-densities of the coalescent with a population function

`logPopCoalescent N I t` (`Exec/Density.lean`) is, over the real numbers, the logarithm of the
coalescent density `popDens f` with the size `f`, when `N` and `I` are the size and the intensity of
`f` at nonnegative ages (`popDens_dated_eq`): on a well-formed tree on all the tips with distinct
node heights, the sampling ages the heights of the leaves. When the intensity of `f` diverges the
coalescent completes with probability 1 and this is the density of the PhyloSpec binding:

* `exponentialCoalescent_dens_eq`: `Coalescent(exponentialPopulationFunction(populationSize,
  growthRate), taxa)` at a growth rate `g ≥ 0`. With `g < 0` the coalescent need not complete and the
  binding divides by the probability that it does: `exponentialCoalescent_dens_eq_of_neg`
  (`Exec/CompletionCorrect.lean`).
* `exponentialAsymCoalescent_dens_eq`: Expansion, `Coalescent(exponentialPopulationFunction(
  populationSize, growthRate, ancestralPopulationSize), taxa)` at `g ≥ 0`, the intensity in closed
  form (`integral_inv_expansion`).
* `logisticCoalescent_dens_eq`: `Coalescent(logisticPopulationFunction(…), taxa)`, every growth rate.
* `exponentialPlateauCoalescent_dens_eq`, `exponentialPlateauAsymCoalescent_dens_eq`: PhyloSpec's
  `expansionPopulationFunction`, exponential growth and then a plateau, at `g ≥ 0`
  (`plateauIntensity_eq`).
* `classicSkylineCoalescent_dens_eq`: the classic skyline, `SkylineCoalescent(populationSizes,
  groupSizes, taxa)`, whose size changes at coalescences (`skyTreeDens_dated_eq`); it is not a
  population function of time.
* `skylineCoalescent_dens_eq`: `SkylineCoalescent(populationSizes, changeTimes, taxa)`, the
  intensity piecewise linear (`skyIntensity_eq`).
-/

open Finset MeasureTheory
open scoped ENNReal Nat

set_option linter.deprecated false

namespace PhyloLean

namespace HTree

variable {ι : Type} [DecidableEq ι]

/-- The events of a tree with nonnegative sampling ages and node heights are nonnegative. -/
theorem eventTimes_nonneg {t : HTree ℝ ι} (hw : WF t) (hs : ∀ a, 0 ≤ gen t a a)
    (hpos : ∀ h ∈ nodeHeights t, 0 ≤ h) : ∀ a ∈ eventTimes t, 0 ≤ a := by
  intro a ha
  unfold eventTimes at ha
  rw [mem_dedupSorted, List.mem_mergeSort, List.mem_cons, List.mem_append] at ha
  rcases ha with rfl | ha | ha
  · exact le_rfl
  · rw [leafHeights_eq_map hw, List.mem_map] at ha
    obtain ⟨b, -, rfl⟩ := ha
    exact hs b
  · exact hpos a ha

theorem intervalSumI_eq_sum (I : ℝ → ℝ) (t : HTree ℝ ι) : ∀ L : List ℝ,
    intervalSumI I t L = ∑ i ∈ Finset.range (L.length - 1),
      (((lineagesAt t (L.getD i 0)).choose 2 : ℕ) : ℝ) * (I (L.getD (i + 1) 0) - I (L.getD i 0))
  | [] => by simp [intervalSumI]
  | [_] => by simp [intervalSumI]
  | a :: b :: l => by
    rw [intervalSumI, intervalSumI_eq_sum I t (b :: l)]
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ', Nat.choose_two_right, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rfl

section Rank

variable [Fintype ι]

/-- **`intervalSumI I t (eventTimes t)` is `∑_{i<m} C(k_i, 2) (I(τ_{i+1}) - I(τ_i))`**, `I` the
intensity of `f` at nonnegative ages. -/
theorem intervalSumI_eq (f : SizeFun) {I : ℝ → ℝ} (hI : ∀ u, 0 ≤ u → I u = f.intensity u)
    {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hnn : ∀ a ∈ eventTimes t, 0 ≤ a) :
    intervalSumI I t (eventTimes t) = ∑ i ∈ Finset.range (eventCount (ages t) (xs t)),
      ((intervalLineages (ages t) (xs t) i).choose 2 : ℝ) *
        (f.intensity (eventTime (ages t) (xs t) (i + 1))
          - f.intensity (eventTime (ages t) (xs t) i)) := by
  rw [intervalSumI_eq_sum]
  rw [eventTimes_eq_sort hw ht hd] at hnn ⊢
  rw [length_sort_eventPoints, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have hlen := length_sort_eventPoints (s := ages t) (x := xs t)
  have h1 : 0 ≤ ((eventPoints (ages t) (xs t)).sort (· ≤ ·)).getD (i + 1) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hnn _ (List.getElem_mem _)
  have h0 : 0 ≤ ((eventPoints (ages t) (xs t)).sort (· ≤ ·)).getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hnn _ (List.getElem_mem _)
  rw [hI _ h1, hI _ h0, lineagesAt_eq hw ht hd]
  rfl

variable [Nonempty ι]

/-- **`logPopCoalescent` is the log of the coalescent density with the size `f`**, the sampling
ages the heights of the leaves: on a well-formed tree on all the tips with distinct node heights and
nonnegative leaf and node heights, `popDens f s 0` is `exp (logPopCoalescent N I t)`, when `N` and
`I` are the size and the intensity of `f` at nonnegative ages. -/
theorem popDens_dated_eq (f : SizeFun) {N I : ℝ → ℝ} (hN : ∀ u, 0 ≤ u → N u = f.N u)
    (hI : ∀ u, 0 ≤ u → I u = f.intensity u) {t : HTree ℝ ι} (hw : WF t)
    (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hs : ∀ a, 0 ≤ ages t a) (hpos : ∀ h ∈ nodeHeights t, 0 ≤ h) :
    popDens f (ages t) 0 (toTime t hw) = ENNReal.ofReal (Real.exp (logPopCoalescent N I t)) := by
  have hne : popDens f (ages t) 0 (toTime t hw) ≠ 0 :=
    popDens_ne_zero_of_sampledAt f hs ⟨ht, hd, fun _ => rfl⟩
  rw [popDens_eq_intervals f hs _ hne]
  congr 1
  unfold logPopCoalescent
  rw [show rankHeights (toTime t hw).toGen (Fintype.card ι - 1) = xs t from rfl,
    ← intervalSumI_eq f hI hw ht hd (eventTimes_nonneg hw hs hpos), sortedHeights_eq_ofFn hw ht hd,
    sumL_map_ofFn, Real.exp_add, ← Finset.sum_neg_distrib, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hx := hpos _ (rankHeights_mem hw ht hd j)
  simp only [ExpLog.log]
  rw [hN _ hx, Real.exp_neg, Real.exp_log (f.N_pos hx)]

/-! ### Exponential growth -/

theorem expIntensity_eq {N₀ g : ℝ} (hN₀ : 0 < N₀) {u : ℝ} (hu : 0 ≤ u) :
    expIntensity N₀ g u = (SizeFun.exponential N₀ g hN₀).intensity u := by
  unfold expIntensity
  by_cases h : g = 0
  · subst h
    rw [SizeFun.intensity_eq _ hu]
    simp [ExpLog.beq, div_eq_mul_inv]
  · have : ExpLog.beq g 0 = false := by simp [ExpLog.beq, h]
    rw [this, SizeFun.intensity_exponential hN₀ h hu]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl

/-- **The density of the binding of `Coalescent(exponentialPopulationFunction(populationSize = N₀,
growthRate = g), taxa)`** with `g ≥ 0` and the sampling ages `s` the heights of the leaves of `t`,
at `t`, is `exp (logExponentialCoalescent N₀ g t)`. -/
theorem exponentialCoalescent_dens_eq (N₀ : Spec.PositiveReal) {g : ℝ} (hg : 0 ≤ g)
    (s : ι → Spec.NonNegativeReal) {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hs : ∀ a, (s a : ℝ) = gen t a a)
    (hpos : ∀ h ∈ nodeHeights t, 0 ≤ h) :
    (Spec.exponentialCoalescent s).dens (N₀, g) (toTime t hw)
      = ENNReal.ofReal (Real.exp (logExponentialCoalescent N₀.1 g t)) := by
  have he : (fun a => (s a : ℝ)) = ages t := funext hs
  show (popNorm (SizeFun.exponential N₀.1 g N₀.2) (fun a => (s a : ℝ)) 0)⁻¹
    * popDens (SizeFun.exponential N₀.1 g N₀.2) (fun a => (s a : ℝ)) 0 (toTime t hw) = _
  have hZ : popNorm (SizeFun.exponential N₀.1 g N₀.2) (fun a => (s a : ℝ)) 0 = 1 :=
    popNorm_popFun (PopFun.exponential N₀.1 g N₀.2 hg) _ 0
  rw [hZ, inv_one, one_mul, he]
  exact popDens_dated_eq _ (fun _ _ => rfl) (fun _ hu => expIntensity_eq N₀.2 hu) hw ht hd
    (fun a => by rw [ages, ← hs a]; exact (s a).2) hpos

/-! ### Expansion: exponential growth from an ancestral size -/

/-- `∫₀ᵗ du / (N_A + (N₀ - N_A) e^{-g u}) = log ((N_A e^{g t} + N₀ - N_A) / N₀) / (g N_A)`. -/
theorem integral_inv_expansion {N₀ g N_A : ℝ} (hN₀ : 0 < N₀) (hA : 0 < N_A) (hg : 0 < g)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, (N_A + (N₀ - N_A) * Real.exp (-g * u))⁻¹
      = Real.log ((N_A * Real.exp (g * t) + (N₀ - N_A)) / N₀) / (g * N_A) := by
  have hpos : ∀ u, 0 ≤ u → 0 < N_A * Real.exp (g * u) + (N₀ - N_A) := by
    intro u hu
    have : 1 ≤ Real.exp (g * u) := Real.one_le_exp (mul_nonneg hg.le hu)
    nlinarith
  have hsize : ∀ u, 0 ≤ u → 0 < N_A + (N₀ - N_A) * Real.exp (-g * u) := fun u hu =>
    SizeFun.asym_pos hN₀ hA (Or.inl hg.le) hu
  have hderiv : ∀ u ∈ Set.uIcc 0 t, HasDerivAt
      (fun u => Real.log (N_A * Real.exp (g * u) + (N₀ - N_A)) / (g * N_A))
      ((N_A + (N₀ - N_A) * Real.exp (-g * u))⁻¹) u := by
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    have h1 : HasDerivAt (fun u => N_A * Real.exp (g * u) + (N₀ - N_A))
        (N_A * (Real.exp (g * u) * g)) u := by
      have := ((hasDerivAt_id u).const_mul g).exp.const_mul N_A
      simpa using this.add_const (N₀ - N_A)
    have h2 := (h1.log (hpos u hu.1).ne').div_const (g * N_A)
    convert h2 using 1
    have he : Real.exp (-g * u) = (Real.exp (g * u))⁻¹ := by rw [neg_mul, Real.exp_neg]
    have hE := Real.exp_pos (g * u)
    rw [he]
    have h3 := hpos u hu.1
    field_simp
  have hint : IntervalIntegrable (fun u => (N_A + (N₀ - N_A) * Real.exp (-g * u))⁻¹) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht]
    have hc : Continuous fun u : ℝ => N_A + (N₀ - N_A) * Real.exp (-g * u) := by fun_prop
    exact ContinuousOn.inv₀ hc.continuousOn fun u hu => (hsize u hu.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero, mul_one]
  rw [show N_A + (N₀ - N_A) = N₀ by ring, ← sub_div, ← Real.log_div (hpos t ht).ne' hN₀.ne']

theorem expansionIntensity_eq {N₀ g N_A : ℝ} (hN₀ : 0 < N₀) (hA : 0 < N_A) (hg : 0 ≤ g)
    {u : ℝ} (hu : 0 ≤ u) :
    expansionIntensity N₀ g N_A u
      = (SizeFun.exponentialAsym N₀ g N_A hN₀ hA (Or.inl hg)).intensity u := by
  unfold expansionIntensity
  rw [SizeFun.intensity_eq _ hu]
  by_cases h : g = 0
  · subst h
    simp [ExpLog.beq, div_eq_mul_inv]
  · have : ExpLog.beq g 0 = false := by simp [ExpLog.beq, h]
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte, SizeFun.exponentialAsym_N]
    exact (integral_inv_expansion hN₀ hA (lt_of_le_of_ne hg (Ne.symm h)) hu).symm

/-- **The density of the binding of `Coalescent(exponentialPopulationFunction(populationSize = N₀,
growthRate = g, ancestralPopulationSize = N_A), taxa)`**, Expansion, with `g ≥ 0` and the sampling
ages `s` the heights of the leaves of `t`, at `t`, is `exp (logExpansionCoalescent N₀ g N_A t)`. -/
theorem exponentialAsymCoalescent_dens_eq (N₀ : Spec.PositiveReal) {g : ℝ} (hg : 0 ≤ g)
    (N_A : Spec.PositiveReal) (s : ι → Spec.NonNegativeReal) {t : HTree ℝ ι} (hw : WF t)
    (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hs : ∀ a, (s a : ℝ) = gen t a a) (hpos : ∀ h ∈ nodeHeights t, 0 ≤ h) :
    (Spec.exponentialAsymCoalescent s).dens ⟨(N₀, g, N_A), Or.inl hg⟩ (toTime t hw)
      = ENNReal.ofReal (Real.exp (logExpansionCoalescent N₀.1 g N_A.1 t)) := by
  have he : (fun a => (s a : ℝ)) = ages t := funext hs
  set f := SizeFun.exponentialAsym N₀.1 g N_A.1 N₀.2 N_A.2 (Or.inl hg) with hf
  show (popNorm f (fun a => (s a : ℝ)) 0)⁻¹ * popDens f (fun a => (s a : ℝ)) 0 (toTime t hw) = _
  have hZ : popNorm f (fun a => (s a : ℝ)) 0 = 1 :=
    popNorm_popFun (PopFun.exponentialAsym N₀.1 g N_A.1 N₀.2 N_A.2 hg) _ 0
  rw [hZ, inv_one, one_mul, he]
  exact popDens_dated_eq f (fun _ _ => rfl) (fun _ hu => expansionIntensity_eq N₀.2 N_A.2 hg hu)
    hw ht hd (fun a => by rw [ages, ← hs a]; exact (s a).2) hpos

/-! ### Logistic growth -/

theorem logisticIntensity_eq (t₅₀ g : ℝ) {K : ℝ} (hK : 0 < K) {u : ℝ} (hu : 0 ≤ u) :
    logisticIntensity t₅₀ K g u = (SizeFun.logistic t₅₀ K g hK).intensity u := by
  unfold logisticIntensity
  rw [SizeFun.intensity_eq _ hu]
  by_cases h : g = 0
  · subst h
    have := integral_inv_logistic_size_zero K t₅₀ u
    simp only [SizeFun.logistic_N]
    rw [this]
    simp only [ExpLog.beq, decide_true, if_true]
    ring
  · have : ExpLog.beq g 0 = false := by simp [ExpLog.beq, h]
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte, SizeFun.logistic_N]
    exact (integral_inv_logistic_size K t₅₀ h u).symm

/-- **The density of the binding of `Coalescent(logisticPopulationFunction(inflectionAge = t₅₀,
carryingCapacity = K, growthRate = g), taxa)`**, for every growth rate, with the sampling ages `s`
the heights of the leaves of `t`, at `t`, is `exp (logLogisticCoalescent t₅₀ K g t)`. -/
theorem logisticCoalescent_dens_eq (t₅₀ : Spec.NonNegativeReal) (K : Spec.PositiveReal) (g : ℝ)
    (s : ι → Spec.NonNegativeReal) {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hs : ∀ a, (s a : ℝ) = gen t a a)
    (hpos : ∀ h ∈ nodeHeights t, 0 ≤ h) :
    (Spec.logisticCoalescent s).dens (t₅₀, K, g) (toTime t hw)
      = ENNReal.ofReal (Real.exp (logLogisticCoalescent t₅₀.1 K.1 g t)) := by
  have he : (fun a => (s a : ℝ)) = ages t := funext hs
  set f := SizeFun.logistic t₅₀.1 K.1 g K.2 with hf
  show (popNorm f (fun a => (s a : ℝ)) 0)⁻¹ * popDens f (fun a => (s a : ℝ)) 0 (toTime t hw) = _
  have hZ : popNorm f (fun a => (s a : ℝ)) 0 = 1 := popNorm_popFun (PopFun.logistic t₅₀.1 K.1 g K.2) _ 0
  rw [hZ, inv_one, one_mul, he]
  exact popDens_dated_eq f (fun _ _ => rfl) (fun _ hu => logisticIntensity_eq _ _ K.2 hu)
    hw ht hd (fun a => by rw [ages, ← hs a]; exact (s a).2) hpos

/-! ### Growth, then a plateau -/

theorem plateauSize_eq (N₁ : ℝ → ℝ) (x u : ℝ) : plateauSize N₁ x u = N₁ (max (u - x) 0) := by
  unfold plateauSize
  by_cases h : u ≤ x
  · have : ExpLog.ble u x = true := by simp [ExpLog.ble, h]
    rw [this, if_pos rfl, max_eq_right (by linarith)]
  · have : ExpLog.ble u x = false := by simp [ExpLog.ble, h]
    rw [this, max_eq_left (by linarith)]
    simp

/-- **The intensity of a size that grew along `f₁` and has been at its plateau since the age `x`.** -/
theorem plateauIntensity_eq (f f₁ : SizeFun) {x : ℝ} (hx : 0 ≤ x)
    (hN : ∀ u, 0 ≤ u → f.N u = f₁.N (max (u - x) 0)) {I₁ : ℝ → ℝ}
    (hI : ∀ w, 0 ≤ w → I₁ w = f₁.intensity w) {u : ℝ} (hu : 0 ≤ u) :
    plateauIntensity f₁.N I₁ x u = f.intensity u := by
  unfold plateauIntensity
  have hflat : ∀ v, 0 ≤ v → v ≤ x → f.rate v = (f₁.N 0)⁻¹ := fun v h0 hv => by
    rw [SizeFun.rate_of_nonneg _ h0, hN v h0, max_eq_right (by linarith)]
  by_cases h : u ≤ x
  · have : ExpLog.ble u x = true := by simp [ExpLog.ble, h]
    rw [this, if_pos rfl]
    show _ = ∫ v in (0 : ℝ)..u, f.rate v
    rw [intervalIntegral.integral_congr (g := fun _ => (f₁.N 0)⁻¹) fun v hv => by
      rw [Set.uIcc_of_le hu] at hv
      exact hflat v hv.1 (hv.2.trans h)]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, div_eq_mul_inv]
  · have hxu : x ≤ u := (not_le.1 h).le
    have : ExpLog.ble u x = false := by simp [ExpLog.ble, h]
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte]
    show _ = ∫ v in (0 : ℝ)..u, f.rate v
    rw [← intervalIntegral.integral_add_adjacent_intervals (f.intervalIntegrable_rate 0 x)
      (f.intervalIntegrable_rate x u)]
    congr 1
    · rw [intervalIntegral.integral_congr (g := fun _ => (f₁.N 0)⁻¹) fun v hv => by
        rw [Set.uIcc_of_le hx] at hv
        exact hflat v hv.1 hv.2]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, div_eq_mul_inv]
    · have h1 : ∫ v in x..u, f.rate v = ∫ v in x..u, (f₁.N (v - x))⁻¹ :=
        intervalIntegral.integral_congr fun v hv => by
          rw [Set.uIcc_of_le hxu] at hv
          show f.rate v = _
          rw [SizeFun.rate_of_nonneg _ (hx.trans hv.1), hN v (hx.trans hv.1),
            max_eq_left (sub_nonneg.2 hv.1)]
      have h2 : ∫ v in x..u, (f₁.N (v - x))⁻¹ = ∫ w in (0 : ℝ)..(u - x), (f₁.N w)⁻¹ := by
        rw [intervalIntegral.integral_comp_sub_right (fun v => (f₁.N v)⁻¹) x, sub_self]
      rw [hI _ (sub_nonneg.2 hxu), SizeFun.intensity_eq _ (sub_nonneg.2 hxu), h1, h2]

/-- **The density of the binding of `Coalescent(expansionPopulationFunction(populationSize = N_C,
growthRate = g, transitionAge = x), taxa)`**, the exponential plateau, with `g ≥ 0` and the
sampling ages `s` the heights of the leaves of `t`, at `t`, is
`exp (logExponentialPlateauCoalescent N_C g x t)`. -/
theorem exponentialPlateauCoalescent_dens_eq (N_C : Spec.PositiveReal) {g : ℝ} (hg : 0 ≤ g)
    (x : Spec.NonNegativeReal) (s : ι → Spec.NonNegativeReal) {t : HTree ℝ ι} (hw : WF t)
    (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hs : ∀ a, (s a : ℝ) = gen t a a) (hpos : ∀ h ∈ nodeHeights t, 0 ≤ h) :
    (Spec.exponentialPlateauCoalescent s).dens (N_C, g, x) (toTime t hw)
      = ENNReal.ofReal (Real.exp (logExponentialPlateauCoalescent N_C.1 g x.1 t)) := by
  have he : (fun a => (s a : ℝ)) = ages t := funext hs
  set f := SizeFun.exponentialPlateau N_C.1 g x.1 N_C.2 with hf
  show (popNorm f (fun a => (s a : ℝ)) 0)⁻¹ * popDens f (fun a => (s a : ℝ)) 0 (toTime t hw) = _
  have hZ : popNorm f (fun a => (s a : ℝ)) 0 = 1 :=
    popNorm_popFun (PopFun.exponentialPlateau N_C.1 g x.1 N_C.2 hg) _ 0
  rw [hZ, inv_one, one_mul, he]
  exact popDens_dated_eq f (fun u _ => plateauSize_eq _ _ u)
    (fun _ hu => plateauIntensity_eq f (SizeFun.exponential N_C.1 g N_C.2) x.2 (fun _ _ => rfl)
      (fun _ hw => expIntensity_eq N_C.2 hw) hu)
    hw ht hd (fun a => by rw [ages, ← hs a]; exact (s a).2) hpos

/-- **The density of the binding of `Coalescent(expansionPopulationFunction(populationSize = N_C,
growthRate = g, transitionAge = x, ancestralPopulationSize = N_A), taxa)`** with `g ≥ 0` and the
sampling ages `s` the heights of the leaves of `t`, at `t`, is
`exp (logExponentialPlateauAsymCoalescent N_C g x N_A t)`. -/
theorem exponentialPlateauAsymCoalescent_dens_eq (N_C : Spec.PositiveReal) {g : ℝ} (hg : 0 ≤ g)
    (x : Spec.NonNegativeReal) (N_A : Spec.PositiveReal) (s : ι → Spec.NonNegativeReal)
    {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hs : ∀ a, (s a : ℝ) = gen t a a)
    (hpos : ∀ h ∈ nodeHeights t, 0 ≤ h) :
    (Spec.exponentialPlateauAsymCoalescent s).dens ⟨(N_C, g, x, N_A), Or.inl hg⟩ (toTime t hw)
      = ENNReal.ofReal (Real.exp (logExponentialPlateauAsymCoalescent N_C.1 g x.1 N_A.1 t)) := by
  have he : (fun a => (s a : ℝ)) = ages t := funext hs
  set f := SizeFun.exponentialPlateauAsym N_C.1 g x.1 N_A.1 N_C.2 N_A.2 (Or.inl hg) with hf
  show (popNorm f (fun a => (s a : ℝ)) 0)⁻¹ * popDens f (fun a => (s a : ℝ)) 0 (toTime t hw) = _
  have hZ : popNorm f (fun a => (s a : ℝ)) 0 = 1 :=
    popNorm_popFun (PopFun.exponentialPlateauAsym N_C.1 g x.1 N_A.1 N_C.2 N_A.2 hg) _ 0
  rw [hZ, inv_one, one_mul, he]
  exact popDens_dated_eq f (fun u _ => plateauSize_eq _ _ u)
    (fun _ hu => plateauIntensity_eq f (SizeFun.exponentialAsym N_C.1 g N_A.1 N_C.2 N_A.2 (Or.inl hg))
      x.2 (fun _ _ => rfl) (fun _ hw => expansionIntensity_eq N_C.2 N_A.2 hg hw) hu)
    hw ht hd (fun a => by rw [ages, ← hs a]; exact (s a).2) hpos

/-! ### The skyline with change times -/

section Skyline

variable {k : ℕ}

theorem countLe_ofFn (c : Fin k → ℝ) (u : ℝ) :
    countLe u (List.ofFn c) = (epoch c u : ℕ) := by
  unfold countLe
  rw [List.ofFn_eq_map, List.filter_map, List.length_map,
    length_filter_eq_card (List.nodup_finRange k) (by ext; simp)]
  simp [epoch, ExpLog.ble]

theorem skySizeAt_ofFn (θ : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (u : ℝ) :
    skySizeAt (List.ofFn θ) (List.ofFn c) u = θ (epoch c u) := by
  unfold skySizeAt
  rw [countLe_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact Nat.lt_succ_iff.1 (epoch c u).2),
    Option.getD_some, List.getElem_ofFn]

/-- The intensity of the skyline from `lo`, in the epoch `j`, to `u`. -/
theorem skyIntensityFrom_eq (θ : Fin (k + 1) → ℝ) (hθ : ∀ i, 0 < θ i) (c : Fin k → ℝ)
    (hc : StrictMono c) : ∀ (m j : ℕ) (_ : j + m = k) (lo u : ℝ),
      (∀ i : Fin k, i.1 < j → c i ≤ lo) → (∀ i : Fin k, j ≤ i.1 → lo ≤ c i) → lo ≤ u → 0 ≤ lo →
      skyIntensityFrom lo ((List.ofFn θ).drop j) ((List.ofFn c).drop j) u
        = ∫ v in lo..u, (SizeFun.skyline θ hθ c).rate v := by
  intro m
  induction m with
  | zero =>
    intro j hj lo u h1 _ hu h0
    obtain rfl : j = k := by omega
    have e1 : (List.ofFn θ).drop j = [θ (Fin.last j)] := by
      rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn, List.drop_of_length_le (by simp)]
      rfl
    have e2 : (List.ofFn c).drop j = [] := List.drop_of_length_le (by simp)
    rw [e1, e2]
    show (u - lo) / θ (Fin.last j) = _
    rw [intervalIntegral.integral_congr (g := fun _ => (θ (Fin.last j))⁻¹) fun v hv => by
      rw [Set.uIcc_of_le hu] at hv
      show (SizeFun.skyline θ hθ c).rate v = _
      rw [SizeFun.rate_of_nonneg _ (h0.trans hv.1), SizeFun.skyline_N,
        epoch_eq_last fun i => (h1 i i.2).trans hv.1]]
    rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
  | succ m ih =>
    intro j hj lo u h1 h2 hu h0
    have hjk : j < k := by omega
    have e1 : (List.ofFn θ).drop j = θ ⟨j, by omega⟩ :: (List.ofFn θ).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_ofFn]
    have e2 : (List.ofFn c).drop j = c ⟨j, hjk⟩ :: (List.ofFn c).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_ofFn]
    rw [e1, e2]
    set cj := c ⟨j, hjk⟩ with hcj
    have hlo : lo ≤ cj := h2 ⟨j, hjk⟩ le_rfl
    -- below `cj` the size is `θ_j`
    have hrate : ∀ v, lo ≤ v → v < cj →
        (SizeFun.skyline θ hθ c).rate v = (θ ⟨j, by omega⟩)⁻¹ := by
      intro v hv hvc
      rw [SizeFun.rate_of_nonneg _ (h0.trans hv), SizeFun.skyline_N]
      congr 2
      exact Fin.ext (epoch_of_lt ⟨j, hjk⟩ hc (fun i hi => (h1 i hi).trans hv) hvc)
    show (if ExpLog.ble cj u then (cj - lo) / θ ⟨j, by omega⟩
        + skyIntensityFrom cj ((List.ofFn θ).drop (j + 1)) ((List.ofFn c).drop (j + 1)) u
      else (u - lo) / θ ⟨j, by omega⟩) = _
    by_cases hcu : cj ≤ u
    · have : ExpLog.ble cj u = true := by simp [ExpLog.ble, hcu]
      rw [this, if_pos rfl, ih (j + 1) (by omega) cj u
        (fun i hi => hc.monotone (show i ≤ ⟨j, hjk⟩ from Fin.mk_le_mk.2 (by omega)))
        (fun i hi => hc.monotone (show (⟨j, hjk⟩ : Fin k) ≤ i from Fin.mk_le_mk.2 (by omega)))
        hcu (h0.trans hlo),
        ← intervalIntegral.integral_add_adjacent_intervals
          ((SizeFun.skyline θ hθ c).intervalIntegrable_rate lo cj)
          ((SizeFun.skyline θ hθ c).intervalIntegrable_rate cj u)]
      congr 1
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (θ ⟨j, by omega⟩)⁻¹) (by
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton cj)] with v hv hmem
        rw [Set.uIoc_of_le hlo] at hmem
        exact hrate v hmem.1.le (lt_of_le_of_ne hmem.2 hv))]
      rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
    · have : ExpLog.ble cj u = false := by simp [ExpLog.ble, hcu]
      rw [this]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [intervalIntegral.integral_congr (g := fun _ => (θ ⟨j, by omega⟩)⁻¹) fun v hv => by
        rw [Set.uIcc_of_le hu] at hv
        exact hrate v hv.1 (hv.2.trans_lt (not_le.1 hcu))]
      rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]

/-- **`skyIntensity` is the intensity of the skyline** with positive increasing change times. -/
theorem skyIntensity_eq (θ : Fin (k + 1) → ℝ) (hθ : ∀ i, 0 < θ i) (c : Fin k → ℝ)
    (hc : StrictMono c) (hc0 : ∀ i, 0 ≤ c i) {u : ℝ} (hu : 0 ≤ u) :
    skyIntensity (List.ofFn θ) (List.ofFn c) u = (SizeFun.skyline θ hθ c).intensity u :=
  skyIntensityFrom_eq θ hθ c hc k 0 (by omega) 0 u (fun i hi => absurd hi (by omega))
    (fun i _ => hc0 i) hu le_rfl

/-- **The density of the binding of `SkylineCoalescent(populationSizes = θ, changeTimes = c, taxa)`**
with the sampling ages `s` the heights of the leaves of `t`, at `t`, is
`exp (logSkylineCoalescent θ c t)`. -/
theorem skylineCoalescent_dens_eq (θ : Fin (k + 1) → Spec.PositiveReal)
    (c : Fin k → Spec.PositiveReal) (hc : StrictMono fun i => (c i : ℝ))
    (s : ι → Spec.NonNegativeReal) {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hs : ∀ a, (s a : ℝ) = gen t a a)
    (hpos : ∀ h ∈ nodeHeights t, 0 ≤ h) :
    (Spec.skylineCoalescent k s).dens ⟨(θ, c), hc⟩ (toTime t hw)
      = ENNReal.ofReal (Real.exp (logSkylineCoalescent (List.ofFn fun i => (θ i : ℝ))
          (List.ofFn fun i => (c i : ℝ)) t)) := by
  have he : (fun a => (s a : ℝ)) = ages t := funext hs
  set f := SizeFun.skyline (fun i => (θ i : ℝ)) (fun i => (θ i).2) fun i => (c i : ℝ) with hf
  show (popNorm f (fun a => (s a : ℝ)) 0)⁻¹ * popDens f (fun a => (s a : ℝ)) 0 (toTime t hw) = _
  have hZ : popNorm f (fun a => (s a : ℝ)) 0 = 1 :=
    popNorm_popFun (PopFun.skyline (fun i => (θ i : ℝ)) (fun i => (θ i).2) fun i => (c i : ℝ)) _ 0
  rw [hZ, inv_one, one_mul, he]
  exact popDens_dated_eq f (fun u _ => skySizeAt_ofFn _ _ u)
    (fun u hu => skyIntensity_eq _ _ _ hc (fun i => (c i).2.le) hu) hw ht hd
    (fun a => by rw [ages, ← hs a]; exact (s a).2) hpos

end Skyline

/-! ### The classic skyline -/

section Classic

theorem intervalSumSky_eq_sum (Θ : ℕ → ℝ) (t : HTree ℝ ι) : ∀ L : List ℝ,
    intervalSumSky Θ t L = ∑ i ∈ Finset.range (L.length - 1),
      (((lineagesAt t (L.getD i 0)).choose 2 : ℕ) : ℝ) *
        ((L.getD (i + 1) 0 - L.getD i 0) / Θ (countLe (L.getD i 0) (nodeHeights t)))
  | [] => by simp [intervalSumSky]
  | [_] => by simp [intervalSumSky]
  | a :: b :: l => by
    rw [intervalSumSky, intervalSumSky_eq_sum Θ t (b :: l)]
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ', Nat.choose_two_right, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rfl

theorem intervalSumSky_eq (Θ : ℕ → ℝ) {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) :
    intervalSumSky Θ t (eventTimes t) = ∑ i ∈ Finset.range (eventCount (ages t) (xs t)),
      ((intervalLineages (ages t) (xs t) i).choose 2 : ℝ) *
        ((eventTime (ages t) (xs t) (i + 1) - eventTime (ages t) (xs t) i)
          / Θ (skyEpoch (xs t) (eventTime (ages t) (xs t) i))) := by
  rw [intervalSumSky_eq_sum, eventTimes_eq_sort hw ht hd, length_sort_eventPoints,
    Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lineagesAt_eq hw ht hd, countLe_nodeHeights hw ht hd]
  rfl

/-- **`logClassicSkyline` is the log of the classic skyline density** with the size `θ c` after the
`c`-th coalescence, the sampling ages the heights of the leaves. -/
theorem skyTreeDens_dated_eq {θ : ℕ → ℝ} (hθ : ∀ c, 0 < θ c) {t : HTree ℝ ι} (hw : WF t)
    (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hs : ∀ a, 0 ≤ ages t a) :
    skyTreeDens θ (ages t) 0 (toTime t hw) = ENNReal.ofReal (Real.exp (logClassicSkyline θ t)) := by
  rw [skyTreeDens_eq_intervals hθ hs (t := toTime t hw) ⟨ht, hd, fun _ => rfl⟩]
  congr 1
  unfold logClassicSkyline
  rw [show rankHeights (toTime t hw).toGen (Fintype.card ι - 1) = xs t from rfl,
    ← intervalSumSky_eq θ hw ht hd, leafCount_eq_card hw ht, sumL_eq, Real.exp_add]
  congr 1
  have hsum : ∀ (f : ℕ → ℝ) (m : ℕ), ((List.range m).map f).sum = ∑ c ∈ Finset.range m, f c := by
    intro f m
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]; simp
  rw [hsum, ← Finset.sum_neg_distrib, Real.exp_sum, Fin.prod_univ_eq_prod_range
    (fun c => (θ c)⁻¹)]
  refine Finset.prod_congr rfl fun c _ => ?_
  simp only [ExpLog.log]
  rw [Real.exp_neg, Real.exp_log (hθ c)]

theorem skyGroupIdx_ofFn {K : ℕ} (g : Fin K → Spec.PositiveInteger) (c : ℕ) :
    skyGroupIdx (List.ofFn fun i => (g i : ℕ)) c = Spec.skyGroup g c := by
  unfold skyGroupIdx Spec.skyGroup
  rw [List.length_ofFn, ← List.map_coe_finRange_eq_range, List.filter_map, List.length_map,
    length_filter_eq_card (List.nodup_finRange K) (by ext; simp)]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  simp only [Function.comp, decide_eq_true_eq]
  rw [List.sum_take_ofFn]
  simp only [Nat.lt_succ_iff, Fin.val_fin_le]

theorem classicSize_ofFn {K : ℕ} (θ : Fin K → Spec.PositiveReal) (g : Fin K → Spec.PositiveInteger)
    (c : ℕ) :
    classicSize (List.ofFn fun i => (θ i : ℝ)) (List.ofFn fun i => (g i : ℕ)) c
      = Spec.skySize (θ, g) c := by
  unfold classicSize Spec.skySize
  rw [skyGroupIdx_ofFn]
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h),
      Option.getD_some, List.getElem_ofFn]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using not_lt.1 h),
      Option.getD_none]

/-- **The density of the binding of `SkylineCoalescent(populationSizes = θ, groupSizes = g, taxa)`**,
the classic skyline, with the sampling ages `s` the heights of the leaves of `t`, at `t`, is
`exp (logClassicSkylineCoalescent θ g t)`. -/
theorem classicSkylineCoalescent_dens_eq {K : ℕ} (θ : Fin K → Spec.PositiveReal)
    (g : Fin K → Spec.PositiveInteger) (hg : ∑ i, (g i : ℕ) = Fintype.card ι - 1)
    (s : ι → Spec.NonNegativeReal) {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hs : ∀ a, (s a : ℝ) = gen t a a) :
    (Spec.classicSkylineCoalescent K s).dens ⟨(θ, g), hg⟩ (toTime t hw)
      = ENNReal.ofReal (Real.exp (logClassicSkylineCoalescent (List.ofFn fun i => (θ i : ℝ))
          (List.ofFn fun i => (g i : ℕ)) t)) := by
  have he : (fun a => (s a : ℝ)) = ages t := funext hs
  have hΘ : classicSize (List.ofFn fun i => (θ i : ℝ)) (List.ofFn fun i => (g i : ℕ))
      = Spec.skySize (θ, g) := funext fun c => classicSize_ofFn θ g c
  show skyTreeDens (Spec.skySize (θ, g)) (fun a => (s a : ℝ)) 0 (toTime t hw) = _
  rw [he, logClassicSkylineCoalescent, hΘ]
  exact skyTreeDens_dated_eq (Spec.skySize_pos (θ, g)) hw ht hd
    (fun a => by rw [ages, ← hs a]; exact (s a).2)

end Classic

end Rank

end HTree

end PhyloLean
