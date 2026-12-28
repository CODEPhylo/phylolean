import PhyloLean.Exec.PoissonTaxa
import PhyloLean.Exec.ArrivalsTaxaCorrect
import PhyloLean.PointProcess.PoissonOrigin

/-!
# The program for the Poisson taxa law is its density

Over the real numbers, for a population function `f` whose reciprocal is the sampling intensity,
`exp (logPoissonTaxa f.N I T t) = e^{-L} / n! · ∏ (1 / N(tᵢ))`, `L = ∫₀ᵀ du / N(u)` the mass of the
intensity on the window: the density of `poissonTaxaLaw` on `[0, T]` at `n` taxa
(`lintegral_poissonTaxaPart`).

| Statement | Declaration |
|---|---|
| the mass of the intensity `1 / N` on the window is the time change at `T` | `sampMass_rate` |
| the program is the density | `poissonTaxa_eq` |
| the program for preferential sampling on a skyline is the density | `preferentialPoisson_eq` |
| on the window from `0` to the oldest taxon, the youngest at `0`, the density is that of the arrivals taxa law times the intensity at the youngest | `logPoissonTaxa_eq_logArrivalsTaxa` |
| the program for the law given a taxon at the origin is its density | `poissonOriginTaxa_eq`, `preferentialPoissonOrigin_eq` |
| at the window that ends at the oldest taxon, the law given a taxon at the origin and the arrivals taxa law have one density | `logPoissonOriginTaxa_eq_logArrivalsTaxa` |
-/

open MeasureTheory Set
open scoped Nat ENNReal

namespace PhyloLean

/-- The mass on `[0, T]` of the intensity `1 / N` is the time change of `N` at `T`. -/
theorem sampMass_rate (f : PopFun) {T : ℝ} (hT : 0 ≤ T) :
    sampMass (fun u => ENNReal.ofReal (f.rate u)) T = ENNReal.ofReal (f.timeChange T) := by
  have hint : IntegrableOn f.rate (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 (f.intervalIntegrable_rate 0 T)
  rw [sampMass, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun u => (f.rate_pos u).le),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  rfl

namespace HTree

variable {ι : Type}

/-- **The program for the Poisson taxa law is its density**: with the sampling intensity the
reciprocal of the population function `f` and `I` its integral,
`exp (logPoissonTaxa f.N I T t) = e^{-L} / n! · ∏ᵢ (1/N(tᵢ))`, `L` the time change at `T`. -/
theorem poissonTaxa_eq (f : PopFun) {I : ℝ → ℝ} (hI : ∀ u, 0 ≤ u → I u = f.intensity u)
    (t : HTree ℝ ι) {T : ℝ} (hT : 0 ≤ T) (h0 : ∀ u ∈ leafHeights t, 0 ≤ u) :
    Real.exp (logPoissonTaxa f.N I T t)
      = Real.exp (-(f.timeChange T)) * (((leafHeights t).length ! : ℕ) : ℝ)⁻¹ *
          ((leafHeights t).map fun u => (f.N u)⁻¹).prod := by
  have hsum : ∀ xs : List ℝ, (∀ u ∈ xs, 0 ≤ u) →
      Real.exp (-(xs.map fun u => Real.log (f.N u)).sum) = (xs.map fun u => (f.N u)⁻¹).prod := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h
      rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, neg_add, Real.exp_add,
        ih fun u hu => h u (by simp [hu]), Real.exp_neg,
        Real.exp_log (f.N_pos (h x (by simp)))]
  unfold logPoissonTaxa
  rw [sumL_eq, logFact_eq, hI _ hT, PopFun.timeChange_apply']
  show Real.exp (-_ - Real.log _ - (List.map (fun u => Real.log (f.N u)) _).sum) = _
  rw [show ∀ p q r : ℝ, -p - q - r = -p + -q + -r from fun p q r => by ring,
    Real.exp_add, Real.exp_add, hsum _ h0, Real.exp_neg (Real.log _),
    Real.exp_log (Nat.cast_pos.2 (Nat.factorial_pos _))]

/-- **The program for preferential sampling on a skyline is the density of the Poisson taxa law**
with the intensity `e^{β₀} N(t)^{β₁}` on the window `[0, T]`. -/
theorem preferentialPoisson_eq {k : ℕ} (β₀ β₁ : ℝ) (θ : Fin (k + 1) → ℝ) (c : Fin k → ℝ)
    (hc : StrictMono c) (hc0 : ∀ i, 0 ≤ c i) (t : HTree ℝ ι) {T : ℝ} (hT : 0 ≤ T)
    (h0 : ∀ u ∈ leafHeights t, 0 ≤ u) :
    let f := PopFun.skyline (fun i => prefSize β₀ β₁ (θ i)) (fun i => prefSize_pos β₀ β₁ (θ i)) c
    Real.exp (logPreferentialPoisson β₀ β₁ (List.ofFn θ) (List.ofFn c) T t)
      = Real.exp (-(f.timeChange T)) * (((leafHeights t).length ! : ℕ) : ℝ)⁻¹ *
          ((leafHeights t).map fun u => (f.N u)⁻¹).prod := by
  intro f
  have hN : skySizeAt (List.map (prefSize β₀ β₁) (List.ofFn θ)) (List.ofFn c) = f.N := by
    funext u
    rw [List.map_ofFn, skySizeAt_ofFn]
    rfl
  unfold logPreferentialPoisson
  rw [hN]
  refine poissonTaxa_eq f (fun u hu => ?_) t hT h0
  rw [List.map_ofFn]
  exact skyIntensity_eq _ (fun i => prefSize_pos β₀ β₁ (θ i)) c hc hc0 hu

/-- **The two taxa laws on the window set by the taxa**: when the integral `I` is `0` at the
youngest age, the log-density of the Poisson taxa law on the window up to the oldest age is that
of the arrivals taxa law plus the log of the intensity at the youngest. -/
theorem logPoissonTaxa_eq_logArrivalsTaxa (N I : ℝ → ℝ) (t : HTree ℝ ι)
    (ha : I (youngestL (leafHeights t)) = 0) :
    logPoissonTaxa N I (oldestL (leafHeights t)) t
      = logArrivalsTaxa N I t - Real.log (N (youngestL (leafHeights t))) := by
  unfold logPoissonTaxa logArrivalsTaxa
  simp only [ha]
  show -_ - _ - _ = Real.log _ - _ - _ - (_ - 0) - Real.log _
  ring

/-- **The program for the Poisson taxa law given a taxon at the origin is its density**:
`exp (logPoissonOriginTaxa f.N I T t) = e^{-L} / n! · ∏ᵢ (1/N(tᵢ)) · N(a)`, the product over all the
`n` taxa and `N(a)` removing the factor of the youngest (`lintegral_poissonOriginPart`). -/
theorem poissonOriginTaxa_eq (f : PopFun) {I : ℝ → ℝ} (hI : ∀ u, 0 ≤ u → I u = f.intensity u)
    (t : HTree ℝ ι) {T : ℝ} (hT : 0 ≤ T) (h0 : ∀ u ∈ leafHeights t, 0 ≤ u) :
    Real.exp (logPoissonOriginTaxa f.N I T t)
      = Real.exp (-(f.timeChange T)) * (((leafHeights t).length ! : ℕ) : ℝ)⁻¹ *
          ((leafHeights t).map fun u => (f.N u)⁻¹).prod * f.N (youngestL (leafHeights t)) := by
  unfold logPoissonOriginTaxa
  show Real.exp (_ + Real.log _) = _
  rw [Real.exp_add, poissonTaxa_eq f hI t hT h0, Real.exp_log (f.N_pos (youngestL_nonneg h0))]

/-- The program for preferential sampling on a skyline is the density of the Poisson taxa law
given a taxon at the origin. -/
theorem preferentialPoissonOrigin_eq {k : ℕ} (β₀ β₁ : ℝ) (θ : Fin (k + 1) → ℝ) (c : Fin k → ℝ)
    (hc : StrictMono c) (hc0 : ∀ i, 0 ≤ c i) (t : HTree ℝ ι) {T : ℝ} (hT : 0 ≤ T)
    (h0 : ∀ u ∈ leafHeights t, 0 ≤ u) :
    let f := PopFun.skyline (fun i => prefSize β₀ β₁ (θ i)) (fun i => prefSize_pos β₀ β₁ (θ i)) c
    Real.exp (logPreferentialPoissonOrigin β₀ β₁ (List.ofFn θ) (List.ofFn c) T t)
      = Real.exp (-(f.timeChange T)) * (((leafHeights t).length ! : ℕ) : ℝ)⁻¹ *
          ((leafHeights t).map fun u => (f.N u)⁻¹).prod * f.N (youngestL (leafHeights t)) := by
  intro f
  have hN : skySizeAt (List.map (prefSize β₀ β₁) (List.ofFn θ)) (List.ofFn c) = f.N := by
    funext u
    rw [List.map_ofFn, skySizeAt_ofFn]
    rfl
  unfold logPreferentialPoissonOrigin
  rw [hN]
  refine poissonOriginTaxa_eq f (fun u hu => ?_) t hT h0
  rw [List.map_ofFn]
  exact skyIntensity_eq _ (fun i => prefSize_pos β₀ β₁ (θ i)) c hc hc0 hu

/-- **At the window that ends at the oldest taxon the two laws back from the youngest taxon have
one density**: when the integral `I` is `0` at the youngest age, the log-density of the Poisson
taxa law given a taxon at the origin, on the window up to the oldest age, is that of the arrivals
taxa law. -/
theorem logPoissonOriginTaxa_eq_logArrivalsTaxa (N I : ℝ → ℝ) (t : HTree ℝ ι)
    (ha : I (youngestL (leafHeights t)) = 0) :
    logPoissonOriginTaxa N I (oldestL (leafHeights t)) t = logArrivalsTaxa N I t := by
  unfold logPoissonOriginTaxa
  rw [logPoissonTaxa_eq_logArrivalsTaxa N I t ha]
  show _ - Real.log _ + Real.log _ = _
  ring

end HTree

end PhyloLean
