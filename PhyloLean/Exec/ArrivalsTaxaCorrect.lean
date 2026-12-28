import PhyloLean.Exec.ArrivalsTaxa
import PhyloLean.Exec.PopCorrect
import PhyloLean.PointProcess.ArrivalsTaxa

/-!
# The program for the arrivals taxa law is its density

Over the real numbers, for a population function `f` whose reciprocal is the sampling intensity
and a program `I` for its integral, `exp (logArrivalsTaxa f.N I t)` is

`1/n! · ∏ (1 / N(tᵢ)) over the taxa but the youngest · exp (-(S(b) - S(a)))`,

`S = f.timeChange` the cumulative intensity, `a` the youngest age and `b` the oldest. This is the
density of `arrivalsTaxaLaw S a (n - 1)`: `1/n` for the label of the youngest, and the density
`1/(n-1)! · ∏ S'(tᵢ) · exp (-(S(b) - S(a)))` of the others (`lintegral_arrivalsLaw`), `S'` being
`1 / N` where `N` is continuous (`PopFun.hasDerivAt_timeChange`).

| Statement | Declaration |
|---|---|
| the least and the greatest of a list, as programs | `youngestL_cons`, `oldestL_cons` |
| the program is the density | `arrivalsTaxa_eq` |
| the program for preferential sampling on a skyline is the density, with the intensity `e^{β₀} N^{β₁}` | `preferentialArrivals_eq`, `prefSize_inv` |
-/

open scoped Nat

namespace PhyloLean

namespace HTree

variable {ι : Type}

theorem youngestL_cons (x : ℝ) (xs : List ℝ) : youngestL (x :: xs) = xs.foldl min x := by
  show xs.foldl (fun m y => if ExpLog.ble y m = true then y else m) x = _
  congr 1
  funext m y
  show (if decide (y ≤ m) = true then y else m) = min m y
  by_cases h : y ≤ m
  · rw [ite_eq_left (by simpa using h), min_eq_right h]
  · rw [ite_eq_right (by simpa using h), min_eq_left (le_of_not_ge h)]

theorem oldestL_cons (x : ℝ) (xs : List ℝ) : oldestL (x :: xs) = xs.foldl max x := by
  show xs.foldl (fun m y => if ExpLog.ble m y = true then y else m) x = _
  congr 1
  funext m y
  show (if decide (m ≤ y) = true then y else m) = max m y
  by_cases h : m ≤ y <;> simp [h, max_def]

theorem youngestL_nonneg : ∀ {xs : List ℝ}, (∀ u ∈ xs, 0 ≤ u) → 0 ≤ youngestL xs
  | [], _ => le_rfl
  | x :: xs, h => by
    rw [youngestL_cons]
    have : ∀ (ys : List ℝ) (m : ℝ), 0 ≤ m → (∀ u ∈ ys, 0 ≤ u) → 0 ≤ ys.foldl min m := by
      intro ys
      induction ys with
      | nil => intro m hm _; exact hm
      | cons y ys ih =>
        intro m hm hy
        exact ih _ (le_min hm (hy y (by simp))) fun u hu => hy u (by simp [hu])
    exact this xs x (h x (by simp)) fun u hu => h u (by simp [hu])

theorem oldestL_nonneg : ∀ {xs : List ℝ}, (∀ u ∈ xs, 0 ≤ u) → 0 ≤ oldestL xs
  | [], _ => le_rfl
  | x :: xs, h => by
    rw [oldestL_cons]
    have : ∀ (ys : List ℝ) (m : ℝ), 0 ≤ m → 0 ≤ ys.foldl max m := by
      intro ys
      induction ys with
      | nil => intro m hm; exact hm
      | cons y ys ih => intro m hm; exact ih _ (le_max_of_le_left hm)
    exact this xs x (h x (by simp))

/-- **The program for the arrivals taxa law is its density**: with the sampling intensity the
reciprocal of the population function `f` and `I` its integral,
`exp (logArrivalsTaxa f.N I t) = 1/n! · ∏ᵢ (1/N(tᵢ)) · N(a) · exp (-(S(b) - S(a)))`, the product
over all the taxa and `N(a)` removing the factor of the youngest. -/
theorem arrivalsTaxa_eq (f : PopFun) {I : ℝ → ℝ} (hI : ∀ u, 0 ≤ u → I u = f.intensity u)
    (t : HTree ℝ ι) (h0 : ∀ u ∈ leafHeights t, 0 ≤ u) :
    Real.exp (logArrivalsTaxa f.N I t)
      = (((leafHeights t).length ! : ℕ) : ℝ)⁻¹ * ((leafHeights t).map fun u => (f.N u)⁻¹).prod *
          f.N (youngestL (leafHeights t)) *
          Real.exp (-(f.timeChange (oldestL (leafHeights t)) - f.timeChange (youngestL (leafHeights t)))) := by
  have ha := youngestL_nonneg h0
  have hb := oldestL_nonneg h0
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
  unfold logArrivalsTaxa
  simp only
  rw [sumL_eq, logFact_eq, hI _ hb, hI _ ha, PopFun.timeChange_apply', PopFun.timeChange_apply']
  show Real.exp (Real.log _ - Real.log _ - (List.map (fun u => Real.log (f.N u)) _).sum - _) = _
  rw [show ∀ r p q s : ℝ, r - p - q - s = r + -p + -q + -s from fun r p q s => by ring,
    Real.exp_add, Real.exp_add, Real.exp_add, hsum _ h0, Real.exp_neg,
    Real.exp_log (f.N_pos ha), Real.exp_log (Nat.cast_pos.2 (Nat.factorial_pos _))]
  ring

theorem prefSize_pos (β₀ β₁ N : ℝ) : 0 < prefSize β₀ β₁ N := Real.exp_pos _

/-- The reciprocal of `prefSize` is the preferential-sampling intensity `e^{β₀} N^{β₁}`. -/
theorem prefSize_inv (β₀ β₁ : ℝ) {N : ℝ} (hN : 0 < N) :
    (prefSize β₀ β₁ N)⁻¹ = Real.exp β₀ * N ^ β₁ := by
  show (Real.exp (-(β₀ + β₁ * Real.log N)))⁻¹ = _
  rw [← Real.exp_neg, neg_neg, Real.exp_add, Real.rpow_def_of_pos hN, mul_comm β₁]

/-- **The program for preferential sampling on a skyline is the density of the arrivals taxa law**
with the intensity `e^{β₀} N(t)^{β₁}`, `N` the skyline with the sizes `θ` and the change times `c`:
the cumulative intensity is the time change of the skyline of the reciprocals. -/
theorem preferentialArrivals_eq {k : ℕ} (β₀ β₁ : ℝ) (θ : Fin (k + 1) → ℝ) (c : Fin k → ℝ)
    (hc : StrictMono c) (hc0 : ∀ i, 0 ≤ c i) (t : HTree ℝ ι) (h0 : ∀ u ∈ leafHeights t, 0 ≤ u) :
    let f := PopFun.skyline (fun i => prefSize β₀ β₁ (θ i)) (fun i => prefSize_pos β₀ β₁ (θ i)) c
    Real.exp (logPreferentialArrivals β₀ β₁ (List.ofFn θ) (List.ofFn c) t)
      = (((leafHeights t).length ! : ℕ) : ℝ)⁻¹ * ((leafHeights t).map fun u => (f.N u)⁻¹).prod *
          f.N (youngestL (leafHeights t)) *
          Real.exp (-(f.timeChange (oldestL (leafHeights t)) - f.timeChange (youngestL (leafHeights t)))) := by
  intro f
  have hN : skySizeAt (List.map (prefSize β₀ β₁) (List.ofFn θ)) (List.ofFn c) = f.N := by
    funext u
    rw [List.map_ofFn, skySizeAt_ofFn]
    rfl
  unfold logPreferentialArrivals
  rw [hN]
  refine arrivalsTaxa_eq f (fun u hu => ?_) t h0
  rw [List.map_ofFn]
  exact skyIntensity_eq _ (fun i => prefSize_pos β₀ β₁ (θ i)) c hc hc0 hu

end HTree

end PhyloLean
