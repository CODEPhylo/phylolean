import PhyloLean.Exec.FBDCorrect
import PhyloLean.Exec.FBDStable

/-!
# The stable fossilized birth-death programs are those of `Exec/FBD`

Over `ℝ`, the programs of `Exec/FBDStable.lean`, which keep the logs of the coefficients of `Ψ`
about the point where it is wanted, have the values of the programs of `Exec/FBD.lean`, which keep
the coefficients of `Ψ` about `0`; so the theorems of `Exec/FBDCorrect.lean` and
`Exec/FBDTreeCorrect.lean` hold of them. Rounding is not covered.

**The argument.** With `c = λ (Ḡ(0) - gX)`, a fossil at the age `s` acts on the Taylor polynomial
`Ψ(c + y')` as `(e₀ + e₁ y' + e₂ y'²) d/dy'` (`comp_agesStepL`), a recurrence on the coefficients
(`coeff_quad_mul_derivative`). The state of the program is the logs of the coefficients of order
below `W`, those past the end of the list being `0` (`LogCoefs`): this holds at the start
(`logCoefs_stableInit`), is kept by a step, `W` falling by one (`LogCoefs.step`, and
`LogCoefs.step0` at a factor `w = 0`), and at the end
`W = 3`.

| Theorem | Statement |
|---|---|
| `exp_logSumExp` | `exp (logSumExp xs) = ∑ exp x`, `xs` nonempty |
| `logPsiAt_eq` | `logPsiAt … e = log Ψ^{(e)}(c)`, `e ≤ 2`, where `Ψ^{(e)}(c) > 0` |
| `logFBDOriginNormS_eq`, `logFBDRootNormS_eq`, `logFBDAgesNormS_eq` | the normalisers are those of `Exec/FBD` |
| `logFBDOriginAgesS_eq`, `logFBDRootAgesS_eq`, `logFBDAgesS_eq` | the densities are those of `Exec/FBD` |

Hypotheses: those of `fbdOriginNorm_eq`, `fbdRootNorm_eq` and `fbdAgesNorm_eq`. For `μ = 0`, `ρ = 1`
the factor `w` of a fossil tip is `0` (`saTip_eq_zero_of_corner`) and a step leaves out the term with
that factor (`stableStepL0`, `LogCoefs.step0`), so these theorems hold there too: given the origin,
or with it integrated out, with one sample at the present; given the root age with two, fewer giving
the normaliser `0`. There the equalities of the log-densities say only that the two programs agree:
a tree with a fossil tip has density `0`, which has no log, and the value is the density of the law
under `ρ < 1` or `μ > 0` (`Exec/FBDStableTreeCorrect`).
-/

open Polynomial
open scoped Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

variable {lam mu psi rho : ℝ}

/-! ### Sums of exponentials -/

/-- **`logSumExp` is `log ∑ exp`** on a nonempty list. -/
theorem exp_logSumExp {xs : List ℝ} (h : xs ≠ []) :
    Real.exp (logSumExp xs) = (xs.map Real.exp).sum := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h
  set M := maxL x xs with hM
  have hs : ((x :: xs).map fun y => Real.exp (y - M)).sum
      = ((x :: xs).map Real.exp).sum * Real.exp (-M) := by
    rw [← List.sum_map_mul_right]
    simp only [sub_eq_add_neg, Real.exp_add]
  have hpos : 0 < ((x :: xs).map Real.exp).sum :=
    List.sum_pos _ (by simp only [List.mem_map]; rintro _ ⟨y, -, rfl⟩; exact Real.exp_pos y)
      (by simp)
  show Real.exp (M + Real.log (sumL ((x :: xs).map fun y => Real.exp (y - M)))) = _
  rw [sumL_eq, hs, Real.exp_add, Real.exp_log (mul_pos hpos (Real.exp_pos _)), Real.exp_neg]
  field_simp

/-! ### The recurrence on the coefficients -/

/-- The coefficients of `(e₀ + e₁ X + e₂ X²) A'`. -/
theorem coeff_quad_mul_derivative (e0 e1 e2 : ℝ) (A : ℝ[X]) (j : ℕ) :
    ((C e0 + C e1 * X + C e2 * X ^ 2) * derivative A).coeff j
      = e0 * ((j + 1 : ℕ) : ℝ) * A.coeff (j + 1) + e1 * (j : ℝ) * A.coeff j
        + e2 * ((j - 1 : ℕ) : ℝ) * A.coeff (j - 1) := by
  have h : (C e0 + C e1 * X + C e2 * X ^ 2) * derivative A
      = C e0 * derivative A + X * (C e1 * derivative A) + X * (X * (C e2 * derivative A)) := by
    ring
  rw [h]
  rcases j with _ | _ | j
  · simp [coeff_derivative]
  · simp [coeff_derivative]
    ring
  · simp only [coeff_add, coeff_X_mul, coeff_C_mul, coeff_derivative, Nat.add_sub_cancel]
    push_cast
    ring

/-- A fossil at the age `s` on `Ψ` expanded about `c = λ (Ḡ(0) - gX)`. -/
theorem comp_agesStepL (gX s : ℝ) (p : List ℝ) {c δ w : ℝ}
    (hc : c = lam * (fbdGTail lam mu psi rho 0 - gX))
    (hδ : δ = lam * (fbdGTail lam mu psi rho s - gX)) (hw : w = fbdTip lam mu psi rho s) :
    (polyOf (agesStepL lam mu psi rho s p)).comp (X + C c)
      = (C (δ * (psi + w * δ)) + C (psi + 2 * (w * δ)) * X + C w * X ^ 2)
        * derivative ((polyOf p).comp (X + C c)) := by
  have hu : fbdU lam mu psi rho s = c - δ := by rw [hc, hδ, fbdU]; ring
  have hD : derivative ((polyOf p).comp (X + C c)) = (derivative (polyOf p)).comp (X + C c) := by
    simp [derivative_comp]
  rw [hD]
  unfold agesStepL
  rw [polyOf_polyMulLin, polyOf_polyMulLin, polyOf_polyDeriv, hu, ← hw]
  simp only [mul_comp, add_comp, sub_comp, neg_comp, one_comp, C_comp, X_comp, map_neg, map_sub,
    map_add, map_mul, map_one, map_ofNat]
  ring

/-! ### The state of the program -/

/-- The list `l` holds the logs of the first coefficients `a`, those past its end and of order
below `W` being `0`. -/
structure LogCoefs (a : ℕ → ℝ) (W : ℕ) (l : List ℝ) : Prop where
  two_le : 2 ≤ l.length
  exp_getD : ∀ j < l.length, Real.exp (l.getD j 0) = a j
  eq_zero : ∀ j, l.length ≤ j → j < W → a j = 0

/-- The start: the coefficients of `(m - 1)! (4ρ)^m (c + y')^m`. -/
theorem logCoefs_stableInit (hrho : 0 < rho) {c : ℝ} (hc : 0 < c) {m W : ℕ} (hm : 1 ≤ m)
    (hW : 2 ≤ W) :
    LogCoefs (C ((m - 1)! * (4 * rho) ^ m) * (X + C c) ^ m : ℝ[X]).coeff W
      (stableInit rho c m W) := by
  have hlen : (stableInit rho c m W).length = min (m + 1) W := by simp [stableInit]
  refine ⟨by omega, fun j hj => ?_, fun j hj hjW => ?_⟩
  · rw [hlen] at hj
    have hjm : j ≤ m := by omega
    have hget : (stableInit rho c m W).getD j 0
        = Real.log ((m - 1)! : ℝ) + (m : ℝ) * Real.log (((4 : ℕ) : ℝ) * rho)
          + (Real.log (m ! : ℝ) - Real.log (j ! : ℝ) - Real.log ((m - j)! : ℝ))
          + ((m - j : ℕ) : ℝ) * Real.log c := by
      simp only [stableInit, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, Option.getD_some, logFact_eq]
      rfl
    have hf (k : ℕ) : (0 : ℝ) < (k ! : ℝ) := by positivity
    have h4 : 0 < ((4 : ℕ) : ℝ) * rho := by positivity
    rw [hget, coeff_C_mul, coeff_X_add_C_pow, Nat.cast_choose ℝ hjm, ← Real.log_pow,
      ← Real.log_pow, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_sub,
      Real.exp_log (hf _), Real.exp_log (hf _), Real.exp_log (hf _), Real.exp_log (hf _),
      Real.exp_log (pow_pos h4 _), Real.exp_log (pow_pos hc _)]
    push_cast
    field_simp
  · rw [hlen] at hj
    rw [coeff_C_mul, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- One step of the program is one step of the recurrence, the number of orders kept falling by
one. -/
theorem LogCoefs.step {a b : ℕ → ℝ} {W : ℕ} {l : List ℝ} (h : LogCoefs a W l) (hW : 4 ≤ W)
    {e0 e1 e2 : ℝ} (h0 : 0 < e0) (h1 : 0 < e1) (h2 : 0 < e2)
    (hb : ∀ j, b j = e0 * ((j + 1 : ℕ) : ℝ) * a (j + 1) + e1 * (j : ℝ) * a j
      + e2 * ((j - 1 : ℕ) : ℝ) * a (j - 1)) :
    LogCoefs b (W - 1) (stableStepL (Real.log e0) (Real.log e1) (Real.log e2) W l) := by
  obtain ⟨hl, hexp, hz⟩ := h
  have hlen : (stableStepL (Real.log e0) (Real.log e1) (Real.log e2) W l).length
      = min (l.length + 1) (W - 1) := by simp [stableStepL]
  refine ⟨by omega, fun j hj => ?_, fun j hj hjW => ?_⟩
  · rw [hlen] at hj
    have hterm {e : ℝ} (he : 0 < e) {k i : ℕ} (hk : 0 < k) (hi : i < l.length) :
        Real.exp (Real.log e + Real.log (k : ℝ) + l.getD i 0) = e * (k : ℝ) * a i := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log he, Real.exp_log (by exact_mod_cast hk),
        hexp i hi]
    have hget : (stableStepL (Real.log e0) (Real.log e1) (Real.log e2) W l).getD j 0
        = logSumExp
          ((if j + 1 < l.length then
              [Real.log e0 + Real.log ((j + 1 : ℕ) : ℝ) + l.getD (j + 1) 0] else [])
            ++ ((if 1 ≤ j ∧ j < l.length then
              [Real.log e1 + Real.log (j : ℝ) + l.getD j 0] else [])
            ++ (if 2 ≤ j ∧ j - 1 < l.length then
              [Real.log e2 + Real.log ((j - 1 : ℕ) : ℝ) + l.getD (j - 1) 0] else []))) := by
      simp only [stableStepL, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, Option.getD_some,
        Array.getD_eq_getD_getElem?, List.getElem?_toArray]
      rfl
    have hne : ((if j + 1 < l.length then
              [Real.log e0 + Real.log ((j + 1 : ℕ) : ℝ) + l.getD (j + 1) 0] else [])
            ++ ((if 1 ≤ j ∧ j < l.length then
              [Real.log e1 + Real.log (j : ℝ) + l.getD j 0] else [])
            ++ (if 2 ≤ j ∧ j - 1 < l.length then
              [Real.log e2 + Real.log ((j - 1 : ℕ) : ℝ) + l.getD (j - 1) 0] else []))) ≠ [] := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [ite_eq_left (by omega)]; simp
      · rcases Nat.lt_or_ge j l.length with h' | h'
        · rw [ite_eq_left (c := 1 ≤ j ∧ j < l.length) ⟨h, h'⟩]; simp
        · rw [ite_eq_left (c := 2 ≤ j ∧ j - 1 < l.length) (by omega)]; simp
    rw [hget, exp_logSumExp hne, List.map_append, List.map_append, List.sum_append,
      List.sum_append, hb, ← add_assoc]
    congr 1
    · congr 1
      · split_ifs with hc
        · simpa using hterm h0 (Nat.succ_pos j) hc
        · rw [hz (j + 1) (by omega) (by omega)]; simp
      · split_ifs with hc
        · simpa using hterm h1 (k := j) (by omega) hc.2
        · rcases Nat.eq_zero_or_pos j with h | h
          · simp [h]
          · rw [hz j (by omega) (by omega)]; simp
    · split_ifs with hc
      · simpa using hterm h2 (k := j - 1) (by omega) hc.2
      · have : j - 1 = 0 := by omega
        simp [this]
  · rw [hlen] at hj
    rw [hb, hz (j + 1) (by omega) (by omega), hz j (by omega) (by omega),
      hz (j - 1) (by omega) (by omega)]
    simp

/-- One step of the program at a fossil whose tip has factor `0` is one step of the recurrence with
`e₂ = 0`: the list does not grow. -/
theorem LogCoefs.step0 {a b : ℕ → ℝ} {W : ℕ} {l : List ℝ} (h : LogCoefs a W l) (hW : 4 ≤ W)
    {e0 e1 : ℝ} (h0 : 0 < e0) (h1 : 0 < e1)
    (hb : ∀ j, b j = e0 * ((j + 1 : ℕ) : ℝ) * a (j + 1) + e1 * (j : ℝ) * a j) :
    LogCoefs b (W - 1) (stableStepL0 (Real.log e0) (Real.log e1) W l) := by
  obtain ⟨hl, hexp, hz⟩ := h
  have hlen : (stableStepL0 (Real.log e0) (Real.log e1) W l).length = min l.length (W - 1) := by
    simp [stableStepL0]
  refine ⟨by omega, fun j hj => ?_, fun j hj hjW => ?_⟩
  · rw [hlen] at hj
    have hterm {e : ℝ} (he : 0 < e) {k i : ℕ} (hk : 0 < k) (hi : i < l.length) :
        Real.exp (Real.log e + Real.log (k : ℝ) + l.getD i 0) = e * (k : ℝ) * a i := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log he, Real.exp_log (by exact_mod_cast hk),
        hexp i hi]
    have hget : (stableStepL0 (Real.log e0) (Real.log e1) W l).getD j 0
        = logSumExp
          ((if j + 1 < l.length then
              [Real.log e0 + Real.log ((j + 1 : ℕ) : ℝ) + l.getD (j + 1) 0] else [])
            ++ (if 1 ≤ j ∧ j < l.length then
              [Real.log e1 + Real.log (j : ℝ) + l.getD j 0] else [])) := by
      simp only [stableStepL0, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, Option.getD_some,
        Array.getD_eq_getD_getElem?, List.getElem?_toArray]
      rfl
    have hne : ((if j + 1 < l.length then
              [Real.log e0 + Real.log ((j + 1 : ℕ) : ℝ) + l.getD (j + 1) 0] else [])
            ++ (if 1 ≤ j ∧ j < l.length then
              [Real.log e1 + Real.log (j : ℝ) + l.getD j 0] else [])) ≠ [] := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [ite_eq_left (by omega)]; simp
      · rw [ite_eq_left (c := 1 ≤ j ∧ j < l.length) (by omega)]; simp
    rw [hget, exp_logSumExp hne, List.map_append, List.sum_append, hb]
    congr 1
    · split_ifs with hc
      · simpa using hterm h0 (Nat.succ_pos j) hc
      · rw [hz (j + 1) (by omega) (by omega)]; simp
    · split_ifs with hc
      · simpa using hterm h1 (k := j) (by omega) hc.2
      · have : j = 0 := by omega
        simp [this]
  · rw [hlen] at hj
    rw [hb, hz (j + 1) (by omega) (by omega), hz j (by omega) (by omega)]
    simp

/-- The state after the fossil ages `L`. -/
theorem logCoefs_foldl (hpsi : 0 < psi) (gX : ℝ) {c : ℝ}
    (hc : c = lam * (fbdGTail lam mu psi rho 0 - gX)) :
    ∀ (L : List ℝ), (∀ s ∈ L, 0 < lam * (fbdGTail lam mu psi rho s - gX)) →
      (∀ s ∈ L, 0 ≤ fbdTip lam mu psi rho s) → ∀ (p l : List ℝ),
      LogCoefs ((polyOf p).comp (X + C c)).coeff (L.length + 3) l →
      LogCoefs ((polyOf (L.foldl (fun p s => agesStepL lam mu psi rho s p) p)).comp
        (X + C c)).coeff 3 (L.foldl (stableStep lam mu psi rho gX) (l, L.length + 3)).1
  | [], _, _, _, _, h => h
  | s :: L, hδ, hw, p, l, h => by
    have hδs := hδ s List.mem_cons_self
    have hws := hw s List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons]
    refine logCoefs_foldl hpsi gX hc L (fun x hx => hδ x (List.mem_cons_of_mem _ hx))
      (fun x hx => hw x (List.mem_cons_of_mem _ hx)) _ _ ?_
    rcases hws.eq_or_lt with hw0 | hws
    · rw [ite_eq_left (by simp [ExpLog.ble, ← hw0])]
      refine h.step0 (W := L.length + 1 + 3) (by omega) (by positivity) hpsi fun j => ?_
      rw [comp_agesStepL gX s p hc rfl rfl, coeff_quad_mul_derivative, ← hw0]
      ring
    · rw [ite_eq_right (by simpa [ExpLog.ble] using hws)]
      refine h.step (W := L.length + 1 + 3) (by omega) (by positivity) ?_ hws fun j => ?_
      · show 0 < psi + ((2 : ℕ) : ℝ) * _
        positivity
      · rw [comp_agesStepL gX s p hc rfl rfl, coeff_quad_mul_derivative]
        norm_cast

/-- **The stable program computes `log Ψ^{(e)}(c)`**, `c = λ (Ḡ(0) - gX)`, `e ≤ 2`, wherever that
derivative is positive. The factors `w` of the fossil tips may be `0`. -/
theorem logPsiAt_eq (hpsi : 0 < psi) (hrho : 0 < rho) {gX c : ℝ}
    (hc : c = lam * (fbdGTail lam mu psi rho 0 - gX)) (hc0 : 0 < c) {m : ℕ} (hm : 1 ≤ m)
    {L : List ℝ} (hδ : ∀ s ∈ L, 0 < lam * (fbdGTail lam mu psi rho s - gX))
    (hw : ∀ s ∈ L, 0 ≤ fbdTip lam mu psi rho s) {e : ℕ} (he : e < 3)
    (hpos : 0 < (derivative^[e] (polyOf (agesPolyL lam mu psi rho m L))).eval c) :
    logPsiAt lam mu psi rho gX m L e
      = Real.log ((derivative^[e] (polyOf (agesPolyL lam mu psi rho m L))).eval c) := by
  have hinit : (polyOf (List.replicate m 0 ++
      [ExpLog.ofNat (factN (m - 1)) * powN (ExpLog.ofNat 4 * rho) m])).comp (X + C c)
      = C ((m - 1)! * (4 * rho) ^ m) * (X + C c) ^ m := by
    have h : (ExpLog.ofNat (factN (m - 1)) : ℝ) * powN (ExpLog.ofNat 4 * rho) m
        = ((m - 1)! : ℝ) * (4 * rho) ^ m := by
      show ((factN (m - 1) : ℕ) : ℝ) * powN (((4 : ℕ) : ℝ) * rho) m = _
      rw [powN_eq, factN_eq]
      push_cast
      rfl
    rw [polyOf_replicate_append, h, polyOf, polyOf, mul_zero, add_zero, mul_comp, X_pow_comp,
      C_comp, mul_comm]
  have hfin := logCoefs_foldl hpsi gX hc L hδ hw _ _
    (hinit ▸ logCoefs_stableInit hrho hc0 hm (by omega : 2 ≤ L.length + 3))
  change LogCoefs ((polyOf (agesPolyL lam mu psi rho m L)).comp (X + C c)).coeff 3 _ at hfin
  set P := polyOf (agesPolyL lam mu psi rho m L)
  have hT : (derivative^[e] P).eval c = (e ! : ℝ) * (P.comp (X + C c)).coeff e := by
    rw [← taylor_apply, taylor_coeff, ← factorial_smul_hasseDeriv]
    simp
  have hf : (0 : ℝ) < (e ! : ℝ) := by positivity
  rw [hT] at hpos ⊢
  have hlt : e < _ := not_le.1 fun hle => by
    rw [hfin.eq_zero e hle he, mul_zero] at hpos
    exact hpos.false
  rw [← hfin.exp_getD e hlt, Real.log_mul hf.ne' (Real.exp_pos _).ne', Real.log_exp, logPsiAt,
    logFact_eq, stableCoefs, hc]

/-! ### The tree's ages -/

/-- `Ḡ` is strictly decreasing on the nonnegative heights. -/
theorem bdsGTail_lt (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : bdsGTail lam mu psi rho b < bdsGTail lam mu psi rho a := by
  have hb : 0 < 1 + bdsC2 lam mu psi rho := by linarith
  have he : Real.exp (bdsC1 lam mu psi * a) < Real.exp (bdsC1 lam mu psi * b) :=
    Real.exp_lt_exp.2 (by nlinarith)
  have hpos := bdsGTail_den_pos hc1 hc2 ha
  unfold bdsGTail
  refine one_div_lt_one_div_of_lt (mul_pos (mul_pos hc1 hb) hpos) ?_
  refine mul_lt_mul_of_pos_left ?_ (mul_pos hc1 hb)
  nlinarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- `logPsiAt_eq` for the ages of a tree: `gX` is below `Ḡ` at `0` and at the ages. -/
theorem logTreePsiAt_eq (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hm : 1 ≤ extantNum d) {gX c : ℝ} (hc : c = lam * (fbdGTail lam mu psi rho 0 - gX))
    (h0 : gX < fbdGTail lam mu psi rho 0) (hd : ∀ i, gX < fbdGTail lam mu psi rho (d i)) {e : ℕ}
    (he : e < 3) (hpos : 0 < (derivative^[e] (polyOf (treePoly lam mu psi rho t))).eval c) :
    logTreePsiAt lam mu psi rho gX t e
      = Real.log ((derivative^[e] (polyOf (treePoly lam mu psi rho t))).eval c) := by
  have hmem : ∀ s ∈ fossilAgesL t, ∃ i, d i = s := fun s hs => by
    rw [fossilAgesL_eq ht, fossilAges, Multiset.mem_sort, Multiset.mem_map] at hs
    exact hs.imp fun i hi => hi.2
  refine logPsiAt_eq hpsi hrho hc (hc ▸ mul_pos hl (sub_pos.2 h0)) (by rwa [extantCount_eq ht])
    (fun s hs => ?_) (fun s hs => ?_) he hpos
  · obtain ⟨i, rfl⟩ := hmem s hs
    exact mul_pos hl (sub_pos.2 (hd i))
  · obtain ⟨i, rfl⟩ := hmem s hs
    rw [fbdTip_eq hl hpsi]
    exact saTip_nonneg (bdsrParams_zero hl hmu hpsi hrho.le hrho1) hl hpsi (hd0 i)

/-! ### The values are positive -/

/-- `Ψ'(u(T)) > 0`. -/
theorem polyEval_treePoly_origin_pos (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) {T : ℝ} {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i, d i < T) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    0 < polyEval (fbdU lam mu psi rho T) (polyDeriv (treePoly lam mu psi rho t)) := by
  have hp := bdsrParams_zero hl hmu hpsi hrho.le hrho1
  have hT : 0 ≤ T := (hd0 (Classical.arbitrary ι)).trans (hdT _).le
  have hg := bdsG_pos (bdsC1_pos (mu := mu) hl hpsi) (bdsC2_gt (mu := mu) hl hpsi hrho.le) hT
  have hpos := fbdOriginAgesNorm_pos_of_extant hp hl hpsi hrho hd0 hdT hinj hm
  rw [fbdOriginAgesNorm_eq_rec hp hl hpsi hd0 hdT hinj hm, ENNReal.ofReal_pos,
    fbdOriginAgesRec] at hpos
  rw [← eval_polyOf, polyOf_polyDeriv, treePoly, polyOf_agesPolyL hl hpsi, extantCount_eq ht,
    fossilAgesL_eq ht, fbdU_eq hl hpsi]
  by_contra h
  exact absurd hpos (not_lt.2 (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hg.le (not_lt.1 h)) (by positivity)))

/-- `Ψ''(u(R)) > 0`, `R` the height of the tree. -/
theorem polyEval_treePoly_root_pos (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < height t) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) (hc : (rho < 1 ∨ 0 < mu) ∨ 2 ≤ extantNum d) :
    0 < polyEval (fbdU lam mu psi rho (height t))
      (polyDeriv (polyDeriv (treePoly lam mu psi rho t))) := by
  have hp := bdsrParams_zero hl hmu hpsi hrho.le hrho1
  have hpos := (fbdRootAgesNorm_pos_iff hp hl hpsi hrho hn hd0 hdR hinj).2 (by simpa using hc)
  rw [fbdRootAgesNorm_eq_rec hp hl hpsi hn hd0 hdR hinj hm, ENNReal.ofReal_pos,
    fbdRootAgesRec] at hpos
  rw [← eval_polyOf, polyOf_polyDeriv, polyOf_polyDeriv, treePoly, polyOf_agesPolyL hl hpsi,
    extantCount_eq ht, fossilAgesL_eq ht, fbdU_eq hl hpsi]
  by_contra h
  exact absurd hpos (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)))

/-- `Ψ(λ Ḡ(0)) > 0`. -/
theorem polyEval_treePoly_ages_pos (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    0 < polyEval (lam * fbdGTail lam mu psi rho 0) (treePoly lam mu psi rho t) := by
  have hp := bdsrParams_zero hl hmu hpsi hrho.le hrho1
  have hpos := fbdAgesNorm_pos_of_extant hp hl hpsi hrho hd0 hinj hm
  rw [fbdAgesNorm_eq_rec hp hl hpsi hd0 hinj hm, ENNReal.ofReal_pos, fbdAgesRec] at hpos
  rw [← eval_polyOf, treePoly, polyOf_agesPolyL hl hpsi, extantCount_eq ht, fossilAgesL_eq ht,
    fbdGTail_eq hl hpsi]
  by_contra h
  exact absurd hpos (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)))

/-! ### `log Ψ'(u(T))`, `log Ψ''(u(R))`, `log Ψ(λ Ḡ(0))` -/

/-- `Ḡ(X)` is below `Ḡ` at every height in `[0, X)`. -/
theorem fbdGTail_lt (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : fbdGTail lam mu psi rho b < fbdGTail lam mu psi rho a := by
  rw [fbdGTail_eq hl hpsi, fbdGTail_eq hl hpsi]
  exact bdsGTail_lt (bdsC1_pos hl hpsi) (bdsC2_gt hl hpsi hrho.le) ha hab

/-- The stable program for `log Ψ'(u(T))` is that of `Exec/FBD`. -/
theorem logTreePsiAt_origin (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {T : ℝ} {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i, d i < T) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    logTreePsiAt lam mu psi rho (fbdGTail lam mu psi rho T) t 1
      = Real.log (polyEval (fbdU lam mu psi rho T)
        (polyDeriv (treePoly lam mu psi rho t))) := by
  have hpos := polyEval_treePoly_origin_pos hl hmu hpsi hrho hrho1 ht hd0 hdT hinj hm
  rw [← eval_polyOf, polyOf_polyDeriv] at hpos ⊢
  exact logTreePsiAt_eq hl hmu hpsi hrho hrho1 ht hd0 hm rfl
    (fbdGTail_lt hl hpsi hrho le_rfl ((hd0 (Classical.arbitrary ι)).trans_lt (hdT _)))
    (fun i => fbdGTail_lt hl hpsi hrho (hd0 i) (hdT i)) (by norm_num) hpos

/-- The stable program for `log Ψ''(u(R))`, `R` the height of the tree, is that of `Exec/FBD`. -/
theorem logTreePsiAt_root (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < height t) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) (hc : (rho < 1 ∨ 0 < mu) ∨ 2 ≤ extantNum d) :
    logTreePsiAt lam mu psi rho (fbdGTail lam mu psi rho (height t)) t 2
      = Real.log (polyEval (fbdU lam mu psi rho (height t))
        (polyDeriv (polyDeriv (treePoly lam mu psi rho t)))) := by
  have hpos := polyEval_treePoly_root_pos hl hmu hpsi hrho hrho1 hn ht hd0 hdR hinj hm hc
  rw [← eval_polyOf, polyOf_polyDeriv, polyOf_polyDeriv] at hpos ⊢
  exact logTreePsiAt_eq hl hmu hpsi hrho hrho1 ht hd0 hm rfl
    (fbdGTail_lt hl hpsi hrho le_rfl ((hd0 (Classical.arbitrary ι)).trans_lt (hdR _)))
    (fun i => fbdGTail_lt hl hpsi hrho (hd0 i) (hdR i)) (by norm_num) hpos

/-- The stable program for `log Ψ(λ Ḡ(0))` is that of `Exec/FBD`. -/
theorem logTreePsiAt_ages (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    logTreePsiAt lam mu psi rho 0 t 0
      = Real.log (polyEval (lam * fbdGTail lam mu psi rho 0) (treePoly lam mu psi rho t)) := by
  have hpos := polyEval_treePoly_ages_pos hl hmu hpsi hrho hrho1 ht hd0 hinj hm
  have hG {a : ℝ} (ha : 0 ≤ a) : 0 < fbdGTail lam mu psi rho a := by
    rw [fbdGTail_eq hl hpsi]
    exact bdsGTail_pos (bdsC1_pos hl hpsi) (bdsC2_gt hl hpsi hrho.le) ha
  rw [← eval_polyOf] at hpos ⊢
  exact logTreePsiAt_eq hl hmu hpsi hrho hrho1 ht hd0 hm (by rw [sub_zero]) (hG le_rfl)
    (fun i => hG (hd0 i)) (by norm_num) hpos

/-! ### The programs -/

/-- **The stable normaliser given the origin is that of `Exec/FBD`.** -/
theorem logFBDOriginNormS_eq (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {T : ℝ} {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i, d i < T) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    logFBDOriginNormS lam mu psi rho T t = logFBDOriginNorm lam mu psi rho T t := by
  rw [logFBDOriginNormS, logTreePsiAt_origin hl hmu hpsi hrho hrho1 ht hd0 hdT hinj hm]
  rfl

/-- **The stable normaliser given the root age is that of `Exec/FBD`.** -/
theorem logFBDRootNormS_eq (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < height t) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) (hc : (rho < 1 ∨ 0 < mu) ∨ 2 ≤ extantNum d) :
    logFBDRootNormS lam mu psi rho t = logFBDRootNorm lam mu psi rho t := by
  rw [logFBDRootNormS, logTreePsiAt_root hl hmu hpsi hrho hrho1 hn ht hd0 hdR hinj hm hc]
  rfl

/-- **The stable normaliser with the origin integrated out is that of `Exec/FBD`.** -/
theorem logFBDAgesNormS_eq (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    logFBDAgesNormS lam mu psi rho t = logFBDAgesNorm lam mu psi rho t := by
  rw [logFBDAgesNormS, logTreePsiAt_ages hl hmu hpsi hrho hrho1 ht hd0 hinj hm]
  rfl

/-- **The stable log-density given the origin is that of `Exec/FBD`.** -/
theorem logFBDOriginAgesS_eq (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {T : ℝ} {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i, d i < T) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    logFBDOriginAgesS lam mu psi rho T t = logFBDOriginAges lam mu psi rho T t := by
  rw [logFBDOriginAgesS, logTreePsiAt_origin hl hmu hpsi hrho hrho1 ht hd0 hdT hinj hm]
  rfl

/-- **The stable log-density given the root age is that of `Exec/FBD`.** -/
theorem logFBDRootAgesS_eq (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < height t) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) (hc : (rho < 1 ∨ 0 < mu) ∨ 2 ≤ extantNum d) :
    logFBDRootAgesS lam mu psi rho t = logFBDRootAges lam mu psi rho t := by
  rw [logFBDRootAgesS, logTreePsiAt_root hl hmu hpsi hrho hrho1 hn ht hd0 hdR hinj hm hc]
  rfl

/-- **The stable log-density with the origin integrated out is that of `Exec/FBD`.** -/
theorem logFBDAgesS_eq (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    logFBDAgesS lam mu psi rho t = logFBDAges lam mu psi rho t := by
  rw [logFBDAgesS, logTreePsiAt_ages hl hmu hpsi hrho hrho1 ht hd0 hinj hm]
  rfl

end HTree

end PhyloLean
