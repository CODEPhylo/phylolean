import PhyloLean.Substitution.RateMatrix
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Stationary distributions and reversibility

A distribution `π` on the states is stationary for the rate matrix `Q` when `π Q = 0`; then the
chain started from `π` stays distributed as `π`: `π P t = π` for every `t`. It is reversible when it
satisfies detailed balance, `π i Q i j = π j Q j i`; then the flow from `i` to `j` over any time
balances the flow back: `π i P t i j = π j P t j i`. Both are characterised by the transition
matrices.

| Theorem | Statement |
|---|---|
| `mul_exp_eq_exp_mul` | `D * A = B * D → D * exp A = exp B * D` |
| `vecMul_transition_iff` | **`π Q = 0` iff `π P t = π` for every `t`** |
| `detailedBalance_transition_iff` | **`π i Q i j = π j Q j i` for all `i, j` iff `π i P t i j = π j P t j i` for all `t, i, j`** |
-/

open Matrix NormedSpace Finset
open scoped Matrix Nat

namespace PhyloLean

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- If `D * A = B * D` then `D * exp A = exp B * D`, term by term in the series. -/
theorem mul_exp_eq_exp_mul {A B D : Matrix S S ℝ} (h : D * A = B * D) :
    D * exp A = exp B * D := by
  have hpow : ∀ n : ℕ, D * A ^ n = B ^ n * D := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]
  rw [exp_eq_tsum_matrix, exp_eq_tsum_matrix, ← (summable_expSeries A).tsum_mul_left D,
    ← (summable_expSeries B).tsum_mul_right D]
  refine tsum_congr fun n => ?_
  rw [mul_smul_comm, smul_mul_assoc, hpow]

/-- If `B * A = 0` then `B * exp A = B`. -/
theorem mul_exp_of_mul_eq_zero {A B : Matrix S S ℝ} (h : B * A = 0) : B * exp A = B := by
  rw [mul_exp_eq_exp_mul (B := 0) (by rw [h, zero_mul]), NormedSpace.exp_zero, one_mul]

/-! ### Stationary distributions -/

/-- A function that is constant has derivative `0`. -/
theorem eq_zero_of_hasDerivAt_of_const {f : ℝ → ℝ} {d c t : ℝ} (hf : HasDerivAt f d t)
    (h : ∀ s, f s = c) : d = 0 := by
  have e : f = fun _ => c := funext h
  subst e
  exact hf.unique (hasDerivAt_const t c)

/-- **`π` is stationary for `Q` iff it is invariant under every transition matrix.** -/
theorem vecMul_transition_iff (Q : Matrix S S ℝ) (π : S → ℝ) :
    π ᵥ* Q = 0 ↔ ∀ t, π ᵥ* transition Q t = π := by
  constructor
  · intro hπ t
    -- the matrix whose rows are all `π`
    set M : Matrix S S ℝ := Matrix.of fun _ j => π j with hM
    have hMQ : M * (t • Q) = 0 := by
      ext i j
      have := congrFun hπ j
      simp only [vecMul, dotProduct, Pi.zero_apply] at this
      simp [hM, Matrix.mul_apply, Matrix.smul_apply, ← Finset.mul_sum, mul_left_comm _ t,
        this]
    have e := mul_exp_of_mul_eq_zero hMQ
    funext j
    have := congrFun (congrFun e j) j
    simpa [hM, Matrix.mul_apply, vecMul, dotProduct, transition] using this
  · intro h
    funext j
    have hd : HasDerivAt (fun s => ∑ k, π k * transition Q s k j)
        (∑ k, π k * (transition Q 0 * Q) k j) 0 :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_transition_apply Q 0 k j).const_mul (π k)
    rw [transition_zero, one_mul] at hd
    exact eq_zero_of_hasDerivAt_of_const hd fun s => congrFun (h s) j

/-! ### Reversibility -/

/-- **Detailed balance for `Q` iff detailed balance for every transition matrix.** -/
theorem detailedBalance_transition_iff (Q : Matrix S S ℝ) (π : S → ℝ) :
    (∀ i j, π i * Q i j = π j * Q j i) ↔
      ∀ t i j, π i * transition Q t i j = π j * transition Q t j i := by
  constructor
  · intro hπ t i j
    have hDQ : diagonal π * (t • Q) = (t • Q)ᵀ * diagonal π := by
      ext a b
      rw [mul_smul_comm, transpose_smul, smul_mul_assoc, Matrix.smul_apply, Matrix.smul_apply,
        diagonal_mul, mul_diagonal, transpose_apply, hπ a b, mul_comm (π b)]
    have e := congrFun (congrFun (mul_exp_eq_exp_mul hDQ) i) j
    rw [diagonal_mul, mul_diagonal, Matrix.exp_transpose, transpose_apply] at e
    unfold transition
    rw [e, mul_comm]
  · intro h i j
    have hd : HasDerivAt (fun s => π i * transition Q s i j - π j * transition Q s j i)
        (π i * (transition Q 0 * Q) i j - π j * (transition Q 0 * Q) j i) 0 :=
      ((hasDerivAt_transition_apply Q 0 i j).const_mul (π i)).sub
        ((hasDerivAt_transition_apply Q 0 j i).const_mul (π j))
    rw [transition_zero, one_mul] at hd
    exact sub_eq_zero.1 (eq_zero_of_hasDerivAt_of_const hd fun s => by rw [h s i j, sub_self])

end PhyloLean
