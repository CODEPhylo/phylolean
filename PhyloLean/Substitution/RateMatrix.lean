import PhyloLean.Cites
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Rate matrices and their transition matrices

A continuous-time Markov chain on a finite set `S` of states (nucleotides, amino acids, codons) is
given by its rate matrix `Q`: off the diagonal `Q i j ≥ 0` is the rate of jumping from `i` to `j`,
and each row sums to `0`. Its transition matrices are `P t = exp(tQ)`: `P t i j` is the probability
of being in `j` after a time `t` from `i`.

| Object | Meaning |
|---|---|
| `IsRateMatrix Q` | `Q i j ≥ 0` for `i ≠ j`, and `∑_j Q i j = 0` for each `i` |
| `transition Q t` | `P t = exp(tQ)` |

| Theorem | Statement |
|---|---|
| `transition_zero`, `transition_add` | `P 0 = 1` and `P (s + t) = P s * P t` |
| `exp_mul_of_mul_eq_zero` | `A * B = 0 → exp A * B = B` |
| `IsRateMatrix.sum_transition` | each row of `P t` sums to `1` |
| `IsRateMatrix.transition_nonneg` | the entries of `P t` are nonnegative for `t ≥ 0` |
| `IsRateMatrix.transition_mem_rowStochastic` | **`P t` is a stochastic matrix for `t ≥ 0`** |
| `hasDerivAt_transition`, `hasDerivAt_transition'` | the Kolmogorov equations `P' t = P t * Q = Q * P t` |
| `isRateMatrix_iff` | **`Q` is a rate matrix iff `P t` is stochastic for every `t ≥ 0`** |
-/

open Matrix NormedSpace Finset
open scoped Matrix Nat

namespace PhyloLean

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A rate matrix: nonnegative off the diagonal, with rows summing to `0`. -/
structure IsRateMatrix (Q : Matrix S S ℝ) : Prop where
  nonneg : ∀ i j, i ≠ j → 0 ≤ Q i j
  sum_eq_zero : ∀ i, ∑ j, Q i j = 0

/-- The transition matrix `P t = exp(tQ)` of the rate matrix `Q` over a time `t`. -/
noncomputable def transition (Q : Matrix S S ℝ) (t : ℝ) : Matrix S S ℝ := exp (t • Q)

@[simp] theorem transition_zero (Q : Matrix S S ℝ) : transition Q 0 = 1 := by
  simp [transition]

/-- **The semigroup law**: `P (s + t) = P s * P t`. -/
theorem transition_add (Q : Matrix S S ℝ) (s t : ℝ) :
    transition Q (s + t) = transition Q s * transition Q t := by
  unfold transition
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left s).smul_right t)

theorem transition_comm (Q : Matrix S S ℝ) (s t : ℝ) :
    transition Q s * transition Q t = transition Q t * transition Q s := by
  rw [← transition_add, ← transition_add, add_comm]

/-! ### The rows sum to one -/

/-- The exponential series of a matrix converges (in the topology of the entries). -/
theorem summable_expSeries (A : Matrix S S ℝ) :
    Summable fun n : ℕ => (n !⁻¹ : ℝ) • A ^ n := by
  open scoped Norms.Operator in exact NormedSpace.expSeries_summable' (𝕂 := ℝ) A

theorem exp_eq_tsum_matrix (A : Matrix S S ℝ) : exp A = ∑' n : ℕ, (n !⁻¹ : ℝ) • A ^ n :=
  congrFun (NormedSpace.exp_eq_tsum ℝ) A

/-- If `A * B = 0` then `exp A * B = B`: every term of the series but the first vanishes. -/
theorem exp_mul_of_mul_eq_zero {A B : Matrix S S ℝ} (h : A * B = 0) : exp A * B = B := by
  have hs := summable_expSeries A
  rw [exp_eq_tsum_matrix, ← hs.tsum_mul_right B, tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [smul_mul_assoc, pow_succ, mul_assoc, h, mul_zero, smul_zero]

/-- The all-ones matrix. -/
def onesMatrix : Matrix S S ℝ := Matrix.of fun _ _ => 1

omit [DecidableEq S] in
theorem IsRateMatrix.mul_ones {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) : Q * onesMatrix = 0 := by
  ext i j
  simp [Matrix.mul_apply, onesMatrix, hQ.sum_eq_zero i]

/-- **Each row of `P t` sums to `1`.** -/
theorem IsRateMatrix.sum_transition {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) (t : ℝ) (i : S) :
    ∑ j, transition Q t i j = 1 := by
  have h : (t • Q) * onesMatrix = 0 := by rw [smul_mul_assoc, hQ.mul_ones, smul_zero]
  have e := congrFun (congrFun (exp_mul_of_mul_eq_zero h) i) i
  simpa [Matrix.mul_apply, onesMatrix, transition] using e

/-! ### The entries are nonnegative -/

/-- A matrix with nonnegative entries. -/
def EntrywiseNonneg (A : Matrix S S ℝ) : Prop := ∀ i j, 0 ≤ A i j

omit [DecidableEq S] in
theorem EntrywiseNonneg.mul {A B : Matrix S S ℝ} (hA : EntrywiseNonneg A)
    (hB : EntrywiseNonneg B) : EntrywiseNonneg (A * B) := fun i j =>
  Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

theorem EntrywiseNonneg.pow {A : Matrix S S ℝ} (hA : EntrywiseNonneg A) :
    ∀ n : ℕ, EntrywiseNonneg (A ^ n)
  | 0 => fun i j => by
    rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | n + 1 => by rw [pow_succ]; exact (hA.pow n).mul hA

/-- The exponential of a matrix with nonnegative entries has nonnegative entries. -/
theorem EntrywiseNonneg.exp {A : Matrix S S ℝ} (hA : EntrywiseNonneg A) :
    EntrywiseNonneg (exp A) := by
  intro i j
  have h1 : HasSum (fun n : ℕ => (((n !⁻¹ : ℝ) • A ^ n : Matrix S S ℝ) : S → S → ℝ))
      ((∑' n : ℕ, (n !⁻¹ : ℝ) • A ^ n : Matrix S S ℝ) : S → S → ℝ) :=
    (summable_expSeries A).hasSum
  rw [exp_eq_tsum_matrix]
  refine hasSum_le (fun n => ?_) hasSum_zero (Pi.hasSum.1 (Pi.hasSum.1 h1 i) j)
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (hA.pow n i j)

/-- The exponential of a multiple of the identity. -/
theorem exp_smul_one (a : ℝ) : exp (a • (1 : Matrix S S ℝ)) = Real.exp a • 1 := by
  have h : exp (algebraMap ℝ (Matrix S S ℝ) a) = algebraMap ℝ (Matrix S S ℝ) (exp a) := by
    open scoped Norms.Operator in exact (algebraMap_exp_comm a).symm
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, h, Real.exp_eq_exp_ℝ]

/-- **The entries of `P t` are nonnegative** for `t ≥ 0`. Write `Q = R - c • 1` with `R ≥ 0`
entrywise: then `P t = exp(tR) e^{-ct}`. -/
theorem IsRateMatrix.transition_nonneg {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {t : ℝ}
    (ht : 0 ≤ t) : EntrywiseNonneg (transition Q t) := by
  -- a bound for the diagonal
  set c : ℝ := ∑ i, |Q i i| with hc
  have hci : ∀ i, -Q i i ≤ c := fun i =>
    (neg_le_abs _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (Q j j)) (Finset.mem_univ i))
  set R : Matrix S S ℝ := Q + c • 1 with hR
  have hRnn : EntrywiseNonneg (t • R) := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul]
    refine mul_nonneg ht ?_
    rw [hR, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left_iff.2 (fun h => absurd rfl h), mul_one]; linarith [hci i]
    · rw [ite_eq_right_iff.2 (fun h => absurd h hij), mul_zero, add_zero]; exact hQ.nonneg i j hij
  have e : t • Q = t • R + (-(t * c)) • (1 : Matrix S S ℝ) := by
    rw [hR, smul_add, smul_smul, neg_smul, add_neg_cancel_right]
  unfold transition
  rw [e, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), exp_smul_one]
  refine hRnn.exp.mul fun i j => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> positivity

/-- **`P t` is a stochastic matrix** for `t ≥ 0`. -/
theorem IsRateMatrix.transition_mem_rowStochastic {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q)
    {t : ℝ} (ht : 0 ≤ t) : transition Q t ∈ rowStochastic ℝ S :=
  mem_rowStochastic_iff_sum.2 ⟨hQ.transition_nonneg ht, hQ.sum_transition t⟩

/-! ### The Kolmogorov equations -/

/-- **The backward Kolmogorov equation**, in the form `P' t = P t * Q`. -/
theorem hasDerivAt_transition (Q : Matrix S S ℝ) (t : ℝ) :
    HasDerivAt (transition Q) (transition Q t * Q) t := by
  open scoped Norms.Operator in
  exact hasDerivAt_exp_smul_const Q t

/-- **The forward Kolmogorov equation**, in the form `P' t = Q * P t`. -/
theorem hasDerivAt_transition' (Q : Matrix S S ℝ) (t : ℝ) :
    HasDerivAt (transition Q) (Q * transition Q t) t := by
  open scoped Norms.Operator in
  exact hasDerivAt_exp_smul_const' Q t

/-- The entries of `P t` satisfy the Kolmogorov equation. -/
theorem hasDerivAt_transition_apply (Q : Matrix S S ℝ) (t : ℝ) (i j : S) :
    HasDerivAt (fun s => transition Q s i j) ((transition Q t * Q) i j) t :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_transition Q t) i) j

/-! ### The converse -/

open Filter Topology in
/-- A function with derivative `d` at `0` that is at least its value at `0` just after `0` has
`d ≥ 0`. -/
theorem nonneg_of_hasDerivAt_zero {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 ≤ f t) : 0 ≤ d := by
  have ht := hf.tendsto_slope.mono_left
    (nhdsWithin_mono _ fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => (Set.mem_Ioi.1 ht).ne')
  refine ge_of_tendsto ht ?_
  filter_upwards [h, self_mem_nhdsWithin] with t h1 (h2 : 0 < t)
  rw [slope_def_field]
  exact div_nonneg (by linarith) (by linarith)

open Filter Topology in
theorem eq_zero_of_hasDerivAt_zero {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = f 0) : d = 0 := by
  have h1 := nonneg_of_hasDerivAt_zero hf (h.mono fun t ht => ht.ge)
  have h2 := nonneg_of_hasDerivAt_zero hf.neg (h.mono fun t ht => by simp [ht])
  linarith

open Filter Topology in
/-- **A matrix whose exponentials are stochastic just after `0` is a rate matrix**: `Q` is the
derivative of `P` at `0`. -/
theorem isRateMatrix_of_transition {Q : Matrix S S ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), transition Q t ∈ rowStochastic ℝ S) : IsRateMatrix Q where
  nonneg i j hij := by
    have hd := hasDerivAt_transition_apply Q 0 i j
    rw [transition_zero, one_mul] at hd
    refine nonneg_of_hasDerivAt_zero hd ?_
    filter_upwards [h] with t ht
    rw [transition_zero, one_apply_ne hij]
    exact nonneg_of_mem_rowStochastic ht
  sum_eq_zero i := by
    have hd : HasDerivAt (fun s => ∑ j, transition Q s i j) (∑ j, (transition Q 0 * Q) i j) 0 :=
      HasDerivAt.fun_sum fun j _ => hasDerivAt_transition_apply Q 0 i j
    rw [transition_zero, one_mul] at hd
    refine eq_zero_of_hasDerivAt_zero hd ?_
    filter_upwards [h] with t ht
    rw [sum_row_of_mem_rowStochastic ht, transition_zero]
    simp [Matrix.one_apply]

/-- **The rate matrices are the matrices whose exponentials are stochastic.** -/
@[cites norris1997
  "a rate matrix generates a stochastic semigroup `exp(tQ)`, and every such semigroup arises so"
  "finite state spaces"
  with PhyloLean.IsRateMatrix.transition_mem_rowStochastic]
theorem isRateMatrix_iff (Q : Matrix S S ℝ) :
    IsRateMatrix Q ↔ ∀ t, 0 ≤ t → transition Q t ∈ rowStochastic ℝ S :=
  ⟨fun hQ _ ht => hQ.transition_mem_rowStochastic ht, fun h =>
    isRateMatrix_of_transition (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
      h t (le_of_lt ht))⟩

end PhyloLean
