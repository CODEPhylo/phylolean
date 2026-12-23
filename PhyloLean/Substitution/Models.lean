import PhyloLean.Cites
import PhyloLean.Substitution.Stationary

/-!
# Substitution models with closed-form transition matrices

The equal-input model (F81) with rate `μ` and equilibrium frequencies `π` jumps from any state to
the state `j` at rate `μ π j`: its rate matrix is `μ (Π - 1)`, `Π` the matrix whose rows are all
`π`. Since `Π` is idempotent its transition matrices have the closed form
`P t i j = e^{-μt} [i = j] + (1 - e^{-μt}) π j`. The Jukes–Cantor model is the case of uniform
frequencies, and on two states every rate matrix is of this form.

| Object | Meaning |
|---|---|
| `freqMatrix π` | the matrix `Π` whose rows are all `π` |
| `f81 μ π` | the equal-input rate matrix `μ (Π - 1)` |
| `jukesCantor μ` | `f81 μ` with uniform frequencies |
| `twoState a b` | the rate matrix `[[-a, a], [b, -b]]` on two states |

| Theorem | Statement |
|---|---|
| `exp_smul_of_idempotent` | `P * P = P → exp(c P) = 1 + (e^c - 1) P` |
| `isRateMatrix_f81`, `f81_stationary`, `f81_detailedBalance` | `f81 μ π` is a rate matrix, with `π` stationary and reversible |
| `transition_f81` | **`P t i j = e^{-μt} [i = j] + (1 - e^{-μt}) π j`** |
| `transition_jukesCantor` | `P t i j = e^{-μt} [i = j] + (1 - e^{-μt}) / n` on `n` states |
| `transition_twoState` | `P t i j = e^{-(a+b)t} [i = j] + (1 - e^{-(a+b)t}) π j` with `π = (b, a) / (a + b)` |
-/

open Matrix NormedSpace Finset
open scoped Matrix Nat

namespace PhyloLean

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **The exponential of a multiple of an idempotent matrix**: `exp(c P) = 1 + (e^c - 1) P`. -/
theorem exp_smul_of_idempotent {P : Matrix S S ℝ} (hP : P * P = P) (c : ℝ) :
    exp (c • P) = 1 + (Real.exp c - 1) • P := by
  have hpow : ∀ n : ℕ, (c • P) ^ (n + 1) = c ^ (n + 1) • P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, smul_mul_smul_comm, hP, ← pow_succ]
  -- the real series of `e^c - 1`
  have hr : HasSum (fun n : ℕ => ((n + 1)! : ℝ)⁻¹ * c ^ (n + 1)) (Real.exp c - 1) := by
    have h := NormedSpace.expSeries_div_hasSum_exp c
    rw [← Real.exp_eq_exp_ℝ] at h
    have h1 := (hasSum_nat_add_iff' 1).2 h
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] at h1
    simpa only [div_eq_inv_mul] using h1
  have hs := summable_expSeries (c • P)
  rw [exp_eq_tsum_matrix, hs.tsum_eq_zero_add]
  have e : ∑' n : ℕ, ((n + 1)! : ℝ)⁻¹ • (c • P) ^ (n + 1) = (Real.exp c - 1) • P := by
    simp_rw [hpow, smul_smul]
    exact (hr.smul_const P).tsum_eq
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  rw [e]

/-! ### The equal-input model -/

/-- The matrix whose rows are all `π`. -/
def freqMatrix (π : S → ℝ) : Matrix S S ℝ := Matrix.of fun _ j => π j

omit [DecidableEq S] in
theorem freqMatrix_mul_self {π : S → ℝ} (hsum : ∑ j, π j = 1) :
    freqMatrix π * freqMatrix π = freqMatrix π := by
  ext i j
  simp [freqMatrix, Matrix.mul_apply, ← Finset.sum_mul, hsum]

/-- The equal-input (F81) rate matrix `μ (Π - 1)`: from any state to `j ≠ i` at rate `μ π j`. -/
def f81 (μ : ℝ) (π : S → ℝ) : Matrix S S ℝ := μ • (freqMatrix π - 1)

omit [Fintype S] in
theorem f81_apply (μ : ℝ) (π : S → ℝ) (i j : S) :
    f81 μ π i j = μ * (π j - if i = j then 1 else 0) := by
  simp [f81, freqMatrix, Matrix.one_apply]

theorem isRateMatrix_f81 {μ : ℝ} {π : S → ℝ} (hμ : 0 ≤ μ) (hπ : ∀ j, 0 ≤ π j)
    (hsum : ∑ j, π j = 1) : IsRateMatrix (f81 μ π) where
  nonneg i j hij := by
    rw [f81_apply, ite_eq_right_iff.2 (fun h => absurd h hij), sub_zero]
    exact mul_nonneg hμ (hπ j)
  sum_eq_zero i := by
    simp only [f81_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self, mul_zero]

/-- **`π` is stationary for the equal-input model.** -/
theorem f81_stationary (μ : ℝ) {π : S → ℝ} (hsum : ∑ j, π j = 1) : π ᵥ* f81 μ π = 0 := by
  funext j
  simp only [vecMul, dotProduct, f81_apply, Pi.zero_apply]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

omit [Fintype S] in
/-- **The equal-input model is reversible.** -/
theorem f81_detailedBalance (μ : ℝ) (π : S → ℝ) (i j : S) :
    π i * f81 μ π i j = π j * f81 μ π j i := by
  rw [f81_apply, f81_apply]
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false]; ring

/-- **The transition matrices of the equal-input model**:
`P t i j = e^{-μt} [i = j] + (1 - e^{-μt}) π j`. -/
@[cites felsenstein1981
  "equal-input model (F81) and its transition probabilities"
  with PhyloLean.f81]
theorem transition_f81 (μ : ℝ) {π : S → ℝ} (hsum : ∑ j, π j = 1) (t : ℝ) (i j : S) :
    transition (f81 μ π) t i j
      = Real.exp (-(μ * t)) * (if i = j then 1 else 0) + (1 - Real.exp (-(μ * t))) * π j := by
  have e : t • f81 μ π = (μ * t) • freqMatrix π + (-(μ * t)) • (1 : Matrix S S ℝ) := by
    rw [f81, smul_smul, smul_sub, neg_smul, sub_eq_add_neg, mul_comm t]
  have hP : transition (f81 μ π) t
      = Real.exp (-(μ * t)) • (1 : Matrix S S ℝ)
        + (1 - Real.exp (-(μ * t))) • freqMatrix π := by
    unfold transition
    rw [e, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
      exp_smul_of_idempotent (freqMatrix_mul_self hsum), exp_smul_one, mul_smul_comm, mul_one,
      smul_add, smul_smul, mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hP]
  simp [freqMatrix, Matrix.one_apply]

/-! ### Jukes–Cantor and two states -/

/-- The Jukes–Cantor rate matrix: the equal-input model with uniform frequencies. -/
noncomputable def jukesCantor (μ : ℝ) : Matrix S S ℝ := f81 μ fun _ => (Fintype.card S : ℝ)⁻¹

/-- **The Jukes–Cantor transition matrices**: `P t i j = e^{-μt} [i = j] + (1 - e^{-μt}) / n` on
`n` states. -/
@[cites jukes1969
  "Jukes–Cantor model and its transition probabilities"
  "on any number of states"
  with PhyloLean.jukesCantor]
theorem transition_jukesCantor [Nonempty S] (μ t : ℝ) (i j : S) :
    transition (jukesCantor μ) t i j
      = Real.exp (-(μ * t)) * (if i = j then 1 else 0)
        + (1 - Real.exp (-(μ * t))) / Fintype.card S := by
  have hsum : ∑ _j : S, (Fintype.card S : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  rw [jukesCantor, transition_f81 μ hsum, div_eq_mul_inv]

theorem isRateMatrix_jukesCantor [Nonempty S] {μ : ℝ} (hμ : 0 ≤ μ) :
    IsRateMatrix (jukesCantor μ : Matrix S S ℝ) :=
  isRateMatrix_f81 hμ (fun _ => inv_nonneg.2 (Nat.cast_nonneg _)) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)])

/-- The rate matrix on two states, `0 → 1` at rate `a` and `1 → 0` at rate `b`. -/
def twoState (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-a, a; b, -b]

theorem isRateMatrix_twoState {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsRateMatrix (twoState a b) where
  nonneg i j hij := by fin_cases i <;> fin_cases j <;> simp_all [twoState]
  sum_eq_zero i := by fin_cases i <;> simp [twoState, Fin.sum_univ_two]

/-- The two-state model is the equal-input model with rate `a + b` and frequencies
`(b, a) / (a + b)`. -/
theorem twoState_eq_f81 {a b : ℝ} (hab : a + b ≠ 0) :
    twoState a b = f81 (a + b) ![b / (a + b), a / (a + b)] := by
  ext i j
  rw [f81_apply]
  fin_cases i <;> fin_cases j <;> simp [twoState] <;> field_simp <;> ring

/-- **The two-state transition matrices**: `P t i j = e^{-(a+b)t} [i = j] + (1 - e^{-(a+b)t}) π j`
with `π = (b, a) / (a + b)`. -/
theorem transition_twoState {a b : ℝ} (hab : a + b ≠ 0) (t : ℝ) (i j : Fin 2) :
    transition (twoState a b) t i j
      = Real.exp (-((a + b) * t)) * (if i = j then 1 else 0)
        + (1 - Real.exp (-((a + b) * t))) * ![b / (a + b), a / (a + b)] j := by
  have hsum : ∑ j, ![b / (a + b), a / (a + b)] j = 1 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  rw [twoState_eq_f81 hab, transition_f81 _ hsum]

end PhyloLean
