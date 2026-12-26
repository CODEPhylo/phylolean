import PhyloLean.Cites
import PhyloLean.Substitution.GTR

/-!
# The transition probabilities of TN93, HKY85 and K80

The Tamura–Nei rate matrix is a combination of the identity and three matrices whose products with
one another are zero and whose squares are themselves: the matrix `Π` whose rows are all `π`, and
for the purines and for the pyrimidines the matrix that takes a state of the group to itself minus
the frequencies within the group. The exponential of such a combination is the same combination of
the exponentials of the coefficients, so the transition probabilities have a closed form, with the
three rates `1`, `π_Y + κ_R π_R` and `π_R + κ_Y π_Y`. HKY85 is the case of one `κ`, K80 that of
uniform frequencies besides.

| Object | Meaning |
|---|---|
| `tnR π`, `tnY π` | `π_R` (`π_Y`) times the identity of the purines (pyrimidines) minus their frequencies |
| `tn93Prob κR κY π t a b` | the closed form of the transition probability |
| `hkyBeta κ π` | the mean rate of `hky κ π`: `2 κ (π_A π_G + π_C π_T) + 2 π_R π_Y` |

| Theorem | Statement |
|---|---|
| `exp_sum_smul_of_orthogonal` | `Pᵢ Pⱼ = [i = j] Pᵢ → exp(∑ cᵢ Pᵢ) = 1 + ∑ (e^{cᵢ} - 1) Pᵢ` |
| `tn93_eq_proj` | `tn93 κR κY π = Π - (∑ π) 1 - (κR - 1) tnR π - (κY - 1) tnY π` |
| `transition_tn93` | **`transition (tn93 κR κY π) t a b = tn93Prob κR κY π t a b`** |
| `transition_smul` | `transition (c • Q) t = transition Q (c * t)` |
| `meanRate_hky` | `meanRate π (hky κ π) = hkyBeta κ π` |
| `transition_normalize_hky` | **the transition probabilities of HKY scaled to mean rate `1`** |
-/

open Matrix NormedSpace Finset
open scoped Matrix Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

section Orthogonal

variable {S : Type*} [Fintype S] [DecidableEq S] {ι : Type*} [DecidableEq ι]

/-- **The exponential of a combination of matrices whose products with one another are zero and
whose squares are themselves**: `exp(∑ cᵢ Pᵢ) = 1 + ∑ (e^{cᵢ} - 1) Pᵢ`. -/
theorem exp_sum_smul_of_orthogonal (s : Finset ι) (P : ι → Matrix S S ℝ) (c : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) :
    exp (∑ i ∈ s, c i • P i) = 1 + ∑ i ∈ s, (Real.exp (c i) - 1) • P i := by
  have hpow : ∀ n : ℕ, (∑ i ∈ s, c i • P i) ^ (n + 1) = ∑ i ∈ s, c i ^ (n + 1) • P i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single_of_mem i hi]
      · rw [smul_mul_smul_comm, h i hi i hi]; simp [pow_succ]
      · intro j hj hji
        rw [smul_mul_smul_comm, h i hi j hj]; simp [Ne.symm hji]
  have hr : ∀ x : ℝ, HasSum (fun n : ℕ => ((n + 1)! : ℝ)⁻¹ * x ^ (n + 1)) (Real.exp x - 1) := by
    intro x
    have h := NormedSpace.expSeries_div_hasSum_exp x
    rw [← Real.exp_eq_exp_ℝ] at h
    have h1 := (hasSum_nat_add_iff' 1).2 h
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] at h1
    simpa only [div_eq_inv_mul] using h1
  have hs := summable_expSeries (∑ i ∈ s, c i • P i)
  rw [exp_eq_tsum_matrix, hs.tsum_eq_zero_add]
  have e : ∑' n : ℕ, ((n + 1)! : ℝ)⁻¹ • (∑ i ∈ s, c i • P i) ^ (n + 1)
      = ∑ i ∈ s, (Real.exp (c i) - 1) • P i := by
    simp_rw [hpow, Finset.smul_sum, smul_smul]
    exact (hasSum_sum fun i _ => (hr (c i)).smul_const (P i)).tsum_eq
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  rw [e]

/-- A scaled rate matrix runs on a scaled clock. -/
theorem transition_smul (c : ℝ) (Q : Matrix S S ℝ) (t : ℝ) :
    transition (c • Q) t = transition Q (c * t) := by
  rw [transition, transition, smul_smul, mul_comm]

end Orthogonal

/-! ### The matrices of the two groups -/

/-- `π_R` times the identity of the purines `{A, G} = {0, 2}` minus their frequencies. -/
def tnR (π : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![π 2, 0, -π 2, 0; 0, 0, 0, 0; -π 0, 0, π 0, 0; 0, 0, 0, 0]

/-- `π_Y` times the identity of the pyrimidines `{C, T} = {1, 3}` minus their frequencies. -/
def tnY (π : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, π 3, 0, -π 3; 0, 0, 0, 0; 0, -π 1, 0, π 1]

theorem tnR_mul_self (π : Fin 4 → ℝ) : tnR π * tnR π = (π 0 + π 2) • tnR π := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tnR, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem tnY_mul_self (π : Fin 4 → ℝ) : tnY π * tnY π = (π 1 + π 3) • tnY π := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tnY, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem tnR_mul_tnY (π : Fin 4 → ℝ) : tnR π * tnY π = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tnR, tnY, Matrix.mul_apply, Fin.sum_univ_four]

theorem tnY_mul_tnR (π : Fin 4 → ℝ) : tnY π * tnR π = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tnR, tnY, Matrix.mul_apply, Fin.sum_univ_four]

theorem freqMatrix_mul_tnR (π : Fin 4 → ℝ) : freqMatrix π * tnR π = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tnR, freqMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem tnR_mul_freqMatrix (π : Fin 4 → ℝ) : tnR π * freqMatrix π = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tnR, freqMatrix, Matrix.mul_apply, Fin.sum_univ_four]

theorem freqMatrix_mul_tnY (π : Fin 4 → ℝ) : freqMatrix π * tnY π = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tnY, freqMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem tnY_mul_freqMatrix (π : Fin 4 → ℝ) : tnY π * freqMatrix π = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tnY, freqMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- **The Tamura–Nei matrix as a combination of `Π`, the identity and the matrices of the two
groups.** -/
theorem tn93_eq_proj (κR κY : ℝ) (π : Fin 4 → ℝ) :
    tn93 κR κY π
      = freqMatrix π - (∑ j, π j) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - (κR - 1) • tnR π
        - (κY - 1) • tnY π := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tn93, gtr, ofRates_apply, tn93Exch, IsTransitionPair, freqMatrix, tnR, tnY,
      Finset.sum_erase_eq_sub, Fin.sum_univ_four] <;> ring

/-! ### The transition probabilities -/

/-- **The transition probabilities of TN93**, `g` the frequency of the group of `b` and `κ` its
exchangeability: within a group
`π_b + π_b (1/g - 1) e^{-t} + ([a = b] - π_b / g) e^{-t (1 + (κ - 1) g)}`, between the groups
`π_b (1 - e^{-t})`. -/
noncomputable def tn93Prob (κR κY : ℝ) (π : Fin 4 → ℝ) (t : ℝ) (a b : Fin 4) : ℝ :=
  if a.val % 2 = b.val % 2 then
    (if b.val % 2 = 0 then
      π b + π b * (1 / (π 0 + π 2) - 1) * Real.exp (-t)
        + ((if a = b then 1 else 0) - π b / (π 0 + π 2))
          * Real.exp (-(t * (1 + (κR - 1) * (π 0 + π 2))))
    else
      π b + π b * (1 / (π 1 + π 3) - 1) * Real.exp (-t)
        + ((if a = b then 1 else 0) - π b / (π 1 + π 3))
          * Real.exp (-(t * (1 + (κY - 1) * (π 1 + π 3)))))
  else π b * (1 - Real.exp (-t))

/-- **The transition matrices of TN93**, for frequencies that sum to `1` with purines and
pyrimidines both present. -/
@[cites tamura1993
  "transition probabilities of the Tamura–Nei model"
  with PhyloLean.tn93]
theorem transition_tn93 (κR κY : ℝ) {π : Fin 4 → ℝ} (hsum : ∑ j, π j = 1)
    (hR : π 0 + π 2 ≠ 0) (hY : π 1 + π 3 ≠ 0) (t : ℝ) (a b : Fin 4) :
    transition (tn93 κR κY π) t a b = tn93Prob κR κY π t a b := by
  set P : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
    ![freqMatrix π, (π 0 + π 2)⁻¹ • tnR π, (π 1 + π 3)⁻¹ • tnY π] with hPdef
  set c : Fin 3 → ℝ :=
    ![t, -(t * ((κR - 1) * (π 0 + π 2))), -(t * ((κY - 1) * (π 1 + π 3)))] with hcdef
  have horth : ∀ i ∈ (univ : Finset (Fin 3)), ∀ j ∈ (univ : Finset (Fin 3)),
      P i * P j = if i = j then P i else 0 := by
    intro i _ j _
    fin_cases i <;> fin_cases j <;>
      simp [hPdef, freqMatrix_mul_self hsum, freqMatrix_mul_tnR, tnR_mul_freqMatrix,
        freqMatrix_mul_tnY, tnY_mul_freqMatrix, tnR_mul_tnY, tnY_mul_tnR, tnR_mul_self,
        tnY_mul_self, smul_smul, hR, hY]
  have e : t • tn93 κR κY π
      = (-t) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + ∑ i, c i • P i := by
    rw [tn93_eq_proj, hsum, Fin.sum_univ_three]
    simp only [hPdef, hcdef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, smul_smul]
    have h1 : -(t * ((κR - 1) * (π 0 + π 2))) * (π 0 + π 2)⁻¹ = -(t * (κR - 1)) := by
      field_simp
    have h2 : -(t * ((κY - 1) * (π 1 + π 3))) * (π 1 + π 3)⁻¹ = -(t * (κY - 1)) := by
      field_simp
    rw [h1, h2]
    simp only [smul_sub, one_smul, neg_smul, smul_smul]
    abel
  have hT : transition (tn93 κR κY π) t
      = Real.exp (-t) • (1 + ∑ i, (Real.exp (c i) - 1) • P i) := by
    unfold transition
    rw [e, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
      exp_sum_smul_of_orthogonal _ _ _ horth, exp_smul_one, smul_mul_assoc, one_mul]
  have hF : Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have hE : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
  have hexpR : Real.exp (-(t * (1 + (κR - 1) * (π 0 + π 2))))
      = Real.exp (-t) * Real.exp (-(t * ((κR - 1) * (π 0 + π 2)))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexpY : Real.exp (-(t * (1 + (κY - 1) * (π 1 + π 3))))
      = Real.exp (-t) * Real.exp (-(t * ((κY - 1) * (π 1 + π 3)))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hT, Fin.sum_univ_three]
  simp only [hPdef, hcdef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, tn93Prob, hexpR, hexpY, hF, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]
  generalize Real.exp (-t) = E at hE ⊢
  generalize Real.exp (-(t * ((κR - 1) * (π 0 + π 2)))) = A
  generalize Real.exp (-(t * ((κY - 1) * (π 1 + π 3)))) = B
  fin_cases a <;> fin_cases b <;>
    simp [freqMatrix, tnR, tnY] <;> field_simp <;> ring

/-! ### HKY scaled to mean rate `1` -/

/-- The mean rate of `hky κ π`: `2 κ (π_A π_G + π_C π_T) + 2 π_R π_Y`. -/
def hkyBeta (κ : ℝ) (π : Fin 4 → ℝ) : ℝ :=
  2 * κ * (π 0 * π 2 + π 1 * π 3) + 2 * (π 0 + π 2) * (π 1 + π 3)

theorem meanRate_hky (κ : ℝ) (π : Fin 4 → ℝ) : meanRate π (hky κ π) = hkyBeta κ π := by
  simp [meanRate, hky, tn93, gtr, ofRates_apply, tn93Exch, IsTransitionPair,
    Finset.sum_erase_eq_sub, Fin.sum_univ_four, hkyBeta]
  ring

/-- **The transition probabilities of HKY scaled to mean rate `1`**: those of TN93 with both
exchangeabilities `κ`, on the clock `t / β`. -/
@[cites hasegawa1985
  "transition probabilities of the HKY model"
  with PhyloLean.hky]
theorem transition_normalize_hky (κ : ℝ) {π : Fin 4 → ℝ} (hsum : ∑ j, π j = 1)
    (hR : π 0 + π 2 ≠ 0) (hY : π 1 + π 3 ≠ 0) (t : ℝ) (a b : Fin 4) :
    transition (normalize π (hky κ π)) t a b = tn93Prob κ κ π ((hkyBeta κ π)⁻¹ * t) a b := by
  rw [normalize, transition_smul, meanRate_hky, hky, transition_tn93 κ κ hsum hR hY]

end PhyloLean
