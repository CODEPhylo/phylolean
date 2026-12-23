import PhyloLean.Cites
import PhyloLean.Substitution.Models

/-!
# The general time-reversible model and its cases

Any rate matrix is given by its rates off the diagonal, the diagonal being minus the sum of the rest
of the row (`ofRates`); with nonnegative rates it is a rate matrix, with no condition of symmetry,
so this is also the unrestricted (non-reversible) model. The general time-reversible model (GTR)
takes the rate from `i` to `j` to be `R i j * π j`, an exchangeability times the frequency of the
target. When `R` is symmetric, `π` satisfies detailed balance and so is stationary. On the four
nucleotides, ordered `A, C, G, T`, the transitions are the changes within the purines `{A, G}` and
within the pyrimidines `{C, T}`, the states of equal index mod `2`; TN93, HKY85 and K80 give them
their own exchangeabilities.

| Object | Meaning |
|---|---|
| `ofRates r` | the rate matrix with the rates `r i j` off the diagonal |
| `gtr R π` | `ofRates (R i j * π j)` |
| `IsTransitionPair i j` | `i ≠ j` and `i`, `j` are both purines or both pyrimidines |
| `tn93 κR κY π` | GTR with exchangeability `κR` between the purines, `κY` between the pyrimidines, `1` otherwise |
| `hky κ π` | `tn93 κ κ π` |
| `k80 κ` | `hky κ` with uniform frequencies |
| `meanRate π Q` | the expected number of changes per unit time at stationarity, `-∑ π i Q i i` |

| Theorem | Statement |
|---|---|
| `isRateMatrix_ofRates`, `isRateMatrix_iff_ofRates` | rates `≥ 0` give a rate matrix; every rate matrix is `ofRates` of its entries |
| `stationary_of_detailedBalance` | **detailed balance with a rate matrix makes `π` stationary** |
| `isRateMatrix_gtr`, `gtr_detailedBalance`, `gtr_stationary` | **GTR with symmetric `R ≥ 0` and `π ≥ 0` is a rate matrix, reversible and stationary for `π`** |
| `gtr_const` | GTR with every exchangeability `μ` is F81 |
| `hky_eq_tn93`, `tn93_one`, `hky_one` | the nesting of the models: HKY is TN93 with equal transition rates, and with `κ = 1` they are F81 |
| `meanRate_smul`, `meanRate_gtr` | `meanRate π (c • Q) = c * meanRate π Q`; for GTR it is `∑_{i ≠ j} π i R i j π j` |
-/

open Matrix Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### Rate matrices from their rates -/

/-- The rate matrix with the rates `r i j` off the diagonal and minus the sum of the rest of the row
on it. Only the rates off the diagonal are used. -/
def ofRates (r : S → S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j => if i = j then -∑ k ∈ univ.erase i, r i k else r i j

theorem ofRates_apply (r : S → S → ℝ) (i j : S) :
    ofRates r i j = if i = j then -∑ k ∈ univ.erase i, r i k else r i j := rfl

theorem ofRates_apply_of_ne (r : S → S → ℝ) {i j : S} (h : i ≠ j) : ofRates r i j = r i j := by
  simp [ofRates_apply, h]

theorem sum_ofRates (r : S → S → ℝ) (i : S) : ∑ j, ofRates r i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ofRates_apply, if_pos rfl,
    Finset.sum_congr rfl fun j hj => ofRates_apply_of_ne r (Finset.ne_of_mem_erase hj).symm]
  ring

/-- **Nonnegative rates give a rate matrix.** -/
theorem isRateMatrix_ofRates {r : S → S → ℝ} (hr : ∀ i j, i ≠ j → 0 ≤ r i j) :
    IsRateMatrix (ofRates r) where
  nonneg i j hij := by rw [ofRates_apply_of_ne r hij]; exact hr i j hij
  sum_eq_zero := sum_ofRates r

/-- A rate matrix is determined by its rates off the diagonal. -/
theorem IsRateMatrix.eq_ofRates {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) : Q = ofRates Q := by
  ext i j
  show Q i j = if i = j then -∑ k ∈ univ.erase i, Q i k else Q i j
  split_ifs with h
  · subst h
    have := hQ.sum_eq_zero i
    rw [← Finset.add_sum_erase _ _ (mem_univ i)] at this
    linarith
  · rfl

/-- **The rate matrices are exactly the matrices `ofRates r` with `r ≥ 0` off the diagonal**: the
unrestricted model. -/
theorem isRateMatrix_iff_ofRates (Q : Matrix S S ℝ) :
    IsRateMatrix Q ↔ ∃ r : S → S → ℝ, (∀ i j, i ≠ j → 0 ≤ r i j) ∧ Q = ofRates r :=
  ⟨fun hQ => ⟨Q, hQ.nonneg, hQ.eq_ofRates⟩, fun ⟨_, hr, e⟩ => e ▸ isRateMatrix_ofRates hr⟩

/-- **Detailed balance makes `π` stationary**: `∑_i π i Q i j = ∑_i π j Q j i = 0`. -/
@[cites kelly1979
  "detailed balance gives a stationary distribution; stationarity and reversibility read off `P \
  t`"]
theorem stationary_of_detailedBalance {Q : Matrix S S ℝ} (hQ : ∀ i, ∑ j, Q i j = 0) {π : S → ℝ}
    (hπ : ∀ i j, π i * Q i j = π j * Q j i) : π ᵥ* Q = 0 := by
  funext j
  simp only [vecMul, dotProduct, Pi.zero_apply]
  rw [Finset.sum_congr rfl fun i _ => hπ i j, ← Finset.mul_sum, hQ j, mul_zero]

/-! ### The general time-reversible model -/

/-- **The general time-reversible model**: from `i` to `j ≠ i` at rate `R i j * π j`. -/
@[cites lanave1984 tavare1986
  "general time-reversible model"]
def gtr (R : S → S → ℝ) (π : S → ℝ) : Matrix S S ℝ := ofRates fun i j => R i j * π j

theorem gtr_apply_of_ne (R : S → S → ℝ) (π : S → ℝ) {i j : S} (h : i ≠ j) :
    gtr R π i j = R i j * π j :=
  ofRates_apply_of_ne _ h

theorem isRateMatrix_gtr {R : S → S → ℝ} {π : S → ℝ} (hR : ∀ i j, i ≠ j → 0 ≤ R i j)
    (hπ : ∀ j, 0 ≤ π j) : IsRateMatrix (gtr R π) :=
  isRateMatrix_ofRates fun i j h => mul_nonneg (hR i j h) (hπ j)

/-- **GTR with symmetric exchangeabilities is reversible with respect to `π`.** -/
theorem gtr_detailedBalance {R : S → S → ℝ} (hR : ∀ i j, R i j = R j i) (π : S → ℝ) (i j : S) :
    π i * gtr R π i j = π j * gtr R π j i := by
  by_cases h : i = j
  · subst h; rfl
  · rw [gtr_apply_of_ne R π h, gtr_apply_of_ne R π (Ne.symm h), hR i j]; ring

/-- **`π` is stationary for GTR with symmetric exchangeabilities.** -/
theorem gtr_stationary {R : S → S → ℝ} (hR : ∀ i j, R i j = R j i) (π : S → ℝ) :
    π ᵥ* gtr R π = 0 :=
  stationary_of_detailedBalance (sum_ofRates _) (gtr_detailedBalance hR π)

/-- **GTR with every exchangeability equal to `μ` is the equal-input model F81.** -/
theorem gtr_const (μ : ℝ) {π : S → ℝ} (hsum : ∑ j, π j = 1) :
    gtr (fun _ _ => μ) π = f81 μ π := by
  ext i j
  rw [f81_apply]
  by_cases h : i = j
  · subst h
    rw [gtr, ofRates_apply, if_pos rfl, if_pos rfl, ← Finset.mul_sum,
      Finset.sum_erase_eq_sub (mem_univ i), hsum]
    ring
  · rw [gtr_apply_of_ne _ _ h, if_neg h]; ring

/-! ### Nucleotide models -/

/-- A transition: a change within the purines `{A, G} = {0, 2}` or within the pyrimidines
`{C, T} = {1, 3}`. -/
def IsTransitionPair (i j : Fin 4) : Prop := i ≠ j ∧ i.val % 2 = j.val % 2

instance (i j : Fin 4) : Decidable (IsTransitionPair i j) := by
  unfold IsTransitionPair; infer_instance

theorem IsTransitionPair.symm {i j : Fin 4} (h : IsTransitionPair i j) : IsTransitionPair j i :=
  ⟨Ne.symm h.1, h.2.symm⟩

theorem isTransitionPair_comm (i j : Fin 4) : IsTransitionPair i j ↔ IsTransitionPair j i :=
  ⟨IsTransitionPair.symm, IsTransitionPair.symm⟩

/-- The exchangeabilities of TN93: `κR` between the purines, `κY` between the pyrimidines, `1` for
the transversions. -/
def tn93Exch (κR κY : ℝ) (i j : Fin 4) : ℝ :=
  if IsTransitionPair i j then (if i.val % 2 = 0 then κR else κY) else 1

theorem tn93Exch_symm (κR κY : ℝ) (i j : Fin 4) : tn93Exch κR κY i j = tn93Exch κR κY j i := by
  unfold tn93Exch
  by_cases h : IsTransitionPair i j
  · rw [if_pos h, if_pos h.symm, h.2]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

/-- **The Tamura–Nei model (TN93).** -/
@[cites tamura1993
  "Tamura–Nei model"]
def tn93 (κR κY : ℝ) (π : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := gtr (tn93Exch κR κY) π

/-- **The HKY85 model**: one transition/transversion ratio `κ`. -/
@[cites hasegawa1985
  "HKY model"]
def hky (κ : ℝ) (π : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := tn93 κ κ π

/-- **The Kimura two-parameter model (K80)**: HKY with uniform frequencies. -/
@[cites kimura1980
  "Kimura's two-parameter model"]
noncomputable def k80 (κ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := hky κ fun _ => 1 / 4

theorem hky_eq_tn93 (κ : ℝ) (π : Fin 4 → ℝ) : hky κ π = tn93 κ κ π := rfl

theorem hky_eq_gtr (κ : ℝ) (π : Fin 4 → ℝ) :
    hky κ π = gtr (fun i j => if IsTransitionPair i j then κ else 1) π := by
  unfold hky tn93
  congr 1
  funext i j
  unfold tn93Exch
  split_ifs <;> rfl

theorem tn93Exch_nonneg {κR κY : ℝ} (hR : 0 ≤ κR) (hY : 0 ≤ κY) (i j : Fin 4) :
    0 ≤ tn93Exch κR κY i j := by
  unfold tn93Exch; split_ifs <;> linarith

theorem isRateMatrix_tn93 {κR κY : ℝ} (hR : 0 ≤ κR) (hY : 0 ≤ κY) {π : Fin 4 → ℝ}
    (hπ : ∀ j, 0 ≤ π j) : IsRateMatrix (tn93 κR κY π) :=
  isRateMatrix_gtr (fun i j _ => tn93Exch_nonneg hR hY i j) hπ

theorem tn93_detailedBalance (κR κY : ℝ) (π : Fin 4 → ℝ) (i j : Fin 4) :
    π i * tn93 κR κY π i j = π j * tn93 κR κY π j i :=
  gtr_detailedBalance (tn93Exch_symm κR κY) π i j

theorem tn93_stationary (κR κY : ℝ) (π : Fin 4 → ℝ) : π ᵥ* tn93 κR κY π = 0 :=
  gtr_stationary (tn93Exch_symm κR κY) π

theorem isRateMatrix_hky {κ : ℝ} (hκ : 0 ≤ κ) {π : Fin 4 → ℝ} (hπ : ∀ j, 0 ≤ π j) :
    IsRateMatrix (hky κ π) :=
  isRateMatrix_tn93 hκ hκ hπ

theorem hky_detailedBalance (κ : ℝ) (π : Fin 4 → ℝ) (i j : Fin 4) :
    π i * hky κ π i j = π j * hky κ π j i :=
  tn93_detailedBalance κ κ π i j

theorem hky_stationary (κ : ℝ) (π : Fin 4 → ℝ) : π ᵥ* hky κ π = 0 :=
  tn93_stationary κ κ π

theorem isRateMatrix_k80 {κ : ℝ} (hκ : 0 ≤ κ) : IsRateMatrix (k80 κ) :=
  isRateMatrix_hky hκ fun _ => by norm_num

/-- **TN93 with no excess of transitions is F81.** -/
theorem tn93_one {π : Fin 4 → ℝ} (hsum : ∑ j, π j = 1) : tn93 1 1 π = f81 1 π := by
  rw [← gtr_const 1 hsum, tn93]
  congr 1
  funext i j
  unfold tn93Exch
  split_ifs <;> rfl

/-- **HKY with `κ = 1` is F81.** -/
theorem hky_one {π : Fin 4 → ℝ} (hsum : ∑ j, π j = 1) : hky 1 π = f81 1 π := tn93_one hsum

/-! ### The mean rate -/

/-- The expected number of changes per unit time at stationarity: `-∑ π i Q i i`. Models are
usually scaled so that it is `1`, and branch lengths are then in expected substitutions. -/
def meanRate (π : S → ℝ) (Q : Matrix S S ℝ) : ℝ := -∑ i, π i * Q i i

theorem meanRate_smul (π : S → ℝ) (c : ℝ) (Q : Matrix S S ℝ) :
    meanRate π (c • Q) = c * meanRate π Q := by
  simp only [meanRate, Matrix.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The mean rate of GTR**: `∑_{i ≠ j} π i R i j π j`. -/
theorem meanRate_gtr (R : S → S → ℝ) (π : S → ℝ) :
    meanRate π (gtr R π) = ∑ i, ∑ j ∈ univ.erase i, π i * R i j * π j := by
  unfold meanRate
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gtr, ofRates_apply, if_pos rfl, mul_neg, neg_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A rate matrix scaled to mean rate `1`. -/
noncomputable def normalize (π : S → ℝ) (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  (meanRate π Q)⁻¹ • Q

theorem meanRate_normalize (π : S → ℝ) {Q : Matrix S S ℝ} (h : meanRate π Q ≠ 0) :
    meanRate π (normalize π Q) = 1 := by
  rw [normalize, meanRate_smul, inv_mul_cancel₀ h]

/-- **Normalisation forgets the scale**: `c • Q` and `Q` have the same normalised matrix for any
`c ≠ 0`, also when the mean rate is `0` (both are then `0`). -/
theorem normalize_smul (π : S → ℝ) {c : ℝ} (hc : c ≠ 0) (Q : Matrix S S ℝ) :
    normalize π (c • Q) = normalize π Q := by
  rw [normalize, normalize, meanRate_smul, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc,
    inv_mul_cancel₀ hc, mul_one]

/-- Scaling the exchangeabilities scales the GTR matrix. -/
theorem gtr_smul (c : ℝ) (R : S → S → ℝ) (π : S → ℝ) : gtr (c • R) π = c • gtr R π := by
  ext i j
  simp only [gtr, ofRates_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [mul_neg, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  · ring

end PhyloLean
