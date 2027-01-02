import PhyloLean.BirthDeath.RegularForms

/-!
# The functions of the birth-death-sampling model by epoch, for nonnegative sampling rates

`BirthDeath/Epochs` gives `p₀`, `g`, `u = ∫₀ᵗ λ g` and the tail of `g` for rates constant within
epochs, all of them positive. Here the death rates and the serial sampling rates may be `0`, in any
of the epochs, and with `ψ_i = 0` also `λ_i = μ_i`: the closed form of one epoch is the one of
`BirthDeath/RegularForms`. With every `ψ_i = 0` these are the functions of the birth-death process
with rate shifts, sampled at the present only. The epochs, their boundary convention and the lemmas
on functions given by epoch are those of `Epochs`.

With `p₀`, `g`, `I = ∫₀ g` of one epoch at the rates of epoch `i` and the sampling probability
`ρ_i`, the functions at `t = t_i + s` in epoch `i` are

* `epochRegP0 t = p₀(s)`, `ρ₀ = ρ`, `ρ_{i+1} = 1 - p₀(t_{i+1} - t_i)`;
* `epochRegG t = w_i g(s)`, `w₀ = 1`, `w_{i+1} = 4 w_i g(t_{i+1} - t_i)`;
* `epochRegU t = v_i + w_i λ_i I(s)`, `v₀ = 0`, `v_{i+1} = v_i + w_i λ_i I(t_{i+1} - t_i)`;
* `epochRegGTail t = q_i - w_i I(s)`, `q_k = w_k ∫₀^∞ g`, `q_i = q_{i+1} + w_i I(t_{i+1} - t_i)`.

**The tail needs a sample.** `∫_t^∞ g` is finite, whatever the signs of `λ_i - μ_i`, when some
lineage can be sampled: `ρ > 0`, or `ψ_i > 0` in some epoch (`EpochSampled`). It is governed by the
oldest epoch, where `g` decays like `e^{-c₁ t}`, and like `1 / t²` when `λ_k = μ_k` and `ψ_k = 0`.
The other statements need `EpochRatesNonneg` only.

| Object | Meaning |
|---|---|
| `EpochRatesNonneg` | `λ_i > 0`, `μ_i, ψ_i ≥ 0`, `0 < c₀ < c₁ < …`, `0 ≤ ρ ≤ 1` |
| `EpochSampled psi rho` | `ρ > 0`, or `ψ_i > 0` in some epoch |
| `epochRegRho`, `epochRegWt` | the start values `ρ_i`, `w_i` |
| `epochRegUStart`, `epochRegTailStart` | the start values `v_i`, `q_i` |
| `epochRegP0`, `epochRegG`, `epochRegU`, `epochRegGTail` | `p₀`, `g`, `∫₀ᵗ λ g`, `∫_t^∞ g` |

| Theorem | Statement |
|---|---|
| `epochRegP0_zero`, `epochRegG_zero`, `epochRegU_zero` | `1 - ρ`, `1/4`, `0` at the present |
| `hasDerivAt_epochRegP0` | **`p₀' = μ(t) - (λ(t) + μ(t) + ψ(t)) p₀ + λ(t) p₀²`** off the `c_i` |
| `hasDerivAt_epochRegG` | **`g' = -(λ(t) + μ(t) + ψ(t)) g + 2 λ(t) p₀ g`** off the `c_i` |
| `hasDerivAt_epochRegU` | `u' = λ(t) g` off the `c_i` |
| `continuousOn_epochRegP0`, … | continuity on `[0, ∞)` |
| `epochRegP0_mem_Icc`, `epochRegG_pos` | `0 ≤ p₀ ≤ 1`; `g > 0` |
| `epochRegP0_pos` | `p₀ > 0` if `ρ < 1` or the death rates are positive |
| `integral_epochLam_mul_epochRegG` | **`∫_a^b λ g = u(b) - u(a)`** for `0 ≤ a ≤ b` |
| `integrableOn_epochRegG_Ioi` | **`g` is integrable**, with a sample |
| `integral_epochRegG_Ioi` | **`∫_t^∞ g = epochRegGTail t`**, with a sample |
| `epochRegP0_eq_epochP0`, … | **for positive rates, the functions of `Epochs`** |
| `epochRegP0_one`, `epochRegP0_const`, … | one epoch, equal rates: one epoch's functions |
-/

open Real MeasureTheory Set Filter Topology

namespace PhyloLean

variable {k : ℕ}

section Defs

variable (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ)

/-- The hypotheses on the arguments: positive birth rates, nonnegative death and serial sampling
rates, increasing positive change times, and a sampling probability at the present in `[0, 1]`. -/
structure EpochRatesNonneg : Prop where
  lam_pos : ∀ i, 0 < lam i
  mu_nonneg : ∀ i, 0 ≤ mu i
  psi_nonneg : ∀ i, 0 ≤ psi i
  strictMono : StrictMono c
  time_pos : ∀ i, 0 < c i
  rho_nonneg : 0 ≤ rho
  rho_le_one : rho ≤ 1

/-- Some lineage can be sampled: at the present, or through time in some epoch. -/
def EpochSampled : Prop := 0 < rho ∨ ∃ i, 0 < psi i

/-- `ρ_i`, the probability that a lineage at the start of epoch `i` has a sampled descendant. -/
noncomputable def epochRegRho (j : Fin (k + 1)) : ℝ :=
  Fin.induction (motive := fun _ => ℝ) rho (fun i r =>
    1 - regP0 (lam i.castSucc) (mu i.castSucc) (psi i.castSucc) r
      (c i - epochStart c i.castSucc)) j

/-- `w_i = 4 g(t_i)`. -/
noncomputable def epochRegWt (j : Fin (k + 1)) : ℝ :=
  Fin.induction (motive := fun _ => ℝ) 1 (fun i w =>
    4 * (w * regG (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
      (epochRegRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc))) j

/-- `v_i = u(t_i)`. -/
noncomputable def epochRegUStart (j : Fin (k + 1)) : ℝ :=
  Fin.induction (motive := fun _ => ℝ) 0 (fun i v =>
    v + epochRegWt lam mu psi c rho i.castSucc *
      regU (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
        (epochRegRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc)) j

/-- `q_i`, the integral of `g` above the start of epoch `i`: `q_k = w_k ∫₀^∞ g`,
`q_i = q_{i+1} + w_i I(t_{i+1} - t_i)`. -/
noncomputable def epochRegTailStart (j : Fin (k + 1)) : ℝ :=
  Fin.reverseInduction (motive := fun _ => ℝ)
    (epochRegWt lam mu psi c rho (Fin.last k) * regGTail (lam (Fin.last k)) (mu (Fin.last k))
      (psi (Fin.last k)) (epochRegRho lam mu psi c rho (Fin.last k)) 0)
    (fun i q => q + epochRegWt lam mu psi c rho i.castSucc *
      regI (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
        (epochRegRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc)) j

/-- `p₀` by epoch: the probability that a lineage at the age `t` has no sampled descendant. -/
noncomputable def epochRegP0 (t : ℝ) : ℝ :=
  regP0 (lam (epoch c t)) (mu (epoch c t)) (psi (epoch c t))
    (epochRegRho lam mu psi c rho (epoch c t)) (t - epochStart c (epoch c t))

/-- `g` by epoch: the probability that a lineage at the age `t` has exactly one sampled descendant,
sampled at the present, up to a constant factor (`g(0) = 1/4`). -/
noncomputable def epochRegG (t : ℝ) : ℝ :=
  epochRegWt lam mu psi c rho (epoch c t) *
    regG (lam (epoch c t)) (mu (epoch c t)) (psi (epoch c t))
      (epochRegRho lam mu psi c rho (epoch c t)) (t - epochStart c (epoch c t))

/-- `u(t) = ∫₀ᵗ λ(s) g(s) ds` by epoch (`integral_epochLam_mul_epochRegG`). -/
noncomputable def epochRegU (t : ℝ) : ℝ :=
  epochRegUStart lam mu psi c rho (epoch c t) + epochRegWt lam mu psi c rho (epoch c t) *
    regU (lam (epoch c t)) (mu (epoch c t)) (psi (epoch c t))
      (epochRegRho lam mu psi c rho (epoch c t)) (t - epochStart c (epoch c t))

/-- `∫_t^∞ g(s) ds` by epoch (`integral_epochRegG_Ioi`). -/
noncomputable def epochRegGTail (t : ℝ) : ℝ :=
  epochRegTailStart lam mu psi c rho (epoch c t) - epochRegWt lam mu psi c rho (epoch c t) *
    regI (lam (epoch c t)) (mu (epoch c t)) (psi (epoch c t))
      (epochRegRho lam mu psi c rho (epoch c t)) (t - epochStart c (epoch c t))

@[simp] theorem epochRegRho_zero : epochRegRho lam mu psi c rho 0 = rho := rfl

theorem epochRegRho_succ (i : Fin k) : epochRegRho lam mu psi c rho i.succ =
    1 - regP0 (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
      (epochRegRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc) := rfl

@[simp] theorem epochRegWt_zero : epochRegWt lam mu psi c rho 0 = 1 := rfl

theorem epochRegWt_succ (i : Fin k) : epochRegWt lam mu psi c rho i.succ =
    4 * (epochRegWt lam mu psi c rho i.castSucc *
      regG (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
        (epochRegRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc)) := rfl

@[simp] theorem epochRegUStart_zero : epochRegUStart lam mu psi c rho 0 = 0 := rfl

theorem epochRegUStart_succ (i : Fin k) : epochRegUStart lam mu psi c rho i.succ =
    epochRegUStart lam mu psi c rho i.castSucc + epochRegWt lam mu psi c rho i.castSucc *
      regU (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
        (epochRegRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc) := rfl

theorem epochRegTailStart_last : epochRegTailStart lam mu psi c rho (Fin.last k)
    = epochRegWt lam mu psi c rho (Fin.last k) * regGTail (lam (Fin.last k)) (mu (Fin.last k))
      (psi (Fin.last k)) (epochRegRho lam mu psi c rho (Fin.last k)) 0 := by
  simp [epochRegTailStart]

theorem epochRegTailStart_castSucc (i : Fin k) : epochRegTailStart lam mu psi c rho i.castSucc
    = epochRegTailStart lam mu psi c rho i.succ + epochRegWt lam mu psi c rho i.castSucc *
      regI (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
        (epochRegRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc) := by
  simp [epochRegTailStart]

end Defs

/-! ### The start values -/

variable {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho t : ℝ}

/-- Positive rates are nonnegative rates. -/
theorem EpochRates.toNonneg (h : EpochRates lam mu psi c rho) :
    EpochRatesNonneg lam mu psi c rho :=
  ⟨h.lam_pos, fun i => (h.mu_pos i).le, fun i => (h.psi_pos i).le, h.strictMono, h.time_pos,
    h.rho_nonneg, h.rho_le_one⟩

theorem EpochRates.sampled (h : EpochRates lam mu psi c rho) : EpochSampled psi rho :=
  Or.inr ⟨0, h.psi_pos 0⟩

namespace EpochRatesNonneg

theorem dur_pos (h : EpochRatesNonneg lam mu psi c rho) (i : Fin k) :
    0 < c i - epochStart c i.castSucc :=
  sub_pos.2 (epochStart_castSucc_lt h.strictMono h.time_pos i)

theorem mul_nonneg (h : EpochRatesNonneg lam mu psi c rho) (j : Fin (k + 1)) :
    0 ≤ lam j * psi j := _root_.mul_nonneg (h.lam_pos j).le (h.psi_nonneg j)

/-- Every start value `ρ_i` is a probability. -/
theorem epochRegRho_mem (h : EpochRatesNonneg lam mu psi c rho) (j : Fin (k + 1)) :
    epochRegRho lam mu psi c rho j ∈ Icc (0 : ℝ) 1 := by
  induction j using Fin.induction with
  | zero => exact ⟨h.rho_nonneg, h.rho_le_one⟩
  | succ i ih =>
    have h1 := regP0_mem_Icc (h.lam_pos i.castSucc) (h.mu_nonneg i.castSucc)
      (h.psi_nonneg i.castSucc)
      ih.1 ih.2 (h.dur_pos i).le
    rw [epochRegRho_succ]
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

theorem regB_pos (h : EpochRatesNonneg lam mu psi c rho) (j : Fin (k + 1)) {s : ℝ} (hs : 0 ≤ s) :
    0 < regB (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j) s :=
  PhyloLean.regB_pos (h.lam_pos j).le (h.psi_nonneg j) (h.epochRegRho_mem j).1 hs

theorem sub_nonneg (h : EpochRatesNonneg lam mu psi c rho) (ht : 0 ≤ t) :
    0 ≤ t - epochStart c (epoch c t) := _root_.sub_nonneg.2 (epochStart_epoch_le h.strictMono ht)

/-- **A lineage at the start of epoch `j` can have a sampled descendant** when `ρ > 0` or a younger
epoch has serial sampling. -/
theorem epochRegRho_pos (h : EpochRatesNonneg lam mu psi c rho) (j : Fin (k + 1))
    (hs : 0 < rho ∨ ∃ i, i < j ∧ 0 < psi i) : 0 < epochRegRho lam mu psi c rho j := by
  induction j using Fin.induction with
  | zero => exact hs.resolve_right fun ⟨i, hi, _⟩ => absurd hi (Fin.not_lt_zero i)
  | succ i ih =>
    have h1 := regP0_lt_one (mu := mu i.castSucc) (h.lam_pos i.castSucc) (h.psi_nonneg i.castSucc)
      (h.epochRegRho_mem i.castSucc).1 (h.dur_pos i).le ?_
    · rw [epochRegRho_succ]; linarith
    · by_cases hp : 0 < psi i.castSucc
      · exact Or.inr ⟨hp, h.dur_pos i⟩
      · refine Or.inl (ih (hs.imp_right fun ⟨m, hm, hm'⟩ => ⟨m, ?_, hm'⟩))
        refine lt_of_le_of_ne (Fin.le_castSucc_iff.2 hm) ?_
        rintro rfl
        exact hp hm'

/-- **`c₁ + κ > 0` in the oldest epoch** when some lineage can be sampled. -/
theorem regCK_last_pos (h : EpochRatesNonneg lam mu psi c rho) (hs : EpochSampled psi rho) :
    0 < bdsC1 (lam (Fin.last k)) (mu (Fin.last k)) (psi (Fin.last k))
      + regK (lam (Fin.last k)) (mu (Fin.last k)) (psi (Fin.last k))
        (epochRegRho lam mu psi c rho (Fin.last k)) := by
  refine regCK_pos (h.lam_pos _) (h.psi_nonneg _) (h.epochRegRho_mem _).1 ?_
  by_cases hp : 0 < psi (Fin.last k)
  · exact Or.inr (Or.inl hp)
  · refine Or.inl (h.epochRegRho_pos _ (hs.imp_right fun ⟨i, hi⟩ => ⟨i, ?_, hi⟩))
    refine lt_of_le_of_ne (Fin.le_last i) ?_
    rintro rfl
    exact hp hi

end EpochRatesNonneg

theorem epochRegWt_pos (h : EpochRatesNonneg lam mu psi c rho) (j : Fin (k + 1)) :
    0 < epochRegWt lam mu psi c rho j := by
  induction j using Fin.induction with
  | zero => exact one_pos
  | succ i ih =>
    have := regG_pos (mu := mu i.castSucc) (h.lam_pos i.castSucc).le (h.psi_nonneg i.castSucc)
      (h.epochRegRho_mem i.castSucc).1 (h.dur_pos i).le
    rw [epochRegWt_succ]
    positivity

/-! ### The pieces agree at the change times -/

section Match

variable (h : EpochRatesNonneg lam mu psi c rho)
include h

private theorem p0_match (i : Fin k) :
    (fun (j : Fin (k + 1)) t => regP0 (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j)
      (t - epochStart c j)) i.castSucc (c i)
    = regP0 (lam i.succ) (mu i.succ) (psi i.succ) (epochRegRho lam mu psi c rho i.succ)
      (c i - epochStart c i.succ) := by
  simp only
  rw [epochStart_succ, sub_self, regP0_zero (h.lam_pos _).ne', epochRegRho_succ]
  ring

omit h in
private theorem g_match (i : Fin k) :
    epochRegWt lam mu psi c rho i.castSucc * regG (lam i.castSucc) (mu i.castSucc)
      (psi i.castSucc) (epochRegRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc)
    = epochRegWt lam mu psi c rho i.succ * regG (lam i.succ) (mu i.succ) (psi i.succ)
      (epochRegRho lam mu psi c rho i.succ) (c i - epochStart c i.succ) := by
  rw [epochStart_succ, sub_self, regG_zero, epochRegWt_succ]
  ring

omit h in
private theorem u_match (i : Fin k) :
    epochRegUStart lam mu psi c rho i.castSucc + epochRegWt lam mu psi c rho i.castSucc *
      regU (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
        (epochRegRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc)
    = epochRegUStart lam mu psi c rho i.succ + epochRegWt lam mu psi c rho i.succ *
      regU (lam i.succ) (mu i.succ) (psi i.succ)
        (epochRegRho lam mu psi c rho i.succ) (c i - epochStart c i.succ) := by
  rw [epochStart_succ, sub_self, regU_zero, epochRegUStart_succ]
  ring

omit h in
private theorem gTail_match (i : Fin k) :
    epochRegTailStart lam mu psi c rho i.castSucc - epochRegWt lam mu psi c rho i.castSucc *
      regI (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
        (epochRegRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc)
    = epochRegTailStart lam mu psi c rho i.succ - epochRegWt lam mu psi c rho i.succ *
      regI (lam i.succ) (mu i.succ) (psi i.succ)
        (epochRegRho lam mu psi c rho i.succ) (c i - epochStart c i.succ) := by
  rw [epochStart_succ, sub_self, regI_zero, epochRegTailStart_castSucc]
  ring

/-- `p₀` on `[t_j, t_{j+1}]`, both ends included. -/
theorem epochRegP0_eq {j : Fin (k + 1)} (ht : t ∈ epochIcc c j) : epochRegP0 lam mu psi c rho t =
    regP0 (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j) (t - epochStart c j) :=
  epoch_piece_eq h.strictMono (F := fun j t => regP0 (lam j) (mu j) (psi j)
    (epochRegRho lam mu psi c rho j) (t - epochStart c j)) (p0_match h) ht

/-- `g` on `[t_j, t_{j+1}]`, both ends included. -/
theorem epochRegG_eq {j : Fin (k + 1)} (ht : t ∈ epochIcc c j) : epochRegG lam mu psi c rho t =
    epochRegWt lam mu psi c rho j *
      regG (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j) (t - epochStart c j) :=
  epoch_piece_eq h.strictMono (F := fun j t => epochRegWt lam mu psi c rho j *
    regG (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j) (t - epochStart c j)) g_match ht

/-- `u` on `[t_j, t_{j+1}]`, both ends included. -/
theorem epochRegU_eq {j : Fin (k + 1)} (ht : t ∈ epochIcc c j) : epochRegU lam mu psi c rho t =
    epochRegUStart lam mu psi c rho j + epochRegWt lam mu psi c rho j *
      regU (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j) (t - epochStart c j) :=
  epoch_piece_eq h.strictMono (F := fun j t => epochRegUStart lam mu psi c rho j +
    epochRegWt lam mu psi c rho j *
      regU (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j) (t - epochStart c j)) u_match ht

/-- `ρ_j = 1 - p₀(t_j)`. -/
theorem epochRegRho_eq (j : Fin (k + 1)) :
    epochRegRho lam mu psi c rho j = 1 - epochRegP0 lam mu psi c rho (epochStart c j) := by
  rw [epochRegP0, epoch_start h.strictMono h.time_pos, sub_self, regP0_zero (h.lam_pos _).ne']
  ring

/-- `v_j = u(t_j)`. -/
theorem epochRegUStart_eq (j : Fin (k + 1)) :
    epochRegUStart lam mu psi c rho j = epochRegU lam mu psi c rho (epochStart c j) := by
  rw [epochRegU, epoch_start h.strictMono h.time_pos, sub_self, regU_zero]
  ring

/-! ### Values at the present -/

theorem epochRegP0_zero : epochRegP0 lam mu psi c rho 0 = 1 - rho := by
  have := epochRegRho_eq h 0
  rw [epochRegRho_zero, epochStart_zero] at this
  linarith

theorem epochRegG_zero : epochRegG lam mu psi c rho 0 = 1 / 4 := by
  have h0 := epoch_start h.strictMono h.time_pos 0
  rw [epochStart_zero] at h0
  rw [epochRegG, h0, epochStart_zero, sub_self, regG_zero, epochRegWt_zero, one_mul]

theorem epochRegU_zero : epochRegU lam mu psi c rho 0 = 0 := by
  have := epochRegUStart_eq h 0
  rw [epochRegUStart_zero, epochStart_zero] at this
  exact this.symm

/-! ### The equations -/

/-- **The equation for `p₀`** at every age `t ≥ 0` that is not a change time. -/
theorem hasDerivAt_epochRegP0 (ht : 0 ≤ t) (hct : ∀ i, c i ≠ t) :
    HasDerivAt (epochRegP0 lam mu psi c rho)
      (epochMu mu c t - (epochLam lam c t + epochMu mu c t + epochPsi psi c t) *
        epochRegP0 lam mu psi c rho t + epochLam lam c t * epochRegP0 lam mu psi c rho t ^ 2) t :=
  hasDerivAt_epoch (F := fun j t => regP0 (lam j) (mu j) (psi j)
    (epochRegRho lam mu psi c rho j) (t - epochStart c j)) hct
    ((hasDerivAt_regP0 (h.mul_nonneg _) (h.lam_pos _).ne'
      (h.regB_pos _ (h.sub_nonneg ht)).ne').comp_sub_const _ _)

/-- **The equation for `g`** at every age `t ≥ 0` that is not a change time. -/
theorem hasDerivAt_epochRegG (ht : 0 ≤ t) (hct : ∀ i, c i ≠ t) :
    HasDerivAt (epochRegG lam mu psi c rho)
      (-(epochLam lam c t + epochMu mu c t + epochPsi psi c t) * epochRegG lam mu psi c rho t
        + 2 * epochLam lam c t * epochRegP0 lam mu psi c rho t * epochRegG lam mu psi c rho t)
      t := by
  refine hasDerivAt_epoch (F := fun j t => epochRegWt lam mu psi c rho j *
    regG (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j) (t - epochStart c j)) hct
    ((((hasDerivAt_regG (h.lam_pos _).ne'
      (h.regB_pos _ (h.sub_nonneg ht)).ne').comp_sub_const _ _).const_mul _).congr_deriv ?_)
  unfold epochRegG epochRegP0 epochLam epochMu epochPsi
  ring

/-- **`u' = λ g`** at every age `t ≥ 0` that is not a change time. -/
theorem hasDerivAt_epochRegU (ht : 0 ≤ t) (hct : ∀ i, c i ≠ t) :
    HasDerivAt (epochRegU lam mu psi c rho) (epochLam lam c t * epochRegG lam mu psi c rho t)
      t := by
  refine hasDerivAt_epoch (F := fun j t => epochRegUStart lam mu psi c rho j +
    epochRegWt lam mu psi c rho j *
      regU (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j) (t - epochStart c j)) hct
    ((((hasDerivAt_regU (h.regB_pos _ (h.sub_nonneg ht)).ne').comp_sub_const _ _).const_mul
      _).const_add _ |>.congr_deriv ?_)
  unfold epochRegG epochLam
  ring

/-- `-epochRegGTail` has the derivative `g` at every age `t ≥ 0` that is not a change time. -/
theorem hasDerivAt_epochRegGTail (ht : 0 ≤ t) (hct : ∀ i, c i ≠ t) :
    HasDerivAt (fun t => -epochRegGTail lam mu psi c rho t) (epochRegG lam mu psi c rho t) t := by
  refine hasDerivAt_epoch (F := fun j t => -(epochRegTailStart lam mu psi c rho j -
    epochRegWt lam mu psi c rho j *
      regI (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j) (t - epochStart c j))) hct
    ((((hasDerivAt_regI (h.regB_pos _ (h.sub_nonneg ht)).ne').comp_sub_const _ _).const_mul
      _).const_sub _ |>.neg.congr_deriv ?_)
  unfold epochRegG
  ring

/-! ### Continuity -/

/-- **`p₀` is continuous on `[0, ∞)`**, change times included. -/
theorem continuousOn_epochRegP0 : ContinuousOn (epochRegP0 lam mu psi c rho) (Ici 0) :=
  continuousOn_epoch h.strictMono (F := fun j t => regP0 (lam j) (mu j) (psi j)
    (epochRegRho lam mu psi c rho j) (t - epochStart c j))
    (fun _ _ ht => ((hasDerivAt_regP0 (h.mul_nonneg _) (h.lam_pos _).ne'
      (h.regB_pos _ (_root_.sub_nonneg.2 ht)).ne').comp_sub_const
        _ _).continuousAt.continuousWithinAt) (p0_match h)

/-- **`g` is continuous on `[0, ∞)`**, change times included. -/
theorem continuousOn_epochRegG : ContinuousOn (epochRegG lam mu psi c rho) (Ici 0) :=
  continuousOn_epoch h.strictMono (F := fun j t => epochRegWt lam mu psi c rho j *
    regG (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j) (t - epochStart c j))
    (fun _ _ ht => (((hasDerivAt_regG (h.lam_pos _).ne'
      (h.regB_pos _ (_root_.sub_nonneg.2 ht)).ne').comp_sub_const
        _ _).const_mul _).continuousAt.continuousWithinAt) g_match

/-- **`u` is continuous on `[0, ∞)`**, change times included. -/
theorem continuousOn_epochRegU : ContinuousOn (epochRegU lam mu psi c rho) (Ici 0) :=
  continuousOn_epoch h.strictMono (F := fun j t => epochRegUStart lam mu psi c rho j +
    epochRegWt lam mu psi c rho j *
      regU (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j) (t - epochStart c j))
    (fun _ _ ht => (((hasDerivAt_regU
      (h.regB_pos _ (_root_.sub_nonneg.2 ht)).ne').comp_sub_const
        _ _).const_mul _).const_add _ |>.continuousAt.continuousWithinAt) u_match

theorem continuousOn_epochRegGTail : ContinuousOn (epochRegGTail lam mu psi c rho) (Ici 0) :=
  continuousOn_epoch h.strictMono (F := fun j t => epochRegTailStart lam mu psi c rho j -
    epochRegWt lam mu psi c rho j *
      regI (lam j) (mu j) (psi j) (epochRegRho lam mu psi c rho j) (t - epochStart c j))
    (fun _ _ ht => (((hasDerivAt_regI
      (h.regB_pos _ (_root_.sub_nonneg.2 ht)).ne').comp_sub_const
        _ _).const_mul _).const_sub _ |>.continuousAt.continuousWithinAt) gTail_match

/-! ### Bounds -/

theorem epochRegP0_mem_Icc (ht : 0 ≤ t) : epochRegP0 lam mu psi c rho t ∈ Icc (0 : ℝ) 1 :=
  regP0_mem_Icc (h.lam_pos _) (h.mu_nonneg _) (h.psi_nonneg _) (h.epochRegRho_mem _).1
    (h.epochRegRho_mem _).2 (h.sub_nonneg ht)

/-- **`p₀ > 0`** above the present when a lineage at the present may be missed, or lineages die in
every epoch. -/
theorem epochRegP0_pos (ht : 0 < t) (hd : rho < 1 ∨ ∀ i, 0 < mu i) :
    0 < epochRegP0 lam mu psi c rho t := by
  have hlt : ∀ i : Fin k, epochRegRho lam mu psi c rho i.succ < 1 := by
    intro i
    have key : ∀ j : Fin (k + 1), (epochRegRho lam mu psi c rho j < 1 ∨ ∀ i, 0 < mu i) := by
      intro j
      induction j using Fin.induction with
      | zero => exact hd
      | succ i ih =>
        refine Or.inl ?_
        have := regP0_pos (h.lam_pos i.castSucc) (h.mu_nonneg i.castSucc) (h.psi_nonneg i.castSucc)
          (h.epochRegRho_mem i.castSucc).1 (h.epochRegRho_mem _).2 (h.dur_pos i).le
          (ih.imp_right fun h' => ⟨h' i.castSucc, h.dur_pos i⟩)
        rw [epochRegRho_succ]; linarith
    have := regP0_pos (h.lam_pos i.castSucc) (h.mu_nonneg i.castSucc) (h.psi_nonneg i.castSucc)
      (h.epochRegRho_mem i.castSucc).1 (h.epochRegRho_mem _).2 (h.dur_pos i).le
      ((key _).imp_right fun h' => ⟨h' i.castSucc, h.dur_pos i⟩)
    rw [epochRegRho_succ]; linarith
  refine regP0_pos (h.lam_pos _) (h.mu_nonneg _) (h.psi_nonneg _) (h.epochRegRho_mem _).1
    (h.epochRegRho_mem _).2 (h.sub_nonneg ht.le) ?_
  rcases Fin.eq_zero_or_eq_succ (epoch c t) with h0 | ⟨i, hi⟩
  · rw [h0, epochRegRho_zero, epochStart_zero, sub_zero]
    exact hd.imp_right fun h' => ⟨h' _, ht⟩
  · rw [hi]; exact Or.inl (hlt i)

/-- **`g > 0`** at every age. -/
theorem epochRegG_pos (ht : 0 ≤ t) : 0 < epochRegG lam mu psi c rho t :=
  mul_pos (epochRegWt_pos h _) (regG_pos (h.lam_pos _).le (h.psi_nonneg _)
    (h.epochRegRho_mem _).1 (h.sub_nonneg ht))

end Match

/-! ### Measurability -/

section Measurable

variable {Φ : Type*} [MeasurableSpace Φ]

private theorem measurable_select {n : ℕ} {e : Φ → Fin n} (he : Measurable e)
    {f : Fin n → Φ → ℝ} (hf : ∀ j, Measurable (f j)) : Measurable fun x => f (e x) x := by
  have : (fun x => f (e x) x) = fun x => ∑ j, if e x = j then f j x else 0 := by
    funext x; simp
  rw [this]
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (he (measurableSet_singleton j)) (hf j) measurable_const

private theorem measurable_epochStart_comp {cF : Φ → Fin k → ℝ} (hc : Measurable cF)
    (j : Fin (k + 1)) : Measurable fun x => epochStart (cF x) j := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · exact measurable_const
  · exact (measurable_pi_apply i).comp hc

private theorem measurable_epoch_comp {cF : Φ → Fin k → ℝ} {f : Φ → ℝ} (hc : Measurable cF)
    (hf : Measurable f) : Measurable fun x => epoch (cF x) (f x) :=
  (measurable_epoch_param k).comp (hc.prodMk hf)

variable {lamF muF psiF : Φ → Fin (k + 1) → ℝ} {cF : Φ → Fin k → ℝ} {rhoF f : Φ → ℝ}
  (hl : Measurable lamF) (hm : Measurable muF) (hp : Measurable psiF) (hc : Measurable cF)
  (hr : Measurable rhoF) (hf : Measurable f)

include hl hm hp hc hr

theorem measurable_epochRegRho_comp (j : Fin (k + 1)) :
    Measurable fun x => epochRegRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j := by
  induction j using Fin.induction with
  | zero => exact hr
  | succ i ih =>
    simp only [epochRegRho_succ]
    exact measurable_const.sub (measurable_regP0_comp ((measurable_pi_apply _).comp hl)
      ((measurable_pi_apply _).comp hm) ((measurable_pi_apply _).comp hp) ih
      (((measurable_pi_apply i).comp hc).sub (measurable_epochStart_comp hc _)))

theorem measurable_epochRegWt_comp (j : Fin (k + 1)) :
    Measurable fun x => epochRegWt (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j := by
  induction j using Fin.induction with
  | zero => exact measurable_const
  | succ i ih =>
    simp only [epochRegWt_succ]
    exact (ih.mul (measurable_regG_comp ((measurable_pi_apply _).comp hl)
      ((measurable_pi_apply _).comp hm) ((measurable_pi_apply _).comp hp)
      (measurable_epochRegRho_comp hl hm hp hc hr _)
      (((measurable_pi_apply i).comp hc).sub (measurable_epochStart_comp hc _)))).const_mul _

private theorem measurable_regI_piece {f : Φ → ℝ} (hf : Measurable f) (j : Fin (k + 1)) :
    Measurable fun x => regI (lamF x j) (muF x j) (psiF x j)
      (epochRegRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j) (f x) :=
  measurable_regI_comp ((measurable_pi_apply _).comp hl) ((measurable_pi_apply _).comp hm)
    ((measurable_pi_apply _).comp hp) (measurable_epochRegRho_comp hl hm hp hc hr _) hf

private theorem measurable_regU_piece {f : Φ → ℝ} (hf : Measurable f) (j : Fin (k + 1)) :
    Measurable fun x => regU (lamF x j) (muF x j) (psiF x j)
      (epochRegRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j) (f x) :=
  ((measurable_pi_apply j).comp hl).mul (measurable_regI_piece hl hm hp hc hr hf j)

theorem measurable_epochRegUStart_comp (j : Fin (k + 1)) :
    Measurable fun x => epochRegUStart (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j := by
  induction j using Fin.induction with
  | zero => exact measurable_const
  | succ i ih =>
    simp only [epochRegUStart_succ]
    exact ih.add ((measurable_epochRegWt_comp hl hm hp hc hr _).mul
      (measurable_regU_piece hl hm hp hc hr
        (((measurable_pi_apply i).comp hc).sub (measurable_epochStart_comp hc _)) _))

theorem measurable_epochRegTailStart_comp (j : Fin (k + 1)) :
    Measurable fun x => epochRegTailStart (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j := by
  induction j using Fin.reverseInduction with
  | last =>
    simp only [epochRegTailStart_last]
    exact (measurable_epochRegWt_comp hl hm hp hc hr _).mul
      (measurable_regGTail_comp ((measurable_pi_apply _).comp hl) ((measurable_pi_apply _).comp hm)
        ((measurable_pi_apply _).comp hp) (measurable_epochRegRho_comp hl hm hp hc hr _)
        measurable_const)
  | cast i ih =>
    simp only [epochRegTailStart_castSucc]
    exact ih.add ((measurable_epochRegWt_comp hl hm hp hc hr _).mul
      (measurable_regI_piece hl hm hp hc hr
        (((measurable_pi_apply i).comp hc).sub (measurable_epochStart_comp hc _)) _))

include hf

/-- `p₀` is jointly measurable in the age and all the parameters. -/
theorem measurable_epochRegP0_comp :
    Measurable fun x => epochRegP0 (lamF x) (muF x) (psiF x) (cF x) (rhoF x) (f x) :=
  measurable_select (measurable_epoch_comp hc hf)
    (f := fun j x => regP0 (lamF x j) (muF x j) (psiF x j)
      (epochRegRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j) (f x - epochStart (cF x) j))
    fun _ => measurable_regP0_comp ((measurable_pi_apply _).comp hl)
      ((measurable_pi_apply _).comp hm) ((measurable_pi_apply _).comp hp)
      (measurable_epochRegRho_comp hl hm hp hc hr _) (hf.sub (measurable_epochStart_comp hc _))

/-- `g` is jointly measurable in the age and all the parameters. -/
theorem measurable_epochRegG_comp :
    Measurable fun x => epochRegG (lamF x) (muF x) (psiF x) (cF x) (rhoF x) (f x) :=
  measurable_select (measurable_epoch_comp hc hf)
    (f := fun j x => epochRegWt (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j *
      regG (lamF x j) (muF x j) (psiF x j)
        (epochRegRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j) (f x - epochStart (cF x) j))
    fun _ => (measurable_epochRegWt_comp hl hm hp hc hr _).mul
      (measurable_regG_comp ((measurable_pi_apply _).comp hl)
        ((measurable_pi_apply _).comp hm) ((measurable_pi_apply _).comp hp)
        (measurable_epochRegRho_comp hl hm hp hc hr _) (hf.sub (measurable_epochStart_comp hc _)))

/-- `u` is jointly measurable in the age and all the parameters. -/
theorem measurable_epochRegU_comp :
    Measurable fun x => epochRegU (lamF x) (muF x) (psiF x) (cF x) (rhoF x) (f x) :=
  measurable_select (measurable_epoch_comp hc hf)
    (f := fun j x => epochRegUStart (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j +
      epochRegWt (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j *
      regU (lamF x j) (muF x j) (psiF x j)
        (epochRegRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j) (f x - epochStart (cF x) j))
    fun _ => (measurable_epochRegUStart_comp hl hm hp hc hr _).add
      ((measurable_epochRegWt_comp hl hm hp hc hr _).mul
        (measurable_regU_piece hl hm hp hc hr (hf.sub (measurable_epochStart_comp hc _)) _))

/-- The tail integral of `g` is jointly measurable in the age and all the parameters. -/
theorem measurable_epochRegGTail_comp :
    Measurable fun x => epochRegGTail (lamF x) (muF x) (psiF x) (cF x) (rhoF x) (f x) :=
  measurable_select (measurable_epoch_comp hc hf)
    (f := fun j x => epochRegTailStart (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j -
      epochRegWt (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j *
      regI (lamF x j) (muF x j) (psiF x j)
        (epochRegRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j) (f x - epochStart (cF x) j))
    fun _ => (measurable_epochRegTailStart_comp hl hm hp hc hr _).sub
      ((measurable_epochRegWt_comp hl hm hp hc hr _).mul
        (measurable_regI_piece hl hm hp hc hr (hf.sub (measurable_epochStart_comp hc _)) _))

end Measurable

section MeasurableAge

variable (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ)

theorem measurable_epochRegP0 : Measurable (epochRegP0 lam mu psi c rho) :=
  measurable_epochRegP0_comp measurable_const measurable_const measurable_const measurable_const
    measurable_const measurable_id

theorem measurable_epochRegG : Measurable (epochRegG lam mu psi c rho) :=
  measurable_epochRegG_comp measurable_const measurable_const measurable_const measurable_const
    measurable_const measurable_id

theorem measurable_epochRegU : Measurable (epochRegU lam mu psi c rho) :=
  measurable_epochRegU_comp measurable_const measurable_const measurable_const measurable_const
    measurable_const measurable_id

theorem measurable_epochRegGTail : Measurable (epochRegGTail lam mu psi c rho) :=
  measurable_epochRegGTail_comp measurable_const measurable_const measurable_const
    measurable_const measurable_const measurable_id

end MeasurableAge

/-! ### Integrals across the change times -/

section Integral

variable (h : EpochRatesNonneg lam mu psi c rho) {a b : ℝ}
include h

theorem intervalIntegrable_epochRegG (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (epochRegG lam mu psi c rho) volume a b := by
  have hs : uIcc a b ⊆ Ici 0 := fun _ hx => (le_min ha hb).trans hx.1
  exact ((continuousOn_epochRegG h).mono hs).intervalIntegrable

theorem intervalIntegrable_epochLam_mul_epochRegG (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s => epochLam lam c s * epochRegG lam mu psi c rho s) volume a b := by
  have h1 : IntervalIntegrable (epochLam lam c) volume a b := by
    refine (intervalIntegrable_const (c := ∑ j, |lam j|)).mono_fun
      (measurable_epochLam lam c).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    have h0 : ∀ j ∈ Finset.univ, 0 ≤ |lam j| := fun j _ => abs_nonneg _
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg h0)]
    exact Finset.single_le_sum h0 (Finset.mem_univ (epoch c s))
  have hs : uIcc a b ⊆ Ici 0 := fun _ hx => (le_min ha hb).trans hx.1
  exact h1.mul_continuousOn ((continuousOn_epochRegG h).mono hs)

/-- **`∫_a^b λ(s) g(s) ds = u(b) - u(a)`** for `0 ≤ a ≤ b`, across any change times. -/
theorem integral_epochLam_mul_epochRegG (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, epochLam lam c s * epochRegG lam mu psi c rho s
      = epochRegU lam mu psi c rho b - epochRegU lam mu psi c rho a :=
  integral_eq_of_hasDerivAt_off_countable_of_le _ _ hab (countable_range c)
    ((continuousOn_epochRegU h).mono fun _ hx => ha.trans hx.1)
    (fun _ hx => hasDerivAt_epochRegU h (ha.trans hx.1.1.le) fun i hi => hx.2 ⟨i, hi⟩)
    (intervalIntegrable_epochLam_mul_epochRegG h ha (ha.trans hab))

/-- `∫_a^b g = epochRegGTail a - epochRegGTail b` for `0 ≤ a ≤ b`. -/
theorem integral_epochRegG (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, epochRegG lam mu psi c rho s
      = epochRegGTail lam mu psi c rho a - epochRegGTail lam mu psi c rho b := by
  rw [integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => -epochRegGTail lam mu psi c rho t) _ hab
    (countable_range c) ((continuousOn_epochRegGTail h).neg.mono fun _ hx => ha.trans hx.1)
    (fun _ hx => hasDerivAt_epochRegGTail h (ha.trans hx.1.1.le) fun i hi => hx.2 ⟨i, hi⟩)
    (intervalIntegrable_epochRegG h ha (ha.trans hab))]
  ring

/-- **`u` is strictly increasing on `[0, ∞)`.** -/
theorem strictMonoOn_epochRegU : StrictMonoOn (epochRegU lam mu psi c rho) (Ici 0) := by
  intro a ha b hb hab
  rw [← sub_pos, ← integral_epochLam_mul_epochRegG h ha hab.le]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_epochLam_mul_epochRegG h ha hb)
    (fun x hx => mul_pos (h.lam_pos _) (epochRegG_pos h (le_trans ha hx.1.le))) hab

theorem epochRegU_nonneg (ht : 0 ≤ t) : 0 ≤ epochRegU lam mu psi c rho t := by
  rw [← epochRegU_zero h]
  exact (strictMonoOn_epochRegU h).monotoneOn self_mem_Ici ht ht

theorem epochRegU_pos (ht : 0 < t) : 0 < epochRegU lam mu psi c rho t := by
  rw [← epochRegU_zero h]
  exact strictMonoOn_epochRegU h self_mem_Ici ht.le ht

variable (hs : EpochSampled psi rho)
include hs

theorem tendsto_epochRegGTail : Tendsto (epochRegGTail lam mu psi c rho) atTop (𝓝 0) := by
  have h1 := (((tendsto_regI (h.regCK_last_pos hs)).comp
    (tendsto_atTop_add_const_right atTop (-epochStart c (Fin.last k)) tendsto_id)).const_mul
      (epochRegWt lam mu psi c rho (Fin.last k))).const_sub
        (epochRegTailStart lam mu psi c rho (Fin.last k))
  rw [epochRegTailStart_last, sub_self, ← epochRegTailStart_last] at h1
  refine h1.congr' ((eventually_ge_atTop (epochStart c (Fin.last k))).mono fun t ht => ?_)
  rw [epochRegGTail, epoch_eq_last fun i => (le_epochStart_last h.strictMono i).trans ht]
  rfl

private theorem integrableOn_epochRegG_last {M : ℝ} (hM : epochStart c (Fin.last k) ≤ M) :
    IntegrableOn (epochRegG lam mu psi c rho) (Ioi M) := by
  have h0 : 0 ≤ M := (epochStart_nonneg h.time_pos _).trans hM
  refine integrableOn_Ioi_deriv_of_nonneg (g := fun t => -epochRegGTail lam mu psi c rho t)
    (((continuousOn_epochRegGTail h).neg.mono (Ici_subset_Ici.2 h0)) M self_mem_Ici)
    (fun x hx => hasDerivAt_epochRegGTail h (h0.trans (mem_Ioi.1 hx).le) fun i =>
      (((le_epochStart_last h.strictMono i).trans hM).trans_lt hx).ne)
    (fun x hx => (epochRegG_pos h (h0.trans (mem_Ioi.1 hx).le)).le)
    (tendsto_epochRegGTail h hs).neg

/-- **`g` is integrable on `(t, ∞)`** for `t ≥ 0`, when some lineage can be sampled. -/
theorem integrableOn_epochRegG_Ioi (ht : 0 ≤ t) :
    IntegrableOn (epochRegG lam mu psi c rho) (Ioi t) := by
  have hM := le_max_left t (epochStart c (Fin.last k))
  rw [← Ioc_union_Ioi_eq_Ioi hM]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM).1
    (intervalIntegrable_epochRegG h ht (ht.trans hM))).union
      (integrableOn_epochRegG_last h hs (le_max_right _ _))

/-- **`∫_t^∞ g = epochRegGTail t`** for `t ≥ 0`, when some lineage can be sampled. -/
theorem integral_epochRegG_Ioi (ht : 0 ≤ t) :
    ∫ s in Ioi t, epochRegG lam mu psi c rho s = epochRegGTail lam mu psi c rho t := by
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi t
    (integrableOn_epochRegG_Ioi h hs ht) tendsto_id) ?_
  have h1 := (tendsto_epochRegGTail h hs).const_sub (epochRegGTail lam mu psi c rho t)
  rw [sub_zero] at h1
  exact h1.congr' ((eventually_ge_atTop t).mono fun b hb => (integral_epochRegG h ht hb).symm)

/-- `∫_t^∞ g` as a Lebesgue integral. -/
theorem lintegral_epochRegG_Ioi (ht : 0 ≤ t) :
    ∫⁻ s in Ioi t, ENNReal.ofReal (epochRegG lam mu psi c rho s)
      = ENNReal.ofReal (epochRegGTail lam mu psi c rho t) := by
  rw [← integral_epochRegG_Ioi h hs ht, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_epochRegG_Ioi h hs ht) (ae_restrict_of_forall_mem measurableSet_Ioi
      fun x hx => (epochRegG_pos h (ht.trans (mem_Ioi.1 hx).le)).le)]

/-- The tail integral of `g` is positive. -/
theorem epochRegGTail_pos (ht : 0 ≤ t) : 0 < epochRegGTail lam mu psi c rho t := by
  have h1 := integral_epochRegG h ht (lt_add_one t).le
  have h2 := intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_epochRegG h ht (by linarith : (0 : ℝ) ≤ t + 1))
    (fun x hx => epochRegG_pos h (ht.trans (mem_Ioo.1 hx).1.le)) (lt_add_one t)
  have h3 : 0 ≤ epochRegGTail lam mu psi c rho (t + 1) := by
    rw [← integral_epochRegG_Ioi h hs (by linarith)]
    exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      (epochRegG_pos h (by linarith [mem_Ioi.1 hx])).le
  linarith

end Integral

/-! ### Positive rates: the functions of `Epochs` -/

section Positive

variable (h : EpochRates lam mu psi c rho)
include h

theorem epochRegRho_eq_epochRho (j : Fin (k + 1)) :
    epochRegRho lam mu psi c rho j = epochRho lam mu psi c rho j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => rw [epochRegRho_succ, epochRho_succ, ih, regP0_eq_bdsP0 (h.c1_pos _).ne']

theorem epochRegWt_eq_epochWt (j : Fin (k + 1)) :
    epochRegWt lam mu psi c rho j = epochWt lam mu psi c rho j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [epochRegWt_succ, epochWt_succ, ih, epochRegRho_eq_epochRho h,
      regG_eq_bdsG (h.c1_pos _).ne']

/-- **For positive rates `p₀` is `epochP0`.** -/
theorem epochRegP0_eq_epochP0 : epochRegP0 lam mu psi c rho = epochP0 lam mu psi c rho := by
  funext t
  rw [epochRegP0, epochP0, epochRegRho_eq_epochRho h, regP0_eq_bdsP0 (h.c1_pos _).ne']

/-- **For positive rates `g` is `epochG`.** -/
theorem epochRegG_eq_epochG : epochRegG lam mu psi c rho = epochG lam mu psi c rho := by
  funext t
  rw [epochRegG, epochG, epochRegRho_eq_epochRho h, epochRegWt_eq_epochWt h,
    regG_eq_bdsG (h.c1_pos _).ne']

/-- **For positive rates `u` is `epochU`**, at ages `t ≥ 0`. -/
theorem epochRegU_eq_epochU (ht : 0 ≤ t) :
    epochRegU lam mu psi c rho t = epochU lam mu psi c rho t := by
  have h1 := integral_epochLam_mul_epochRegG h.toNonneg le_rfl ht
  rw [epochRegG_eq_epochG h, integral_epochLam_mul_epochG h le_rfl ht, epochU_zero h,
    epochRegU_zero h.toNonneg, sub_zero, sub_zero] at h1
  exact h1.symm

/-- **For positive rates the tail of `g` is `epochGTail`**, at ages `t ≥ 0`. -/
theorem epochRegGTail_eq_epochGTail (ht : 0 ≤ t) :
    epochRegGTail lam mu psi c rho t = epochGTail lam mu psi c rho t := by
  rw [← integral_epochRegG_Ioi h.toNonneg h.sampled ht, ← integral_epochG_Ioi h ht,
    epochRegG_eq_epochG h]

end Positive

/-! ### One epoch -/

section One

variable (lam mu psi : Fin 1 → ℝ) (c : Fin 0 → ℝ) (rho : ℝ)

/-- **With one epoch `p₀` is `regP0`.** -/
theorem epochRegP0_one : epochRegP0 lam mu psi c rho = regP0 (lam 0) (mu 0) (psi 0) rho := by
  funext t
  rw [epochRegP0, Subsingleton.elim (α := Fin 1) (epoch c t) 0, epochRegRho_zero,
    epochStart_zero, sub_zero]

/-- **With one epoch `g` is `regG`.** -/
theorem epochRegG_one : epochRegG lam mu psi c rho = regG (lam 0) (mu 0) (psi 0) rho := by
  funext t
  rw [epochRegG, Subsingleton.elim (α := Fin 1) (epoch c t) 0, epochRegRho_zero, epochStart_zero,
    sub_zero, epochRegWt_zero, one_mul]

/-- **With one epoch `u` is `regU`.** -/
theorem epochRegU_one : epochRegU lam mu psi c rho = regU (lam 0) (mu 0) (psi 0) rho := by
  funext t
  rw [epochRegU, Subsingleton.elim (α := Fin 1) (epoch c t) 0, epochRegRho_zero, epochStart_zero,
    sub_zero, epochRegWt_zero, one_mul, epochRegUStart_zero, zero_add]

end One

/-! ### The same rates in every epoch -/

section Const

variable {l m p : ℝ} (h : EpochRatesNonneg (fun _ => l) (fun _ => m) (fun _ => p) c rho)
include h

private theorem const_B (ht : 0 ≤ t) : regB l m p rho t ≠ 0 :=
  (regB_pos (h.lam_pos 0).le (h.psi_nonneg 0) h.rho_nonneg ht).ne'

private theorem epochRegRho_const (j : Fin (k + 1)) :
    epochRegRho (fun _ => l) (fun _ => m) (fun _ => p) c rho j
      = 1 - regP0 l m p rho (epochStart c j) := by
  induction j using Fin.induction with
  | zero =>
    rw [epochRegRho_zero, epochStart_zero, regP0_zero (h.lam_pos 0).ne']
    ring
  | succ i ih =>
    rw [epochRegRho_succ, ih, regP0_restart (h.lam_pos 0).ne'
      (const_B h (epochStart_nonneg h.time_pos _)), add_sub_cancel, epochStart_succ]

private theorem epochRegWt_const (j : Fin (k + 1)) :
    epochRegWt (fun _ => l) (fun _ => m) (fun _ => p) c rho j
      = 4 * regG l m p rho (epochStart c j) := by
  induction j using Fin.induction with
  | zero => rw [epochRegWt_zero, epochStart_zero, regG_zero]; norm_num
  | succ i ih =>
    rw [epochRegWt_succ, ih, epochRegRho_const h, mul_assoc, regG_restart (h.lam_pos 0).ne'
      (const_B h (epochStart_nonneg h.time_pos _)), add_sub_cancel, epochStart_succ]

/-- **With the same rates in every epoch `p₀` is `regP0`.** -/
theorem epochRegP0_const :
    epochRegP0 (fun _ => l) (fun _ => m) (fun _ => p) c rho = regP0 l m p rho := by
  funext t
  rw [epochRegP0, epochRegRho_const h, regP0_restart (h.lam_pos 0).ne'
    (const_B h (epochStart_nonneg h.time_pos _)), add_sub_cancel]

/-- **With the same rates in every epoch `g` is `regG`.** -/
theorem epochRegG_const :
    epochRegG (fun _ => l) (fun _ => m) (fun _ => p) c rho = regG l m p rho := by
  funext t
  rw [epochRegG, epochRegRho_const h, epochRegWt_const h, mul_assoc,
    regG_restart (h.lam_pos 0).ne' (const_B h (epochStart_nonneg h.time_pos _)), add_sub_cancel]

omit h in
/-- The hypotheses for one epoch, from those for the same rates in every epoch. -/
theorem EpochRatesNonneg.toOne
    (h : EpochRatesNonneg (fun _ : Fin (k + 1) => l) (fun _ => m) (fun _ => p) c rho) :
    EpochRatesNonneg (k := 0) (fun _ => l) (fun _ => m) (fun _ => p) Fin.elim0 rho :=
  ⟨fun _ => h.lam_pos 0, fun _ => h.mu_nonneg 0, fun _ => h.psi_nonneg 0,
    fun i => i.elim0, fun i => i.elim0, h.rho_nonneg, h.rho_le_one⟩

/-- **With the same rates in every epoch `u` is `regU`**, at ages `t ≥ 0`. -/
theorem epochRegU_const (ht : 0 ≤ t) :
    epochRegU (fun _ => l) (fun _ => m) (fun _ => p) c rho t = regU l m p rho t := by
  have h1 := integral_epochLam_mul_epochRegG h le_rfl ht
  have h2 := integral_epochLam_mul_epochRegG h.toOne le_rfl ht
  rw [epochRegU_zero h, sub_zero, epochRegG_const h] at h1
  rw [epochRegU_zero h.toOne, sub_zero, epochRegG_one, epochRegU_one] at h2
  exact h1.symm.trans h2

end Const

end PhyloLean
