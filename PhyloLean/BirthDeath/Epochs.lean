import PhyloLean.BirthDeath.Forward.FossilAgesRec
import PhyloLean.Coalescent.PopulationFunction
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The functions of the birth-death-sampling model with rates constant within epochs

Time is age: `0` is the present and ages increase into the past. There are `k` change times
`0 < c₀ < … < c_{k-1}` and `k + 1` epochs. Epoch `0` is `[0, c₀)`, epoch `i` is `[c_{i-1}, c_i)`
and epoch `k` is `[c_{k-1}, ∞)`. In epoch `i` a lineage branches at rate `λ_i`, dies at rate `μ_i`
and is sampled at rate `ψ_i`; a lineage at the present is sampled with probability `ρ`.

**Boundary convention.** A change time belongs to the older of the two epochs that meet there, as in
`SkylineCoalescent`: the epoch of the age `t` is `epoch c t`, the number of change times `≤ t`.

**Representation.** The rates are vectors `Fin (k + 1) → ℝ` and the change times a vector
`Fin k → ℝ`, as for the skyline. Each function at the age `t` is the closed form for constant rates
with the rates of the epoch of `t`, at the time `t - t_i` since the start `t_i` of the epoch
(`t₀ = 0`, `t_{i+1} = c_i`; `epochStart`), from a start value. Only the start values are defined by
recursion, from the present into the past. So the formula in an epoch holds by definition, a program
computes one table of start values, and continuity and the differential equations each follow from
one lemma about functions given by epoch (`continuousOn_epoch`, `hasDerivAt_epoch`).

With `p₀ = bdsP0`, `g = bdsG`, `G = bdsGTail` and `u = agesU` at the rates of epoch `i` and the
sampling probability `ρ_i`, the functions at `t = t_i + s` in epoch `i` are

* `epochP0 t = p₀(s)`, `ρ₀ = ρ`, `ρ_{i+1} = 1 - p₀(t_{i+1} - t_i)`;
* `epochG t = w_i g(s)`, `w₀ = 1`, `w_{i+1} = 4 w_i g(t_{i+1} - t_i)`;
* `epochU t = v_i + w_i u(s)`, `v₀ = 0`, `v_{i+1} = v_i + w_i u(t_{i+1} - t_i)`;
* `epochGTail t = w_i G(s) + q_i`, `q_k = 0`, `q_i = q_{i+1} + w_{i+1} G(0) - w_i G(t_{i+1} - t_i)`.

| Object | Meaning |
|---|---|
| `epochStart c i` | `t_i`, the age at which epoch `i` starts |
| `EpochRates lam mu psi c rho` | the rates are positive, `0 < c₀ < c₁ < …`, `0 ≤ ρ ≤ 1` |
| `epochLam`, `epochMu`, `epochPsi` | the rates as functions of age |
| `epochRho`, `epochWt`, `epochUStart`, `epochGRest` | the start values `ρ_i`, `w_i`, `v_i`, `q_i` |
| `epochP0` | the probability that a lineage at age `t` has no sampled descendant |
| `epochG` | the probability of one sampled descendant, at the present, up to a constant |
| `epochU` | `∫₀ᵗ λ(s) g(s) ds` |
| `epochGTail` | `∫_t^∞ g(s) ds` |

| Theorem | Statement |
|---|---|
| `epochP0_zero`, `epochG_zero`, `epochU_zero` | the values `1 - ρ`, `1/4`, `0` at the present |
| `epochRho_eq`, `epochWt_eq` | `ρ_i = 1 - p₀(t_i)`, `w_i = 4 g(t_i)` |
| `epochUStart_eq` | `v_i = u(t_i)` |
| `epochP0_eq`, `epochG_eq`, … | the formula on `[t_i, t_{i+1}]`, ends included |
| `continuousOn_epochP0`, … | continuity on `[0, ∞)` |
| `measurable_epochP0_comp`, … | joint measurability in the age and all the parameters |
| `epochP0_pos`, `epochP0_lt_one`, `epochG_pos` | `0 < p₀ < 1` for `t > 0`; `0 < g` for `t ≥ 0` |
| `epochRho_succ_mem` | `0 < ρ_i < 1` for `i ≥ 1` |
| `hasDerivAt_epochP0` | **`p₀' = μ(t) - (λ(t) + μ(t) + ψ(t)) p₀ + λ(t) p₀²`** off the `c_i` |
| `hasDerivAt_epochG` | **`g' = -(λ(t) + μ(t) + ψ(t)) g + 2 λ(t) p₀ g`** off the `c_i` |
| `hasDerivAt_epochU` | `u' = λ(t) g` off the `c_i` |
| `integral_epochLam_mul_epochG` | **`∫_a^b λ g = u(b) - u(a)`** for `0 ≤ a ≤ b` |
| `strictMonoOn_epochU` | `u` is strictly increasing on `[0, ∞)` |
| `integral_epochG_Ioi` | **`∫_t^∞ g = epochGTail t`** for `t ≥ 0` |
| `epochP0_one`, `epochG_one`, … | one epoch: the constant-rate functions |
| `bdsP0_restart`, `bdsG_restart`, … | the closed forms restarted at the age `a` |
| `epochP0_const`, `epochG_const`, … | the same rates in every epoch: the constant-rate functions |
-/

open Real MeasureTheory Set Filter Topology

namespace PhyloLean

variable {k : ℕ}

/-! ### Epochs -/

/-- The age at which each epoch starts: `0` for epoch `0`, `c i` for epoch `i + 1`. -/
def epochStart (c : Fin k → ℝ) : Fin (k + 1) → ℝ := Fin.cons 0 c

@[simp] theorem epochStart_zero (c : Fin k → ℝ) : epochStart c 0 = 0 := rfl

@[simp] theorem epochStart_succ (c : Fin k → ℝ) (i : Fin k) : epochStart c i.succ = c i := rfl

/-- The ages of epoch `j` with both ends: `[t_j, t_{j+1}]`, and `[t_k, ∞)` for the last. -/
def epochIcc (c : Fin k → ℝ) (j : Fin (k + 1)) : Set ℝ :=
  {t | epochStart c j ≤ t ∧ ∀ i : Fin k, j = i.castSucc → t ≤ c i}

section Epoch

variable {c : Fin k → ℝ} {t : ℝ}

theorem le_iff_lt_epoch (hc : StrictMono c) (i : Fin k) : c i ≤ t ↔ (i : ℕ) < epoch c t := by
  constructor
  · intro h
    by_contra hn
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun m => c m ≤ t := fun m hm =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hc.monotone (Finset.mem_Iic.1 hm)).trans h⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    exact hn this
  · intro h
    by_contra hn
    have hsub : (Finset.univ.filter fun m => c m ≤ t) ⊆ Finset.Iio i := fun m hm =>
      Finset.mem_Iio.2 (lt_of_not_ge fun him =>
        hn ((hc.monotone him).trans (Finset.mem_filter.1 hm).2))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    exact absurd h (not_lt.2 this)

theorem epoch_eq_of_iff (hc : StrictMono c) {j : Fin (k + 1)}
    (h : ∀ i : Fin k, c i ≤ t ↔ (i : ℕ) < j) : epoch c t = j := by
  have h' := fun i => (le_iff_lt_epoch (t := t) hc i).symm.trans (h i)
  have h1 := (epoch c t).2
  have h2 := j.2
  refine Fin.ext (le_antisymm ?_ ?_)
  · by_contra hn
    have := (h' ⟨j, by omega⟩).1 (by simpa using hn)
    simp at this
  · by_contra hn
    have := (h' ⟨epoch c t, by omega⟩).2 (by simpa using hn)
    simp at this

theorem epoch_start (hc : StrictMono c) (hc0 : ∀ i, 0 < c i) (j : Fin (k + 1)) :
    epoch c (epochStart c j) = j := by
  refine epoch_eq_of_iff hc fun i => ?_
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
  · simpa using hc0 i
  · rw [epochStart_succ, hc.le_iff_le, Fin.val_succ, Fin.le_def, Nat.lt_succ_iff]

theorem epochStart_castSucc_lt (hc : StrictMono c) (hc0 : ∀ i, 0 < c i) (i : Fin k) :
    epochStart c i.castSucc < c i := by
  rcases Fin.eq_zero_or_eq_succ i.castSucc with h | ⟨m, h⟩
  · rw [h]; exact hc0 i
  · rw [h, epochStart_succ]
    refine hc (Fin.lt_def.2 ?_)
    have := congrArg Fin.val h
    simp at this
    omega

theorem epochStart_nonneg (hc0 : ∀ i, 0 < c i) (j : Fin (k + 1)) : 0 ≤ epochStart c j := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
  · exact le_rfl
  · exact (hc0 m).le

theorem le_epochStart_last (hc : StrictMono c) (i : Fin k) : c i ≤ epochStart c (Fin.last k) := by
  rcases Fin.eq_zero_or_eq_succ (Fin.last k) with h | ⟨m, h⟩
  · have h1 : k = 0 := congrArg Fin.val h
    exact absurd i.2 (by omega)
  · rw [h, epochStart_succ]
    refine hc.monotone (Fin.le_def.2 ?_)
    have h1 : k = m + 1 := congrArg Fin.val h
    have := i.2
    omega

theorem epochStart_epoch_le (hc : StrictMono c) (ht : 0 ≤ t) : epochStart c (epoch c t) ≤ t := by
  rcases Fin.eq_zero_or_eq_succ (epoch c t) with h | ⟨m, h⟩
  · rw [h]; exact ht
  · rw [h, epochStart_succ, le_iff_lt_epoch hc, h]
    simp

/-- An age is in its own epoch. -/
theorem mem_epochIcc (hc : StrictMono c) (ht : 0 ≤ t) : t ∈ epochIcc c (epoch c t) := by
  refine ⟨epochStart_epoch_le hc ht, fun i hi => le_of_not_ge fun h => ?_⟩
  have := (le_iff_lt_epoch hc i).1 h
  rw [hi] at this
  simp at this

/-- An age of `[t_j, t_{j+1}]` is in epoch `j`, or is the change time at its older end. -/
theorem epoch_of_mem_epochIcc (hc : StrictMono c) {j : Fin (k + 1)} (h : t ∈ epochIcc c j) :
    epoch c t = j ∨ ∃ i : Fin k, j = i.castSucc ∧ t = c i := by
  by_cases hex : ∃ i : Fin k, j = i.castSucc ∧ t = c i
  · exact Or.inr hex
  refine Or.inl (epoch_eq_of_iff hc fun m => ⟨fun hm => ?_, fun hm => ?_⟩)
  · by_contra hn
    have hj : j = (⟨j, by omega⟩ : Fin k).castSucc := rfl
    have h1 := h.2 _ hj
    have h2 : c ⟨j, by omega⟩ ≤ c m := hc.monotone (Fin.le_def.2 (not_lt.1 hn))
    exact hex ⟨_, hj, le_antisymm h1 (h2.trans hm)⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · simp at hm
    · refine le_trans (hc.monotone (Fin.le_def.2 ?_)) h.1
      simpa [Nat.lt_succ_iff] using hm

theorem isClosed_epochIcc (c : Fin k → ℝ) (j : Fin (k + 1)) : IsClosed (epochIcc c j) := by
  have : epochIcc c j = Ici (epochStart c j) ∩ ⋂ i : Fin k, ⋂ _ : j = i.castSucc, Iic (c i) := by
    ext t; simp [epochIcc]
  rw [this]
  exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_Iic)

/-! ### Functions given by epoch -/

/-- A function given by epoch whose pieces agree at the change times is its `j`-th piece on
`[t_j, t_{j+1}]`, both ends included. -/
theorem epoch_piece_eq (hc : StrictMono c) {F : Fin (k + 1) → ℝ → ℝ}
    (hm : ∀ i : Fin k, F i.castSucc (c i) = F i.succ (c i)) {j : Fin (k + 1)}
    (h : t ∈ epochIcc c j) : F (epoch c t) t = F j t := by
  rcases epoch_of_mem_epochIcc hc h with h | ⟨i, rfl, rfl⟩
  · rw [h]
  · have : epoch c (c i) = i.succ := epoch_eq_of_iff hc fun m => by
      rw [hc.le_iff_le, Fin.val_succ, Fin.le_def, Nat.lt_succ_iff]
    rw [this, hm]

/-- **A function given by epoch is continuous on `[0, ∞)`** when each piece is continuous from the
start of its epoch on and the pieces agree at the change times. -/
theorem continuousOn_epoch (hc : StrictMono c) {F : Fin (k + 1) → ℝ → ℝ}
    (hF : ∀ j, ContinuousOn (F j) (Ici (epochStart c j)))
    (hm : ∀ i : Fin k, F i.castSucc (c i) = F i.succ (c i)) :
    ContinuousOn (fun t => F (epoch c t) t) (Ici 0) := by
  refine ((locallyFinite_of_finite (epochIcc c)).continuousOn_iUnion (isClosed_epochIcc c)
    fun j => ?_).mono fun t ht => mem_iUnion.2 ⟨_, mem_epochIcc hc ht⟩
  have hs : epochIcc c j ⊆ Ici (epochStart c j) := fun t ht => ht.1
  exact ((hF j).mono hs).congr fun t ht => epoch_piece_eq hc hm ht

/-- Away from the change times a function given by epoch has the derivative of its piece. -/
theorem hasDerivAt_epoch {F : Fin (k + 1) → ℝ → ℝ} {d : ℝ} (ht : ∀ i, c i ≠ t)
    (h : HasDerivAt (F (epoch c t)) d t) : HasDerivAt (fun t => F (epoch c t) t) d t :=
  h.congr_of_eventuallyEq ((epoch_eventuallyEq ht).mono fun s hs => by
    simp only at hs ⊢; rw [hs])

end Epoch

/-! ### The functions -/

section Defs

variable (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ)

/-- The hypotheses on the arguments: positive rates, increasing positive change times, and a
sampling probability at the present in `[0, 1]`. -/
structure EpochRates : Prop where
  lam_pos : ∀ i, 0 < lam i
  mu_pos : ∀ i, 0 < mu i
  psi_pos : ∀ i, 0 < psi i
  strictMono : StrictMono c
  time_pos : ∀ i, 0 < c i
  rho_nonneg : 0 ≤ rho
  rho_le_one : rho ≤ 1

/-- The birth rate at the age `t`. -/
noncomputable def epochLam (t : ℝ) : ℝ := lam (epoch c t)

/-- The death rate at the age `t`. -/
noncomputable def epochMu (t : ℝ) : ℝ := mu (epoch c t)

/-- The sampling rate at the age `t`. -/
noncomputable def epochPsi (t : ℝ) : ℝ := psi (epoch c t)

/-- `ρ_i`, the probability that a lineage at the start of epoch `i` has a sampled descendant:
`ρ₀ = ρ`, `ρ_{i+1} = 1 - p₀(t_{i+1} - t_i)` with the rates of epoch `i`. -/
noncomputable def epochRho (j : Fin (k + 1)) : ℝ :=
  Fin.induction (motive := fun _ => ℝ) rho (fun i r =>
    1 - bdsP0 (lam i.castSucc) (mu i.castSucc) (psi i.castSucc) r
      (c i - epochStart c i.castSucc)) j

/-- `w_i = 4 g(t_i)`: `w₀ = 1`, `w_{i+1} = 4 w_i g(t_{i+1} - t_i)` with the rates of epoch `i`. -/
noncomputable def epochWt (j : Fin (k + 1)) : ℝ :=
  Fin.induction (motive := fun _ => ℝ) 1 (fun i w =>
    4 * (w * bdsG (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
      (epochRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc))) j

/-- `v_i = u(t_i)`: `v₀ = 0`, `v_{i+1} = v_i + w_i u(t_{i+1} - t_i)` with the rates of epoch `i`. -/
noncomputable def epochUStart (j : Fin (k + 1)) : ℝ :=
  Fin.induction (motive := fun _ => ℝ) 0 (fun i v =>
    v + epochWt lam mu psi c rho i.castSucc *
      agesU (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
        (epochRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc)) j

/-- `q_i`, what is added in epoch `i` to the tail integral of its own closed form: `q_k = 0`,
`q_i = q_{i+1} + w_{i+1} G(0) - w_i G(t_{i+1} - t_i)`, the first `G` with the rates of epoch `i + 1`
and the second with those of epoch `i`. -/
noncomputable def epochGRest (j : Fin (k + 1)) : ℝ :=
  Fin.reverseInduction (motive := fun _ => ℝ) 0 (fun i q =>
    q + epochWt lam mu psi c rho i.succ *
        bdsGTail (lam i.succ) (mu i.succ) (psi i.succ) (epochRho lam mu psi c rho i.succ) 0
      - epochWt lam mu psi c rho i.castSucc *
        bdsGTail (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
          (epochRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc)) j

/-- `p₀` by epoch: the probability that a lineage at the age `t` has no sampled descendant. -/
noncomputable def epochP0 (t : ℝ) : ℝ :=
  bdsP0 (lam (epoch c t)) (mu (epoch c t)) (psi (epoch c t))
    (epochRho lam mu psi c rho (epoch c t)) (t - epochStart c (epoch c t))

/-- `g` by epoch: the probability that a lineage at the age `t` has exactly one sampled descendant,
sampled at the present, up to a constant factor (`g(0) = 1/4`). -/
noncomputable def epochG (t : ℝ) : ℝ :=
  epochWt lam mu psi c rho (epoch c t) *
    bdsG (lam (epoch c t)) (mu (epoch c t)) (psi (epoch c t))
      (epochRho lam mu psi c rho (epoch c t)) (t - epochStart c (epoch c t))

/-- `u(t) = ∫₀ᵗ λ(s) g(s) ds` by epoch (`integral_epochLam_mul_epochG`). -/
noncomputable def epochU (t : ℝ) : ℝ :=
  epochUStart lam mu psi c rho (epoch c t) + epochWt lam mu psi c rho (epoch c t) *
    agesU (lam (epoch c t)) (mu (epoch c t)) (psi (epoch c t))
      (epochRho lam mu psi c rho (epoch c t)) (t - epochStart c (epoch c t))

/-- `∫_t^∞ g(s) ds` by epoch (`integral_epochG_Ioi`). -/
noncomputable def epochGTail (t : ℝ) : ℝ :=
  epochWt lam mu psi c rho (epoch c t) *
    bdsGTail (lam (epoch c t)) (mu (epoch c t)) (psi (epoch c t))
      (epochRho lam mu psi c rho (epoch c t)) (t - epochStart c (epoch c t))
    + epochGRest lam mu psi c rho (epoch c t)

@[simp] theorem epochRho_zero : epochRho lam mu psi c rho 0 = rho := rfl

theorem epochRho_succ (i : Fin k) : epochRho lam mu psi c rho i.succ =
    1 - bdsP0 (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
      (epochRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc) := rfl

@[simp] theorem epochWt_zero : epochWt lam mu psi c rho 0 = 1 := rfl

theorem epochWt_succ (i : Fin k) : epochWt lam mu psi c rho i.succ =
    4 * (epochWt lam mu psi c rho i.castSucc *
      bdsG (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
        (epochRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc)) := rfl

@[simp] theorem epochUStart_zero : epochUStart lam mu psi c rho 0 = 0 := rfl

theorem epochUStart_succ (i : Fin k) : epochUStart lam mu psi c rho i.succ =
    epochUStart lam mu psi c rho i.castSucc + epochWt lam mu psi c rho i.castSucc *
      agesU (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
        (epochRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc) := rfl

@[simp] theorem epochGRest_last : epochGRest lam mu psi c rho (Fin.last k) = 0 := by
  simp [epochGRest]

theorem epochGRest_castSucc (i : Fin k) : epochGRest lam mu psi c rho i.castSucc =
    epochGRest lam mu psi c rho i.succ + epochWt lam mu psi c rho i.succ *
        bdsGTail (lam i.succ) (mu i.succ) (psi i.succ) (epochRho lam mu psi c rho i.succ) 0
      - epochWt lam mu psi c rho i.castSucc *
        bdsGTail (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
          (epochRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc) := by
  simp [epochGRest]

end Defs

/-! ### The start values -/

variable {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho t : ℝ}

namespace EpochRates

theorem c1_pos (h : EpochRates lam mu psi c rho) (j : Fin (k + 1)) :
    0 < bdsC1 (lam j) (mu j) (psi j) := bdsC1_pos (h.lam_pos j) (h.psi_pos j)

theorem dur_pos (h : EpochRates lam mu psi c rho) (i : Fin k) :
    0 < c i - epochStart c i.castSucc :=
  sub_pos.2 (epochStart_castSucc_lt h.strictMono h.time_pos i)

/-- Every start value `ρ_i` is a probability. -/
theorem epochRho_mem (h : EpochRates lam mu psi c rho) (j : Fin (k + 1)) :
    0 ≤ epochRho lam mu psi c rho j ∧ epochRho lam mu psi c rho j ≤ 1 := by
  induction j using Fin.induction with
  | zero => exact ⟨h.rho_nonneg, h.rho_le_one⟩
  | succ i ih =>
    have h1 := bdsP0_lt_one (mu := mu i.castSucc) (h.lam_pos i.castSucc) (h.psi_pos i.castSucc)
      ih.1 (h.dur_pos i)
    have h2 := bdsP0_pos (h.lam_pos i.castSucc) (h.mu_pos _) (h.psi_pos _).le ih.2 (h.c1_pos _)
      (bdsC2_gt (h.lam_pos _) (h.psi_pos _) ih.1) (h.dur_pos i)
    rw [epochRho_succ]
    constructor <;> linarith

theorem c2_gt (h : EpochRates lam mu psi c rho) (j : Fin (k + 1)) :
    -1 < bdsC2 (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) :=
  bdsC2_gt (h.lam_pos j) (h.psi_pos j) (h.epochRho_mem j).1

theorem sub_nonneg (h : EpochRates lam mu psi c rho) (ht : 0 ≤ t) :
    0 ≤ t - epochStart c (epoch c t) := _root_.sub_nonneg.2 (epochStart_epoch_le h.strictMono ht)

end EpochRates

/-- **The start values of the older epochs are in `(0, 1)`**, also for `ρ = 0` and `ρ = 1`. -/
theorem epochRho_succ_mem (h : EpochRates lam mu psi c rho) (i : Fin k) :
    epochRho lam mu psi c rho i.succ ∈ Ioo (0 : ℝ) 1 := by
  have hr := h.epochRho_mem i.castSucc
  have h1 := bdsP0_lt_one (mu := mu i.castSucc) (h.lam_pos i.castSucc) (h.psi_pos i.castSucc)
    hr.1 (h.dur_pos i)
  have h2 := bdsP0_pos (h.lam_pos i.castSucc) (h.mu_pos _) (h.psi_pos _).le hr.2 (h.c1_pos _)
    (h.c2_gt _) (h.dur_pos i)
  rw [epochRho_succ]
  constructor <;> linarith

theorem epochWt_pos (h : EpochRates lam mu psi c rho) (j : Fin (k + 1)) :
    0 < epochWt lam mu psi c rho j := by
  induction j using Fin.induction with
  | zero => exact one_pos
  | succ i ih =>
    have := bdsG_pos (h.c1_pos _) (h.c2_gt i.castSucc) (h.dur_pos i).le
    rw [epochWt_succ]
    positivity

/-! ### The pieces agree at the change times -/

section Match

variable (h : EpochRates lam mu psi c rho)
include h

private theorem p0_match (i : Fin k) :
    (fun (j : Fin (k + 1)) t => bdsP0 (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j)
      (t - epochStart c j)) i.castSucc (c i)
    = bdsP0 (lam i.succ) (mu i.succ) (psi i.succ) (epochRho lam mu psi c rho i.succ)
      (c i - epochStart c i.succ) := by
  simp only
  rw [epochStart_succ, sub_self, bdsP0_zero (h.lam_pos _).ne' (h.c1_pos _).ne', epochRho_succ]
  ring

omit h in
private theorem g_match (i : Fin k) :
    epochWt lam mu psi c rho i.castSucc * bdsG (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
      (epochRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc)
    = epochWt lam mu psi c rho i.succ * bdsG (lam i.succ) (mu i.succ) (psi i.succ)
      (epochRho lam mu psi c rho i.succ) (c i - epochStart c i.succ) := by
  rw [epochStart_succ, sub_self, bdsG_zero, epochWt_succ]
  ring

omit h in
private theorem u_match (i : Fin k) :
    epochUStart lam mu psi c rho i.castSucc + epochWt lam mu psi c rho i.castSucc *
      agesU (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
        (epochRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc)
    = epochUStart lam mu psi c rho i.succ + epochWt lam mu psi c rho i.succ *
      agesU (lam i.succ) (mu i.succ) (psi i.succ)
        (epochRho lam mu psi c rho i.succ) (c i - epochStart c i.succ) := by
  rw [epochStart_succ, sub_self, agesU_zero, epochUStart_succ]
  ring

omit h in
private theorem gTail_match (i : Fin k) :
    epochWt lam mu psi c rho i.castSucc *
      bdsGTail (lam i.castSucc) (mu i.castSucc) (psi i.castSucc)
        (epochRho lam mu psi c rho i.castSucc) (c i - epochStart c i.castSucc)
      + epochGRest lam mu psi c rho i.castSucc
    = epochWt lam mu psi c rho i.succ * bdsGTail (lam i.succ) (mu i.succ) (psi i.succ)
        (epochRho lam mu psi c rho i.succ) (c i - epochStart c i.succ)
      + epochGRest lam mu psi c rho i.succ := by
  rw [epochStart_succ, sub_self, epochGRest_castSucc]
  ring

/-- `p₀` on `[t_j, t_{j+1}]`, both ends included. -/
theorem epochP0_eq {j : Fin (k + 1)} (ht : t ∈ epochIcc c j) : epochP0 lam mu psi c rho t =
    bdsP0 (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) (t - epochStart c j) :=
  epoch_piece_eq h.strictMono (F := fun j t => bdsP0 (lam j) (mu j) (psi j)
    (epochRho lam mu psi c rho j) (t - epochStart c j)) (p0_match h) ht

/-- `g` on `[t_j, t_{j+1}]`, both ends included. -/
theorem epochG_eq {j : Fin (k + 1)} (ht : t ∈ epochIcc c j) : epochG lam mu psi c rho t =
    epochWt lam mu psi c rho j *
      bdsG (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) (t - epochStart c j) :=
  epoch_piece_eq h.strictMono (F := fun j t => epochWt lam mu psi c rho j *
    bdsG (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) (t - epochStart c j)) g_match ht

/-- `u` on `[t_j, t_{j+1}]`, both ends included. -/
theorem epochU_eq {j : Fin (k + 1)} (ht : t ∈ epochIcc c j) : epochU lam mu psi c rho t =
    epochUStart lam mu psi c rho j + epochWt lam mu psi c rho j *
      agesU (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) (t - epochStart c j) :=
  epoch_piece_eq h.strictMono (F := fun j t => epochUStart lam mu psi c rho j +
    epochWt lam mu psi c rho j *
      agesU (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) (t - epochStart c j)) u_match ht

/-- The tail integral on `[t_j, t_{j+1}]`, both ends included. -/
theorem epochGTail_eq {j : Fin (k + 1)} (ht : t ∈ epochIcc c j) : epochGTail lam mu psi c rho t =
    epochWt lam mu psi c rho j *
      bdsGTail (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) (t - epochStart c j)
      + epochGRest lam mu psi c rho j :=
  epoch_piece_eq h.strictMono (F := fun j t => epochWt lam mu psi c rho j *
    bdsGTail (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) (t - epochStart c j)
      + epochGRest lam mu psi c rho j) gTail_match ht

/-- `ρ_j = 1 - p₀(t_j)`. -/
theorem epochRho_eq (j : Fin (k + 1)) :
    epochRho lam mu psi c rho j = 1 - epochP0 lam mu psi c rho (epochStart c j) := by
  rw [epochP0, epoch_start h.strictMono h.time_pos, sub_self,
    bdsP0_zero (h.lam_pos _).ne' (h.c1_pos _).ne']
  ring

/-- `w_j = 4 g(t_j)`. -/
theorem epochWt_eq (j : Fin (k + 1)) :
    epochWt lam mu psi c rho j = 4 * epochG lam mu psi c rho (epochStart c j) := by
  rw [epochG, epoch_start h.strictMono h.time_pos, sub_self, bdsG_zero]
  ring

/-- `v_j = u(t_j)`. -/
theorem epochUStart_eq (j : Fin (k + 1)) :
    epochUStart lam mu psi c rho j = epochU lam mu psi c rho (epochStart c j) := by
  rw [epochU, epoch_start h.strictMono h.time_pos, sub_self, agesU_zero]
  ring

/-! ### Values at the present -/

theorem epochP0_zero : epochP0 lam mu psi c rho 0 = 1 - rho := by
  have := epochRho_eq h 0
  rw [epochRho_zero, epochStart_zero] at this
  linarith

theorem epochG_zero : epochG lam mu psi c rho 0 = 1 / 4 := by
  have := epochWt_eq h 0
  rw [epochWt_zero, epochStart_zero] at this
  linarith

theorem epochU_zero : epochU lam mu psi c rho 0 = 0 := by
  have := epochUStart_eq h 0
  rw [epochUStart_zero, epochStart_zero] at this
  exact this.symm

/-! ### The equations -/

/-- **The equation for `p₀`** at every age `t ≥ 0` that is not a change time. -/
theorem hasDerivAt_epochP0 (ht : 0 ≤ t) (hct : ∀ i, c i ≠ t) :
    HasDerivAt (epochP0 lam mu psi c rho)
      (epochMu mu c t - (epochLam lam c t + epochMu mu c t + epochPsi psi c t) *
        epochP0 lam mu psi c rho t + epochLam lam c t * epochP0 lam mu psi c rho t ^ 2) t :=
  hasDerivAt_epoch (F := fun j t => bdsP0 (lam j) (mu j) (psi j)
    (epochRho lam mu psi c rho j) (t - epochStart c j)) hct
    ((hasDerivAt_bdsP0 (mul_pos (h.lam_pos _) (h.psi_pos _)).le (h.lam_pos _).ne'
      (bdsB_pos (h.c1_pos _) (h.c2_gt _) (h.sub_nonneg ht)).ne').comp_sub_const _ _)

/-- **The equation for `g`** at every age `t ≥ 0` that is not a change time. -/
theorem hasDerivAt_epochG (ht : 0 ≤ t) (hct : ∀ i, c i ≠ t) :
    HasDerivAt (epochG lam mu psi c rho)
      (-(epochLam lam c t + epochMu mu c t + epochPsi psi c t) * epochG lam mu psi c rho t
        + 2 * epochLam lam c t * epochP0 lam mu psi c rho t * epochG lam mu psi c rho t) t := by
  refine hasDerivAt_epoch (F := fun j t => epochWt lam mu psi c rho j *
    bdsG (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) (t - epochStart c j)) hct
    ((((hasDerivAt_bdsG (h.lam_pos _).ne'
      (bdsB_pos (h.c1_pos _) (h.c2_gt _) (h.sub_nonneg ht)).ne').comp_sub_const _ _).const_mul
        _).congr_deriv ?_)
  unfold epochG epochP0 epochLam epochMu epochPsi
  ring

/-- **`u' = λ g`** at every age `t ≥ 0` that is not a change time. -/
theorem hasDerivAt_epochU (ht : 0 ≤ t) (hct : ∀ i, c i ≠ t) :
    HasDerivAt (epochU lam mu psi c rho) (epochLam lam c t * epochG lam mu psi c rho t) t := by
  have h1 := (hasDerivAt_bdsGTail (h.c1_pos (epoch c t)) (h.c2_gt (epoch c t))
    (h.sub_nonneg ht)).comp_sub_const t (epochStart c (epoch c t))
  refine hasDerivAt_epoch (F := fun j t => epochUStart lam mu psi c rho j +
    epochWt lam mu psi c rho j *
      agesU (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) (t - epochStart c j)) hct ?_
  refine ((((h1.const_add (bdsGTail (lam (epoch c t)) (mu (epoch c t)) (psi (epoch c t))
    (epochRho lam mu psi c rho (epoch c t)) 0)).const_mul (lam (epoch c t))).const_mul
      (epochWt lam mu psi c rho (epoch c t))).const_add
        (epochUStart lam mu psi c rho (epoch c t))).congr_deriv ?_
  unfold epochG epochLam
  ring

/-- `-epochGTail` has the derivative `g` at every age `t ≥ 0` that is not a change time. -/
theorem hasDerivAt_epochGTail (ht : 0 ≤ t) (hct : ∀ i, c i ≠ t) :
    HasDerivAt (fun t => -epochGTail lam mu psi c rho t) (epochG lam mu psi c rho t) t := by
  have h1 := (hasDerivAt_bdsGTail (h.c1_pos (epoch c t)) (h.c2_gt (epoch c t))
    (h.sub_nonneg ht)).comp_sub_const t (epochStart c (epoch c t))
  refine hasDerivAt_epoch (F := fun j t => -(epochWt lam mu psi c rho j *
    bdsGTail (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) (t - epochStart c j)
      + epochGRest lam mu psi c rho j)) hct ?_
  refine ((h1.const_mul (epochWt lam mu psi c rho (epoch c t))).sub_const
    (epochGRest lam mu psi c rho (epoch c t))).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
  simp only
  ring

/-! ### Continuity -/

/-- **`p₀` is continuous on `[0, ∞)`**, change times included. -/
theorem continuousOn_epochP0 : ContinuousOn (epochP0 lam mu psi c rho) (Ici 0) :=
  continuousOn_epoch h.strictMono (F := fun j t => bdsP0 (lam j) (mu j) (psi j)
    (epochRho lam mu psi c rho j) (t - epochStart c j))
    (fun _ _ ht => ((hasDerivAt_bdsP0 (mul_pos (h.lam_pos _) (h.psi_pos _)).le (h.lam_pos _).ne'
      (bdsB_pos (h.c1_pos _) (h.c2_gt _) (_root_.sub_nonneg.2 ht)).ne').comp_sub_const
        _ _).continuousAt.continuousWithinAt) (p0_match h)

/-- **`g` is continuous on `[0, ∞)`**, change times included. -/
theorem continuousOn_epochG : ContinuousOn (epochG lam mu psi c rho) (Ici 0) :=
  continuousOn_epoch h.strictMono (F := fun j t => epochWt lam mu psi c rho j *
    bdsG (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) (t - epochStart c j))
    (fun _ _ ht => (((hasDerivAt_bdsG (h.lam_pos _).ne'
      (bdsB_pos (h.c1_pos _) (h.c2_gt _) (_root_.sub_nonneg.2 ht)).ne').comp_sub_const
        _ _).const_mul _).continuousAt.continuousWithinAt) g_match

private theorem continuousOn_bdsGTail_sub (j : Fin (k + 1)) :
    ContinuousOn (fun t => bdsGTail (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j)
      (t - epochStart c j)) (Ici (epochStart c j)) := fun t ht => by
  have := ((hasDerivAt_bdsGTail (h.c1_pos j) (h.c2_gt j)
    (_root_.sub_nonneg.2 ht)).comp_sub_const t (epochStart c j)).continuousAt.neg
  refine (this.congr (Eventually.of_forall fun s => ?_)).continuousWithinAt
  simp

/-- **`u` is continuous on `[0, ∞)`**, change times included. -/
theorem continuousOn_epochU : ContinuousOn (epochU lam mu psi c rho) (Ici 0) :=
  continuousOn_epoch h.strictMono (F := fun j t => epochUStart lam mu psi c rho j +
    epochWt lam mu psi c rho j *
      agesU (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) (t - epochStart c j))
    (fun j => continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_const.sub (continuousOn_bdsGTail_sub h j))))) u_match

theorem continuousOn_epochGTail : ContinuousOn (epochGTail lam mu psi c rho) (Ici 0) :=
  continuousOn_epoch h.strictMono (F := fun j t => epochWt lam mu psi c rho j *
    bdsGTail (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) (t - epochStart c j)
      + epochGRest lam mu psi c rho j)
    (fun j => (continuousOn_const.mul (continuousOn_bdsGTail_sub h j)).add continuousOn_const)
    gTail_match

/-! ### Bounds -/

/-- **`p₀ > 0`** above the present. -/
theorem epochP0_pos (ht : 0 < t) : 0 < epochP0 lam mu psi c rho t := by
  rcases (epochStart_epoch_le h.strictMono ht.le).eq_or_lt with he | hlt
  · rcases Fin.eq_zero_or_eq_succ (epoch c t) with h0 | ⟨i, hi⟩
    · rw [h0, epochStart_zero] at he; exact absurd he ht.ne
    · have := (epochRho_succ_mem h i).2
      rw [← hi, epochRho_eq h, he] at this
      linarith
  · exact bdsP0_pos (h.lam_pos _) (h.mu_pos _) (h.psi_pos _).le (h.epochRho_mem _).2 (h.c1_pos _)
      (h.c2_gt _) (sub_pos.2 hlt)

/-- **`p₀ < 1`** above the present. -/
theorem epochP0_lt_one (ht : 0 < t) : epochP0 lam mu psi c rho t < 1 := by
  rcases (epochStart_epoch_le h.strictMono ht.le).eq_or_lt with he | hlt
  · rcases Fin.eq_zero_or_eq_succ (epoch c t) with h0 | ⟨i, hi⟩
    · rw [h0, epochStart_zero] at he; exact absurd he ht.ne
    · have := (epochRho_succ_mem h i).1
      rw [← hi, epochRho_eq h, he] at this
      linarith
  · exact bdsP0_lt_one (h.lam_pos _) (h.psi_pos _) (h.epochRho_mem _).1 (sub_pos.2 hlt)

theorem epochP0_mem_Icc (ht : 0 ≤ t) : epochP0 lam mu psi c rho t ∈ Icc (0 : ℝ) 1 := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [epochP0_zero h]
    exact ⟨by linarith [h.rho_le_one], by linarith [h.rho_nonneg]⟩
  · exact ⟨(epochP0_pos h ht).le, (epochP0_lt_one h ht).le⟩

/-- **`g > 0`** at every age. -/
theorem epochG_pos (ht : 0 ≤ t) : 0 < epochG lam mu psi c rho t :=
  mul_pos (epochWt_pos h _) (bdsG_pos (h.c1_pos _) (h.c2_gt _) (h.sub_nonneg ht))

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

theorem measurable_epochLam (lam : Fin (k + 1) → ℝ) (c : Fin k → ℝ) :
    Measurable (epochLam lam c) := (measurable_of_countable lam).comp (measurable_epoch c)

theorem measurable_epochMu (mu : Fin (k + 1) → ℝ) (c : Fin k → ℝ) :
    Measurable (epochMu mu c) := measurable_epochLam mu c

theorem measurable_epochPsi (psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) :
    Measurable (epochPsi psi c) := measurable_epochLam psi c

variable {lamF muF psiF : Φ → Fin (k + 1) → ℝ} {cF : Φ → Fin k → ℝ} {rhoF f : Φ → ℝ}
  (hl : Measurable lamF) (hm : Measurable muF) (hp : Measurable psiF) (hc : Measurable cF)
  (hr : Measurable rhoF) (hf : Measurable f)

private theorem measurable_epochStart_comp {cF : Φ → Fin k → ℝ} (hc : Measurable cF)
    (j : Fin (k + 1)) : Measurable fun x => epochStart (cF x) j := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · exact measurable_const
  · exact (measurable_pi_apply i).comp hc

private theorem measurable_epoch_comp {cF : Φ → Fin k → ℝ} {f : Φ → ℝ} (hc : Measurable cF)
    (hf : Measurable f) : Measurable fun x => epoch (cF x) (f x) :=
  (measurable_epoch_param k).comp (hc.prodMk hf)

private theorem measurable_bdsGTail_comp {L M P Q f : Φ → ℝ}
    (hL : Measurable L) (hM : Measurable M) (hP : Measurable P) (hQ : Measurable Q)
    (hf : Measurable f) : Measurable fun a => bdsGTail (L a) (M a) (P a) (Q a) (f a) := by
  unfold bdsGTail bdsC2 bdsC1
  fun_prop

include hl hm hp hc hr

theorem measurable_epochRho_comp (j : Fin (k + 1)) :
    Measurable fun x => epochRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j := by
  induction j using Fin.induction with
  | zero => exact hr
  | succ i ih =>
    simp only [epochRho_succ]
    exact measurable_const.sub (measurable_bdsP0_comp ((measurable_pi_apply _).comp hl)
      ((measurable_pi_apply _).comp hm) ((measurable_pi_apply _).comp hp) ih
      (((measurable_pi_apply i).comp hc).sub (measurable_epochStart_comp hc _)))

theorem measurable_epochWt_comp (j : Fin (k + 1)) :
    Measurable fun x => epochWt (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j := by
  induction j using Fin.induction with
  | zero => exact measurable_const
  | succ i ih =>
    simp only [epochWt_succ]
    exact (ih.mul (measurable_bdsG_comp ((measurable_pi_apply _).comp hl)
      ((measurable_pi_apply _).comp hm) ((measurable_pi_apply _).comp hp)
      (measurable_epochRho_comp hl hm hp hc hr _)
      (((measurable_pi_apply i).comp hc).sub (measurable_epochStart_comp hc _)))).const_mul _

private theorem measurable_gTail_piece {f : Φ → ℝ} (hf : Measurable f) (j : Fin (k + 1)) :
    Measurable fun x => bdsGTail (lamF x j) (muF x j) (psiF x j)
      (epochRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j) (f x) :=
  measurable_bdsGTail_comp ((measurable_pi_apply _).comp hl) ((measurable_pi_apply _).comp hm)
    ((measurable_pi_apply _).comp hp) (measurable_epochRho_comp hl hm hp hc hr _) hf

private theorem measurable_agesU_piece {f : Φ → ℝ} (hf : Measurable f) (j : Fin (k + 1)) :
    Measurable fun x => agesU (lamF x j) (muF x j) (psiF x j)
      (epochRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j) (f x) :=
  ((measurable_pi_apply j).comp hl).mul
    ((measurable_gTail_piece hl hm hp hc hr measurable_const j).sub
      (measurable_gTail_piece hl hm hp hc hr hf j))

theorem measurable_epochUStart_comp (j : Fin (k + 1)) :
    Measurable fun x => epochUStart (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j := by
  induction j using Fin.induction with
  | zero => exact measurable_const
  | succ i ih =>
    simp only [epochUStart_succ]
    exact ih.add ((measurable_epochWt_comp hl hm hp hc hr _).mul
      (measurable_agesU_piece hl hm hp hc hr
        (((measurable_pi_apply i).comp hc).sub (measurable_epochStart_comp hc _)) _))

theorem measurable_epochGRest_comp (j : Fin (k + 1)) :
    Measurable fun x => epochGRest (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j := by
  induction j using Fin.reverseInduction with
  | last => simp only [epochGRest_last]; exact measurable_const
  | cast i ih =>
    simp only [epochGRest_castSucc]
    exact (ih.add ((measurable_epochWt_comp hl hm hp hc hr _).mul
      (measurable_gTail_piece hl hm hp hc hr measurable_const _))).sub
      ((measurable_epochWt_comp hl hm hp hc hr _).mul (measurable_gTail_piece hl hm hp hc hr
        (((measurable_pi_apply i).comp hc).sub (measurable_epochStart_comp hc _)) _))

include hf

/-- `p₀` is jointly measurable in the age and all the parameters. -/
theorem measurable_epochP0_comp :
    Measurable fun x => epochP0 (lamF x) (muF x) (psiF x) (cF x) (rhoF x) (f x) :=
  measurable_select (measurable_epoch_comp hc hf)
    (f := fun j x => bdsP0 (lamF x j) (muF x j) (psiF x j)
      (epochRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j) (f x - epochStart (cF x) j))
    fun _ => measurable_bdsP0_comp ((measurable_pi_apply _).comp hl)
      ((measurable_pi_apply _).comp hm) ((measurable_pi_apply _).comp hp)
      (measurable_epochRho_comp hl hm hp hc hr _) (hf.sub (measurable_epochStart_comp hc _))

/-- `g` is jointly measurable in the age and all the parameters. -/
theorem measurable_epochG_comp :
    Measurable fun x => epochG (lamF x) (muF x) (psiF x) (cF x) (rhoF x) (f x) :=
  measurable_select (measurable_epoch_comp hc hf)
    (f := fun j x => epochWt (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j *
      bdsG (lamF x j) (muF x j) (psiF x j)
        (epochRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j) (f x - epochStart (cF x) j))
    fun _ => (measurable_epochWt_comp hl hm hp hc hr _).mul
      (measurable_bdsG_comp ((measurable_pi_apply _).comp hl)
        ((measurable_pi_apply _).comp hm) ((measurable_pi_apply _).comp hp)
        (measurable_epochRho_comp hl hm hp hc hr _) (hf.sub (measurable_epochStart_comp hc _)))

/-- `u` is jointly measurable in the age and all the parameters. -/
theorem measurable_epochU_comp :
    Measurable fun x => epochU (lamF x) (muF x) (psiF x) (cF x) (rhoF x) (f x) :=
  measurable_select (measurable_epoch_comp hc hf)
    (f := fun j x => epochUStart (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j +
      epochWt (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j *
      agesU (lamF x j) (muF x j) (psiF x j)
        (epochRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j) (f x - epochStart (cF x) j))
    fun _ => (measurable_epochUStart_comp hl hm hp hc hr _).add
      ((measurable_epochWt_comp hl hm hp hc hr _).mul
        (measurable_agesU_piece hl hm hp hc hr (hf.sub (measurable_epochStart_comp hc _)) _))

/-- The tail integral of `g` is jointly measurable in the age and all the parameters. -/
theorem measurable_epochGTail_comp :
    Measurable fun x => epochGTail (lamF x) (muF x) (psiF x) (cF x) (rhoF x) (f x) :=
  measurable_select (measurable_epoch_comp hc hf)
    (f := fun j x => epochWt (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j *
      bdsGTail (lamF x j) (muF x j) (psiF x j)
        (epochRho (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j) (f x - epochStart (cF x) j)
      + epochGRest (lamF x) (muF x) (psiF x) (cF x) (rhoF x) j)
    fun _ => ((measurable_epochWt_comp hl hm hp hc hr _).mul
      (measurable_gTail_piece hl hm hp hc hr (hf.sub (measurable_epochStart_comp hc _)) _)).add
      (measurable_epochGRest_comp hl hm hp hc hr _)

end Measurable

section MeasurableAge

variable (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ)

theorem measurable_epochP0 : Measurable (epochP0 lam mu psi c rho) :=
  measurable_epochP0_comp measurable_const measurable_const measurable_const measurable_const
    measurable_const measurable_id

theorem measurable_epochG : Measurable (epochG lam mu psi c rho) :=
  measurable_epochG_comp measurable_const measurable_const measurable_const measurable_const
    measurable_const measurable_id

theorem measurable_epochU : Measurable (epochU lam mu psi c rho) :=
  measurable_epochU_comp measurable_const measurable_const measurable_const measurable_const
    measurable_const measurable_id

theorem measurable_epochGTail : Measurable (epochGTail lam mu psi c rho) :=
  measurable_epochGTail_comp measurable_const measurable_const measurable_const measurable_const
    measurable_const measurable_id

end MeasurableAge

/-! ### Integrals across the change times -/

section Integral

variable (h : EpochRates lam mu psi c rho) {a b : ℝ}
include h

theorem intervalIntegrable_epochG (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (epochG lam mu psi c rho) volume a b := by
  have hs : uIcc a b ⊆ Ici 0 := fun _ hx => (le_min ha hb).trans hx.1
  exact ((continuousOn_epochG h).mono hs).intervalIntegrable

theorem intervalIntegrable_epochLam_mul_epochG (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s => epochLam lam c s * epochG lam mu psi c rho s) volume a b := by
  have h1 : IntervalIntegrable (epochLam lam c) volume a b := by
    refine (intervalIntegrable_const (c := ∑ j, |lam j|)).mono_fun
      (measurable_epochLam lam c).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    have h0 : ∀ j ∈ Finset.univ, 0 ≤ |lam j| := fun j _ => abs_nonneg _
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg h0)]
    exact Finset.single_le_sum h0 (Finset.mem_univ (epoch c s))
  have hs : uIcc a b ⊆ Ici 0 := fun _ hx => (le_min ha hb).trans hx.1
  exact h1.mul_continuousOn ((continuousOn_epochG h).mono hs)

/-- **`∫_a^b λ(s) g(s) ds = u(b) - u(a)`** for `0 ≤ a ≤ b`, across any change times. -/
theorem integral_epochLam_mul_epochG (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, epochLam lam c s * epochG lam mu psi c rho s
      = epochU lam mu psi c rho b - epochU lam mu psi c rho a :=
  integral_eq_of_hasDerivAt_off_countable_of_le _ _ hab (countable_range c)
    ((continuousOn_epochU h).mono fun _ hx => ha.trans hx.1)
    (fun _ hx => hasDerivAt_epochU h (ha.trans hx.1.1.le) fun i hi => hx.2 ⟨i, hi⟩)
    (intervalIntegrable_epochLam_mul_epochG h ha (ha.trans hab))

/-- `∫_a^b g = epochGTail a - epochGTail b` for `0 ≤ a ≤ b`, across any change times. -/
theorem integral_epochG (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, epochG lam mu psi c rho s
      = epochGTail lam mu psi c rho a - epochGTail lam mu psi c rho b := by
  rw [integral_eq_of_hasDerivAt_off_countable_of_le (fun t => -epochGTail lam mu psi c rho t) _ hab
    (countable_range c) ((continuousOn_epochGTail h).neg.mono fun _ hx => ha.trans hx.1)
    (fun _ hx => hasDerivAt_epochGTail h (ha.trans hx.1.1.le) fun i hi => hx.2 ⟨i, hi⟩)
    (intervalIntegrable_epochG h ha (ha.trans hab))]
  ring

/-- **`u` is strictly increasing on `[0, ∞)`.** -/
theorem strictMonoOn_epochU : StrictMonoOn (epochU lam mu psi c rho) (Ici 0) := by
  intro a ha b hb hab
  rw [← sub_pos, ← integral_epochLam_mul_epochG h ha hab.le]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_epochLam_mul_epochG h ha hb)
    (fun x hx => mul_pos (h.lam_pos _) (epochG_pos h (le_trans ha hx.1.le))) hab

theorem epochU_nonneg (ht : 0 ≤ t) : 0 ≤ epochU lam mu psi c rho t := by
  rw [← epochU_zero h]
  exact (strictMonoOn_epochU h).monotoneOn self_mem_Ici ht ht

theorem tendsto_epochGTail : Tendsto (epochGTail lam mu psi c rho) atTop (𝓝 0) := by
  have h1 := ((tendsto_bdsGTail (h.c1_pos (Fin.last k)) (h.c2_gt _)).comp
    (tendsto_atTop_add_const_right atTop (-epochStart c (Fin.last k)) tendsto_id)).const_mul
      (epochWt lam mu psi c rho (Fin.last k))
  rw [mul_zero] at h1
  refine h1.congr' ((eventually_ge_atTop (epochStart c (Fin.last k))).mono fun t ht => ?_)
  rw [epochGTail, epoch_eq_last fun i => (le_epochStart_last h.strictMono i).trans ht,
    epochGRest_last, add_zero]
  rfl

private theorem integrableOn_epochG_last {M : ℝ} (hM : epochStart c (Fin.last k) ≤ M) :
    IntegrableOn (epochG lam mu psi c rho) (Ioi M) := by
  have h0 : 0 ≤ M := (epochStart_nonneg h.time_pos _).trans hM
  refine integrableOn_Ioi_deriv_of_nonneg (g := fun t => -epochGTail lam mu psi c rho t)
    (((continuousOn_epochGTail h).neg.mono (Ici_subset_Ici.2 h0)) M self_mem_Ici)
    (fun x hx => hasDerivAt_epochGTail h (h0.trans (mem_Ioi.1 hx).le) fun i =>
      (((le_epochStart_last h.strictMono i).trans hM).trans_lt hx).ne)
    (fun x hx => (epochG_pos h (h0.trans (mem_Ioi.1 hx).le)).le) (tendsto_epochGTail h).neg

/-- **`g` is integrable on `(t, ∞)`** for `t ≥ 0`. -/
theorem integrableOn_epochG_Ioi (ht : 0 ≤ t) :
    IntegrableOn (epochG lam mu psi c rho) (Ioi t) := by
  have hM := le_max_left t (epochStart c (Fin.last k))
  rw [← Ioc_union_Ioi_eq_Ioi hM]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM).1
    (intervalIntegrable_epochG h ht (ht.trans hM))).union
      (integrableOn_epochG_last h (le_max_right _ _))

/-- **`∫_t^∞ g = epochGTail t`** for `t ≥ 0`. -/
theorem integral_epochG_Ioi (ht : 0 ≤ t) :
    ∫ s in Ioi t, epochG lam mu psi c rho s = epochGTail lam mu psi c rho t := by
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi t
    (integrableOn_epochG_Ioi h ht) tendsto_id) ?_
  have h1 := (tendsto_epochGTail h).const_sub (epochGTail lam mu psi c rho t)
  rw [sub_zero] at h1
  exact h1.congr' ((eventually_ge_atTop t).mono fun b hb => (integral_epochG h ht hb).symm)

/-- The tail integral of `g` is positive. -/
theorem epochGTail_pos (ht : 0 ≤ t) : 0 < epochGTail lam mu psi c rho t := by
  have h1 := integral_epochG h ht (lt_add_one t).le
  have h2 := intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_epochG h ht (by linarith : (0 : ℝ) ≤ t + 1))
    (fun x hx => epochG_pos h (ht.trans (mem_Ioo.1 hx).1.le)) (lt_add_one t)
  have h3 : 0 ≤ epochGTail lam mu psi c rho (t + 1) := by
    rw [← integral_epochG_Ioi h (by linarith)]
    exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      (epochG_pos h (by linarith [mem_Ioi.1 hx])).le
  linarith

end Integral

/-! ### One epoch -/

section One

variable (lam mu psi : Fin 1 → ℝ) (c : Fin 0 → ℝ) (rho : ℝ)

/-- **With one epoch `p₀` is the constant-rate `bdsP0`.** -/
theorem epochP0_one : epochP0 lam mu psi c rho = bdsP0 (lam 0) (mu 0) (psi 0) rho := by
  funext t
  rw [epochP0, Subsingleton.elim (α := Fin 1) (epoch c t) 0, epochRho_zero, epochStart_zero,
    sub_zero]

/-- **With one epoch `g` is the constant-rate `bdsG`.** -/
theorem epochG_one : epochG lam mu psi c rho = bdsG (lam 0) (mu 0) (psi 0) rho := by
  funext t
  rw [epochG, Subsingleton.elim (α := Fin 1) (epoch c t) 0, epochRho_zero, epochStart_zero,
    sub_zero, epochWt_zero, one_mul]

/-- **With one epoch `u` is the constant-rate `agesU`.** -/
theorem epochU_one : epochU lam mu psi c rho = agesU (lam 0) (mu 0) (psi 0) rho := by
  funext t
  rw [epochU, Subsingleton.elim (α := Fin 1) (epoch c t) 0, epochRho_zero, epochStart_zero,
    sub_zero, epochWt_zero, one_mul, epochUStart_zero, zero_add]

/-- **With one epoch the tail integral is the constant-rate `bdsGTail`.** -/
theorem epochGTail_one : epochGTail lam mu psi c rho = bdsGTail (lam 0) (mu 0) (psi 0) rho := by
  funext t
  have : epochGRest lam mu psi c rho 0 = 0 := epochGRest_last lam mu psi c rho
  rw [epochGTail, Subsingleton.elim (α := Fin 1) (epoch c t) 0, epochRho_zero, epochStart_zero,
    sub_zero, epochWt_zero, one_mul, this, add_zero]

end One

/-! ### The closed forms restarted at an age -/

section Restart

variable {l m p r : ℝ} (hl : 0 < l) (hp : 0 < p) {a : ℝ}
  (hB : bdsB l m p r a ≠ 0)
include hl hp hB

/-- The constant `c₂` of the closed form restarted at the age `a`. -/
private theorem bdsC2_restart :
    bdsC1 l m p * bdsC2 l m p (1 - bdsP0 l m p r a) * bdsB l m p r a = 2 * bdsB' l m p r a := by
  rw [bdsC1_mul_bdsC2 hl hp, bdsP0]
  field_simp
  ring

private theorem add_restart : (1 + bdsC2 l m p (1 - bdsP0 l m p r a)) * bdsB l m p r a
    = 2 * (exp (bdsC1 l m p * a / 2) * (1 + bdsC2 l m p r)) := by
  have hc := (bdsC1_pos (mu := m) hl hp).ne'
  refine mul_left_cancel₀ hc ?_
  have := bdsC2_restart (m := m) hl hp hB
  have e1 : bdsB l m p r a = exp (-(bdsC1 l m p * a / 2)) * (1 - bdsC2 l m p r)
    + exp (bdsC1 l m p * a / 2) * (1 + bdsC2 l m p r) := rfl
  have e2 : bdsB' l m p r a = bdsC1 l m p / 2 * (exp (bdsC1 l m p * a / 2) * (1 + bdsC2 l m p r)
    - exp (-(bdsC1 l m p * a / 2)) * (1 - bdsC2 l m p r)) := rfl
  linear_combination this + bdsC1 l m p * e1 + 2 * e2

private theorem sub_restart : (1 - bdsC2 l m p (1 - bdsP0 l m p r a)) * bdsB l m p r a
    = 2 * (exp (-(bdsC1 l m p * a / 2)) * (1 - bdsC2 l m p r)) := by
  have := add_restart (m := m) hl hp hB
  have e1 : bdsB l m p r a = exp (-(bdsC1 l m p * a / 2)) * (1 - bdsC2 l m p r)
    + exp (bdsC1 l m p * a / 2) * (1 + bdsC2 l m p r) := rfl
  linear_combination 2 * e1 - this

private theorem bdsB_restart (s : ℝ) :
    bdsB l m p (1 - bdsP0 l m p r a) s * bdsB l m p r a = 2 * bdsB l m p r (a + s) := by
  have h1 := add_restart (m := m) hl hp hB
  have h2 := sub_restart (m := m) hl hp hB
  have e1 : exp (bdsC1 l m p * (a + s) / 2)
      = exp (bdsC1 l m p * a / 2) * exp (bdsC1 l m p * s / 2) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : exp (-(bdsC1 l m p * (a + s) / 2))
      = exp (-(bdsC1 l m p * a / 2)) * exp (-(bdsC1 l m p * s / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [show bdsB l m p r (a + s) = exp (-(bdsC1 l m p * (a + s) / 2)) * (1 - bdsC2 l m p r)
    + exp (bdsC1 l m p * (a + s) / 2) * (1 + bdsC2 l m p r) from rfl, e1, e2,
    show bdsB l m p (1 - bdsP0 l m p r a) s = exp (-(bdsC1 l m p * s / 2)) *
      (1 - bdsC2 l m p (1 - bdsP0 l m p r a)) + exp (bdsC1 l m p * s / 2) *
      (1 + bdsC2 l m p (1 - bdsP0 l m p r a)) from rfl]
  linear_combination exp (-(bdsC1 l m p * s / 2)) * h2 + exp (bdsC1 l m p * s / 2) * h1

private theorem bdsB'_restart (s : ℝ) :
    bdsB' l m p (1 - bdsP0 l m p r a) s * bdsB l m p r a = 2 * bdsB' l m p r (a + s) := by
  have h1 := add_restart (m := m) hl hp hB
  have h2 := sub_restart (m := m) hl hp hB
  have e1 : exp (bdsC1 l m p * (a + s) / 2)
      = exp (bdsC1 l m p * a / 2) * exp (bdsC1 l m p * s / 2) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : exp (-(bdsC1 l m p * (a + s) / 2))
      = exp (-(bdsC1 l m p * a / 2)) * exp (-(bdsC1 l m p * s / 2)) := by
    rw [← Real.exp_add]; ring_nf
  unfold bdsB'
  rw [e1, e2]
  linear_combination bdsC1 l m p / 2 *
    (exp (bdsC1 l m p * s / 2) * h1 - exp (-(bdsC1 l m p * s / 2)) * h2)

/-- **`p₀` restarted**: from the sampling probability `1 - p₀(a)`, after the time `s`, it is
`p₀(a + s)`. -/
theorem bdsP0_restart (s : ℝ) :
    bdsP0 l m p (1 - bdsP0 l m p r a) s = bdsP0 l m p r (a + s) := by
  have h1 : bdsB l m p (1 - bdsP0 l m p r a) s = 2 * bdsB l m p r (a + s) / bdsB l m p r a :=
    (eq_div_iff hB).2 (bdsB_restart hl hp hB s)
  have h2 : bdsB' l m p (1 - bdsP0 l m p r a) s = 2 * bdsB' l m p r (a + s) / bdsB l m p r a :=
    (eq_div_iff hB).2 (bdsB'_restart hl hp hB s)
  have h3 : bdsB' l m p (1 - bdsP0 l m p r a) s / bdsB l m p (1 - bdsP0 l m p r a) s
      = bdsB' l m p r (a + s) / bdsB l m p r (a + s) := by
    rw [h1, h2, div_div_div_cancel_right₀ hB, mul_div_mul_left _ _ two_ne_zero]
  rw [show bdsP0 l m p (1 - bdsP0 l m p r a) s = (l + m + p - 2 * (bdsB' l m p
    (1 - bdsP0 l m p r a) s / bdsB l m p (1 - bdsP0 l m p r a) s)) / (2 * l) from rfl, h3]
  rfl

/-- **`g` restarted**: `4 g(a)` times the restarted `g` is `g(a + s)`. -/
theorem bdsG_restart (s : ℝ) :
    4 * (bdsG l m p r a * bdsG l m p (1 - bdsP0 l m p r a) s) = bdsG l m p r (a + s) := by
  have h1 : bdsB l m p (1 - bdsP0 l m p r a) s = 2 * bdsB l m p r (a + s) / bdsB l m p r a :=
    (eq_div_iff hB).2 (bdsB_restart hl hp hB s)
  unfold bdsG
  rw [h1, div_pow, mul_pow, one_div_div]
  field_simp
  ring

/-- **The tail integral restarted**: `4 g(a)` times the restarted tail is the tail at `a + s`. -/
theorem bdsGTail_restart (s : ℝ) :
    4 * (bdsG l m p r a * bdsGTail l m p (1 - bdsP0 l m p r a) s) = bdsGTail l m p r (a + s) := by
  have h1 : 1 + bdsC2 l m p (1 - bdsP0 l m p r a)
      = 2 * (exp (bdsC1 l m p * a / 2) * (1 + bdsC2 l m p r)) / bdsB l m p r a :=
    (eq_div_iff hB).2 (add_restart hl hp hB)
  have h2 : bdsB l m p (1 - bdsP0 l m p r a) s = 2 * bdsB l m p r (a + s) / bdsB l m p r a :=
    (eq_div_iff hB).2 (bdsB_restart hl hp hB s)
  have e1 : exp (bdsC1 l m p * (a + s) / 2)
      = exp (bdsC1 l m p * a / 2) * exp (bdsC1 l m p * s / 2) := by
    rw [← Real.exp_add]; ring_nf
  have e2 := (Real.exp_pos (bdsC1 l m p * a / 2)).ne'
  have e3 := (Real.exp_pos (bdsC1 l m p * s / 2)).ne'
  unfold bdsGTail bdsG
  rw [← bdsB_mul_exp, ← bdsB_mul_exp, h1, h2, e1]
  have h4 : bdsC1 l m p * (2 * (exp (bdsC1 l m p * a / 2) * (1 + bdsC2 l m p r)) / bdsB l m p r a) *
      (exp (bdsC1 l m p * s / 2) * (2 * bdsB l m p r (a + s) / bdsB l m p r a))
      = 4 * (bdsC1 l m p * (1 + bdsC2 l m p r) *
        (exp (bdsC1 l m p * a / 2) * exp (bdsC1 l m p * s / 2) * bdsB l m p r (a + s)))
        / bdsB l m p r a ^ 2 := by
    field_simp
    ring
  rw [h4, one_div_div]
  generalize bdsC1 l m p * (1 + bdsC2 l m p r) *
    (exp (bdsC1 l m p * a / 2) * exp (bdsC1 l m p * s / 2) * bdsB l m p r (a + s)) = X
  rw [← mul_assoc, ← mul_div_assoc, mul_assoc 4, one_div_mul_cancel (pow_ne_zero 2 hB), mul_one,
    div_mul_eq_div_div, div_self (by norm_num : (4 : ℝ) ≠ 0)]

/-- **`u` restarted**: `u(a)` plus `4 g(a)` times the restarted `u` is `u(a + s)`. -/
theorem agesU_restart (s : ℝ) :
    agesU l m p r a + 4 * (bdsG l m p r a * agesU l m p (1 - bdsP0 l m p r a) s)
      = agesU l m p r (a + s) := by
  have h1 := bdsGTail_restart (m := m) hl hp hB 0
  have h2 := bdsGTail_restart (m := m) hl hp hB s
  rw [add_zero] at h1
  unfold agesU
  linear_combination l * h1 - l * h2

end Restart

/-! ### The same rates in every epoch -/

section Const

variable {l m p : ℝ} (h : EpochRates (fun _ => l) (fun _ => m) (fun _ => p) c rho)
include h

private theorem const_B (ht : 0 ≤ t) : bdsB l m p rho t ≠ 0 :=
  (bdsB_pos (h.c1_pos 0) (h.c2_gt 0) ht).ne'

private theorem epochRho_const (j : Fin (k + 1)) :
    epochRho (fun _ => l) (fun _ => m) (fun _ => p) c rho j
      = 1 - bdsP0 l m p rho (epochStart c j) := by
  induction j using Fin.induction with
  | zero =>
    rw [epochRho_zero, epochStart_zero, bdsP0_zero (h.lam_pos 0).ne' (h.c1_pos 0).ne']
    ring
  | succ i ih =>
    rw [epochRho_succ, ih, bdsP0_restart (h.lam_pos 0) (h.psi_pos 0)
      (const_B h (epochStart_nonneg h.time_pos _)), add_sub_cancel, epochStart_succ]

private theorem epochWt_const (j : Fin (k + 1)) :
    epochWt (fun _ => l) (fun _ => m) (fun _ => p) c rho j
      = 4 * bdsG l m p rho (epochStart c j) := by
  induction j using Fin.induction with
  | zero => rw [epochWt_zero, epochStart_zero, bdsG_zero]; norm_num
  | succ i ih =>
    rw [epochWt_succ, ih, epochRho_const h, mul_assoc, bdsG_restart (h.lam_pos 0) (h.psi_pos 0)
      (const_B h (epochStart_nonneg h.time_pos _)), add_sub_cancel, epochStart_succ]

private theorem epochUStart_const (j : Fin (k + 1)) :
    epochUStart (fun _ => l) (fun _ => m) (fun _ => p) c rho j
      = agesU l m p rho (epochStart c j) := by
  induction j using Fin.induction with
  | zero => rw [epochUStart_zero, epochStart_zero, agesU_zero]
  | succ i ih =>
    rw [epochUStart_succ, ih, epochRho_const h, epochWt_const h, mul_assoc,
      agesU_restart (h.lam_pos 0) (h.psi_pos 0)
      (const_B h (epochStart_nonneg h.time_pos _)), add_sub_cancel, epochStart_succ]

private theorem epochGRest_const (j : Fin (k + 1)) :
    epochGRest (fun _ => l) (fun _ => m) (fun _ => p) c rho j = 0 := by
  induction j using Fin.reverseInduction with
  | last => exact epochGRest_last _ _ _ _ _
  | cast i ih =>
    have h1 := const_B h (epochStart_nonneg h.time_pos i.succ)
    have h2 := const_B h (epochStart_nonneg h.time_pos i.castSucc)
    rw [epochGRest_castSucc, ih, epochRho_const h, epochRho_const h, epochWt_const h,
      epochWt_const h, mul_assoc, mul_assoc, bdsGTail_restart (h.lam_pos 0) (h.psi_pos 0) h1,
      bdsGTail_restart (h.lam_pos 0) (h.psi_pos 0) h2, add_sub_cancel, epochStart_succ, add_zero]
    ring

/-- **With the same rates in every epoch `p₀` is the constant-rate `bdsP0`.** -/
theorem epochP0_const (t : ℝ) :
    epochP0 (fun _ => l) (fun _ => m) (fun _ => p) c rho t = bdsP0 l m p rho t := by
  rw [epochP0, epochRho_const h, bdsP0_restart (h.lam_pos 0) (h.psi_pos 0)
    (const_B h (epochStart_nonneg h.time_pos _)), add_sub_cancel]

/-- **With the same rates in every epoch `g` is the constant-rate `bdsG`.** -/
theorem epochG_const (t : ℝ) :
    epochG (fun _ => l) (fun _ => m) (fun _ => p) c rho t = bdsG l m p rho t := by
  rw [epochG, epochRho_const h, epochWt_const h, mul_assoc,
    bdsG_restart (h.lam_pos 0) (h.psi_pos 0)
    (const_B h (epochStart_nonneg h.time_pos _)), add_sub_cancel]

/-- **With the same rates in every epoch `u` is the constant-rate `agesU`.** -/
theorem epochU_const (t : ℝ) :
    epochU (fun _ => l) (fun _ => m) (fun _ => p) c rho t = agesU l m p rho t := by
  rw [epochU, epochRho_const h, epochWt_const h, epochUStart_const h, mul_assoc,
    agesU_restart (h.lam_pos 0) (h.psi_pos 0)
    (const_B h (epochStart_nonneg h.time_pos _)), add_sub_cancel]

/-- **With the same rates in every epoch the tail integral is the constant-rate `bdsGTail`.** -/
theorem epochGTail_const (t : ℝ) :
    epochGTail (fun _ => l) (fun _ => m) (fun _ => p) c rho t = bdsGTail l m p rho t := by
  rw [epochGTail, epochRho_const h, epochWt_const h, epochGRest_const h, mul_assoc,
    bdsGTail_restart (h.lam_pos 0) (h.psi_pos 0)
    (const_B h (epochStart_nonneg h.time_pos _)), add_sub_cancel, add_zero]

end Const

end PhyloLean
