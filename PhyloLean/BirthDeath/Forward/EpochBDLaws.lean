import PhyloLean.BirthDeath.Forward.BDOfAge
import PhyloLean.BirthDeath.Forward.EpochNonnegLaws

/-!
# The birth-death priors with rates by epoch, all taxa at the present

The birth-death prior on time-trees whose taxa are all at the present, with the birth rate, the
death rate and the serial sampling rate constant within epochs, given the origin, given the root
age, and given the taxa only, the origin integrated out under the improper uniform prior. The
serial sampling rates are `0` or more in every epoch. **With all of them `0` these are the
birth-death priors with rate shifts**, and with one epoch, or the same rates in every epoch, they
are `bdPrior`, `bdRootPrior` and `bdTaxaPrior`, the laws of PhyloSpec's `BirthDeath`
(`epochBdPrior_one`, …), for every `μ ≥ 0`, `λ = μ` and `λ < μ` included.

They are on `TimeTree ι`, the space of those laws, and they are the fossilized laws with every
sampling age `0`, carried to the trees with no sampled ancestor (`epochRegSaPrior_zero`, …), so with
positive rates those of `EpochSampledAncestors` and `EpochFBDGivenAges` (`epochSaPrior_zero`, …).

**Each law is normalised.** Given the origin `T` the node heights are independent with the density
`λ g / u(T)` on `(0, T)`; given the root age `R` the same below `R`; given the taxa only the
normaliser is `Z = ∫₀^∞ g u^{n-1}`, which is the sum `epochBdTaxaNorm` over the epochs. It is
finite as soon as some lineage can be sampled, whatever the signs of `λ_i - μ_i`: with `ρ > 0`
the integral over the oldest epoch converges, like `∫ 1/t²` when `λ_k = μ_k` and `ψ_k = 0`.

**Hypotheses.** `EpochRatesNonneg`: `λ_i > 0`, `μ_i ≥ 0`, `ψ_i ≥ 0`, increasing positive change
times, `0 ≤ ρ ≤ 1`. `EpochSampled`, `ρ > 0` or `ψ_i > 0` somewhere, is for the law given the taxa
only. The identities with the fossilized laws and with the constant-rate laws need `ρ > 0`, without
which there is no taxon at the present. The weight `g(T) u(T)^{n-1}` of the origin is not derived
here from a process with rates by epoch.

| Object | Meaning |
|---|---|
| `epochBdPrior`, `epochBdRootPrior` | **the laws given the origin, given the root age** |
| `epochBdTaxaPrior` | **the law given the taxa only** |
| `epochBdTaxaNorm n` | `∑ⱼ (u(t_{j+1})ⁿ - u(t_j)ⁿ) / (n λ_j)`, the last term to `u(∞)` |
| `epochBdTaxaDens` | the density given the taxa only |

| Theorem | Statement |
|---|---|
| `isProbabilityMeasure_epochBdPrior`, `…RootPrior` | **probability measures** |
| `isProbabilityMeasure_epochBdTaxaPrior` | **a probability measure** |
| `lintegral_epochBdTaxaPrior` | the law given the taxa only is the mixture over the origin |
| `bdTaxaNormOf_epoch` | **`∫₀^∞ g u^{n-1} = epochBdTaxaNorm n`** |
| `epochBdTaxaPrior_eq_withDensity` | **its density, in closed form** |
| `epochRegSaPrior_zero`, `epochRegSaRootPrior_zero` | **the fossilized laws, every age `0`** |
| `epochRegFbdAgesLaw_zero` | **the same, the origin integrated out** |
| `epochSaPrior_zero`, `epochSaRootPrior_zero` | the existing laws, for positive rates |
| `epochFbdAgesLaw_zero` | the same, the origin integrated out |
| `epochBdPrior_one`, `epochBdRootPrior_one` | **one epoch: `bdPrior`, `bdRootPrior`** |
| `epochBdTaxaPrior_one` | **one epoch: `bdTaxaPrior`** |
| `epochBdPrior_const`, `epochBdRootPrior_const` | **equal rates: the same two laws** |
| `epochBdTaxaPrior_const` | **equal rates: `bdTaxaPrior`** |
-/

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The laws -/

section Defs

variable (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ)

/-- **The birth-death prior given the origin `T`, rates by epoch**, all taxa at the present. -/
noncomputable def epochBdPrior [Nonempty ι] (T : ℝ) : Measure (TimeTree ι) :=
  bdPriorOf (epochLam lam c) (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho) T

/-- **The birth-death prior given the root age `R`, rates by epoch**, all taxa at the present. -/
noncomputable def epochBdRootPrior [Nonempty ι] (R : ℝ) : Measure (TimeTree ι) :=
  bdRootPriorOf (epochLam lam c) (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho) R

/-- **The birth-death prior given the taxa only, the origin integrated out, rates by epoch**, all
taxa at the present. -/
noncomputable def epochBdTaxaPrior [Nonempty ι] : Measure (TimeTree ι) :=
  bdTaxaPriorOf (epochLam lam c) (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho)

/-- **The normaliser given `n` taxa only**: the sum over the epochs of
`(u(t_{j+1})ⁿ - u(t_j)ⁿ) / (n λ_j)`, the last one to `u(∞)`. -/
noncomputable def epochBdTaxaNorm (n : ℕ) : ℝ :=
  ∑ i : Fin k, (epochRegUStart lam mu psi c rho i.succ ^ n
      - epochRegUStart lam mu psi c rho i.castSucc ^ n) / (n * lam i.castSucc)
    + (epochRegUInf lam mu psi c rho ^ n
      - epochRegUStart lam mu psi c rho (Fin.last k) ^ n) / (n * lam (Fin.last k))

/-- **The density given the taxa only**: at positive increasing heights `x` with `R` on top,
`iidConst ι · ∏ⱼ λ(xⱼ) g(xⱼ) · ∫_R^∞ g / Z`. -/
noncomputable def epochBdTaxaDens : TimeTree ι → ℝ≥0∞ :=
  rankTreeDens fun _ => (posIncr (Fintype.card ι - 1)).indicator fun x =>
    iidConst ι * (∏ j, ENNReal.ofReal (epochLam lam c (x j) * epochRegG lam mu psi c rho (x j))) *
      ENNReal.ofReal (epochRegGTail lam mu psi c rho (topHeight x)
        / epochBdTaxaNorm lam mu psi c rho (Fintype.card ι))

end Defs

variable {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho rem : ℝ}

theorem lintegral_epochRegG_ne_top (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) :
    ∫⁻ T in Ioi 0, ENNReal.ofReal (epochRegG lam mu psi c rho T) ≠ ∞ := by
  rw [lintegral_epochRegG_Ioi h hs le_rfl]; exact ENNReal.ofReal_ne_top

theorem epochRegUStart_nonneg (h : EpochRatesNonneg lam mu psi c rho) (j : Fin (k + 1)) :
    0 ≤ epochRegUStart lam mu psi c rho j := by
  rw [epochRegUStart_eq h]; exact epochRegU_nonneg h (epochStart_nonneg h.time_pos _)

section Laws

variable [Nonempty ι]

/-- **The law given the origin is a probability measure.** -/
theorem isProbabilityMeasure_epochBdPrior (h : EpochRatesNonneg lam mu psi c rho) {T : ℝ}
    (hT : 0 < T) : IsProbabilityMeasure (epochBdPrior (ι := ι) lam mu psi c rho T) :=
  isProbabilityMeasure_bdPriorOf h.saRateFns h.saClock hT

/-- **The law given the root age is a probability measure.** -/
theorem isProbabilityMeasure_epochBdRootPrior (h : EpochRatesNonneg lam mu psi c rho) {R : ℝ}
    (hR : 0 < R) : IsProbabilityMeasure (epochBdRootPrior (ι := ι) lam mu psi c rho R) :=
  isProbabilityMeasure_bdRootPriorOf h.saRateFns h.saClock hR

/-- **The law given the taxa only is a probability measure.** -/
theorem isProbabilityMeasure_epochBdTaxaPrior (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) :
    IsProbabilityMeasure (epochBdTaxaPrior (ι := ι) lam mu psi c rho) :=
  isProbabilityMeasure_bdTaxaPriorOf h.saRateFns h.saClock (lintegral_epochRegG_ne_top h hs)

/-- **The law given the taxa only is the mixture of the laws given the origin**, the origin uniform
on `(0, ∞)` and weighted by `g(T) u(T)^{n-1}`. -/
theorem lintegral_epochBdTaxaPrior (h : EpochRatesNonneg lam mu psi c rho)
    {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t ∂epochBdTaxaPrior lam mu psi c rho
      = (bdTaxaNormOf ι (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho))⁻¹ *
        ∫⁻ T in Ioi 0, ENNReal.ofReal (epochRegG lam mu psi c rho T *
          epochRegU lam mu psi c rho T ^ (Fintype.card ι - 1)) *
            ∫⁻ t, F t ∂epochBdPrior lam mu psi c rho T :=
  lintegral_bdTaxaPriorOf h.saRateFns h.saClock hF

/-- **The density given the origin**: `iidConst ι · ∏ⱼ λ(xⱼ) g(xⱼ) / u(T)` at positive increasing
heights below `T`. -/
theorem epochBdPrior_eq_withDensity (T : ℝ) :
    epochBdPrior (ι := ι) lam mu psi c rho T = (refMeasure fun _ : ι => (0 : ℝ)).withDensity
      (iidDens (bdDepthOf (epochLam lam c) (epochRegG lam mu psi c rho)
        (epochRegU lam mu psi c rho) T)) := rfl

/-- **`∫₀^∞ g u^{n-1}` is the sum over the epochs.** -/
theorem bdTaxaNormOf_epoch (h : EpochRatesNonneg lam mu psi c rho) (hs : EpochSampled psi rho) :
    bdTaxaNormOf ι (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho)
      = ENNReal.ofReal (epochBdTaxaNorm lam mu psi c rho (Fintype.card ι)) := by
  set n := Fintype.card ι
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set P : ℝ[X] := C (1 / (n : ℝ)) * X ^ n
  have hP : ∀ y, (derivative P).eval y = y ^ (n - 1) := fun y => by
    simp only [P, derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    rw [one_div, inv_mul_cancel₀ hn, one_mul]
  have hPe : ∀ y, P.eval y = y ^ n / n := fun y => by
    simp only [P, eval_mul, eval_C, eval_pow, eval_X]; ring
  have h1 := integral_epochRegG_mul_eval_epochRegU h hs P le_rfl
  have h2 := integrableOn_epochRegG_mul_eval h hs (derivative P) le_rfl
  simp only [hP] at h1 h2
  rw [bdTaxaNormOf, ← ofReal_integral_eq_lintegral_ofReal h2
    (ae_restrict_of_forall_mem measurableSet_Ioi fun T hT => mul_nonneg
      (epochRegG_pos h (mem_Ioi.1 hT).le).le (pow_nonneg (epochRegU_nonneg h
        (mem_Ioi.1 hT).le) _)), h1]
  congr 1
  have e1 : ∀ i : Fin k, epochRegU lam mu psi c rho (max 0 (c i))
      = epochRegUStart lam mu psi c rho i.succ := fun i => by
    rw [max_eq_right (h.time_pos i).le, epochRegUStart_eq h, epochStart_succ]
  have e2 : ∀ j : Fin (k + 1), epochRegU lam mu psi c rho (max 0 (epochStart c j))
      = epochRegUStart lam mu psi c rho j := fun j => by
    rw [max_eq_right (epochStart_nonneg h.time_pos _), epochRegUStart_eq h]
  simp only [epochRegAgesSum, epochBdTaxaNorm, e1, e2, hPe, ← sub_div, div_div]

/-- The normaliser is positive. -/
theorem epochBdTaxaNorm_pos (h : EpochRatesNonneg lam mu psi c rho) (hs : EpochSampled psi rho)
    {n : ℕ} (hn : 1 ≤ n) : 0 < epochBdTaxaNorm lam mu psi c rho n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 := bdTaxaNormOf_epoch (ι := Fin n) h hs
  rw [Fintype.card_fin] at h1
  rw [← ENNReal.ofReal_pos, ← h1]
  exact bdTaxaNormOf_pos h.saRateFns h.saClock

/-- **The density of the law given the taxa only.** -/
theorem epochBdTaxaPrior_eq_withDensity (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) :
    epochBdTaxaPrior (ι := ι) lam mu psi c rho
      = (refMeasure fun _ : ι => (0 : ℝ)).withDensity (epochBdTaxaDens lam mu psi c rho) := by
  have hZ := epochBdTaxaNorm_pos h hs (Fintype.card_pos (α := ι))
  rw [epochBdTaxaPrior, bdTaxaPriorOf_eq_withDensity h.saRateFns, epochBdTaxaDens,
    bdTaxaNormOf_epoch h hs]
  congr 2
  funext _ x
  rw [bdTaxaGOf_eq h.saRateFns]
  by_cases hx : x ∈ posIncr (Fintype.card ι - 1)
  · rw [indicator_of_mem hx, indicator_of_mem hx,
      lintegral_epochRegG_Ioi h hs (topHeight_spec hx).1,
      ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv]
    ring
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

/-! ### The fossilized laws with every age `0` -/

/-- **The fossilized law given the origin, with every sampling age `0`**, for every serial sampling
rate. -/
theorem epochRegSaPrior_zero (h : EpochRatesNonneg lam mu psi c rho) (hr : 0 < rho) {T : ℝ}
    (hT : 0 < T) : epochRegSaPrior lam mu psi c rho rem T (fun _ : ι => 0)
      = (epochBdPrior lam mu psi c rho T).map (Prod.mk ∅) :=
  saPriorOf_zero h.saRateFns h.saClock hr hT

/-- **The fossilized law given the root age, with every sampling age `0`.** -/
theorem epochRegSaRootPrior_zero (hn : 2 ≤ Fintype.card ι)
    (h : EpochRatesNonneg lam mu psi c rho) (hr : 0 < rho) {R : ℝ} (hR : 0 < R) :
    epochRegSaRootPrior lam mu psi c rho rem (fun _ : ι => 0) R
      = (epochBdRootPrior lam mu psi c rho R).map (Prod.mk ∅) :=
  saRootPriorOf_zero hn h.saRateFns h.saClock hr hR

/-- **The fossilized law with the origin integrated out, with every age `0`.** -/
theorem epochRegFbdAgesLaw_zero (h : EpochRatesNonneg lam mu psi c rho) (hr : 0 < rho) :
    epochRegFbdAgesLaw lam mu psi c rho rem (fun _ : ι => 0)
      = (epochBdTaxaPrior lam mu psi c rho).map (Prod.mk ∅) :=
  saAgesLawOf_zero h.saRateFns h.saClock hr (lintegral_epochRegG_ne_top h (Or.inl hr))

/-- **For positive rates, `epochSaPrior` with every sampling age `0`.** -/
theorem epochSaPrior_zero (h : EpochRates lam mu psi c rho) (hr : 0 < rho) {T : ℝ} (hT : 0 < T) :
    epochSaPrior lam mu psi c rho rem T (fun _ : ι => 0)
      = (epochBdPrior lam mu psi c rho T).map (Prod.mk ∅) := by
  rw [← epochRegSaPrior_eq h, epochRegSaPrior_zero h.toNonneg hr hT]

/-- **For positive rates, `epochSaRootPrior` with every sampling age `0`.** -/
theorem epochSaRootPrior_zero (hn : 2 ≤ Fintype.card ι) (h : EpochRates lam mu psi c rho)
    (hr : 0 < rho) {R : ℝ} (hR : 0 < R) :
    epochSaRootPrior lam mu psi c rho rem (fun _ : ι => 0) R
      = (epochBdRootPrior lam mu psi c rho R).map (Prod.mk ∅) := by
  rw [← epochRegSaRootPrior_eq h, epochRegSaRootPrior_zero hn h.toNonneg hr hR]

/-- **For positive rates, `epochFbdAgesLaw` with every age `0`.** -/
theorem epochFbdAgesLaw_zero (h : EpochRates lam mu psi c rho) (hr : 0 < rho) :
    epochFbdAgesLaw lam mu psi c rho rem (fun _ : ι => 0)
      = (epochBdTaxaPrior lam mu psi c rho).map (Prod.mk ∅) := by
  rw [← epochRegFbdAgesLaw_eq h, epochRegFbdAgesLaw_zero h.toNonneg hr]

end Laws

/-! ### Constant rates: `bdPrior`, `bdRootPrior`, `bdTaxaPrior` -/

section Constant

variable {b d ρ : ℝ}

/-- `λ` constant and `regG` at `ψ = 0` satisfy the hypotheses on functions of age. -/
theorem saRateFns_reg (hb : 0 < b) (hd : 0 ≤ d) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    SARateFns (fun _ => b) (regG b d 0 ρ) ∧
      SAClock (fun _ => b) (regG b d 0 ρ) (regU b d 0 ρ) := by
  have h : EpochRatesNonneg (k := 0) (fun _ => b) (fun _ => d) (fun _ => 0) Fin.elim0 ρ :=
    ⟨fun _ => hb, fun _ => hd, fun _ => le_rfl, fun i => i.elim0, fun i => i.elim0, hρ.le, hρ1⟩
  have h1 := h.saRateFns
  have h2 := h.saClock
  rw [epochRegG_one, epochLam_one] at h1 h2
  rw [epochRegU_one] at h2
  exact ⟨h1, h2⟩

/-- `λ g = W' / (4ρ)`. -/
theorem mul_regG_psi_zero (hρ : 0 < ρ) (x : ℝ) :
    b * regG b d 0 ρ x = bdF' b d ρ x / bdF b d ρ x ^ 2 / (4 * ρ) := by
  rw [regG_psi_zero, mul_bdG hρ.ne']; ring

/-- **The density of a node height is `bdDepth`.** -/
theorem bdDepthOf_reg (hb : 0 < b) (hρ : 0 < ρ) (T : ℝ) :
    bdDepthOf (fun _ => b) (regG b d 0 ρ) (regU b d 0 ρ) T = bdDepth b d ρ T := by
  funext x
  unfold bdDepthOf bdDepth
  by_cases hx : x ∈ Ioo 0 T
  · have hT : 0 < T := hx.1.trans hx.2
    have hW : 1 - 1 / bdF b d ρ T = 4 * ρ * regU b d 0 ρ T :=
      (regU_psi_zero hb.le hρ.le hT.le).symm
    rw [indicator_of_mem hx, indicator_of_mem hx, mul_regG_psi_zero hρ, hW, div_div]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

variable [Nonempty ι]

/-- **The law given the taxa only is `bdTaxaPrior`.** -/
theorem bdTaxaPriorOf_reg (hn : 2 ≤ Fintype.card ι) (hb : 0 < b) (hd : 0 ≤ d) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    bdTaxaPriorOf (ι := ι) (fun _ => b) (regG b d 0 ρ) (regU b d 0 ρ) = bdTaxaPrior b d ρ := by
  obtain ⟨h, hu⟩ := saRateFns_reg hb hd hρ hρ1
  have hρb := mul_pos hρ hb
  have := isProbabilityMeasure_bdTaxaPrior (ι := ι) (d := d) hρb
  set K := ENNReal.ofReal (1 / (4 * ρ) ^ Fintype.card ι) *
    ENNReal.ofReal (bdWInf b d ρ ^ Fintype.card ι / (Fintype.card ι * b)) with hK
  -- the mixture over the origin
  have key : ∀ {F : TimeTree ι → ℝ≥0∞}, Measurable F →
      ∫⁻ T in Ioi 0, ENNReal.ofReal (regG b d 0 ρ T * regU b d 0 ρ T ^ (Fintype.card ι - 1)) *
        ∫⁻ t, F t ∂bdPriorOf (fun _ => b) (regG b d 0 ρ) (regU b d 0 ρ) T
      = K * ∫⁻ t, F t ∂bdTaxaPrior b d ρ := by
    intro F hF
    rw [hK, mul_assoc, ← lintegral_bdCountW_mul_bdPrior hn hb hρ hF,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
    have e : bdPriorOf (ι := ι) (fun _ => b) (regG b d 0 ρ) (regU b d 0 ρ) T = bdPrior b d ρ T := by
      rw [bdPriorOf, bdDepthOf_reg hb hρ]; rfl
    have hg : regG b d 0 ρ T = bdF' b d ρ T / bdF b d ρ T ^ 2 / (4 * ρ) / b := by
      rw [← mul_regG_psi_zero hρ, mul_div_cancel_left₀ _ hb.ne']
    have hW : regU b d 0 ρ T = bdW b d ρ T / (4 * ρ) := by
      rw [← regU_psi_zero hb.le hρ.le (mem_Ioi.1 hT).le, mul_div_cancel_left₀ _ (by positivity)]
    have hp : (4 * ρ) ^ Fintype.card ι = (4 * ρ) ^ (Fintype.card ι - 1) * (4 * ρ) := by
      rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
    rw [e, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [hg, hW, bdCountW, div_pow, hp]
    field_simp
  have hZ : bdTaxaNormOf ι (regG b d 0 ρ) (regU b d 0 ρ) = K := by
    have h1 := key (F := fun _ => 1) measurable_const
    rw [lintegral_one, measure_univ, mul_one] at h1
    rw [← h1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
    have := isProbabilityMeasure_bdPriorOf (ι := ι) h hu hT
    simp only [lintegral_one, measure_univ, mul_one]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hK0 : K ≠ 0 := hZ ▸ (bdTaxaNormOf_pos h hu).ne'
  have hKt : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [lintegral_bdTaxaPriorOf h hu hF, key hF, hZ, ← mul_assoc, ENNReal.inv_mul_cancel hK0 hKt,
    one_mul]

omit [Nonempty ι] in
/-- The laws depend on `u` at positive ages only. -/
theorem bdDepthOf_congr {lamF g u u' : ℝ → ℝ} (hu : ∀ T, 0 ≤ T → u T = u' T) (T : ℝ) :
    bdDepthOf lamF g u T = bdDepthOf lamF g u' T := by
  funext x
  unfold bdDepthOf
  by_cases hx : x ∈ Ioo 0 T
  · rw [hu T (hx.1.trans hx.2).le]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

theorem bdTaxaPriorOf_congr {lamF g u u' : ℝ → ℝ} (hu : ∀ T, 0 ≤ T → u T = u' T) :
    bdTaxaPriorOf (ι := ι) lamF g u = bdTaxaPriorOf lamF g u' := by
  have e : bdTaxaNormOf ι g u = bdTaxaNormOf ι g u' :=
    setLIntegral_congr_fun measurableSet_Ioi fun T hT => by rw [hu T (mem_Ioi.1 hT).le]
  rw [bdTaxaPriorOf, bdTaxaPriorOf, e]

/-- **With the same rates in every epoch and `ψ = 0` the law given the origin is `bdPrior`.** -/
theorem epochBdPrior_const {c : Fin k → ℝ}
    (h : EpochRatesNonneg (fun _ => b) (fun _ => d) (fun _ => 0) c ρ) (hρ : 0 < ρ) (T : ℝ) :
    epochBdPrior (ι := ι) (fun _ => b) (fun _ => d) (fun _ => 0) c ρ T = bdPrior b d ρ T := by
  rw [epochBdPrior, epochRegG_const h, bdPriorOf,
    bdDepthOf_congr (fun T hT => epochRegU_const h hT)]
  exact congrArg iidPrior (bdDepthOf_reg (h.lam_pos 0) hρ T)

/-- **With the same rates in every epoch and `ψ = 0` the law given the root age is
`bdRootPrior`.** -/
theorem epochBdRootPrior_const {c : Fin k → ℝ}
    (h : EpochRatesNonneg (fun _ => b) (fun _ => d) (fun _ => 0) c ρ) (hρ : 0 < ρ) (R : ℝ) :
    epochBdRootPrior (ι := ι) (fun _ => b) (fun _ => d) (fun _ => 0) c ρ R
      = bdRootPrior b d ρ R := by
  rw [epochBdRootPrior, epochRegG_const h, bdRootPriorOf,
    bdDepthOf_congr (fun T hT => epochRegU_const h hT)]
  exact congrArg (fun f => rootIidPrior f R) (bdDepthOf_reg (h.lam_pos 0) hρ R)

/-- **With the same rates in every epoch and `ψ = 0` the law given the taxa only is
`bdTaxaPrior`.** -/
theorem epochBdTaxaPrior_const (hn : 2 ≤ Fintype.card ι) {c : Fin k → ℝ}
    (h : EpochRatesNonneg (fun _ => b) (fun _ => d) (fun _ => 0) c ρ) (hρ : 0 < ρ) :
    epochBdTaxaPrior (ι := ι) (fun _ => b) (fun _ => d) (fun _ => 0) c ρ = bdTaxaPrior b d ρ := by
  rw [epochBdTaxaPrior, epochRegG_const h, bdTaxaPriorOf_congr (fun T hT => epochRegU_const h hT)]
  exact bdTaxaPriorOf_reg hn (h.lam_pos 0) (h.mu_nonneg 0) hρ h.rho_le_one

section One

variable {lam mu psi : Fin 1 → ℝ} {c : Fin 0 → ℝ}

private theorem one_eq (h : EpochRatesNonneg lam mu psi c ρ) (hpsi : psi 0 = 0) :
    lam = (fun _ => lam 0) ∧ mu = (fun _ => mu 0) ∧ psi = (fun _ => 0) ∧
      EpochRatesNonneg (fun _ : Fin 1 => lam 0) (fun _ => mu 0) (fun _ => 0) c ρ := by
  have e1 : lam = (fun _ => lam 0) := funext fun i => congrArg lam (Subsingleton.elim i 0)
  have e2 : mu = (fun _ => mu 0) := funext fun i => congrArg mu (Subsingleton.elim i 0)
  have e3 : psi = (fun _ => 0) :=
    funext fun i => (congrArg psi (Subsingleton.elim i 0)).trans hpsi
  exact ⟨e1, e2, e3, by rw [← e1, ← e2, ← e3]; exact h⟩

/-- **One epoch and `ψ = 0`, given the origin: `bdPrior`.** -/
theorem epochBdPrior_one (h : EpochRatesNonneg lam mu psi c ρ) (hpsi : psi 0 = 0) (hρ : 0 < ρ)
    (T : ℝ) : epochBdPrior (ι := ι) lam mu psi c ρ T = bdPrior (lam 0) (mu 0) ρ T := by
  obtain ⟨e1, e2, e3, h'⟩ := one_eq h hpsi
  rw [e1, e2, e3]; exact epochBdPrior_const h' hρ T

/-- **One epoch and `ψ = 0`, given the root age: `bdRootPrior`.** -/
theorem epochBdRootPrior_one (h : EpochRatesNonneg lam mu psi c ρ) (hpsi : psi 0 = 0)
    (hρ : 0 < ρ) (R : ℝ) :
    epochBdRootPrior (ι := ι) lam mu psi c ρ R = bdRootPrior (lam 0) (mu 0) ρ R := by
  obtain ⟨e1, e2, e3, h'⟩ := one_eq h hpsi
  rw [e1, e2, e3]; exact epochBdRootPrior_const h' hρ R

/-- **One epoch and `ψ = 0`, given the taxa only: `bdTaxaPrior`.** -/
theorem epochBdTaxaPrior_one (hn : 2 ≤ Fintype.card ι) (h : EpochRatesNonneg lam mu psi c ρ)
    (hpsi : psi 0 = 0) (hρ : 0 < ρ) :
    epochBdTaxaPrior (ι := ι) lam mu psi c ρ = bdTaxaPrior (lam 0) (mu 0) ρ := by
  obtain ⟨e1, e2, e3, h'⟩ := one_eq h hpsi
  rw [e1, e2, e3]; exact epochBdTaxaPrior_const hn h' hρ

end One

end Constant

end PhyloLean
