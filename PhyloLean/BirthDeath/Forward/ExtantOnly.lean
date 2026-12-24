import PhyloLean.BirthDeath.Forward.Conditional
import PhyloLean.BirthDeath.Forward.ExtantCountNorm
import PhyloLean.BirthDeath.BDTaxa

/-!
# The birth-death prior is the forward process without sampling through time, for all rates

With no sampling through time (`ψ = 0`) the forward process of `Process` is the birth-death process
sampled at the present with probability `ρ`. Its reconstructed tree, given the origin `T` and the
number `n` of sampled tips, labelled uniformly at random, has the law `bdPrior λ μ ρ T`, and `n` has
a geometric law, for every `λ > 0`, `μ ≥ 0` and `ρ ∈ (0, 1]`. This is classical: Kendall (1948)
solves the process, Nee et al. (1994) and Gernhard (2008) give the reconstructed tree, Stadler
(2009) with incomplete sampling, and Aldous and Popovic (2005) treat the critical case `λ = μ`.

**The derivation.** With `F(t) = 1 + ρ λ ∫₀ᵗ e^{(λ - μ) s} ds` (`bdF`), the backward equations
(`EdgeSolution`) have the solution

  `p₀(t) = 1 - ρ e^{(λ - μ) t} / F(t)`,  `g(t) = e^{(λ - μ) t} / (4 F(t)²)`,

Kendall's probabilities of no sampled descendant and, up to the factor `4 ρ`, of a single one. At
`λ = μ`, `F(t) = 1 + ρ λ t`, and they are `1 - ρ / (1 + ρ λ t)` and `1 / (4 (1 + ρ λ t)²)`. The
induction on the number of tips (`EdgeSolution.bdsLaw_tree`) gives the tree the density
`g(T) ∏_j λ g(x_j)` up to a constant, and `λ g = W' / (4 ρ)` with `W = 1 - 1/F`: given `T` and `n`,
the node heights are independent with the density `W'(x) / W(T)`, which is `bdPrior`.

Stadler's (2010) form of `p₀` and `g`, with sampling through time, is another expression of the same
solution when `λ ≠ μ` (`bdG_eq_bdsG`). At `λ = μ`, `ψ = 0` it is not defined: `c₁ = 0`, `c₂` is a
quotient by `c₁`, and `bdsG` is the constant `1/4` (`bdsG_self`), so `bdsMeasure` and `bdsPrior` do
not describe the process there.

| Object | Meaning |
|---|---|
| `bdP0 b d ρ t`, `bdG b d ρ t` | Kendall's `p₀` and the edge function `g`, for all rates |
| `bdCountW b d ρ T k` | `W'(T) W(T)^k / b`, with `W = 1 - 1/F`: the probability of `k + 1` sampled tips given the origin `T` |
| `bdOriginG ι b d ρ T x` | the density of `P_T(n) · bdPrior` at heights `x` in order of rank |

| Theorem | Statement |
|---|---|
| `bdP0_self`, `bdG_self` | the critical case: `1 - ρ / (1 + ρ λ t)` and `1 / (4 (1 + ρ λ t)²)` |
| `edgeSolution_bd` | **`bdP0` and `bdG` solve the backward equations**, for all rates |
| `bdsExt_psi_zero` | **the probability of no sampled descendant is Kendall's `p₀`** |
| `bdsLaw_count_ne_extantCount` | for `ψ = 0` every sampled tip is at the present, almost surely |
| `bdsLaw_count_psi_zero` | **the number of sampled tips given the origin: `P_T(k + 1) = W'(T) W(T)^k / λ`** |
| `bdsLabelled_psi_zero` | **given `T`, the sampling times and the labelled tree have the law `P_T(n) · (δ₀ ⊗ bdPrior)`** |
| `bdPrior_eq_bdsLabelled` | **so `bdPrior` is the law of the labelled tree given `T` and `n`** |
| `bdsG_self` | at `λ = μ`, `ψ = 0`, `bdsG` is the constant `1/4` |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### Kendall's closed forms -/

section Kendall

variable {b d ρ : ℝ}

/-- **Kendall's `p₀`**, with sampling at the present: `1 - ρ e^{(b - d) t} / F t`, `F = bdF b d ρ`,
the probability that a lineage at height `t` has no sampled descendant (`bdsExt_psi_zero`). -/
noncomputable def bdP0 (b d ρ t : ℝ) : ℝ := 1 - ρ * Real.exp ((b - d) * t) / bdF b d ρ t

/-- `e^{(b - d) t} / (4 F t²)`: up to the factor `4 ρ`, the probability that a lineage at height `t`
has exactly one sampled descendant. -/
noncomputable def bdG (b d ρ t : ℝ) : ℝ := Real.exp ((b - d) * t) / (4 * bdF b d ρ t ^ 2)

/-- **The critical case**: `p₀ t = 1 - ρ / (1 + ρ b t)`. -/
@[cites kendall1948 "the critical birth–death process, `λ = μ`"]
theorem bdP0_self (b ρ t : ℝ) : bdP0 b b ρ t = 1 - ρ / (1 + ρ * b * t) := by
  simp [bdP0, bdF_self]

/-- **The critical case**: `g t = 1 / (4 (1 + ρ b t)²)`. -/
@[cites kendall1948 aldous2005
  "the critical birth–death process: node depths with density proportional to `1 / (1 + ρ λ t)²`"
  "Aldous and Popovic for the reconstructed tree, with complete sampling"]
theorem bdG_self (b ρ t : ℝ) : bdG b b ρ t = 1 / (4 * (1 + ρ * b * t) ^ 2) := by
  simp [bdG, bdF_self]

/-- For `b ≠ d` this is Stadler's `g` at `ψ = 0`. -/
theorem bdG_eq_bdsG (hbd : b ≠ d) (ρ t : ℝ) : bdG b d ρ t = bdsG b d 0 ρ t :=
  (bdsG_psi_zero hbd t).symm

/-- `b g = W' / (4 ρ)`, `W' = F' / F²`. -/
theorem mul_bdG (hρ : ρ ≠ 0) (t : ℝ) :
    b * bdG b d ρ t = 1 / (4 * ρ) * (bdF' b d ρ t / bdF b d ρ t ^ 2) := by
  unfold bdG bdF'; field_simp

/-- **Kendall's closed forms solve the backward equations** at `ψ = 0`, for every `λ, ρ > 0` and
every `μ`, `λ = μ` included. -/
@[cites kendall1948 "the birth–death process: the backward equation and its solution for all rates"
  with PhyloLean.bdP0]
theorem edgeSolution_bd (hρb : 0 < ρ * b) : EdgeSolution b d 0 ρ (bdP0 b d ρ) (bdG b d ρ) where
  measurable_p₀ := measurable_const.sub ((measurable_const.mul
    (continuous_exp_mul _).measurable).div (continuous_bdF b d ρ).measurable)
  measurable_g := (continuous_exp_mul _).measurable.div
    (measurable_const.mul ((continuous_bdF b d ρ).measurable.pow_const 2))
  p₀_zero := by simp [bdP0, bdF_zero]
  g_zero := by simp [bdG, bdF_zero]
  hasDerivAt_p₀ t ht := by
    have hF := (bdF_pos (d := d) hρb ht).ne'
    refine ((((hasDerivAt_exp_mul (b - d) t).const_mul ρ).div (hasDerivAt_bdF b d ρ t)
      hF).const_sub 1).congr_deriv ?_
    unfold bdP0 bdF'
    field_simp
    ring
  hasDerivAt_g t ht := by
    have hF := (bdF_pos (d := d) hρb ht).ne'
    refine ((hasDerivAt_exp_mul (b - d) t).div (((hasDerivAt_bdF b d ρ t).pow 2).const_mul 4)
      (by simpa using hF)).congr_deriv ?_
    simp only [Pi.pow_apply]
    unfold bdP0 bdG bdF'
    field_simp
    push_cast
    ring
  g_pos t ht := by
    have := bdF_pos (d := d) hρb ht
    unfold bdG; positivity

end Kendall

/-- **The probability that a lineage at height `h` has no sampled descendant is Kendall's `p₀ h`**,
for `ψ = 0` and all rates, `λ = μ` included. -/
@[cites kendall1948 "the probability of no sampled descendant, `p₀`"
  "for the birth–death process, in the critical case too" with PhyloLean.bdP0_self]
theorem bdsExt_psi_zero {lam mu rho : ℝ} (hp : BdsParams lam mu 0 rho) (hl : 0 < lam)
    (hr : 0 < rho) {h : ℝ} (hh : 0 ≤ h) : bdsExt hp h = bdP0 lam mu rho h :=
  (edgeSolution_bd (mul_pos hr hl)).bdsExt_eq hp hh

/-! ### Stadler's closed form is not defined at `λ = μ`, `ψ = 0` -/

/-- **At `λ = μ`, `ψ = 0`, `bdsG` is the constant `1/4`**: `c₁ = 0`, and `c₂`, a quotient by `c₁`, is
`0` by convention. The function of the process is `bdG`, there `1 / (4 (1 + ρ λ t)²)`
(`bdG_self`). -/
theorem bdsG_self (lam rho x : ℝ) : bdsG lam lam 0 rho x = 1 / 4 := by
  have h1 : bdsC1 lam lam 0 = 0 := by simp [bdsC1]
  simp [bdsG, bdsB, bdsC2, h1]
  norm_num

/-! ### The number of sampled tips -/

variable {lam mu psi rho : ℝ}

/-- For `ψ = 0`, no truncation charges the outcomes with a tip before the present. -/
theorem bdsTrunc_count_ne_extantCount (hp : BdsParams lam mu 0 rho) (N : ℕ) (h : ℝ) :
    bdsTrunc lam mu 0 rho N h {a | a.count ≠ Planar.extantCount a} = 0 := by
  have hS : MeasurableSet {a : Planar | a.count ≠ Planar.extantCount a} :=
    (measurableSet_eq_fun measurable_fst Planar.measurable_extantCount).compl
  induction N generalizing h with
  | zero => simp [bdsTrunc]
  | succ N ih =>
    have := isFiniteKernel_bdsTrunc hp N
    rw [bdsTrunc, bdsStep_apply _ h hS]
    refine (lintegral_congr fun u => ?_).trans lintegral_zero
    split_ifs
    · rw [bdsEvent_apply, bdsBirth_apply _ _ hS]
      have hb : ((bdsTrunc lam mu 0 rho N (h - u)).prod (bdsTrunc lam mu 0 rho N (h - u)))
          ((fun z : Planar × Planar => Planar.join (h - u) z.1 z.2) ⁻¹'
            {a | a.count ≠ Planar.extantCount a}) = 0 := by
        refine measure_mono_null (t := {a | a.count ≠ Planar.extantCount a} ×ˢ univ ∪
          univ ×ˢ {a | a.count ≠ Planar.extantCount a}) (fun z hz => ?_) ?_
        · by_contra hc
          simp only [mem_union, mem_prod, mem_univ, and_true, true_and, mem_ofPred_eq, not_or,
            not_not] at hc
          exact hz (by rw [Planar.count_join, Planar.extantCount_join, hc.1, hc.2])
        · refine measure_union_null ?_ ?_ <;> rw [Measure.prod_prod, ih] <;> simp
      rw [hb, Measure.dirac_apply' _ hS]
      simp
    · simp [bdsPresent, Measure.dirac_apply' _ hS, Planar.extantCount_tip]

/-- **For `ψ = 0` every sampled tip is at the present**, almost surely. -/
theorem bdsLaw_count_ne_extantCount (hp : BdsParams lam mu 0 rho) (h : ℝ) :
    bdsLaw hp h {a | a.count ≠ Planar.extantCount a} = 0 := by
  have hS : MeasurableSet {a : Planar | a.count ≠ Planar.extantCount a} :=
    (measurableSet_eq_fun measurable_fst Planar.measurable_extantCount).compl
  rw [bdsLaw_apply hp hS]
  simp [bdsTrunc_count_ne_extantCount hp]

/-- `W'(T) W(T)^k / b`, with `W = 1 - 1/F` and `F = bdF b d ρ`: the probability that the birth-death
process with origin `T` leaves `k + 1` sampled tips (`bdsLaw_count_psi_zero`). -/
noncomputable def bdCountW (b d ρ T : ℝ) (k : ℕ) : ℝ :=
  bdF' b d ρ T / bdF b d ρ T ^ 2 * bdW b d ρ T ^ k / b

/-- **The number of sampled tips of the birth-death process given its origin**:
`P_T(k + 1) = W'(T) W(T)^k / λ`, for every `λ > 0`, `μ ≥ 0`, `ρ ∈ [0, 1]`. -/
@[cites kendall1948 "the number of sampled tips given the origin: a geometric law"]
theorem bdsLaw_count_psi_zero (hp : BdsParams lam mu 0 rho) (hl : 0 < lam) {h : ℝ} (hh : 0 ≤ h)
    (k : ℕ) :
    bdsLaw hp h {a : Planar | a.count = k + 1} = ENNReal.ofReal (bdCountW lam mu rho h k) := by
  have hq : BdsrParams lam mu 0 rho 1 :=
    { hp with r_nonneg := zero_le_one, r_le_one := le_rfl }
  have hae : bdsLaw hp h {a : Planar | a.count = k + 1}
      = bdsLaw hp h (Planar.extantCount ⁻¹' {k + 1}) := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (bdsLaw_count_ne_extantCount hp h)] with a ha
    simp only [not_not] at ha
    simp [ha]
  have hP := bdsrExtProb_eq hq hh (k + 1)
  rw [bdsrExtProb, bdsrLaw_one hq] at hP
  rw [hae, ← ENNReal.ofReal_toReal (measure_ne_top (bdsLaw hp h) _), hP]
  congr 1
  have hD : extD lam (mu + 1 * 0) rho h = bdF lam mu rho h := by
    unfold extD extPhi bdF; ring_nf
  have hD0 := extD_pos (mu' := mu + 1 * 0) hp.lam_nonneg hp.rho_nonneg hh
  rw [extantPmf, extU_eq_one_sub hp.lam_nonneg hp.rho_nonneg hh, extK, hD, bdCountW, bdW, bdF']
  rw [hD] at hD0
  rw [show lam - (mu + 1 * 0) = lam - mu by ring]
  field_simp
  ring

/-! ### The birth-death prior, times the probability of `n` sampled tips -/

section Prior

variable {b d ρ T : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The density of `P_T(n) · bdPrior` at heights `x` in order of rank:
`(n - 1)!/|𝓡ₙ| · W'(T)/b · ∏_j W'(x_j)` at positive increasing `x` below `T`. -/
noncomputable def bdOriginG (ι : Type*) [Fintype ι] [DecidableEq ι] (b d ρ T : ℝ)
    (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  (posIncr (Fintype.card ι - 1)).indicator (fun x => iidConst ι *
    (ENNReal.ofReal (bdF' b d ρ T / bdF b d ρ T ^ 2 / b) *
      ∏ j, (Ioo 0 T).indicator (fun y => ENNReal.ofReal (bdF' b d ρ y / bdF b d ρ y ^ 2)) (x j))) x

theorem measurable_bdOriginG :
    Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) => bdOriginG ι b d ρ q.1 q.2 := by
  have hq : Measurable fun y => ENNReal.ofReal (bdF' b d ρ y / bdF b d ρ y ^ 2) :=
    ENNReal.measurable_ofReal.comp ((continuous_bdF' b d ρ).measurable.div
      ((continuous_bdF b d ρ).measurable.pow_const 2))
  have hq' : Measurable fun T => ENNReal.ofReal (bdF' b d ρ T / bdF b d ρ T ^ 2 / b) :=
    ENNReal.measurable_ofReal.comp (((continuous_bdF' b d ρ).measurable.div
      ((continuous_bdF b d ρ).measurable.pow_const 2)).div_const b)
  have hp : ∀ j, Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) =>
      (Ioo 0 q.1).indicator (fun y => ENNReal.ofReal (bdF' b d ρ y / bdF b d ρ y ^ 2)) (q.2 j) := by
    intro j
    have hj : Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) => q.2 j :=
      (measurable_pi_apply j).comp measurable_snd
    have hS : MeasurableSet {q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) | q.2 j ∈ Ioo 0 q.1} := by
      have h1 : MeasurableSet {q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) | 0 < q.2 j} :=
        measurableSet_lt measurable_const hj
      exact h1.inter (measurableSet_lt hj measurable_fst)
    exact Measurable.ite hS (hq.comp hj) measurable_const
  exact (measurable_const.mul ((hq'.comp measurable_fst).mul
    (Finset.measurable_prod _ fun j _ => hp j))).indicator
      ((measurableSet_posIncr _).preimage measurable_snd)

variable [Nonempty ι]

/-- `P_T(n) · bdPrior`, with `P_T(n) = bdCountW`: the powers of `W(T)` cancel. -/
theorem bdCountW_smul_bdPrior (hρb : 0 < ρ * b) (hT : 0 < T) :
    ENNReal.ofReal (bdCountW b d ρ T (Fintype.card ι - 1)) • bdPrior (ι := ι) b d ρ T
      = (refMeasure fun _ : ι => (0 : ℝ)).withDensity
          (rankTreeDens fun _ => bdOriginG ι b d ρ T) := by
  have hW := bdW_pos (d := d) hρb hT
  have hw : ∀ y, 0 ≤ y → 0 ≤ bdF' b d ρ y / bdF b d ρ y ^ 2 := fun y _ => by
    unfold bdF'; positivity
  rw [bdPrior, iidPrior, ← withDensity_smul _ (measurable_iidDens (measurable_bdDepth _ _ _ _))]
  congr 1
  funext t
  simp only [iidDens, rankTreeDens, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  swap
  · simp
  set x := rankHeights t.toGen (Fintype.card ι - 1)
  unfold bdOriginG
  by_cases hx : x ∈ posIncr (Fintype.card ι - 1)
  swap
  · simp [indicator_of_notMem hx]
  rw [indicator_of_mem hx, indicator_of_mem hx]
  have hdepth : ∀ y, (Ioo 0 T).indicator (fun y => ENNReal.ofReal (bdF' b d ρ y / bdF b d ρ y ^ 2)) y
      = ENNReal.ofReal (bdW b d ρ T) * bdDepth b d ρ T y := by
    intro y
    unfold bdDepth
    by_cases hy : y ∈ Ioo 0 T
    · rw [indicator_of_mem hy, indicator_of_mem hy, ← ENNReal.ofReal_mul hW.le,
        show 1 - 1 / bdF b d ρ T = bdW b d ρ T from rfl, mul_div_cancel₀ _ hW.ne']
    · simp [indicator_of_notMem hy]
  simp only [hdepth]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, bdCountW,
    mul_div_right_comm, ENNReal.ofReal_mul' (pow_nonneg hW.le _), ENNReal.ofReal_pow hW.le]
  ring

/-! ### The law of the labelled tree -/

/-- The probability of `n` sampled tips, for `ψ = 0`. -/
theorem bdsLaw_count_card (hp : BdsParams lam mu 0 rho) (hl : 0 < lam) (hT : 0 ≤ T) :
    bdsLaw hp T {a : Planar | a.count = Fintype.card ι}
      = ENNReal.ofReal (bdCountW lam mu rho T (Fintype.card ι - 1)) := by
  rw [← bdsLaw_count_psi_zero hp hl hT, Nat.sub_add_cancel Fintype.card_pos]

/-- The factors of the origin and of the nodes, with Kendall's `g`, are a constant times the density
of `P_T(n) · bdPrior`. -/
theorem edgeCoreDens_bdG (hb : 0 < b) (hρ : 0 < ρ) (s : ι → ℝ) (r : RankedTree ι)
    (y : Fin (Fintype.card ι - 1) → ℝ) :
    {y | StrictMono y}.indicator (edgeCoreDens b (bdG b d ρ) T s r) y
      = (validHeights s r).indicator (fun y => ENNReal.ofReal (1 / (4 * ρ)) ^
          (Fintype.card ι - 1 + 1) / iidConst ι * bdOriginG ι b d ρ T y) y := by
  have hκ : (0 : ℝ) ≤ 1 / (4 * ρ) := by positivity
  have hg : bdG b d ρ T = 1 / (4 * ρ) * (bdF' b d ρ T / bdF b d ρ T ^ 2 / b) := by
    rw [← mul_div_assoc, ← mul_bdG hρ.ne', mul_div_cancel_left₀ _ hb.ne']
  by_cases hm : StrictMono y
  swap
  · have : y ∉ posIncr (Fintype.card ι - 1) := fun h => hm h.1
    simp [indicator, hm, bdOriginG, this]
  rw [indicator_of_mem (show y ∈ {y | StrictMono y} from hm)]
  by_cases hv : y ∈ validHeights s r
  swap
  · rw [indicator_of_notMem hv, edgeCoreDens, indicator_of_notMem
      (fun h : y ∈ {y | ∀ k, y k ∈ Ioo 0 T} ∩ validHeights s r => hv h.2)]
  rw [indicator_of_mem hv, edgeCoreDens, bdOriginG]
  by_cases hy : ∀ k, y k ∈ Ioo 0 T
  · rw [indicator_of_mem (show y ∈ {y | ∀ k, y k ∈ Ioo 0 T} ∩ validHeights s r from ⟨hy, hv⟩),
      indicator_of_mem (show y ∈ posIncr _ from ⟨hm, fun k => (hy k).1⟩),
      Finset.prod_congr rfl fun k _ => indicator_of_mem (hy k) _, hg, ENNReal.ofReal_mul hκ]
    simp only [mul_bdG hρ.ne', ENNReal.ofReal_mul hκ]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_assoc (_ / iidConst ι), ENNReal.div_mul_cancel iidConst_ne_zero iidConst_ne_top]
    ring
  · rw [indicator_of_notMem (fun h : y ∈ {y | ∀ k, y k ∈ Ioo 0 T} ∩ validHeights s r => hy h.1)]
    push Not at hy
    obtain ⟨k, hk⟩ := hy
    by_cases hp : y ∈ posIncr (Fintype.card ι - 1)
    · rw [indicator_of_mem hp, Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem hk _)]
      simp
    · rw [indicator_of_notMem hp, mul_zero]

/-- An integral against `P_T(n) · bdPrior`, ranked tree by ranked tree. -/
theorem lintegral_bdCountW_smul_bdPrior (hρb : 0 < ρ * b) (hT : 0 < T) {φ : TimeTree ι → ℝ≥0∞}
    (hφ : Measurable φ) :
    ENNReal.ofReal (bdCountW b d ρ T (Fintype.card ι - 1)) * ∫⁻ t, φ t ∂bdPrior b d ρ T
      = ∑ r : RankedTrees ι, ∫⁻ y in validHeights (fun _ => 0) r.1,
          bdOriginG ι b d ρ T y * φ (treeOfHeights (fun _ => 0) r.1 y) := by
  have hG : Measurable (bdOriginG ι b d ρ T) := by
    have h := (measurable_bdOriginG (ι := ι) (b := b) (d := d) (ρ := ρ)).comp
      (measurable_prodMk_left (x := T))
    exact h
  have hD : Measurable (rankTreeDens (ι := ι) fun _ => bdOriginG ι b d ρ T) :=
    measurable_rankTreeDens fun _ => hG
  rw [← smul_eq_mul, ← lintegral_smul_measure, bdCountW_smul_bdPrior hρb hT,
    lintegral_withDensity_eq_lintegral_mul _ hD hφ, refMeasure, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lintegral_map (hD.mul hφ) (measurable_treeOfHeights _ r.1)]
  refine setLIntegral_congr_fun (measurableSet_validHeights _ r.1) fun y hy => ?_
  rw [Pi.mul_apply, rankTreeDens_treeOfHeights r hy]

/-- **The birth-death process sampled only at the present, given its origin.** From a lineage at
height `T`, with `n` sampled tips labelled uniformly at random, the sampling times are all `0` and
the labelled tree has the law `bdPrior λ μ ρ T`, times the probability `P_T(n)` of `n` sampled tips
(`bdsLaw_count_psi_zero`): for every `λ > 0`, `μ ≥ 0` and `ρ ∈ (0, 1]`, `λ = μ` included. -/
@[cites nee1994 aldous2005 gernhard2008 stadler2009 lambert2013
  "the reconstructed process given the origin and the number of sampled tips"
  "Aldous and Popovic for `λ = μ`; Stadler for incomplete sampling; derived here from the forward \
  process"]
theorem bdsLabelled_psi_zero (hp : BdsParams lam mu 0 rho) (hl : 0 < lam) (hr : 0 < rho)
    (hT : 0 < T) :
    bdsLabelled (ι := ι) hp T = bdsLaw hp T {a : Planar | a.count = Fintype.card ι} •
      (bdPrior lam mu rho T).map (Prod.mk fun _ : ι => (0 : ℝ)) := by
  have hP := isProbabilityMeasure_bdPrior (ι := ι) (d := mu) (mul_pos hr hl) hT
  set o : ι → ℝ := fun _ => 0
  set g := bdG lam mu rho
  set κ := ENNReal.ofReal (1 / (4 * rho)) ^ (Fintype.card ι - 1 + 1) / iidConst ι
  set w := (∏ a, tipWeight rho 0 (o a)) * edgeTipFac g T o
  set C := ((Fintype.card ι).factorial : ℝ≥0∞)⁻¹ * (w * (2 ^ (Fintype.card ι - 1) *
    (κ * ENNReal.ofReal (bdCountW lam mu rho T (Fintype.card ι - 1)))))
  have hκ : κ ≠ ∞ := ENNReal.div_ne_top (by finiteness) iidConst_ne_zero
  have key : ∀ A, MeasurableSet A → bdsLabelled (ι := ι) hp T A
      = C * bdPrior lam mu rho T (Prod.mk o ⁻¹' A) := by
    intro A hA
    have hF : Measurable (A.indicator (1 : (ι → ℝ) × TimeTree ι → ℝ≥0∞)) :=
      measurable_one.indicator hA
    -- the tips are at the present: the integrand is supported on `o`
    have hin : ∀ s : ι → ℝ, (∏ a, tipWeight rho 0 (s a)) * edgeTipFac g T s *
        (2 ^ (Fintype.card ι - 1) * ∑ r : RankedTrees ι, ∫⁻ y in {y | StrictMono y},
          edgeCoreDens lam g T s r.1 y * A.indicator 1 (s, treeOfHeights s r.1 y))
        = ({o} : Set (ι → ℝ)).indicator (fun _ => w * (2 ^ (Fintype.card ι - 1) *
          (κ * (ENNReal.ofReal (bdCountW lam mu rho T (Fintype.card ι - 1)) *
            bdPrior lam mu rho T (Prod.mk o ⁻¹' A))))) s := by
      intro s
      by_cases hs : s = o
      · rw [hs]
        have hφ : Measurable fun t => A.indicator (1 : (ι → ℝ) × TimeTree ι → ℝ≥0∞) (o, t) :=
          hF.comp measurable_prodMk_left
        have hint : ∫⁻ t, A.indicator (1 : (ι → ℝ) × TimeTree ι → ℝ≥0∞) (o, t) ∂bdPrior lam mu rho T
            = bdPrior lam mu rho T (Prod.mk o ⁻¹' A) :=
          lintegral_indicator_one (measurable_prodMk_left hA)
        rw [indicator_of_mem (mem_singleton _), ← hint,
          lintegral_bdCountW_smul_bdPrior (mul_pos hr hl) hT hφ]
        refine congrArg (fun x => w * (2 ^ (Fintype.card ι - 1) * x)) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← lintegral_const_mul' _ _ hκ, ← lintegral_indicator PointProcess.measurableSet_strictMono,
          ← lintegral_indicator (measurableSet_validHeights _ r.1)]
        refine lintegral_congr fun y => ?_
        have h := edgeCoreDens_bdG (d := mu) (T := T) hl hr o r.1 y
        rw [indicator_mul_left, h]
        by_cases hy : y ∈ validHeights o r.1
        · rw [indicator_of_mem hy, indicator_of_mem hy, mul_assoc]
        · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
      · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
          by_contra h; push Not at h; exact hs (funext h)
        rw [indicator_of_notMem (by simpa using hs), Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [tipWeight, hi])]
        simp
    have hpt : (Measure.pi fun _ : ι => bdsTipRef) {o} = 1 := by
      rw [← univ_pi_singleton, Measure.pi_pi]
      simp [bdsTipRef, o]
    rw [← lintegral_indicator_one hA, bdsLabelled, lintegral_smul_measure,
      lintegral_finsetSum_measure]
    simp only [lintegral_map hF (measurable_labelled _), labelled]
    rw [(edgeSolution_bd (d := mu) (mul_pos hr hl)).bdsLaw_labelled hp hl hT.le hF]
    rw [lintegral_congr hin, lintegral_indicator (measurableSet_singleton o), lintegral_const,
      Measure.restrict_apply_univ, hpt, mul_one, smul_eq_mul]
    simp only [C, mul_assoc]
  have hC : C = bdsLaw hp T {a : Planar | a.count = Fintype.card ι} := by
    rw [← bdsLabelled_univ hp T, key univ MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
  ext A hA
  rw [key A hA, hC, smul_apply, smul_eq_mul, Measure.map_apply measurable_prodMk_left hA]

/-- Integrals against the labelled law, for `ψ = 0`. -/
theorem lintegral_bdsLabelled_psi_zero (hp : BdsParams lam mu 0 rho) (hl : 0 < lam) (hr : 0 < rho)
    (hT : 0 < T) {F : (ι → ℝ) × TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂bdsLabelled hp T = bdsLaw hp T {a : Planar | a.count = Fintype.card ι} *
      ∫⁻ t, F (fun _ => 0, t) ∂bdPrior lam mu rho T := by
  rw [bdsLabelled_psi_zero hp hl hr hT, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hF measurable_prodMk_left]

/-- `n` sampled tips have positive probability. -/
theorem bdsLaw_count_card_pos (hp : BdsParams lam mu 0 rho) (hl : 0 < lam) (hr : 0 < rho)
    (hT : 0 < T) : 0 < bdsLaw hp T {a : Planar | a.count = Fintype.card ι} := by
  rw [bdsLaw_count_card hp hl hT.le, ENNReal.ofReal_pos, bdCountW, bdF']
  have h1 := bdW_pos (d := mu) (mul_pos hr hl) hT
  have h2 := bdF_pos (d := mu) (mul_pos hr hl) hT.le
  positivity

/-- **The birth-death prior given the origin is the conditional law of the forward process**: the
law of the labelled reconstructed tree from a lineage at height `T`, given that it has `n` sampled
tips, for every `λ > 0`, `μ ≥ 0` and `ρ ∈ (0, 1]`, `λ = μ` included. -/
@[cites nee1994 aldous2005 gernhard2008 stadler2009
  "the reconstructed process given the origin and the number of sampled tips"]
theorem bdPrior_eq_bdsLabelled (hp : BdsParams lam mu 0 rho) (hl : 0 < lam) (hr : 0 < rho)
    (hT : 0 < T) :
    bdPrior (ι := ι) lam mu rho T
      = (bdsLaw hp T {a : Planar | a.count = Fintype.card ι})⁻¹ •
          (bdsLabelled hp T).map Prod.snd := by
  rw [bdsLabelled_psi_zero hp hl hr hT, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_map measurable_snd
    measurable_prodMk_left, smul_smul, ENNReal.inv_mul_cancel
      (bdsLaw_count_card_pos hp hl hr hT).ne' (measure_ne_top _ _), one_smul]
  exact Measure.map_id.symm

end Prior

end PhyloLean
