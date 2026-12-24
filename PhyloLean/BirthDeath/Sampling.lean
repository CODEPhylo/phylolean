import PhyloLean.Cites
import PhyloLean.BirthDeath.ParamKernel
import PhyloLean.BirthDeath.SamplingFunctions

/-!
# The birth-death-sampling model on trees with dated tips

The birth-death process with birth rate `λ`, death rate `μ`, sampling through time at rate `ψ`
(a sampled lineage is removed), sampling probability `ρ` at the present and time of origin `T`
(Stadler 2010; Stadler et al. 2012). For a tree with `n` tips sampled at the heights `s i ≥ 0` (the present is `0`) and
node heights `x j < T`, the probability density of the tree and of its sampling times is, up to a
constant that depends only on `n`, the product of a factor for the edge above the root, one for
each node and one for each tip:

  `g T · ∏_j λ g (x j) · ∏_{i, s i > 0} ψ / g (s i) · ∏_{i, s i = 0} 4 ρ`,

with `g = 1 / B²` the function of `SamplingFunctions`, which solves the equation of the probability
that a lineage has a single sampled descendant. Each edge from height `top` down to height `bot`
contributes `g top / g bot`; a node at `x` closes one edge and opens two, which gives `λ g x`; a tip
sampled through time closes an edge with `ψ`, and a tip at the present with `ρ / g 0 = 4 ρ`.

This is a density of the tree *and* of its sampling times. With the sampling times given, as for
the coalescent with dated tips, the law of the tree is its normalisation, `bdsPrior`. Its total
mass, the density of the sampling times, has no closed form; it is finite (`bdsMeasure_lt_top`).

**The check.** With no sampling through time (`ψ = 0`) and all the tips at the present, the
normalised law is the birth-death prior of `BirthDeath/Prior` (`bdsPrior_eq_bdPrior`): the node
factor `λ g` is a constant times the node depth density of Lambert and Stadler. So Stadler's
formula for serially sampled trees and the coalescent point process description agree. This needs
`λ ≠ μ`: at `λ = μ`, `ψ = 0` the constant `c₁` is `0`, `c₂` is a division by zero and `bdsPrior` does
not describe the process (`bdsG_self`); `bdPrior` does, by `bdsLabelled_psi_zero` in
`Forward/ExtantOnly`.

**Against the forward process.** That this is the law of the forward process is proved in
`BirthDeath/Forward` (`bdsLaw_labelled`, `lintegral_bdsLabelled_eq_bdsPrior`). Forward
simulations in `scripts/birth-death-sampling` agree with it, jointly and conditionally on the
sampling times, to within about one standard error. The total mass is
positive, so `bdsPrior` is a probability measure, in `BirthDeath/SamplingPositive`.

| Object | Meaning |
|---|---|
| `bdsTip y` | the factor of a tip sampled at height `y`: `4 ρ` at the present, `ψ / g y` before |
| `bdsHeights T k x` | the factor of the origin and the nodes, `g T ∏_j λ g (x j)`, on positive increasing `x` below `T` |
| `bdsDens s` | the density on tree space, for the sampling times `s` |
| `bdsMeasure s` | `refMeasure s` with the density `bdsDens s` |
| `bdsPrior s` | its normalisation: the law of the tree given the sampling times |

| Theorem | Statement |
|---|---|
| `bdsMeasure_lt_top` | the total mass is finite |
| `isProbabilityMeasure_bdsPrior` | given positive mass, `bdsPrior` is a probability measure |
| `bdsG_psi_zero` | for `ψ = 0`, `g x = e^{(λ - μ) x} / (4 F x ²)` |
| `bdsMeasure_eq_smul_bdPrior` | for `ψ = 0` and the tips at `0`, `bdsMeasure` is a positive multiple of `bdPrior` |
| `bdsPrior_eq_bdPrior` | **so the normalised law is the birth-death prior** |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable (lam mu psi rho T : ℝ)

/-- The factor of a tip sampled at height `y`: `4 ρ` at the present, `ψ / g y` before. -/
noncomputable def bdsTip (y : ℝ) : ℝ := if y = 0 then 4 * rho else psi / bdsG lam mu psi rho y

/-- The factor of the origin at `T` and of the nodes at `x`, `g T ∏_j λ g (x j)`, on the positive
increasing vectors below `T`. -/
noncomputable def bdsHeights (k : ℕ) (x : Fin k → ℝ) : ℝ≥0∞ :=
  ({x : Fin k → ℝ | ∀ j, x j < T} ∩ posIncr k).indicator
    (fun x => ENNReal.ofReal (bdsG lam mu psi rho T) *
      ∏ j, ENNReal.ofReal (lam * bdsG lam mu psi rho (x j))) x

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The density of the birth-death-sampling model on tree space, for the sampling times `s`. -/
noncomputable def bdsDens (s : ι → ℝ) : TimeTree ι → ℝ≥0∞ :=
  rankTreeDens fun _ x => (∏ i, ENNReal.ofReal (bdsTip lam mu psi rho (s i))) *
    bdsHeights lam mu psi rho T (Fintype.card ι - 1) x

/-- `refMeasure s` with the density of the birth-death-sampling model: a measure on trees whose
total mass is the density of the sampling times `s`. -/
@[cites stadler2010 stadler2012]
noncomputable def bdsMeasure [Nonempty ι] (s : ι → ℝ) : Measure (TimeTree ι) :=
  (refMeasure s).withDensity (bdsDens lam mu psi rho T s)

/-- **The birth-death-sampling prior** given the sampling times: the normalisation of
`bdsMeasure`. -/
noncomputable def bdsPrior [Nonempty ι] (s : ι → ℝ) : Measure (TimeTree ι) :=
  (bdsMeasure lam mu psi rho T s Set.univ)⁻¹ • bdsMeasure lam mu psi rho T s

variable {lam mu psi rho T}

theorem continuous_bdsG_on (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) :
    ContinuousOn (bdsG lam mu psi rho) (Ici 0) := by
  unfold bdsG
  exact continuousOn_const.div (continuous_bdsB.pow 2).continuousOn
    fun x hx => pow_ne_zero 2 (bdsB_pos hc1 hc2 hx).ne'

theorem measurable_bdsG : Measurable (bdsG lam mu psi rho) := by
  unfold bdsG
  exact measurable_const.div (continuous_bdsB.measurable.pow_const 2)

theorem measurable_bdsHeights (k : ℕ) : Measurable (bdsHeights lam mu psi rho T k) := by
  unfold bdsHeights
  refine Measurable.indicator (measurable_const.mul (Finset.measurable_prod _ fun j _ =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (measurable_bdsG.comp (measurable_pi_apply j))))) ?_
  have e : {x : Fin k → ℝ | ∀ j, x j < T} = ⋂ j, {x | x j < T} := by ext; simp
  rw [e]
  exact (MeasurableSet.iInter fun j => measurableSet_lt (measurable_pi_apply j)
    measurable_const).inter (measurableSet_posIncr k)

theorem measurable_bdsDens (s : ι → ℝ) : Measurable (bdsDens lam mu psi rho T s) :=
  measurable_rankTreeDens fun _ => measurable_const.mul (measurable_bdsHeights _)

/-- **The total mass is finite.** -/
theorem bdsMeasure_lt_top [Nonempty ι] (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) (s : ι → ℝ) :
    bdsMeasure lam mu psi rho T s Set.univ < ∞ := by
  set k := Fintype.card ι - 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max T 0)).exists_bound_of_continuousOn
    ((continuous_bdsG_on hc1 hc2).mono fun x hx => hx.1)
  set K : ℝ≥0∞ := (∏ i, ENNReal.ofReal (bdsTip lam mu psi rho (s i))) *
    (ENNReal.ofReal (bdsG lam mu psi rho T) * ENNReal.ofReal (lam * M) ^ k)
  set box := Set.pi Set.univ fun _ : Fin k => Icc (0 : ℝ) (max T 0)
  have hbound : ∀ x, (∏ i, ENNReal.ofReal (bdsTip lam mu psi rho (s i))) *
      bdsHeights lam mu psi rho T k x ≤ box.indicator (fun _ => K) x := by
    intro x
    unfold bdsHeights
    by_cases hx : x ∈ {x : Fin k → ℝ | ∀ j, x j < T} ∩ posIncr k
    · have hxb : x ∈ box := fun j _ =>
        ⟨(hx.2.2 j).le, (hx.1 j).le.trans (le_max_left _ _)⟩
      rw [indicator_of_mem hx, indicator_of_mem hxb]
      have hp : ∏ j, ENNReal.ofReal (lam * bdsG lam mu psi rho (x j))
          ≤ ENNReal.ofReal (lam * M) ^ k := by
        calc ∏ j, ENNReal.ofReal (lam * bdsG lam mu psi rho (x j))
            ≤ ∏ _j : Fin k, ENNReal.ofReal (lam * M) :=
              Finset.prod_le_prod fun j _ => ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
                  (by simpa using hM (x j) (hxb j (mem_univ j)))) hl.le)
          _ = _ := by simp
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hp)
    · rw [indicator_of_notMem hx, mul_zero]; exact bot_le
  unfold bdsMeasure bdsDens
  rw [withDensity_rankTreeDens_apply (g := fun _ x =>
      (∏ i, ENNReal.ofReal (bdsTip lam mu psi rho (s i))) *
        bdsHeights lam mu psi rho T (Fintype.card ι - 1) x)
    (fun _ => measurable_const.mul (measurable_bdsHeights _)) s MeasurableSet.univ]
  refine ENNReal.sum_lt_top.2 fun r _ => ?_
  calc ∫⁻ x in validHeights s r.1 ∩ treeOfHeights s r.1 ⁻¹' univ,
        (∏ i, ENNReal.ofReal (bdsTip lam mu psi rho (s i))) * bdsHeights lam mu psi rho T k x
      ≤ ∫⁻ x, box.indicator (fun _ => K) x := (setLIntegral_le_lintegral _ _).trans
        (lintegral_mono hbound)
    _ < ∞ := by
      rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
        volume_pi_pi]
      refine ENNReal.mul_lt_top ?_ (ENNReal.prod_lt_top fun _ _ => by simp)
      exact ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))

theorem isProbabilityMeasure_bdsPrior [Nonempty ι] (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) (s : ι → ℝ)
    (h0 : bdsMeasure lam mu psi rho T s Set.univ ≠ 0) :
    IsProbabilityMeasure (bdsPrior lam mu psi rho T s) :=
  ⟨by rw [bdsPrior, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 (bdsMeasure_lt_top hl hc1 hc2 s).ne]⟩

/-! ### No sampling through time: the birth-death prior -/

/-- For `ψ = 0`, `g x = e^{(λ - μ) x} / (4 F x ²)`, with `F = bdF λ μ ρ`. -/
theorem bdsG_psi_zero (hbd : lam ≠ mu) (x : ℝ) :
    bdsG lam mu 0 rho x = Real.exp ((lam - mu) * x) / (4 * bdF lam mu rho x ^ 2) := by
  set r := lam - mu with hr
  have hr0 : r ≠ 0 := sub_ne_zero.2 hbd
  have hc1 : bdsC1 lam mu 0 = |r| := by
    unfold bdsC1; rw [sub_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
  set u := Real.exp (r * x / 2) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have e1 : Real.exp (r * x) = u ^ 2 := by rw [hu, ← Real.exp_nat_mul]; ring_nf
  have e2 : Real.exp (-(r * x / 2)) = u⁻¹ := by rw [hu, Real.exp_neg]
  -- `B = 2 e^{-r x / 2} F`
  have hB : bdsB lam mu 0 rho x = 2 * u⁻¹ * bdF lam mu rho x := by
    rw [bdF_eq hbd, ← hr, e1]
    unfold bdsB bdsC2
    rw [hc1]
    rcases lt_or_gt_of_ne hr0 with hneg | hpos
    · rw [abs_of_neg hneg, show -r * x / 2 = -(r * x / 2) by ring, neg_neg, e2]
      field_simp
      ring
    · rw [abs_of_pos hpos, e2]
      field_simp
      ring
  have hF : 0 < bdF lam mu rho x ∨ bdF lam mu rho x ≤ 0 := lt_or_ge 0 _
  unfold bdsG
  rw [hB, e1]
  field_simp
  ring

theorem bdsC1_psi_zero_pos (hbd : lam ≠ mu) : 0 < bdsC1 lam mu 0 := by
  unfold bdsC1
  rw [sub_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
  exact abs_pos.2 (sub_ne_zero.2 hbd)

theorem bdsC2_psi_zero_gt (hl : 0 < lam) (hbd : lam ≠ mu) (hr : 0 < rho) :
    -1 < bdsC2 lam mu 0 rho := by
  have hc := bdsC1_psi_zero_pos (mu := mu) hbd
  have : lam - mu - 2 * lam * rho - 0 < bdsC1 lam mu 0 := by
    unfold bdsC1
    simp only [sub_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
    nlinarith [le_abs_self (lam - mu), mul_pos hl hr]
  unfold bdsC2
  rw [lt_div_iff₀ hc]
  linarith

/-- For `ψ = 0`, the node factor `λ g` is a constant times the node depth density of the
birth-death process: `λ g x = (1 - 1 / F T) / (4 ρ) · F' x / F x ² / (1 - 1 / F T)`. -/
theorem lam_mul_bdsG_psi_zero (hbd : lam ≠ mu) (hr : rho ≠ 0)
    (hc : 1 - 1 / bdF lam mu rho T ≠ 0) (x : ℝ) :
    lam * bdsG lam mu 0 rho x
      = (1 - 1 / bdF lam mu rho T) / (4 * rho) *
          (bdF' lam mu rho x / bdF lam mu rho x ^ 2 / (1 - 1 / bdF lam mu rho T)) := by
  rw [bdsG_psi_zero hbd, bdF']
  field_simp

variable [Nonempty ι]

/-- The constant by which `bdsMeasure` exceeds `bdPrior` when `ψ = 0` and the tips are at `0`. -/
noncomputable def bdsConst (ι : Type*) [Fintype ι] [DecidableEq ι] (lam mu rho T : ℝ) : ℝ≥0∞ :=
  (∏ _i : ι, ENNReal.ofReal (4 * rho)) * (ENNReal.ofReal (bdsG lam mu 0 rho T) *
    ENNReal.ofReal ((1 - 1 / bdF lam mu rho T) / (4 * rho)) ^ (Fintype.card ι - 1)) / iidConst ι

theorem iidConst_ne_zero : iidConst ι ≠ 0 := by
  unfold iidConst
  exact ENNReal.div_ne_zero.2 ⟨by simp [Nat.factorial_ne_zero], by simp⟩

/-- **With `ψ = 0` and the tips at the present, `bdsMeasure` is a multiple of the birth-death
prior.** -/
theorem bdsMeasure_eq_smul_bdPrior (hbd : lam ≠ mu) (hr : 0 < rho) (hl : 0 < lam)
    (hT : 0 < T) :
    bdsMeasure lam mu 0 rho T (fun _ : ι => (0 : ℝ))
      = bdsConst ι lam mu rho T • bdPrior lam mu rho T := by
  set k := Fintype.card ι - 1
  set c := 1 - 1 / bdF lam mu rho T with hcdef
  have hF := one_lt_bdF (d := mu) (mul_pos hr hl) hT
  have hc : 0 < c := by
    rw [hcdef, sub_pos, div_lt_one (by linarith)]; exact hF
  set κ := c / (4 * rho)
  have hκ : 0 ≤ κ := by positivity
  -- the factor of each node
  have hnode : ∀ y, 0 < y → y < T → ENNReal.ofReal (lam * bdsG lam mu 0 rho y)
      = ENNReal.ofReal κ * bdDepth lam mu rho T y := by
    intro y hy0 hyT
    rw [lam_mul_bdsG_psi_zero (T := T) hbd hr.ne' hc.ne' y, ENNReal.ofReal_mul hκ, bdDepth,
      indicator_of_mem (show y ∈ Ioo 0 T from ⟨hy0, hyT⟩)]
  have hrank : ∀ x : Fin k → ℝ,
      (∏ i : ι, ENNReal.ofReal (bdsTip lam mu 0 rho ((fun _ : ι => (0 : ℝ)) i))) *
          bdsHeights lam mu 0 rho T k x
        = bdsConst ι lam mu rho T *
          (posIncr k).indicator (fun x => iidConst ι * ∏ j, bdDepth lam mu rho T (x j)) x := by
    intro x
    have htip : ∀ i : ι, bdsTip lam mu 0 rho ((fun _ : ι => (0 : ℝ)) i) = 4 * rho := fun _ => by
      unfold bdsTip; rw [ite_eq_left_iff.2 fun h => absurd rfl h]
    rw [Finset.prod_congr rfl fun i _ => congrArg ENNReal.ofReal (htip i)]
    unfold bdsHeights
    by_cases hP : x ∈ posIncr k
    · rw [indicator_of_mem hP]
      by_cases hTx : ∀ j, x j < T
      · rw [indicator_of_mem (show x ∈ {x : Fin k → ℝ | ∀ j, x j < T} ∩ posIncr k from ⟨hTx, hP⟩)]
        have hprod : ∏ j, ENNReal.ofReal (lam * bdsG lam mu 0 rho (x j))
            = ENNReal.ofReal κ ^ k * ∏ j, bdDepth lam mu rho T (x j) := by
          rw [Finset.prod_congr rfl fun j _ => hnode (x j) (hP.2 j) (hTx j), Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod, bdsConst, ← mul_assoc (_ / iidConst ι), ENNReal.div_mul_cancel iidConst_ne_zero
          iidConst_ne_top]
        ring
      · push Not at hTx
        obtain ⟨j, hj⟩ := hTx
        rw [indicator_of_notMem (fun (h : x ∈ {x : Fin k → ℝ | ∀ j, x j < T} ∩ posIncr k) =>
            absurd (h.1 j) (not_lt.2 hj)),
          Finset.prod_eq_zero (Finset.mem_univ j) (show bdDepth lam mu rho T (x j) = 0 from
            indicator_of_notMem (fun (h : x j ∈ Ioo 0 T) => absurd h.2 (not_lt.2 hj)) _)]
        simp
    · rw [indicator_of_notMem hP, indicator_of_notMem
        (fun (h : x ∈ {x : Fin k → ℝ | ∀ j, x j < T} ∩ posIncr k) => hP h.2)]
      simp
  have hdens : bdsDens lam mu 0 rho T (fun _ : ι => (0 : ℝ))
      = bdsConst ι lam mu rho T • iidDens (bdDepth lam mu rho T) := by
    funext t
    simp only [bdsDens, iidDens, rankTreeDens, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · exact hrank _
    · simp
  rw [bdsMeasure, hdens, withDensity_smul _ (measurable_iidDens (measurable_bdDepth _ _ _ _))]
  rfl

/-- **With no sampling through time and the tips at the present, the birth-death-sampling model
is the birth-death prior**: Stadler's density for serially sampled trees, normalised, is the law of
Lambert and Stadler's coalescent point process with exchangeable labels. -/
theorem bdsPrior_eq_bdPrior (hbd : lam ≠ mu) (hr : 0 < rho) (hl : 0 < lam) (hT : 0 < T) :
    bdsPrior lam mu 0 rho T (fun _ : ι => (0 : ℝ)) = bdPrior lam mu rho T := by
  have := isProbabilityMeasure_bdPrior (ι := ι) (d := mu) (mul_pos hr hl) hT
  have hF := one_lt_bdF (d := mu) (mul_pos hr hl) hT
  have hK0 : bdsConst ι lam mu rho T ≠ 0 := by
    unfold bdsConst
    refine ENNReal.div_ne_zero.2 ⟨mul_ne_zero ?_ (mul_ne_zero ?_ (pow_ne_zero _ ?_)),
      iidConst_ne_top⟩
    · exact Finset.prod_ne_zero_iff.2 fun _ _ => by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    · rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact bdsG_pos (bdsC1_psi_zero_pos hbd) (bdsC2_psi_zero_gt hl hbd hr) hT.le
    · rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      have : 1 / bdF lam mu rho T < 1 := by rw [div_lt_one (by linarith)]; exact hF
      have : 0 < 1 - 1 / bdF lam mu rho T := by linarith
      positivity
  have hKt : bdsConst ι lam mu rho T ≠ ∞ := by
    unfold bdsConst
    exact ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ =>
      ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))) iidConst_ne_zero
  rw [bdsPrior, bdsMeasure_eq_smul_bdPrior hbd hr hl hT, smul_apply, measure_univ,
    smul_eq_mul, mul_one, smul_smul, ENNReal.inv_mul_cancel hK0 hKt, one_smul]

end PhyloLean
