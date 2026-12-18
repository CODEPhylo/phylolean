import PhyloLean.BirthDeath.Forward.SampleCountSA
import PhyloLean.BirthDeath.Forward.Root

/-!
# The first step with removal probability `r`: one sample, and the root

The analogues of `OneSample` and `Root` for the process with removal probability `r`
(`ProcessSA`). The homogeneous part of the linear first-step equation is unchanged: a birth with
one daughter unsampled passes the outcome of the other on, with weight `2 λ p₀`, and `p₀` does not
depend on `r` (`bdsrExt_eq_bdsP0`). So `g` and `eq_linG` apply as they are; only the sources
change.

**One sample.** A sampling without removal leaves exactly one sample when the continuing lineage
leaves none: the source of one sample at `y` is `ψ (r + (1 - r) p₀ y)` in place of `ψ`, and

  `P_h(one sample, in A) = g h · (4 ρ 1_A(0) + ∫₀ʰ 1_A(s) ψ (r + (1 - r) p₀ s) / g s ds)`.

This is the fossil tip factor `ψ (r + (1 - r) p₀ s) / g s` of `saDens`.

**The root.** For outcomes with at least two samples the root, the oldest node of the
reconstructed tree, is either a birth with both daughters sampled (weight `λ`) or a sampled
ancestor whose continuing lineage is sampled (weight `ψ (1 - r)`):

  `P_h(S) = ∫₀ʰ g h / g x · (λ (P_x ⊗ P_x)(join_x⁻¹ S ∩ both) + ψ (1 - r) P_x(sa_x⁻¹ S)) dx`.

| Object | Meaning |
|---|---|
| `bdsrOne hp A h` | the probability that a lineage at height `h` leaves one sample, in `A` |
| `bdsrOneG A h` | the closed form `g h · (4 ρ 1_A(0) + ∫₀ʰ 1_A(s) ψ (r + (1 - r) p₀ s) / g s ds)` |
| `bdsrSA hp S y` | `P_y(sa_y⁻¹ S)`: a sampled ancestor at `y` over a continuing lineage, in `S` |

| Theorem | Statement |
|---|---|
| `bdsrOne_eq_bdsrOneG` | **the probability of one sample in `A` is the closed form** |
| `bdsrLaw_root` | **the root decomposition, with a birth or a sampled ancestor at the root** |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace Planar

theorem sa_of_count_zero (y : ℝ) {a : Planar} (ha : a.count = 0) : sa y a = tip y := by
  unfold sa join; simp [show a.1 = 0 from ha, tip]

theorem sa_preimage_oneIn (y : ℝ) (A : Set ℝ) :
    sa y ⁻¹' oneIn A = {a | a ∈ noSample ∧ y ∈ A} := by
  ext a
  simp only [mem_preimage, mem_ofPred_eq, noSample]
  by_cases ha : a.count = 0
  · rw [sa_of_count_zero y ha, tip_mem_oneIn]; simp [ha]
  · simp only [oneIn, mem_ofPred_eq, count_sa, ha, false_and, iff_false]
    omega

theorem sa_preimage_twoPlus_empty (y : ℝ) {S : Set Planar} (hS : S ⊆ twoPlus) {a : Planar}
    (ha : a.count = 0) : a ∉ sa y ⁻¹' S := by
  rw [mem_preimage, sa_of_count_zero y ha]; exact fun h => tip_notMem_twoPlus y (hS h)

end Planar

variable {lam mu psi rho r : ℝ} (hp : BdsrParams lam mu psi rho r)

theorem measurable_bdsrExt : Measurable (bdsrExt hp) :=
  ((bdsrLaw hp).measurable_coe Planar.measurableSet_noSample).ennreal_toReal

theorem bdsrExt_nonneg (h : ℝ) : 0 ≤ bdsrExt hp h := ENNReal.toReal_nonneg

theorem bdsrExt_le_one (h : ℝ) : bdsrExt hp h ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact bdsrExtE_le_one hp h)

theorem ofReal_bdsrExt (h : ℝ) : ENNReal.ofReal (bdsrExt hp h) = bdsrExtE hp h :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsrExtE_le_one hp h))

/-- The probability of no sample, for the process with removal, agrees with that for `r` on
`[0, ∞)`. -/
theorem bdsExt_eq_bdsrExt (hl : 0 < lam) (hpsi : 0 < psi) {y : ℝ} (hy : 0 ≤ y) :
    bdsExt hp.toBdsParams y = bdsrExt hp y := by
  rw [bdsExt_eq_bdsP0 _ hl (bdsC1_pos hl hpsi) (bdsC2_gt hl hpsi hp.rho_nonneg) hy,
    bdsrExt_eq_bdsP0 hp hl hpsi hy]

/-! ### One sample -/

/-- The probability that a lineage at height `h` leaves one sample, at a height in `A`, in
`ℝ≥0∞`. -/
noncomputable def bdsrOneE (A : Set ℝ) (h : ℝ) : ℝ≥0∞ := bdsrLaw hp h (Planar.oneIn A)

/-- The first step for one sample. -/
theorem bdsrOneE_eq {A : Set ℝ} (hA : MeasurableSet A) (h : ℝ) :
    bdsrOneE hp A h = ∫⁻ u, (if u < h then
        ENNReal.ofReal (lam / bdsRate lam mu psi) *
            (2 * (bdsrExtE hp (h - u) * bdsrOneE hp A (h - u)))
          + ENNReal.ofReal (psi * r / bdsRate lam mu psi) * A.indicator 1 (h - u)
          + ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) *
            (bdsrExtE hp (h - u) * A.indicator 1 (h - u))
      else ENNReal.ofReal rho * A.indicator 1 0) ∂expMeasure (bdsRate lam mu psi) := by
  unfold bdsrOneE
  conv_lhs => rw [← bdsrStep_bdsrLaw hp]
  rw [bdsrStep_apply _ h (Planar.measurableSet_oneIn hA)]
  refine lintegral_congr fun u => ?_
  split_ifs
  · rw [bdsrEvent_apply, bdsBirth_apply _ _ (Planar.measurableSet_oneIn hA),
      bdsrSample_apply _ _ (Planar.measurableSet_oneIn hA),
      Planar.join_preimage_oneIn, measure_union (Planar.disjoint_oneIn A)
        ((Planar.measurableSet_oneIn hA).prod Planar.measurableSet_noSample),
      Measure.prod_prod, Measure.prod_prod,
      Measure.dirac_apply' _ (Planar.measurableSet_oneIn hA),
      indicator_of_notMem (Planar.empty_notMem_oneIn A),
      Measure.dirac_apply' _ (Planar.measurableSet_oneIn hA), Planar.sa_preimage_oneIn]
    unfold bdsrExtE
    by_cases hy : h - u ∈ A
    · simp only [hy, and_true, ofPred_mem_eq]
      rw [indicator_of_mem (Planar.tip_mem_oneIn.2 hy), indicator_of_mem hy, Pi.one_apply,
        Pi.one_apply]; ring
    · simp only [hy, and_false, ofPred_false, measure_empty]
      rw [indicator_of_notMem (mt Planar.tip_mem_oneIn.1 hy), indicator_of_notMem hy]; ring
  · simp only [bdsPresent, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (Planar.measurableSet_oneIn hA),
      indicator_of_notMem (Planar.empty_notMem_oneIn A), mul_zero, add_zero]
    by_cases h0 : (0 : ℝ) ∈ A
    · rw [indicator_of_mem (Planar.tip_mem_oneIn.2 h0), indicator_of_mem h0]; rfl
    · rw [indicator_of_notMem (mt Planar.tip_mem_oneIn.1 h0), indicator_of_notMem h0]

/-- **The probability that a lineage at height `h` leaves one sample, at a height in `A`.** -/
noncomputable def bdsrOne (A : Set ℝ) (h : ℝ) : ℝ := (bdsrOneE hp A h).toReal

theorem bdsrOneE_le_one (A : Set ℝ) (h : ℝ) : bdsrOneE hp A h ≤ 1 := prob_le_one

theorem ofReal_bdsrOne (A : Set ℝ) (h : ℝ) : ENNReal.ofReal (bdsrOne hp A h) = bdsrOneE hp A h :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsrOneE_le_one hp A h))

theorem bdsrOne_nonneg (A : Set ℝ) (h : ℝ) : 0 ≤ bdsrOne hp A h := ENNReal.toReal_nonneg

theorem bdsrOne_le_one (A : Set ℝ) (h : ℝ) : bdsrOne hp A h ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact bdsrOneE_le_one hp A h)

theorem measurable_bdsrOne {A : Set ℝ} (hA : MeasurableSet A) : Measurable (bdsrOne hp A) :=
  ((bdsrLaw hp).measurable_coe (Planar.measurableSet_oneIn hA)).ennreal_toReal

/-- The source of one sample at `y`: `ψ 1_A(y) (r + (1 - r) p)`. -/
noncomputable def oneSrc (psi r : ℝ) (A : Set ℝ) (p : ℝ) (y : ℝ) : ℝ :=
  psi * A.indicator 1 y * (r + (1 - r) * p)

include hp in
theorem oneSrc_nonneg (A : Set ℝ) {p : ℝ} (hp0 : 0 ≤ p) (y : ℝ) : 0 ≤ oneSrc psi r A p y := by
  have := hp.psi_nonneg; have := hp.r_nonneg; have := sub_nonneg.2 hp.r_le_one
  have := indicator_one_nonneg A y
  unfold oneSrc; positivity

include hp in
theorem oneSrc_le (A : Set ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : ℝ) :
    oneSrc psi r A p y ≤ psi := by
  have := hp.psi_nonneg; have := hp.r_nonneg; have := sub_nonneg.2 hp.r_le_one
  have h1 := indicator_one_nonneg A y; have h2 := indicator_one_le A y
  have h3 : r + (1 - r) * p ≤ 1 := by nlinarith
  have h4 : 0 ≤ r + (1 - r) * p := by positivity
  unfold oneSrc
  calc psi * A.indicator 1 y * (r + (1 - r) * p) ≤ psi * 1 * 1 := by gcongr
    _ = psi := by ring

/-- **The first-step equation for one sample.** -/
theorem bdsrOne_eq {A : Set ℝ} (hA : MeasurableSet A) {h : ℝ} (hh : 0 ≤ h) :
    bdsrOne hp A h = rho * A.indicator 1 0 * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        (lam / bdsRate lam mu psi * (2 * bdsrExt hp y * bdsrOne hp A y) +
          oneSrc psi r A (bdsrExt hp y) y / bdsRate lam mu psi) := by
  have hr := hp.rate_pos
  have hC : 0 ≤ rho * A.indicator 1 0 := mul_nonneg hp.rho_nonneg (indicator_one_nonneg A 0)
  set f : ℝ → ℝ := fun y => lam / bdsRate lam mu psi * (2 * bdsrExt hp y * bdsrOne hp A y) +
    oneSrc psi r A (bdsrExt hp y) y / bdsRate lam mu psi with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => by
    have := bdsrExt_nonneg hp y; have := bdsrOne_nonneg hp A y
    have := oneSrc_nonneg hp A (bdsrExt_nonneg hp y) y; have := hp.lam_nonneg
    simp only [hf]; positivity
  have e := bdsrOneE_eq hp hA h
  have hpt : ∀ u, (if u < h then
        ENNReal.ofReal (lam / bdsRate lam mu psi) *
            (2 * (bdsrExtE hp (h - u) * bdsrOneE hp A (h - u)))
          + ENNReal.ofReal (psi * r / bdsRate lam mu psi) * A.indicator 1 (h - u)
          + ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) *
            (bdsrExtE hp (h - u) * A.indicator 1 (h - u))
      else ENNReal.ofReal rho * A.indicator 1 0)
      = (if u < h then ENNReal.ofReal (f (h - u)) else ENNReal.ofReal (rho * A.indicator 1 0)) := by
    intro u
    split_ifs
    · have h1 := div_nonneg hp.lam_nonneg hr.le
      have h2 := div_nonneg (mul_nonneg hp.psi_nonneg hp.r_nonneg) hr.le
      have h3 := div_nonneg (mul_nonneg hp.psi_nonneg (sub_nonneg.2 hp.r_le_one)) hr.le
      have h4 := bdsrExt_nonneg hp (h - u)
      have h5 := bdsrOne_nonneg hp A (h - u)
      have h6 := indicator_one_nonneg A (h - u)
      have e1 : f (h - u) = lam / bdsRate lam mu psi * (2 * bdsrExt hp (h - u) *
          bdsrOne hp A (h - u)) + psi * r / bdsRate lam mu psi * A.indicator 1 (h - u) +
          psi * (1 - r) / bdsRate lam mu psi * (bdsrExt hp (h - u) * A.indicator 1 (h - u)) := by
        simp only [hf, oneSrc]; ring
      rw [e1, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul h1,
        ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h3, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul h4, ofReal_indicator_one,
        ofReal_bdsrExt, ofReal_bdsrOne, ENNReal.ofReal_ofNat, mul_assoc 2]
    · rw [ENNReal.ofReal_mul hp.rho_nonneg, ofReal_indicator_one]
  simp_rw [hpt] at e
  rw [lintegral_firstStep (M := lam / bdsRate lam mu psi * 2 + psi / bdsRate lam mu psi) hr hh
    (by simp only [hf, oneSrc]
        exact (measurable_const.mul ((measurable_const.mul (measurable_bdsrExt hp)).mul
          (measurable_bdsrOne hp hA))).add (((measurable_const.mul (measurable_one.indicator hA)).mul
            (measurable_const.add (measurable_const.mul (measurable_bdsrExt hp)))).div_const _))
    hf0 (fun y _ => by
      simp only [hf]
      have h1 := div_nonneg hp.lam_nonneg hr.le
      have := bdsrExt_le_one hp y; have := bdsrExt_nonneg hp y
      have := bdsrOne_le_one hp A y; have := bdsrOne_nonneg hp A y
      have h6 : 2 * bdsrExt hp y * bdsrOne hp A y ≤ 2 := by nlinarith
      have h7 := oneSrc_le hp A (bdsrExt_nonneg hp y) (bdsrExt_le_one hp y) y
      have h8 : oneSrc psi r A (bdsrExt hp y) y / bdsRate lam mu psi ≤ psi / bdsRate lam mu psi :=
        div_le_div_of_nonneg_right h7 hr.le
      gcongr) hC] at e
  rw [bdsrOne, e, ENNReal.toReal_ofReal (add_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hh fun y _ => by have := hf0 y; positivity))]

variable (lam mu psi rho r) in
/-- The closed form: `g h · (4 ρ 1_A(0) + ∫₀ʰ 1_A(s) ψ (r + (1 - r) p₀ s) / g s ds)`. -/
noncomputable def bdsrOneG (A : Set ℝ) (h : ℝ) : ℝ :=
  bdsG lam mu psi rho h * (4 * rho * A.indicator 1 0 +
    ∫ s in (0 : ℝ)..h, A.indicator 1 s *
      (psi * (r + (1 - r) * bdsP0 lam mu psi rho s) / bdsG lam mu psi rho s))

/-- **The probability that a lineage at height `h` leaves exactly one sample, at a height in `A`,
is `g h · (4 ρ 1_A(0) + ∫₀ʰ 1_A(s) ψ (r + (1 - r) p₀ s) / g s ds)`**: the sample is at the present
with weight `4 ρ g h`, and at `s ∈ (0, h)` with density `ψ (r + (1 - r) p₀ s) g h / g s`, sampled
and then removed or with no further sample. -/
theorem bdsrOne_eq_bdsrOneG (hl : 0 < lam) (hpsi : 0 < psi) {A : Set ℝ} (hA : MeasurableSet A)
    {H : ℝ} (hH : 0 ≤ H) :
    bdsrOne hp A H = bdsrOneG lam mu psi rho r A H := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have hr0 : bdsRate lam mu psi ≠ 0 := hp.rate_pos.ne'
  have hσm : Measurable fun s => oneSrc psi r A (bdsrExt hp s) s := by
    unfold oneSrc
    exact (measurable_const.mul (measurable_one.indicator hA)).mul
      (measurable_const.add (measurable_const.mul (measurable_bdsrExt hp)))
  have hσC : ∀ s, |oneSrc psi r A (bdsrExt hp s) s| ≤ psi := fun s => by
    rw [abs_of_nonneg (oneSrc_nonneg hp A (bdsrExt_nonneg hp s) s)]
    exact oneSrc_le hp A (bdsrExt_nonneg hp s) (bdsrExt_le_one hp s) s
  have heq : ∀ h, 0 ≤ h → bdsrOne hp A h = 4 * rho * A.indicator 1 0 / 4 *
      exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        (lam / bdsRate lam mu psi * (2 * bdsExt hp.toBdsParams y * bdsrOne hp A y) +
          oneSrc psi r A (bdsrExt hp y) y / bdsRate lam mu psi) := by
    intro h hh
    rw [bdsrOne_eq hp hA hh, show 4 * rho * A.indicator 1 0 / 4 = rho * A.indicator 1 0 by ring]
    refine congrArg _ (intervalIntegral.integral_congr fun y hy => ?_)
    rw [uIcc_of_le hh] at hy
    simp only [bdsExt_eq_bdsrExt hp hl hpsi hy.1]
  have := eq_linG hp.toBdsParams hl hc1 hc2 hσm hσC (4 * rho * A.indicator 1 0)
    (measurable_bdsrOne hp hA)
    (fun y => by rw [abs_of_nonneg (bdsrOne_nonneg hp A y)]; exact bdsrOne_le_one hp A y)
    heq hH
  rw [this, linG, bdsrOneG]
  refine congrArg _ (congrArg _ (intervalIntegral.integral_congr fun s hs => ?_))
  rw [uIcc_of_le hH] at hs
  simp only [oneSrc, bdsrExt_eq_bdsP0 hp hl hpsi hs.1]
  ring

/-! ### The root -/

/-- `P_y(sa_y⁻¹ S)`: a sampled ancestor at `y` over the continuing lineage, in `S`. -/
noncomputable def bdsrSAE (S : Set Planar) (y : ℝ) : ℝ≥0∞ := bdsrLaw hp y (Planar.sa y ⁻¹' S)

/-- `P_y(sa_y⁻¹ S)`, as a real number. -/
noncomputable def bdsrSA (S : Set Planar) (y : ℝ) : ℝ := (bdsrSAE hp S y).toReal

theorem measurable_bdsrRootE {S : Set Planar} (hS : MeasurableSet S) :
    Measurable (bdsrRootE hp S) := by
  set T : Set (ℝ × Planar × Planar) :=
    {z | Planar.join z.1 z.2.1 z.2.2 ∈ S ∧ z.2 ∈ Planar.both} with hT_def
  have hT : MeasurableSet T :=
    (Planar.measurable_join hS).inter (measurable_snd Planar.measurableSet_both)
  have e : ∀ y, bdsrRootE hp S y = (Kernel.deterministic id measurable_id ×ₖ
      (bdsrLaw hp ×ₖ bdsrLaw hp)) y T := by
    intro y
    rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left hT]
    rfl
  rw [show bdsrRootE hp S = fun y => (Kernel.deterministic id measurable_id ×ₖ
      (bdsrLaw hp ×ₖ bdsrLaw hp)) y T from funext e]
  exact Kernel.measurable_coe _ hT

theorem measurable_bdsrSAE {S : Set Planar} (hS : MeasurableSet S) :
    Measurable (bdsrSAE hp S) := by
  set T : Set (ℝ × Planar) := {z | Planar.sa z.1 z.2 ∈ S} with hT_def
  have hT : MeasurableSet T := Planar.measurable_sa hS
  have e : ∀ y, bdsrSAE hp S y = (Kernel.deterministic id measurable_id ×ₖ bdsrLaw hp) y T := by
    intro y
    rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left hT]
    rfl
  rw [show bdsrSAE hp S = fun y => (Kernel.deterministic id measurable_id ×ₖ bdsrLaw hp) y T
    from funext e]
  exact Kernel.measurable_coe _ hT

theorem bdsrRootE_le_one (S : Set Planar) (y : ℝ) : bdsrRootE hp S y ≤ 1 := prob_le_one

theorem bdsrSAE_le_one (S : Set Planar) (y : ℝ) : bdsrSAE hp S y ≤ 1 := prob_le_one

theorem ofReal_bdsrRoot (S : Set Planar) (y : ℝ) :
    ENNReal.ofReal (bdsrRoot hp S y) = bdsrRootE hp S y :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsrRootE_le_one hp S y))

theorem ofReal_bdsrSA (S : Set Planar) (y : ℝ) : ENNReal.ofReal (bdsrSA hp S y) = bdsrSAE hp S y :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsrSAE_le_one hp S y))

theorem ofReal_bdsrProb (S : Set Planar) (h : ℝ) :
    ENNReal.ofReal (bdsrProb hp S h) = bdsrLaw hp h S :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem bdsrRoot_nonneg (S : Set Planar) (y : ℝ) : 0 ≤ bdsrRoot hp S y := ENNReal.toReal_nonneg

theorem bdsrRoot_le_one (S : Set Planar) (y : ℝ) : bdsrRoot hp S y ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact bdsrRootE_le_one hp S y)

theorem bdsrSA_nonneg (S : Set Planar) (y : ℝ) : 0 ≤ bdsrSA hp S y := ENNReal.toReal_nonneg

theorem bdsrSA_le_one (S : Set Planar) (y : ℝ) : bdsrSA hp S y ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact bdsrSAE_le_one hp S y)

/-- The first step for outcomes with at least two samples. -/
theorem bdsrLaw_twoPlus_eq {S : Set Planar} (hS : MeasurableSet S) (hS2 : S ⊆ Planar.twoPlus)
    (h : ℝ) :
    bdsrLaw hp h S = ∫⁻ u, (if u < h then ENNReal.ofReal (lam / bdsRate lam mu psi) *
        (2 * (bdsrExtE hp (h - u) * bdsrLaw hp (h - u) S) + bdsrRootE hp S (h - u)) +
        ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) * bdsrSAE hp S (h - u)
      else 0) ∂expMeasure (bdsRate lam mu psi) := by
  conv_lhs => rw [← bdsrStep_bdsrLaw hp]
  rw [bdsrStep_apply _ h hS]
  refine lintegral_congr fun u => ?_
  have hE : Measure.dirac Planar.empty S = 0 := by
    rw [Measure.dirac_apply' _ hS, indicator_of_notMem fun h => Planar.empty_notMem_twoPlus (hS2 h)]
  have hT : ∀ y, Measure.dirac (Planar.tip y) S = 0 := fun y => by
    rw [Measure.dirac_apply' _ hS, indicator_of_notMem fun h => Planar.tip_notMem_twoPlus y (hS2 h)]
  split_ifs
  · obtain ⟨hd1, hd2⟩ := Planar.disjoint_twoPlus (h - u) hS2
    rw [bdsrEvent_apply, bdsBirth_apply _ _ hS, bdsrSample_apply _ _ hS,
      Planar.join_preimage_twoPlus _ hS2,
      measure_union hd2 ((Planar.measurable_join_right _ hS).inter Planar.measurableSet_both),
      measure_union hd1 ((hS.prod Planar.measurableSet_noSample)),
      Measure.prod_prod, Measure.prod_prod, hE, hT, mul_zero, mul_zero, add_zero, add_zero]
    unfold bdsrExtE bdsrRootE bdsrSAE
    ring
  · simp [bdsPresent, hE, hT]

/-- **The root decomposition of the reconstructed tree with sampled ancestors**: for a set `S` of
outcomes with at least two samples,
`P_h(S) = ∫₀ʰ g(h)/g(x) (λ (P_x ⊗ P_x)(join_x⁻¹ S ∩ both) + ψ (1 - r) P_x(sa_x⁻¹ S)) dx`: the
root is a birth with both daughters sampled, or a sampled ancestor whose continuing lineage is
sampled. -/
theorem bdsrLaw_root (hl : 0 < lam) (hpsi : 0 < psi) {S : Set Planar} (hS : MeasurableSet S)
    (hS2 : S ⊆ Planar.twoPlus) {H : ℝ} (hH : 0 ≤ H) :
    bdsrProb hp S H = ∫ x in (0 : ℝ)..H, bdsG lam mu psi rho H / bdsG lam mu psi rho x *
      (lam * bdsrRoot hp S x + psi * (1 - r) * bdsrSA hp S x) := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have hr := hp.rate_pos
  have hr0 : bdsRate lam mu psi ≠ 0 := hr.ne'
  have h1r : 0 ≤ 1 - r := sub_nonneg.2 hp.r_le_one
  have hRm : Measurable (bdsrRoot hp S) := (measurable_bdsrRootE hp hS).ennreal_toReal
  have hAm : Measurable (bdsrSA hp S) := (measurable_bdsrSAE hp hS).ennreal_toReal
  have hσm : Measurable fun y => lam * bdsrRoot hp S y + psi * (1 - r) * bdsrSA hp S y :=
    (measurable_const.mul hRm).add (measurable_const.mul hAm)
  have hσ0 : ∀ y, 0 ≤ lam * bdsrRoot hp S y + psi * (1 - r) * bdsrSA hp S y := fun y => by
    have := bdsrRoot_nonneg hp S y; have := bdsrSA_nonneg hp S y; have := hp.psi_nonneg
    positivity
  have hσC : ∀ y, |lam * bdsrRoot hp S y + psi * (1 - r) * bdsrSA hp S y| ≤ lam + psi := by
    intro y
    rw [abs_of_nonneg (hσ0 y)]
    have := bdsrRoot_le_one hp S y; have := bdsrSA_le_one hp S y
    have := bdsrRoot_nonneg hp S y; have := bdsrSA_nonneg hp S y; have := hp.psi_nonneg
    have : psi * (1 - r) ≤ psi := by nlinarith [hp.r_nonneg]
    nlinarith
  have hqm : Measurable (bdsrProb hp S) := ((bdsrLaw hp).measurable_coe hS).ennreal_toReal
  have heq : ∀ h, 0 ≤ h → bdsrProb hp S h = 0 / 4 * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        (lam / bdsRate lam mu psi * (2 * bdsExt hp.toBdsParams y * bdsrProb hp S y) +
          (lam * bdsrRoot hp S y + psi * (1 - r) * bdsrSA hp S y) / bdsRate lam mu psi) := by
    intro h hh
    have e := bdsrLaw_twoPlus_eq hp hS hS2 h
    set f : ℝ → ℝ := fun y => lam / bdsRate lam mu psi * (2 * bdsrExt hp y * bdsrProb hp S y) +
      (lam * bdsrRoot hp S y + psi * (1 - r) * bdsrSA hp S y) / bdsRate lam mu psi with hf
    have hf0 : ∀ y, 0 ≤ f y := fun y => by
      have := bdsrExt_nonneg hp y; have := bdsrProb_nonneg hp S y; have := hσ0 y
      have := hp.lam_nonneg
      simp only [hf]; positivity
    have hpt : ∀ u, (if u < h then ENNReal.ofReal (lam / bdsRate lam mu psi) *
        (2 * (bdsrExtE hp (h - u) * bdsrLaw hp (h - u) S) + bdsrRootE hp S (h - u)) +
        ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) * bdsrSAE hp S (h - u) else 0)
        = (if u < h then ENNReal.ofReal (f (h - u)) else ENNReal.ofReal 0) := by
      intro u
      split_ifs
      · have h1 := div_nonneg hp.lam_nonneg hr.le
        have h2 := div_nonneg (mul_nonneg hp.psi_nonneg h1r) hr.le
        have h3 := bdsrExt_nonneg hp (h - u)
        have h4 := bdsrProb_nonneg hp S (h - u)
        have h5 := bdsrRoot_nonneg hp S (h - u)
        have h6 := bdsrSA_nonneg hp S (h - u)
        have e1 : f (h - u) = lam / bdsRate lam mu psi * (2 * bdsrExt hp (h - u) *
            bdsrProb hp S (h - u) + bdsrRoot hp S (h - u)) +
            psi * (1 - r) / bdsRate lam mu psi * bdsrSA hp S (h - u) := by
          simp only [hf]; field_simp; ring
        rw [e1, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul h1,
          ENNReal.ofReal_mul h2, ENNReal.ofReal_add (by positivity) h5,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ofReal_bdsrExt, ofReal_bdsrProb, ofReal_bdsrRoot, ofReal_bdsrSA, ENNReal.ofReal_ofNat,
          mul_assoc 2]
      · simp
    simp_rw [hpt] at e
    rw [lintegral_firstStep (M := lam / bdsRate lam mu psi * 2 + (lam + psi) / bdsRate lam mu psi)
      hr hh
      (by simp only [hf]
          exact (measurable_const.mul ((measurable_const.mul (measurable_bdsrExt hp)).mul hqm)).add
            (hσm.div_const _))
      hf0 (fun y _ => by
        simp only [hf]
        have h1 := div_nonneg hp.lam_nonneg hr.le
        have := bdsrExt_le_one hp y; have := bdsrExt_nonneg hp y
        have := bdsrProb_le_one hp S y; have := bdsrProb_nonneg hp S y
        have h6 : 2 * bdsrExt hp y * bdsrProb hp S y ≤ 2 := by nlinarith
        have h7 := (le_abs_self _).trans (hσC y)
        have h8 : (lam * bdsrRoot hp S y + psi * (1 - r) * bdsrSA hp S y) / bdsRate lam mu psi
            ≤ (lam + psi) / bdsRate lam mu psi := div_le_div_of_nonneg_right h7 hr.le
        gcongr) le_rfl] at e
    rw [bdsrProb, e, ENNReal.toReal_ofReal (add_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hh fun y _ => by have := hf0 y; positivity))]
    simp only [zero_mul, zero_div, zero_add]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hh] at hy
    simp only [hf, bdsExt_eq_bdsrExt hp hl hpsi hy.1]
  rw [eq_linG hp.toBdsParams hl hc1 hc2 hσm hσC 0 hqm (fun y => by
      rw [abs_of_nonneg (bdsrProb_nonneg hp S y)]; exact bdsrProb_le_one hp S y) heq hH, linG,
    zero_add, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

end PhyloLean
