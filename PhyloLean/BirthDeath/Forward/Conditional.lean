import PhyloLean.BirthDeath.Forward.Labelled

/-!
# The birth-death-sampling prior is the conditional law given the sampling times

Run the forward birth-death-sampling process from one lineage at height `h`, keep the outcomes with
`n = card ι` sampled tips, and label the tips uniformly at random (`bdsLabelled`). The sampling
times then have, with respect to `δ₀ + Leb` on each sampling time in `[0, h]`, the density
`2 ^ (n - 1) / n! · Z(d)`, where `Z(d)` is the mass of `bdsMeasure` for the sampling times `d`.
Given the sampling times `d`, the tree has the law `bdsPrior d`. So `bdsPrior` is the prior of a
birth-death-sampling analysis that conditions on the sampling times, and `Z` is the likelihood of
the sampling times, which carries the information about the sampling rate.

| Object | Meaning |
|---|---|
| `labelled e a` | the sampling times and labelled time-tree of a planar outcome, labelled by `e` |
| `bdsLabelled hp h` | **the law of the sampling times and the labelled tree, `n` tips, labelled at random** |
| `orientConst ι` | `2 ^ (n - 1) / n!` |

| Theorem | Statement |
|---|---|
| `lintegral_bdsLabelled` | integrals against `bdsLabelled` are `orientConst` times integrals of `bdsMeasure` against the sampling times |
| `lintegral_bdsLabelled_eq_bdsPrior` | **the disintegration: the sampling times with density `orientConst · Z(d)`, then the tree from `bdsPrior d`** |
| `map_fst_bdsLabelled` | **the law of the sampling times has density `orientConst · Z(d)`** |
| `bdsLabelled_univ`, `bdsLaw_count_eq` | the probability of `n` sampled tips is `orientConst · ∫ Z` |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {lam mu psi rho : ℝ} (hp : BdsParams lam mu psi rho)

/-- The sampling times and the labelled time-tree of a planar tree, with the tip at position `i`
labelled `e i`. -/
noncomputable def labelled {m : ℕ} (e : Fin (m + 1) ≃ ι) (a : Planar) : (ι → ℝ) × TimeTree ι :=
  (tipsOf e (Planar.rt m a), treeOfGen (labelGen e (Planar.rt m a)))

theorem measurable_labelled {m : ℕ} (e : Fin (m + 1) ≃ ι) : Measurable (labelled e) :=
  ((measurable_tipsOf e).comp (Planar.measurable_rt m)).prodMk
    (measurable_treeOfGen.comp ((measurable_labelGen e).comp (Planar.measurable_rt m)))

/-- **The law of the sampling times and the labelled tree** from a lineage at height `h`, on the
event that it leaves `n = card ι` sampled tips, labelled uniformly at random. -/
noncomputable def bdsLabelled (h : ℝ) : Measure ((ι → ℝ) × TimeTree ι) :=
  ((Fintype.card ι).factorial : ℝ≥0∞)⁻¹ •
    ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
      ((bdsLaw hp h).restrict {a : Planar | a.count = Fintype.card ι - 1 + 1}).map (labelled e)

/-- The constant `2 ^ (n - 1) / n!`: the number of orientations of a ranked tree over the number
of labellings. -/
noncomputable def orientConst (ι : Type*) [Fintype ι] : ℝ≥0∞ :=
  2 ^ (Fintype.card ι - 1) / ((Fintype.card ι).factorial : ℝ≥0∞)

theorem lintegral_bdsLabelled (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {h : ℝ} (hh : 0 ≤ h) {F : (ι → ℝ) × TimeTree ι → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p, F p ∂bdsLabelled hp h
      = orientConst ι * ∫⁻ d in univ.pi fun _ => Icc 0 h,
          ∫⁻ t, F (d, t) ∂bdsMeasure lam mu psi rho h d ∂Measure.pi fun _ => bdsTipRef := by
  rw [bdsLabelled, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_map hF (measurable_labelled _), labelled]
  rw [bdsLaw_labelled hp hl hc1 hc2 hh hF, orientConst, smul_eq_mul, ← mul_assoc, div_eq_mul_inv,
    mul_comm (2 ^ _ : ℝ≥0∞)]

/-- Integrating against `bdsMeasure` is integrating against `bdsPrior` times the total mass. -/
theorem lintegral_bdsMeasure_eq_mul (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) (T : ℝ) (d : ι → ℝ) (φ : TimeTree ι → ℝ≥0∞) :
    ∫⁻ t, φ t ∂bdsMeasure lam mu psi rho T d
      = bdsMeasure lam mu psi rho T d univ * ∫⁻ t, φ t ∂bdsPrior lam mu psi rho T d := by
  rw [bdsPrior, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
  by_cases h0 : bdsMeasure lam mu psi rho T d univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h0]; simp
  · rw [ENNReal.mul_inv_cancel h0 (bdsMeasure_lt_top hl hc1 hc2 d).ne, one_mul]

/-- **The birth-death-sampling prior is the conditional law of the tree given the sampling
times.** From a lineage at height `h`, with `n` sampled tips labelled uniformly at random, the
sampling times have density `2 ^ (n - 1) / n! · Z(d)` on `[0, h]ⁿ` with respect to `δ₀ + Leb` on
each, with `Z(d)` the mass of `bdsMeasure` for the sampling times `d`; given `d`, the tree has the
law `bdsPrior d`. -/
theorem lintegral_bdsLabelled_eq_bdsPrior (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {h : ℝ} (hh : 0 ≤ h) {F : (ι → ℝ) × TimeTree ι → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p, F p ∂bdsLabelled hp h
      = ∫⁻ d in univ.pi fun _ => Icc 0 h,
          orientConst ι * bdsMeasure lam mu psi rho h d univ *
            ∫⁻ t, F (d, t) ∂bdsPrior lam mu psi rho h d ∂Measure.pi fun _ => bdsTipRef := by
  rw [lintegral_bdsLabelled hp hl hc1 hc2 hh hF, ← lintegral_const_mul' _ _ ?_]
  · refine lintegral_congr fun d => ?_
    rw [lintegral_bdsMeasure_eq_mul hl hc1 hc2, mul_assoc]
  · rw [orientConst]
    exact ENNReal.div_ne_top (by simp) (by simp [Nat.factorial_ne_zero])


/-- **The density of the sampling times is the mass of `bdsMeasure`**: under `bdsLabelled`, the
sampling times have the law `δ₀ + Leb` on each sampling time in `[0, h]` with the density
`2 ^ (n - 1) / n! · bdsMeasure d univ`. -/
theorem map_fst_bdsLabelled (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {h : ℝ} (hh : 0 ≤ h) :
    (bdsLabelled hp h).map Prod.fst
      = ((Measure.pi fun _ : ι => bdsTipRef).restrict (univ.pi fun _ => Icc 0 h)).withDensity
          fun d => orientConst ι * bdsMeasure lam mu psi rho h d univ := by
  have hc : orientConst ι ≠ ∞ := by
    rw [orientConst]; exact ENNReal.div_ne_top (by simp) (by simp [Nat.factorial_ne_zero])
  ext A hA
  have hin : ∀ d, ∫⁻ t, (Prod.fst ⁻¹' A).indicator 1 (d, t) ∂bdsMeasure lam mu psi rho h d
      = A.indicator (fun d => bdsMeasure lam mu psi rho h d univ) d := by
    intro d; by_cases hd : d ∈ A <;> simp [hd]
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ hA, Measure.restrict_restrict hA,
    ← lintegral_indicator_one (measurable_fst hA),
    lintegral_bdsLabelled hp hl hc1 hc2 hh (F := (Prod.fst ⁻¹' A).indicator 1)
      (measurable_one.indicator (measurable_fst hA)),
    lintegral_const_mul' _ _ hc]
  simp only [hin]
  rw [lintegral_indicator hA, Measure.restrict_restrict hA]

/-- The labelled law has the mass of the event of `n` sampled tips: labelling loses nothing. -/
theorem bdsLabelled_univ (h : ℝ) :
    bdsLabelled (ι := ι) hp h univ = bdsLaw hp h {a : Planar | a.count = Fintype.card ι} := by
  have hn : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  have hcard : Fintype.card (Fin (Fintype.card ι) ≃ ι) = (Fintype.card ι).factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp)), Fintype.card_fin]
  rw [bdsLabelled, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.map_apply (measurable_labelled _) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    smul_eq_mul, hn]
  rw [hcard, ← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

/-- **The probability of `n` sampled tips is the integral of the mass of `bdsMeasure`**: from a
lineage at height `h`, it is `2 ^ (n - 1) / n!` times the integral of `bdsMeasure d univ` over
sampling times `d` in `[0, h]ⁿ` against `δ₀ + Leb` on each. -/
theorem bdsLaw_count_eq (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {h : ℝ} (hh : 0 ≤ h) :
    bdsLaw hp h {a : Planar | a.count = Fintype.card ι}
      = orientConst ι * ∫⁻ d : ι → ℝ in univ.pi fun _ => Icc 0 h,
          bdsMeasure lam mu psi rho h d univ ∂Measure.pi fun _ => bdsTipRef := by
  rw [← bdsLabelled_univ hp h, ← lintegral_one, lintegral_bdsLabelled hp hl hc1 hc2 hh (F := fun _ => (1 : ℝ≥0∞)) measurable_const]
  simp

end PhyloLean
