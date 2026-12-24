import PhyloLean.BirthDeath.Forward.ExtantOnly

/-!
# The birth-death prior given the number of taxa is the process with the origin integrated out

`bdTaxaPrior` (`BDTaxa`), PhyloSpec's `BirthDeath(birthRate, deathRate, samplingProbability, taxa)`
without a root age, is defined by a density of the root height written down already integrated. Here
it is derived from the forward process: a time of origin `T` with the improper uniform prior on
`(0, ∞)`, the birth-death process from one lineage at `T`, sampled at the present with probability
`ρ`, given that it has `n` sampled tips, labelled uniformly at random. For every measurable `F ≥ 0`,

  `∫ F d(bdTaxaPrior) = ∫₀^∞ P_T(n) (∫ F d(bdPrior … T)) dT / ∫₀^∞ P_T(n) dT`,

with `P_T(n)` the probability of `n` sampled tips under the forward process, and
`P_T(n) · bdPrior … T` the law of its labelled tree (`ExtantOnly`), for every `λ > 0`, `μ ≥ 0` and
`ρ ∈ (0, 1]`, `λ = μ` and `λ < μ` included. The uniform origin is that of Aldous and Popovic (2005),
who treat `λ = μ`, and of Gernhard (2008). The normaliser is `W∞ⁿ / (n λ)`, finite and positive.

The density of `P_T(n) · bdPrior … T` at the heights `x` is, up to a constant of `n`,
`W'(T)/λ · ∏_j W'(x_j)` for `T` above the root height `R`, and `∫_R^∞ W'(T) dT = W∞ - W(R)`.

| Theorem | Statement |
|---|---|
| `lintegral_bdF'_div_sq_Ioi` | `∫_R^∞ W'(T)/b dT = (W∞ - W(R))/b` |
| `lintegral_bdOriginG` | the density of `P_T(n) · bdPrior` integrated over `T` is `W∞ⁿ/(n b)` times that of `bdTaxaPrior` |
| `lintegral_bdCountW_mul_bdPrior` | so is the law, for every `b, ρ > 0` and every `d` |
| `lintegral_bdsLaw_count_origin` | **`∫₀^∞ P_T(n) dT = W∞ⁿ/(n λ)`** |
| `lintegral_bdTaxaPrior_origin` | **`bdTaxaPrior` is the mixture of `bdPrior … T` over `T`, weighted by `P_T(n)`, normalised** |
| `lintegral_bdTaxaPrior_eq_bdsLabelled` | **the same, from the labelled tree of the forward process** |
| `lintegral_yuleTaxaPrior_origin` | the Yule case, `μ = 0`, `ρ = 1` |
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {b d ρ : ℝ}

/-- **The origin's factor above the root**: `∫_R^∞ W'(T)/b dT = (W∞ - W(R))/b`. -/
theorem lintegral_bdF'_div_sq_Ioi (hb : 0 < b) (hρ : 0 < ρ) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ T in Ioi R, ENNReal.ofReal (bdF' b d ρ T / bdF b d ρ T ^ 2 / b)
      = ENNReal.ofReal ((bdWInf b d ρ - bdW b d ρ R) / b) := by
  have hρb := mul_pos hρ hb
  have hderiv : ∀ x ∈ Ici R, HasDerivAt (fun T => bdW b d ρ T / b)
      (bdF' b d ρ x / bdF b d ρ x ^ 2 / b) x := fun x hx =>
    (hasDerivAt_bdW hρb (hR.trans hx)).div_const b
  have h0 : ∀ x ∈ Ioi R, 0 ≤ bdF' b d ρ x / bdF b d ρ x ^ 2 / b := fun x _ => by
    unfold bdF'; positivity
  have hlim := (tendsto_bdW (d := d) hρb).div_const b
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hderiv h0 hlim)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall h0)),
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv h0 hlim, sub_div]

section Prior

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The density of `P_T(n) · bdPrior`, integrated over the origin**, is `W∞ⁿ/(n b)` times the
density of `bdTaxaPrior`. -/
theorem lintegral_bdOriginG (hn : 2 ≤ Fintype.card ι) (hb : 0 < b) (hρ : 0 < ρ)
    (x : Fin (Fintype.card ι - 1) → ℝ) :
    ∫⁻ T in Ioi 0, bdOriginG ι b d ρ T x
      = ENNReal.ofReal (bdWInf b d ρ ^ Fintype.card ι / (Fintype.card ι * b)) *
          bdTaxaG b d ρ x := by
  have hρb := mul_pos hρ hb
  have hI := bdWInf_pos (d := d) hρb
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  by_cases hx : x ∈ posIncr (Fintype.card ι - 1)
  swap
  · simp [bdOriginG, bdTaxaG, indicator_of_notMem hx]
  have ht : Fintype.card ι - 2 < Fintype.card ι - 1 := by omega
  set R := topHeight x
  have hRx : R = x ⟨Fintype.card ι - 2, ht⟩ := by simp [R, topHeight, ht]
  have hR0 : 0 < R := hRx ▸ hx.2 _
  have hle : ∀ j, x j ≤ R := fun j => hRx ▸ hx.1.monotone (by
    rw [Fin.le_def]; have := j.isLt; show (j : ℕ) ≤ Fintype.card ι - 2; omega)
  set w : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (bdF' b d ρ y / bdF b d ρ y ^ 2) with hw
  -- the nodes are below the origin exactly when the root is
  have hprod : ∀ T, bdOriginG ι b d ρ T x = (Ioi R).indicator (fun T =>
      iidConst ι * (∏ j, w (x j)) * ENNReal.ofReal (bdF' b d ρ T / bdF b d ρ T ^ 2 / b)) T := by
    intro T
    unfold bdOriginG
    rw [indicator_of_mem hx]
    by_cases hT : R < T
    · rw [indicator_of_mem (mem_Ioi.2 hT), Finset.prod_congr rfl fun j _ =>
        indicator_of_mem (show x j ∈ Ioo 0 T from ⟨hx.2 j, (hle j).trans_lt hT⟩) _]
      ring
    · rw [indicator_of_notMem (by simpa using hT), Finset.prod_eq_zero (Finset.mem_univ
        (⟨Fintype.card ι - 2, ht⟩ : Fin (Fintype.card ι - 1))) (indicator_of_notMem
          (fun h : _ ∈ Ioo 0 T => hT (hRx ▸ h.2)) _)]
      simp
  have hfin : iidConst ι * ∏ j, w (x j) ≠ ∞ :=
    ENNReal.mul_ne_top iidConst_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
  simp_rw [hprod]
  rw [setLIntegral_indicator measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hR0.le),
    lintegral_const_mul' _ _ hfin, lintegral_bdF'_div_sq_Ioi hb hρ hR0.le, bdTaxaG,
    indicator_of_mem hx]
  have hyc : yuleConst ι = ENNReal.ofReal (Fintype.card ι) * iidConst ι := by
    rw [yuleConst, iidConst, ENNReal.ofReal_natCast, ← mul_div_assoc]
    congr 1
    rw [← Nat.mul_factorial_pred (by omega : Fintype.card ι ≠ 0)]
    push_cast; rfl
  have hWR : 0 ≤ bdWInf b d ρ - bdW b d ρ R := by linarith [bdW_le_bdWInf (d := d) hρb hR0.le]
  have hreal : ENNReal.ofReal ((bdWInf b d ρ - bdW b d ρ R) / b)
      = ENNReal.ofReal (bdWInf b d ρ ^ Fintype.card ι / (Fintype.card ι * b)) *
        (ENNReal.ofReal (Fintype.card ι) *
          ENNReal.ofReal ((bdWInf b d ρ - bdW b d ρ R) / bdWInf b d ρ ^ Fintype.card ι)) := by
    rw [← ENNReal.ofReal_mul hn0.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hreal, hyc]
  ring

/-- The density of `P_T(n) · bdPrior` is measurable jointly in the origin and the tree. -/
theorem measurable_rankTreeDens_bdOriginG :
    Measurable fun z : ℝ × TimeTree ι => rankTreeDens (fun _ => bdOriginG ι b d ρ z.1) z.2 := by
  classical
  unfold rankTreeDens
  refine Finset.measurable_sum _ fun r _ => Measurable.ite ?_ ?_ measurable_const
  · exact measurable_snd (TimeTree.measurable_toGen (measurableSet_rankedOfGen_eq_some r.1))
  · have hp : Measurable fun z : ℝ × TimeTree ι =>
        (z.1, rankHeights z.2.toGen (Fintype.card ι - 1)) :=
      measurable_fst.prodMk ((measurable_rankHeights (ι := ι) (Fintype.card ι - 1)).comp
        (TimeTree.measurable_toGen.comp measurable_snd))
    have h := (measurable_bdOriginG (ι := ι) (b := b) (d := d) (ρ := ρ)).comp hp
    exact h

/-- **The origin integrated out**: `∫₀^∞ P_T(n) (∫ F d(bdPrior … T)) dT` is `W∞ⁿ/(n b)` times
`∫ F d(bdTaxaPrior)`, with `P_T(n) = bdCountW`, for every `b, ρ > 0` and every `d`. -/
theorem lintegral_bdCountW_mul_bdPrior (hn : 2 ≤ Fintype.card ι) (hb : 0 < b) (hρ : 0 < ρ)
    {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ T in Ioi 0, ENNReal.ofReal (bdCountW b d ρ T (Fintype.card ι - 1)) *
        ∫⁻ t, F t ∂bdPrior b d ρ T
      = ENNReal.ofReal (bdWInf b d ρ ^ Fintype.card ι / (Fintype.card ι * b)) *
          ∫⁻ t, F t ∂bdTaxaPrior b d ρ := by
  have hρb := mul_pos hρ hb
  have hm := measurable_rankTreeDens_bdOriginG (ι := ι) (b := b) (d := d) (ρ := ρ)
  have hG : ∀ T, Measurable (bdOriginG ι b d ρ T) := fun T => by
    have h := (measurable_bdOriginG (ι := ι) (b := b) (d := d) (ρ := ρ)).comp
      (measurable_prodMk_left (x := T))
    exact h
  have hGT : ∀ x, Measurable fun T => bdOriginG ι b d ρ T x := fun x => by
    have h := (measurable_bdOriginG (ι := ι) (b := b) (d := d) (ρ := ρ)).comp
      (measurable_prodMk_right (y := x))
    exact h
  have hD : ∀ T, Measurable (rankTreeDens (ι := ι) fun _ => bdOriginG ι b d ρ T) := fun T =>
    measurable_rankTreeDens fun _ => hG T
  have hDT : ∀ t : TimeTree ι, Measurable fun T => rankTreeDens (fun _ => bdOriginG ι b d ρ T) t :=
    fun t => by
      have h := hm.comp (measurable_prodMk_right (y := t))
      exact h
  have h1 : ∀ T ∈ Ioi (0 : ℝ), ENNReal.ofReal (bdCountW b d ρ T (Fintype.card ι - 1)) *
      ∫⁻ t, F t ∂bdPrior b d ρ T
        = ∫⁻ t, rankTreeDens (fun _ => bdOriginG ι b d ρ T) t * F t
            ∂refMeasure fun _ : ι => (0 : ℝ) := by
    intro T hT
    rw [← smul_eq_mul, ← lintegral_smul_measure, bdCountW_smul_bdPrior hρb hT,
      lintegral_withDensity_eq_lintegral_mul _ (hD T) hF]
    rfl
  have hTd : Measurable (bdTaxaDens (ι := ι) b d ρ) := by
    have h := (measurable_bdTaxaDens (ι := ι)).comp (measurable_prodMk_left (x := (b, d, ρ)))
    exact h
  rw [setLIntegral_congr_fun measurableSet_Ioi h1,
    lintegral_lintegral_swap (hm.mul (hF.comp measurable_snd)).aemeasurable,
    bdTaxaPrior_eq_withDensity hn hρb, lintegral_withDensity_eq_lintegral_mul _ hTd hF,
    ← lintegral_const_mul _ (hTd.mul hF)]
  refine lintegral_congr fun t => ?_
  rw [lintegral_mul_const _ (hDT t), Pi.mul_apply, ← mul_assoc]
  congr 1
  simp only [rankTreeDens, bdTaxaDens, Finset.mul_sum]
  rw [lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · exact lintegral_bdOriginG hn hb hρ _
    · simp
  · intro r _
    split_ifs
    · exact hGT _
    · exact measurable_const

variable {lam mu rho : ℝ}

/-- **`∫₀^∞ P_T(n) dT = W∞ⁿ/(n λ)`**, `P_T(n)` the probability that the forward process from a
lineage at `T` has `n` sampled tips. -/
theorem lintegral_bdsLaw_count_origin (hn : 2 ≤ Fintype.card ι) (hp : BdsParams lam mu 0 rho)
    (hl : 0 < lam) (hr : 0 < rho) :
    ∫⁻ T in Ioi 0, bdsLaw hp T {a : Planar | a.count = Fintype.card ι}
      = ENNReal.ofReal (bdWInf lam mu rho ^ Fintype.card ι / (Fintype.card ι * lam)) := by
  have := isProbabilityMeasure_bdTaxaPrior (ι := ι) (d := mu) (mul_pos hr hl)
  have h := lintegral_bdCountW_mul_bdPrior (ι := ι) (d := mu) hn hl hr
    (F := fun _ => 1) measurable_const
  rw [lintegral_one, measure_univ, mul_one] at h
  rw [← h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
  have := isProbabilityMeasure_bdPrior (ι := ι) (d := mu) (mul_pos hr hl) hT
  rw [bdsLaw_count_card hp hl (le_of_lt hT), lintegral_one, measure_univ, mul_one]

/-- The normaliser is positive. -/
theorem lintegral_bdsLaw_count_origin_pos (hn : 2 ≤ Fintype.card ι) (hp : BdsParams lam mu 0 rho)
    (hl : 0 < lam) (hr : 0 < rho) :
    0 < ∫⁻ T in Ioi 0, bdsLaw hp T {a : Planar | a.count = Fintype.card ι} := by
  rw [lintegral_bdsLaw_count_origin hn hp hl hr, ENNReal.ofReal_pos]
  have := bdWInf_pos (d := mu) (mul_pos hr hl)
  have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  positivity

/-- The normaliser is finite. -/
theorem lintegral_bdsLaw_count_origin_ne_top (hn : 2 ≤ Fintype.card ι)
    (hp : BdsParams lam mu 0 rho) (hl : 0 < lam) (hr : 0 < rho) :
    ∫⁻ T in Ioi 0, bdsLaw hp T {a : Planar | a.count = Fintype.card ι} ≠ ∞ := by
  rw [lintegral_bdsLaw_count_origin hn hp hl hr]; exact ENNReal.ofReal_ne_top

/-- **The birth-death prior given the number of taxa is the process given its number of sampled
tips, the origin integrated out**: the mixture of the laws `bdPrior λ μ ρ T` given the origin over
`T` uniform on `(0, ∞)`, weighted by the probability `P_T(n)` of `n` sampled tips under the forward
process, normalised by `∫₀^∞ P_T(n) dT`, which is finite and positive
(`lintegral_bdsLaw_count_origin`). For every `λ > 0`, `μ ≥ 0`, `ρ ∈ (0, 1]`. -/
@[cites gernhard2008 aldous2005
  "the reconstructed process given the number of tips, with the improper uniform prior on the time \
  of origin"
  "Aldous and Popovic for `λ = μ`; Gernhard for `μ ≤ λ`"]
theorem lintegral_bdTaxaPrior_origin (hn : 2 ≤ Fintype.card ι) (hp : BdsParams lam mu 0 rho)
    (hl : 0 < lam) (hr : 0 < rho) {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t ∂bdTaxaPrior lam mu rho
      = (∫⁻ T in Ioi 0, bdsLaw hp T {a : Planar | a.count = Fintype.card ι} *
            ∫⁻ t, F t ∂bdPrior lam mu rho T) /
          ∫⁻ T in Ioi 0, bdsLaw hp T {a : Planar | a.count = Fintype.card ι} := by
  rw [ENNReal.eq_div_iff (lintegral_bdsLaw_count_origin_pos hn hp hl hr).ne'
      (lintegral_bdsLaw_count_origin_ne_top hn hp hl hr), lintegral_bdsLaw_count_origin hn hp hl hr,
    ← lintegral_bdCountW_mul_bdPrior hn hl hr hF]
  exact setLIntegral_congr_fun measurableSet_Ioi fun T hT => by
    rw [bdsLaw_count_card hp hl (le_of_lt hT)]

/-- **The same from the forward process**: an origin `T` uniform on `(0, ∞)`, the process from one
lineage at `T`, restricted to `n` sampled tips labelled uniformly at random (`bdsLabelled`), and
normalised, gives the tree the law `bdTaxaPrior`. -/
theorem lintegral_bdTaxaPrior_eq_bdsLabelled (hn : 2 ≤ Fintype.card ι)
    (hp : BdsParams lam mu 0 rho) (hl : 0 < lam) (hr : 0 < rho) {F : TimeTree ι → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ t, F t ∂bdTaxaPrior lam mu rho
      = (∫⁻ T in Ioi 0, ∫⁻ p, F p.2 ∂bdsLabelled (ι := ι) hp T) /
          ∫⁻ T in Ioi 0, bdsLabelled (ι := ι) hp T univ := by
  rw [lintegral_bdTaxaPrior_origin hn hp hl hr hF]
  simp_rw [bdsLabelled_univ]
  congr 1
  exact setLIntegral_congr_fun measurableSet_Ioi fun T hT =>
    (lintegral_bdsLabelled_psi_zero hp hl hr hT (hF.comp measurable_snd)).symm

/-- **The Yule prior given the number of taxa is the Yule process given its number of tips, the
origin integrated out**: `lintegral_bdTaxaPrior_origin` at `μ = 0`, `ρ = 1`. -/
theorem lintegral_yuleTaxaPrior_origin (hn : 2 ≤ Fintype.card ι) (hp : BdsParams lam 0 0 1)
    (hl : 0 < lam) {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t ∂yuleTaxaPrior lam
      = (∫⁻ T in Ioi 0, bdsLaw hp T {a : Planar | a.count = Fintype.card ι} *
            ∫⁻ t, F t ∂yulePrior lam T) /
          ∫⁻ T in Ioi 0, bdsLaw hp T {a : Planar | a.count = Fintype.card ι} := by
  rw [← bdTaxaPrior_yule hl]
  exact lintegral_bdTaxaPrior_origin hn hp hl one_pos hF

end Prior

end PhyloLean
