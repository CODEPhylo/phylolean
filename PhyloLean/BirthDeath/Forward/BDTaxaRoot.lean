import PhyloLean.BirthDeath.Forward.RootBridge
import PhyloLean.BirthDeath.Forward.BDTaxaLaw

/-!
# The taxa law of the birth-death process given the root age

The birth-death process with no sampling through time (`ψ = 0`), started as two lineages at the
root age `R`, on the event that both leave sampled tips: the event of conditioning on the root age
and on survival of both sides of the root. This is the root-age form of `BDTaxaLaw`.

**The labelled tree.** With `n ≥ 2` sampled tips in all, labelled uniformly at random, the tree
has the law `bdRootPrior λ μ ρ R` (a uniform ranked tree, the root at `R`, the other node heights
independent), times the probability of the event (`bdsRootLabelled_psi_zero`). It is derived from
the forward process at every root age, not for almost every one: the planar tree of the two
lineages has the density of a lineage at `R + 1` with its root gap pinned at `R` (`RootPlanar`),
the labellings and the orders of the gaps give the ranked trees (`RootBridge`), and Kendall's
solution (`edgeSolution_bd`) covers every rate, the death rate equal to the birth rate included.

**The taxa law.** The number of taxa is at least two. The measure of the number of taxa
(`bdTaxaRootAgeMeasure`) has at `k + 2` taxa the probability that the two lineages leave `k + 2`
sampled tips in all, at least one each; its mass is `(1 - p₀(R))²`, with Kendall's `p₀`
(`bdTaxaRootAgeMeasure_univ_eq`); divided by it, it is the taxa law (`bdTaxaRootAgeLaw`), a
probability measure for `λ, ρ, R > 0` (`isProbabilityMeasure_bdTaxaRootAgeLaw`). The mass at
`k + 2` taxa is `(k + 1) (W'(R)/λ)² W(R)^k`, the `k + 1` ways of dividing the taxa between the
two sides of the root (`bdTaxaRootAgeMeasure_singleton_eq`, `bdTaxaRootAgeLaw_singleton`).

**The composition.** The law of the process given the event, on the number of taxa and the
labelled tree, is the taxa law composed with `bdRootPrior` (`lintegral_bdSampleRootAgeLaw`).

| Object | Meaning |
|---|---|
| `bdsRootLabelled hp R` | the sampling times and the labelled tree of the two lineages, both sampled |
| `bdTaxaRootAgeMeasure hp R` | the measure of the number of taxa, on `ℕ` (`k` for `k + 2` taxa) |
| `bdTaxaRootAgeLaw hp R` | **the taxa law given the root age** |
| `bdSampleRootAgeLaw hp R` | the law of the number of taxa and the labelled tree given the event |

| Theorem | Statement |
|---|---|
| `bdsRootLabelled_psi_zero` | **the labelled tree of the two lineages is `bdRootPrior`, times the probability of the event** |
| `bdTaxaRootAgeMeasure_univ_eq` | the mass is `(1 - p₀(R))²` |
| `isProbabilityMeasure_bdTaxaRootAgeLaw` | **the taxa law is a probability measure** |
| `lintegral_bdSampleRootAgeLaw` | **the law of the process given the event is the taxa law composed with the tree prior** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

section Labelled

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {lam mu psi rho b d ρ : ℝ}

/-- **The law of the sampling times and the labelled tree of two lineages at the root age `R`**:
the two daughters of a birth at `R` evolve independently, on the event that both leave sampled
tips, `n = card ι` in all, labelled uniformly at random. -/
noncomputable def bdsRootLabelled (hp : BdsParams lam mu psi rho) (R : ℝ) :
    Measure ((ι → ℝ) × TimeTree ι) :=
  ((Fintype.card ι).factorial : ℝ≥0∞)⁻¹ •
    ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
      (((bdsLaw hp R).prod (bdsLaw hp R)).restrict
        (Planar.bothCount (Fintype.card ι - 1 + 1))).map
          (fun z => labelled e (Planar.join R z.1 z.2))

theorem measurable_labelled_join (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (R : ℝ) :
    Measurable fun z : Planar × Planar => labelled e (Planar.join R z.1 z.2) :=
  (measurable_labelled e).comp (Planar.measurable_join_right R)

/-- The labelled law has the mass of the event: both lineages leave sampled tips, `n` in all. -/
theorem bdsRootLabelled_univ (hp : BdsParams lam mu psi rho) (R : ℝ) :
    bdsRootLabelled (ι := ι) hp R univ
      = ((bdsLaw hp R).prod (bdsLaw hp R)) (Planar.bothCount (Fintype.card ι)) := by
  have hn : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  have hcard : Fintype.card (Fin (Fintype.card ι) ≃ ι) = (Fintype.card ι).factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp)), Fintype.card_fin]
  rw [bdsRootLabelled, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.map_apply (measurable_labelled_join _ R) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    smul_eq_mul, hn]
  rw [hcard, ← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp),
    one_mul]

/-- An integral against the prior with the root at `R`, ranked tree by ranked tree. -/
theorem lintegral_rootIidPrior {g : ℝ → ℝ≥0∞} (hg : Measurable g) (R : ℝ)
    {φ : TimeTree ι → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t, φ t ∂rootIidPrior (ι := ι) g R
      = ∑ r : RankedTrees ι, ∫⁻ z, rootDens g z *
          φ (treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights R z)) := by
  rw [rootIidPrior, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lintegral_map hφ (measurable_treeOfRootHeights' r.1 R)]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_rootDens hg)
    (hφ.comp (measurable_treeOfRootHeights' r.1 R))

theorem rootConst_ne_zero : rootConst ι ≠ 0 := by
  unfold rootConst
  exact ENNReal.div_ne_zero.2 ⟨by simp [Nat.factorial_ne_zero], by simp⟩

theorem rootConst_ne_top : rootConst ι ≠ ∞ := by
  have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
  unfold rootConst
  exact ENNReal.div_ne_top (by simp) (by simp [Fintype.card_ne_zero])

/-- **The density of a lineage at `h` with its root at `x < h` is a constant times the density of
the heights below the root at `x`.** -/
theorem bdOriginG_rootHeights (hρb : 0 < ρ * b) (hn : 2 ≤ Fintype.card ι) {x h : ℝ} (hx : 0 < x)
    (hxh : x < h) (z : Fin (Fintype.card ι - 2) → ℝ) :
    bdOriginG ι b d ρ h (rootHeights x z)
      = iidConst ι * (ENNReal.ofReal (bdF' b d ρ h / bdF b d ρ h ^ 2 / b) *
          (ENNReal.ofReal (bdF' b d ρ x / bdF b d ρ x ^ 2) *
            ENNReal.ofReal (bdW b d ρ x) ^ (Fintype.card ι - 2))) * (rootConst ι)⁻¹ *
        rootDens (bdDepth b d ρ x) z := by
  have hW := bdW_pos (d := d) hρb hx
  have hrc : (rootConst ι)⁻¹ * rootConst ι = 1 :=
    ENNReal.inv_mul_cancel rootConst_ne_zero rootConst_ne_top
  unfold bdOriginG rootDens
  by_cases hP : rootHeights x z ∈ posIncr (Fintype.card ι - 1)
  · obtain ⟨-, hz, hzx⟩ := (rootHeights_mem_posIncr_iff hn).1 hP
    have h1 : ∀ j : Fin (Fintype.card ι - 2),
        (Ioo 0 h).indicator (fun y => ENNReal.ofReal (bdF' b d ρ y / bdF b d ρ y ^ 2))
          (rootHeights x z ⟨j, by omega⟩)
          = ENNReal.ofReal (bdW b d ρ x) * bdDepth b d ρ x (z j) := by
      intro j
      have hj : rootHeights x z ⟨j, by omega⟩ = z j := by simp [rootHeights, j.isLt]
      have hmem : z j ∈ Ioo 0 x := ⟨hz.2 j, hzx j⟩
      rw [hj, indicator_of_mem (show z j ∈ Ioo 0 h from ⟨hmem.1, hmem.2.trans hxh⟩), bdDepth,
        indicator_of_mem hmem, ← ENNReal.ofReal_mul hW.le,
        show 1 - 1 / bdF b d ρ x = bdW b d ρ x from rfl, mul_div_cancel₀ _ hW.ne']
    have h2 : (Ioo 0 h).indicator (fun y => ENNReal.ofReal (bdF' b d ρ y / bdF b d ρ y ^ 2))
        (rootHeights x z ⟨Fintype.card ι - 2, by omega⟩)
        = ENNReal.ofReal (bdF' b d ρ x / bdF b d ρ x ^ 2) := by
      have : rootHeights x z ⟨Fintype.card ι - 2, by omega⟩ = x := by simp [rootHeights]
      rw [this, indicator_of_mem (show x ∈ Ioo 0 h from ⟨hx, hxh⟩)]
    rw [indicator_of_mem hP, indicator_of_mem hz,
      prod_split_top (show Fintype.card ι - 1 = (Fintype.card ι - 2) + 1 by omega), h2,
      Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [show ∀ K P : ℝ≥0∞, K * (rootConst ι)⁻¹ * (rootConst ι * P) = K * P from fun K P => by
      rw [mul_assoc, ← mul_assoc _ (rootConst ι) P, hrc, one_mul]]
    ring
  · rw [indicator_of_notMem hP]
    by_cases hz : z ∈ posIncr (Fintype.card ι - 2)
    · have hex : ∃ j, x ≤ z j := by
        by_contra hc
        push Not at hc
        exact hP (rootHeights_mem_posIncr hx hz hc)
      obtain ⟨j, hj⟩ := hex
      rw [indicator_of_mem hz, Finset.prod_eq_zero (Finset.mem_univ j) (bdDepth_of_ge hj)]
      simp
    · rw [indicator_of_notMem hz, mul_zero]

/-- **Two lineages of the birth-death process at the root age `R`, sampled only at the present.**
On the event that both lineages leave sampled tips, `n ≥ 2` in all, labelled uniformly at random,
the sampling times are all `0` and the labelled tree has the law `bdRootPrior λ μ ρ R`, times the
probability of the event: for every `λ > 0`, `μ ≥ 0` and `ρ ∈ (0, 1]`, `λ = μ` included. -/
theorem bdsRootLabelled_psi_zero (hp : BdsParams lam mu 0 rho) (hl : 0 < lam) (hr : 0 < rho)
    (hn : 2 ≤ Fintype.card ι) {R : ℝ} (hR : 0 < R) :
    bdsRootLabelled (ι := ι) hp R
      = ((bdsLaw hp R).prod (bdsLaw hp R)) (Planar.bothCount (Fintype.card ι)) •
        (bdRootPrior lam mu rho R).map (Prod.mk fun _ : ι => (0 : ℝ)) := by
  have hP := isProbabilityMeasure_bdRootPrior (ι := ι) (d := mu) (mul_pos hr hl) hR
  have sol := edgeSolution_bd (d := mu) (mul_pos hr hl)
  set o : ι → ℝ := fun _ => 0
  set g := bdG lam mu rho
  set h := R + 1 with hh
  have hRh : R < h := lt_add_one R
  have hgR := sol.g_pos R hR.le
  have hgh := sol.g_pos h (hR.le.trans hRh.le)
  set κ := ENNReal.ofReal (lam * g h / g R) with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hκ]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hκt : κ ≠ ∞ := ENNReal.ofReal_ne_top
  set κ' := ENNReal.ofReal (1 / (4 * rho)) ^ (Fintype.card ι - 1 + 1) / iidConst ι
  set c2 := iidConst ι * (ENNReal.ofReal (bdF' lam mu rho h / bdF lam mu rho h ^ 2 / lam) *
    (ENNReal.ofReal (bdF' lam mu rho R / bdF lam mu rho R ^ 2) *
      ENNReal.ofReal (bdW lam mu rho R) ^ (Fintype.card ι - 2))) * (rootConst ι)⁻¹ with hc2
  set w := (∏ a, tipWeight rho 0 (o a)) * edgeTipFac g h o
  set C := ((Fintype.card ι).factorial : ℝ≥0∞)⁻¹ * (κ⁻¹ * (w * (2 ^ (Fintype.card ι - 1) *
    (κ' * c2))))
  have key : ∀ A, MeasurableSet A → bdsRootLabelled (ι := ι) hp R A
      = C * bdRootPrior lam mu rho R (Prod.mk o ⁻¹' A) := by
    intro A hA
    have hF : Measurable (A.indicator (1 : (ι → ℝ) × TimeTree ι → ℝ≥0∞)) :=
      measurable_one.indicator hA
    have hφ : Measurable fun t => A.indicator (1 : (ι → ℝ) × TimeTree ι → ℝ≥0∞) (o, t) :=
      hF.comp measurable_prodMk_left
    have hint : ∫⁻ t, A.indicator (1 : (ι → ℝ) × TimeTree ι → ℝ≥0∞) (o, t)
        ∂bdRootPrior lam mu rho R = bdRootPrior lam mu rho R (Prod.mk o ⁻¹' A) :=
      lintegral_indicator_one (measurable_prodMk_left hA)
    have hcore : ∀ (r : RankedTrees ι) (z : Fin (Fintype.card ι - 2) → ℝ),
        edgeCoreInt lam g h (A.indicator 1) o r.1 (rootHeights R z)
          = κ' * c2 * (rootDens (bdDepth lam mu rho R) z *
            A.indicator 1 (o, treeOfHeights o r.1 (rootHeights R z))) := by
      intro r z
      have hv : (validHeights o r.1).indicator (fun y => κ' * bdOriginG ι lam mu rho h y)
          (rootHeights R z) = κ' * bdOriginG ι lam mu rho h (rootHeights R z) := by
        by_cases hv : rootHeights R z ∈ validHeights o r.1
        · rw [indicator_of_mem hv]
        · have : rootHeights R z ∉ posIncr _ := fun hp' => hv (posIncr_subset_validHeights r hp')
          rw [indicator_of_notMem hv, bdOriginG, indicator_of_notMem this, mul_zero]
      rw [edgeCoreInt, indicator_mul_left,
        edgeCoreDens_bdG (d := mu) (T := h) hl hr o r.1 (rootHeights R z), hv,
        bdOriginG_rootHeights (d := mu) (mul_pos hr hl) hn hR hRh z]
      ring
    have hm : ∀ r : RankedTrees ι, Measurable fun z : Fin (Fintype.card ι - 2) → ℝ =>
        rootDens (bdDepth lam mu rho R) z *
          A.indicator (1 : (ι → ℝ) × TimeTree ι → ℝ≥0∞)
            (o, treeOfHeights o r.1 (rootHeights R z)) := fun r =>
      (measurable_rootDens (measurable_bdDepth _ _ _ _)).mul
        (hφ.comp (measurable_treeOfRootHeights' r.1 R))
    have hin : ∀ s : ι → ℝ, (∏ a, tipWeight rho 0 (s a)) * (edgeTipFac g h s *
        (2 ^ (Fintype.card ι - 1) * ∑ r : RankedTrees ι, ∫⁻ z : Fin (Fintype.card ι - 2) → ℝ,
          edgeCoreInt lam g h (A.indicator 1) s r.1 (rootHeights R z)))
        = ({o} : Set (ι → ℝ)).indicator (fun _ => w * (2 ^ (Fintype.card ι - 1) *
          (κ' * c2 * bdRootPrior lam mu rho R (Prod.mk o ⁻¹' A)))) s := by
      intro s
      by_cases hs : s = o
      · rw [hs, indicator_of_mem (mem_singleton _), ← hint, bdRootPrior,
          lintegral_rootIidPrior (measurable_bdDepth _ _ _ _) R hφ]
        simp only [hcore, lintegral_const_mul _ (hm _)]
        rw [← Finset.mul_sum, ← mul_assoc]
      · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
          by_contra h; push Not at h; exact hs (funext h)
        rw [indicator_of_notMem (by simpa using hs), Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [tipWeight, hi])]
        simp
    have hpt : (Measure.pi fun _ : ι => bdsTipRef) {o} = 1 := by
      rw [← univ_pi_singleton, Measure.pi_pi]
      simp [bdsTipRef, o]
    have haux := sol.bdsRoot_labelled_aux hp hl hn hR hRh hF
    rw [lintegral_congr hin, lintegral_indicator (measurableSet_singleton o), lintegral_const,
      Measure.restrict_apply_univ, hpt, mul_one] at haux
    have hS := congrArg (fun v => κ⁻¹ * v) haux
    rw [← mul_assoc, ENNReal.inv_mul_cancel hκ0 hκt, one_mul] at hS
    rw [← lintegral_indicator_one hA, bdsRootLabelled, lintegral_smul_measure,
      lintegral_finsetSum_measure]
    simp only [lintegral_map hF (measurable_labelled_join _ R)]
    rw [hS, smul_eq_mul]
    simp only [C, mul_assoc]
  have hC : C = ((bdsLaw hp R).prod (bdsLaw hp R)) (Planar.bothCount (Fintype.card ι)) := by
    rw [← bdsRootLabelled_univ hp R, key univ MeasurableSet.univ, preimage_univ, measure_univ,
      mul_one]
  ext A hA
  rw [key A hA, hC, smul_apply, smul_eq_mul, Measure.map_apply measurable_prodMk_left hA]

/-- Integrals against the labelled law of the two lineages, for `ψ = 0`. -/
theorem lintegral_bdsRootLabelled_psi_zero (hp : BdsParams lam mu 0 rho) (hl : 0 < lam)
    (hr : 0 < rho) (hn : 2 ≤ Fintype.card ι) {R : ℝ} (hR : 0 < R)
    {F : (ι → ℝ) × TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂bdsRootLabelled hp R
      = ((bdsLaw hp R).prod (bdsLaw hp R)) (Planar.bothCount (Fintype.card ι)) *
        ∫⁻ t, F (fun _ => 0, t) ∂bdRootPrior lam mu rho R := by
  rw [bdsRootLabelled_psi_zero hp hl hr hn hR, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hF measurable_prodMk_left]

end Labelled

section TaxaLaw

variable {lam mu rho : ℝ} (hp : BdsParams lam mu 0 rho)

/-- The measure of the number of taxa on the event that both lineages at the root age `R` leave
sampled tips, with no sampling through time: at `k`, the number of taxa less two, the
probability that the two lineages leave `k + 2` sampled tips in all, at least one each. -/
noncomputable def bdTaxaRootAgeMeasure (R : ℝ) : Measure ℕ :=
  Measure.sum fun k =>
    ((bdsLaw hp R).prod (bdsLaw hp R)) (Planar.bothCount (k + 2)) • Measure.dirac k

/-- Integrals against the measure of the number of taxa. -/
theorem lintegral_bdTaxaRootAgeMeasure (R : ℝ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ k, g k ∂bdTaxaRootAgeMeasure hp R
      = ∑' k, ((bdsLaw hp R).prod (bdsLaw hp R)) (Planar.bothCount (k + 2)) * g k := by
  rw [bdTaxaRootAgeMeasure, lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- The measure has the mass of `k + 2` sampled tips at `k`. -/
theorem bdTaxaRootAgeMeasure_apply_singleton (R : ℝ) (k : ℕ) :
    bdTaxaRootAgeMeasure hp R {k}
      = ((bdsLaw hp R).prod (bdsLaw hp R)) (Planar.bothCount (k + 2)) := by
  rw [← lintegral_indicator_one (measurableSet_singleton k), lintegral_bdTaxaRootAgeMeasure,
    tsum_eq_single k fun j hj => by
      rw [indicator_of_notMem (by simpa using hj), mul_zero]]
  rw [indicator_of_mem (mem_singleton k), Pi.one_apply, mul_one]

/-- **The mass of the measure of the number of taxa is the probability that both lineages leave
sampled tips.** -/
theorem bdTaxaRootAgeMeasure_univ (R : ℝ) :
    bdTaxaRootAgeMeasure hp R univ = ((bdsLaw hp R).prod (bdsLaw hp R)) Planar.both := by
  have hU : Planar.both = ⋃ n : ℕ, Planar.bothCount (n + 2) := by
    ext z
    simp only [Planar.bothCount, Planar.both, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨z.1.count + z.2.count - 2, by omega, h⟩, fun ⟨n, _, h⟩ => h⟩
  rw [← lintegral_one, lintegral_bdTaxaRootAgeMeasure, hU,
    measure_iUnion (fun i j hij => Set.disjoint_left.2 fun z hi hj => hij (by
      have h1 : z.1.count + z.2.count = i + 2 := hi.1
      have h2 : z.1.count + z.2.count = j + 2 := hj.1
      omega)) fun n => Planar.measurableSet_bothCount _]
  simp

theorem both_eq_prod : Planar.both = Planar.noSampleᶜ ×ˢ Planar.noSampleᶜ := by
  ext z
  simp [Planar.both, Planar.noSample]

/-- **The mass of the measure of the number of taxa is `(1 - p₀(R))²`**, with Kendall's `p₀`:
each of the two lineages at the root leaves a sampled tip. -/
theorem bdTaxaRootAgeMeasure_univ_eq (hl : 0 < lam) (hr : 0 < rho) {R : ℝ} (hR : 0 ≤ R) :
    bdTaxaRootAgeMeasure hp R univ = (1 - ENNReal.ofReal (bdP0 lam mu rho R)) ^ 2 := by
  rw [bdTaxaRootAgeMeasure_univ, both_eq_prod, Measure.prod_prod,
    prob_compl_eq_one_sub Planar.measurableSet_noSample,
    ← bdsExt_psi_zero hp hl hr hR, bdsExt,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsExtE_le_one hp R)), sq]
  rfl

/-- The two lineages leave `k + 2` sampled tips, at least one each: `j + 1` on one side and
`k - j + 1` on the other. -/
theorem bothCount_eq_biUnion (k : ℕ) :
    Planar.bothCount (k + 2) = ⋃ j ∈ Finset.range (k + 1),
      {a : Planar | a.count = j + 1} ×ˢ {a : Planar | a.count = k - j + 1} := by
  ext z
  simp only [Planar.bothCount, Planar.both, mem_inter_iff, mem_ofPred_eq, mem_iUnion,
    Finset.mem_range, mem_prod, exists_prop]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨z.1.count - 1, by omega, by omega, by omega⟩
  · rintro ⟨j, hj, h1, h2⟩
    exact ⟨by omega, by omega, by omega⟩

/-- **The mass at `k + 2` taxa, in closed form**: `(k + 1) (W'(R)/λ)² W(R)^k`, the `k + 1` ways
of dividing the taxa between the two sides of the root, each with the probability
`W'(R) W(R)^j / λ · W'(R) W(R)^{k-j} / λ`. -/
theorem bdTaxaRootAgeMeasure_singleton_eq (hl : 0 < lam) (hr : 0 < rho) {R : ℝ} (hR : 0 ≤ R)
    (k : ℕ) :
    bdTaxaRootAgeMeasure hp R {k}
      = ENNReal.ofReal ((k + 1) * bdCountW lam mu rho R 0 ^ 2 * bdW lam mu rho R ^ k) := by
  have hW := bdW_nonneg (d := mu) (mul_pos hr hl) hR
  have hc : ∀ j, 0 ≤ bdCountW lam mu rho R j := fun j =>
    div_nonneg (mul_nonneg (div_nonneg (by unfold bdF'; positivity) (sq_nonneg _))
      (pow_nonneg hW _)) hl.le
  rw [bdTaxaRootAgeMeasure_apply_singleton, bothCount_eq_biUnion, measure_biUnion_finset]
  · have hterm : ∀ j ∈ Finset.range (k + 1), ((bdsLaw hp R).prod (bdsLaw hp R))
        ({a : Planar | a.count = j + 1} ×ˢ {a : Planar | a.count = k - j + 1})
        = ENNReal.ofReal (bdCountW lam mu rho R 0 ^ 2 * bdW lam mu rho R ^ k) := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have hpow : bdW lam mu rho R ^ k = bdW lam mu rho R ^ j * bdW lam mu rho R ^ (k - j) := by
        rw [← pow_add]; congr 1; omega
      rw [Measure.prod_prod, bdsLaw_count_psi_zero hp hl hR, bdsLaw_count_psi_zero hp hl hR,
        ← ENNReal.ofReal_mul (hc j), hpow]
      congr 1
      unfold bdCountW
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  · intro i _ j _ hij
    refine Set.disjoint_left.2 fun z h1 h2 => hij ?_
    have e1 : z.1.count = i + 1 := h1.1
    have e2 : z.1.count = j + 1 := h2.1
    omega
  · exact fun j _ => (measurableSet_count _).prod (measurableSet_count _)

/-- **The law of the number of taxa given the root age `R` and a sampled tip on each side of the
root**: the measure of the number of taxa divided by the probability of the event. -/
noncomputable def bdTaxaRootAgeLaw (R : ℝ) : Measure ℕ :=
  (bdTaxaRootAgeMeasure hp R univ)⁻¹ • bdTaxaRootAgeMeasure hp R

/-- **The taxa law given the root age is a probability measure**, for `λ, ρ, R > 0`, the death
rate at or above the birth rate included. -/
theorem isProbabilityMeasure_bdTaxaRootAgeLaw (hl : 0 < lam) (hr : 0 < rho) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (bdTaxaRootAgeLaw hp R) := by
  have h1 : 0 < bdsLaw hp R Planar.noSampleᶜ := by
    refine lt_of_lt_of_le (bdsLaw_count_card_pos (ι := Fin 1) hp hl hr hR)
      (measure_mono fun a ha => ?_)
    have h1 : a.count = Fintype.card (Fin 1) := ha
    rw [Fintype.card_fin] at h1
    show a.count ≠ 0
    omega
  have hpos : 0 < bdTaxaRootAgeMeasure hp R univ := by
    rw [bdTaxaRootAgeMeasure_univ, both_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos h1.ne' h1.ne'
  have htop : bdTaxaRootAgeMeasure hp R univ ≠ ∞ := by
    rw [bdTaxaRootAgeMeasure_univ]
    exact measure_ne_top _ _
  exact ⟨by rw [bdTaxaRootAgeLaw, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' htop]⟩

/-- The labelled law of the two lineages at the root age `R` on the event that both leave sampled
tips: the number of taxa and the labelled tree. -/
noncomputable def bdSampleRootAgeMeasure (R : ℝ) : Measure (Σ k : ℕ, TimeTree (Fin (k + 2))) :=
  Measure.sum fun k => ((bdsRootLabelled (ι := Fin (k + 2)) hp R).map Prod.snd).map (Sigma.mk k)

/-- **The labelled law of the two lineages on the event that both leave sampled tips is the
measure of the number of taxa composed with the birth-death prior given the root age.** -/
theorem lintegral_bdSampleRootAgeMeasure (hl : 0 < lam) (hr : 0 < rho) {R : ℝ} (hR : 0 < R)
    {G : (Σ k : ℕ, TimeTree (Fin (k + 2))) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂bdSampleRootAgeMeasure hp R
      = ∫⁻ k, ∫⁻ t, G ⟨k, t⟩ ∂bdRootPrior (ι := Fin (k + 2)) lam mu rho R
          ∂bdTaxaRootAgeMeasure hp R := by
  rw [bdSampleRootAgeMeasure, lintegral_sum_measure, lintegral_bdTaxaRootAgeMeasure]
  refine tsum_congr fun k => ?_
  have hGk : Measurable fun t : TimeTree (Fin (k + 2)) => G ⟨k, t⟩ :=
    hG.comp (measurable_sigmaMk' k)
  rw [(measurableEmbedding_sigmaMk k).lintegral_map, lintegral_map hGk measurable_snd,
    lintegral_bdsRootLabelled_psi_zero hp hl hr (by simp) hR
      (F := fun p => G ⟨k, p.2⟩) (hGk.comp measurable_snd),
    Fintype.card_fin]

/-- **The law of the process given the root age `R` and a sampled tip on each side of the root**:
the number of taxa and the labelled tree. -/
noncomputable def bdSampleRootAgeLaw (R : ℝ) : Measure (Σ k : ℕ, TimeTree (Fin (k + 2))) :=
  (bdTaxaRootAgeMeasure hp R univ)⁻¹ • bdSampleRootAgeMeasure hp R

/-- **The law of the process given the root age is the taxa law composed with the tree prior**:
the birth-death density of the tree and its number of tips jointly, given the root age and a
sampled tip on each side of the root, is the birth-death prior given the root age and the number
of taxa times the law of the number of taxa. -/
theorem lintegral_bdSampleRootAgeLaw (hl : 0 < lam) (hr : 0 < rho) {R : ℝ} (hR : 0 < R)
    {G : (Σ k : ℕ, TimeTree (Fin (k + 2))) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂bdSampleRootAgeLaw hp R
      = ∫⁻ k, ∫⁻ t, G ⟨k, t⟩ ∂bdRootPrior (ι := Fin (k + 2)) lam mu rho R
          ∂bdTaxaRootAgeLaw hp R := by
  rw [bdSampleRootAgeLaw, bdTaxaRootAgeLaw, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_bdSampleRootAgeMeasure hp hl hr hR hG]

/-- **The mass of the taxa law at `k + 2` taxa** is
`(k + 1) (W'(R)/λ)² W(R)^k / (1 - p₀(R))²`. -/
theorem bdTaxaRootAgeLaw_singleton (hl : 0 < lam) (hr : 0 < rho) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    bdTaxaRootAgeLaw hp R {k}
      = ENNReal.ofReal ((k + 1) * bdCountW lam mu rho R 0 ^ 2 * bdW lam mu rho R ^ k /
          (1 - bdP0 lam mu rho R) ^ 2) := by
  have h1 : 0 < 1 - bdP0 lam mu rho R := by
    have hF := bdF_pos (d := mu) (mul_pos hr hl) hR.le
    rw [bdP0]; simp only [sub_sub_cancel]; positivity
  have h0 : 0 ≤ bdP0 lam mu rho R := by
    rw [← bdsExt_psi_zero hp hl hr hR.le]; exact bdsExt_nonneg hp R
  rw [bdTaxaRootAgeLaw, smul_apply, smul_eq_mul, bdTaxaRootAgeMeasure_singleton_eq hp hl hr hR.le,
    bdTaxaRootAgeMeasure_univ_eq hp hl hr hR.le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0,
    ← ENNReal.ofReal_pow h1.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv, mul_comm]

end TaxaLaw

end PhyloLean
