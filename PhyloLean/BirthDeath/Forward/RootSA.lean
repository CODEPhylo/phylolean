import PhyloLean.BirthDeath.Forward.LabelledSA
import PhyloLean.BirthDeath.SampledAncestorsRootAge

/-!
# The root-age prior on sampled-ancestor trees is a conditional law of the forward process

The root of the reconstructed tree of the process with removal probability `r` is a birth with both
sides sampled, or a sampled ancestor. In a sampled-ancestor tree `(A, t)` the root is a branching
vertex when no ancestor has the top rank as its parent (`saRootBranch`). On those trees `saMeasure`
with origin `T` splits at the root (`lintegral_saMeasure_rootBranch`): the root age `R` has the
factor `g T · λ g R`, and the rest is `saRootMeasure s R` of `BirthDeath/SampledAncestorsRootAge`.

With `LabelledSA` (`saDens` is the density of the forward process), from a lineage at height `h`,
with `n` samples labelled at random, on the event that the root is a birth: the sampling times `d`
and the root age `R` have density `2 ^ (n - 1) / n! · g(h) · λ g(R) · saRootMeasure d R univ`, and
given them the tree has the law `saRootPrior d R`, whatever the origin `h`
(`lintegral_bdsrLabelled_eq_saRootPrior`). At `r = 0` this is the fossilized birth-death prior
given the sampling ages and the root age, law (C) of CODEPhylo/phylospec#207.

Not here: the law of the sampling times and the tree given `n` and a birth at the root at `R`
alone (law (B), CODEPhylo/phylolean#15), started from two lineages at `R`; its density of the
sampling times is `saRootMeasure d R univ` and its normaliser the coefficient of
`hasSum_bdsrRoot_count_closed`, which needs the labelled law of the pair of subtrees at a fixed
root age rather than the split of the law from an origin.

| Object | Meaning |
|---|---|
| `saRootBranch p` | the indicator that the root of a sampled-ancestor tree is a branching vertex |

| Theorem | Statement |
|---|---|
| `lintegral_pi_split_top` | a product measure with Lebesgue measure on the top height, split at the top |
| `lintegral_saRootMeasure` | integrals against `saRootMeasure`, ancestor set by ancestor set, ranked tree by ranked tree |
| `bdsRootFactor_mul_saRootH` | the factors of the origin, the root and the branchings below it |
| `lintegral_saMeasure_rootBranch` | **`saMeasure` on the trees with a branching root is `∫ g T · λ g R · saRootMeasure s R dR`** |
| `lintegral_bdsrLabelled_rootBranch` | the forward process at a branching root |
| `lintegral_bdsrLabelled_eq_saRootPrior` | **given the sampling times and a birth at the root at `R`, the tree has the law `saRootPrior`** |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {lam mu psi rho r : ℝ}

/-- A product measure on `k = m + 1` heights with Lebesgue measure on the top one is Lebesgue
measure on the top height times the product measure on the `m` heights below it. -/
theorem lintegral_pi_split_top {k m : ℕ} (hk : k = m + 1) (μ : Fin k → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (htop : μ ⟨m, by omega⟩ = volume) {F : (Fin k → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x ∂Measure.pi μ
      = ∫⁻ R, ∫⁻ y : Fin m → ℝ, F (fun j => if h : (j : ℕ) < m then y ⟨j, h⟩ else R)
          ∂Measure.pi (fun j : Fin m => μ ⟨j, by omega⟩) := by
  subst hk
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have he : ∀ (R : ℝ) (y : Fin m → ℝ),
      (fun j : Fin (m + 1) => if h : (j : ℕ) < m then y ⟨j, h⟩ else R) = e.symm (R, y) := by
    intro R y
    funext j
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_last', Fin.snoc]
    split_ifs <;> rfl
  simp_rw [he]
  have hmp := (measurePreserving_piFinSuccAbove μ (Fin.last m)).symm
  have hs : (fun j : Fin m => μ ((Fin.last m).succAbove j)) = fun j : Fin m => μ ⟨j, by omega⟩ := by
    funext j; rw [Fin.succAbove_last]; rfl
  have ht : μ (Fin.last m) = volume := htop
  have h1 := lintegral_prod (μ := μ (Fin.last m))
    (ν := Measure.pi fun j : Fin m => μ ((Fin.last m).succAbove j)) _
    (hF.comp e.symm.measurable).aemeasurable
  have h2 := hmp.lintegral_comp_emb e.symm.measurableEmbedding F
  simp only [Function.comp_apply] at h1
  rw [hs, ht] at h1
  rw [hs, ht] at h2
  exact h2.symm.trans h1

open Classical in
/-- The indicator that the root of a sampled-ancestor tree is a branching vertex: no sampled
ancestor has the top rank as its parent. In the forward process this is the event that the root of
the reconstructed tree is a birth with both sides sampled, rather than a sampled ancestor. -/
noncomputable def saRootBranch (p : SATree ι) : ℝ≥0∞ :=
  rankTreeDens (fun τ _ => if ∀ a ∈ p.1, parentRank τ a < Fintype.card ι - 2 then 1 else 0) p.2

theorem measurable_saRootBranch : Measurable (saRootBranch (ι := ι)) :=
  measurable_from_prod_countable_right fun A =>
    measurable_rankTreeDens (g := fun τ _ =>
      if ∀ a ∈ A, parentRank τ a < Fintype.card ι - 2 then 1 else 0) fun _ => measurable_const

open Classical in
theorem saRootBranch_treeOfHeights [Nonempty ι] (A : Finset ι) {d : ι → ℝ} (τ : RankedTrees ι)
    {x : Fin (Fintype.card ι - 1) → ℝ} (hx : x ∈ validHeights d τ.1) :
    saRootBranch (A, treeOfHeights d τ.1 x)
      = if ∀ a ∈ A, parentRank τ.1 a < Fintype.card ι - 2 then 1 else 0 :=
  rankTreeDens_treeOfHeights (g := fun τ _ =>
    if ∀ a ∈ A, parentRank τ a < Fintype.card ι - 2 then 1 else 0) τ hx

open Classical in
/-- **The integral against `saRootMeasure`**, ancestor set by ancestor set and ranked tree by
ranked tree. -/
theorem lintegral_saRootMeasure [Nonempty ι] (s : ι → ℝ) (R : ℝ) {φ : SATree ι → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ t, φ t ∂saRootMeasure lam mu psi rho r s R
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          ∫⁻ y, saRootDens lam mu psi rho r s A τ.1 R y * φ (saTreeOfRoot s A τ.1 R y)
            ∂saRootHeightMeasure s A τ.1
        else 0 := by
  rw [saRootMeasure, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs
  · have hm := measurable_saTreeOfRoot s A τ.1 R
    rw [lintegral_map hφ hm, lintegral_withDensity_eq_lintegral_mul _
      (measurable_saRootDens s A τ.1 R) (g := fun y => φ (saTreeOfRoot s A τ.1 R y))
      (hφ.comp hm)]
    rfl
  · simp

/-- The factor of the origin and the root times the factor of the branching vertices below the
root is the factor of the branching vertices, when the root is not the parent of an ancestor. -/
theorem bdsRootFactor_mul_saRootH (hn : 2 ≤ Fintype.card ι) (T : ℝ) (A : Finset ι)
    (τ : RankedTree ι) (hne : Fintype.card ι - 2 ∉ A.image (parentRank τ)) (R : ℝ)
    (y : Fin (Fintype.card ι - 2) → ℝ) :
    bdsRootFactor lam mu psi rho T R * saRootH lam mu psi rho A τ (rootHeights R y)
      = saHeights lam mu psi rho T A τ (rootHeights R y) := by
  have ht : Fintype.card ι - 2 < Fintype.card ι - 1 := by omega
  have htop : rootHeights R y ⟨Fintype.card ι - 2, ht⟩ = R := by simp [rootHeights]
  unfold saHeights saRootH
  by_cases hx : rootHeights R y ∈ posIncr (Fintype.card ι - 1)
  · obtain ⟨hR, hP, hyR⟩ := (rootHeights_mem_posIncr_iff hn).1 hx
    by_cases hRT : R < T
    · have hxT : ∀ j, rootHeights R y j < T := by
        intro j
        unfold rootHeights
        split_ifs
        · exact (hyR _).trans hRT
        · exact hRT
      rw [indicator_of_mem hx, indicator_of_mem
        (show rootHeights R y ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _
          from ⟨hxT, hx⟩), bdsRootFactor, indicator_of_mem (show R ∈ Ioo 0 T from ⟨hR, hRT⟩),
        prod_split_top (by omega : Fintype.card ι - 1 = Fintype.card ι - 2 + 1)]
      simp only [hne, ↓reduceIte, htop, lowerHeights]
      ring
    · rw [bdsRootFactor, indicator_of_notMem (show R ∉ Ioo 0 T from fun h => hRT h.2), zero_mul,
        indicator_of_notMem
        (s := {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _)
        fun h => hRT (htop ▸ h.1 _)]
  · rw [indicator_of_notMem hx, mul_zero, indicator_of_notMem
      (s := {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _) fun h => hx h.2]

/-- **`saMeasure` with origin `T`, split at a branching root**: on the trees whose root is a
branching vertex, integrating against `saMeasure` is integrating over the root height `R` the
factor `g T · λ g R` of the origin and the root times the integral against `saRootMeasure s R`. -/
theorem lintegral_saMeasure_rootBranch [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (T : ℝ) (s : ι → ℝ)
    {φ : SATree ι → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t, saRootBranch t * φ t ∂saMeasure lam mu psi rho r T s
      = ∫⁻ R, bdsRootFactor lam mu psi rho T R * ∫⁻ t, φ t ∂saRootMeasure lam mu psi rho r s R := by
  classical
  set G : Finset ι → RankedTree ι → (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞ := fun A τ x =>
    (validHeights (saTimes s A) τ).indicator 1 x *
      (saTaxa lam mu psi rho r s A * saHeights lam mu psi rho T A τ x *
        φ (A, treeOfHeights (saTimes s A) τ x)) with hG
  have hGm : ∀ A τ, Measurable (G A τ) := fun A τ =>
    (measurable_one.indicator (measurableSet_validHeights _ τ)).mul
      ((measurable_const.mul (measurable_saHeights A τ)).mul
        (hφ.comp (measurable_prodMk_left.comp (measurable_treeOfHeights _ τ))))
  have hne : ∀ (A : Finset ι) (τ : RankedTree ι), FitsAncestorsRoot τ A →
      Fintype.card ι - 2 ∉ A.image (parentRank τ) := fun A τ hfit hmem => by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 hmem
    exact absurd (hfit.2 a ha) (by omega)
  -- the right side, ranked tree by ranked tree
  have hR : ∀ R, bdsRootFactor lam mu psi rho T R * ∫⁻ t, φ t ∂saRootMeasure lam mu psi rho r s R
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          ∫⁻ y, G A τ.1 (rootHeights R y) ∂saRootHeightMeasure s A τ.1 else 0 := by
    intro R
    rw [lintegral_saRootMeasure s R hφ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with hfit
    · rw [← lintegral_const_mul (f := fun y => saRootDens lam mu psi rho r s A τ.1 R y *
        φ (saTreeOfRoot s A τ.1 R y)) _ ((measurable_saRootDens s A τ.1 R).mul
        (hφ.comp (measurable_saTreeOfRoot s A τ.1 R)))]
      refine lintegral_congr fun y => ?_
      simp only [hG, saRootDens, saTreeOfRoot]
      by_cases hv : rootHeights R y ∈ validHeights (saTimes s A) τ.1
      · rw [indicator_of_mem hv, indicator_of_mem hv, Pi.one_apply, one_mul,
          ← bdsRootFactor_mul_saRootH hn T A τ.1 (hne A τ.1 hfit) R y]
        ring
      · rw [indicator_of_notMem hv, indicator_of_notMem hv, zero_mul, zero_mul, mul_zero]
    · rw [mul_zero]
  simp_rw [hR]
  rw [lintegral_finsetSum _ fun A _ => Finset.measurable_sum _ fun τ _ => by
    split_ifs
    · exact Measurable.lintegral_prod_right' ((hGm A τ.1).comp measurable_rootHeights)
    · exact measurable_const]
  rw [lintegral_saMeasure T s (φ := fun t => saRootBranch t * φ t)
    (measurable_saRootBranch.mul hφ)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [lintegral_finsetSum _ fun τ _ => by
    split_ifs
    · exact Measurable.lintegral_prod_right' ((hGm A τ.1).comp measurable_rootHeights)
    · exact measurable_const]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hfit : FitsAncestorsRoot τ.1 A
  · have htop : saCoord s A τ.1 ⟨Fintype.card ι - 2, by omega⟩ = volume := by
      have hno : ¬ ∃ a ∈ A, parentRank τ.1 a
          = ((⟨Fintype.card ι - 2, by omega⟩ : Fin (Fintype.card ι - 1)) : ℕ) := by
        rintro ⟨a, ha, he⟩
        exact hne A τ.1 hfit (Finset.mem_image.2 ⟨a, ha, he⟩)
      simp only [saCoord, hno, ↓reduceDIte]
    simp only [hfit, hfit.1, ↓reduceIte]
    have hsplit := lintegral_pi_split_top
      (by omega : Fintype.card ι - 1 = Fintype.card ι - 2 + 1) (saCoord s A τ.1) htop (hGm A τ.1)
    refine Eq.trans ?_ hsplit
    refine lintegral_congr fun x => ?_
    simp only [hG]
    by_cases hv : x ∈ validHeights (saTimes s A) τ.1
    · rw [saRootBranch_treeOfHeights A τ hv, ite_eq_left_of_eq_true _ _ (eq_true hfit.2), one_mul]
    · rw [indicator_of_notMem hv, zero_mul, zero_mul]
  · simp only [hfit, ↓reduceIte, lintegral_zero]
    split_ifs with hf
    · rw [← lintegral_zero]
      refine lintegral_congr fun x => ?_
      by_cases hv : x ∈ validHeights (saTimes s A) τ.1
      · rw [saRootBranch_treeOfHeights A τ hv,
          ite_eq_right_of_eq_false _ _ (eq_false fun h => hfit ⟨hf, h⟩), zero_mul, mul_zero, mul_zero]
      · rw [indicator_of_notMem hv, zero_mul]
    · rfl

/-- Integrating against `saRootMeasure` is integrating against `saRootPrior` times the total
mass. -/
theorem lintegral_saRootMeasure_eq_mul [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (hl : 0 < lam)
    (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) (s : ι → ℝ) (R : ℝ)
    (φ : SATree ι → ℝ≥0∞) :
    ∫⁻ t, φ t ∂saRootMeasure lam mu psi rho r s R
      = saRootMeasure lam mu psi rho r s R univ * ∫⁻ t, φ t ∂saRootPrior lam mu psi rho r s R := by
  rw [saRootPrior, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
  by_cases h0 : saRootMeasure lam mu psi rho r s R univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h0]; simp
  · rw [ENNReal.mul_inv_cancel h0 (saRootMeasure_lt_top hn hl hc1 hc2 s R).ne, one_mul]

variable [Nonempty ι]

/-- **The forward process at a branching root.** From a lineage at height `h`, with `n` samples
labelled uniformly at random, on the event that the root of the reconstructed tree is a birth with
both sides sampled: the sampling times `d`, the root age `R` and the sampled-ancestor tree have the
density `2 ^ (n - 1) / n! · g(h) · λ g(R)` times `saRootMeasure d R`, with respect to `δ₀ + Leb` on
each sampling time in `[0, h]` and Lebesgue measure on `R` in `(0, h)`. -/
theorem lintegral_bdsrLabelled_rootBranch (hp : BdsrParams lam mu psi rho r)
    (hn : 2 ≤ Fintype.card ι) (hl : 0 < lam) (hpsi : 0 < psi) {h : ℝ} (hh : 0 ≤ h)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, saRootBranch p.2 * F p ∂bdsrLabelled hp h
      = orientConst ι * ∫⁻ d in univ.pi fun _ => Icc 0 h, (∫⁻ R : ℝ,
          bdsRootFactor lam mu psi rho h R * ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d R)
          ∂Measure.pi fun _ : ι => bdsTipRef := by
  rw [lintegral_bdsrLabelled hp hl hpsi hh (F := fun p => saRootBranch p.2 * F p)
    ((measurable_saRootBranch.comp measurable_snd).mul hF)]
  congr 1
  refine lintegral_congr fun d => ?_
  exact lintegral_saMeasure_rootBranch hn h d (φ := fun t => F (d, t))
    (hF.comp measurable_prodMk_left)

/-- **The root-age prior on sampled-ancestor trees is the conditional law of the forward
process.** From a lineage at height `h`, with `n` samples labelled uniformly at random, on the
event that the root of the reconstructed tree is a birth with both sides sampled: the sampling
times `d` and the root age `R` have the density
`2 ^ (n - 1) / n! · g(h) · λ g(R) · saRootMeasure d R univ`, and given them the sampled-ancestor
tree has the law `saRootPrior d R`, which does not depend on the origin `h`. At `r = 0` this is the
fossilized birth-death prior given the sampling ages and the root age. -/
theorem lintegral_bdsrLabelled_eq_saRootPrior (hp : BdsrParams lam mu psi rho r)
    (hn : 2 ≤ Fintype.card ι) (hl : 0 < lam) (hpsi : 0 < psi) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {h : ℝ} (hh : 0 ≤ h)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, saRootBranch p.2 * F p ∂bdsrLabelled hp h
      = orientConst ι * ∫⁻ d in univ.pi fun _ => Icc 0 h, (∫⁻ R : ℝ,
          bdsRootFactor lam mu psi rho h R * saRootMeasure lam mu psi rho r d R univ *
            ∫⁻ t, F (d, t) ∂saRootPrior lam mu psi rho r d R)
          ∂Measure.pi fun _ : ι => bdsTipRef := by
  rw [lintegral_bdsrLabelled_rootBranch hp hn hl hpsi hh hF]
  congr 1
  refine lintegral_congr fun d => lintegral_congr fun R => ?_
  rw [lintegral_saRootMeasure_eq_mul hn hl hc1 hc2, mul_assoc]

end PhyloLean
