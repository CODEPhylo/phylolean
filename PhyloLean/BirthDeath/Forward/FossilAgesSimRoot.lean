import PhyloLean.BirthDeath.Forward.FossilAgesSim
import PhyloLean.BirthDeath.Forward.FossilAgesChainRoot

/-!
# The simulator of the fossilized birth-death tree given the root age, the taxa and their ages draws from the law

As `FossilAgesSim`, with the root at `R`: a run is a set of sampled ancestors, none at the root, a
sequence of merges of lineages present and the heights of the merges below the root, the last
merge at `R`. Its density `fbdSimRootDens` is the probability density of its path given the root
age (`agesPathProbRoot`), and `fbdSimRootLaw` is the law of the tree of the run. The path of a
tree with the root at `R` is a path of the simulator given the root age (`agesPathFitsRoot_tree`):
it fits with `R` put last as a fossil, so two lineages are left after the last fossil.

As in `FossilAgesSim`, the law of the run is given by its density, the product of the
probabilities of the choices; it is not built from the uniform random numbers of an
implementation.

| Object | Meaning |
|---|---|
| `fbdSimRootDens R d A τ y` | the density of a run of the simulator given the root age |
| `fbdSimRootLaw R d` | **the law of the tree drawn by the simulator given the root age** |

| Theorem | Statement |
|---|---|
| `ae_saRootHeightMeasure_ancestor` | the height of the vertex of a sampled ancestor below the root is its age, almost everywhere |
| `agesPathFitsRoot_tree` | **the path of a tree with the root at `R` is a path of the simulator given the root age** |
| `agesPathProbRoot_tree` | its probability density is half the weight of the tree over `G(0, m)` |
| `fbdSimRootLaw_eq` | **the tree drawn by the simulator given the root age has the law `fbdRootAgesLaw`** |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The height of the vertex of a sampled ancestor below the root is its age**, for almost
every height vector of the reference measure below the root. -/
theorem ae_saRootHeightMeasure_ancestor (d : ι → ℝ) {A : Finset ι} {τ : RankedTree ι}
    (hfit : FitsAncestorsRoot τ A) :
    ∀ᵐ y ∂saRootHeightMeasure d A τ, ∀ i, ∀ hi : i ∈ A, y ⟨parentRank τ i, hfit.2 i hi⟩ = d i := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun hi => ?_
  have h : ∀ᵐ x ∂saRootCoord d A τ ⟨parentRank τ i, hfit.2 i hi⟩, x = d i := by
    have hb : saAncestorNode τ A (parentRank τ i) = 1 := by
      rw [saAncestorNode, ite_eq_left (Finset.mem_image_of_mem _ hi)]
    rw [saRootCoord, saCoord_eq]
    simp only [hb, ↓reduceIte, ancestorAge_parentRank d hfit.1 hi]
    exact (ae_dirac_iff (measurableSet_singleton (d i))).2 rfl
  exact (Measure.tendsto_eval_ae_ae (μ := saRootCoord d A τ)
    (i := ⟨parentRank τ i, hfit.2 i hi⟩)).eventually h

/-- **The path of a tree with the root at `R` is a path of the simulator given the root age**:
after its last fossil it has the two lineages that join at the root. -/
theorem agesPathFitsRoot_tree [Nonempty ι] (hn : 2 ≤ Fintype.card ι) {d : ι → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) {R : ℝ} (hdR : ∀ i, d i < R)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) {A : Finset ι}
    {τ : RankedTree ι} (hτ : τ.tips = Finset.univ) (hfit : FitsAncestors τ A)
    {x : Fin (Fintype.card ι - 1) → ℝ} (hv : x ∈ validHeights (saTimes d A) τ)
    (hmono : StrictMono x) (hpin : ∀ i, ∀ hi : i ∈ A, x ⟨parentRank τ i, hfit.1 i hi⟩ = d i)
    (htop : x ⟨Fintype.card ι - 2, by omega⟩ = R) :
    AgesPathFitsRoot (agesPathOf d x (isAncestorAge d A) (fossilAges d)) (extantNum d) := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i, d i = 0 := by
    have : 0 < (Finset.univ.filter fun i => d i = 0).card := hm
    obtain ⟨i, hi⟩ := Finset.card_pos.1 this
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  have hR : 0 < R := (hd0 i0).trans_lt (hdR i0)
  have hpw := pairwise_fossilAges hinj
  have hpos : ∀ s ∈ fossilAges d, 0 < s := fun s hs => by
    obtain ⟨i, hi, rfl⟩ := mem_fossilAges.1 hs
    exact lt_of_le_of_ne (hd0 i) (Ne.symm hi)
  have hltR : ∀ s ∈ fossilAges d, s < R := fun s hs => by
    obtain ⟨i, -, rfl⟩ := mem_fossilAges.1 hs
    exact hdR i
  have hNR : taxaBelow d R = Fintype.card ι := by
    unfold taxaBelow
    rw [Finset.filter_true_of_mem fun i _ => hdR i, Finset.card_univ]
  have hKR : nodesBelow x R + 2 ≤ Fintype.card ι := by
    unfold nodesBelow
    have hsub : (Finset.univ.filter fun j => x j < R)
        ⊆ Finset.univ.erase (⟨Fintype.card ι - 2, by omega⟩ : Fin (Fintype.card ι - 1)) := by
      intro j hj
      refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ j⟩
      have := (Finset.mem_filter.1 hj).2
      rw [h, htop] at this
      exact lt_irrefl _ this
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  have hstarR : nodesBelow x R + 1 ≤ taxaBelow d R := by omega
  have hfits : AgesPathFits (agesPathOf d x (isAncestorAge d A) (fossilAges d ++ [R]))
      (extantNum d) := by
    refine agesPathFits_agesPathOf hinj x _ ?_ _ _ ?_ ?_ ?_ ?_ ?_ (fun h => by simp at h)
    · intro s s' hb hlt
      obtain ⟨a, ha, rfl⟩ : ∃ a ∈ A, d a = s := by simpa [isAncestorAge] using hb
      exact nodesBelow_succ_le x hlt (hpin a ha)
    · rw [List.pairwise_append]
      exact ⟨hpw, List.pairwise_singleton _ _, fun s hs s' hs' => by
        rw [List.mem_singleton.1 hs']; exact hltR s hs⟩
    · intro s hs
      rcases List.mem_append.1 hs with h | h
      · exact (hpos s h).ne'
      · rw [List.mem_singleton.1 h]; exact hR.ne'
    · intro s hs
      rcases List.mem_append.1 hs with h | h
      · exact nodesBelow_add_one_le_taxaBelow hτ hfit hv hmono hpin ⟨i0, hi0 ▸ hpos s h⟩
      · rw [List.mem_singleton.1 h]; exact hstarR
    · intro s hs i hi
      rcases List.mem_append.1 hs with h | h
      · exact List.mem_append_left _ (mem_fossilAges.2 ⟨i, ((hpos s h).trans_le hi).ne', rfl⟩)
      · rw [List.mem_singleton.1 h] at hi
        exact absurd (hdR i) (not_lt.2 hi)
    · intro s hs
      have hle : taxaBelow d s ≤ extantNum d := by
        refine Finset.card_le_card fun i hi => ?_
        have hi' : d i < s := (Finset.mem_filter.1 hi).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
        by_contra hne
        have hmem : d i ∈ fossilAges d ++ [R] :=
          List.mem_append_left _ (mem_fossilAges.2 ⟨i, hne, rfl⟩)
        have hpw' : (fossilAges d ++ [R]).Pairwise (· < ·) := by
          rw [List.pairwise_append]
          exact ⟨hpw, List.pairwise_singleton _ _, fun s hs s' hs' => by
            rw [List.mem_singleton.1 hs']; exact hltR s hs⟩
        obtain ⟨L, hL⟩ : ∃ L, fossilAges d ++ [R] = s :: L := by
          cases h : fossilAges d ++ [R] with
          | nil => rw [h] at hs; simp at hs
          | cons _ L => rw [h] at hs; simp at hs; exact ⟨L, by rw [hs]⟩
        rw [hL] at hmem hpw'
        rcases List.mem_cons.1 hmem with h | h
        · exact absurd h hi'.ne
        · exact absurd ((List.pairwise_cons.1 hpw').1 _ h) (not_lt.2 hi'.le)
      omega
  have happ : agesPathOf d x (isAncestorAge d A) (fossilAges d ++ [R])
      = agesPathOf d x (isAncestorAge d A) (fossilAges d)
        ++ [(R, taxaBelow d R - nodesBelow x R - 1, isAncestorAge d A R)] := by
    simp [agesPathOf]
  rw [happ] at hfits
  exact agesPathFitsRoot_of_append R (by omega) _ _ _ hfits

/-- **The probability density of the path of a tree with the root at `R`** is half the weight of
the tree over `G(0, m)`: the bifurcation at the root is of the one pair left. -/
theorem agesPathProbRoot_tree [Nonempty ι] (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi)
    (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < R)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) {A : Finset ι}
    (hA : ∀ a ∈ A, d a ≠ 0) {τ : RankedTree ι} (hτ : τ.tips = Finset.univ)
    (hfit : FitsAncestors τ A) {x : Fin (Fintype.card ι - 1) → ℝ}
    (hv : x ∈ validHeights (saTimes d A) τ) (hmono : StrictMono x)
    (hpin : ∀ i, ∀ hi : i ∈ A, x ⟨parentRank τ i, hfit.1 i hi⟩ = d i)
    (htop : x ⟨Fintype.card ι - 2, by omega⟩ = R) :
    agesPathProbRoot lam mu psi rho r (agesU lam mu psi rho R)
        (agesPathOf d x (isAncestorAge d A) (fossilAges d)) 0 (extantNum d)
      = agesTaxaWeight lam mu psi rho r d A / 2
        / agesBackRoot lam mu psi rho r (agesU lam mu psi rho R) (fossilAges d) 0
            (extantNum d) := by
  have hf := agesPathFitsRoot_tree hn hd0 hdR hinj hm hτ hfit hv hmono hpin htop
  have hR : 0 < R := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hd0 i).trans_lt (hdR i)
  have hstrict : AgesStrict R
      ((agesPathOf d x (isAncestorAge d A) (fossilAges d)).map Prod.fst) 0 := by
    rw [agesPathOf_map_fst]
    refine agesStrict_of _ _ (pairwise_fossilAges hinj) (fun s hs => ?_) (fun s hs => ?_) hR
    · obtain ⟨i, hi, rfl⟩ := mem_fossilAges.1 hs
      exact lt_of_le_of_ne (hd0 i) (Ne.symm hi)
    · obtain ⟨i, -, rfl⟩ := mem_fossilAges.1 hs
      exact hdR i
  have h := agesPathProbRoot_eq_weight hp hl hpsi hrho hc (T := R) _ (a := 0) le_rfl hstrict hf
  have hw := agesPathWeightRoot_eq (lam := lam) (mu := mu) (psi := psi) (rho := rho) (r := r)
    _ _ hf
  rw [agesPathWeight_tree hinj hm hA x (agesPathFits_of_root _ _ hf)] at hw
  rw [agesU_zero, agesPathOf_map_fst] at h
  rw [h, ← hw]
  ring

/-! ### The law of the tree drawn given the root age -/

variable (lam mu psi rho r) in
/-- **The density of a run of the simulator given the root age `R`**: the heights `y` of the
merges below the root, the root at `R`; the probability density of the path of the run
(`agesPathProbRoot`), in the time `u` of each bifurcation below the root, on the heights valid for
the ranked tree, increasing and positive. -/
noncomputable def fbdSimRootDens (R : ℝ) (d : ι → ℝ) (A : Finset ι) (τ : RankedTree ι)
    (y : Fin (Fintype.card ι - 2) → ℝ) : ℝ≥0∞ :=
  (validHeights (saTimes d A) τ).indicator
    (fun x => ENNReal.ofReal (agesPathProbRoot lam mu psi rho r (agesU lam mu psi rho R)
        (agesPathOf d x (isAncestorAge d A) (fossilAges d)) 0 (extantNum d))
      * saRootH lam mu psi rho A τ x) (rootHeights R y)

open Classical in
variable (lam mu psi rho r) in
/-- **The law of the tree drawn by the simulator given the root age `R`**, the taxa and their ages
`d`: as `fbdSimLaw`, the last merge at `R` and no sampled ancestor at the root. -/
noncomputable def fbdSimRootLaw [Nonempty ι] (R : ℝ) (d : ι → ℝ) : Measure (SATree ι) :=
  Measure.sum fun A : Finset ι => Measure.sum fun τ : RankedTrees ι =>
    if FitsAncestorsRoot τ.1 A then
      ((saRootHeightMeasure d A τ.1).withDensity (fbdSimRootDens lam mu psi rho r R d A τ.1)).map
        (saTreeOfRoot d A τ.1 R)
    else 0

/-- **The tree drawn by the simulator given the root age has the law of the fossilized
birth-death tree given the root age, the taxa and their ages**, for `λ, ψ, ρ > 0` with `ρ < 1` or
`μ + r ψ > 0`, at least two taxa, ages in `[0, R)`, the fossil ages distinct, at least one sample
at the present. -/
theorem fbdSimRootLaw_eq [Nonempty ι] (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi)
    (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < R)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    fbdSimRootLaw lam mu psi rho r R d = fbdRootAgesLaw lam mu psi rho r R d := by
  classical
  have hG := agesBackRoot_present_pos hp hl hpsi hrho hc hn hd0 hdR hinj hm
  set G := agesBackRoot lam mu psi rho r (agesU lam mu psi rho R) (fossilAges d) 0 (extantNum d)
    with hGdef
  have hZ : saRootMeasure lam mu psi rho r d R Set.univ
      = ENNReal.ofReal ((4 * rho) ^ extantNum d * (2 * G) / 2 ^ (Fintype.card ι - 1)) :=
    fbdRootAgesNorm_eq_agesBackRoot hp hl hpsi hn hd0 hdR hinj hm
  have hZpos : 0 < (4 * rho) ^ extantNum d * (2 * G) / 2 ^ (Fintype.card ι - 1) := by positivity
  rw [fbdRootAgesLaw, saRootPrior, hZ, saRootMeasure, fbdSimRootLaw, Measure.sum_fintype,
    Measure.sum_fintype, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Measure.sum_fintype, Measure.sum_fintype, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hfit : FitsAncestorsRoot τ.1 A
  swap
  · rw [if_neg hfit, if_neg hfit, smul_zero]
  rw [if_pos hfit, if_pos hfit,
    ← Measure.map_smul _ (measurable_saTreeOfRoot d A τ.1 R).aemeasurable,
    ← withDensity_smul _ (measurable_saRootDens d A τ.1 R)]
  congr 1
  refine withDensity_congr_ae ((ae_saRootHeightMeasure_ancestor d hfit).mono fun y hpin => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, fbdSimRootDens, saRootDens]
  by_cases hv : rootHeights R y ∈ validHeights (saTimes d A) τ.1
  swap
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]
  rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
  by_cases hpos : rootHeights R y ∈ posIncr (Fintype.card ι - 1)
  swap
  · simp only [saRootH, Set.indicator_of_notMem hpos, mul_zero]
  have hpin' : ∀ i, ∀ hi : i ∈ A,
      rootHeights R y ⟨parentRank τ.1 i, hfit.1.1 i hi⟩ = d i := fun i hi => by
    rw [← hpin i hi]
    simp [rootHeights, hfit.2 i hi]
  have htop : rootHeights R y ⟨Fintype.card ι - 2, by omega⟩ = R := by
    simp [rootHeights]
  have hA : ∀ a ∈ A, d a ≠ 0 := fun a ha => by
    rw [← hpin' a ha]; exact (hpos.2 _).ne'
  have hW0 : 0 ≤ agesTaxaWeight lam mu psi rho r d A := by
    unfold agesTaxaWeight
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)
    split_ifs
    · exact div_nonneg (mul_nonneg hpsi.le (sub_nonneg.2 hp.r_le_one)) (by norm_num)
    · exact zero_le_one
    · exact saTip_nonneg hp hl hpsi (hd0 i)
  rw [agesPathProbRoot_tree hp hl hpsi hrho hc hn hd0 hdR hinj hm hA τ.2 hfit.1 hv hpos.1 hpin'
      htop, saTaxa_eq_agesTaxaWeight hp hl hpsi hd0 hA, ← ENNReal.ofReal_inv_of_pos hZpos,
    ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hZpos.le)]
  congr 2
  rw [← hGdef]
  have h4 : (4 * rho) ^ extantNum d ≠ 0 := by positivity
  generalize agesTaxaWeight lam mu psi rho r d A = W
  generalize (4 * rho) ^ extantNum d = q at h4 ⊢
  have hp2 : (2 : ℝ) ^ (Fintype.card ι - 1) ≠ 0 := by positivity
  generalize (2 : ℝ) ^ (Fintype.card ι - 1) = p2 at hp2 ⊢
  field_simp

end PhyloLean
