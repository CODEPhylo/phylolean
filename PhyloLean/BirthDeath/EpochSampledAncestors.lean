import PhyloLean.BirthDeath.Epochs
import PhyloLean.BirthDeath.SampledAncestorsRootRef
import PhyloLean.BirthDeath.Forward.FBDGivenAges

/-!
# The fossilized birth-death prior with rates constant within epochs

The law of `BirthDeath/SampledAncestors` and `BirthDeath/SampledAncestorsRootAge` on
sampled-ancestor trees, given the sampling ages and the origin or the root age, for the
birth-death-sampling model whose rates are constant within epochs (`BirthDeath/Epochs`).

**Functions of age.** The density with constant rates depends on the rates through the birth rate at
a branching, the sampling rate at a sample, and the functions `p₀` and `g`. So it is written here
for arbitrary functions of age `λ`, `ψ`, `p₀`, `g`. With sampling ages `s`, ancestors `A` and
branching heights `x`, it is

  `g T · ∏_{branching j} λ(x j) g(x j) · ∏_{a ∈ A} ψ(s a) (1 - r) / 2`
  `· ∏_{fossil tips} ψ(s i) (r + (1 - r) p₀(s i)) / g(s i) · ∏_{tips at 0} 4 ρ`

against `saRef s`, the reference measure of the law with constant rates. Given the root age the
factor of the origin and the root is dropped, as there. A fossil of age `y` has the factor `ψ(y)`
whether it is a tip or an ancestor, so these factors are the same for every tree with the given
ages, and the normalised law depends on `ψ` only through `p₀` and `g`.

**The two instances.** With constant `λ` and `ψ`, `p₀ = bdsP0` and `g = bdsG` the objects are those
of the existing files, by definition (`saPriorOf_const`, `saRootPriorOf_const`). With `epochLam`,
`epochPsi`, `epochP0` and `epochG` they are the laws with rates by epoch. What the proofs use of the
functions `λ` and `g` is in `SARateFns`; of `ψ` and `p₀` they use only that each tip has a positive
factor.

This file defines the density and normalises it. It does not derive the law from a forward process
with rates by epoch.

| Object | Meaning |
|---|---|
| `SARateFns lamF g` | `λ` measurable, positive and bounded, `g` measurable, continuous and positive, at ages `≥ 0` |
| `saTipOf`, `saTaxaOf`, `saHeightsOf` | the factors of a tip, of the taxa, and of the origin and the branching vertices |
| `saDensOf s`, `saMeasureOf s`, `saPriorOf s` | the density, the measure and **the prior given the ages and the origin** |
| `saRootHOf`, `saRootDensOf`, `saRootMeasureOf s R`, `saRootPriorOf s R` | the same **given the ages and the root age** |
| `saRootTreeDensOf s` | the density given the root age, as a function of the tree |
| `epochSaDens`, `epochSaMeasure`, `epochSaPrior` | **rates by epoch, given the origin** |
| `epochSaRootTreeDens`, `epochSaRootMeasure`, `epochSaRootPrior` | **rates by epoch, given the root age** |
| `epochSaKernel`, `epochSaRootKernel` | the two priors as kernels in the parameters |

| Theorem | Statement |
|---|---|
| `saDensOf_const`, `saMeasureOf_const`, `saPriorOf_const` | constant rates: `saDens`, `saMeasure`, `saPrior` |
| `saRootMeasureOf_const`, `saRootPriorOf_const` | constant rates: `saRootMeasure`, `saRootPrior` |
| `exists_volume_heights_ne_zero`, `exists_volume_rootHeights_ne_zero` | some ranked tree has valid heights of positive volume below `T`, or below the root |
| `saMeasureOf_lt_top`, `saMeasureOf_univ_ne_zero` | the total mass is finite and positive |
| `isProbabilityMeasure_saPriorOf`, `isProbabilityMeasure_saRootPriorOf` | **the priors are probability measures** |
| `saPriorOf_eq_withDensity`, `saRootPriorOf_eq_withDensity` | the priors as densities over the total mass |
| `epochSaTip_pos` | every tip has a positive factor, for `r ≥ 0`, and a positive age when `ρ = 0` |
| `isProbabilityMeasure_epochSaPrior`, `isProbabilityMeasure_epochSaRootPrior` | **the priors with rates by epoch are probability measures** |
| `epochSaPrior_one`, `epochSaRootPrior_one` | **one epoch: the priors with constant rates** |
| `epochSaPrior_const`, `epochSaRootPrior_const` | **the same rates in every epoch: the priors with constant rates** |
| `measurable_epochSaDens_param`, `measurable_epochSaRootTreeDens_param` | the densities are measurable jointly in the parameters and the tree |
| `isMarkovKernel_epochSaKernel`, `isMarkovKernel_epochSaRootKernel` | Markov kernels in the parameters |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The density for functions of age -/

/-- What the normalisation uses of the birth rate `λ` and of `g`, as functions of age: `λ` is
measurable, and positive and bounded at ages `≥ 0`; `g` is measurable, and continuous and positive
at ages `≥ 0`. -/
structure SARateFns (lamF g : ℝ → ℝ) : Prop where
  measurable_lam : Measurable lamF
  lam_pos : ∀ x, 0 ≤ x → 0 < lamF x
  lam_le : ∃ L, ∀ x, 0 ≤ x → lamF x ≤ L
  measurable_g : Measurable g
  continuousOn_g : ContinuousOn g (Ici 0)
  g_pos : ∀ x, 0 ≤ x → 0 < g x

section Defs

variable (lamF psiF p0 g : ℝ → ℝ) (rho rem T : ℝ)

/-- The factor of a tip sampled at the age `y`: `4 ρ` at the present, and before it
`ψ(y) (r + (1 - r) p₀(y)) / g(y)`. -/
noncomputable def saTipOf (y : ℝ) : ℝ :=
  if y = 0 then 4 * rho else psiF y * (rem + (1 - rem) * p0 y) / g y

/-- The factor of the taxa, for the ancestors `A`: `ψ(s i) (1 - r) / 2` for a sampled ancestor of
age `s i`, and `saTipOf (s i)` for a tip. -/
noncomputable def saTaxaOf (s : ι → ℝ) (A : Finset ι) : ℝ≥0∞ :=
  ∏ i, if i ∈ A then ENNReal.ofReal (psiF (s i) * (1 - rem) / 2)
    else ENNReal.ofReal (saTipOf psiF p0 g rho rem (s i))

/-- The factor of the origin at `T` and of the branching vertices, `g(T) ∏_j λ(x j) g(x j)` over the
interior vertices `j` that are not the parent of an ancestor, on the positive increasing heights
below `T`. -/
noncomputable def saHeightsOf (A : Finset ι) (τ : RankedTree ι)
    (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  ({x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _).indicator
    (fun x => ENNReal.ofReal (g T) *
      ∏ j : Fin (Fintype.card ι - 1), if j.val ∈ A.image (parentRank τ) then 1
        else ENNReal.ofReal (lamF (x j) * g (x j))) x

/-- **The density on sampled-ancestor trees for the functions of age `λ, ψ, p₀, g`**, the sampling
ages `s` and the origin `T`. -/
noncomputable def saDensOf (s : ι → ℝ) (p : SATree ι) : ℝ≥0∞ :=
  rankTreeDens (fun τ x => saTaxaOf psiF p0 g rho rem s p.1 * saHeightsOf lamF g T p.1 τ x) p.2

/-- `saRef s` with the density `saDensOf s`. -/
noncomputable def saMeasureOf [Nonempty ι] (s : ι → ℝ) : Measure (SATree ι) :=
  (saRef s).withDensity (saDensOf lamF psiF p0 g rho rem T s)

/-- **The prior given the sampling ages and the origin, for the functions of age `λ, ψ, p₀, g`**:
the normalisation of `saMeasureOf`. -/
noncomputable def saPriorOf [Nonempty ι] (s : ι → ℝ) : Measure (SATree ι) :=
  (saMeasureOf lamF psiF p0 g rho rem T s univ)⁻¹ • saMeasureOf lamF psiF p0 g rho rem T s

/-- The factor of the branching vertices below the root, `∏_j λ(x j) g(x j)` over the interior
vertices below the root that are not the parent of an ancestor, on positive increasing heights. -/
noncomputable def saRootHOf (A : Finset ι) (τ : RankedTree ι)
    (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  (posIncr (Fintype.card ι - 1)).indicator (fun x =>
    ∏ j : Fin (Fintype.card ι - 2), if j.val ∈ A.image (parentRank τ) then 1
      else ENNReal.ofReal (lamF (lowerHeights x j) * g (lowerHeights x j))) x

/-- The density of the heights below the root at `R`, for the ancestors `A` and the ranked tree
`τ`: the factor of the taxa times `saRootHOf`, on valid heights. -/
noncomputable def saRootDensOf (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) (R : ℝ)
    (y : Fin (Fintype.card ι - 2) → ℝ) : ℝ≥0∞ :=
  (validHeights (saTimes s A) τ).indicator
    (fun x => saTaxaOf psiF p0 g rho rem s A * saRootHOf lamF g A τ x) (rootHeights R y)

open Classical in
/-- The sampled-ancestor trees with the root at `R`, valid heights for the sampling ages `s`, and
the density `saRootDensOf`. -/
noncomputable def saRootMeasureOf [Nonempty ι] (s : ι → ℝ) (R : ℝ) : Measure (SATree ι) :=
  Measure.sum fun A : Finset ι => Measure.sum fun τ : RankedTrees ι =>
    if FitsAncestorsRoot τ.1 A then
      ((saRootHeightMeasure s A τ.1).withDensity
        (saRootDensOf lamF psiF p0 g rho rem s A τ.1 R)).map (saTreeOfRoot s A τ.1 R)
    else 0

/-- **The prior given the sampling ages and the root age `R`, for the functions of age
`λ, ψ, p₀, g`**: the normalisation of `saRootMeasureOf s R`. -/
noncomputable def saRootPriorOf [Nonempty ι] (s : ι → ℝ) (R : ℝ) : Measure (SATree ι) :=
  (saRootMeasureOf lamF psiF p0 g rho rem s R univ)⁻¹ •
    saRootMeasureOf lamF psiF p0 g rho rem s R

/-- The density given the root age, as a function of the sampled-ancestor tree. -/
noncomputable def saRootTreeDensOf (s : ι → ℝ) (p : SATree ι) : ℝ≥0∞ :=
  rankTreeDens (fun τ x => saTaxaOf psiF p0 g rho rem s p.1 * saRootHOf lamF g p.1 τ x) p.2

end Defs

/-! ### Constant rates -/

section Constant

variable (lam mu psi rho rem T : ℝ)

theorem saTipOf_const : saTipOf (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho) rho rem
    = saTip lam mu psi rho rem := rfl

/-- **With constant rates the density is `saDens`.** -/
theorem saDensOf_const (s : ι → ℝ) :
    saDensOf (fun _ => lam) (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho) rho rem T s
      = saDens lam mu psi rho rem T s := rfl

/-- **With constant rates the measure is `saMeasure`.** -/
theorem saMeasureOf_const [Nonempty ι] (s : ι → ℝ) :
    saMeasureOf (fun _ => lam) (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho)
      rho rem T s = saMeasure lam mu psi rho rem T s := rfl

/-- **With constant rates the prior given the origin is `saPrior`.** -/
theorem saPriorOf_const [Nonempty ι] (s : ι → ℝ) :
    saPriorOf (fun _ => lam) (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho)
      rho rem T s = saPrior lam mu psi rho rem T s := rfl

/-- **With constant rates the measure given the root age is `saRootMeasure`.** -/
theorem saRootMeasureOf_const [Nonempty ι] (s : ι → ℝ) (R : ℝ) :
    saRootMeasureOf (fun _ => lam) (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho)
      rho rem s R = saRootMeasure lam mu psi rho rem s R := rfl

/-- **With constant rates the prior given the root age is `saRootPrior`.** -/
theorem saRootPriorOf_const [Nonempty ι] (s : ι → ℝ) (R : ℝ) :
    saRootPriorOf (fun _ => lam) (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho)
      rho rem s R = saRootPrior lam mu psi rho rem s R := rfl

/-- With constant rates the density given the root age is `saRootTreeDens`. -/
theorem saRootTreeDensOf_const (s : ι → ℝ) :
    saRootTreeDensOf (fun _ => lam) (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho)
      rho rem s = saRootTreeDens lam mu psi rho rem s := rfl

variable {lam mu psi rho}

/-- A constant birth rate and `bdsG` satisfy the hypotheses `SARateFns`. -/
theorem saRateFns_const (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) : SARateFns (fun _ => lam) (bdsG lam mu psi rho) where
  measurable_lam := measurable_const
  lam_pos _ _ := hl
  lam_le := ⟨lam, fun _ _ => le_rfl⟩
  measurable_g := measurable_bdsG
  continuousOn_g := continuous_bdsG_on hc1 hc2
  g_pos _ hx := bdsG_pos hc1 hc2 hx

end Constant

/-! ### Heights of positive volume -/

/-- **Some ranked tree has valid heights of positive volume below `T`**, positive and increasing,
for sampling ages in `[0, T)`: the mass of `bdsMeasure` with all rates `1` is positive. -/
theorem exists_volume_heights_ne_zero [Nonempty ι] {s : ι → ℝ} {T : ℝ} (hs0 : ∀ i, 0 ≤ s i)
    (hsT : ∀ i, s i < T) : ∃ τ : RankedTrees ι, volume (validHeights s τ.1 ∩
      ({x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _)) ≠ 0 := by
  by_contra! hz
  have hc1 := bdsC1_pos (lam := 1) (mu := 1) (psi := 1) one_pos one_pos
  have hc2 := bdsC2_gt (lam := 1) (mu := 1) (psi := 1) (rho := 1) one_pos one_pos zero_le_one
  refine bdsMeasure_univ_ne_zero one_pos hc1 hc2 hs0 hsT (fun i => bdsTip_pos hc1 hc2 (hs0 i)
    (fun _ => one_pos) fun _ => one_pos) ?_
  unfold bdsMeasure bdsDens
  rw [withDensity_rankTreeDens_apply (g := fun _ x =>
    (∏ i, ENNReal.ofReal (bdsTip 1 1 1 1 (s i))) * bdsHeights 1 1 1 1 T (Fintype.card ι - 1) x)
    (fun _ => measurable_const.mul (measurable_bdsHeights _)) s MeasurableSet.univ]
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [Set.preimage_univ, Set.inter_univ]
  set B := {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _ with hB
  refine le_antisymm ?_ bot_le
  calc _ ≤ ∫⁻ x in validHeights s τ.1, B.indicator (fun _ => ∞) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ B
        · rw [indicator_of_mem hx]; exact le_top
        · simp only [bdsHeights]
          rw [← hB, indicator_of_notMem hx, mul_zero]; exact bot_le
    _ ≤ ∞ * volume.restrict (validHeights s τ.1) B := lintegral_indicator_const_le _ _
    _ = 0 := by
        rw [Measure.restrict_apply' (measurableSet_validHeights _ _), Set.inter_comm, hz τ,
          mul_zero]

/-- **Some ranked tree has heights below the root of positive volume**, positive, increasing and
valid with `R` on top, for sampling ages in `[0, R)`. -/
theorem exists_volume_rootHeights_ne_zero [Nonempty ι] {s : ι → ℝ} {R : ℝ} (hs0 : ∀ i, 0 ≤ s i)
    (hsR : ∀ i, s i < R) : ∃ τ : RankedTrees ι, volume {y : Fin (Fintype.card ι - 2) → ℝ |
      rootHeights R y ∈ validHeights s τ.1 ∩ posIncr _} ≠ 0 := by
  by_contra! hz
  have hc1 := bdsC1_pos (lam := 1) (mu := 1) (psi := 1) one_pos one_pos
  have hc2 := bdsC2_gt (lam := 1) (mu := 1) (psi := 1) (rho := 1) one_pos one_pos zero_le_one
  refine bdsRootMeasure_univ_ne_zero one_pos hc1 hc2 hs0 hsR (fun i => bdsTip_pos hc1 hc2 (hs0 i)
    (fun _ => one_pos) fun _ => one_pos) ?_
  rw [bdsRootMeasure_apply s R MeasurableSet.univ]
  refine Finset.sum_eq_zero fun τ _ => ?_
  simp only [mem_univ, ofPred_true, indicator_univ]
  set B := {y : Fin (Fintype.card ι - 2) → ℝ | rootHeights R y ∈ validHeights s τ.1 ∩ posIncr _}
  refine le_antisymm ?_ bot_le
  calc _ ≤ ∫⁻ y, B.indicator (fun _ => ∞) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ B
        · rw [indicator_of_mem hy]; exact le_top
        · unfold bdsRootDens bdsRootH
          by_cases hv : rootHeights R y ∈ validHeights s τ.1
          · have hp : rootHeights R y ∉ posIncr (Fintype.card ι - 1) := fun hp => hy ⟨hv, hp⟩
            rw [indicator_of_mem hv, indicator_of_notMem hp]
            exact bot_le
          · rw [indicator_of_notMem hv]; exact bot_le
    _ ≤ ∞ * volume B := lintegral_indicator_const_le _ _
    _ = 0 := by rw [hz τ, mul_zero]

/-! ### Given the origin: a probability measure -/

section Origin

variable {lamF psiF p0 g : ℝ → ℝ} {rho rem T : ℝ}

theorem saTipOf_zero : saTipOf psiF p0 g rho rem 0 = 4 * rho := by simp [saTipOf]

/-- A tip has a positive factor when it is at the present and `ρ > 0`, or before the present, where
`ψ`, `g` and the probability of removal or of no sampled descendant are positive. -/
theorem saTipOf_pos {y : ℝ} (hy : 0 ≤ y) (hr : y = 0 → 0 < rho)
    (hp : 0 < y → 0 < psiF y ∧ 0 < rem + (1 - rem) * p0 y ∧ 0 < g y) :
    0 < saTipOf psiF p0 g rho rem y := by
  unfold saTipOf
  split_ifs with h
  · linarith [hr h]
  · obtain ⟨h1, h2, h3⟩ := hp (lt_of_le_of_ne hy (Ne.symm h))
    exact div_pos (mul_pos h1 h2) h3

theorem saTaxaOf_empty (s : ι → ℝ) :
    saTaxaOf psiF p0 g rho rem s ∅ = ∏ i, ENNReal.ofReal (saTipOf psiF p0 g rho rem (s i)) := by
  simp [saTaxaOf]

theorem saTaxaOf_ne_top (s : ι → ℝ) (A : Finset ι) : saTaxaOf psiF p0 g rho rem s A ≠ ∞ :=
  ENNReal.prod_ne_top fun i _ => by split_ifs <;> exact ENNReal.ofReal_ne_top

theorem measurable_saHeightsOf (hl : Measurable lamF) (hg : Measurable g) (A : Finset ι)
    (τ : RankedTree ι) : Measurable (saHeightsOf lamF g T A τ) := by
  unfold saHeightsOf
  refine Measurable.indicator (measurable_const.mul (Finset.measurable_prod _ fun j _ => ?_)) ?_
  · split_ifs
    · exact measurable_const
    · exact ENNReal.measurable_ofReal.comp ((hl.comp (measurable_pi_apply j)).mul
        (hg.comp (measurable_pi_apply j)))
  · have e : {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} = ⋂ j, {x | x j < T} := by
      ext; simp
    rw [e]
    exact (MeasurableSet.iInter fun j => measurableSet_lt (measurable_pi_apply j)
      measurable_const).inter (measurableSet_posIncr _)

/-- The density is measurable on sampled-ancestor trees. -/
theorem measurable_saDensOf (hl : Measurable lamF) (hg : Measurable g) (s : ι → ℝ) :
    Measurable (saDensOf lamF psiF p0 g rho rem T s) :=
  measurable_from_prod_countable_right fun A =>
    measurable_rankTreeDens (g := fun τ x => saTaxaOf psiF p0 g rho rem s A *
      saHeightsOf lamF g T A τ x) fun τ => measurable_const.mul (measurable_saHeightsOf hl hg A τ)

/-- The density is finite at every tree. -/
theorem saDensOf_ne_top (s : ι → ℝ) (p : SATree ι) :
    saDensOf lamF psiF p0 g rho rem T s p ≠ ∞ := by
  unfold saDensOf rankTreeDens
  refine ENNReal.sum_ne_top.2 fun τ _ => ?_
  split_ifs
  · refine ENNReal.mul_ne_top (saTaxaOf_ne_top s p.1) ?_
    unfold saHeightsOf
    refine ne_top_of_le_ne_top ?_ (indicator_le_self _ _ _)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top fun _ _ => by split_ifs; exacts [ENNReal.one_ne_top,
        ENNReal.ofReal_ne_top])
  · exact ENNReal.zero_ne_top

/-- `saMeasureOf` ancestor set by ancestor set. -/
theorem saMeasureOf_eq_sum [Nonempty ι] (hl : Measurable lamF) (hg : Measurable g) (s : ι → ℝ) :
    saMeasureOf lamF psiF p0 g rho rem T s = Measure.sum fun A : Finset ι =>
      ((saFiberRef s A).withDensity fun t => saDensOf lamF psiF p0 g rho rem T s (A, t)).map
        (Prod.mk A) := by
  unfold saMeasureOf saRef
  rw [withDensity_sum]
  congr
  funext A
  exact withDensity_map_eq measurable_prodMk_left (measurable_saDensOf hl hg s)

open Classical in
/-- The mass of a set of time-trees under the fiber with ancestors `A`, ranked tree by ranked
tree. -/
theorem saFiberOf_apply [Nonempty ι] (hl : Measurable lamF) (hg : Measurable g) (s : ι → ℝ)
    (A : Finset ι) {S : Set (TimeTree ι)} (hS : MeasurableSet S) :
    (saFiberRef s A).withDensity (fun t => saDensOf lamF psiF p0 g rho rem T s (A, t)) S
      = ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ∫⁻ x in validHeights (saTimes s A) τ.1 ∩ treeOfHeights (saTimes s A) τ.1 ⁻¹' S,
            saTaxaOf psiF p0 g rho rem s A * saHeightsOf lamF g T A τ.1 x
              ∂saHeightMeasure s A τ.1
        else 0 := by
  have hd : Measurable fun t => saDensOf lamF psiF p0 g rho rem T s (A, t) :=
    (measurable_saDensOf hl hg s).comp measurable_prodMk_left
  rw [withDensity_apply _ hS, saFiberRef, Measure.restrict_sum _ hS, lintegral_sum_measure,
    tsum_fintype]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs with hτ
  · rw [setLIntegral_map hS hd (measurable_treeOfHeights _ τ.1),
      Measure.restrict_restrict (measurable_treeOfHeights _ τ.1 hS), Set.inter_comm]
    exact setLIntegral_congr_fun ((measurableSet_validHeights _ τ.1).inter
      (measurable_treeOfHeights _ τ.1 hS)) fun x hx => rankTreeDens_treeOfHeights
        (g := fun τ x => saTaxaOf psiF p0 g rho rem s A * saHeightsOf lamF g T A τ x) τ hx.1
  · simp

/-- The total mass, ancestor set by ancestor set. -/
theorem saMeasureOf_univ [Nonempty ι] (hl : Measurable lamF) (hg : Measurable g) (s : ι → ℝ) :
    saMeasureOf lamF psiF p0 g rho rem T s univ = ∑ A : Finset ι,
      (saFiberRef s A).withDensity
        (fun t => saDensOf lamF psiF p0 g rho rem T s (A, t)) univ := by
  rw [saMeasureOf_eq_sum hl hg, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ]

/-- The factor `λ g` of a branching is bounded on `[0, M]`. -/
theorem SARateFns.exists_bound (h : SARateFns lamF g) (M : ℝ) :
    ∃ K, ∀ x ∈ Icc (0 : ℝ) M, lamF x * g x ≤ K := by
  obtain ⟨L, hL⟩ := h.lam_le
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
    (h.continuousOn_g.mono fun x hx => hx.1)
  exact ⟨L * N, fun x hx => mul_le_mul (hL x hx.1) ((le_abs_self _).trans (by simpa using hN x hx))
    (h.g_pos x hx.1).le ((h.lam_pos 0 le_rfl).le.trans (hL 0 le_rfl))⟩

/-- **The total mass is finite.** -/
theorem saMeasureOf_lt_top [Nonempty ι] (h : SARateFns lamF g) (s : ι → ℝ) :
    saMeasureOf lamF psiF p0 g rho rem T s univ < ∞ := by
  set k := Fintype.card ι - 1
  obtain ⟨M, hM⟩ := h.exists_bound (max T 0)
  set box := Set.pi Set.univ fun _ : Fin k => Icc (0 : ℝ) (max T 0)
  rw [saMeasureOf_univ h.measurable_lam h.measurable_g]
  refine ENNReal.sum_lt_top.2 fun A _ => ?_
  set K : ℝ≥0∞ := saTaxaOf psiF p0 g rho rem s A *
    (ENNReal.ofReal (g T) * (1 + ENNReal.ofReal M) ^ k)
  have hbound : ∀ (τ : RankedTree ι) x, saTaxaOf psiF p0 g rho rem s A *
      saHeightsOf lamF g T A τ x ≤ box.indicator (fun _ => K) x := by
    intro τ x
    unfold saHeightsOf
    by_cases hx : x ∈ {x : Fin k → ℝ | ∀ j, x j < T} ∩ posIncr k
    · have hxb : x ∈ box := fun j _ =>
        ⟨(hx.2.2 j).le, (hx.1 j).le.trans (le_max_left _ _)⟩
      rw [indicator_of_mem hx, indicator_of_mem hxb]
      refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
      calc (∏ j : Fin k, if j.val ∈ A.image (parentRank τ) then 1
              else ENNReal.ofReal (lamF (x j) * g (x j)))
          ≤ ∏ _j : Fin k, (1 + ENNReal.ofReal M) := by
            refine Finset.prod_le_prod fun j _ => ?_
            split_ifs
            · exact le_self_add
            · exact (ENNReal.ofReal_le_ofReal (hM (x j) (hxb j (mem_univ j)))).trans le_add_self
        _ = _ := by simp
    · rw [indicator_of_notMem hx, mul_zero]; exact bot_le
  rw [saFiberOf_apply h.measurable_lam h.measurable_g s A MeasurableSet.univ]
  refine ENNReal.sum_lt_top.2 fun τ _ => ?_
  split_ifs
  · calc ∫⁻ x in validHeights (saTimes s A) τ.1 ∩ treeOfHeights (saTimes s A) τ.1 ⁻¹' univ,
          saTaxaOf psiF p0 g rho rem s A * saHeightsOf lamF g T A τ.1 x
            ∂saHeightMeasure s A τ.1
        ≤ ∫⁻ x, box.indicator (fun _ => K) x ∂saHeightMeasure s A τ.1 :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono (hbound τ.1))
      _ < ∞ := by
        rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
          saHeightMeasure, Measure.pi_pi]
        refine ENNReal.mul_lt_top ?_ (ENNReal.prod_lt_top fun j _ => saCoord_Icc_lt_top _ _ _ _ _ _)
        exact ENNReal.mul_lt_top (saTaxaOf_ne_top s A).lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.pow_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)))
  · simp

/-- **The total mass is positive**, for sampling ages in `[0, T)` that all have a positive
factor. -/
theorem saMeasureOf_univ_ne_zero [Nonempty ι] (h : SARateFns lamF g) {s : ι → ℝ}
    (hs0 : ∀ i, 0 ≤ s i) (hsT : ∀ i, s i < T)
    (htip : ∀ i, 0 < saTipOf psiF p0 g rho rem (s i)) :
    saMeasureOf lamF psiF p0 g rho rem T s univ ≠ 0 := by
  classical
  obtain ⟨τ, hτ⟩ := exists_volume_heights_ne_zero hs0 hsT
  have hT : 0 ≤ T := (hs0 (Classical.arbitrary ι)).trans (hsT _).le
  have hint : 0 < ∫⁻ x in validHeights s τ.1,
      saTaxaOf psiF p0 g rho rem s ∅ * saHeightsOf lamF g T ∅ τ.1 x := by
    have hm : Measurable fun x => saTaxaOf psiF p0 g rho rem s ∅ * saHeightsOf lamF g T ∅ τ.1 x :=
      measurable_const.mul (measurable_saHeightsOf h.measurable_lam h.measurable_g _ _)
    rw [setLIntegral_pos_iff hm]
    refine (pos_iff_ne_zero.2 hτ).trans_le (measure_mono fun x hx => ⟨?_, hx.1⟩)
    rw [Function.mem_support, saTaxaOf_empty, saHeightsOf, indicator_of_mem hx.2]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => (ENNReal.ofReal_pos.2 (htip i)).ne')
      (mul_ne_zero (ENNReal.ofReal_pos.2 (h.g_pos T hT)).ne'
        (Finset.prod_ne_zero_iff.2 fun j _ => ?_))
    have hj := (hx.2.2.2 j).le
    simpa using mul_pos (h.lam_pos _ hj) (h.g_pos _ hj)
  have h0 : (saFiberRef s ∅).withDensity
      (fun t => saDensOf lamF psiF p0 g rho rem T s (∅, t)) univ ≠ 0 := by
    rw [saFiberOf_apply h.measurable_lam h.measurable_g s ∅ MeasurableSet.univ]
    simp only [fitsAncestors_empty, ↓reduceIte, saTimes_empty, saHeightMeasure_empty,
      Set.preimage_univ, Set.inter_univ]
    exact (hint.trans_le (Finset.single_le_sum (f := fun τ : RankedTrees ι =>
      ∫⁻ x in validHeights s τ.1,
        saTaxaOf psiF p0 g rho rem s ∅ * saHeightsOf lamF g T ∅ τ.1 x)
        (fun _ _ => bot_le) (Finset.mem_univ τ))).ne'
  rw [saMeasureOf_univ h.measurable_lam h.measurable_g]
  exact ((pos_iff_ne_zero.2 h0).trans_le (Finset.single_le_sum (f := fun A : Finset ι =>
    (saFiberRef s A).withDensity (fun t => saDensOf lamF psiF p0 g rho rem T s (A, t)) univ)
      (fun _ _ => bot_le) (Finset.mem_univ ∅))).ne'

/-- **The prior given the sampling ages and the origin is a probability measure**, for sampling ages
in `[0, T)` that all have a positive factor. -/
theorem isProbabilityMeasure_saPriorOf [Nonempty ι] (h : SARateFns lamF g) {s : ι → ℝ}
    (hs0 : ∀ i, 0 ≤ s i) (hsT : ∀ i, s i < T)
    (htip : ∀ i, 0 < saTipOf psiF p0 g rho rem (s i)) :
    IsProbabilityMeasure (saPriorOf lamF psiF p0 g rho rem T s) :=
  ⟨by rw [saPriorOf, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel
    (saMeasureOf_univ_ne_zero h hs0 hsT htip) (saMeasureOf_lt_top h s).ne]⟩

/-- **The prior given the origin has the density `saDensOf s` over the total mass**, with respect to
`saRef s`. -/
theorem saPriorOf_eq_withDensity [Nonempty ι] (hl : Measurable lamF) (hg : Measurable g)
    (s : ι → ℝ) :
    saPriorOf lamF psiF p0 g rho rem T s = (saRef s).withDensity fun p =>
      saDensOf lamF psiF p0 g rho rem T s p / saMeasureOf lamF psiF p0 g rho rem T s univ := by
  have e : (fun p => saDensOf lamF psiF p0 g rho rem T s p
      / saMeasureOf lamF psiF p0 g rho rem T s univ)
      = (saMeasureOf lamF psiF p0 g rho rem T s univ)⁻¹ •
        saDensOf lamF psiF p0 g rho rem T s := by
    funext p
    rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [e, withDensity_smul _ (measurable_saDensOf hl hg s)]
  rfl

end Origin

/-! ### Given the root age: a probability measure -/

section Root

variable {lamF psiF p0 g : ℝ → ℝ} {rho rem : ℝ}

theorem measurable_saRootHOf (hl : Measurable lamF) (hg : Measurable g) (A : Finset ι)
    (τ : RankedTree ι) : Measurable (saRootHOf lamF g A τ) := by
  unfold saRootHOf
  refine Measurable.indicator (Finset.measurable_prod _ fun j _ => ?_) (measurableSet_posIncr _)
  have hj : Measurable fun x : Fin (Fintype.card ι - 1) → ℝ => lowerHeights x j :=
    (measurable_pi_apply j).comp measurable_lowerHeights
  split_ifs
  · exact measurable_const
  · exact ENNReal.measurable_ofReal.comp ((hl.comp hj).mul (hg.comp hj))

theorem measurable_saRootDensOf (hl : Measurable lamF) (hg : Measurable g) (s : ι → ℝ)
    (A : Finset ι) (τ : RankedTree ι) (R : ℝ) :
    Measurable (saRootDensOf lamF psiF p0 g rho rem s A τ R) :=
  ((measurable_const.mul (measurable_saRootHOf hl hg A τ)).indicator
    (measurableSet_validHeights _ τ)).comp
      (measurable_rootHeights.comp (measurable_const.prodMk measurable_id))

open Classical in
/-- The mass of a set of sampled-ancestor trees, ancestor set by ancestor set and ranked tree by
ranked tree. -/
theorem saRootMeasureOf_apply [Nonempty ι] (s : ι → ℝ) (R : ℝ) {S : Set (SATree ι)}
    (hS : MeasurableSet S) :
    saRootMeasureOf lamF psiF p0 g rho rem s R S = ∑ A : Finset ι, ∑ τ : RankedTrees ι,
      if FitsAncestorsRoot τ.1 A then
        ∫⁻ y, {y | saTreeOfRoot s A τ.1 R y ∈ S}.indicator
          (saRootDensOf lamF psiF p0 g rho rem s A τ.1 R) y ∂saRootHeightMeasure s A τ.1
      else 0 := by
  rw [saRootMeasureOf, Measure.sum_apply _ hS, tsum_fintype]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Measure.sum_apply _ hS, tsum_fintype]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs
  · have hm := measurable_saTreeOfRoot s A τ.1 R
    rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), ← lintegral_indicator (hm hS)]
    rfl
  · simp

/-- **The total mass given the root age is finite.** -/
theorem saRootMeasureOf_lt_top [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (h : SARateFns lamF g)
    (s : ι → ℝ) (R : ℝ) : saRootMeasureOf lamF psiF p0 g rho rem s R univ < ∞ := by
  set m := Fintype.card ι - 2
  obtain ⟨M, hM⟩ := h.exists_bound (max R 0)
  set box := Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) (max R 0)
  rw [saRootMeasureOf_apply s R MeasurableSet.univ]
  refine ENNReal.sum_lt_top.2 fun A _ => ENNReal.sum_lt_top.2 fun τ _ => ?_
  split_ifs
  · set K : ℝ≥0∞ := saTaxaOf psiF p0 g rho rem s A * (1 + ENNReal.ofReal M) ^ m
    have hbound : ∀ y, {y | saTreeOfRoot s A τ.1 R y ∈ univ}.indicator
        (saRootDensOf lamF psiF p0 g rho rem s A τ.1 R) y ≤ box.indicator (fun _ => K) y := by
      intro y
      simp only [mem_univ, ofPred_true, indicator_univ]
      unfold saRootDensOf
      by_cases hv : rootHeights R y ∈ validHeights (saTimes s A) τ.1
      · rw [indicator_of_mem hv]
        unfold saRootHOf
        by_cases hx : rootHeights R y ∈ posIncr (Fintype.card ι - 1)
        · obtain ⟨hR, hP, hyR⟩ := (rootHeights_mem_posIncr_iff hn).1 hx
          have hyb : y ∈ box := fun j _ => ⟨(hP.2 j).le, (hyR j).le.trans (le_max_left _ _)⟩
          rw [indicator_of_mem hx, indicator_of_mem hyb, lowerHeights_rootHeights]
          refine mul_le_mul' le_rfl ?_
          calc (∏ j : Fin m, if j.val ∈ A.image (parentRank τ.1) then 1
                  else ENNReal.ofReal (lamF (y j) * g (y j)))
              ≤ ∏ _j : Fin m, (1 + ENNReal.ofReal M) := by
                refine Finset.prod_le_prod fun j _ => ?_
                split_ifs
                · exact le_self_add
                · exact (ENNReal.ofReal_le_ofReal (hM (y j) (hyb j (mem_univ j)))).trans
                    le_add_self
            _ = _ := by simp
        · rw [indicator_of_notMem hx, mul_zero]; exact bot_le
      · rw [indicator_of_notMem hv]; exact bot_le
    calc ∫⁻ y, {y | saTreeOfRoot s A τ.1 R y ∈ univ}.indicator
            (saRootDensOf lamF psiF p0 g rho rem s A τ.1 R) y ∂saRootHeightMeasure s A τ.1
        ≤ ∫⁻ y, box.indicator (fun _ => K) y ∂saRootHeightMeasure s A τ.1 := lintegral_mono hbound
      _ < ∞ := by
        rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
          saRootHeightMeasure, Measure.pi_pi]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (saTaxaOf_ne_top s A).lt_top
          (ENNReal.pow_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)))
          (ENNReal.prod_lt_top fun j _ => saRootCoord_Icc_lt_top _ _ _ _ _ _)
  · simp

/-- **The total mass given the root age is positive** when the root is above every taxon, the
sampling ages are nonnegative and every taxon has a positive factor. -/
theorem saRootMeasureOf_univ_ne_zero [Nonempty ι] (h : SARateFns lamF g) {s : ι → ℝ}
    (hs0 : ∀ i, 0 ≤ s i) {R : ℝ} (hsR : ∀ i, s i < R)
    (htip : ∀ i, 0 < saTipOf psiF p0 g rho rem (s i)) :
    saRootMeasureOf lamF psiF p0 g rho rem s R univ ≠ 0 := by
  classical
  obtain ⟨τ, hτ⟩ := exists_volume_rootHeights_ne_zero hs0 hsR
  have hint : 0 < ∫⁻ y, saRootDensOf lamF psiF p0 g rho rem s ∅ τ.1 R y := by
    rw [lintegral_pos_iff_support
      (measurable_saRootDensOf h.measurable_lam h.measurable_g s ∅ τ.1 R)]
    refine (pos_iff_ne_zero.2 hτ).trans_le (measure_mono fun y hy => ?_)
    have hv : rootHeights R y ∈ validHeights (saTimes s ∅) τ.1 := by
      rw [saTimes_empty]; exact hy.1
    rw [Function.mem_support, saRootDensOf, indicator_of_mem hv, saTaxaOf_empty, saRootHOf,
      indicator_of_mem hy.2]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => (ENNReal.ofReal_pos.2 (htip i)).ne')
      (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    have hj : 0 ≤ lowerHeights (rootHeights R y) j := (hy.2.2 _).le
    simpa using mul_pos (h.lam_pos _ hj) (h.g_pos _ hj)
  have h0 : 0 < ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 (∅ : Finset ι) then
      ∫⁻ y, {y | saTreeOfRoot s ∅ τ.1 R y ∈ univ}.indicator
        (saRootDensOf lamF psiF p0 g rho rem s ∅ τ.1 R) y ∂saRootHeightMeasure s ∅ τ.1
      else 0 := by
    simp only [fitsAncestorsRoot_empty, ↓reduceIte, mem_univ, ofPred_true, indicator_univ,
      saRootHeightMeasure_empty]
    exact hint.trans_le (Finset.single_le_sum (f := fun τ : RankedTrees ι =>
      ∫⁻ y, saRootDensOf lamF psiF p0 g rho rem s ∅ τ.1 R y)
        (fun _ _ => bot_le) (Finset.mem_univ τ))
  rw [saRootMeasureOf_apply s R MeasurableSet.univ]
  exact (h0.trans_le (Finset.single_le_sum (f := fun A : Finset ι =>
    ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
      ∫⁻ y, {y | saTreeOfRoot s A τ.1 R y ∈ univ}.indicator
        (saRootDensOf lamF psiF p0 g rho rem s A τ.1 R) y ∂saRootHeightMeasure s A τ.1 else 0)
      (fun _ _ => bot_le) (Finset.mem_univ ∅))).ne'

/-- **The prior given the sampling ages and the root age is a probability measure**, for two or more
taxa of nonnegative ages below the root, each with a positive factor. -/
theorem isProbabilityMeasure_saRootPriorOf [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (h : SARateFns lamF g) {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i) {R : ℝ} (hsR : ∀ i, s i < R)
    (htip : ∀ i, 0 < saTipOf psiF p0 g rho rem (s i)) :
    IsProbabilityMeasure (saRootPriorOf lamF psiF p0 g rho rem s R) :=
  ⟨by rw [saRootPriorOf, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel
    (saRootMeasureOf_univ_ne_zero h hs0 hsR htip) (saRootMeasureOf_lt_top hn h s R).ne]⟩

theorem measurable_saRootTreeDensOf (hl : Measurable lamF) (hg : Measurable g) (s : ι → ℝ) :
    Measurable (saRootTreeDensOf lamF psiF p0 g rho rem s) :=
  measurable_from_prod_countable_right fun A =>
    measurable_rankTreeDens (g := fun τ x => saTaxaOf psiF p0 g rho rem s A *
      saRootHOf lamF g A τ x) fun τ => measurable_const.mul (measurable_saRootHOf hl hg A τ)

/-- **`saRootMeasureOf s R` is the reference measure `saRootRef s R` with the density
`saRootTreeDensOf s`.** -/
theorem saRootMeasureOf_eq_withDensity [Nonempty ι] (hl : Measurable lamF) (hg : Measurable g)
    (s : ι → ℝ) (R : ℝ) :
    saRootMeasureOf lamF psiF p0 g rho rem s R
      = (saRootRef s R).withDensity (saRootTreeDensOf lamF psiF p0 g rho rem s) := by
  classical
  unfold saRootMeasureOf saRootRef
  rw [withDensity_sum]
  congr 1
  funext A
  rw [withDensity_sum]
  congr 1
  funext τ
  split_ifs
  · have hV : MeasurableSet {y : Fin (Fintype.card ι - 2) → ℝ |
        rootHeights R y ∈ validHeights (saTimes s A) τ.1} :=
      (measurable_rootHeights.comp (measurable_const.prodMk measurable_id))
        (measurableSet_validHeights _ τ.1)
    rw [withDensity_map_eq (measurable_saTreeOfRoot s A τ.1 R)
      (measurable_saRootTreeDensOf hl hg s)]
    congr 1
    have e : saRootDensOf lamF psiF p0 g rho rem s A τ.1 R
        = {y | rootHeights R y ∈ validHeights (saTimes s A) τ.1}.indicator fun y =>
          saTaxaOf psiF p0 g rho rem s A * saRootHOf lamF g A τ.1 (rootHeights R y) := rfl
    rw [e, withDensity_indicator hV]
    refine withDensity_congr_ae ((ae_restrict_iff' hV).2 (Filter.Eventually.of_forall
      fun y hy => ?_))
    exact (rankTreeDens_treeOfHeights (g := fun τ x => saTaxaOf psiF p0 g rho rem s A *
      saRootHOf lamF g A τ x) τ hy).symm
  · simp

/-- **The prior given the root age has the density `saRootTreeDensOf s` over the total mass**, with
respect to `saRootRef s R`. -/
theorem saRootPriorOf_eq_withDensity [Nonempty ι] (hl : Measurable lamF) (hg : Measurable g)
    (s : ι → ℝ) (R : ℝ) :
    saRootPriorOf lamF psiF p0 g rho rem s R = (saRootRef s R).withDensity fun p =>
      saRootTreeDensOf lamF psiF p0 g rho rem s p
        / saRootMeasureOf lamF psiF p0 g rho rem s R univ := by
  have e : (fun p => saRootTreeDensOf lamF psiF p0 g rho rem s p
      / saRootMeasureOf lamF psiF p0 g rho rem s R univ)
      = (saRootMeasureOf lamF psiF p0 g rho rem s R univ)⁻¹ •
        saRootTreeDensOf lamF psiF p0 g rho rem s := by
    funext p
    rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [e, withDensity_smul _ (measurable_saRootTreeDensOf hl hg s),
    ← saRootMeasureOf_eq_withDensity hl hg]
  rfl

end Root

/-! ### Measurability in the parameters -/

section Param

variable {Φ : Type*} [MeasurableSpace Φ] {L P Q G : Φ → ℝ → ℝ} {rhoF remF TF : Φ → ℝ}
  (hL : Measurable fun q : Φ × ℝ => L q.1 q.2) (hP : Measurable fun q : Φ × ℝ => P q.1 q.2)
  (hQ : Measurable fun q : Φ × ℝ => Q q.1 q.2) (hG : Measurable fun q : Φ × ℝ => G q.1 q.2)
  (hr : Measurable rhoF) (hrem : Measurable remF) (hT : Measurable TF)

include hP hQ hG hr hrem in
/-- The factor of the taxa is measurable in the parameters. -/
theorem measurable_saTaxaOf_param (s : ι → ℝ) (A : Finset ι) :
    Measurable fun φ => saTaxaOf (P φ) (Q φ) (G φ) (rhoF φ) (remF φ) s A := by
  have hc : ∀ {F : Φ → ℝ → ℝ}, (Measurable fun q : Φ × ℝ => F q.1 q.2) → ∀ y,
      Measurable fun φ => F φ y := fun hF y => hF.comp (measurable_id.prodMk measurable_const)
  unfold saTaxaOf
  refine Finset.measurable_prod _ fun i _ => ?_
  split_ifs
  · exact ENNReal.measurable_ofReal.comp
      (((hc hP (s i)).mul (measurable_const.sub hrem)).div_const 2)
  · refine ENNReal.measurable_ofReal.comp ?_
    unfold saTipOf
    by_cases h : s i = 0
    · simp only [h, ↓reduceIte]; exact measurable_const.mul hr
    · simp only [h, ↓reduceIte]
      exact ((hc hP (s i)).mul (hrem.add ((measurable_const.sub hrem).mul (hc hQ (s i))))).div
        (hc hG (s i))

include hL hG in
private theorem measurable_branch {α : Type*} [MeasurableSpace α] {u : α → Φ} {f : α → ℝ}
    (hu : Measurable u) (hf : Measurable f) :
    Measurable fun a => ENNReal.ofReal (L (u a) (f a) * G (u a) (f a)) :=
  ENNReal.measurable_ofReal.comp ((hL.comp (hu.prodMk hf)).mul (hG.comp (hu.prodMk hf)))

/-- A function of a parameter and a sampled-ancestor tree is measurable when it is for each set of
ancestors. -/
theorem measurable_param_saTree {f : Φ × SATree ι → ℝ≥0∞}
    (h : ∀ A : Finset ι, Measurable fun z : Φ × TimeTree ι => f (z.1, (A, z.2))) :
    Measurable f := by
  have h' : Measurable fun w : Finset ι × (Φ × TimeTree ι) => f (w.2.1, (w.1, w.2.2)) :=
    measurable_from_prod_countable_right h
  exact h'.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

include hL hP hQ hG hr hrem hT in
/-- **The density given the origin is measurable jointly in the parameters and the tree**, for
functions of age that are measurable jointly in the parameters and the age. -/
theorem measurable_saDensOf_param (s : ι → ℝ) :
    Measurable fun z : Φ × SATree ι => saDensOf (L z.1) (P z.1) (Q z.1) (G z.1) (rhoF z.1)
      (remF z.1) (TF z.1) s z.2 := by
  refine measurable_param_saTree fun A => ?_
  have hH : ∀ τ : RankedTree ι, Measurable fun q : Φ × (Fin (Fintype.card ι - 1) → ℝ) =>
      saHeightsOf (L q.1) (G q.1) (TF q.1) A τ q.2 := by
    intro τ
    have e : (fun q : Φ × (Fin (Fintype.card ι - 1) → ℝ) =>
        saHeightsOf (L q.1) (G q.1) (TF q.1) A τ q.2)
        = ((⋂ j, {q : Φ × (Fin (Fintype.card ι - 1) → ℝ) | q.2 j < TF q.1}) ∩
            Prod.snd ⁻¹' posIncr _).indicator fun q => ENNReal.ofReal (G q.1 (TF q.1)) *
          ∏ j : Fin (Fintype.card ι - 1), if j.val ∈ A.image (parentRank τ) then 1
            else ENNReal.ofReal (L q.1 (q.2 j) * G q.1 (q.2 j)) := by
      funext q
      by_cases hq : q.2 ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < TF q.1} ∩ posIncr _
      · rw [saHeightsOf, indicator_of_mem hq]
        refine Eq.symm (indicator_of_mem ?_ _)
        exact ⟨mem_iInter.2 hq.1, hq.2⟩
      · rw [saHeightsOf, indicator_of_notMem hq]
        refine Eq.symm (indicator_of_notMem ?_ _)
        exact fun h => hq ⟨mem_iInter.1 h.1, h.2⟩
    rw [e]
    refine Measurable.indicator (Measurable.mul ?_ (Finset.measurable_prod _ fun j _ => ?_)) ?_
    · exact ENNReal.measurable_ofReal.comp
        (hG.comp (measurable_fst.prodMk (hT.comp measurable_fst)))
    · split_ifs
      · exact measurable_const
      · exact measurable_branch hL hG measurable_fst ((measurable_pi_apply j).comp measurable_snd)
    · exact (MeasurableSet.iInter fun j => measurableSet_lt
        ((measurable_pi_apply j).comp measurable_snd) (hT.comp measurable_fst)).inter
        (measurable_snd (measurableSet_posIncr _))
  simp only [saDensOf]
  exact measurable_rankTreeDens_param (g := fun φ τ x =>
    saTaxaOf (P φ) (Q φ) (G φ) (rhoF φ) (remF φ) s A * saHeightsOf (L φ) (G φ) (TF φ) A τ x)
    fun τ => ((measurable_saTaxaOf_param hP hQ hG hr hrem s A).comp measurable_fst).mul (hH τ)

include hL hG in
/-- The factor of the branching vertices below the root is measurable jointly in the parameters and
the heights. -/
theorem measurable_saRootHOf_param (A : Finset ι) (τ : RankedTree ι) :
    Measurable fun q : Φ × (Fin (Fintype.card ι - 1) → ℝ) =>
      saRootHOf (L q.1) (G q.1) A τ q.2 := by
  have e : (fun q : Φ × (Fin (Fintype.card ι - 1) → ℝ) => saRootHOf (L q.1) (G q.1) A τ q.2)
      = (Prod.snd ⁻¹' posIncr (Fintype.card ι - 1)).indicator fun q =>
        ∏ j : Fin (Fintype.card ι - 2), if j.val ∈ A.image (parentRank τ) then 1
          else ENNReal.ofReal (L q.1 (lowerHeights q.2 j) * G q.1 (lowerHeights q.2 j)) := by
    funext q
    by_cases hq : q.2 ∈ posIncr (Fintype.card ι - 1)
    · rw [saRootHOf, indicator_of_mem hq]
      refine Eq.symm (indicator_of_mem ?_ _)
      exact hq
    · rw [saRootHOf, indicator_of_notMem hq]
      refine Eq.symm (indicator_of_notMem ?_ _)
      exact hq
  rw [e]
  refine Measurable.indicator (Finset.measurable_prod _ fun j _ => ?_)
    (measurable_snd (measurableSet_posIncr _))
  split_ifs
  · exact measurable_const
  · exact measurable_branch hL hG measurable_fst
      ((measurable_pi_apply j).comp (measurable_lowerHeights.comp measurable_snd))

include hL hP hQ hG hr hrem in
/-- **The density given the root age is measurable jointly in the parameters and the tree.** -/
theorem measurable_saRootTreeDensOf_param (s : ι → ℝ) :
    Measurable fun z : Φ × SATree ι => saRootTreeDensOf (L z.1) (P z.1) (Q z.1) (G z.1) (rhoF z.1)
      (remF z.1) s z.2 := by
  refine measurable_param_saTree fun A => ?_
  simp only [saRootTreeDensOf]
  exact measurable_rankTreeDens_param (g := fun φ τ x =>
    saTaxaOf (P φ) (Q φ) (G φ) (rhoF φ) (remF φ) s A * saRootHOf (L φ) (G φ) A τ x)
    fun τ => ((measurable_saTaxaOf_param hP hQ hG hr hrem s A).comp measurable_fst).mul
      (measurable_saRootHOf_param hL hG A τ)

include hL hP hQ hG hr hrem hT in
/-- The mass of a set of trees given the origin is measurable in the parameters. -/
theorem measurable_saMeasureOf_apply [Nonempty ι] (s : ι → ℝ) {S : Set (SATree ι)}
    (hS : MeasurableSet S) :
    Measurable fun φ => saMeasureOf (L φ) (P φ) (Q φ) (G φ) (rhoF φ) (remF φ) (TF φ) s S := by
  simp only [saMeasureOf, withDensity_apply _ hS]
  exact (measurable_saDensOf_param hL hP hQ hG hr hrem hT s).lintegral_prod_right'

include hL hP hQ hG hr hrem hT in
/-- The mass of a set of trees given the root age is measurable in the parameters and the root
age. -/
theorem measurable_saRootMeasureOf_apply [Nonempty ι] (s : ι → ℝ) {S : Set (SATree ι)}
    (hS : MeasurableSet S) :
    Measurable fun φ => saRootMeasureOf (L φ) (P φ) (Q φ) (G φ) (rhoF φ) (remF φ) s (TF φ) S := by
  classical
  simp_rw [saRootMeasureOf_apply s _ hS]
  refine Finset.measurable_sum _ fun A _ => Finset.measurable_sum _ fun τ _ => ?_
  split_ifs
  · have hpair : Measurable fun q : Φ × (Fin (Fintype.card ι - 2) → ℝ) => (TF q.1, q.2) :=
      (hT.comp measurable_fst).prodMk measurable_snd
    have hx : Measurable fun q : Φ × (Fin (Fintype.card ι - 2) → ℝ) =>
        rootHeights (TF q.1) q.2 := measurable_rootHeights.comp hpair
    have hD : Measurable fun q : Φ × (Fin (Fintype.card ι - 2) → ℝ) =>
        saRootDensOf (L q.1) (P q.1) (Q q.1) (G q.1) (rhoF q.1) (remF q.1) s A τ.1 (TF q.1) q.2 :=
      (((measurable_saTaxaOf_param hP hQ hG hr hrem s A).comp measurable_fst).mul
        ((measurable_saRootHOf_param hL hG A τ.1).comp (measurable_fst.prodMk hx))).indicator
        (hx (measurableSet_validHeights (saTimes s A) τ.1))
    have hset : MeasurableSet {q : Φ × (Fin (Fintype.card ι - 2) → ℝ) |
        saTreeOfRoot s A τ.1 (TF q.1) q.2 ∈ S} :=
      ((measurable_saTreeOfRoot_joint s A τ.1).comp hpair) hS
    exact (hD.indicator hset).lintegral_prod_right'
  · exact measurable_const

end Param

/-! ### Rates constant within epochs -/

section Epoch

variable {k : ℕ}

section Defs

variable (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho rem T : ℝ)

/-- **The density of the fossilized birth-death model with rates constant within epochs**, for the
sampling ages `s` and the origin `T`, with removal probability `r`. -/
noncomputable def epochSaDens (s : ι → ℝ) : SATree ι → ℝ≥0∞ :=
  saDensOf (epochLam lam c) (epochPsi psi c) (epochP0 lam mu psi c rho) (epochG lam mu psi c rho)
    rho rem T s

/-- `saRef s` with the density `epochSaDens s`. -/
noncomputable def epochSaMeasure [Nonempty ι] (s : ι → ℝ) : Measure (SATree ι) :=
  saMeasureOf (epochLam lam c) (epochPsi psi c) (epochP0 lam mu psi c rho)
    (epochG lam mu psi c rho) rho rem T s

/-- **The fossilized birth-death prior with rates constant within epochs**, given the sampling ages
`s` and the origin `T`, with removal probability `r`. -/
noncomputable def epochSaPrior [Nonempty ι] (s : ι → ℝ) : Measure (SATree ι) :=
  saPriorOf (epochLam lam c) (epochPsi psi c) (epochP0 lam mu psi c rho)
    (epochG lam mu psi c rho) rho rem T s

/-- The density with rates constant within epochs, given the root age, as a function of the
tree. -/
noncomputable def epochSaRootTreeDens (s : ι → ℝ) : SATree ι → ℝ≥0∞ :=
  saRootTreeDensOf (epochLam lam c) (epochPsi psi c) (epochP0 lam mu psi c rho)
    (epochG lam mu psi c rho) rho rem s

/-- The measure with rates constant within epochs on the sampled-ancestor trees with the root at
`R`. -/
noncomputable def epochSaRootMeasure [Nonempty ι] (s : ι → ℝ) (R : ℝ) : Measure (SATree ι) :=
  saRootMeasureOf (epochLam lam c) (epochPsi psi c) (epochP0 lam mu psi c rho)
    (epochG lam mu psi c rho) rho rem s R

/-- **The fossilized birth-death prior with rates constant within epochs**, given the sampling ages
`s` and the root age `R`, with removal probability `r`. -/
noncomputable def epochSaRootPrior [Nonempty ι] (s : ι → ℝ) (R : ℝ) : Measure (SATree ι) :=
  saRootPriorOf (epochLam lam c) (epochPsi psi c) (epochP0 lam mu psi c rho)
    (epochG lam mu psi c rho) rho rem s R

theorem epochSaPrior_eq_smul [Nonempty ι] (s : ι → ℝ) :
    epochSaPrior lam mu psi c rho rem T s = (epochSaMeasure lam mu psi c rho rem T s univ)⁻¹ •
      epochSaMeasure lam mu psi c rho rem T s := rfl

theorem epochSaRootPrior_eq_smul [Nonempty ι] (s : ι → ℝ) (R : ℝ) :
    epochSaRootPrior lam mu psi c rho rem s R
      = (epochSaRootMeasure lam mu psi c rho rem s R univ)⁻¹ •
        epochSaRootMeasure lam mu psi c rho rem s R := rfl

/-- The prior given the origin has the density `epochSaDens s` over the total mass, with respect to
`saRef s`. -/
theorem epochSaPrior_eq_withDensity [Nonempty ι] (s : ι → ℝ) :
    epochSaPrior lam mu psi c rho rem T s = (saRef s).withDensity fun p =>
      epochSaDens lam mu psi c rho rem T s p / epochSaMeasure lam mu psi c rho rem T s univ :=
  saPriorOf_eq_withDensity (measurable_epochLam lam c) (measurable_epochG lam mu psi c rho) s

/-- The prior given the root age has the density `epochSaRootTreeDens s` over the total mass, with
respect to `saRootRef s R`. -/
theorem epochSaRootPrior_eq_withDensity [Nonempty ι] (s : ι → ℝ) (R : ℝ) :
    epochSaRootPrior lam mu psi c rho rem s R = (saRootRef s R).withDensity fun p =>
      epochSaRootTreeDens lam mu psi c rho rem s p
        / epochSaRootMeasure lam mu psi c rho rem s R univ :=
  saRootPriorOf_eq_withDensity (measurable_epochLam lam c) (measurable_epochG lam mu psi c rho) s R

end Defs

variable {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho rem T : ℝ}

/-- The birth rate and `g` by epoch satisfy the hypotheses `SARateFns`. -/
theorem EpochRates.saRateFns (h : EpochRates lam mu psi c rho) :
    SARateFns (epochLam lam c) (epochG lam mu psi c rho) where
  measurable_lam := measurable_epochLam lam c
  lam_pos _ _ := h.lam_pos _
  lam_le := ⟨∑ i, lam i, fun _ _ =>
    Finset.single_le_sum (fun i _ => (h.lam_pos i).le) (Finset.mem_univ _)⟩
  measurable_g := measurable_epochG lam mu psi c rho
  continuousOn_g := continuousOn_epochG h
  g_pos _ hx := epochG_pos h hx

/-- **Every tip has a positive factor**, for a removal probability `r ≥ 0`: at `ρ = 0` the tip must
be before the present. -/
theorem epochSaTip_pos (h : EpochRates lam mu psi c rho) (hr0 : 0 ≤ rem) {y : ℝ}
    (hy : 0 ≤ y) (hρ : rho = 0 → 0 < y) :
    0 < saTipOf (epochPsi psi c) (epochP0 lam mu psi c rho) (epochG lam mu psi c rho)
      rho rem y := by
  refine saTipOf_pos hy (fun h0 => lt_of_le_of_ne h.rho_nonneg fun e => (hρ e.symm).ne' h0)
    fun hy' => ⟨h.psi_pos _, ?_, epochG_pos h hy⟩
  have h1 := epochP0_pos h hy'
  have h2 := epochP0_lt_one h hy'
  nlinarith [mul_nonneg hr0 (sub_nonneg.2 h2.le)]

/-- The total mass given the origin is finite. -/
theorem epochSaMeasure_lt_top [Nonempty ι] (h : EpochRates lam mu psi c rho) (s : ι → ℝ) :
    epochSaMeasure lam mu psi c rho rem T s univ < ∞ :=
  saMeasureOf_lt_top h.saRateFns s

/-- The total mass given the origin is positive. -/
theorem epochSaMeasure_univ_ne_zero [Nonempty ι] (h : EpochRates lam mu psi c rho) (hr0 : 0 ≤ rem)
    {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hsT : ∀ i, s i < T)
    (hρ : rho = 0 → ∀ i, 0 < s i) : epochSaMeasure lam mu psi c rho rem T s univ ≠ 0 :=
  saMeasureOf_univ_ne_zero h.saRateFns hs0 hsT fun i =>
    epochSaTip_pos h hr0 (hs0 i) fun e => hρ e i

/-- **The fossilized birth-death prior with rates constant within epochs, given the sampling ages
and the origin, is a probability measure**, for ages in `[0, T)`, all positive when `ρ = 0`. -/
theorem isProbabilityMeasure_epochSaPrior [Nonempty ι] (h : EpochRates lam mu psi c rho)
    (hr0 : 0 ≤ rem) {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hsT : ∀ i, s i < T)
    (hρ : rho = 0 → ∀ i, 0 < s i) :
    IsProbabilityMeasure (epochSaPrior lam mu psi c rho rem T s) :=
  isProbabilityMeasure_saPriorOf h.saRateFns hs0 hsT fun i =>
    epochSaTip_pos h hr0 (hs0 i) fun e => hρ e i

/-- The total mass given the root age is finite. -/
theorem epochSaRootMeasure_lt_top [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (h : EpochRates lam mu psi c rho) (s : ι → ℝ) (R : ℝ) :
    epochSaRootMeasure lam mu psi c rho rem s R univ < ∞ :=
  saRootMeasureOf_lt_top hn h.saRateFns s R

/-- The total mass given the root age is positive. -/
theorem epochSaRootMeasure_univ_ne_zero [Nonempty ι] (h : EpochRates lam mu psi c rho)
    (hr0 : 0 ≤ rem) {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i) {R : ℝ}
    (hsR : ∀ i, s i < R) (hρ : rho = 0 → ∀ i, 0 < s i) :
    epochSaRootMeasure lam mu psi c rho rem s R univ ≠ 0 :=
  saRootMeasureOf_univ_ne_zero h.saRateFns hs0 hsR fun i =>
    epochSaTip_pos h hr0 (hs0 i) fun e => hρ e i

/-- **The fossilized birth-death prior with rates constant within epochs, given the sampling ages
and the root age, is a probability measure**, for two or more taxa of ages in `[0, R)`, all positive
when `ρ = 0`. -/
theorem isProbabilityMeasure_epochSaRootPrior [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (h : EpochRates lam mu psi c rho) (hr0 : 0 ≤ rem) {s : ι → ℝ}
    (hs0 : ∀ i, 0 ≤ s i) {R : ℝ} (hsR : ∀ i, s i < R) (hρ : rho = 0 → ∀ i, 0 < s i) :
    IsProbabilityMeasure (epochSaRootPrior lam mu psi c rho rem s R) :=
  isProbabilityMeasure_saRootPriorOf hn h.saRateFns hs0 hsR fun i =>
    epochSaTip_pos h hr0 (hs0 i) fun e => hρ e i

/-! ### Constant rates as a special case -/

theorem epochLam_one (lam : Fin 1 → ℝ) (c : Fin 0 → ℝ) : epochLam lam c = fun _ => lam 0 :=
  funext fun _ => congrArg lam (Subsingleton.elim (α := Fin 1) _ _)

theorem epochPsi_one (psi : Fin 1 → ℝ) (c : Fin 0 → ℝ) : epochPsi psi c = fun _ => psi 0 :=
  epochLam_one psi c

section One

variable (lam mu psi : Fin 1 → ℝ) (c : Fin 0 → ℝ) (rho rem T : ℝ)

/-- With one epoch the density is `saDens`. -/
theorem epochSaDens_one (s : ι → ℝ) : epochSaDens lam mu psi c rho rem T s
    = saDens (lam 0) (mu 0) (psi 0) rho rem T s := by
  rw [epochSaDens, epochP0_one, epochG_one, epochLam_one, epochPsi_one, saDensOf_const]

/-- **With one epoch the prior given the origin is `saPrior`.** -/
theorem epochSaPrior_one [Nonempty ι] (s : ι → ℝ) : epochSaPrior lam mu psi c rho rem T s
    = saPrior (lam 0) (mu 0) (psi 0) rho rem T s := by
  rw [epochSaPrior, epochP0_one, epochG_one, epochLam_one, epochPsi_one, saPriorOf_const]

/-- **With one epoch the prior given the root age is `saRootPrior`.** -/
theorem epochSaRootPrior_one [Nonempty ι] (s : ι → ℝ) (R : ℝ) :
    epochSaRootPrior lam mu psi c rho rem s R
      = saRootPrior (lam 0) (mu 0) (psi 0) rho rem s R := by
  rw [epochSaRootPrior, epochP0_one, epochG_one, epochLam_one, epochPsi_one, saRootPriorOf_const]

end One

section Const

variable {l m p : ℝ} (h : EpochRates (fun _ => l) (fun _ => m) (fun _ => p) c rho)
include h

/-- With the same rates in every epoch the density is `saDens`. -/
theorem epochSaDens_const (s : ι → ℝ) :
    epochSaDens (fun _ => l) (fun _ => m) (fun _ => p) c rho rem T s
      = saDens l m p rho rem T s := by
  rw [epochSaDens, funext (epochP0_const h), funext (epochG_const h)]
  rfl

/-- **With the same rates in every epoch the prior given the origin is `saPrior`.** -/
theorem epochSaPrior_const [Nonempty ι] (s : ι → ℝ) :
    epochSaPrior (fun _ => l) (fun _ => m) (fun _ => p) c rho rem T s
      = saPrior l m p rho rem T s := by
  rw [epochSaPrior, funext (epochP0_const h), funext (epochG_const h)]
  rfl

/-- **With the same rates in every epoch the prior given the root age is `saRootPrior`.** -/
theorem epochSaRootPrior_const [Nonempty ι] (s : ι → ℝ) (R : ℝ) :
    epochSaRootPrior (fun _ => l) (fun _ => m) (fun _ => p) c rho rem s R
      = saRootPrior l m p rho rem s R := by
  rw [epochSaRootPrior, funext (epochP0_const h), funext (epochG_const h)]
  rfl

end Const

/-! ### Kernels in the parameters -/

section Kernel

variable {Φ : Type*} [MeasurableSpace Φ] {lamF muF psiF : Φ → Fin (k + 1) → ℝ}
  {cF : Φ → Fin k → ℝ} {rhoF remF TF : Φ → ℝ}

/-- A rate by epoch is measurable jointly in the rates, the change times and the age. -/
theorem measurable_epochLam_comp {f : Φ → ℝ} (hl : Measurable lamF) (hc : Measurable cF)
    (hf : Measurable f) : Measurable fun x => epochLam (lamF x) (cF x) (f x) := by
  have h : Measurable fun z : (Fin (k + 1) → ℝ) × Fin (k + 1) => z.1 z.2 :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  exact h.comp (hl.prodMk ((measurable_epoch_param k).comp (hc.prodMk hf)))

variable (hl : Measurable lamF) (hm : Measurable muF) (hp : Measurable psiF) (hc : Measurable cF)
  (hr : Measurable rhoF) (hrem : Measurable remF) (hT : Measurable TF)

section Joint

include hl hc in
private theorem joint_lam : Measurable fun q : Φ × ℝ => epochLam (lamF q.1) (cF q.1) q.2 :=
  measurable_epochLam_comp (hl.comp measurable_fst) (hc.comp measurable_fst) measurable_snd

include hl hm hp hc hr

private theorem joint_p0 : Measurable fun q : Φ × ℝ =>
    epochP0 (lamF q.1) (muF q.1) (psiF q.1) (cF q.1) (rhoF q.1) q.2 :=
  measurable_epochP0_comp (hl.comp measurable_fst) (hm.comp measurable_fst)
    (hp.comp measurable_fst) (hc.comp measurable_fst) (hr.comp measurable_fst) measurable_snd

private theorem joint_g : Measurable fun q : Φ × ℝ =>
    epochG (lamF q.1) (muF q.1) (psiF q.1) (cF q.1) (rhoF q.1) q.2 :=
  measurable_epochG_comp (hl.comp measurable_fst) (hm.comp measurable_fst)
    (hp.comp measurable_fst) (hc.comp measurable_fst) (hr.comp measurable_fst) measurable_snd

include hrem

/-- **The density given the origin is measurable jointly in the rates, the change times, `ρ`, the
removal probability, the origin and the tree.** -/
theorem measurable_epochSaDens_param (hT : Measurable TF) (s : ι → ℝ) :
    Measurable fun z : Φ × SATree ι => epochSaDens (lamF z.1) (muF z.1) (psiF z.1) (cF z.1)
      (rhoF z.1) (remF z.1) (TF z.1) s z.2 :=
  measurable_saDensOf_param (L := fun φ => epochLam (lamF φ) (cF φ))
    (P := fun φ => epochPsi (psiF φ) (cF φ))
    (Q := fun φ => epochP0 (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ))
    (G := fun φ => epochG (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ))
    (joint_lam hl hc) (joint_lam hp hc) (joint_p0 hl hm hp hc hr)
    (joint_g hl hm hp hc hr) hr hrem hT s

/-- **The density given the root age is measurable jointly in the rates, the change times, `ρ`, the
removal probability and the tree.** -/
theorem measurable_epochSaRootTreeDens_param (s : ι → ℝ) :
    Measurable fun z : Φ × SATree ι => epochSaRootTreeDens (lamF z.1) (muF z.1) (psiF z.1) (cF z.1)
      (rhoF z.1) (remF z.1) s z.2 :=
  measurable_saRootTreeDensOf_param (L := fun φ => epochLam (lamF φ) (cF φ))
    (P := fun φ => epochPsi (psiF φ) (cF φ))
    (Q := fun φ => epochP0 (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ))
    (G := fun φ => epochG (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ))
    (joint_lam hl hc) (joint_lam hp hc) (joint_p0 hl hm hp hc hr)
    (joint_g hl hm hp hc hr) hr hrem s

/-- The mass of a set of trees given the origin is measurable in the parameters. -/
theorem measurable_epochSaMeasure_apply [Nonempty ι] (hT : Measurable TF) (s : ι → ℝ)
    {S : Set (SATree ι)} (hS : MeasurableSet S) :
    Measurable fun φ => epochSaMeasure (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ) (remF φ)
      (TF φ) s S :=
  measurable_saMeasureOf_apply (L := fun φ => epochLam (lamF φ) (cF φ))
    (P := fun φ => epochPsi (psiF φ) (cF φ))
    (Q := fun φ => epochP0 (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ))
    (G := fun φ => epochG (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ))
    (joint_lam hl hc) (joint_lam hp hc) (joint_p0 hl hm hp hc hr)
    (joint_g hl hm hp hc hr) hr hrem hT s hS

/-- The mass of a set of trees given the root age is measurable in the parameters. -/
theorem measurable_epochSaRootMeasure_apply [Nonempty ι] (hT : Measurable TF) (s : ι → ℝ)
    {S : Set (SATree ι)} (hS : MeasurableSet S) :
    Measurable fun φ => epochSaRootMeasure (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ) (remF φ)
      s (TF φ) S :=
  measurable_saRootMeasureOf_apply (L := fun φ => epochLam (lamF φ) (cF φ))
    (P := fun φ => epochPsi (psiF φ) (cF φ))
    (Q := fun φ => epochP0 (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ))
    (G := fun φ => epochG (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ))
    (joint_lam hl hc) (joint_lam hp hc) (joint_p0 hl hm hp hc hr)
    (joint_g hl hm hp hc hr) hr hrem hT s hS

end Joint

/-- **The prior given the origin, as a kernel in its parameters** `φ ↦ (λ, μ, ψ, c, ρ, r, T)`, for
the sampling ages `s`. -/
noncomputable def epochSaKernel [Nonempty ι] (s : ι → ℝ) : Kernel Φ (SATree ι) where
  toFun φ := epochSaPrior (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ) (remF φ) (TF φ) s
  measurable' := Measure.measurable_of_measurable_coe _ fun S hS => by
    simp only [epochSaPrior_eq_smul, smul_apply, smul_eq_mul]
    exact (measurable_epochSaMeasure_apply hl hm hp hc hr hrem hT s MeasurableSet.univ).inv.mul
      (measurable_epochSaMeasure_apply hl hm hp hc hr hrem hT s hS)

/-- **The prior given the root age, as a kernel in its parameters** `φ ↦ (λ, μ, ψ, c, ρ, r, R)`, for
the sampling ages `s`. -/
noncomputable def epochSaRootKernel [Nonempty ι] (s : ι → ℝ) : Kernel Φ (SATree ι) where
  toFun φ := epochSaRootPrior (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ) (remF φ) s (TF φ)
  measurable' := Measure.measurable_of_measurable_coe _ fun S hS => by
    simp only [epochSaRootPrior_eq_smul, smul_apply, smul_eq_mul]
    exact (measurable_epochSaRootMeasure_apply hl hm hp hc hr hrem hT s
      MeasurableSet.univ).inv.mul (measurable_epochSaRootMeasure_apply hl hm hp hc hr hrem hT s hS)

theorem epochSaKernel_apply [Nonempty ι] (s : ι → ℝ) (φ : Φ) :
    epochSaKernel (ι := ι) hl hm hp hc hr hrem hT s φ
      = epochSaPrior (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ) (remF φ) (TF φ) s := rfl

theorem epochSaRootKernel_apply [Nonempty ι] (s : ι → ℝ) (φ : Φ) :
    epochSaRootKernel (ι := ι) hl hm hp hc hr hrem hT s φ
      = epochSaRootPrior (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ) (remF φ) s (TF φ) := rfl

/-- **The prior given the origin is a Markov kernel in its parameters.** -/
theorem isMarkovKernel_epochSaKernel [Nonempty ι] {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i)
    (h : ∀ φ, EpochRates (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ))
    (hr0 : ∀ φ, 0 ≤ remF φ) (hsT : ∀ φ i, s i < TF φ)
    (hρ : ∀ φ, rhoF φ = 0 → ∀ i, 0 < s i) :
    IsMarkovKernel (epochSaKernel (ι := ι) hl hm hp hc hr hrem hT s) :=
  ⟨fun φ => isProbabilityMeasure_epochSaPrior (h φ) (hr0 φ) hs0 (hsT φ) (hρ φ)⟩

/-- **The prior given the root age is a Markov kernel in its parameters**, for two or more taxa. -/
theorem isMarkovKernel_epochSaRootKernel [Nonempty ι] (hn : 2 ≤ Fintype.card ι) {s : ι → ℝ}
    (hs0 : ∀ i, 0 ≤ s i) (h : ∀ φ, EpochRates (lamF φ) (muF φ) (psiF φ) (cF φ) (rhoF φ))
    (hr0 : ∀ φ, 0 ≤ remF φ) (hsR : ∀ φ i, s i < TF φ)
    (hρ : ∀ φ, rhoF φ = 0 → ∀ i, 0 < s i) :
    IsMarkovKernel (epochSaRootKernel (ι := ι) hl hm hp hc hr hrem hT s) :=
  ⟨fun φ => isProbabilityMeasure_epochSaRootPrior hn (h φ) (hr0 φ) hs0 (hsR φ)
    (hρ φ)⟩

end Kernel

end Epoch

end PhyloLean
