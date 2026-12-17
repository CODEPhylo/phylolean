import PhyloLean.Coalescent.TreeDensity
import PhyloLean.PointProcess.Density
import PhyloLean.PointProcess.Ranked

/-!
# Priors with independent node heights and a uniform ranked tree

A prior on time-trees with all the tips sampled at the present (height `0`) in which the labelled
ranked tree is uniform and, given it, the `n - 1` node heights are independent draws from a
density `f` on the positive reals, put in increasing order. This is the law of the reconstructed
tree of a birth-death process conditioned on its number of tips and its time of origin, the node
heights being the depths of a coalescent point process (Gernhard 2008; Lambert and Stadler 2013),
with the labels of the tips exchangeable. The birth-death and Yule priors of `BirthDeath/Prior` are
the case of a particular `f`.

The prior is defined by its density on tree space: `n! / R` times `∏_j f (x j)` at the heights
`x` in order of rank, with `R` the number of ranked trees. That it is a probability measure, and
that its ranked tree is uniform, are proved here.

The density of a ranked tree is integrated against Lebesgue measure on its *valid* heights
(`validHeights`), those for which the matrix built from the ranked tree and the heights is a tree
with that ranked tree and those heights. With the tips at `0`, almost every positive increasing
vector is valid (`volume_posIncr_diff_validHeights`). The proof uses the coalescent: its density
on tree space is positive on every positive increasing vector, and it integrates to the same thing
on the valid heights as on all of them.

| Object | Meaning |
|---|---|
| `rankTreeDens g` | the density on tree space that is `g r x` at a tree with ranked tree `r` and heights in order of rank `x` |
| `rankedEvent r A` | the trees with ranked tree `r` and heights in order of rank in `A` |
| `posIncr k` | the positive increasing vectors of `k` heights |
| `iidConst ι` | `n! / R`, with `n` the number of node heights and `R` the number of ranked trees |
| `iidDens f` | the density `iidConst ι · ∏_j f (x j)` on positive increasing `x` |
| `iidPrior f` | `refMeasure 0` with the density `iidDens f` |

| Theorem | Statement |
|---|---|
| `withDensity_rankTreeDens_apply` | the mass of a set of trees under `refMeasure d` with density `rankTreeDens g`, ranked tree by ranked tree |
| `withDensity_rankTreeDens_rankedEvent` | the mass of `rankedEvent r A` is `∫ g r` over the valid heights in `A` |
| `volume_posIncr_diff_validHeights` | with the tips at `0`, almost every positive increasing vector is valid |
| `iidPrior_rankedEvent` | **the probability of the ranked tree `r` with heights in `A` is `iidConst ι · ∫_{A ∩ posIncr} ∏ f`** |
| `isProbabilityMeasure_iidPrior` | **it is a probability measure** |
| `iidPrior_ranked` | **the ranked tree is uniform** |
-/

open MeasureTheory Finset
open scoped ENNReal Nat

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Densities that depend on the ranked tree and the heights -/

open Classical in
/-- The density on tree space that is `g r x` at a tree with ranked tree `r` and heights in order of
rank `x`. -/
noncomputable def rankTreeDens (g : RankedTree ι → (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞)
    (t : TimeTree ι) : ℝ≥0∞ :=
  ∑ r : RankedTrees ι, if rankedOfGen t.toGen = some r.1 then
    g r.1 (rankHeights t.toGen (Fintype.card ι - 1)) else 0

theorem treeDens_eq_rankTreeDens (θ : ℝ) (s : ι → ℝ) (t₀ : ℝ) :
    treeDens θ s t₀ = rankTreeDens (rankDens θ s t₀) := rfl

variable {g : RankedTree ι → (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞}

theorem measurable_rankTreeDens (hg : ∀ r, Measurable (g r)) : Measurable (rankTreeDens g) := by
  refine Finset.measurable_sum _ fun r _ => Measurable.ite ?_ ?_ measurable_const
  · exact TimeTree.measurable_toGen (measurableSet_rankedOfGen_eq_some r.1)
  · exact (hg r.1).comp ((measurable_rankHeights _).comp TimeTree.measurable_toGen)

/-- A tree rebuilt from valid heights is a time-tree on all the tips with that ranked tree and
those heights. -/
theorem exists_treeOfHeights [Nonempty ι] {d : ι → ℝ} {r : RankedTree ι}
    {x : Fin (Fintype.card ι - 1) → ℝ} (hx : x ∈ validHeights d r) :
    ∃ hd : (treeOfHeights d r x).DistinctHeights, (treeOfHeights d r x).tips = Finset.univ ∧
      (treeOfHeights d r x).toRanked hd = r ∧
      rankHeights (treeOfHeights d r x).toGen (Fintype.card ι - 1) = x := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨u, hd, hu, huG, hur⟩ := rankedOfGen_eq_some_iff.1 h1
  have e : treeOfHeights d r x = u := by
    show treeOfGen (genOf d r x) = u
    rw [← huG, treeOfGen_toGen u hu]
  subst e
  exact ⟨hd, hu, hur, by rw [huG]; exact h2⟩

theorem rankTreeDens_treeOfHeights [Nonempty ι] {d : ι → ℝ} (r : RankedTrees ι)
    {x : Fin (Fintype.card ι - 1) → ℝ} (hx : x ∈ validHeights d r.1) :
    rankTreeDens g (treeOfHeights d r.1 x) = g r.1 x := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨u, hd, hu, huG, -⟩ := rankedOfGen_eq_some_iff.1 h1
  have hG : (treeOfHeights d r.1 x).toGen = genOf d r.1 x := toGen_treeOfGen ⟨u, hu, huG⟩
  unfold rankTreeDens
  rw [hG, Finset.sum_eq_single r]
  · rw [if_pos h1, h2]
  · intro r' _ hne
    rw [if_neg]
    intro h
    rw [h1, Option.some.injEq] at h
    exact hne (Subtype.ext h.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The mass of a set of trees under `refMeasure d` with the density `rankTreeDens g`, ranked tree
by ranked tree. -/
theorem withDensity_rankTreeDens_apply [Nonempty ι] (hg : ∀ r, Measurable (g r)) (d : ι → ℝ)
    {S : Set (TimeTree ι)} (hS : MeasurableSet S) :
    (refMeasure d).withDensity (rankTreeDens g) S
      = ∑ r : RankedTrees ι, ∫⁻ x in validHeights d r.1 ∩ treeOfHeights d r.1 ⁻¹' S, g r.1 x := by
  rw [withDensity_apply _ hS, refMeasure, Measure.restrict_sum _ hS, lintegral_sum_measure,
    tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [setLIntegral_map hS (measurable_rankTreeDens hg) (measurable_treeOfHeights d r.1),
    Measure.restrict_restrict (measurable_treeOfHeights d r.1 hS), Set.inter_comm]
  exact setLIntegral_congr_fun ((measurableSet_validHeights d r.1).inter
    (measurable_treeOfHeights d r.1 hS)) fun x hx => rankTreeDens_treeOfHeights r hx.1

/-- The trees with ranked tree `r` and heights in order of rank in `A`. -/
def rankedEvent (r : RankedTree ι) (A : Set (Fin (Fintype.card ι - 1) → ℝ)) : Set (TimeTree ι) :=
  {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
    rankHeights t.toGen (Fintype.card ι - 1) ∈ A}

theorem measurableSet_rankedEvent [Nonempty ι] (r : RankedTree ι) {A : Set (Fin (Fintype.card ι - 1) → ℝ)}
    (hA : MeasurableSet A) : MeasurableSet (rankedEvent r A) := by
  have e : rankedEvent r A
      = {t : TimeTree ι | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r}
        ∩ TimeTree.toGen ⁻¹' {G | rankHeights G (Fintype.card ι - 1) ∈ A} := by
    ext t
    simp only [rankedEvent, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hd, h1, h2, h3⟩; exact ⟨⟨hd, h1, h2⟩, h3⟩
    · rintro ⟨⟨hd, h1, h2⟩, h3⟩; exact ⟨hd, h1, h2, h3⟩
  rw [e]
  exact (measurableSet_setOf_toRanked_eq r).inter
    (TimeTree.measurable_toGen (measurable_rankHeights _ hA))

theorem rankedEvent_univ (r : RankedTree ι) :
    rankedEvent r Set.univ
      = {t : TimeTree ι | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r} := by
  ext t; simp [rankedEvent]

/-- **The mass of the trees with ranked tree `r` and heights in `A`** is the integral of `g r` over
the valid heights in `A`. -/
theorem withDensity_rankTreeDens_rankedEvent [Nonempty ι] (hg : ∀ r, Measurable (g r))
    (d : ι → ℝ) (r : RankedTrees ι) {A : Set (Fin (Fintype.card ι - 1) → ℝ)}
    (hA : MeasurableSet A) :
    (refMeasure d).withDensity (rankTreeDens g) (rankedEvent r.1 A)
      = ∫⁻ x in validHeights d r.1 ∩ A, g r.1 x := by
  classical
  have key : ∀ r' : RankedTrees ι,
      validHeights d r'.1 ∩ treeOfHeights d r'.1 ⁻¹' rankedEvent r.1 A
        = if r' = r then validHeights d r.1 ∩ A else ∅ := by
    intro r'
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, rankedEvent, Set.mem_setOf_eq]
    split_ifs with hr
    · subst hr
      constructor
      · rintro ⟨hx, hd, -, -, hx'⟩
        obtain ⟨-, -, -, e⟩ := exists_treeOfHeights hx
        exact ⟨hx, e ▸ hx'⟩
      · rintro ⟨hx, hxA⟩
        obtain ⟨hd, h1, h2, e⟩ := exists_treeOfHeights hx
        exact ⟨hx, hd, h1, h2, e.symm ▸ hxA⟩
    · simp only [Set.mem_empty_iff_false, iff_false, not_and]
      rintro hx ⟨hd, -, h2, -⟩
      obtain ⟨hd', -, h2', -⟩ := exists_treeOfHeights hx
      exact hr (Subtype.ext (h2'.symm.trans h2))
  rw [withDensity_rankTreeDens_apply hg d (measurableSet_rankedEvent r.1 hA)]
  simp_rw [key]
  rw [Finset.sum_eq_single r]
  · rw [if_pos rfl]
  · intro r' _ hne
    rw [if_neg hne, Measure.restrict_empty, lintegral_zero_measure]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### With the tips at the present, almost every positive increasing vector is valid -/

/-- The positive increasing vectors of `k` heights. -/
def posIncr (k : ℕ) : Set (Fin k → ℝ) := {x | StrictMono x ∧ ∀ j, 0 < x j}

theorem measurableSet_posIncr (k : ℕ) : MeasurableSet (posIncr k) := by
  have : posIncr k = {x : Fin k → ℝ | StrictMono x} ∩ ⋂ j, {x | 0 < x j} := by
    ext x; simp [posIncr]
  rw [this]
  exact PointProcess.measurableSet_strictMono.inter
    (MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j))

theorem contDens_ne_zero {θ : ℝ} (hθ : 0 < θ) :
    ∀ (k : ℕ) (τ : ℝ) (x : Fin k → ℝ), StrictMono x → (∀ j, τ < x j) → contDens θ k τ x ≠ 0
  | 0, _, _, _, _ => by simp [contDens]
  | k + 1, τ, x, hx, hτ => by
    simp only [contDens, if_pos (hτ 0)]
    refine mul_ne_zero ?_ (contDens_ne_zero hθ k (x 0) _ (hx.comp (Fin.strictMono_succ))
      fun j => hx (Fin.succ_pos j))
    exact (ENNReal.ofReal_pos.2 (mul_pos (inv_pos.2 hθ) (Real.exp_pos _))).ne'

/-- The density of the coalescent with the tips at `0`, on any ranked tree, is `contDens`. -/
theorem rankDens_zero_eq_contDens [Nonempty ι] (θ : ℝ) (r : RankedTree ι)
    (hr : r.tips = Finset.univ) (x : Fin (Fintype.card ι - 1) → ℝ) :
    rankDens θ (fun _ => 0) 0 r x = contDens θ (Fintype.card ι - 1) 0 x := by
  obtain ⟨hL, hlen, -⟩ := historyOf_spec r hr
  have hc : (singletons ι).card = Fintype.card ι - 1 + 1 := by
    rw [card_singletons_eq]
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    omega
  have hb : ∀ Z ∈ singletons ι, birth (startGen fun _ : ι => (0 : ℝ)) Z 0 = 0 := by
    intro Z hZ
    obtain ⟨i, rfl⟩ := mem_singletons_iff.1 hZ
    rw [birth_startGen_singleton_eq, max_self]
  exact histDens_eq_contDens _ _ _ _ _ valid_singletons hc hb _ hL hlen x

/-- **With the tips at `0`, almost every positive increasing vector of heights is valid** for every
ranked tree on all the tips. -/
theorem volume_posIncr_diff_validHeights [Nonempty ι] (r : RankedTrees ι) :
    volume (posIncr (Fintype.card ι - 1) \ validHeights (fun _ : ι => (0 : ℝ)) r.1) = 0 := by
  set Λ := constRate 1 one_pos
  have hΛ : IsConstRate Λ 1 := isConstRate_constRate 1 one_pos
  set V := validHeights (fun _ : ι => (0 : ℝ)) r.1
  set P := posIncr (Fintype.card ι - 1)
  have hV : MeasurableSet V := measurableSet_validHeights _ r.1
  have hPV : MeasurableSet (P \ V) := (measurableSet_posIncr _).diff hV
  have h1 := treePrior_ranked_rankHeights one_pos hΛ (fun _ => 0) 0 r.1 r.2 hPV
  rw [treePrior_eq_withDensity one_pos hΛ, treeDens_eq_rankTreeDens] at h1
  change (refMeasure _).withDensity _ (rankedEvent r.1 (P \ V)) = _ at h1
  rw [withDensity_rankTreeDens_rankedEvent (fun r => measurable_rankDens 1 _ 0 r) _ r hPV,
    Set.inter_diff_self, Measure.restrict_empty, lintegral_zero_measure] at h1
  have h0 := ((setLIntegral_eq_zero_iff hPV (measurable_rankDens 1 _ 0 r.1)).1 h1.symm)
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h0)
  simp only [Set.mem_setOf_eq, not_forall, exists_prop]
  refine ⟨hx, ?_⟩
  rw [rankDens_zero_eq_contDens 1 r.1 r.2]
  exact contDens_ne_zero one_pos _ 0 x hx.1.1 hx.1.2

/-- With the tips at `0`, a density on the positive increasing vectors integrates to the same
thing over the valid heights as over all of them. -/
theorem setLIntegral_validHeights_zero [Nonempty ι] (r : RankedTrees ι)
    {h : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞} {A : Set (Fin (Fintype.card ι - 1) → ℝ)}
    (_hA : MeasurableSet A) :
    ∫⁻ x in validHeights (fun _ : ι => (0 : ℝ)) r.1 ∩ A,
        (posIncr (Fintype.card ι - 1)).indicator h x
      = ∫⁻ x in A ∩ posIncr (Fintype.card ι - 1), h x := by
  rw [setLIntegral_indicator (measurableSet_posIncr _)]
  refine setLIntegral_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_posIncr_diff_validHeights r)] with x hx
  simp only [Set.mem_inter_iff, Set.mem_diff, not_and, not_not] at hx ⊢
  constructor
  · rintro ⟨hP, -, hxA⟩; exact ⟨hxA, hP⟩
  · rintro ⟨hxA, hP⟩; exact ⟨hP, hx hP, hxA⟩

/-! ### The prior -/

/-- `n! / R`, with `n` the number of node heights and `R` the number of ranked trees. -/
noncomputable def iidConst (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ≥0∞ :=
  ((Fintype.card ι - 1)! : ℝ≥0∞) / Fintype.card (RankedTrees ι)

/-- The density on tree space of the prior with a uniform ranked tree and node heights drawn
independently with density `f`: `n! / R · ∏_j f (x j)` at positive increasing heights `x`. -/
noncomputable def iidDens (f : ℝ → ℝ≥0∞) : TimeTree ι → ℝ≥0∞ :=
  rankTreeDens fun _ =>
    (posIncr (Fintype.card ι - 1)).indicator fun x => iidConst ι * ∏ j, f (x j)

/-- **The prior with a uniform ranked tree and node heights drawn independently with density
`f`**, all the tips at the present. -/
noncomputable def iidPrior [Nonempty ι] (f : ℝ → ℝ≥0∞) : Measure (TimeTree ι) :=
  (refMeasure fun _ : ι => (0 : ℝ)).withDensity (iidDens f)

variable {f : ℝ → ℝ≥0∞}

theorem measurable_prod_apply (hf : Measurable f) (k : ℕ) :
    Measurable fun x : Fin k → ℝ => ∏ j, f (x j) :=
  Finset.measurable_prod _ fun j _ => hf.comp (measurable_pi_apply j)

theorem measurable_iidG (hf : Measurable f) (r : RankedTree ι) :
    Measurable ((fun _ : RankedTree ι => (posIncr (Fintype.card ι - 1)).indicator
      fun x => iidConst ι * ∏ j, f (x j)) r) :=
  (measurable_const.mul (measurable_prod_apply hf _)).indicator (measurableSet_posIncr _)

theorem measurable_iidDens (hf : Measurable f) : Measurable (iidDens (ι := ι) f) :=
  measurable_rankTreeDens (measurable_iidG hf)

/-- **The probability of the ranked tree `r` with heights in order of rank in `A`** is
`n! / R` times the integral of `∏_j f (x j)` over the positive increasing vectors of `A`. -/
theorem iidPrior_rankedEvent [Nonempty ι] (hf : Measurable f) (r : RankedTrees ι)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    iidPrior f (rankedEvent r.1 A)
      = iidConst ι * ∫⁻ x in A ∩ posIncr (Fintype.card ι - 1), ∏ j, f (x j) := by
  unfold iidPrior iidDens
  rw [withDensity_rankTreeDens_rankedEvent (measurable_iidG hf) _ r hA,
    setLIntegral_validHeights_zero r hA,
    lintegral_const_mul _ (measurable_prod_apply hf _)]

/-- Independent draws with a density on the positive reals are increasing with probability
`1 / n!`. -/
theorem setLIntegral_posIncr_prod (hf : Measurable f)
    [IsProbabilityMeasure (volume.withDensity f)] (hf0 : ∀ x ≤ 0, f x = 0) (n : ℕ) :
    ∫⁻ x in posIncr n, ∏ j, f (x j) = ((n ! : ℕ) : ℝ≥0∞)⁻¹ := by
  have hpos : ∀ᵐ x ∂volume.withDensity f, 0 < x := by
    rw [ae_withDensity_iff hf]
    exact Filter.Eventually.of_forall fun x hx => lt_of_not_ge fun h => hx (hf0 x h)
  have h1 := PointProcess.cppLaw_ranked_rankHeights (n := n) hf hpos 1 MeasurableSet.univ
  have h2 := PointProcess.cppLaw_ranked (n := n) (volume.withDensity f) hpos 1
  simp only [Set.mem_univ, and_true, Set.univ_inter] at h1
  rw [h1] at h2
  rw [← h2, ← lintegral_indicator (measurableSet_posIncr n),
    ← lintegral_indicator PointProcess.measurableSet_strictMono]
  refine lintegral_congr fun x => ?_
  by_cases hm : StrictMono x
  · by_cases hp : ∀ j, 0 < x j
    · simp [Set.indicator, posIncr, hm, hp]
    · push Not at hp
      obtain ⟨j, hj⟩ := hp
      have : ∏ j, f (x j) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (hf0 _ hj)
      simp [Set.indicator, posIncr, hm, this]
  · simp [Set.indicator, posIncr, hm]

theorem nonempty_rankedTrees [Nonempty ι] : Nonempty (RankedTrees ι) := by
  have h := ae_treePrior (ι := ι) (Λ := constRate 1 one_pos) (fun _ => 0) 0
  obtain ⟨t, ht, hd⟩ := h.exists
  exact ⟨⟨t.toRanked hd, by rw [TimeTree.tips_toRanked, ht]⟩⟩

/-- **The ranked tree is uniform.** Each ranked tree on all the tips has probability `1 / R`. -/
theorem iidPrior_ranked [Nonempty ι] (hf : Measurable f)
    [IsProbabilityMeasure (volume.withDensity f)] (hf0 : ∀ x ≤ 0, f x = 0) (r : RankedTrees ι) :
    iidPrior f {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r.1}
      = ((Fintype.card (RankedTrees ι) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [← rankedEvent_univ, iidPrior_rankedEvent hf r MeasurableSet.univ, Set.univ_inter,
    setLIntegral_posIncr_prod hf hf0, iidConst, div_eq_mul_inv, mul_comm, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

/-- **The prior is a probability measure.** -/
theorem isProbabilityMeasure_iidPrior [Nonempty ι] (hf : Measurable f)
    [IsProbabilityMeasure (volume.withDensity f)] (hf0 : ∀ x ≤ 0, f x = 0) :
    IsProbabilityMeasure (iidPrior (ι := ι) f) := by
  have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
  constructor
  unfold iidPrior iidDens
  rw [withDensity_rankTreeDens_apply (measurable_iidG hf) _ MeasurableSet.univ]
  simp_rw [Set.preimage_univ, Set.inter_univ]
  have e : ∀ r : RankedTrees ι, ∫⁻ x in validHeights (fun _ : ι => (0 : ℝ)) r.1,
      (posIncr (Fintype.card ι - 1)).indicator (fun x => iidConst ι * ∏ j, f (x j)) x
        = (Fintype.card (RankedTrees ι) : ℝ≥0∞)⁻¹ := by
    intro r
    have := setLIntegral_validHeights_zero (h := fun x => iidConst ι * ∏ j, f (x j)) r
      MeasurableSet.univ
    rw [Set.inter_univ, Set.univ_inter] at this
    rw [this, lintegral_const_mul _ (measurable_prod_apply hf _), setLIntegral_posIncr_prod hf hf0, iidConst,
      div_eq_mul_inv, mul_comm, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]
  simp_rw [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp)

end PhyloLean
