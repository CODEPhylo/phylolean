import PhyloLean.BirthDeath.Forward.Orient
import PhyloLean.BirthDeath.ParamKernel

/-!
# Birth-death and Yule priors conditioned on the root age

PhyloSpec's `rootAge` is the age of the root node, the most recent common ancestor of the taxa,
not the time of origin of the process above it (`bdPrior`). The birth-death process with `n`
sampled tips at the present, conditioned on its root at `R`, has a uniform labelled ranked tree,
the root at `R`, and the other `n - 2` node heights independent draws of the node depth of the
coalescent point process conditioned to be below `R`, put in increasing order (Gernhard 2008): the
law of the root's two subtrees below `R`. For the birth-death node depth this conditional density
is `bdDepth b d ρ R`.

The law is singular with respect to `refMeasure 0`, the root height being fixed: it is defined as
Lebesgue measure on the heights below the root, carried to tree space for each ranked tree. Every
positive increasing vector of heights is valid with the tips at the present
(`posIncr_subset_validHeights`), so the root is at `R` for every `R`, not only almost every.

| Object | Meaning |
|---|---|
| `rootHeights R y` | heights in order of rank: `y` below, `R` at the top rank |
| `topAt R` | the heights whose top rank is at `R` |
| `rootConst ι` | `(n - 2)! / R`, with `R` the number of ranked trees |
| `rootIidPrior g R` | **a uniform ranked tree, the root at `R`, the other heights independent with density `g`** |
| `bdRootPrior b d ρ R` | the birth-death prior conditioned on the root age `R` |
| `yuleRootPrior b R` | the Yule prior conditioned on the root age `R`, `bdRootPrior b 0 1 R` |
| `rootIidKernel`, `bdRootKernel` | the same as kernels in their parameters |
| `rootJointDens h g` | the density on tree space of a root age with density `h` and the tree given it |
| `bdRootLaw ι b d ρ T` | the density of the root height of `bdPrior b d ρ T`, `(n - 1) Φ(R)^(n - 2) f(R)` |

| Theorem | Statement |
|---|---|
| `posIncr_subset_validHeights` | **with the tips at `0`, every positive increasing vector of heights is valid** |
| `isProbabilityMeasure_rootIidPrior` | it is a probability measure |
| `rootIidPrior_rankedEvent` | **the probability of the ranked tree `r` with heights in `A` is `(n - 2)! / R · ∫ ∏ g` over the `y` below the root with `rootHeights R y ∈ A`** |
| `rootIidPrior_ranked` | the ranked tree is uniform |
| `ae_rootIidPrior` | **almost surely the heights are positive and increasing with the root at `R`** |
| `isProbabilityMeasure_bdRootPrior`, `ae_bdRootPrior`, `bdRootPrior_ranked` | the same for birth-death |
| `isMarkovKernel_bdRootKernel` | the birth-death root-age kernel is Markov |
| `lintegral_split_top` | Lebesgue measure on the heights is Lebesgue measure on the root times that on the heights below it |
| `bind_rootIidKernel` | **a root age with density `h`, then the tree conditioned on it: the tree has density `rootJointDens h g` on `refMeasure 0`** |
| `bdPrior_eq_bind` | **the origin-conditioned birth-death prior is its root height, with density `bdRootLaw`, followed by the prior conditioned on that root age** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Every positive increasing vector of heights is valid -/

/-- **With the tips at `0`, every positive increasing vector of heights is valid** for every ranked
tree on all the tips. -/
theorem posIncr_subset_validHeights [Nonempty ι] (r : RankedTrees ι) :
    posIncr (Fintype.card ι - 1) ⊆ validHeights (fun _ : ι => (0 : ℝ)) r.1 := by
  intro y hy
  obtain ⟨o, ho, e⟩ := RankedTree.exists_rep r.1
  have hu : o.tips = Finset.univ := by rw [← RankedTree.tips_mk o ho, ← e]; exact r.2
  rw [e]
  refine OrientedRankedTree.mem_validHeights _ ho hu hy.1 fun a b hab => ?_
  have ha : a ∈ o.tips := hu ▸ Finset.mem_univ a
  have hb : b ∈ o.tips := hu ▸ Finset.mem_univ b
  rw [OrientedRankedTree.genOf_mk _ ho hu, OrientedRankedTree.toGen_withHeights _ _ ho.1 hab ha hb]
  have hlt : OrientedRankedTree.mrcaRank a b o < Fintype.card ι - 1 :=
    Finset.mem_range.1 (OrientedRankedTree.ranks_eq_range ho hu ▸
      OrientedRankedTree.mrcaRank_mem_ranks ho.1 hab ha hb)
  simp only [OrientedRankedTree.extHeights, hlt, ↓reduceDIte]
  exact hy.2 _

/-! ### Heights with the root at `R` -/

/-- Heights in order of rank: `y` below, `R` at the top rank. -/
def rootHeights (R : ℝ) (y : Fin (Fintype.card ι - 2) → ℝ) : Fin (Fintype.card ι - 1) → ℝ :=
  fun j => if h : (j : ℕ) < Fintype.card ι - 2 then y ⟨j, h⟩ else R

theorem measurable_rootHeights :
    Measurable fun p : ℝ × (Fin (Fintype.card ι - 2) → ℝ) => rootHeights p.1 p.2 := by
  refine measurable_pi_iff.2 fun j => ?_
  unfold rootHeights
  by_cases h : (j : ℕ) < Fintype.card ι - 2
  · simp only [h, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_snd
  · simp only [h, ↓reduceDIte]; exact measurable_fst

/-- Positive increasing heights below a positive `R`, with `R` on top, are positive and
increasing. -/
theorem rootHeights_mem_posIncr {R : ℝ} (hR : 0 < R) {y : Fin (Fintype.card ι - 2) → ℝ}
    (hy : y ∈ posIncr _) (hyR : ∀ j, y j < R) :
    rootHeights R y ∈ posIncr (Fintype.card ι - 1) := by
  refine ⟨fun i j hij => ?_, fun j => ?_⟩
  · have hij' : (i : ℕ) < j := hij
    unfold rootHeights
    by_cases hj : (j : ℕ) < Fintype.card ι - 2
    · have hi : (i : ℕ) < Fintype.card ι - 2 := by omega
      simp only [hi, hj, ↓reduceDIte]
      exact hy.1 (show (⟨i, hi⟩ : Fin _) < ⟨j, hj⟩ from hij')
    · by_cases hi : (i : ℕ) < Fintype.card ι - 2
      · simp only [hi, hj, ↓reduceDIte]; exact hyR _
      · exfalso; have := j.isLt; omega
  · unfold rootHeights
    split_ifs
    exacts [hy.2 _, hR]

/-- The heights whose top rank is at `R`. -/
def topAt (R : ℝ) : Set (Fin (Fintype.card ι - 1) → ℝ) :=
  {x | ∀ j : Fin (Fintype.card ι - 1), Fintype.card ι - 2 ≤ (j : ℕ) → x j = R}

theorem measurableSet_topAt (R : ℝ) : MeasurableSet (topAt (ι := ι) R) := by
  have e : topAt (ι := ι) R
      = ⋂ j : Fin (Fintype.card ι - 1), ⋂ (_ : Fintype.card ι - 2 ≤ (j : ℕ)), {x | x j = R} := by
    ext x; simp [topAt]
  rw [e]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (measurable_pi_apply j) measurable_const

theorem rootHeights_mem_topAt (R : ℝ) (y : Fin (Fintype.card ι - 2) → ℝ) :
    rootHeights R y ∈ topAt R := by
  intro j hj
  simp [rootHeights, not_lt.2 hj]

/-! ### The prior -/

/-- `(n - 2)! / R`, with `n - 2` the number of node heights below the root and `R` the number of
ranked trees. -/
noncomputable def rootConst (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ≥0∞ :=
  ((Fintype.card ι - 2)! : ℝ≥0∞) / Fintype.card (RankedTrees ι)

/-- The density of the heights below the root: `(n - 2)! / R · ∏_j g (y j)` at positive
increasing `y`. -/
noncomputable def rootDens (g : ℝ → ℝ≥0∞) : (Fin (Fintype.card ι - 2) → ℝ) → ℝ≥0∞ :=
  (posIncr _).indicator fun y => rootConst ι * ∏ j, g (y j)

/-- **The prior with a uniform ranked tree, the root at `R`, and the other node heights
independent with density `g`**, all the tips at the present. -/
noncomputable def rootIidPrior [Nonempty ι] (g : ℝ → ℝ≥0∞) (R : ℝ) : Measure (TimeTree ι) :=
  Measure.sum fun r : RankedTrees ι =>
    ((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).withDensity (rootDens (ι := ι) g)).map
      fun y => treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights R y)

variable {g : ℝ → ℝ≥0∞} {R : ℝ}

theorem measurable_rootDens (hg : Measurable g) : Measurable (rootDens (ι := ι) g) :=
  (measurable_const.mul (measurable_prod_apply hg _)).indicator (measurableSet_posIncr _)

theorem measurable_treeOfRootHeights [Nonempty ι] (r : RankedTree ι) :
    Measurable fun p : ℝ × (Fin (Fintype.card ι - 2) → ℝ) =>
      treeOfHeights (fun _ : ι => (0 : ℝ)) r (rootHeights p.1 p.2) :=
  (measurable_treeOfHeights _ r).comp measurable_rootHeights

theorem measurable_treeOfRootHeights' [Nonempty ι] (r : RankedTree ι) (R : ℝ) :
    Measurable fun y : Fin (Fintype.card ι - 2) → ℝ =>
      treeOfHeights (fun _ : ι => (0 : ℝ)) r (rootHeights R y) :=
  (measurable_treeOfRootHeights r).comp (measurable_const.prodMk measurable_id)

/-- The mass of a set of trees, ranked tree by ranked tree. -/
theorem rootIidPrior_apply [Nonempty ι] {S : Set (TimeTree ι)}
    (hS : MeasurableSet S) :
    rootIidPrior g R S = ∑ r : RankedTrees ι, ∫⁻ y,
      {y | treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights R y) ∈ S}.indicator
        (rootDens g) y := by
  rw [rootIidPrior, Measure.sum_apply _ hS, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Measure.map_apply (measurable_treeOfRootHeights' r.1 R) hS,
    withDensity_apply _ (measurable_treeOfRootHeights' r.1 R hS),
    ← lintegral_indicator (measurable_treeOfRootHeights' r.1 R hS)]
  rfl

theorem setLIntegral_rootDens [Nonempty ι] (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity g)] (hg0 : ∀ x ≤ 0, g x = 0) :
    ∫⁻ y, rootDens (ι := ι) g y = (Fintype.card (RankedTrees ι) : ℝ≥0∞)⁻¹ := by
  rw [rootDens, lintegral_indicator (measurableSet_posIncr _),
    lintegral_const_mul _ (measurable_prod_apply hg _), setLIntegral_posIncr_prod hg hg0,
    rootConst, div_eq_mul_inv, mul_comm, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

/-- **The prior is a probability measure.** -/
theorem isProbabilityMeasure_rootIidPrior [Nonempty ι] (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity g)] (hg0 : ∀ x ≤ 0, g x = 0) (R : ℝ) :
    IsProbabilityMeasure (rootIidPrior (ι := ι) g R) := by
  have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
  constructor
  rw [rootIidPrior_apply MeasurableSet.univ]
  simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ]
  simp_rw [setLIntegral_rootDens hg hg0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp)

/-- Where the density is positive the heights are positive, increasing and below `R`. -/
theorem mem_of_rootDens_ne_zero (hgR : ∀ x, R ≤ x → g x = 0) {y : Fin (Fintype.card ι - 2) → ℝ}
    (hy : rootDens g y ≠ 0) : y ∈ posIncr _ ∧ ∀ j, y j < R := by
  have hP : y ∈ posIncr _ := by
    by_contra h; exact hy (Set.indicator_of_notMem h _)
  refine ⟨hP, fun j => lt_of_not_ge fun hj => hy ?_⟩
  rw [rootDens, Set.indicator_of_mem hP]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (hgR _ hj))

/-- **The probability of the ranked tree `r` with heights in order of rank in `A`** is
`(n - 2)! / R` times the integral of `∏_j g (y j)` over the positive increasing `y` with
`rootHeights R y ∈ A`, when `g` vanishes above `R`. -/
theorem rootIidPrior_rankedEvent [Nonempty ι] (hg : Measurable g) (hR : 0 < R)
    (hgR : ∀ x, R ≤ x → g x = 0) (r : RankedTrees ι)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    rootIidPrior g R (rankedEvent r.1 A)
      = rootConst ι * ∫⁻ y in posIncr _ ∩ {y | rootHeights R y ∈ A}, ∏ j, g (y j) := by
  classical
  have hQ : MeasurableSet {y : Fin (Fintype.card ι - 2) → ℝ | rootHeights R y ∈ A} :=
    (measurable_rootHeights.comp (measurable_const.prodMk measurable_id)) hA
  rw [rootIidPrior_apply (measurableSet_rankedEvent r.1 hA),
    ← lintegral_finsetSum _ fun r' _ => (measurable_rootDens hg).indicator
      (measurable_treeOfRootHeights' r'.1 R (measurableSet_rankedEvent r.1 hA)),
    ← lintegral_const_mul _ (measurable_prod_apply hg _),
    ← lintegral_indicator ((measurableSet_posIncr _).inter hQ)]
  refine lintegral_congr fun y => ?_
  by_cases hd : rootDens g y = 0
  · have h1 : ∀ r' : RankedTrees ι,
        {y | treeOfHeights (fun _ : ι => (0 : ℝ)) r'.1 (rootHeights R y) ∈ rankedEvent r.1 A}.indicator
          (rootDens g) y = 0 := fun r' => by
      simp only [Set.indicator_apply]; split_ifs <;> simp [hd]
    rw [Finset.sum_eq_zero fun r' _ => h1 r', Set.indicator_apply]
    split_ifs with h
    · rw [rootDens, Set.indicator_of_mem h.1] at hd; exact hd.symm
    · rfl
  · obtain ⟨hP, hyR⟩ := mem_of_rootDens_ne_zero hgR hd
    have hx := rootHeights_mem_posIncr hR hP hyR
    have key : ∀ r' : RankedTrees ι,
        treeOfHeights (fun _ : ι => (0 : ℝ)) r'.1 (rootHeights R y) ∈ rankedEvent r.1 A
          ↔ r' = r ∧ rootHeights R y ∈ A := by
      intro r'
      obtain ⟨hd', h1, h2, e⟩ := exists_treeOfHeights (posIncr_subset_validHeights r' hx)
      constructor
      · rintro ⟨hd'', -, h2', hA'⟩
        exact ⟨Subtype.ext (h2.symm.trans h2'), e ▸ hA'⟩
      · rintro ⟨rfl, hA'⟩
        exact ⟨hd', h1, h2, e.symm ▸ hA'⟩
    have hval : rootDens g y = rootConst ι * ∏ j, g (y j) := by
      rw [rootDens, Set.indicator_of_mem hP]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, key, Set.mem_inter_iff, hP, true_and]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    by_cases hxA : rootHeights R y ∈ A
    · simp only [hxA, and_true, ↓reduceIte, Finset.filter_eq', Finset.mem_univ,
        Finset.sum_singleton, hval]
    · simp [hxA]

/-- **The ranked tree is uniform.** -/
theorem rootIidPrior_ranked [Nonempty ι] (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity g)] (hg0 : ∀ x ≤ 0, g x = 0) (hR : 0 < R)
    (hgR : ∀ x, R ≤ x → g x = 0) (r : RankedTrees ι) :
    rootIidPrior g R {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r.1}
      = ((Fintype.card (RankedTrees ι) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [← rankedEvent_univ, rootIidPrior_rankedEvent hg hR hgR r MeasurableSet.univ]
  simp only [Set.mem_univ, Set.ofPred_true, Set.inter_univ]
  rw [← lintegral_const_mul _ (measurable_prod_apply hg _),
    ← lintegral_indicator (measurableSet_posIncr _)]
  exact setLIntegral_rootDens hg hg0

/-- **Almost surely the heights in order of rank are positive and increasing, with the root at
`R`**, when `g` vanishes above `R`. -/
theorem ae_rootIidPrior [Nonempty ι] (hg : Measurable g) (hR : 0 < R)
    (hgR : ∀ x, R ≤ x → g x = 0) :
    ∀ᵐ t ∂rootIidPrior g R, t ∈ ⋃ r : RankedTrees ι, rankedEvent r.1 (topAt R ∩ posIncr _) := by
  have hS : MeasurableSet (⋃ r : RankedTrees ι, rankedEvent r.1 (topAt (ι := ι) R ∩ posIncr _)) :=
    MeasurableSet.iUnion fun r =>
      measurableSet_rankedEvent r.1 ((measurableSet_topAt R).inter (measurableSet_posIncr _))
  rw [rootIidPrior, Measure.ae_sum_iff]
  intro r
  refine (ae_map_iff (measurable_treeOfRootHeights' r.1 R).aemeasurable hS).2 ?_
  rw [ae_withDensity_iff (measurable_rootDens hg)]
  refine Filter.Eventually.of_forall fun y hy => ?_
  obtain ⟨hP, hyR⟩ := mem_of_rootDens_ne_zero hgR hy
  have hx := rootHeights_mem_posIncr hR hP hyR
  obtain ⟨hd, h1, h2, e⟩ := exists_treeOfHeights (posIncr_subset_validHeights r hx)
  exact Set.mem_iUnion.2 ⟨r, hd, h1, h2, e.symm ▸ ⟨rootHeights_mem_topAt R y, hx⟩⟩

/-! ### Birth-death and Yule -/

variable {b d ρ : ℝ}

theorem bdDepth_of_ge {T x : ℝ} (hx : T ≤ x) : bdDepth b d ρ T x = 0 := by
  unfold bdDepth
  exact indicator_of_notMem (fun h => absurd (mem_Ioo.1 h).2 (not_lt.2 hx)) _

theorem isProbabilityMeasure_withDensity_bdDepth {T : ℝ} (hρb : 0 < ρ * b) (hT : 0 < T) :
    IsProbabilityMeasure (volume.withDensity (bdDepth b d ρ T)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_bdDepth hρb hT]⟩

/-- **The birth-death prior conditioned on the root age `R`**: a uniform ranked tree, the root at
`R`, and the other node heights independent with the node depth density conditioned to be below
`R`. -/
noncomputable def bdRootPrior [Nonempty ι] (b d ρ R : ℝ) : Measure (TimeTree ι) :=
  rootIidPrior (bdDepth b d ρ R) R

/-- The Yule prior conditioned on the root age `R`. -/
noncomputable def yuleRootPrior [Nonempty ι] (b R : ℝ) : Measure (TimeTree ι) := bdRootPrior b 0 1 R

theorem isProbabilityMeasure_bdRootPrior [Nonempty ι] (hρb : 0 < ρ * b) (hR : 0 < R) :
    IsProbabilityMeasure (bdRootPrior (ι := ι) b d ρ R) :=
  haveI := isProbabilityMeasure_withDensity_bdDepth (d := d) hρb hR
  isProbabilityMeasure_rootIidPrior (measurable_bdDepth b d ρ R) (fun _ hx => bdDepth_of_nonpos hx) R

theorem isProbabilityMeasure_yuleRootPrior [Nonempty ι] (hb : 0 < b) (hR : 0 < R) :
    IsProbabilityMeasure (yuleRootPrior (ι := ι) b R) :=
  isProbabilityMeasure_bdRootPrior (by simpa using hb) hR

/-- **Almost surely the root of the birth-death prior conditioned on the root age `R` is at
`R`**, below it the heights positive and increasing. -/
theorem ae_bdRootPrior [Nonempty ι] (hR : 0 < R) :
    ∀ᵐ t ∂bdRootPrior b d ρ R, t ∈ ⋃ r : RankedTrees ι, rankedEvent r.1 (topAt R ∩ posIncr _) :=
  ae_rootIidPrior (measurable_bdDepth b d ρ R) hR fun _ hx => bdDepth_of_ge hx

/-- Its ranked tree is uniform. -/
theorem bdRootPrior_ranked [Nonempty ι] (hρb : 0 < ρ * b) (hR : 0 < R) (r : RankedTrees ι) :
    bdRootPrior b d ρ R {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r.1}
      = ((Fintype.card (RankedTrees ι) : ℕ) : ℝ≥0∞)⁻¹ :=
  haveI := isProbabilityMeasure_withDensity_bdDepth (d := d) hρb hR
  rootIidPrior_ranked (measurable_bdDepth b d ρ R) (fun _ hx => bdDepth_of_nonpos hx) hR
    (fun _ hx => bdDepth_of_ge hx) r

/-! ### Kernels in the parameters -/

section Kernel

variable {Φ : Type*} [MeasurableSpace Φ] [Nonempty ι]

theorem measurable_rootIidPrior_apply {g : Φ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    {R : Φ → ℝ} (hR : Measurable R) {S : Set (TimeTree ι)} (hS : MeasurableSet S) :
    Measurable fun p => rootIidPrior (g p) (R p) S := by
  simp_rw [rootIidPrior_apply hS]
  refine Finset.measurable_sum _ fun r _ => ?_
  have hset : MeasurableSet {q : Φ × (Fin (Fintype.card ι - 2) → ℝ) |
      treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights (R q.1) q.2) ∈ S} :=
    ((measurable_treeOfRootHeights r.1).comp ((hR.comp measurable_fst).prodMk measurable_snd)) hS
  have hdens : Measurable fun q : Φ × (Fin (Fintype.card ι - 2) → ℝ) => rootDens (g q.1) q.2 := by
    have h1 : Measurable fun q : Φ × (Fin (Fintype.card ι - 2) → ℝ) =>
        rootConst ι * ∏ j, g q.1 (q.2 j) :=
      measurable_const.mul (Finset.measurable_prod _ fun j _ =>
        hg.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
    exact h1.indicator ((measurableSet_posIncr (Fintype.card ι - 2)).preimage measurable_snd)
  exact (hdens.indicator hset).lintegral_prod_right'

/-- The prior `rootIidPrior (g p) (R p)` as a kernel in the parameter `p`. -/
noncomputable def rootIidKernel (g : Φ → ℝ → ℝ≥0∞) (hg : Measurable (Function.uncurry g))
    (R : Φ → ℝ) (hR : Measurable R) : Kernel Φ (TimeTree ι) where
  toFun p := rootIidPrior (g p) (R p)
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hS =>
    measurable_rootIidPrior_apply hg hR hS

theorem rootIidKernel_apply (g : Φ → ℝ → ℝ≥0∞) (hg : Measurable (Function.uncurry g))
    (R : Φ → ℝ) (hR : Measurable R) (p : Φ) :
    rootIidKernel (ι := ι) g hg R hR p = rootIidPrior (g p) (R p) := rfl

variable {b d ρ R : Φ → ℝ}

theorem measurable_bdDepth_root (hb : Measurable b) (hd : Measurable d) (hρ : Measurable ρ)
    (hR : Measurable R) :
    Measurable (Function.uncurry fun p => bdDepth (b p) (d p) (ρ p) (R p)) :=
  measurable_bdDepth_param.comp (((hb.comp measurable_fst).prodMk ((hd.comp measurable_fst).prodMk
    ((hρ.comp measurable_fst).prodMk (hR.comp measurable_fst)))).prodMk measurable_snd)

/-- **The birth-death prior conditioned on the root age, as a kernel in its parameters.** -/
noncomputable def bdRootKernel (hb : Measurable b) (hd : Measurable d) (hρ : Measurable ρ)
    (hR : Measurable R) : Kernel Φ (TimeTree ι) :=
  rootIidKernel _ (measurable_bdDepth_root hb hd hρ hR) R hR

theorem bdRootKernel_apply (hb : Measurable b) (hd : Measurable d) (hρ : Measurable ρ)
    (hR : Measurable R) (p : Φ) :
    bdRootKernel (ι := ι) hb hd hρ hR p = bdRootPrior (b p) (d p) (ρ p) (R p) := rfl

theorem isMarkovKernel_bdRootKernel (hb : Measurable b) (hd : Measurable d) (hρ : Measurable ρ)
    (hR : Measurable R) (hρb : ∀ p, 0 < ρ p * b p) (hR0 : ∀ p, 0 < R p) :
    IsMarkovKernel (bdRootKernel (ι := ι) hb hd hρ hR) :=
  ⟨fun p => isProbabilityMeasure_bdRootPrior (hρb p) (hR0 p)⟩

end Kernel

/-! ### Splitting the heights at the root -/

/-- **Lebesgue measure on `k = m + 1` heights is Lebesgue measure on the root times Lebesgue
measure on the `m` heights below it.** -/
theorem lintegral_split_top {k m : ℕ} (hk : k = m + 1) {F : (Fin k → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ R, ∫⁻ y : Fin m → ℝ, F (fun j => if h : (j : ℕ) < m then y ⟨j, h⟩ else R) := by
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
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ))
    (Fin.last m)).symm
  have h1 := lintegral_prod (μ := (volume : Measure ℝ))
    (ν := Measure.pi fun _ : Fin m => (volume : Measure ℝ)) _ (hF.comp e.symm.measurable).aemeasurable
  have h2 := hmp.lintegral_comp_emb e.symm.measurableEmbedding F
  simp only [Function.comp_apply] at h1
  rw [volume_pi]
  exact (h2.symm.trans h1).trans rfl

/-- A product over `k = m + 1` indices is the product over the first `m` times the last factor. -/
theorem prod_split_top {k m : ℕ} (hk : k = m + 1) (a : Fin k → ℝ≥0∞) :
    ∏ j, a j = (∏ j : Fin m, a ⟨j, by omega⟩) * a ⟨m, by omega⟩ := by
  subst hk
  rw [Fin.prod_univ_castSucc]
  rfl

/-- The height of the top rank, the root; `0` when there is no interior vertex. -/
def topHeight (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ :=
  if h : Fintype.card ι - 2 < Fintype.card ι - 1 then x ⟨Fintype.card ι - 2, h⟩ else 0

/-- The heights below the top rank. -/
def lowerHeights (x : Fin (Fintype.card ι - 1) → ℝ) : Fin (Fintype.card ι - 2) → ℝ :=
  fun j => x ⟨j, by omega⟩

theorem measurable_topHeight : Measurable (topHeight (ι := ι)) := by
  unfold topHeight
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

theorem measurable_lowerHeights : Measurable (lowerHeights (ι := ι)) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem topHeight_rootHeights (hn : 2 ≤ Fintype.card ι) (R : ℝ) (y : Fin (Fintype.card ι - 2) → ℝ) :
    topHeight (rootHeights R y) = R := by
  have h : Fintype.card ι - 2 < Fintype.card ι - 1 := by omega
  simp [topHeight, h, rootHeights]

theorem lowerHeights_rootHeights (R : ℝ) (y : Fin (Fintype.card ι - 2) → ℝ) :
    lowerHeights (rootHeights R y) = y := by
  funext j
  simp [lowerHeights, rootHeights, j.isLt]

/-- **Heights with `R` on top are positive and increasing exactly when `R` is positive and the
heights below it are positive, increasing and below `R`.** -/
theorem rootHeights_mem_posIncr_iff (hn : 2 ≤ Fintype.card ι) {R : ℝ}
    {y : Fin (Fintype.card ι - 2) → ℝ} :
    rootHeights R y ∈ posIncr (Fintype.card ι - 1) ↔ 0 < R ∧ y ∈ posIncr _ ∧ ∀ j, y j < R := by
  refine ⟨fun hx => ?_, fun h => rootHeights_mem_posIncr h.1 h.2.1 h.2.2⟩
  have ht : Fintype.card ι - 2 < Fintype.card ι - 1 := by omega
  have hR : rootHeights R y ⟨Fintype.card ι - 2, ht⟩ = R := by simp [rootHeights]
  have hy : ∀ j : Fin (Fintype.card ι - 2), rootHeights R y ⟨j, by omega⟩ = y j := fun j => by
    simp [rootHeights, j.isLt]
  refine ⟨hR ▸ hx.2 _, ⟨fun i j hij => ?_, fun j => hy j ▸ hx.2 _⟩, fun j => ?_⟩
  · rw [← hy i, ← hy j]
    exact hx.1 (show (⟨i, _⟩ : Fin (Fintype.card ι - 1)) < ⟨j, _⟩ from hij)
  · have e2 := hx.1 (show (⟨j, by omega⟩ : Fin (Fintype.card ι - 1)) < ⟨Fintype.card ι - 2, ht⟩ from
      (show (j : ℕ) < Fintype.card ι - 2 from j.isLt))
    rwa [hy j, hR] at e2

/-! ### A random root age -/

/-- The density on tree space of a root age with density `h` and, given the root age `R`, the
other node heights independent with density `g R`: `(n - 2)! / R · h R · ∏_j g R (y j)` at
positive increasing heights with `R` on top and `y` below. -/
noncomputable def rootJointDens (h : ℝ → ℝ≥0∞) (g : ℝ → ℝ → ℝ≥0∞) : TimeTree ι → ℝ≥0∞ :=
  rankTreeDens fun _ => (posIncr (Fintype.card ι - 1)).indicator fun x =>
    rootConst ι * h (topHeight x) * ∏ j, g (topHeight x) (lowerHeights x j)

section Joint

variable [Nonempty ι] {h : ℝ → ℝ≥0∞} {g : ℝ → ℝ → ℝ≥0∞}

theorem measurable_rootJointG (hh : Measurable h) (hg : Measurable (Function.uncurry g)) :
    Measurable ((posIncr (Fintype.card ι - 1)).indicator fun x =>
      rootConst ι * h (topHeight x) * ∏ j, g (topHeight x) (lowerHeights x j)) :=
  ((measurable_const.mul (hh.comp measurable_topHeight)).mul (Finset.measurable_prod _ fun j _ =>
    hg.comp (measurable_topHeight.prodMk ((measurable_pi_apply j).comp measurable_lowerHeights))))
    |>.indicator (measurableSet_posIncr _)

/-- **The joint law of a root age with density `h` and the tree conditioned on it**: drawing the
root age `R` with density `h`, then the tree from `rootIidPrior (g R) R`, gives the tree the
density `rootJointDens h g` on `refMeasure 0`. This is the density of a model with a prior on
PhyloSpec's `rootAge`. -/
theorem bind_rootIidKernel (hn : 2 ≤ Fintype.card ι) (hh : Measurable h)
    (hg : Measurable (Function.uncurry g)) (hh0 : ∀ R ≤ 0, h R = 0)
    (hgR : ∀ R x, R ≤ x → g R x = 0) :
    (volume.withDensity h).bind (rootIidKernel g hg id measurable_id)
      = (refMeasure fun _ : ι => (0 : ℝ)).withDensity (rootJointDens h g) := by
  classical
  ext S hS
  set κ := rootIidKernel (ι := ι) g hg id measurable_id
  set G := fun _ : RankedTree ι => (posIncr (Fintype.card ι - 1)).indicator fun x =>
    rootConst ι * h (topHeight x) * ∏ j, g (topHeight x) (lowerHeights x j)
  have hG : ∀ r, Measurable (G r) := fun _ => measurable_rootJointG hh hg
  have hgR' : ∀ R, Measurable (g R) := fun R => hg.comp (measurable_const.prodMk measurable_id)
  -- the joint integrand, ranked tree by ranked tree
  set J := fun (r : RankedTrees ι) (q : ℝ × (Fin (Fintype.card ι - 2) → ℝ)) =>
    {x | treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 x ∈ S}.indicator (G r.1) (rootHeights q.1 q.2)
  have hJ : ∀ r, Measurable (J r) := fun r =>
    ((hG r.1).indicator (measurable_treeOfHeights _ r.1 hS)).comp measurable_rootHeights
  have point : ∀ (r : RankedTrees ι) (R : ℝ) (y : Fin (Fintype.card ι - 2) → ℝ),
      h R * {y | treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights R y) ∈ S}.indicator
        (rootDens (g R)) y = J r (R, y) := by
    intro r R y
    simp only [J, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with hS'
    · by_cases hx : rootHeights R y ∈ posIncr (Fintype.card ι - 1)
      · obtain ⟨hR, hP, hyR⟩ := (rootHeights_mem_posIncr_iff hn).1 hx
        simp only [G, Set.indicator_of_mem hx, rootDens, Set.indicator_of_mem hP,
          topHeight_rootHeights hn, lowerHeights_rootHeights]
        ring
      · simp only [G, Set.indicator_of_notMem hx]
        by_cases hR : 0 < R
        · by_cases hP : y ∈ posIncr _
          · have : ∃ j, R ≤ y j := by
              by_contra hc; push Not at hc
              exact hx (rootHeights_mem_posIncr hR hP hc)
            obtain ⟨j, hj⟩ := this
            rw [rootDens, Set.indicator_of_mem hP,
              Finset.prod_eq_zero (Finset.mem_univ j) (hgR R _ hj), mul_zero, mul_zero]
          · rw [rootDens, Set.indicator_of_notMem hP, mul_zero]
        · rw [hh0 R (not_lt.1 hR), zero_mul]
    · rw [mul_zero]
  -- the left side
  rw [Measure.bind_apply hS κ.measurable.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hh (κ.measurable_coe hS)]
  have hL : ∀ R, (h * fun a => κ a S) R
      = ∑ r : RankedTrees ι, ∫⁻ y, J r (R, y) := by
    intro R
    simp only [Pi.mul_apply, κ, rootIidKernel_apply, id, rootIidPrior_apply hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hm : Measurable fun y => {y | treeOfHeights (fun _ : ι => (0 : ℝ)) r.1
        (rootHeights R y) ∈ S}.indicator (rootDens (g R)) y :=
      (measurable_rootDens (hgR' R)).indicator (measurable_treeOfRootHeights' r.1 R hS)
    rw [← lintegral_const_mul _ hm]
    exact lintegral_congr fun y => point r R y
  simp_rw [hL]
  rw [lintegral_finsetSum _ fun r _ => (hJ r).lintegral_prod_right']
  -- the right side
  rw [rootJointDens, withDensity_rankTreeDens_apply hG _ hS]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← lintegral_indicator ((measurableSet_validHeights _ r.1).inter
    (measurable_treeOfHeights _ r.1 hS))]
  have e : ∀ x, (validHeights (fun _ : ι => (0 : ℝ)) r.1 ∩
      treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 ⁻¹' S).indicator (G r.1) x
      = {x | treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 x ∈ S}.indicator (G r.1) x := by
    intro x
    by_cases hx : x ∈ posIncr (Fintype.card ι - 1)
    · have hv := posIncr_subset_validHeights r hx
      simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hv,
        true_and]
    · have : G r.1 x = 0 := Set.indicator_of_notMem hx _
      simp only [Set.indicator_apply, this, ite_self]
  simp_rw [e]
  exact (lintegral_split_top (by omega)
    ((hG r.1).indicator (measurable_treeOfHeights _ r.1 hS))).symm

end Joint

/-! ### The birth-death prior given its root height -/

/-- `1 - 1 / F t`, the probability that a node depth is below `t`, up to the normalisation. -/
noncomputable def bdC (b d ρ t : ℝ) : ℝ := 1 - 1 / bdF b d ρ t

theorem bdC_pos (hρb : 0 < ρ * b) {t : ℝ} (ht : 0 < t) : 0 < bdC b d ρ t := by
  have h1 := one_lt_bdF (d := d) hρb ht
  unfold bdC
  have : 1 / bdF b d ρ t < 1 := by rw [div_lt_one (by linarith)]; exact h1
  linarith

/-- The density of the root height of the birth-death prior with origin `T` and `n` tips:
`(n - 1) Φ(R)^(n - 2) f(R)`, with `f = bdDepth b d ρ T` the node depth density and
`Φ(R) = (1 - 1/F R) / (1 - 1/F T)` its distribution function, the law of the largest of `n - 1`
independent node depths. -/
noncomputable def bdRootLaw (ι : Type*) [Fintype ι] (b d ρ T : ℝ) (R : ℝ) : ℝ≥0∞ :=
  ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (bdC b d ρ R / bdC b d ρ T) ^ (Fintype.card ι - 2)
    * bdDepth b d ρ T R

theorem measurable_bdRootLaw (b d ρ T : ℝ) : Measurable (bdRootLaw ι b d ρ T) := by
  have hC : Measurable fun R => bdC b d ρ R :=
    measurable_const.sub (measurable_const.div (continuous_bdF b d ρ).measurable)
  exact (measurable_const.mul ((ENNReal.measurable_ofReal.comp (hC.div_const _)).pow_const _)).mul
    (measurable_bdDepth b d ρ T)

theorem bdDepth_eq_of_mem {T x : ℝ} (hx : x ∈ Ioo 0 T) :
    bdDepth b d ρ T x = ENNReal.ofReal (bdF' b d ρ x / bdF b d ρ x ^ 2 / bdC b d ρ T) := by
  rw [bdDepth, indicator_of_mem hx]; rfl

/-- **The birth-death prior with origin `T` is its root height, with density `bdRootLaw`, followed
by the birth-death prior conditioned on that root age.** Conditioned on its root height `R`, the
origin-conditioned prior `bdPrior b d ρ T` is `bdRootPrior b d ρ R`. -/
theorem bdPrior_eq_bind [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (hρb : 0 < ρ * b) {T : ℝ}
    (hT : 0 < T) :
    bdPrior (ι := ι) b d ρ T = (volume.withDensity (bdRootLaw ι b d ρ T)).bind
      (bdRootKernel (Φ := ℝ) (b := fun _ => b) (d := fun _ => d) (ρ := fun _ => ρ) (R := id)
        measurable_const measurable_const measurable_const measurable_id) := by
  rw [bdRootKernel, bind_rootIidKernel (g := fun p => bdDepth b d ρ (id p)) hn
    (measurable_bdRootLaw b d ρ T) _
    (fun R hR => by rw [bdRootLaw, bdDepth_of_nonpos hR, mul_zero])
    (fun R x hx => bdDepth_of_ge hx)]
  rw [bdPrior, iidPrior]
  congr 1
  unfold iidDens rootJointDens
  congr 1
  funext r
  refine Set.indicator_congr fun x hx => ?_
  set m := Fintype.card ι - 2
  have hk : Fintype.card ι - 1 = m + 1 := by omega
  have ht : m < Fintype.card ι - 1 := by omega
  set R := topHeight x
  have hRx : R = x ⟨m, ht⟩ := by simp [R, topHeight, ht, m]
  have hlow : ∀ j : Fin m, lowerHeights x j = x ⟨j, by omega⟩ := fun j => rfl
  have hR0 : 0 < R := hRx ▸ hx.2 _
  have hlR : ∀ j : Fin m, x ⟨j, by omega⟩ < R := fun j => hRx ▸
    hx.1 (show (⟨j, _⟩ : Fin (Fintype.card ι - 1)) < ⟨m, ht⟩ from (show (j : ℕ) < m from j.isLt))
  have hl0 : ∀ j : Fin m, 0 < x ⟨j, by omega⟩ := fun j => hx.2 _
  rw [prod_split_top hk, ← hRx]
  simp only [hlow, bdRootLaw]
  have hf : (Fintype.card ι - 1)! = (Fintype.card ι - 1) * m ! := by
    rw [hk, Nat.factorial_succ]
  rw [iidConst, rootConst, hf, Nat.cast_mul]
  by_cases hRT : T ≤ R
  · rw [bdDepth_of_ge hRT]; simp
  push Not at hRT
  have hcR := bdC_pos (d := d) hρb hR0
  have hcT := bdC_pos (d := d) hρb hT
  simp only [id]
  rw [Finset.prod_congr rfl fun j _ => bdDepth_eq_of_mem (T := T) ⟨hl0 j, (hlR j).trans hRT⟩,
    Finset.prod_congr rfl fun j _ => bdDepth_eq_of_mem (T := R) ⟨hl0 j, hlR j⟩]
  have hpow : ENNReal.ofReal (bdC b d ρ R / bdC b d ρ T) ^ m
      * ∏ j : Fin m, ENNReal.ofReal (bdF' b d ρ (x ⟨j, by omega⟩) / bdF b d ρ (x ⟨j, by omega⟩) ^ 2
          / bdC b d ρ R)
      = ∏ j : Fin m, ENNReal.ofReal (bdF' b d ρ (x ⟨j, by omega⟩) / bdF b d ρ (x ⟨j, by omega⟩) ^ 2
          / bdC b d ρ T) := by
    rw [show ENNReal.ofReal (bdC b d ρ R / bdC b d ρ T) ^ m
        = ∏ _j : Fin m, ENNReal.ofReal (bdC b d ρ R / bdC b d ρ T) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← ENNReal.ofReal_mul (div_nonneg hcR.le hcT.le)]
    congr 1
    field_simp
  rw [← hpow, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ring

end PhyloLean
