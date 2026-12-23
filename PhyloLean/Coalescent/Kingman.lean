import PhyloLean.Cites
import Mathlib.Probability.Independence.Basic
import PhyloLean.Coalescent.PopulationCompletion

/-!
# Kingman's Theorem 1: the ranked tree and the waiting times are independent

Kingman (1982), Theorem 1: in the `n`-coalescent the jump chain and the death process are
independent. For the coalescent with constant size `θ` and every tip sampled at the same time,
built here from independent exponential clocks on the pairs (`treePrior`), this says:

* the ranked tree (the order of the merges) is uniform on the ranked trees on the tips;
* the waiting times between coalescences are independent, the wait with `n - j` lineages present
  exponential with rate `C(n - j, 2) / θ` (`coalWaitsOf θ`);
* the two are independent: **the law of (ranked tree, waiting times) is the product of the uniform
  law on ranked trees and the law of independent exponential waiting times**
  (`treePrior_map_ranked_waits`), and they are independent random variables
  (`indepFun_ranked_waits`).

The waiting times of a tree are the differences of its heights in order of rank (`treeWaits`),
from the starting time `τ = max t₀ s₀`. The proof reads them off the heights: on each ranked tree
the heights have the density `contDens θ`, the same for every ranked tree
(`treePrior_ranked_rankHeights_contemporaneous`), which is the law of the partial sums of the
waiting times divided by the number of ranked trees (`prod_coalRate_mul_setLIntegral_contDensOf`,
`card_rankedTrees_eq_prod_coalRate`).

Other formalisations define the `n`-coalescent as this product (for example `nCoalescentLaw` in
lean4phylo, the product of a jump-chain law and the law of the sojourn times), so that Theorem 1
holds by construction; here it is a theorem about the process built from the pairwise clocks, and
that definition follows from this one.

Not in scope: tips with different sampling times, or a varying population size, where the rates
change at sampling times and the product structure fails as stated.

| Object | Meaning |
|---|---|
| `waitsOf k τ x` | the differences `x 0 - τ, x 1 - x 0, ...` of the heights `x` from `τ`; inverse to `incrHeights` |
| `treeWaits τ t` | the waiting times between the coalescences of `t`, from `τ` |
| `rankedOf t` | the ranked tree of `t`, `none` if it has no ranked tree on all the tips |
| `rankedUniform` | the uniform law on the ranked trees on all the tips |

| Theorem | Statement |
|---|---|
| `waitsOf_incrHeights` | the differences of the partial sums are the increments |
| `treePrior_ranked_waits` | **the probability of a ranked tree `r` with waiting times in `A` is `P(A) / #(ranked trees)`** |
| `treePrior_map_ranked_waits` | **Kingman's Theorem 1: the law of (ranked tree, waiting times) is `rankedUniform ⊗ coalWaitsOf θ`** |
| `treePrior_map_rankedOf`, `treePrior_map_treeWaits` | the marginals: the ranked tree is uniform; the waiting times are independent exponentials |
| `indepFun_ranked_waits` | **the ranked tree and the waiting times are independent** |
-/

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

/-! ### Waiting times from heights -/

/-- The waiting times between the heights `x`, from `τ`: `x 0 - τ, x 1 - x 0, ...`. -/
def waitsOf : (k : ℕ) → ℝ → (Fin k → ℝ) → Fin k → ℝ
  | 0, _, _ => Fin.elim0
  | k + 1, τ, x => Fin.cons (x 0 - τ) (waitsOf k (x 0) fun i => x i.succ)

/-- The waiting times between the partial sums of `e` are `e`. -/
theorem waitsOf_incrHeights : ∀ (k : ℕ) (τ : ℝ) (e : Fin k → ℝ),
    waitsOf k τ (incrHeights k τ e) = e
  | 0, _, e => funext fun i => i.elim0
  | k + 1, τ, e => by
    have h : (fun i : Fin k => incrHeights (k + 1) τ e i.succ)
        = incrHeights k (τ + e 0) fun i => e i.succ := by
      funext i; simp [incrHeights]
    have h0 : incrHeights (k + 1) τ e 0 = τ + e 0 := by simp [incrHeights]
    rw [waitsOf, h, h0, waitsOf_incrHeights k, add_sub_cancel_left]
    exact Fin.cons_self_tail e

theorem measurable_waitsOf : ∀ k : ℕ,
    Measurable fun p : ℝ × (Fin k → ℝ) => waitsOf k p.1 p.2
  | 0 => measurable_pi_iff.2 fun i => i.elim0
  | k + 1 => by
    have h0 : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) => p.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    have ht : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) => fun i : Fin k => p.2 i.succ :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd
    have hr := (measurable_waitsOf k).comp (h0.prodMk ht)
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [waitsOf, Fin.cons_zero]
      exact h0.sub measurable_fst
    · simp only [waitsOf, Fin.cons_succ]
      exact (measurable_pi_apply j).comp hr

theorem measurable_waitsOf_apply (k : ℕ) (τ : ℝ) : Measurable (waitsOf k τ) :=
  (measurable_waitsOf k).comp (measurable_const.prodMk measurable_id)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The waiting times between the coalescences of `t`, from `τ`: the differences of its heights in
order of rank. -/
noncomputable def treeWaits (τ : ℝ) (t : TimeTree ι) : Fin (Fintype.card ι - 1) → ℝ :=
  waitsOf (Fintype.card ι - 1) τ (rankHeights t.toGen (Fintype.card ι - 1))

theorem measurable_treeWaits (τ : ℝ) : Measurable (treeWaits (ι := ι) τ) :=
  (measurable_waitsOf_apply _ τ).comp ((measurable_rankHeights _).comp TimeTree.measurable_toGen)

/-- The ranked tree of `t`, `none` if it is not a tree on all the tips with distinct heights. -/
noncomputable def rankedOf (t : TimeTree ι) : Option (RankedTree ι) := rankedOfGen t.toGen

theorem measurable_rankedOf : Measurable (rankedOf (ι := ι)) :=
  measurable_rankedOfGen.comp TimeTree.measurable_toGen

/-! ### The law of a ranked tree and the waiting times -/

theorem card_rankedTrees_ne_zero [Nonempty ι] : (Fintype.card (RankedTrees ι) : ℝ≥0∞) ≠ 0 := by
  rw [card_rankedTrees_eq_prod_coalRate]
  exact Finset.prod_ne_zero_iff.2 fun j _ => (ENNReal.ofReal_pos.2 (coalRate_pos _ j)).ne'

/-- **A ranked tree and the waiting times**: with constant size `θ` and every tip sampled at `s₀`,
the probability that the ranked tree is `r` and the waiting times are in `A` is the probability
of `A` under independent exponential waiting times, divided by the number of ranked trees. -/
theorem treePrior_ranked_waits [Nonempty ι] {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ}
    (hΛ : IsConstRate Λ θ) (s : ι → ℝ) (t₀ s₀ : ℝ) (hs : ∀ i, s i = s₀) (r : RankedTree ι)
    (hr : r.tips = Finset.univ) {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    treePrior Λ s t₀
        {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
          treeWaits (max t₀ s₀) t ∈ A}
      = (Fintype.card (RankedTrees ι) : ℝ≥0∞)⁻¹ * coalWaitsOf θ (Fintype.card ι - 1) A := by
  set τ := max t₀ s₀
  have hB : MeasurableSet (waitsOf (Fintype.card ι - 1) τ ⁻¹' A) :=
    measurable_waitsOf_apply (Fintype.card ι - 1) τ hA
  have hpre : incrHeights (Fintype.card ι - 1) τ ⁻¹' (waitsOf (Fintype.card ι - 1) τ ⁻¹' A)
      = A := by
    ext e; simp only [Set.mem_preimage, waitsOf_incrHeights]
  have hP0 : (∏ j, ENNReal.ofReal (coalRate (Fintype.card ι - 1) j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => (ENNReal.ofReal_pos.2 (coalRate_pos _ j)).ne'
  have hPtop : (∏ j, ENNReal.ofReal (coalRate (Fintype.card ι - 1) j)) ≠ ∞ :=
    ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have h := prod_coalRate_mul_setLIntegral_contDensOf hθ (Fintype.card ι - 1) τ hB
  rw [hpre] at h
  rw [show {t : TimeTree ι | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
      treeWaits τ t ∈ A} = {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧
        t.toRanked hd = r ∧ rankHeights t.toGen (Fintype.card ι - 1)
          ∈ waitsOf (Fintype.card ι - 1) τ ⁻¹' A} from rfl,
    treePrior_ranked_rankHeights_contemporaneous hθ hΛ s t₀ s₀ hs r hr hB,
    card_rankedTrees_eq_prod_coalRate, ← h, ← mul_assoc, ENNReal.inv_mul_cancel hP0 hPtop, one_mul]

/-- The uniform law on the ranked trees on all the tips. -/
noncomputable def rankedUniform : Measure (Option (RankedTree ι)) :=
  ∑ r : RankedTrees ι, (Fintype.card (RankedTrees ι) : ℝ≥0∞)⁻¹ • Measure.dirac (some r.1)

open Classical in
theorem rankedUniform_apply (S : Set (Option (RankedTree ι))) :
    rankedUniform S = ∑ _r ∈ Finset.univ.filter (fun r : RankedTrees ι => some r.1 ∈ S),
      (Fintype.card (RankedTrees ι) : ℝ≥0∞)⁻¹ := by
  rw [rankedUniform, Measure.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSpace.measurableSet_top,
    Set.indicator_apply, smul_eq_mul]
  split_ifs <;> simp

instance [Nonempty ι] : IsProbabilityMeasure (rankedUniform (ι := ι)) := by
  constructor
  rw [rankedUniform, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel card_rankedTrees_ne_zero (ENNReal.natCast_ne_top _)

open Classical in
/-- **Kingman's Theorem 1**: for the coalescent with constant size `θ` and every tip sampled at
`s₀`, the law of the ranked tree and the waiting times between coalescences is the product of the
uniform law on ranked trees and the law of independent exponential waiting times with the rates
`C(n - j, 2) / θ`. -/
theorem treePrior_map_ranked_waits [Nonempty ι] {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ}
    (hΛ : IsConstRate Λ θ) (s : ι → ℝ) (t₀ s₀ : ℝ) (hs : ∀ i, s i = s₀) :
    (treePrior Λ s t₀).map (fun t => (rankedOf t, treeWaits (max t₀ s₀) t))
      = rankedUniform.prod (coalWaitsOf θ (Fintype.card ι - 1)) := by
  have := isProbabilityMeasure_coalWaitsOf hθ (Fintype.card ι - 1)
  set τ := max t₀ s₀
  have hΦ : Measurable fun t : TimeTree ι => (rankedOf t, treeWaits τ t) :=
    measurable_rankedOf.prodMk (measurable_treeWaits τ)
  set E : RankedTrees ι → Set (Fin (Fintype.card ι - 1) → ℝ) → Set (TimeTree ι) := fun r A =>
    {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r.1 ∧
      treeWaits τ t ∈ A}
  refine (Measure.prod_eq fun S A _ hA => ?_).symm
  rw [Measure.map_apply hΦ (MeasurableSpace.measurableSet_top.prod hA)]
  set F := Finset.univ.filter fun r : RankedTrees ι => some r.1 ∈ S
  have hEm : ∀ r, MeasurableSet (E r A) := by
    intro r
    have e : E r A = {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r.1}
        ∩ treeWaits τ ⁻¹' A := by
      ext t
      exact ⟨fun ⟨hd, h1, h2, h3⟩ => ⟨⟨hd, h1, h2⟩, h3⟩, fun ⟨⟨hd, h1, h2⟩, h3⟩ =>
        ⟨hd, h1, h2, h3⟩⟩
    rw [e]
    exact (measurableSet_setOf_toRanked_eq r.1).inter (measurable_treeWaits τ hA)
  have hdisj : Set.PairwiseDisjoint (↑F) fun r => E r A := by
    intro r _ r' _ hne
    exact Set.disjoint_left.2 fun t ⟨hd, _, h2, _⟩ ⟨hd', _, h2', _⟩ =>
      hne (Subtype.ext (h2.symm.trans h2'))
  have hae : (fun t : TimeTree ι => (rankedOf t, treeWaits τ t)) ⁻¹' (S ×ˢ A)
      =ᵐ[treePrior Λ s t₀] ⋃ r ∈ F, E r A := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_treePrior (Λ := Λ) s t₀] with t ht
    have hro : rankedOf t = some (t.toRanked ht.2) := rankedOfGen_eq t ht.1 rfl ht.2
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_iUnion, hro, F, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨hS, hA'⟩
      exact ⟨⟨t.toRanked ht.2, by rw [TimeTree.tips_toRanked, ht.1]⟩, hS, ht.2, ht.1, rfl, hA'⟩
    · rintro ⟨r, hS, hd, -, h2, hA'⟩
      have : t.toRanked ht.2 = r.1 := h2
      exact ⟨this ▸ hS, hA'⟩
  rw [measure_congr hae, measure_biUnion_finset hdisj fun r _ => hEm r, rankedUniform_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ =>
    treePrior_ranked_waits hθ hΛ s t₀ s₀ hs r.1 r.2 hA

/-- **The ranked tree is uniform.** -/
theorem treePrior_map_rankedOf [Nonempty ι] {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ}
    (hΛ : IsConstRate Λ θ) (s : ι → ℝ) (t₀ s₀ : ℝ) (hs : ∀ i, s i = s₀) :
    (treePrior Λ s t₀).map rankedOf = rankedUniform := by
  have := isProbabilityMeasure_coalWaitsOf hθ (Fintype.card ι - 1)
  have hΦ : Measurable fun t : TimeTree ι => (rankedOf t, treeWaits (max t₀ s₀) t) :=
    measurable_rankedOf.prodMk (measurable_treeWaits _)
  rw [show (rankedOf : TimeTree ι → _) = Prod.fst ∘ fun t => (rankedOf t, treeWaits (max t₀ s₀) t)
    from rfl, ← Measure.map_map measurable_fst hΦ, treePrior_map_ranked_waits hθ hΛ s t₀ s₀ hs,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- **The waiting times are independent and exponential**, with the rates `C(n - j, 2) / θ`. -/
theorem treePrior_map_treeWaits [Nonempty ι] {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ}
    (hΛ : IsConstRate Λ θ) (s : ι → ℝ) (t₀ s₀ : ℝ) (hs : ∀ i, s i = s₀) :
    (treePrior Λ s t₀).map (treeWaits (max t₀ s₀)) = coalWaitsOf θ (Fintype.card ι - 1) := by
  have := isProbabilityMeasure_coalWaitsOf hθ (Fintype.card ι - 1)
  have hΦ : Measurable fun t : TimeTree ι => (rankedOf t, treeWaits (max t₀ s₀) t) :=
    measurable_rankedOf.prodMk (measurable_treeWaits _)
  rw [show (treeWaits (max t₀ s₀) : TimeTree ι → _)
      = Prod.snd ∘ fun t => (rankedOf t, treeWaits (max t₀ s₀) t) from rfl,
    ← Measure.map_map measurable_snd hΦ, treePrior_map_ranked_waits hθ hΛ s t₀ s₀ hs,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- **The ranked tree and the waiting times are independent.** -/
@[cites kingman1982a
  "the ranked tree and the waiting times are independent, the ranked tree uniform and the waits \
  independent exponentials"
  "Sources: Kingman 1982a, Theorem 1 (p. 237). for a constant size and every tip sampled at one \
  time; Kingman states it for the jump chain and the death process of the `n`-coalescent, here \
  it is a theorem about the process built from independent clocks on the pairs"
  with PhyloLean.treePrior_map_ranked_waits]
theorem indepFun_ranked_waits [Nonempty ι] {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ}
    (hΛ : IsConstRate Λ θ) (s : ι → ℝ) (t₀ s₀ : ℝ) (hs : ∀ i, s i = s₀) :
    IndepFun rankedOf (treeWaits (max t₀ s₀)) (treePrior Λ s t₀) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_rankedOf.aemeasurable
    (measurable_treeWaits _).aemeasurable, treePrior_map_ranked_waits hθ hΛ s t₀ s₀ hs,
    treePrior_map_rankedOf hθ hΛ s t₀ s₀ hs, treePrior_map_treeWaits hθ hΛ s t₀ s₀ hs]

end PhyloLean
