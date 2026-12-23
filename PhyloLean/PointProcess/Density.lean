import PhyloLean.Cites
import PhyloLean.PointProcess.Ranked
import PhyloLean.Coalescent.RankHeights

/-!
# The density of a coalescent point process

When the node depths are independent with density `f`, the heights of the interior vertices of
the tree, in order of rank, have density `∏_j f (x j)` on each ranked tree `permRanked σ`, over the
increasing vectors `x`. The node depths enter independently: the density is the same for every
ranked tree, and it does not depend on the intervals between the heights, in contrast with the
coalescent (`contDens`).

| Theorem | Statement |
|---|---|
| `lintegral_pi_prod` | the integral of `∏_i f i (x i)` against a product measure is the product of the integrals |
| `pi_withDensity` | independent draws with density `f` have the joint density `∏_i f (x i)` |
| `rankHeights_cppGen` | for depths in the order `σ`, the vertex of rank `j` is at the depth `H (σ⁻¹ j)` |
| `cppLaw_ranked_rankHeights`, `cppTree_ranked_rankHeights` | **the probability of the ranked tree `permRanked σ` with heights in order of rank in `A` is the integral of `∏_j f (x j)` over the increasing vectors of `A`** |
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

namespace PointProcess

/-! ### Products of densities -/

/-- **The integral of a product of functions of the coordinates against a product measure is the
product of the integrals.** -/
theorem lintegral_pi_prod : ∀ (n : ℕ) (ν : Fin n → Measure ℝ) [∀ i, SigmaFinite (ν i)]
    (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi ν = ∏ i, ∫⁻ y, f i y ∂ν i
  | 0, ν, _, f, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    rw [Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty]
  | n + 1, ν, _, f, hf => by
    have hG : Measurable fun p : ℝ × (Fin n → ℝ) =>
        f 0 p.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j) :=
      ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod _ fun j _ => (hf _).comp ((measurable_pi_apply j).comp
          measurable_snd))
    have e1 : ∀ x : Fin (n + 1) → ℝ, ∏ i, f i (x i)
        = (fun p : ℝ × (Fin n → ℝ) => f 0 p.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 x) := fun x =>
      Fin.prod_univ_succAbove (fun i => f i (x i)) 0
    have hg : Measurable fun y : Fin n → ℝ => ∏ j, f (Fin.succAbove 0 j) (y j) :=
      Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
    simp_rw [e1]
    rw [(measurePreserving_piFinSuccAbove ν 0).lintegral_comp hG,
      lintegral_prod_mul (f := f 0) (g := fun y : Fin n → ℝ => ∏ j, f (Fin.succAbove 0 j) (y j))
        (hf 0).aemeasurable hg.aemeasurable,
      lintegral_pi_prod n (fun j => ν (Fin.succAbove 0 j)) (fun j => f (Fin.succAbove 0 j))
        fun j => hf _,
      Fin.prod_univ_succAbove (fun i => ∫⁻ y, f i y ∂ν i) 0]

/-- **Independent draws with density `f` have the joint density `∏_i f (x i)`.** -/
theorem pi_withDensity {n : ℕ} {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    [SigmaFinite (volume.withDensity f)] :
    Measure.pi (fun _ : Fin n => volume.withDensity f)
      = volume.withDensity fun x : Fin n → ℝ => ∏ i, f (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi,
    lintegral_pi_prod n _ (fun _ => f) fun _ => hf]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

/-! ### The heights in order of rank -/

variable {n : ℕ} {H : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}

/-- For positive, distinct depths in the order `σ`, the vertex of rank `j` is the node at the
depth `H (σ⁻¹ j)`. -/
theorem mem_rankedClustersOfGen_cppGen_iff (hpos : ∀ k, 0 < H k) (hinj : Function.Injective H)
    (hσ : OrderedAs σ H) {B : Finset (Fin (n + 1))} (j : Fin n) :
    (B, (j : ℕ)) ∈ rankedClustersOfGen (cppGen H) ↔ B = nodeCluster H (σ.symm j) := by
  constructor
  · intro hB
    have hB' := hB
    unfold rankedClustersOfGen at hB'
    obtain ⟨B', hB'i, e⟩ := Finset.mem_image.1 hB'
    rw [Prod.mk.injEq] at e
    obtain ⟨rfl, hj⟩ := e
    obtain ⟨-, -, -, -, l, -, hl, -, -⟩ := exists_clusterHeight_eq hpos (Finset.mem_filter.1 hB'i).2
    have hBl : B' = nodeCluster H l :=
      distinctClusterHeights_cppGen hpos hinj _ hB'i _
        (mem_interiorClustersOfGen_nodeCluster (hpos l).le)
        (by rw [clusterHeight_nodeCluster (hpos l).le, hl])
    rw [hl, card_filter_clusterHeight_lt hpos hinj l, card_filter_lt_of_orderedAs hσ] at hj
    rw [hBl, show l = σ.symm j from σ.eq_symm_apply.2 (Fin.ext hj)]
  · rintro rfl
    have h := mem_rankedClustersOfGen_nodeCluster hpos hinj (σ.symm j)
    rwa [card_filter_lt_of_orderedAs hσ, Equiv.apply_symm_apply] at h

/-- **For depths in the order `σ`, the heights in order of rank are the depths `H (σ⁻¹ j)`.** -/
theorem rankHeights_cppGen (hpos : ∀ k, 0 < H k) (hinj : Function.Injective H)
    (hσ : OrderedAs σ H) : rankHeights (cppGen H) n = fun j => H (σ.symm j) := by
  classical
  funext j
  rw [rankHeights, Finset.sum_eq_single (nodeCluster H (σ.symm j))]
  · rw [if_pos ((mem_rankedClustersOfGen_cppGen_iff hpos hinj hσ j).2 rfl),
      clusterHeight_nodeCluster (hpos _).le]
  · intro B _ hB
    rw [if_neg fun h => hB ((mem_rankedClustersOfGen_cppGen_iff hpos hinj hσ j).1 h)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Positive, distinct depths have the ranked tree `permRanked σ` exactly when they are in the
order `σ`. -/
theorem rankedOfGen_cppGen_eq_permRanked_iff (hpos : ∀ k, 0 < H k)
    (hinj : Function.Injective H) : rankedOfGen (cppGen H) = permRanked σ ↔ OrderedAs σ H := by
  constructor
  · intro h
    obtain ⟨τ, hτ⟩ := exists_orderedAs hinj
    rw [rankedOfGen_cppGen_of_orderedAs hpos hinj hτ] at h
    exact permRanked_injective h ▸ hτ
  · exact rankedOfGen_cppGen_of_orderedAs hpos hinj

theorem piCongrLeft_apply_eq (σ : Equiv.Perm (Fin n)) (H : Fin n → ℝ) (j : Fin n) :
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ H j = H (σ.symm j) := by
  conv_lhs => rw [← σ.apply_symm_apply j]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) σ H (σ.symm j)

/-- The depths are in the order `σ` exactly when, listed by `σ⁻¹`, they increase. -/
theorem orderedAs_iff_strictMono (σ : Equiv.Perm (Fin n)) (H : Fin n → ℝ) :
    OrderedAs σ H ↔ StrictMono (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ H) := by
  simp only [StrictMono, piCongrLeft_apply_eq]
  constructor
  · intro h a b hab
    rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hab
  · intro h k l
    have hk := σ.symm_apply_apply k
    have hl := σ.symm_apply_apply l
    constructor
    · intro hkl
      by_contra hc
      rcases lt_or_eq_of_le (not_lt.1 hc) with hc | hc
      · have := h hc; rw [hk, hl] at this; linarith
      · rw [σ.injective hc] at hkl; exact lt_irrefl _ hkl
    · intro hkl
      have := h hkl
      rwa [hk, hl] at this

theorem measurableSet_strictMono : MeasurableSet {x : Fin n → ℝ | StrictMono x} :=
  measurableSet_forall_of_countable fun a => measurableSet_forall_of_countable fun b =>
    (MeasurableSet.const _).imp (measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b))

/-! ### The density -/

variable {f : ℝ → ℝ≥0∞}

/-- **The density of a coalescent point process.** For node depths drawn independently with
density `f` on the positive reals, the probability that the matrix has the ranked tree
`permRanked σ` and that the heights of its interior vertices, in order of rank, lie in `A` is the
integral of `∏_j f (x j)` over the increasing vectors of `A`. -/
@[cites aldous2005 lambert2013
  "with iid depths the ranked tree of the ordered process is uniform, and the node depths are \
  iid with the depth density"
  with PhyloLean.PointProcess.cppLaw_ranked]
theorem cppLaw_ranked_rankHeights (hf : Measurable f) [IsProbabilityMeasure (volume.withDensity f)]
    (hpos : ∀ᵐ x ∂volume.withDensity f, 0 < x) (σ : Equiv.Perm (Fin n))
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    cppLaw n (volume.withDensity f) {G | rankedOfGen G = permRanked σ ∧ rankHeights G n ∈ A}
      = ∫⁻ x in A ∩ {x | StrictMono x}, ∏ j, f (x j) := by
  set μ := volume.withDensity f with hμ
  have : NullSingletonClass μ := ⟨fun x => by
    rw [hμ, withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
      measure_singleton, zero_smul, lintegral_zero_measure]⟩
  obtain ⟨r, hr⟩ := exists_permRanked_eq_some σ
  have hS : MeasurableSet {G : Gen (Fin (n + 1)) | rankedOfGen G = permRanked σ ∧
      rankHeights G n ∈ A} := by
    rw [hr]
    exact (measurableSet_rankedOfGen_eq_some r).inter (measurable_rankHeights n hA)
  have hT : MeasurableSet (A ∩ {x : Fin n → ℝ | StrictMono x}) := hA.inter measurableSet_strictMono
  set Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ with hΦ
  unfold cppLaw
  rw [Measure.map_apply measurable_cppGen hS, ← withDensity_apply _ hT, ← pi_withDensity hf,
    ← (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ).measure_preimage hT.nullMeasurableSet]
  refine measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [ae_pos_injective μ hpos] with H ⟨hH, hinj⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [rankedOfGen_cppGen_eq_permRanked_iff hH hinj]
  constructor
  · rintro ⟨hσ, hA'⟩
    refine ⟨?_, (orderedAs_iff_strictMono σ H).1 hσ⟩
    rw [rankHeights_cppGen hH hinj hσ] at hA'
    convert hA' using 1
    funext j
    exact piCongrLeft_apply_eq σ H j
  · rintro ⟨hA', hmono⟩
    have hσ := (orderedAs_iff_strictMono σ H).2 hmono
    refine ⟨hσ, ?_⟩
    rw [rankHeights_cppGen hH hinj hσ]
    convert hA' using 1
    funext j
    exact (piCongrLeft_apply_eq σ H j).symm

/-- **The density of a coalescent point process, on time-trees.** For node depths drawn
independently with density `f` on the positive reals, the probability that a draw from
`cppTree n μ` has the ranked tree `permRanked σ` and heights in order of rank in `A` is the
integral of `∏_j f (x j)` over the increasing vectors of `A`. -/
theorem cppTree_ranked_rankHeights (hf : Measurable f) [IsProbabilityMeasure (volume.withDensity f)]
    (hpos : ∀ᵐ x ∂volume.withDensity f, 0 < x) (σ : Equiv.Perm (Fin n))
    {r : RankedTree (Fin (n + 1))} (hr : permRanked σ = some r)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    cppTree n (volume.withDensity f)
        {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
          rankHeights t.toGen n ∈ A}
      = ∫⁻ x in A ∩ {x | StrictMono x}, ∏ j, f (x j) := by
  set μ := volume.withDensity f with hμ
  have : NullSingletonClass μ := ⟨fun x => by
    rw [hμ, withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
      measure_singleton, zero_smul, lintegral_zero_measure]⟩
  have e : {t : TimeTree (Fin (n + 1)) | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧
        t.toRanked hd = r ∧ rankHeights t.toGen n ∈ A}
      = {t | t.tips = Finset.univ} ∩ TimeTree.toGen ⁻¹'
          {G : Gen (Fin (n + 1)) | rankedOfGen G = some r ∧ rankHeights G n ∈ A} := by
    ext t
    constructor
    · rintro ⟨hd, ht, hrt, hA'⟩
      refine ⟨ht, ?_⟩
      show rankedOfGen t.toGen = some r ∧ rankHeights t.toGen n ∈ A
      rw [rankedOfGen_eq t ht rfl hd, hrt]
      exact ⟨rfl, hA'⟩
    · rintro ⟨ht, h1, hA'⟩
      obtain ⟨u, hd, hu, hG, hru⟩ := rankedOfGen_eq_some_iff.1 h1
      have hut : u = t := TimeTree.ext_toGen (hu.trans ht.symm) fun a _ b _ => by rw [hG]
      subst hut
      exact ⟨hd, ht, hru, hA'⟩
  have hS : MeasurableSet {G : Gen (Fin (n + 1)) | rankedOfGen G = some r ∧
      rankHeights G n ∈ A} :=
    (measurableSet_rankedOfGen_eq_some r).inter (measurable_rankHeights n hA)
  have hae : ({t : TimeTree (Fin (n + 1)) | t.tips = Finset.univ} ∩ TimeTree.toGen ⁻¹'
        {G : Gen (Fin (n + 1)) | rankedOfGen G = some r ∧ rankHeights G n ∈ A} :
          Set (TimeTree (Fin (n + 1))))
      =ᵐ[cppTree n μ] TimeTree.toGen ⁻¹'
        {G : Gen (Fin (n + 1)) | rankedOfGen G = some r ∧ rankHeights G n ∈ A} := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_cppTree μ hpos] with t ht
    exact ⟨fun h => h.2, fun h => ⟨ht.1, h⟩⟩
  rw [e, measure_congr hae, ← Measure.map_apply TimeTree.measurable_toGen hS,
    map_toGen_cppTree μ hpos, ← hr]
  exact cppLaw_ranked_rankHeights hf hpos σ hA

end PointProcess

end PhyloLean
