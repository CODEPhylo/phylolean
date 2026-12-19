import PhyloLean.Substitution.ParamLik
import PhyloLean.Substitution.Clock
import Mathlib.Combinatorics.Colex

/-!
# Branch rates

A branch rate multiplies the duration of a branch: under the rate `ρ` a branch of duration `d`
carries `ρ d` expected substitutions per unit of `Q`. A branch of a rooted tree with labelled tips is
named by its **clade**, the set of tips below it, so the rates are a function `ρ : Finset ι → ℝ` of
the clades (CODEPhylo/phylospec#211). The name is intrinsic: it does not depend on how the tree is
drawn or stored, and it lifts to time-trees, where the children of a node have no order.

The likelihood given the branch rates is Felsenstein's pruning with the branch above the clade `C`
of length `ρ_C · (h(parent) - h(child))` (`ratePartial`, `TimeTree.rateLik`). With every rate `μ`
it is the likelihood under `μ Q` (`rateLik_const`), so with every rate `1` it is the likelihood
(`rateLik_one`). The branch lengths are those of another time-tree, `relaxAt ρ`, with the same
tips, its heights read from the root down; its tips need not be at their sampling times, and its
likelihood is the likelihood given the rates (`partialLik_relaxAt`). With positive rates it is
well formed (`wellFormed_relaxAt`), so the likelihoods of all the alignments sum to `1`
(`sum_rateLik_tipIndicator`) and each is nonnegative (`rateLik_tipIndicator_nonneg`).

**Positions.** PhyloSpec gives `branchRates` as a vector of `tree.numBranches` entries. Here the
entry at position `i` is the rate of the `i`-th clade of the tree ordered by size, then
colexicographically (`cladeIndex`, `vecRates`). The root clade, the largest, comes last, so the
`2n - 2` branches of a tree on `n` tips take the positions `0, …, 2n - 3`
(`cladeIndex_lt_iff`, `cladeIndex_injOn`).

**Measurability.** When the rates depend measurably on parameters and on the tree only through its
set of clades, the likelihood is measurable jointly in the parameters and the tree
(`TimeTree.measurable_rateLik_param`); `vecRates` is such a choice.

| Object | Meaning |
|---|---|
| `ratePartial Q ρ y o s` | the partial likelihood with the branch above the clade `C` scaled by `ρ C` |
| `TimeTree.rateLik Q π ρ y t` | **the likelihood given the branch rates** |
| `relaxAt ρ H o` | the time-tree with root height `H` and the branch lengths of `o` scaled by the rates |
| `cladeIndex K C` | the position of the clade `C` among the clades `K`, by size and then colexicographically |
| `vecRates v K` | the clade rates read from the vector `v` by position, `1` past its end |

| Theorem | Statement |
|---|---|
| `Iso.ratePartial_eq`, `rateLik_mk` | the likelihood given the rates does not depend on the orientation |
| `partialLik_relaxAt`, `wellFormed_relaxAt` | it is the likelihood of a time-tree, well formed for positive rates |
| `rateLik_const`, `rateLik_one` | with every rate `μ` it is the likelihood under `μ Q` |
| `sum_rateLik_tipIndicator`, `rateLik_tipIndicator_nonneg` | for positive rates the likelihoods of the data at a site are nonnegative and sum to `1` |
| `TimeTree.measurable_rateLik_param` | **measurable jointly in the parameters and the tree** |
| `cladeIndex_lt_iff`, `cladeIndex_injOn` | the branches of a tree take the first `2n - 2` positions, one each |
-/

open MeasureTheory Matrix Finset

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {S : Type*} [Fintype S] [DecidableEq S] {ι : Type*} [DecidableEq ι]

namespace OrientedTimeTree

/-! ### The likelihood given the branch rates -/

/-- Felsenstein's pruning with branch rates: the branch above the clade `C` has length
`ρ C · (h(parent) - h(child))`. -/
noncomputable def ratePartial (Q : Matrix S S ℝ) (ρ : Finset ι → ℝ) (y : ι → S → ℝ) :
    OrientedTimeTree ι → S → ℝ
  | leaf i _, s => y i s
  | node h l r, s =>
    (∑ s', transition Q (ρ (tips l) * (h - height l)) s s' * ratePartial Q ρ y l s') *
      (∑ s', transition Q (ρ (tips r) * (h - height r)) s s' * ratePartial Q ρ y r s')

/-- The partial likelihood given the branch rates does not depend on the orientation. -/
theorem Iso.ratePartial_eq (Q : Matrix S S ℝ) (ρ : Finset ι → ℝ) (y : ι → S → ℝ)
    {t t' : OrientedTimeTree ι} (h : Iso t t') : ratePartial Q ρ y t' = ratePartial Q ρ y t := by
  induction h with
  | leaf i s => rfl
  | node k hl hr ihl ihr =>
    funext s
    simp only [ratePartial, hl.tips_eq, hr.tips_eq, hl.height_eq, hr.height_eq, ihl, ihr]
  | swap k hl hr ihl ihr =>
    funext s
    simp only [ratePartial, hl.tips_eq, hr.tips_eq, hl.height_eq, hr.height_eq, ihl, ihr]
    ring

/-- The time-tree with root height `H` and the branch lengths of `o` scaled by the rates: a child
of the clade `C` sits `ρ C · (h(parent) - h(child))` below its parent. -/
def relaxAt (ρ : Finset ι → ℝ) : ℝ → OrientedTimeTree ι → OrientedTimeTree ι
  | H, leaf i _ => leaf i H
  | H, node h l r =>
    node H (relaxAt ρ (H - ρ (tips l) * (h - height l)) l)
      (relaxAt ρ (H - ρ (tips r) * (h - height r)) r)

theorem height_relaxAt (ρ : Finset ι → ℝ) (H : ℝ) (o : OrientedTimeTree ι) :
    height (relaxAt ρ H o) = H := by
  cases o <;> rfl

theorem tips_relaxAt (ρ : Finset ι → ℝ) : ∀ (H : ℝ) (o : OrientedTimeTree ι),
    tips (relaxAt ρ H o) = tips o
  | _, leaf _ _ => rfl
  | H, node h l r => by
    simp only [relaxAt, tips, tips_relaxAt ρ _ l, tips_relaxAt ρ _ r]

/-- **The likelihood given the rates is the likelihood of the rescaled time-tree.** -/
theorem partialLik_relaxAt (Q : Matrix S S ℝ) (ρ : Finset ι → ℝ) (y : ι → S → ℝ) :
    ∀ (H : ℝ) (o : OrientedTimeTree ι), partialLik Q y (relaxAt ρ H o) = ratePartial Q ρ y o
  | _, leaf _ _ => rfl
  | H, node h l r => by
    funext s
    simp only [relaxAt, partialLik, ratePartial, height_relaxAt, sub_sub_cancel,
      partialLik_relaxAt Q ρ y _ l, partialLik_relaxAt Q ρ y _ r]

/-- With positive rates the rescaled tree is well formed. -/
theorem wellFormed_relaxAt {ρ : Finset ι → ℝ} (hρ : ∀ C, 0 < ρ C) :
    ∀ (H : ℝ) {o : OrientedTimeTree ι}, o.WellFormed → (relaxAt ρ H o).WellFormed
  | _, leaf _ _, _ => trivial
  | H, node h l r, ⟨hd, hl, hr, hwl, hwr⟩ => by
    refine ⟨?_, ?_, ?_, wellFormed_relaxAt hρ _ hwl, wellFormed_relaxAt hρ _ hwr⟩
    · rw [tips_relaxAt, tips_relaxAt]; exact hd
    · rw [height_relaxAt]
      have := mul_pos (hρ (tips l)) (sub_pos.2 hl)
      linarith
    · rw [height_relaxAt]
      have := mul_pos (hρ (tips r)) (sub_pos.2 hr)
      linarith

/-- With every rate `μ` the partial likelihood is that under `μ Q`. -/
theorem ratePartial_const (Q : Matrix S S ℝ) (μ : ℝ) (y : ι → S → ℝ) :
    ∀ o : OrientedTimeTree ι, ratePartial Q (fun _ => μ) y o = partialLik (μ • Q) y o
  | leaf _ _ => rfl
  | node h l r => by
    funext s
    simp only [ratePartial, partialLik, transition_smul, ratePartial_const Q μ y l,
      ratePartial_const Q μ y r]

/-- The partial likelihoods of `ofShape σ G` given the rates are measurable jointly in the
parameters and `G`. -/
theorem measurable_ratePartial_ofShape_param {Φ : Type*} [MeasurableSpace Φ]
    {Q : Φ → Matrix S S ℝ} (hQ : ∀ i j, Measurable fun φ => Q φ i j) {ρ : Φ → Finset ι → ℝ}
    (hρ : ∀ C, Measurable fun φ => ρ φ C) (y : ι → S → ℝ) :
    ∀ (σ : Shape ι) (s : S),
      Measurable fun z : Φ × Gen ι => ratePartial (Q z.1) (ρ z.1) y (ofShape σ z.2) s
  | .leaf _, _ => measurable_const
  | .node l r, s => by
    simp only [ofShape, ratePartial, tips_ofShape]
    have hb : ∀ τ : Shape ι, ∀ s', Measurable fun z : Φ × Gen ι =>
        transition (Q z.1) (ρ z.1 τ.tips * (z.2 l.someTip r.someTip - height (ofShape τ z.2)))
          s s' := fun τ s' =>
      measurable_transition_param hQ measurable_fst
        (((hρ τ.tips).comp measurable_fst).mul (((measurable_entry' _ _).comp measurable_snd).sub
          ((measurable_height_ofShape τ).comp measurable_snd))) s s'
    exact (Finset.measurable_sum _ fun s' _ =>
        (hb l s').mul (measurable_ratePartial_ofShape_param hQ hρ y l s')).mul
      (Finset.measurable_sum _ fun s' _ =>
        (hb r s').mul (measurable_ratePartial_ofShape_param hQ hρ y r s'))

/-- The partial likelihood reads the rates only on the clades of the tree. -/
theorem ratePartial_congr (Q : Matrix S S ℝ) {ρ ρ' : Finset ι → ℝ} (y : ι → S → ℝ) :
    ∀ o : OrientedTimeTree ι, (∀ C ∈ clusters o, ρ C = ρ' C) →
      ratePartial Q ρ y o = ratePartial Q ρ' y o
  | leaf _ _, _ => rfl
  | node h l r, hρ => by
    have hl : ∀ C ∈ clusters l, ρ C = ρ' C := fun C hC =>
      hρ C (Finset.mem_insert_of_mem (Finset.mem_union_left _ hC))
    have hr : ∀ C ∈ clusters r, ρ C = ρ' C := fun C hC =>
      hρ C (Finset.mem_insert_of_mem (Finset.mem_union_right _ hC))
    funext s
    simp only [ratePartial, hl _ (tips_mem_clusters l), hr _ (tips_mem_clusters r),
      ratePartial_congr Q y l hl, ratePartial_congr Q y r hr]

theorem clusters_ofShape : ∀ (σ : Shape ι) (G : Gen ι), clusters (ofShape σ G) = σ.clusters
  | .leaf _, _ => rfl
  | .node l r, G => by
    simp only [ofShape, clusters, Shape.clusters, tips_ofShape, clusters_ofShape l,
      clusters_ofShape r]

end OrientedTimeTree

namespace TimeTree

open OrientedTimeTree

/-- **The likelihood given the branch rates** of a time-tree: that of any oriented
representative. -/
noncomputable def rateLik (Q : Matrix S S ℝ) (π : S → ℝ) (ρ : Finset ι → ℝ) (y : ι → S → ℝ) :
    TimeTree ι → ℝ :=
  Quotient.lift (fun a => ∑ s, π s * ratePartial Q ρ y a.1 s)
    fun _ _ (h : OrientedTimeTree.Iso _ _) => by simp only [h.ratePartial_eq]

theorem rateLik_mk (Q : Matrix S S ℝ) (π : S → ℝ) (ρ : Finset ι → ℝ) (y : ι → S → ℝ)
    (o : OrientedTimeTree ι) (ho : o.WellFormed) :
    rateLik Q π ρ y (mk o ho) = ∑ s, π s * ratePartial Q ρ y o s := rfl

/-- With positive rates, the likelihood given the rates is the likelihood of the rescaled tree. -/
theorem rateLik_mk_eq {ρ : Finset ι → ℝ} (hρ : ∀ C, 0 < ρ C) (Q : Matrix S S ℝ) (π : S → ℝ)
    (y : ι → S → ℝ) (o : OrientedTimeTree ι) (ho : o.WellFormed) :
    rateLik Q π ρ y (mk o ho)
      = likelihood Q π y (mk (relaxAt ρ (OrientedTimeTree.height o) o)
        (wellFormed_relaxAt hρ _ ho)) := by
  rw [rateLik_mk, likelihood_mk, OrientedTimeTree.likelihood, partialLik_relaxAt]

/-- **The likelihood reads the rates only on the clades below the root**: the root clade has no
branch. -/
theorem rateLik_congr (Q : Matrix S S ℝ) (π : S → ℝ) {ρ ρ' : Finset ι → ℝ} (y : ι → S → ℝ)
    (t : TimeTree ι) (hρ : ∀ C ∈ clusters t, C ≠ tips t → ρ C = ρ' C) :
    rateLik Q π ρ y t = rateLik Q π ρ' y t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  rw [rateLik_mk, rateLik_mk]
  rw [clusters_mk, tips_mk] at hρ
  revert ho hρ
  cases o with
  | leaf i a => intros; rfl
  | node h l r =>
    intro ho hρ
    obtain ⟨hd, -, -, -, -⟩ := ho
    have hne : ∀ C ∈ OrientedTimeTree.clusters l ∪ OrientedTimeTree.clusters r,
        C ≠ OrientedTimeTree.tips l ∪ OrientedTimeTree.tips r := by
      intro C hC heq
      rcases Finset.mem_union.1 hC with hC | hC
      · obtain ⟨a, ha⟩ := OrientedTimeTree.tips_nonempty r
        have : a ∈ OrientedTimeTree.tips l :=
          OrientedTimeTree.subset_tips_of_mem_clusters hC (heq ▸ Finset.mem_union_right _ ha)
        exact Finset.disjoint_left.1 hd this ha
      · obtain ⟨a, ha⟩ := OrientedTimeTree.tips_nonempty l
        have : a ∈ OrientedTimeTree.tips r :=
          OrientedTimeTree.subset_tips_of_mem_clusters hC (heq ▸ Finset.mem_union_left _ ha)
        exact Finset.disjoint_left.1 hd ha this
    have h' : ∀ C ∈ OrientedTimeTree.clusters l ∪ OrientedTimeTree.clusters r, ρ C = ρ' C :=
      fun C hC => hρ C (Finset.mem_insert_of_mem hC) (hne C hC)
    have hl : ∀ C ∈ OrientedTimeTree.clusters l, ρ C = ρ' C := fun C hC =>
      h' C (Finset.mem_union_left _ hC)
    have hr : ∀ C ∈ OrientedTimeTree.clusters r, ρ C = ρ' C := fun C hC =>
      h' C (Finset.mem_union_right _ hC)
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ratePartial, hl _ (OrientedTimeTree.tips_mem_clusters l),
      hr _ (OrientedTimeTree.tips_mem_clusters r),
      ratePartial_congr Q y l hl, ratePartial_congr Q y r hr]

/-- With every rate `μ` the likelihood given the rates is the likelihood under `μ Q`. -/
theorem rateLik_const (Q : Matrix S S ℝ) (π : S → ℝ) (μ : ℝ) (y : ι → S → ℝ) (t : TimeTree ι) :
    rateLik Q π (fun _ => μ) y t = likelihood (μ • Q) π y t := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  rw [rateLik_mk, likelihood_mk, OrientedTimeTree.likelihood]
  simp only [ratePartial_const]

/-- With every rate `1` it is the likelihood. -/
theorem rateLik_one (Q : Matrix S S ℝ) (π : S → ℝ) (y : ι → S → ℝ) (t : TimeTree ι) :
    rateLik Q π (fun _ => 1) y t = likelihood Q π y t := by
  rw [rateLik_const, one_smul]

/-- **The likelihood given the rates is measurable jointly in the parameters and the tree**, when
the rates depend measurably on the parameters and on the tree only through its clades. -/
theorem measurable_rateLik_param [Countable ι] {Φ : Type*} [MeasurableSpace Φ]
    {Q : Φ → Matrix S S ℝ} (hQ : ∀ i j, Measurable fun φ => Q φ i j) {π : Φ → S → ℝ}
    (hπ : ∀ s, Measurable fun φ => π φ s) {ρ : Φ → Finset (Finset ι) → Finset ι → ℝ}
    (hρ : ∀ K C, Measurable fun φ => ρ φ K C) (y : ι → S → ℝ) :
    Measurable fun z : Φ × TimeTree ι => rateLik (Q z.1) (π z.1) (ρ z.1 (clusters z.2)) y z.2 := by
  have hg : ∀ σ : Shape ι, Measurable fun z : Φ × Gen ι =>
      ∑ s, π z.1 s * ratePartial (Q z.1) (ρ z.1 σ.clusters) y (ofShape σ z.2) s := fun σ =>
    Finset.measurable_sum _ fun s _ => ((hπ s).comp measurable_fst).mul
      (measurable_ratePartial_ofShape_param (ρ := fun φ => ρ φ σ.clusters) hQ
        (fun C => hρ σ.clusters C) y σ s)
  have hG : Measurable fun z : Φ × TimeTree ι => (z.1, toGen z.2) :=
    measurable_fst.prodMk (measurable_toGen.comp measurable_snd)
  intro B hB
  have e : (fun z : Φ × TimeTree ι => rateLik (Q z.1) (π z.1) (ρ z.1 (clusters z.2)) y z.2) ⁻¹' B
      = ⋃ σ : Shape ι, (Prod.snd ⁻¹' shapeSet σ) ∩ (fun z : Φ × TimeTree ι => (z.1, toGen z.2)) ⁻¹'
          {w | ∑ s, π w.1 s * ratePartial (Q w.1) (ρ w.1 σ.clusters) y (ofShape σ w.2) s
            ∈ B} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hzB
      obtain ⟨o, ho, hz⟩ := exists_rep z.2
      have hσ : z.2 ∈ shapeSet (shape o) := hz ▸ mem_shapeSet_shape ho
      refine ⟨shape o, hσ, ?_⟩
      have h := eq_mk_ofShape hσ
      rw [h, rateLik_mk, clusters_mk, clusters_ofShape] at hzB
      exact hzB
    · rintro ⟨σ, hσ, hzB⟩
      rw [eq_mk_ofShape hσ, rateLik_mk, clusters_mk, clusters_ofShape]
      exact hzB
  rw [e]
  exact MeasurableSet.iUnion fun σ =>
    (measurable_snd (measurableSet_shapeSet σ)).inter (hG ((hg σ) hB))

end TimeTree

section Data

variable [Fintype ι]

/-- **For positive rates the likelihood of the data at a site is nonnegative.** -/
theorem rateLik_tipIndicator_nonneg {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ0 : ∀ s, 0 ≤ π s) {ρ : Finset ι → ℝ} (hρ : ∀ C, 0 < ρ C) (x : ι → S) (t : TimeTree ι) :
    0 ≤ TimeTree.rateLik Q π ρ (tipIndicator x) t := by
  obtain ⟨o, ho, rfl⟩ := TimeTree.exists_rep t
  rw [TimeTree.rateLik_mk_eq hρ]
  exact likelihood_tipIndicator_nonneg hQ hπ0 x _

/-- **For positive rates the likelihoods of all the data at a site sum to `1`** on a tree with all
the tips. -/
theorem sum_rateLik_tipIndicator {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ1 : ∑ s, π s = 1) {ρ : Finset ι → ℝ} (hρ : ∀ C, 0 < ρ C) {t : TimeTree ι}
    (ht : t.tips = Finset.univ) : ∑ x : ι → S, TimeTree.rateLik Q π ρ (tipIndicator x) t = 1 := by
  obtain ⟨o, ho, rfl⟩ := TimeTree.exists_rep t
  simp only [TimeTree.rateLik_mk_eq hρ]
  refine sum_likelihood_tipIndicator' hQ hπ1 ?_
  rw [TimeTree.tips_mk, OrientedTimeTree.tips_relaxAt]
  exact ht

end Data

/-! ### Positions -/

section Positions

variable {ι : Type*} [LinearOrder ι]

/-- The key ordering the clades: by size, then colexicographically. -/
def cladeKey (C : Finset ι) : ℕ ×ₗ Colex (Finset ι) := toLex (C.card, toColex C)

theorem cladeKey_injective : Function.Injective (cladeKey (ι := ι)) := fun C D h => by
  simpa [cladeKey] using congrArg (fun p => (ofLex p).2) h

/-- The position of the clade `C` among the clades `K`: the number of clades of `K` before it, by
size and then colexicographically. -/
def cladeIndex (K : Finset (Finset ι)) (C : Finset ι) : ℕ :=
  (K.filter fun D => cladeKey D < cladeKey C).card

/-- The clade rates read from a vector by position, `1` past its end. -/
def vecRates {m : ℕ} (v : Fin m → ℝ) (K : Finset (Finset ι)) (C : Finset ι) : ℝ :=
  if h : cladeIndex K C < m then v ⟨cladeIndex K C, h⟩ else 1

theorem vecRates_pos {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 < v i) (K : Finset (Finset ι))
    (C : Finset ι) : 0 < vecRates v K C := by
  unfold vecRates
  split_ifs
  · exact hv _
  · exact one_pos

theorem measurable_vecRates {m : ℕ} {Φ : Type*} [MeasurableSpace Φ] {v : Φ → Fin m → ℝ}
    (hv : ∀ i, Measurable fun φ => v φ i) (K : Finset (Finset ι)) (C : Finset ι) :
    Measurable fun φ => vecRates (v φ) K C := by
  unfold vecRates
  split_ifs
  · exact hv _
  · exact measurable_const

/-- Different clades of `K` have different positions. -/
theorem cladeIndex_injOn (K : Finset (Finset ι)) : Set.InjOn (cladeIndex K) K := by
  intro C hC D hD h
  by_contra hne
  rcases lt_or_gt_of_ne (cladeKey_injective.ne hne) with hlt | hlt
  · have : cladeIndex K C < cladeIndex K D := by
      refine Finset.card_lt_card ⟨fun E hE => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hE ⊢
        exact ⟨hE.1, hE.2.trans hlt⟩
      · have := hsub (Finset.mem_filter.2 ⟨hC, hlt⟩)
        simp at this
    omega
  · have : cladeIndex K D < cladeIndex K C := by
      refine Finset.card_lt_card ⟨fun E hE => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hE ⊢
        exact ⟨hE.1, hE.2.trans hlt⟩
      · have := hsub (Finset.mem_filter.2 ⟨hD, hlt⟩)
        simp at this
    omega

/-- The position of a clade of `K` is less than the number of clades of `K`. -/
theorem cladeIndex_lt_card {K : Finset (Finset ι)} {C : Finset ι} (hC : C ∈ K) :
    cladeIndex K C < K.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨C, hC, lt_irrefl (cladeKey C)⟩)

/-- **The root clade comes last**: if every clade of `K` is contained in `R ∈ K`, a clade of `K`
other than `R` has a position below `#K - 1`, and `R` has the position `#K - 1`. -/
theorem cladeIndex_lt_iff {K : Finset (Finset ι)} {R : Finset ι} (hR : R ∈ K)
    (hsub : ∀ D ∈ K, D ⊆ R) {C : Finset ι} (hC : C ∈ K) :
    cladeIndex K C < K.card - 1 ↔ C ≠ R := by
  have hkey : ∀ D ∈ K, D ≠ R → cladeKey D < cladeKey R := fun D hD hne => by
    have hss : D ⊂ R := Finset.ssubset_iff_subset_ne.2 ⟨hsub D hD, hne⟩
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (Finset.card_lt_card hss))
  have hRidx : cladeIndex K R = K.card - 1 := by
    have e : K.filter (fun D => cladeKey D < cladeKey R) = K.erase R := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hD, hlt⟩
        exact ⟨fun h => by subst h; exact lt_irrefl _ hlt, hD⟩
      · rintro ⟨hne, hD⟩
        exact ⟨hD, hkey D hD hne⟩
    rw [cladeIndex, e, Finset.card_erase_of_mem hR]
  constructor
  · rintro h rfl
    omega
  · intro hne
    have hlt := cladeIndex_lt_card hC
    have hne' : cladeIndex K C ≠ cladeIndex K R := fun h => hne (cladeIndex_injOn K hC hR h)
    omega

end Positions

end PhyloLean
