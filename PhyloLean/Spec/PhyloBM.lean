import PhyloLean.Spec.Vector
import PhyloLean.Spec.PhyloCTMCBranchRates
import PhyloLean.Spec.Attr

/-!
# `PhyloBM`: Brownian motion on a tree

PhyloSpec's `PhyloBM(tree, branchRates, siteRates, rootValues)`: at each site `k` the traits of the
tips are normal with mean `rootValues[k]` at every tip and covariance `siteRates[k] · C`, where
`C i j` is the length of the path from the root shared by the tips `i` and `j`, each branch's length
multiplied by its rate (`bmCov`). The sites are independent.

`C` is positive definite when the tree has at least two tips (`posDef_bmCovMat`): its quadratic
form is `∑` over the branches of rate × length × (the sum of `x` over the tips below)²
(`quad_bmCov_node`), and every tip's own branch has positive length. With one tip the trait is the
root value and there is no density. The density at each site is then `MultivariateNormal`'s
(`lintegral_mvnPDF`).

| Theorem | Statement |
|---|---|
| `Iso.bmCov_eq` | the covariance does not depend on the orientation |
| `quad_bmCov_node` | its quadratic form is the sum over the branches |
| `posDef_bmCovMat` | it is positive definite for a tree with all of at least two taxa as tips |
| `TimeTree.measurable_bmCov_param` | it is measurable jointly in the parameters and the tree |
-/

open MeasureTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

section Cov

variable {ι : Type*} [DecidableEq ι]

namespace OrientedTimeTree

/-- **The Brownian covariance** with the branch rates `ρ`: `bmCov ρ o i j` is the length of the
path from the root of `o` shared by the tips `i` and `j`, the branch above the clade `C` of length
`ρ C · (h(parent) - h(C))`; `0` unless `i` and `j` are tips. -/
noncomputable def bmCov (ρ : Finset ι → ℝ) : OrientedTimeTree ι → ι → ι → ℝ
  | leaf _ _, _, _ => 0
  | node h l r, i, j =>
    (if i ∈ tips l ∧ j ∈ tips l then ρ (tips l) * (h - height l) + bmCov ρ l i j else 0) +
    (if i ∈ tips r ∧ j ∈ tips r then ρ (tips r) * (h - height r) + bmCov ρ r i j else 0)

theorem Iso.bmCov_eq (ρ : Finset ι → ℝ) {t t' : OrientedTimeTree ι} (h : Iso t t') :
    bmCov ρ t' = bmCov ρ t := by
  induction h with
  | leaf i s => rfl
  | node k hl hr ihl ihr =>
    funext i j
    simp only [bmCov, hl.tips_eq, hr.tips_eq, hl.height_eq, hr.height_eq, ihl, ihr]
  | swap k hl hr ihl ihr =>
    funext i j
    simp only [bmCov, hl.tips_eq, hr.tips_eq, hl.height_eq, hr.height_eq, ihl, ihr]
    ring

theorem bmCov_eq_zero (ρ : Finset ι → ℝ) :
    ∀ (o : OrientedTimeTree ι) {i j : ι}, ¬ (i ∈ tips o ∧ j ∈ tips o) → bmCov ρ o i j = 0
  | leaf _ _, _, _, _ => rfl
  | node h l r, i, j, hij => by
    have hl : ¬ (i ∈ tips l ∧ j ∈ tips l) := fun h' => hij ⟨by simp [tips, h'.1], by simp [tips, h'.2]⟩
    have hr : ¬ (i ∈ tips r ∧ j ∈ tips r) := fun h' => hij ⟨by simp [tips, h'.1], by simp [tips, h'.2]⟩
    simp [bmCov, hl, hr]

theorem bmCov_symm (ρ : Finset ι → ℝ) : ∀ (o : OrientedTimeTree ι) (i j : ι),
    bmCov ρ o i j = bmCov ρ o j i
  | leaf _ _, _, _ => rfl
  | node h l r, i, j => by
    simp only [bmCov, bmCov_symm ρ l i j, bmCov_symm ρ r i j, and_comm]

/-- The partial likelihood reads the rates only on the clades of the tree. -/
theorem bmCov_congr {ρ ρ' : Finset ι → ℝ} :
    ∀ o : OrientedTimeTree ι, (∀ C ∈ clusters o, ρ C = ρ' C) → bmCov ρ o = bmCov ρ' o
  | leaf _ _, _ => rfl
  | node h l r, hρ => by
    have hl : ∀ C ∈ clusters l, ρ C = ρ' C := fun C hC =>
      hρ C (Finset.mem_insert_of_mem (Finset.mem_union_left _ hC))
    have hr : ∀ C ∈ clusters r, ρ C = ρ' C := fun C hC =>
      hρ C (Finset.mem_insert_of_mem (Finset.mem_union_right _ hC))
    funext i j
    simp only [bmCov, hl _ (tips_mem_clusters l), hr _ (tips_mem_clusters r), bmCov_congr l hl,
      bmCov_congr r hr]

theorem measurable_bmCov_ofShape_param {Φ : Type*} [MeasurableSpace Φ] {ρ : Φ → Finset ι → ℝ}
    (hρ : ∀ C, Measurable fun φ => ρ φ C) :
    ∀ (σ : Shape ι) (i j : ι), Measurable fun z : Φ × Gen ι => bmCov (ρ z.1) (ofShape σ z.2) i j
  | .leaf _, _, _ => measurable_const
  | .node l r, i, j => by
    have hb : ∀ τ : Shape ι, Measurable fun z : Φ × Gen ι =>
        ρ z.1 τ.tips * (z.2 l.someTip r.someTip - height (ofShape τ z.2)) := fun τ =>
      ((hρ τ.tips).comp measurable_fst).mul (((measurable_entry' _ _).comp measurable_snd).sub
        ((measurable_height_ofShape τ).comp measurable_snd))
    have hl := measurable_bmCov_ofShape_param hρ l i j
    have hr := measurable_bmCov_ofShape_param hρ r i j
    by_cases h1 : i ∈ l.tips ∧ j ∈ l.tips <;> by_cases h2 : i ∈ r.tips ∧ j ∈ r.tips <;>
      simp only [ofShape, bmCov, tips_ofShape, h1, h2, if_true, if_false, add_zero, zero_add,
        and_self] <;>
      first
      | exact ((hb l).add hl).add ((hb r).add hr)
      | exact (hb l).add hl
      | exact (hb r).add hr
      | exact measurable_const

section Quad

variable [Fintype ι]

/-- The quadratic form `xᵀ C x` of the Brownian covariance. -/
noncomputable def bmQuad (ρ : Finset ι → ℝ) (o : OrientedTimeTree ι) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * bmCov ρ o i j * x j

theorem bmQuad_leaf (ρ : Finset ι → ℝ) (i : ι) (a : ℝ) (x : ι → ℝ) : bmQuad ρ (leaf i a) x = 0 := by
  simp [bmQuad, bmCov]

/-- **The quadratic form at a node**: the branch above each child contributes its rate times its
length times the square of the sum of `x` over the tips below it. -/
theorem quad_bmCov_node (ρ : Finset ι → ℝ) (h : ℝ) (l r : OrientedTimeTree ι) (x : ι → ℝ) :
    bmQuad ρ (node h l r) x
      = ρ (tips l) * (h - height l) * (∑ i ∈ tips l, x i) ^ 2 + bmQuad ρ l x
        + (ρ (tips r) * (h - height r) * (∑ i ∈ tips r, x i) ^ 2 + bmQuad ρ r x) := by
  have part : ∀ (t : OrientedTimeTree ι) (c : ℝ), ∑ i, ∑ j, x i *
      (if i ∈ tips t ∧ j ∈ tips t then c + bmCov ρ t i j else 0) * x j
      = c * (∑ i ∈ tips t, x i) ^ 2 + bmQuad ρ t x := by
    intro t c
    have e : ∀ i j, x i * (if i ∈ tips t ∧ j ∈ tips t then c + bmCov ρ t i j else 0) * x j
        = c * ((if i ∈ tips t then x i else 0) * (if j ∈ tips t then x j else 0))
          + x i * bmCov ρ t i j * x j := by
      intro i j
      by_cases hi : i ∈ tips t <;> by_cases hj : j ∈ tips t
      · simp [hi, hj]; ring
      all_goals simp [hi, hj, bmCov_eq_zero ρ t (by tauto : ¬ (i ∈ tips t ∧ j ∈ tips t))]
    simp_rw [e, Finset.sum_add_distrib]
    have ha : ∑ i, (if i ∈ tips t then x i else 0) = ∑ i ∈ tips t, x i := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hA : ∑ i, ∑ j, c * ((if i ∈ tips t then x i else 0) * (if j ∈ tips t then x j else 0))
        = c * (∑ i ∈ tips t, x i) ^ 2 := by
      rw [sq, ← ha, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hA]
    rfl
  rw [bmQuad]
  simp only [bmCov, mul_add, add_mul, Finset.sum_add_distrib]
  rw [part l, part r]

theorem bmQuad_nonneg {ρ : Finset ι → ℝ} (hρ : ∀ C, 0 < ρ C) (x : ι → ℝ) :
    ∀ o : OrientedTimeTree ι, o.WellFormed → 0 ≤ bmQuad ρ o x
  | leaf i a, _ => (bmQuad_leaf ρ i a x).ge
  | node h l r, ⟨_, hl, hr, wl, wr⟩ => by
    rw [quad_bmCov_node]
    have := bmQuad_nonneg hρ x l wl
    have := bmQuad_nonneg hρ x r wr
    have := hρ (tips l)
    have := hρ (tips r)
    have : 0 ≤ ρ (tips l) * (h - height l) * (∑ i ∈ tips l, x i) ^ 2 :=
      mul_nonneg (mul_nonneg (hρ _).le (by linarith)) (sq_nonneg _)
    have : 0 ≤ ρ (tips r) * (h - height r) * (∑ i ∈ tips r, x i) ^ 2 :=
      mul_nonneg (mul_nonneg (hρ _).le (by linarith)) (sq_nonneg _)
    linarith

/-- If the branch above `o` (to a parent at the height `H`) together with `o` contributes nothing
to the quadratic form, then `x` vanishes on the tips of `o`. -/
theorem eq_zero_of_bmQuad {ρ : Finset ι → ℝ} (hρ : ∀ C, 0 < ρ C) (x : ι → ℝ) :
    ∀ o : OrientedTimeTree ι, o.WellFormed → ∀ H, height o < H →
      ρ (tips o) * (H - height o) * (∑ i ∈ tips o, x i) ^ 2 + bmQuad ρ o x = 0 →
        ∀ i ∈ tips o, x i = 0
  | leaf j a, _, H, hH, h0, i, hi => by
    simp only [tips, Finset.mem_singleton] at hi
    subst hi
    simp only [tips, height, Finset.sum_singleton, bmQuad_leaf, add_zero] at h0 hH
    have hc : 0 < ρ {i} * (H - a) := mul_pos (hρ _) (by linarith)
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ((mul_eq_zero.1 h0).resolve_left hc.ne')
  | node h l r, ⟨_, hl, hr, wl, wr⟩, H, hH, h0, i, hi => by
    have hh : height (node h l r) = h := rfl
    rw [hh] at hH h0
    rw [quad_bmCov_node] at h0
    have a1 : 0 ≤ ρ (tips (node h l r)) * (H - h) * (∑ i ∈ tips (node h l r), x i) ^ 2 :=
      mul_nonneg (mul_nonneg (hρ _).le (by linarith)) (sq_nonneg _)
    have a2 : 0 ≤ ρ (tips l) * (h - height l) * (∑ i ∈ tips l, x i) ^ 2 + bmQuad ρ l x :=
      add_nonneg (mul_nonneg (mul_nonneg (hρ _).le (by linarith)) (sq_nonneg _))
        (bmQuad_nonneg hρ x l wl)
    have a3 : 0 ≤ ρ (tips r) * (h - height r) * (∑ i ∈ tips r, x i) ^ 2 + bmQuad ρ r x :=
      add_nonneg (mul_nonneg (mul_nonneg (hρ _).le (by linarith)) (sq_nonneg _))
        (bmQuad_nonneg hρ x r wr)
    simp only [tips, Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact eq_zero_of_bmQuad hρ x l wl h hl (by linarith) i hi
    · exact eq_zero_of_bmQuad hρ x r wr h hr (by linarith) i hi

end Quad

end OrientedTimeTree

namespace TimeTree

open OrientedTimeTree

/-- The Brownian covariance of a time-tree (`OrientedTimeTree.bmCov` of any orientation). -/
noncomputable def bmCov (ρ : Finset ι → ℝ) : TimeTree ι → ι → ι → ℝ :=
  Quotient.lift (fun a => OrientedTimeTree.bmCov ρ a.1)
    fun _ _ (h : OrientedTimeTree.Iso _ _) => h.bmCov_eq ρ |>.symm

theorem bmCov_mk (ρ : Finset ι → ℝ) (o : OrientedTimeTree ι) (ho : o.WellFormed) :
    bmCov ρ (mk o ho) = OrientedTimeTree.bmCov ρ o := rfl

/-- **The Brownian covariance is measurable jointly in the parameters and the tree**, when the
rates depend measurably on the parameters and on the tree only through its clades. -/
theorem measurable_bmCov_param [Countable ι] {Φ : Type*} [MeasurableSpace Φ]
    {ρ : Φ → Finset (Finset ι) → Finset ι → ℝ} (hρ : ∀ K C, Measurable fun φ => ρ φ K C) (i j : ι) :
    Measurable fun z : Φ × TimeTree ι => bmCov (ρ z.1 (clusters z.2)) z.2 i j := by
  have hG : Measurable fun z : Φ × TimeTree ι => (z.1, toGen z.2) :=
    measurable_fst.prodMk (measurable_toGen.comp measurable_snd)
  intro B hB
  have e : (fun z : Φ × TimeTree ι => bmCov (ρ z.1 (clusters z.2)) z.2 i j) ⁻¹' B
      = ⋃ σ : Shape ι, (Prod.snd ⁻¹' shapeSet σ) ∩ (fun z : Φ × TimeTree ι => (z.1, toGen z.2)) ⁻¹'
          {w | OrientedTimeTree.bmCov (ρ w.1 σ.clusters) (ofShape σ w.2) i j ∈ B} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hzB
      obtain ⟨o, ho, hz⟩ := exists_rep z.2
      have hσ : z.2 ∈ shapeSet (shape o) := hz ▸ mem_shapeSet_shape ho
      refine ⟨shape o, hσ, ?_⟩
      have h := eq_mk_ofShape hσ
      rw [h, bmCov_mk, clusters_mk, clusters_ofShape] at hzB
      exact hzB
    · rintro ⟨σ, hσ, hzB⟩
      rw [eq_mk_ofShape hσ, bmCov_mk, clusters_mk, clusters_ofShape]
      exact hzB
  rw [e]
  exact MeasurableSet.iUnion fun σ =>
    (measurable_snd (measurableSet_shapeSet σ)).inter
      (hG ((measurable_bmCov_ofShape_param (ρ := fun φ => ρ φ σ.clusters)
        (fun C => hρ σ.clusters C) σ i j) hB))

end TimeTree

end Cov

namespace Spec

open TimeTree

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The Brownian covariance of a tree with the branch rates `v`** (`branchRatesOf`): the entry
for the tips `i` and `j` is the length of the path from the root they share, each branch's length
multiplied by its rate. -/
noncomputable def bmCovMat (t : FullTree ι) (v : Fin (numBranches ι) → PositiveReal) :
    Matrix ι ι ℝ :=
  fun i j => TimeTree.bmCov (branchRatesOf v (clusters t.1)) t.1 i j

theorem posDef_of_oriented [Fact (1 < Fintype.card ι)] {ρ : Finset ι → ℝ} (hρ : ∀ C, 0 < ρ C)
    (o : OrientedTimeTree ι) (ho : o.WellFormed) (htips : o.tips = Finset.univ) :
    Matrix.PosDef (OrientedTimeTree.bmCov ρ o) := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial]
    exact OrientedTimeTree.bmCov_symm ρ o j i
  have hq : star x ⬝ᵥ (Matrix.mulVec (OrientedTimeTree.bmCov ρ o) x)
      = OrientedTimeTree.bmQuad ρ o x := by
    simp only [star_trivial, dotProduct, mulVec, OrientedTimeTree.bmQuad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hq]
  cases o with
  | leaf i a =>
    exfalso
    have h1 := (Fact.out : 1 < Fintype.card ι)
    rw [← Finset.card_univ, ← htips] at h1
    simp [OrientedTimeTree.tips] at h1
  | node h l r =>
    obtain ⟨_, hl, hr, wl, wr⟩ := ho
    rw [OrientedTimeTree.quad_bmCov_node]
    have a2 : 0 ≤ ρ (l.tips) * (h - l.height) * (∑ i ∈ l.tips, x i) ^ 2 +
        OrientedTimeTree.bmQuad ρ l x :=
      add_nonneg (mul_nonneg (mul_nonneg (hρ _).le (by linarith)) (sq_nonneg _))
        (OrientedTimeTree.bmQuad_nonneg hρ x l wl)
    have a3 : 0 ≤ ρ (r.tips) * (h - r.height) * (∑ i ∈ r.tips, x i) ^ 2 +
        OrientedTimeTree.bmQuad ρ r x :=
      add_nonneg (mul_nonneg (mul_nonneg (hρ _).le (by linarith)) (sq_nonneg _))
        (OrientedTimeTree.bmQuad_nonneg hρ x r wr)
    by_contra hneg
    have e2 := OrientedTimeTree.eq_zero_of_bmQuad hρ x l wl h hl (by linarith)
    have e3 := OrientedTimeTree.eq_zero_of_bmQuad hρ x r wr h hr (by linarith)
    apply hx
    funext i
    have hi : i ∈ (OrientedTimeTree.node h l r).tips := htips ▸ Finset.mem_univ i
    simp only [OrientedTimeTree.tips, Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact e2 i hi
    · exact e3 i hi

/-- **The Brownian covariance is positive definite** for a tree with at least two tips, all of the
taxa: its quadratic form is `∑` over the branches of rate × length × (the sum of `x` over the tips
below)², and every tip's own branch has positive length. -/
theorem posDef_bmCovMat [Fact (1 < Fintype.card ι)] (t : FullTree ι)
    (v : Fin (numBranches ι) → PositiveReal) : (bmCovMat t v).PosDef := by
  have key : ∀ ρ : Finset ι → ℝ, (∀ C, 0 < ρ C) →
      Matrix.PosDef (TimeTree.bmCov ρ t.1) := by
    intro ρ hρ
    obtain ⟨o, ho, ht⟩ := exists_rep t.1
    have htips : o.tips = Finset.univ := by rw [← tips_mk o ho, ← ht]; exact t.2
    rw [ht]
    exact posDef_of_oriented hρ o ho htips
  have : Nonempty ι := Fintype.card_pos_iff.1 (by have := (Fact.out : 1 < Fintype.card ι); omega)
  exact key _ (branchRatesOf_pos v _)

theorem measurable_bmCovMat_entry {Φ : Type*} [MeasurableSpace Φ] {t : Φ → FullTree ι}
    (ht : Measurable t) {v : Φ → Fin (numBranches ι) → PositiveReal}
    (hv : ∀ i, Measurable fun φ => (v φ i : ℝ)) (i j : ι) :
    Measurable fun φ => bmCovMat (t φ) (v φ) i j := by
  have h := TimeTree.measurable_bmCov_param (ρ := fun φ K => branchRatesOf (v φ) K)
    (fun K C => measurable_vecRates hv K C) i j
  exact h.comp (measurable_id.prodMk (measurable_subtype_coe.comp ht))

/-! ### `PhyloBM(tree, branchRates, siteRates, rootValues)` -/

/-- The parameters: the tree, the branch rates, the site rates and the root values. -/
abbrev BMParams (ι : Type*) [Fintype ι] [LinearOrder ι] (m : ℕ) : Type _ :=
  FullTree ι × (Fin (numBranches ι) → PositiveReal) × (Fin m → PositiveReal) × (Fin m → ℝ)

variable {m : ℕ} [Fact (1 < Fintype.card ι)]

/-- The covariance of the traits at the site `k`: `siteRates[k]` times the tree covariance. -/
noncomputable def bmSiteCov (a : BMParams ι m) (k : Fin m) : {S : Matrix ι ι ℝ // S.PosDef} :=
  ⟨(a.2.2.1 k : ℝ) • bmCovMat a.1 a.2.1, (posDef_bmCovMat a.1 a.2.1).smul (a.2.2.1 k).2⟩

theorem measurable_bmSiteCov (k : Fin m) : Measurable fun a : BMParams ι m => bmSiteCov a k := by
  refine Measurable.subtype_mk ?_
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have hσ : Measurable fun a : BMParams ι m => (a.2.2.1 k : ℝ) :=
    measurable_subtype_coe.comp ((measurable_pi_apply k).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hC := measurable_bmCovMat_entry (t := fun a : BMParams ι m => a.1) measurable_fst
    (v := fun a => a.2.1) (fun b => measurable_subtype_coe.comp ((measurable_pi_apply b).comp
      (measurable_fst.comp measurable_snd))) i j
  exact hσ.mul hC

/-- The density of the traits at the site `k`. -/
noncomputable def bmSiteDens (a : BMParams ι m) (k : Fin m) (y : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (mvnPDFReal (fun _ => a.2.2.2 k) (bmSiteCov a k).1 y)

theorem measurable_bmSiteDens (k : Fin m) :
    Measurable fun p : BMParams ι m × (ι → ℝ) => bmSiteDens p.1 k p.2 := by
  have h0 : Measurable fun a : BMParams ι m => a.2.2.2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have h1 : Measurable fun a : BMParams ι m => (fun _ => a.2.2.2 k : ι → ℝ) :=
    measurable_pi_iff.2 fun _ => h0
  have hg : Measurable fun p : BMParams ι m × (ι → ℝ) =>
      (((fun _ => p.1.2.2.2 k : ι → ℝ), bmSiteCov p.1 k), p.2) :=
    ((h1.comp measurable_fst).prodMk ((measurable_bmSiteCov k).comp measurable_fst)).prodMk
      measurable_snd
  have hc : Measurable fun q : ((ι → ℝ) × {S : Matrix ι ι ℝ // S.PosDef}) × (ι → ℝ) =>
      mvnPDFReal q.1.1 q.1.2.1 q.2 := continuous_mvnPDFReal.measurable
  have h3 := ENNReal.measurable_ofReal.comp (hc.comp hg)
  exact h3

theorem measurable_bmSiteDens_right (a : BMParams ι m) (k : Fin m) :
    Measurable (bmSiteDens a k) := by
  have h : Measurable fun y : ι → ℝ => (a, y) := measurable_const.prodMk measurable_id
  have h2 := (measurable_bmSiteDens k).comp h
  exact h2

theorem lintegral_phyloBM (a : BMParams ι m) :
    ∫⁻ x : Fin m → ι → ℝ, ∏ k, bmSiteDens a k (x k) = 1 := by
  rw [show (volume : Measure (Fin m → ι → ℝ)) = Measure.pi fun _ => volume from rfl,
    lintegral_pi_prod_fintype volume (fun k => bmSiteDens a k) (measurable_bmSiteDens_right a)]
  exact Finset.prod_eq_one fun k _ => lintegral_mvnPDF _ (bmSiteCov a k).2

theorem measurable_phyloBMDens :
    Measurable (Function.uncurry fun (a : BMParams ι m) (x : Fin m → ι → ℝ) =>
      ∏ k, bmSiteDens a k (x k)) := by
  have hk : ∀ k : Fin m, Measurable fun p : BMParams ι m × (Fin m → ι → ℝ) =>
      bmSiteDens p.1 k (p.2 k) := fun k => by
    have h : Measurable fun p : BMParams ι m × (Fin m → ι → ℝ) => (p.1, p.2 k) :=
      measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
    have h2 := (measurable_bmSiteDens k).comp h
    exact h2
  have h3 := Finset.measurable_prod (s := Finset.univ)
    (f := fun k (p : BMParams ι m × (Fin m → ι → ℝ)) => bmSiteDens p.1 k (p.2 k)) fun k _ => hk k
  exact h3

/-- **PhyloSpec's `PhyloBM(tree, branchRates, siteRates, rootValues)`** on `m` sites: at each site
the traits of the tips are normal around the root value with covariance the site rate times the
Brownian covariance of the tree (`bmCovMat`), the sites independent. -/
@[phylospec "phylospec.distributions.continuous.PhyloBM" "tree,branchRates,siteRates,rootValues"
  ""]
noncomputable def phyloBM (m : ℕ) : PSDistribution (BMParams ι m) (Fin m → ι → ℝ) where
  ref := volume
  dens a x := ∏ k, bmSiteDens a k (x k)
  measurable_dens := measurable_phyloBMDens
  dens_ne_top _ _ := ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_phyloBM a⟩

/-- **Under `PhyloBM(tree = t, branchRates = v, siteRates = σ, rootValues = x₀)` the traits have
the density `∏_k N(x_k; x₀_k 𝟙, σ_k C)`**, `C` the Brownian covariance of `t` (`bmCovMat`). -/
@[phylospec_law phyloBM
  r"Brownian motion on the tree, independently at each of the $m$ sites: the trait at the site $k$
    starts at `rootValues`$_k$ at the root and, along the branch above the clade $C$ (the set of
    tips below the branch) of duration $d$, changes by a normal increment of mean $0$ and variance
    $\sigma_k r_C d$, $\sigma_k$ the site rate and $r_C$ the branch rate. The traits of the $n$
    tips at the site $k$ are then normal, of mean `rootValues`$_k$ at every tip and covariance
    $\sigma_k C$, where $C_{i j}$ is the sum of $r_C d$ over the branches above both $i$ and $j$,
    the length of the path from the root they share (`bmCovMat`). The branch rates are the vector
    `branchRates` of $2n - 2$ entries, read as for `PhyloCTMC(tree, qMatrix, branchRates)`
    (CODEPhylo/phylospec#211). Random: the traits, $m$ vectors of $n$ reals; given: the tree and the
    rates, which are positive, and the root values. The tree has at least two tips."
  r"Lebesgue measure on $\mathbb{R}^{m \times n}$."
  r"None: $C$ is positive definite (`posDef_bmCovMat`: $x^\top C x$ is the sum over the branches of
    $r_C d$ times the square of the sum of $x$ over the tips below, and the branch of every tip has
    positive length), so the density at each site is that of `MultivariateNormal`, which integrates
    to $1$ (`lintegral_mvnPDF`), and so does the product over the sites
    (`lintegral_pi_prod_fintype`). PhyloSpec leaves `rootValues` optional; this binding needs it."]
theorem phyloBM_law (a : BMParams ι m) :
    (phyloBM m).law a
      = volume.withDensity fun x => ∏ k, ENNReal.ofReal
          (mvnPDFReal (fun _ => a.2.2.2 k) ((a.2.2.1 k : ℝ) • bmCovMat a.1 a.2.1) (x k)) :=
  rfl

/-! ### Display -/

/-- `C_o(i, j)`: the Brownian covariance of the tips `i` and `j` in the oriented tree `o`, with the
branch rates `v` read on the clades `K` of the whole tree. -/
noncomputable def bmCovOf (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι))
    (o : OrientedTimeTree ι) (i j : ι) : ℝ :=
  OrientedTimeTree.bmCov (branchRatesOf v K) o i j

/-- `C_o`: the matrix of `bmCovOf v K o`. -/
noncomputable def bmMatOf (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι))
    (o : OrientedTimeTree ι) : Matrix ι ι ℝ :=
  fun i j => bmCovOf v K o i j

/-- **The density of `PhyloBM(tree, branchRates, siteRates, rootValues)`**, the tree given by an
oriented tree `o`: at each site the normal density of covariance `σ_k C_o`. -/
@[phylospec_display phyloBM]
theorem phyloBM_density (o : OrientedTimeTree ι) (ho : o.WellFormed)
    (htips : (TimeTree.mk o ho).tips = Finset.univ) (v : Fin (numBranches ι) → PositiveReal)
    (σ : Fin m → PositiveReal) (x₀ : Fin m → ℝ) (x : Fin m → ι → ℝ) :
    (phyloBM (ι := ι) m).dens (⟨TimeTree.mk o ho, htips⟩, v, σ, x₀) x
      = ∏ k, ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, (x k i - x₀ k) * invEntry (bmMatOf v o.clusters o) i j
            * (x k j - x₀ k)) / (2 * σ k))
          / Real.sqrt ((2 * Real.pi * σ k) ^ Fintype.card ι * (bmMatOf v o.clusters o).det)) := by
  show ∏ k, bmSiteDens _ k (x k) = _
  refine Finset.prod_congr rfl fun k _ => ?_
  have hC : bmCovMat ⟨TimeTree.mk o ho, htips⟩ v = bmMatOf v o.clusters o := rfl
  have hpd : (bmMatOf v o.clusters o).PosDef := hC ▸ posDef_bmCovMat _ v
  have hs : (0 : ℝ) < σ k := (σ k).2
  show ENNReal.ofReal (mvnPDFReal (fun _ => x₀ k) ((σ k : ℝ) • bmCovMat ⟨TimeTree.mk o ho, htips⟩ v)
    (x k)) = _
  have hinv : ((σ k : ℝ) • bmMatOf v o.clusters o)⁻¹ = (σ k : ℝ)⁻¹ • (bmMatOf v o.clusters o)⁻¹ := by
    have hu : IsUnit (bmMatOf v o.clusters o).det := isUnit_iff_ne_zero.2 hpd.det_pos.ne'
    refine Matrix.inv_eq_left_inv ?_
    simp [Matrix.nonsing_inv_mul _ hu, smul_smul, hs.ne']
  set M := bmMatOf v o.clusters o
  set c : ℝ := (σ k : ℝ) with hcdef
  have hq : ∑ i, ∑ j, (x k - fun _ => x₀ k : ι → ℝ) i * (c⁻¹ • M⁻¹) i j
      * (x k - fun _ => x₀ k : ι → ℝ) j
      = (∑ i, ∑ j, (x k i - x₀ k) * invEntry M i j * (x k j - x₀ k)) / c := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, invEntry, Pi.sub_apply]
    rw [div_eq_mul_inv]
    ring
  have he : -((∑ i, ∑ j, (x k i - x₀ k) * invEntry M i j * (x k j - x₀ k)) / c) / 2
      = -(∑ i, ∑ j, (x k i - x₀ k) * invEntry M i j * (x k j - x₀ k)) / (2 * c) := by
    rw [neg_div, neg_div, div_div, mul_comm c 2]
  have hd : (2 * Real.pi) ^ Fintype.card ι * (c ^ Fintype.card ι * M.det)
      = (2 * Real.pi * c) ^ Fintype.card ι * M.det := by
    rw [mul_pow]; ring
  rw [hC, mvnPDFReal, quadForm, Matrix.det_smul, hinv, hq, he, hd]

/-- A tip carries no branch of its own below it: its covariances are `0`. -/
@[phylospec_display phyloBM]
theorem phyloBM_leaf (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι)) (i : ι)
    (a : ℝ) (i' j' : ι) : bmCovOf v K (OrientedTimeTree.leaf i a) i' j' = 0 :=
  rfl

/-- **The covariance at a node**: tips on the same side share the branch above that side, of length
`r_C d`, and what they share below it. -/
@[phylospec_display phyloBM]
theorem phyloBM_node (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι)) (u : ℝ)
    (l r : OrientedTimeTree ι) (i j : ι) :
    bmCovOf v K (OrientedTimeTree.node u l r) i j
      = (if i ∈ l.tips ∧ j ∈ l.tips then
            branchRatesOf v K l.tips * (u - l.height) + bmCovOf v K l i j else 0)
        + (if i ∈ r.tips ∧ j ∈ r.tips then
            branchRatesOf v K r.tips * (u - r.height) + bmCovOf v K r i j else 0) :=
  rfl

end Spec

end PhyloLean
