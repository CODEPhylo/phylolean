import PhyloLean.Spec.Vector
import PhyloLean.Spec.PhyloCTMCBranchRates

/-!
# Clade covariances on a tree

The covariance of a Gaussian process on a tree whose branches carry independent increments:
`cladeCov w o i j` sums, over the branches above both tips `i` and `j`, the weight `w C h(parent)
h(C)` of the branch above the clade `C`. Brownian motion (`PhyloBM`) has the weight rate × length;
the Ornstein-Uhlenbeck process (`PhyloOU`) is a rescaling of the clade covariance with the weight
`(e^{-2α h(C)} - e^{-2α h(parent)}) / (2α)`.

With weights positive on every branch of positive length, the clade covariance of a tree whose tips
are all of at least two taxa is positive definite (`posDef_cladeCov`): its quadratic form is `∑`
over the branches of the weight times (the sum of `x` over the tips below)² (`quad_cladeCov_node`),
and every tip's own branch has positive length.

| Theorem | Statement |
|---|---|
| `Iso.cladeCov_eq` | the covariance does not depend on the orientation |
| `quad_cladeCov_node` | its quadratic form is the sum over the branches |
| `posDef_cladeCov`, `TimeTree.posDef_cladeCov` | it is positive definite for a tree with all of at least two taxa as tips |
| `TimeTree.measurable_cladeCov_param` | it is measurable jointly in the parameters and the tree |
| `TimeTree.measurable_height_param` | so is the height of the root |
-/

open MeasureTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [DecidableEq ι]

namespace OrientedTimeTree

/-- **The clade covariance** with the branch weights `w`: `cladeCov w o i j` is the sum, over the
branches of `o` above both tips `i` and `j`, of the weight `w C h(parent) h(C)` of the branch above
the clade `C`; `0` unless `i` and `j` are tips. -/
noncomputable def cladeCov (w : Finset ι → ℝ → ℝ → ℝ) : OrientedTimeTree ι → ι → ι → ℝ
  | leaf _ _, _, _ => 0
  | node h l r, i, j =>
    (if i ∈ tips l ∧ j ∈ tips l then w (tips l) h (height l) + cladeCov w l i j else 0) +
    (if i ∈ tips r ∧ j ∈ tips r then w (tips r) h (height r) + cladeCov w r i j else 0)

theorem Iso.cladeCov_eq (w : Finset ι → ℝ → ℝ → ℝ) {t t' : OrientedTimeTree ι} (h : Iso t t') :
    cladeCov w t' = cladeCov w t := by
  induction h with
  | leaf i s => rfl
  | node k hl hr ihl ihr =>
    funext i j
    simp only [cladeCov, hl.tips_eq, hr.tips_eq, hl.height_eq, hr.height_eq, ihl, ihr]
  | swap k hl hr ihl ihr =>
    funext i j
    simp only [cladeCov, hl.tips_eq, hr.tips_eq, hl.height_eq, hr.height_eq, ihl, ihr]
    ring

theorem cladeCov_eq_zero (w : Finset ι → ℝ → ℝ → ℝ) :
    ∀ (o : OrientedTimeTree ι) {i j : ι}, ¬ (i ∈ tips o ∧ j ∈ tips o) → cladeCov w o i j = 0
  | leaf _ _, _, _, _ => rfl
  | node h l r, i, j, hij => by
    have hl : ¬ (i ∈ tips l ∧ j ∈ tips l) := fun h' => hij ⟨by simp [tips, h'.1], by simp [tips, h'.2]⟩
    have hr : ¬ (i ∈ tips r ∧ j ∈ tips r) := fun h' => hij ⟨by simp [tips, h'.1], by simp [tips, h'.2]⟩
    simp [cladeCov, hl, hr]

theorem cladeCov_symm (w : Finset ι → ℝ → ℝ → ℝ) : ∀ (o : OrientedTimeTree ι) (i j : ι),
    cladeCov w o i j = cladeCov w o j i
  | leaf _ _, _, _ => rfl
  | node h l r, i, j => by
    simp only [cladeCov, cladeCov_symm w l i j, cladeCov_symm w r i j, and_comm]

theorem measurable_cladeCov_ofShape_param {Φ : Type*} [MeasurableSpace Φ]
    {w : Φ → Finset ι → ℝ → ℝ → ℝ} (hw : ∀ C, Measurable fun p : Φ × ℝ × ℝ => w p.1 C p.2.1 p.2.2) :
    ∀ (σ : Shape ι) (i j : ι), Measurable fun z : Φ × Gen ι => cladeCov (w z.1) (ofShape σ z.2) i j
  | .leaf _, _, _ => measurable_const
  | .node l r, i, j => by
    have hb : ∀ τ : Shape ι, Measurable fun z : Φ × Gen ι =>
        w z.1 τ.tips (z.2 l.someTip r.someTip) (height (ofShape τ z.2)) := fun τ =>
      (hw τ.tips).comp (measurable_fst.prodMk (((measurable_entry' _ _).comp measurable_snd).prodMk
        ((measurable_height_ofShape τ).comp measurable_snd)))
    have hl := measurable_cladeCov_ofShape_param hw l i j
    have hr := measurable_cladeCov_ofShape_param hw r i j
    by_cases h1 : i ∈ l.tips ∧ j ∈ l.tips <;> by_cases h2 : i ∈ r.tips ∧ j ∈ r.tips <;>
      simp only [ofShape, cladeCov, tips_ofShape, h1, h2, if_true, if_false, add_zero, zero_add,
        and_self] <;>
      first
      | exact ((hb l).add hl).add ((hb r).add hr)
      | exact (hb l).add hl
      | exact (hb r).add hr
      | exact measurable_const

section Quad

variable [Fintype ι]

/-- The quadratic form `xᵀ C x` of the clade covariance. -/
noncomputable def cladeQuad (w : Finset ι → ℝ → ℝ → ℝ) (o : OrientedTimeTree ι) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * cladeCov w o i j * x j

theorem cladeQuad_leaf (w : Finset ι → ℝ → ℝ → ℝ) (i : ι) (a : ℝ) (x : ι → ℝ) :
    cladeQuad w (leaf i a) x = 0 := by
  simp [cladeQuad, cladeCov]

/-- **The quadratic form at a node**: the branch above each child contributes its weight times the
square of the sum of `x` over the tips below it. -/
theorem quad_cladeCov_node (w : Finset ι → ℝ → ℝ → ℝ) (h : ℝ) (l r : OrientedTimeTree ι)
    (x : ι → ℝ) :
    cladeQuad w (node h l r) x
      = w (tips l) h (height l) * (∑ i ∈ tips l, x i) ^ 2 + cladeQuad w l x
        + (w (tips r) h (height r) * (∑ i ∈ tips r, x i) ^ 2 + cladeQuad w r x) := by
  have part : ∀ (t : OrientedTimeTree ι) (c : ℝ), ∑ i, ∑ j, x i *
      (if i ∈ tips t ∧ j ∈ tips t then c + cladeCov w t i j else 0) * x j
      = c * (∑ i ∈ tips t, x i) ^ 2 + cladeQuad w t x := by
    intro t c
    have e : ∀ i j, x i * (if i ∈ tips t ∧ j ∈ tips t then c + cladeCov w t i j else 0) * x j
        = c * ((if i ∈ tips t then x i else 0) * (if j ∈ tips t then x j else 0))
          + x i * cladeCov w t i j * x j := by
      intro i j
      by_cases hi : i ∈ tips t <;> by_cases hj : j ∈ tips t
      · simp [hi, hj]; ring
      all_goals simp [hi, hj, cladeCov_eq_zero w t (by tauto : ¬ (i ∈ tips t ∧ j ∈ tips t))]
    simp_rw [e, Finset.sum_add_distrib]
    have ha : ∑ i, (if i ∈ tips t then x i else 0) = ∑ i ∈ tips t, x i := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hA : ∑ i, ∑ j, c * ((if i ∈ tips t then x i else 0) * (if j ∈ tips t then x j else 0))
        = c * (∑ i ∈ tips t, x i) ^ 2 := by
      rw [sq, ← ha, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hA]
    rfl
  rw [cladeQuad]
  simp only [cladeCov, mul_add, add_mul, Finset.sum_add_distrib]
  rw [part l, part r]

variable {w : Finset ι → ℝ → ℝ → ℝ} (hw : ∀ C hp hc, hc < hp → 0 < w C hp hc)
include hw

theorem branch_nonneg (x : ι → ℝ) (C : Finset ι) {hp hc : ℝ} (h : hc < hp) :
    0 ≤ w C hp hc * (∑ i ∈ C, x i) ^ 2 :=
  mul_nonneg (hw C hp hc h).le (sq_nonneg _)

theorem cladeQuad_nonneg (x : ι → ℝ) :
    ∀ o : OrientedTimeTree ι, o.WellFormed → 0 ≤ cladeQuad w o x
  | leaf i a, _ => (cladeQuad_leaf w i a x).ge
  | node h l r, ⟨_, hl, hr, wl, wr⟩ => by
    rw [quad_cladeCov_node]
    have := cladeQuad_nonneg x l wl
    have := cladeQuad_nonneg x r wr
    have := branch_nonneg hw x (tips l) hl
    have := branch_nonneg hw x (tips r) hr
    linarith

/-- If the branch above `o` (to a parent at the height `H`) together with `o` contributes nothing
to the quadratic form, then `x` vanishes on the tips of `o`. -/
theorem eq_zero_of_cladeQuad (x : ι → ℝ) :
    ∀ o : OrientedTimeTree ι, o.WellFormed → ∀ H, height o < H →
      w (tips o) H (height o) * (∑ i ∈ tips o, x i) ^ 2 + cladeQuad w o x = 0 →
        ∀ i ∈ tips o, x i = 0
  | leaf j a, _, H, hH, h0, i, hi => by
    simp only [tips, Finset.mem_singleton] at hi
    subst hi
    simp only [tips, height, Finset.sum_singleton, cladeQuad_leaf, add_zero] at h0 hH
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      ((mul_eq_zero.1 h0).resolve_left (hw _ _ _ hH).ne')
  | node h l r, ⟨_, hl, hr, wl, wr⟩, H, hH, h0, i, hi => by
    have hh : height (node h l r) = h := rfl
    rw [hh] at hH h0
    rw [quad_cladeCov_node] at h0
    have a1 := branch_nonneg hw x (tips (node h l r)) hH
    have a2 := add_nonneg (branch_nonneg hw x (tips l) hl) (cladeQuad_nonneg hw x l wl)
    have a3 := add_nonneg (branch_nonneg hw x (tips r) hr) (cladeQuad_nonneg hw x r wr)
    simp only [tips, Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact eq_zero_of_cladeQuad x l wl h hl (by linarith) i hi
    · exact eq_zero_of_cladeQuad x r wr h hr (by linarith) i hi

/-- **The clade covariance is positive definite** for a tree with at least two tips, all of the
taxa, when the weights are positive on the branches of positive length. -/
theorem posDef_cladeCov (hn : 1 < Fintype.card ι) (o : OrientedTimeTree ι) (ho : o.WellFormed)
    (htips : o.tips = Finset.univ) : Matrix.PosDef (cladeCov w o) := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial]
    exact cladeCov_symm w o j i
  have hq : star x ⬝ᵥ (Matrix.mulVec (cladeCov w o) x) = cladeQuad w o x := by
    simp only [star_trivial, dotProduct, mulVec, cladeQuad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hq]
  cases o with
  | leaf i a =>
    exfalso
    rw [← Finset.card_univ, ← htips] at hn
    simp [tips] at hn
  | node h l r =>
    obtain ⟨_, hl, hr, wl, wr⟩ := ho
    rw [quad_cladeCov_node]
    have a2 := add_nonneg (branch_nonneg hw x (tips l) hl) (cladeQuad_nonneg hw x l wl)
    have a3 := add_nonneg (branch_nonneg hw x (tips r) hr) (cladeQuad_nonneg hw x r wr)
    by_contra hneg
    have e2 := eq_zero_of_cladeQuad hw x l wl h hl (by linarith)
    have e3 := eq_zero_of_cladeQuad hw x r wr h hr (by linarith)
    apply hx
    funext i
    have hi : i ∈ (node h l r).tips := htips ▸ Finset.mem_univ i
    simp only [tips, Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact e2 i hi
    · exact e3 i hi

end Quad

end OrientedTimeTree

namespace TimeTree

open OrientedTimeTree

/-- The clade covariance of a time-tree (`OrientedTimeTree.cladeCov` of any orientation). -/
noncomputable def cladeCov (w : Finset ι → ℝ → ℝ → ℝ) : TimeTree ι → ι → ι → ℝ :=
  Quotient.lift (fun a => OrientedTimeTree.cladeCov w a.1)
    fun _ _ (h : OrientedTimeTree.Iso _ _) => h.cladeCov_eq w |>.symm

theorem cladeCov_mk (w : Finset ι → ℝ → ℝ → ℝ) (o : OrientedTimeTree ι) (ho : o.WellFormed) :
    cladeCov w (mk o ho) = OrientedTimeTree.cladeCov w o := rfl

/-- **The clade covariance of a time-tree with all of at least two taxa as tips is positive
definite**, for weights positive on the branches of positive length. -/
theorem posDef_cladeCov [Fintype ι] (hn : 1 < Fintype.card ι) {w : Finset ι → ℝ → ℝ → ℝ}
    (hw : ∀ C hp hc, hc < hp → 0 < w C hp hc) (t : TimeTree ι) (ht : t.tips = Finset.univ) :
    Matrix.PosDef (cladeCov w t) := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  exact OrientedTimeTree.posDef_cladeCov hw hn o ho ht

/-- A function of the tree read off its shape and its matrix of heights is measurable jointly in
the parameters and the tree. -/
theorem measurable_of_shape [Countable ι] {Φ : Type*} [MeasurableSpace Φ]
    {F : Φ → Finset (Finset ι) → OrientedTimeTree ι → ℝ}
    (hF : ∀ σ : Shape ι, Measurable fun z : Φ × Gen ι => F z.1 σ.clusters (ofShape σ z.2))
    {f : Φ → TimeTree ι → ℝ} (hf : ∀ φ o (ho : o.WellFormed), f φ (mk o ho) = F φ o.clusters o) :
    Measurable fun z : Φ × TimeTree ι => f z.1 z.2 := by
  have hG : Measurable fun z : Φ × TimeTree ι => (z.1, toGen z.2) :=
    measurable_fst.prodMk (measurable_toGen.comp measurable_snd)
  intro B hB
  have e : (fun z : Φ × TimeTree ι => f z.1 z.2) ⁻¹' B
      = ⋃ σ : Shape ι, (Prod.snd ⁻¹' shapeSet σ) ∩ (fun z : Φ × TimeTree ι => (z.1, toGen z.2)) ⁻¹'
          {u | F u.1 σ.clusters (ofShape σ u.2) ∈ B} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hzB
      obtain ⟨o, ho, hz⟩ := exists_rep z.2
      have hσ : z.2 ∈ shapeSet (shape o) := hz ▸ mem_shapeSet_shape ho
      refine ⟨shape o, hσ, ?_⟩
      have h := eq_mk_ofShape hσ
      rw [h, hf, clusters_ofShape] at hzB
      exact hzB
    · rintro ⟨σ, hσ, hzB⟩
      rw [eq_mk_ofShape hσ, hf, clusters_ofShape]
      exact hzB
  rw [e]
  exact MeasurableSet.iUnion fun σ =>
    (measurable_snd (measurableSet_shapeSet σ)).inter (hG ((hF σ) hB))

/-- **The clade covariance is measurable jointly in the parameters and the tree**, when the weights
depend measurably on the parameters and the heights, and on the tree only through its clades. -/
theorem measurable_cladeCov_param [Countable ι] {Φ : Type*} [MeasurableSpace Φ]
    {w : Φ → Finset (Finset ι) → Finset ι → ℝ → ℝ → ℝ}
    (hw : ∀ K C, Measurable fun p : Φ × ℝ × ℝ => w p.1 K C p.2.1 p.2.2) (i j : ι) :
    Measurable fun z : Φ × TimeTree ι => cladeCov (w z.1 (clusters z.2)) z.2 i j :=
  measurable_of_shape (F := fun φ K o => OrientedTimeTree.cladeCov (w φ K) o i j)
    (f := fun φ t => cladeCov (w φ (clusters t)) t i j)
    (fun σ => measurable_cladeCov_ofShape_param (w := fun φ => w φ σ.clusters)
      (fun C => hw σ.clusters C) σ i j)
    (fun _ _ _ => rfl)

/-- The height of the root is measurable. -/
theorem measurable_height [Countable ι] : Measurable (TimeTree.height (ι := ι)) := by
  have h := measurable_of_shape (ι := ι) (Φ := Unit)
    (F := fun _ _ (o : OrientedTimeTree ι) => OrientedTimeTree.height o)
    (fun σ => (measurable_height_ofShape σ).comp measurable_snd)
    (f := fun _ (t : TimeTree ι) => TimeTree.height t) (fun _ _ _ => rfl)
  exact h.comp (measurable_const (a := ()).prodMk measurable_id)

end TimeTree

end PhyloLean
