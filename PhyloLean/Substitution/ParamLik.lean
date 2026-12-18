import PhyloLean.Substitution.Posterior
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The likelihood as a function of the model parameters

A substitution model given by parameters `φ` in a measurable space `Φ`: a rate matrix `Q φ` and a
root distribution `π φ`, each entry measurable in `φ`. The transition matrices `exp(tQ)` are
continuous jointly in `Q` and `t`, so the likelihood of an alignment is measurable jointly in the
parameters and the time-tree, through the same decomposition of tree space by shapes as for fixed
parameters.

| Theorem | Statement |
|---|---|
| `continuous_transition_joint` | `(Q, t) ↦ exp(tQ)` is continuous |
| `measurable_transition_param` | the entries of `exp(t Q φ)` are measurable in `(φ, t)` |
| `TimeTree.measurable_likelihood_param` | **the likelihood is measurable jointly in the parameters and the tree** |
| `measurable_seqLik_param` | so is the likelihood of an alignment |
-/

open MeasureTheory Matrix NormedSpace Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {S : Type*} [Fintype S] [DecidableEq S] {Φ : Type*} [MeasurableSpace Φ]

/-- **The transition matrices are continuous jointly in the rate matrix and the time.** -/
theorem continuous_transition_joint :
    Continuous fun p : Matrix S S ℝ × ℝ => transition p.1 p.2 := by
  open scoped Norms.Operator in
  exact NormedSpace.exp_continuous.comp (continuous_snd.smul continuous_fst)

/-- The entries of `exp(tQ)` are measurable jointly in the entries of `Q` and in `t`. -/
theorem measurable_transition_of (i j : S) :
    Measurable fun p : (S → S → ℝ) × ℝ => transition (Matrix.of p.1) p.2 i j :=
  ((continuous_apply j).comp ((continuous_apply i).comp
    (continuous_transition_joint.comp (continuous_fst.prodMk continuous_snd)))).measurable

/-- The entries of `exp(t Q φ)` are measurable jointly in the parameters and the time, when the
entries of `Q φ` are measurable in `φ`. -/
theorem measurable_transition_param {Q : Φ → Matrix S S ℝ}
    (hQ : ∀ i j, Measurable fun φ => Q φ i j) {X : Type*} [MeasurableSpace X] {f : X → Φ}
    (hf : Measurable f) {τ : X → ℝ} (hτ : Measurable τ) (i j : S) :
    Measurable fun x => transition (Q (f x)) (τ x) i j := by
  have hQm : Measurable fun φ => (Matrix.of.symm (Q φ) : S → S → ℝ) :=
    measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => hQ a b
  have h := (measurable_transition_of i j).comp ((hQm.comp hf).prodMk hτ)
  have e : ((fun p : (S → S → ℝ) × ℝ => transition (Matrix.of p.1) p.2 i j) ∘
      fun x => ((Matrix.of.symm (Q (f x)) : S → S → ℝ), τ x))
      = fun x => transition (Q (f x)) (τ x) i j := by
    funext x
    exact congrArg (fun M => transition M (τ x) i j) (Matrix.of.apply_symm_apply (Q (f x)))
  rw [← e]
  exact h

namespace OrientedTimeTree

variable {ι : Type*}

/-- The partial likelihoods of `ofShape σ G` are measurable jointly in the parameters and `G`. -/
theorem measurable_partialLik_ofShape_param {Q : Φ → Matrix S S ℝ}
    (hQ : ∀ i j, Measurable fun φ => Q φ i j) (y : ι → S → ℝ) :
    ∀ (σ : Shape ι) (s : S),
      Measurable fun z : Φ × Gen ι => partialLik (Q z.1) y (ofShape σ z.2) s
  | .leaf _, _ => measurable_const
  | .node l r, s => by
    simp only [ofShape, partialLik]
    have hb : ∀ τ : Shape ι, ∀ s', Measurable fun z : Φ × Gen ι =>
        transition (Q z.1) (z.2 l.someTip r.someTip - height (ofShape τ z.2)) s s' := fun τ s' =>
      measurable_transition_param hQ measurable_fst
        (((measurable_entry' _ _).comp measurable_snd).sub
          ((measurable_height_ofShape τ).comp measurable_snd)) s s'
    exact (Finset.measurable_sum _ fun s' _ =>
        (hb l s').mul (measurable_partialLik_ofShape_param hQ y l s')).mul
      (Finset.measurable_sum _ fun s' _ =>
        (hb r s').mul (measurable_partialLik_ofShape_param hQ y r s'))

end OrientedTimeTree

namespace TimeTree

open OrientedTimeTree

variable {ι : Type*} [DecidableEq ι] [Countable ι]

/-- **The likelihood is measurable jointly in the parameters and the time-tree.** -/
theorem measurable_likelihood_param {Q : Φ → Matrix S S ℝ}
    (hQ : ∀ i j, Measurable fun φ => Q φ i j) {π : Φ → S → ℝ} (hπ : ∀ s, Measurable fun φ => π φ s)
    (y : ι → S → ℝ) :
    Measurable fun z : Φ × TimeTree ι => likelihood (Q z.1) (π z.1) y z.2 := by
  have hg : ∀ σ : Shape ι, Measurable fun z : Φ × Gen ι =>
      OrientedTimeTree.likelihood (Q z.1) (π z.1) y (ofShape σ z.2) := fun σ =>
    Finset.measurable_sum _ fun s _ =>
      ((hπ s).comp measurable_fst).mul (measurable_partialLik_ofShape_param hQ y σ s)
  have hG : Measurable fun z : Φ × TimeTree ι => (z.1, toGen z.2) :=
    measurable_fst.prodMk (measurable_toGen.comp measurable_snd)
  intro B hB
  have e : (fun z : Φ × TimeTree ι => likelihood (Q z.1) (π z.1) y z.2) ⁻¹' B
      = ⋃ σ : Shape ι, (Prod.snd ⁻¹' shapeSet σ) ∩ (fun z : Φ × TimeTree ι => (z.1, toGen z.2)) ⁻¹'
          {w | OrientedTimeTree.likelihood (Q w.1) (π w.1) y (ofShape σ w.2) ∈ B} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hzB
      obtain ⟨o, ho, hz⟩ := exists_rep z.2
      refine ⟨shape o, hz ▸ mem_shapeSet_shape ho, ?_⟩
      have h := eq_mk_ofShape (hz ▸ mem_shapeSet_shape ho)
      rw [h, likelihood_mk] at hzB
      exact hzB
    · rintro ⟨σ, hσ, hzB⟩
      rw [eq_mk_ofShape hσ, likelihood_mk]
      exact hzB
  rw [e]
  exact MeasurableSet.iUnion fun σ =>
    (measurable_snd (measurableSet_shapeSet σ)).inter (hG ((hg σ) hB))

end TimeTree

/-- **The likelihood of an alignment is measurable jointly in the parameters and the tree.** -/
theorem measurable_seqLik_param {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {Q : Φ → Matrix S S ℝ} (hQ : ∀ i j, Measurable fun φ => Q φ i j) {π : Φ → S → ℝ}
    (hπ : ∀ s, Measurable fun φ => π φ s) (x : Fin m → ι → S) :
    Measurable fun z : Φ × TimeTree ι => seqLik (Q z.1) (π z.1) x z.2 :=
  ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun _ _ =>
    TimeTree.measurable_likelihood_param hQ hπ _)

end PhyloLean
