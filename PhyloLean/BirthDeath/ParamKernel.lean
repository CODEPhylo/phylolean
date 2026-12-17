import PhyloLean.BirthDeath.Prior
import PhyloLean.Probability.DensityKernel
import PhyloLean.Substitution.JointPosterior

/-!
# The birth-death prior as a kernel in its parameters

With birth rate `b φ`, death rate `d φ`, sampling probability `ρ φ` and time of origin `T φ` given by
parameters `φ` in a measurable space `Φ`, the birth-death prior is a Markov kernel from `Φ` to
time-trees: the reference measure `refMeasure 0` with the density `iidDens (bdDepth ...)`, which is
measurable jointly in the parameters and the tree. With a prior on the parameters of density `g`
on `ν`, the joint prior has the density `g φ · bdDens φ t` on `ν × refMeasure 0`, and the joint
posterior given an alignment is that times the likelihood, over the evidence: the model of a
Bayesian phylogenetics program with a birth-death tree prior.

| Object | Meaning |
|---|---|
| `bdDens b d ρ T φ t` | the density of the birth-death prior at the parameters `φ` and the tree `t` |
| `bdKernel b d ρ T` | the kernel `φ ↦ bdPrior (b φ) (d φ) (ρ φ) (T φ)` |

| Theorem | Statement |
|---|---|
| `continuous_bdF_param` | `bdF` is continuous jointly in `(b, d, ρ, t)` |
| `measurable_bdDens` | the density is measurable jointly in the parameters and the tree |
| `bdKernel_apply` | **at `φ` the kernel is the birth-death prior** |
| `isMarkovKernel_bdKernel` | it is a Markov kernel when `ρ φ b φ > 0` and `T φ > 0` |
| `compProd_bdKernel_eq_withDensity` | **the joint prior is `ν × refMeasure 0` with density `g φ · bdDens φ t`** |
| `posterior_densKernel_eq_withDensity` | for any prior with a density in its parameters, the joint posterior is `ν × μ` with density `g · D · lik / Z` |
| `jointPosterior_bd_eq_withDensity` | **the joint posterior of the parameters and the tree under a birth-death prior** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### Measurability in the parameters -/

/-- `bdF` is continuous jointly in the birth rate, the death rate, the sampling probability and
the time. -/
theorem continuous_bdF_param :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => bdF p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold bdF
  have hI : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      ∫ s in (0 : ℝ)..p.2.2.2, Real.exp ((p.1 - p.2.1) * s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ × ℝ × ℝ) (s : ℝ) => Real.exp ((p.1 - p.2.1) * s))
      (by fun_prop) (by fun_prop)
  fun_prop

theorem measurable_bdDepth_param :
    Measurable fun q : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
      bdDepth q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 := by
  have hF : Measurable fun q : (ℝ × ℝ × ℝ × ℝ) × ℝ => bdF q.1.1 q.1.2.1 q.1.2.2.1 q.2 :=
    (continuous_bdF_param.comp (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
      (continuous_fst.snd.snd.fst.prodMk continuous_snd)))).measurable
  have hFT : Measurable fun q : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
      bdF q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 :=
    (continuous_bdF_param.comp continuous_fst).measurable
  have hF' : Measurable fun q : (ℝ × ℝ × ℝ × ℝ) × ℝ => bdF' q.1.1 q.1.2.1 q.1.2.2.1 q.2 :=
    ((continuous_fst.snd.snd.fst.mul continuous_fst.fst).mul (Real.continuous_exp.comp
      ((continuous_fst.fst.sub continuous_fst.snd.fst).mul continuous_snd))).measurable
  have hS : MeasurableSet {q : (ℝ × ℝ × ℝ × ℝ) × ℝ | 0 < q.2 ∧ q.2 < q.1.2.2.2} :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.snd.snd.snd)
  have e : (fun q : (ℝ × ℝ × ℝ × ℝ) × ℝ => bdDepth q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
      = {q : (ℝ × ℝ × ℝ × ℝ) × ℝ | 0 < q.2 ∧ q.2 < q.1.2.2.2}.indicator fun q =>
          ENNReal.ofReal (bdF' q.1.1 q.1.2.1 q.1.2.2.1 q.2 / bdF q.1.1 q.1.2.1 q.1.2.2.1 q.2 ^ 2
            / (1 - 1 / bdF q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2)) := by
    funext q
    simp only [bdDepth, Set.indicator, mem_Ioo, mem_ofPred_eq]
  rw [e]
  exact (ENNReal.measurable_ofReal.comp ((hF'.div (hF.pow_const 2)).div
    (measurable_const.sub (measurable_const.div hFT)))).indicator hS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : Type*} [MeasurableSpace Φ]

/-- `iidDens` is measurable jointly in a parameter of the height density and the tree. -/
theorem measurable_iidDens_param {f : Φ → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun z : Φ × TimeTree ι => iidDens (f z.1) z.2 := by
  classical
  set n := Fintype.card ι - 1
  have hG : Measurable fun q : Φ × (Fin n → ℝ) =>
      {q : Φ × (Fin n → ℝ) | q.2 ∈ posIncr n}.indicator
        (fun q => iidConst ι * ∏ j, f q.1 (q.2 j)) q :=
    (measurable_const.mul (Finset.measurable_prod _ fun j _ => hf.comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))).indicator
      (measurable_snd (measurableSet_posIncr n))
  unfold iidDens rankTreeDens
  refine Finset.measurable_sum _ fun r _ => Measurable.ite ?_ ?_ measurable_const
  · exact measurable_snd (TimeTree.measurable_toGen (measurableSet_rankedOfGen_eq_some r.1))
  · have := hG.comp (measurable_fst.prodMk
      ((measurable_rankHeights (ι := ι) n).comp (TimeTree.measurable_toGen.comp measurable_snd)))
    convert this using 1
    funext z
    simp [Set.indicator, Function.comp]
    rfl

theorem iidConst_ne_top [Nonempty ι] : iidConst ι ≠ ∞ := by
  have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
  exact ENNReal.div_ne_top (by simp) (by simp [Fintype.card_ne_zero])

theorem iidDens_ne_top [Nonempty ι] {f : ℝ → ℝ≥0∞} (hf : ∀ x, f x ≠ ∞) (t : TimeTree ι) :
    iidDens f t ≠ ∞ := by
  unfold iidDens rankTreeDens
  refine ENNReal.sum_ne_top.2 fun r _ => ?_
  split_ifs
  · dsimp only
    by_cases h : rankHeights t.toGen (Fintype.card ι - 1) ∈ posIncr (Fintype.card ι - 1)
    · rw [Set.indicator_of_mem h]
      exact ENNReal.mul_ne_top iidConst_ne_top (ENNReal.prod_ne_top fun j _ => hf _)
    · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top
  · exact ENNReal.zero_ne_top

theorem bdDepth_ne_top (b d ρ T x : ℝ) : bdDepth b d ρ T x ≠ ∞ := by
  unfold bdDepth
  by_cases h : x ∈ Ioo 0 T
  · rw [Set.indicator_of_mem h]; exact ENNReal.ofReal_ne_top
  · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top

/-! ### The kernel -/

variable [Nonempty ι] (b d ρ T : Φ → ℝ)

instance (s : ι → ℝ) : SFinite (refMeasure s) :=
  (inferInstance : SFinite (Measure.sum fun r : RankedTrees ι =>
    ((volume : Measure (Fin (Fintype.card ι - 1) → ℝ)).restrict (validHeights s r.1)).map
      (treeOfHeights s r.1)))

/-- The density of the birth-death prior at the parameters `φ` and the tree `t`. -/
noncomputable def bdDens (φ : Φ) (t : TimeTree ι) : ℝ≥0∞ :=
  iidDens (bdDepth (b φ) (d φ) (ρ φ) (T φ)) t

variable {b d ρ T}

theorem measurable_bdDens (hb : Measurable b) (hd : Measurable d) (hρ : Measurable ρ)
    (hT : Measurable T) : Measurable (Function.uncurry (bdDens (ι := ι) b d ρ T)) := by
  have hP : Measurable fun q : Φ × ℝ => ((b q.1, d q.1, ρ q.1, T q.1), q.2) :=
    ((hb.comp measurable_fst).prodMk ((hd.comp measurable_fst).prodMk
      ((hρ.comp measurable_fst).prodMk (hT.comp measurable_fst)))).prodMk measurable_snd
  have h2 := measurable_bdDepth_param.comp hP
  have hf : Measurable (Function.uncurry fun φ x => bdDepth (b φ) (d φ) (ρ φ) (T φ) x) := h2
  have h3 := measurable_iidDens_param (ι := ι) hf
  exact h3

theorem bdDens_ne_top (φ : Φ) (t : TimeTree ι) : bdDens b d ρ T φ t ≠ ∞ :=
  iidDens_ne_top (bdDepth_ne_top _ _ _ _) t

/-- **The birth-death prior as a kernel in its parameters.** -/
noncomputable def bdKernel (b d ρ T : Φ → ℝ) : Kernel Φ (TimeTree ι) :=
  densKernel (refMeasure fun _ : ι => (0 : ℝ)) (bdDens b d ρ T)

instance : Fact (∀ φ (t : TimeTree ι), bdDens b d ρ T φ t ≠ ∞) := ⟨bdDens_ne_top⟩

instance isSFiniteKernel_bdKernel : IsSFiniteKernel (bdKernel (ι := ι) b d ρ T) :=
  isSFiniteKernel_densKernel

/-- **At each parameter the kernel is the birth-death prior.** -/
theorem bdKernel_apply (hb : Measurable b) (hd : Measurable d) (hρ : Measurable ρ)
    (hT : Measurable T) (φ : Φ) :
    bdKernel (ι := ι) b d ρ T φ = bdPrior (b φ) (d φ) (ρ φ) (T φ) :=
  densKernel_apply (measurable_bdDens hb hd hρ hT) φ

/-- The kernel is Markov when every parameter has `ρ b > 0` and `T > 0`. -/
theorem isMarkovKernel_bdKernel (hb : Measurable b) (hd : Measurable d) (hρ : Measurable ρ)
    (hT : Measurable T) (hρb : ∀ φ, 0 < ρ φ * b φ) (hT0 : ∀ φ, 0 < T φ) :
    IsMarkovKernel (bdKernel (ι := ι) b d ρ T) :=
  isMarkovKernel_densKernel (measurable_bdDens hb hd hρ hT) fun φ =>
    isProbabilityMeasure_bdPrior (hρb φ) (hT0 φ)

/-- **The joint prior of the parameters and the tree.** If the prior on the parameters is `ν`
with density `g`, the joint prior is `ν × refMeasure 0` with the density `g φ · bdDens φ t`. -/
theorem compProd_bdKernel_eq_withDensity (hb : Measurable b) (hd : Measurable d)
    (hρ : Measurable ρ) (hT : Measurable T) {ν : Measure Φ} [SFinite ν] {g : Φ → ℝ≥0∞}
    (hg : Measurable g) :
    ν.withDensity g ⊗ₘ bdKernel (ι := ι) b d ρ T
      = (ν.prod (refMeasure fun _ : ι => (0 : ℝ))).withDensity
          fun z => g z.1 * bdDens b d ρ T z.1 z.2 :=
  compProd_densKernel_eq_withDensity bdDens_ne_top hg (measurable_bdDens hb hd hρ hT)

/-! ### The joint posterior -/

section Posterior

variable {X D : Type*} [MeasurableSpace X] [MeasurableSpace D] [MeasurableSingletonClass D]
  [Fintype D]

/-- **The joint posterior for a prior with a density in its parameters**: `ν × μ` with the density
`g φ · D φ y · lik x (φ, y)` over the evidence. -/
theorem posterior_densKernel_eq_withDensity {μ : Measure X} [SFinite μ]
    {Dn : Φ → X → ℝ≥0∞} (hDf : ∀ φ y, Dn φ y ≠ ∞) (hD : Measurable (Function.uncurry Dn))
    {ν : Measure Φ} [SFinite ν] {g : Φ → ℝ≥0∞} (hg : Measurable g)
    {lik : D → Φ × X → ℝ≥0∞} {x : D} (hlik : Measurable (lik x)) :
    posterior (ν.withDensity g ⊗ₘ densKernel μ Dn) lik x
      = (ν.prod μ).withDensity fun z =>
          (evidence (ν.withDensity g ⊗ₘ densKernel μ Dn) lik x)⁻¹ *
            (g z.1 * Dn z.1 z.2 * lik x z) :=
  posterior_eq_withDensity (compProd_densKernel_eq_withDensity hDf hg hD)
    ((hg.comp measurable_fst).mul hD) hlik

end Posterior

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **The joint posterior of the parameters and the tree under a birth-death prior**:
`ν × refMeasure 0` with the density `g φ · bdDens φ t · seqLik (Q φ) (π φ) x t` over the
evidence. -/
theorem jointPosterior_bd_eq_withDensity {m : ℕ} (hb : Measurable b) (hd : Measurable d)
    (hρ : Measurable ρ) (hT : Measurable T) {ν : Measure Φ} [SFinite ν] {g : Φ → ℝ≥0∞}
    (hg : Measurable g) {Q : Φ → Matrix S S ℝ} (hQm : ∀ i j, Measurable fun φ => Q φ i j)
    {π : Φ → S → ℝ} (hπm : ∀ a, Measurable fun φ => π φ a) (x : Fin m → ι → S) :
    posterior (ν.withDensity g ⊗ₘ bdKernel (ι := ι) b d ρ T) (jointLik Q π) x
      = (ν.prod (refMeasure fun _ : ι => (0 : ℝ))).withDensity fun z =>
          (evidence (ν.withDensity g ⊗ₘ bdKernel (ι := ι) b d ρ T) (jointLik Q π) x)⁻¹ *
            (g z.1 * bdDens b d ρ T z.1 z.2 * seqLik (Q z.1) (π z.1) x z.2) :=
  posterior_densKernel_eq_withDensity bdDens_ne_top (measurable_bdDens hb hd hρ hT) hg
    (measurable_seqLik_param hQm hπm x)

end PhyloLean
