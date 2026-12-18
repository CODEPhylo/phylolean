import PhyloLean.Coalescent.TreeDensity
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# The coalescent as a kernel in its parameters

The tree prior depends on the population size. With a constant size `θ φ` given by parameters `φ`
in a measurable space `Φ`, the coalescent is a Markov kernel from `Φ` to time-trees: it is the
reference measure on tree space with the density `treeDens (θ φ)`, and that density is measurable
jointly in the parameters and the tree. With a prior `p` on the parameters, the joint prior of the
parameters and the tree is `p ⊗ₘ coalKernel`; when `p` has the density `g` on `ν`, the joint prior
has the density `g φ · treeDens (θ φ) t` on `ν × refMeasure s`.

| Object | Meaning |
|---|---|
| `coalKernel θ s t₀` | the kernel `φ ↦ treePrior` at the constant population size `θ φ` |

| Theorem | Statement |
|---|---|
| `measurable_histDensOf_param`, `measurable_treeDensOf_param` | the densities are measurable jointly in a parameter of the step density and the heights, or the tree |
| `measurable_treeDens_param` | `(φ, t) ↦ treeDens (θ φ) s t₀ t` is measurable |
| `coalKernel_apply` | **`coalKernel θ s t₀ φ = treePrior Λ s t₀` for `Λ` of constant rate `θ φ`** |
| `compProd_coalKernel_eq_withDensity` | **the joint prior `ν.withDensity g ⊗ₘ coalKernel` is `ν × refMeasure s` with density `g φ · treeDens (θ φ) t`** |
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : Type*} [MeasurableSpace Φ]

/-! ### Joint measurability -/

/-- The density along a history is measurable jointly in a parameter of the step density, the
genealogy, the time and the heights. -/
theorem measurable_histDensOf_param
    {D : Φ → Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hD : ∀ (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)),
      Measurable fun y : Φ × (Gen ι × ℝ × ℝ) => D y.1 𝒜 y.2.1 y.2.2.1 p y.2.2.2) (k : ℕ) :
    ∀ (𝒜 : Finset (Finset ι)) (L : List (Sym2 (Finset ι))),
    Measurable fun y : Φ × (Gen ι × ℝ × (Fin k → ℝ)) =>
      histDensOf (D y.1) k 𝒜 y.2.1 y.2.2.1 L y.2.2.2 := by
  induction k with
  | zero =>
    intro 𝒜 L
    simp only [histDensOf]
    exact measurable_const
  | succ k ih =>
    intro 𝒜 L
    cases L with
    | nil =>
      simp only [histDensOf]
      exact measurable_const
    | cons p L =>
      simp only [histDensOf]
      have hx0 : Measurable fun y : Φ × (Gen ι × ℝ × (Fin (k + 1) → ℝ)) => y.2.2.2 0 :=
        (measurable_pi_apply (0 : Fin (k + 1))).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hG : Measurable fun y : Φ × (Gen ι × ℝ × (Fin (k + 1) → ℝ)) => y.2.1 :=
        measurable_fst.comp measurable_snd
      have ht : Measurable fun y : Φ × (Gen ι × ℝ × (Fin (k + 1) → ℝ)) => y.2.2.1 :=
        measurable_fst.comp (measurable_snd.comp measurable_snd)
      have h1 : Measurable fun y : Φ × (Gen ι × ℝ × (Fin (k + 1) → ℝ)) =>
          D y.1 𝒜 y.2.1 y.2.2.1 p (y.2.2.2 0) :=
        (hD 𝒜 p).comp (measurable_fst.prodMk (hG.prodMk (ht.prodMk hx0)))
      have hms : Measurable fun y : Φ × (Gen ι × ℝ × (Fin (k + 1) → ℝ)) =>
          (mergeState 𝒜 y.2.1 (y.2.2.2 0) p).2.1 :=
        ((measurable_mergeState 𝒜 p).comp (hG.prodMk hx0)).snd.fst
      have htail : Measurable fun y : Φ × (Gen ι × ℝ × (Fin (k + 1) → ℝ)) =>
          fun i : Fin k => y.2.2.2 i.succ :=
        measurable_pi_iff.2 fun i =>
          (measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      exact h1.mul ((ih (mergePair 𝒜 p) L).comp
        (measurable_fst.prodMk (hms.prodMk (hx0.prodMk htail))))

/-- The density on tree space is measurable jointly in a parameter of the step density and the
tree. -/
theorem measurable_treeDensOf_param
    {D : Φ → Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hD : ∀ (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)),
      Measurable fun y : Φ × (Gen ι × ℝ × ℝ) => D y.1 𝒜 y.2.1 y.2.2.1 p y.2.2.2)
    (s : ι → ℝ) (t₀ : ℝ) :
    Measurable fun z : Φ × TimeTree ι => treeDensOf (D z.1) s t₀ z.2 := by
  unfold treeDensOf
  refine Finset.measurable_sum _ fun r _ => Measurable.ite ?_ ?_ measurable_const
  · exact measurable_snd (TimeTree.measurable_toGen (measurableSet_rankedOfGen_eq_some r.1))
  · have hx : Measurable fun z : Φ × TimeTree ι => rankHeights z.2.toGen (Fintype.card ι - 1) :=
      ((measurable_rankHeights _).comp TimeTree.measurable_toGen).comp measurable_snd
    exact (measurable_histDensOf_param hD _ _ _).comp
      (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk hx)))

/-- `stepDens` is measurable jointly in the population size, given measurably by a parameter. -/
theorem measurable_stepDens_param {θ : Φ → ℝ} (hθ : Measurable θ) (𝒜 : Finset (Finset ι))
    (p : Sym2 (Finset ι)) :
    Measurable fun y : Φ × (Gen ι × ℝ × ℝ) => stepDens (θ y.1) 𝒜 y.2.1 y.2.2.1 p y.2.2.2 := by
  unfold stepDens firstRingDens
  have hps : ∀ q, Measurable fun y : Φ × (Gen ι × ℝ × ℝ) => pairStart y.2.1 y.2.2.1 q := fun q =>
    (measurable_pairStart q).comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hσ : Measurable fun y : Φ × (Gen ι × ℝ × ℝ) => y.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hθ' : Measurable fun y : Φ × (Gen ι × ℝ × ℝ) => θ y.1 := hθ.comp measurable_fst
  refine Measurable.ite (measurableSet_lt (hps p) hσ) ?_ measurable_const
  refine ENNReal.measurable_ofReal.comp (hθ'.inv.mul (Real.measurable_exp.comp ?_))
  exact (Measurable.neg (Finset.measurable_sum _ fun q _ =>
    (hσ.sub (hps q)).max measurable_const)).div hθ'

/-- **The coalescent density is measurable jointly in the parameters and the tree.** -/
theorem measurable_treeDens_param {θ : Φ → ℝ} (hθ : Measurable θ) (s : ι → ℝ) (t₀ : ℝ) :
    Measurable fun z : Φ × TimeTree ι => treeDens (θ z.1) s t₀ z.2 := by
  have e : (fun z : Φ × TimeTree ι => treeDens (θ z.1) s t₀ z.2)
      = fun z => treeDensOf (stepDens (θ z.1)) s t₀ z.2 := by
    funext z; rw [treeDens_eq_treeDensOf]
  rw [e]
  exact measurable_treeDensOf_param (D := fun φ => stepDens (θ φ))
    (measurable_stepDens_param hθ) s t₀

/-! ### The kernel -/

variable [Nonempty ι]

instance (s : ι → ℝ) : SFinite (refMeasure s) :=
  (inferInstance : SFinite (Measure.sum fun r : RankedTrees ι =>
    ((volume : Measure (Fin (Fintype.card ι - 1) → ℝ)).restrict (validHeights s r.1)).map
      (treeOfHeights s r.1)))

/-! ### Finiteness -/

theorem histDensOf_ne_top {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hD : ∀ 𝒜 T t p σ, D 𝒜 T t p σ ≠ ∞) :
    ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ) (L : List (Sym2 (Finset ι)))
      (x : Fin k → ℝ), histDensOf D k 𝒜 T t L x ≠ ∞
  | 0, _, _, _, _, _ => ENNReal.one_ne_top
  | _ + 1, _, _, _, [], _ => ENNReal.zero_ne_top
  | k + 1, _, _, _, _ :: L, _ =>
    ENNReal.mul_ne_top (hD _ _ _ _ _) (histDensOf_ne_top hD k _ _ _ L _)

theorem stepDens_ne_top (θ : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ)
    (p : Sym2 (Finset ι)) (σ : ℝ) : stepDens θ 𝒜 T t p σ ≠ ∞ := by
  unfold stepDens firstRingDens
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

/-- The coalescent density is finite. -/
theorem treeDens_ne_top (θ : ℝ) (s : ι → ℝ) (t₀ : ℝ) (t : TimeTree ι) :
    treeDens θ s t₀ t ≠ ∞ := by
  rw [treeDens_eq_treeDensOf]
  unfold treeDensOf
  refine ENNReal.sum_ne_top.2 fun r _ => ?_
  split_ifs
  · exact histDensOf_ne_top (stepDens_ne_top θ) _ _ _ _ _ _
  · exact ENNReal.zero_ne_top

instance isSFiniteKernel_coalKernel' (θ : Φ → ℝ) (s : ι → ℝ) (t₀ : ℝ) :
    IsSFiniteKernel (Kernel.withDensity (Kernel.const Φ (refMeasure s))
      fun φ t => treeDens (θ φ) s t₀ t) :=
  Kernel.IsSFiniteKernel.withDensity _ fun φ t => treeDens_ne_top (θ φ) s t₀ t

/-- **The coalescent as a kernel in its parameters**: at `φ`, the coalescent with constant
population size `θ φ`, as the reference measure with the density `treeDens (θ φ)`. -/
noncomputable def coalKernel (θ : Φ → ℝ) (s : ι → ℝ) (t₀ : ℝ) : Kernel Φ (TimeTree ι) :=
  Kernel.withDensity (Kernel.const Φ (refMeasure s)) fun φ t => treeDens (θ φ) s t₀ t

/-- **At each parameter the kernel is the coalescent.** -/
theorem coalKernel_apply {θ : Φ → ℝ} (hθm : Measurable θ) (hθ : ∀ φ, 0 < θ φ) (s : ι → ℝ)
    (t₀ : ℝ) (φ : Φ) {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ (θ φ)) :
    coalKernel θ s t₀ φ = treePrior Λ s t₀ := by
  rw [coalKernel, Kernel.withDensity_apply _ (measurable_treeDens_param hθm s t₀),
    Kernel.const_apply, treePrior_eq_withDensity (hθ φ) hΛ]

instance isMarkovKernel_coalKernel {θ : Φ → ℝ} [Fact (Measurable θ)] [Fact (∀ φ, 0 < θ φ)]
    (s : ι → ℝ) (t₀ : ℝ) : IsMarkovKernel (coalKernel θ s t₀) := by
  have hθm : Measurable θ := Fact.out
  have hθ : ∀ φ, 0 < θ φ := Fact.out
  refine ⟨fun φ => ?_⟩
  rw [coalKernel_apply hθm hθ s t₀ φ (isConstRate_constRate (θ φ) (hθ φ))]
  infer_instance

/-- **The joint prior of the parameters and the tree.** If the prior on the parameters is `ν` with
density `g`, the joint prior `p ⊗ₘ coalKernel` is `ν × refMeasure s` with the density
`g φ · treeDens (θ φ) s t₀ t`. -/
theorem compProd_coalKernel_eq_withDensity {ν : Measure Φ} [SFinite ν] {g : Φ → ℝ≥0∞}
    (hg : Measurable g) {θ : Φ → ℝ} (hθm : Measurable θ) (s : ι → ℝ) (t₀ : ℝ) :
    ν.withDensity g ⊗ₘ coalKernel θ s t₀
      = (ν.prod (refMeasure s)).withDensity fun z => g z.1 * treeDens (θ z.1) s t₀ z.2 := by
  have hf := measurable_treeDens_param hθm s t₀ (ι := ι)
  have : IsSFiniteKernel (coalKernel θ s t₀) := isSFiniteKernel_coalKernel' θ s t₀
  ext A hA
  rw [Measure.compProd_apply hA, lintegral_withDensity_eq_lintegral_mul _ hg
      (Kernel.measurable_kernel_prodMk_left hA), withDensity_apply _ hA,
    ← lintegral_indicator hA]
  have hm : Measurable (A.indicator fun z : Φ × TimeTree ι => g z.1 * treeDens (θ z.1) s t₀ z.2) :=
    Measurable.indicator ((hg.comp measurable_fst).mul hf) hA
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun φ => ?_
  have hft : Measurable fun t : TimeTree ι => treeDens (θ φ) s t₀ t :=
    hf.comp measurable_prodMk_left
  rw [Pi.mul_apply, coalKernel, Kernel.withDensity_apply' _ hf, Kernel.const_apply,
    ← lintegral_const_mul _ hft,
    ← lintegral_indicator (measurable_prodMk_left hA)]
  refine lintegral_congr fun t => ?_
  by_cases ht : (φ, t) ∈ A
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show t ∈ Prod.mk φ ⁻¹' A from ht)]
  · rw [Set.indicator_of_notMem ht,
      Set.indicator_of_notMem (show t ∉ Prod.mk φ ⁻¹' A from ht)]

end PhyloLean
