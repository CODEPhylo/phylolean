import PhyloLean.BirthDeath.Sampling

/-!
# The birth-death-sampling model as a kernel in its parameters

With the rates `λ φ`, `μ φ`, `ψ φ`, the sampling probability `ρ φ` and the origin `T φ` given by
parameters `φ` in a measurable space `Φ`, the density of the birth-death-sampling model is
measurable jointly in the parameters and the tree, and the model is a kernel from `Φ` to
time-trees with dated tips: at `φ` it is `bdsMeasure` for the sampling times `s`.

It is not a Markov kernel: the mass of `bdsMeasure` is the density of the sampling times, which
depends on the parameters. That is what a joint posterior with the sampling times as data needs.
With a prior on the parameters of density `g` on `ν`, the posterior of the parameters and the tree
given the sampling times and an alignment is `ν × refMeasure s` with the density
`g φ · bdsDens φ t · seqLik / Z`: the model of a Bayesian phylogenetics program with a
birth-death-sampling tree prior.

| Object | Meaning |
|---|---|
| `bdsDensP lam mu psi rho T s φ t` | the density at the parameters `φ` and the tree `t` |
| `bdsKernel lam mu psi rho T s` | the kernel `φ ↦ bdsMeasure` at the parameters `φ` |

| Theorem | Statement |
|---|---|
| `measurable_rankTreeDens_param` | a density on tree space that depends measurably on a parameter is measurable jointly |
| `measurable_bdsDensP` | the density is measurable jointly in the parameters and the tree |
| `bdsKernel_apply` | **at `φ` the kernel is `bdsMeasure`** |
| `jointPosterior_bds_eq_withDensity` | **the joint posterior given the sampling times and an alignment** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : Type*} [MeasurableSpace Φ]

/-- A density on tree space that depends measurably on a parameter is measurable jointly in the
parameter and the tree. -/
theorem measurable_rankTreeDens_param
    {g : Φ → RankedTree ι → (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞}
    (hg : ∀ r, Measurable fun q : Φ × (Fin (Fintype.card ι - 1) → ℝ) => g q.1 r q.2) :
    Measurable fun z : Φ × TimeTree ι => rankTreeDens (g z.1) z.2 := by
  classical
  unfold rankTreeDens
  refine Finset.measurable_sum _ fun r _ => Measurable.ite ?_ ?_ measurable_const
  · exact measurable_snd (TimeTree.measurable_toGen (measurableSet_rankedOfGen_eq_some r.1))
  · exact (hg r.1).comp (measurable_fst.prodMk
      ((measurable_rankHeights _).comp (TimeTree.measurable_toGen.comp measurable_snd)))

theorem measurable_bdsG_param :
    Measurable fun q : (ℝ × ℝ × ℝ × ℝ) × ℝ => bdsG q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 := by
  unfold bdsG bdsB bdsC2 bdsC1
  fun_prop

variable (lam mu psi rho T : Φ → ℝ)

/-- The density of the birth-death-sampling model at the parameters `φ` and the tree `t`. -/
noncomputable def bdsDensP (s : ι → ℝ) (φ : Φ) (t : TimeTree ι) : ℝ≥0∞ :=
  bdsDens (lam φ) (mu φ) (psi φ) (rho φ) (T φ) s t

variable {lam mu psi rho T}

theorem measurable_bdsDensP (hl : Measurable lam) (hm : Measurable mu) (hp : Measurable psi)
    (hr : Measurable rho) (hT : Measurable T) (s : ι → ℝ) :
    Measurable (Function.uncurry (bdsDensP (ι := ι) lam mu psi rho T s)) := by
  set k := Fintype.card ι - 1
  have hG : ∀ {f : Φ × (Fin k → ℝ) → ℝ}, Measurable f →
      Measurable fun q : Φ × (Fin k → ℝ) =>
        bdsG (lam q.1) (mu q.1) (psi q.1) (rho q.1) (f q) := by
    intro f hf
    unfold bdsG bdsB bdsC2 bdsC1
    fun_prop
  have hGs : ∀ {f : Φ → ℝ}, Measurable f →
      Measurable fun φ : Φ => bdsG (lam φ) (mu φ) (psi φ) (rho φ) (f φ) := by
    intro f hf
    unfold bdsG bdsB bdsC2 bdsC1
    fun_prop
  have htip : Measurable fun φ : Φ =>
      ∏ i, ENNReal.ofReal (bdsTip (lam φ) (mu φ) (psi φ) (rho φ) (s i)) := by
    refine Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp ?_
    unfold bdsTip
    by_cases h : s i = 0
    · simp only [h, ite_true]; exact measurable_const.mul hr
    · simp only [h, ite_false]; exact hp.div (hGs measurable_const)
  have hS : MeasurableSet {q : Φ × (Fin k → ℝ) | q.2 ∈ {x : Fin k → ℝ | ∀ j, x j < T q.1} ∩
      posIncr k} := by
    have e : {q : Φ × (Fin k → ℝ) | q.2 ∈ {x : Fin k → ℝ | ∀ j, x j < T q.1} ∩ posIncr k}
        = (⋂ j, {q : Φ × (Fin k → ℝ) | q.2 j < T q.1}) ∩ Prod.snd ⁻¹' posIncr k := by
      ext q; simp
    rw [e]
    exact (MeasurableSet.iInter fun j => measurableSet_lt
      ((measurable_pi_apply j).comp measurable_snd) (hT.comp measurable_fst)).inter
      (measurable_snd (measurableSet_posIncr k))
  have hH : Measurable fun q : Φ × (Fin k → ℝ) =>
      bdsHeights (lam q.1) (mu q.1) (psi q.1) (rho q.1) (T q.1) k q.2 := by
    have : (fun q : Φ × (Fin k → ℝ) =>
          bdsHeights (lam q.1) (mu q.1) (psi q.1) (rho q.1) (T q.1) k q.2)
        = {q : Φ × (Fin k → ℝ) | q.2 ∈ {x : Fin k → ℝ | ∀ j, x j < T q.1} ∩ posIncr k}.indicator
          fun q => ENNReal.ofReal (bdsG (lam q.1) (mu q.1) (psi q.1) (rho q.1) (T q.1)) *
            ∏ j, ENNReal.ofReal (lam q.1 * bdsG (lam q.1) (mu q.1) (psi q.1) (rho q.1) (q.2 j)) := by
      funext q; simp [bdsHeights, Set.indicator]
    rw [this]
    refine Measurable.indicator (Measurable.mul ?_ ?_) hS
    · exact ENNReal.measurable_ofReal.comp (hG (hT.comp measurable_fst))
    · exact Finset.measurable_prod _ fun j _ => ENNReal.measurable_ofReal.comp
        ((hl.comp measurable_fst).mul (hG ((measurable_pi_apply j).comp measurable_snd)))
  have h := measurable_rankTreeDens_param
    (g := fun φ _ x => (∏ i, ENNReal.ofReal (bdsTip (lam φ) (mu φ) (psi φ) (rho φ) (s i))) *
      bdsHeights (lam φ) (mu φ) (psi φ) (rho φ) (T φ) k x)
    fun _ => (htip.comp measurable_fst).mul hH
  convert h using 1
  funext z
  rfl

theorem bdsDensP_ne_top (s : ι → ℝ) (φ : Φ) (t : TimeTree ι) :
    bdsDensP lam mu psi rho T s φ t ≠ ∞ := by
  unfold bdsDensP bdsDens rankTreeDens
  refine ENNReal.sum_ne_top.2 fun r _ => ?_
  split_ifs
  · refine ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top) ?_
    unfold bdsHeights
    by_cases h : rankHeights t.toGen (Fintype.card ι - 1) ∈
        {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T φ} ∩ posIncr (Fintype.card ι - 1)
    · rw [indicator_of_mem h]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
    · rw [indicator_of_notMem h]; exact ENNReal.zero_ne_top
  · exact ENNReal.zero_ne_top

variable [Nonempty ι]

/-- **The birth-death-sampling model as a kernel in its parameters**, for the sampling times
`s`. -/
noncomputable def bdsKernel (lam mu psi rho T : Φ → ℝ) (s : ι → ℝ) : Kernel Φ (TimeTree ι) :=
  densKernel (refMeasure s) (bdsDensP lam mu psi rho T s)

/-- **At each parameter the kernel is `bdsMeasure`.** -/
theorem bdsKernel_apply (hl : Measurable lam) (hm : Measurable mu) (hp : Measurable psi)
    (hr : Measurable rho) (hT : Measurable T) (s : ι → ℝ) (φ : Φ) :
    bdsKernel lam mu psi rho T s φ = bdsMeasure (lam φ) (mu φ) (psi φ) (rho φ) (T φ) s :=
  densKernel_apply (measurable_bdsDensP hl hm hp hr hT s) φ

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **The joint posterior under the birth-death-sampling model**, with the sampling times `s` as
data: `ν × refMeasure s` with the density `g φ · bdsDensP φ t · seqLik (Q φ) (π φ) x t` over the
evidence. -/
theorem jointPosterior_bds_eq_withDensity {m : ℕ} (hl : Measurable lam) (hm : Measurable mu)
    (hp : Measurable psi) (hr : Measurable rho) (hT : Measurable T) (s : ι → ℝ)
    {ν : Measure Φ} [SFinite ν] {g : Φ → ℝ≥0∞} (hg : Measurable g)
    {Q : Φ → Matrix S S ℝ} (hQm : ∀ i j, Measurable fun φ => Q φ i j)
    {π : Φ → S → ℝ} (hπm : ∀ a, Measurable fun φ => π φ a) (x : Fin m → ι → S) :
    posterior (ν.withDensity g ⊗ₘ bdsKernel lam mu psi rho T s) (jointLik Q π) x
      = (ν.prod (refMeasure s)).withDensity fun z =>
          (evidence (ν.withDensity g ⊗ₘ bdsKernel lam mu psi rho T s) (jointLik Q π) x)⁻¹ *
            (g z.1 * bdsDensP lam mu psi rho T s z.1 z.2 * seqLik (Q z.1) (π z.1) x z.2) :=
  posterior_densKernel_eq_withDensity (bdsDensP_ne_top s) (measurable_bdsDensP hl hm hp hr hT s)
    hg (measurable_seqLik_param hQm hπm x)

end PhyloLean
