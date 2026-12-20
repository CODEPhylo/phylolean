import PhyloLean.Spec.Bindings
import PhyloLean.Spec.Rooted
import PhyloLean.Substitution.Posterior

/-!
# The joint density of a whole PhyloSpec model

A PhyloSpec model is a sequence of statements, each with access to the variables before it:
`x ~ D(args)` draws `x` from a distribution whose arguments are computed from earlier variables, and
`x = f(args)` is deterministic. Here a model is a `Model Γ`, its context `Γ` the type of all the
variables so far (nested pairs, starting from `Unit`). Its meaning is the measure built by composing
kernels (`law`): the distribution's kernel for each `~` (`Measure.compProd`), the graph of `f` for
each `=`.

**The theorem** (`law_eq_withDensity`): the law has the density `dens`, the product of the
densities of the `~` statements, on the reference measure `ref`, the product of their reference
measures, carried along the graph of each `=`. The density is measurable jointly in all the
variables (`measurable_dens`) and finite. So the log-density an engine computes for a model is the
sum of the logs of the per-statement densities, which is what every translation (BEAST 3, BEAST X,
RevBayes) must preserve. Observed data give the posterior (`posterior_eq_withDensity'`): the joint
density over the evidence.

**A root age drawn earlier.** `tree ~ BirthDeath(…, rootAge)` puts the root at `rootAge` exactly, so
given `rootAge` the tree has no density on a fixed reference measure; such a statement is a
`RootedDist` (`Spec/Rooted.lean`), and `drawRooted p e μ' D` adds it, `rootAge` anywhere among the
earlier variables: `e` splits them into the others and `rootAge`. When `rootAge` was drawn with
Lebesgue measure as its reference measure (`WellRooted`: `p.ref.map e = μ' × Leb`), the theorem
holds with `rootAge`'s Lebesgue factor replaced by the tree's reference measure: the reference
measure is `μ' × D.ref`, `rootAge` read off the tree as its root height, and the density is still
the product of the per-statement densities, the tree's being its density given its root age
(`compProd_rooted`). So an engine's log-density is unchanged in form: `log p(rootAge)` at the tree's
root height, plus the tree's log-density given that root age.

| Object | Meaning |
|---|---|
| `Ctx` | a type with a σ-algebra, the variables so far |
| `Model Γ` | statements `nil`, `draw p D` (`x ~ D`), `assign p f` (`x = f`), `drawRooted p e μ' D` (`x ~ D(…, rootAge)`) |
| `p.WellRooted` | at each `drawRooted`, `rootAge`'s reference measure is Lebesgue measure |
| `swapLast` | the split `e` when `rootAge` was drawn one statement before the last |
| `p.law` | the meaning: the joint law of all the variables |
| `p.ref`, `p.dens` | the product reference measure and the product density |
| `phyloCTMCTree m` | `PhyloCTMC` on all time-trees, Felsenstein's likelihood on the trees with all the taxa |
| `coalCTMC` | the model `tree ~ Coalescent(θ); alignment ~ PhyloCTMC(tree, Q)` |
| `bdRootAgeModel` | the model `rootAge ~ LogNormal; birthRate ~ LogNormal; tree ~ BirthDeath(birthRate, d, ρ, rootAge)` |

| Theorem | Statement |
|---|---|
| `isProbabilityMeasure_law` | the law of a model is a probability measure |
| `law_eq_withDensity` | **the law has the product density on the product reference measure**, for a well-rooted model |
| `compProd_rooted` | the step at `drawRooted`: `rootAge`'s Lebesgue factor becomes the tree's reference measure |
| `measurable_dens`, `dens_ne_top` | the density is jointly measurable and finite |
| `posterior_eq_withDensity'` | the posterior given data drawn last is the joint density over the evidence |
| `coalCTMC_law` | the example: density `treeDens θ s 0 t · seqLik Q π x t` on `refMeasure s × count` |
| `bdRootAgeModel_law` | the example: density `LogNormal(rootH t) · LogNormal(b) · (the tree given its root age)` on `posRef × refMeasure 0` |
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

/-- A type with a σ-algebra: the variables of a model so far. -/
structure Ctx where
  /-- The values of the variables. -/
  carrier : Type
  [ms : MeasurableSpace carrier]

attribute [instance] Ctx.ms

/-- A PhyloSpec model whose variables have values in `Γ`: no statements, then `x ~ D(args)` or
`x = f(args)`, the arguments computed from the earlier variables. -/
inductive Model : Ctx → Type 1
  /-- No statements. -/
  | nil : Model ⟨Unit⟩
  /-- `x ~ D(args)`. -/
  | draw {Γ : Ctx} {T : Type} [MeasurableSpace T] (p : Model Γ) (D : PSDistribution Γ.carrier T) :
      Model ⟨Γ.carrier × T⟩
  /-- `x = f(args)`. -/
  | assign {Γ : Ctx} {T : Type} [MeasurableSpace T] (p : Model Γ) (f : Γ.carrier → T)
      (hf : Measurable f) : Model ⟨Γ.carrier × T⟩
  /-- `x ~ D(args, rootAge)`, `D` conditioned on a root age drawn earlier (`RootedDist`): `e`
  splits the variables so far into the others and `rootAge`, and `μ'` is the reference measure of
  the others (`WellRooted`). -/
  | drawRooted {Γ : Ctx} {Γ' T : Type} [MeasurableSpace Γ'] [MeasurableSpace T] (p : Model Γ)
      (e : Γ.carrier ≃ᵐ Γ' × PositiveReal) (μ' : Measure Γ') [SFinite μ'] (D : RootedDist Γ' T) :
      Model ⟨Γ.carrier × T⟩

namespace Model

/-- **The meaning of a model**: the joint law of its variables, composing the kernels of its
statements. -/
noncomputable def law : {Γ : Ctx} → Model Γ → Measure Γ.carrier
  | _, nil => Measure.dirac ()
  | _, draw p D => p.law ⊗ₘ D.kernel
  | _, assign p f _ => p.law.map fun g => (g, f g)
  | _, drawRooted p e _ D => p.law ⊗ₘ D.kernel.comap e e.measurable

/-- The reference measure: the product of the reference measures of the `~` statements, carried
along the graph of each `=`. -/
noncomputable def ref : {Γ : Ctx} → Model Γ → Measure Γ.carrier
  | _, nil => Measure.dirac ()
  | _, draw p D => p.ref.prod D.ref
  | _, assign p f _ => p.ref.map fun g => (g, f g)
  | _, drawRooted _ e μ' D => (μ'.prod D.ref).map fun z => (e.symm (z.1, D.height z.2), z.2)

/-- The density: the product of the densities of the `~` statements. -/
noncomputable def dens : {Γ : Ctx} → Model Γ → Γ.carrier → ℝ≥0∞
  | _, nil => fun _ => 1
  | _, draw p D => fun z => p.dens z.1 * D.dens z.1 z.2
  | _, assign p _ _ => fun z => p.dens z.1
  | _, drawRooted p e _ D => fun z => p.dens z.1 * D.dens (e z.1).1 z.2

/-- The condition under which a model's density is its law's: at each `drawRooted`, the variables
so far split by `e` into the others and `rootAge` with reference measure `μ' × Leb`, i.e. the
statement of `rootAge` has Lebesgue measure as its reference measure. Only the reference measures
are involved, which do not depend on the values: a fact about the shape of the model. -/
def WellRooted : {Γ : Ctx} → Model Γ → Prop
  | _, nil => True
  | _, draw p _ => p.WellRooted
  | _, assign p _ _ => p.WellRooted
  | _, drawRooted p e μ' _ => p.WellRooted ∧ p.ref.map e = μ'.prod posRef

@[simp] theorem dens_draw {Γ : Ctx} {T : Type} [MeasurableSpace T] (p : Model Γ)
    (D : PSDistribution Γ.carrier T) (z : Γ.carrier × T) :
    (draw p D).dens z = p.dens z.1 * D.dens z.1 z.2 := rfl

@[simp] theorem dens_assign {Γ : Ctx} {T : Type} [MeasurableSpace T] (p : Model Γ)
    (f : Γ.carrier → T) (hf : Measurable f) (z : Γ.carrier × T) :
    (assign p f hf).dens z = p.dens z.1 := rfl

theorem sFinite_ref : {Γ : Ctx} → (p : Model Γ) → SFinite p.ref
  | _, nil => by unfold ref; infer_instance
  | _, draw p D => by
    have := sFinite_ref p
    unfold ref; infer_instance
  | _, assign p f _ => by
    have := sFinite_ref p
    unfold ref; infer_instance
  | _, drawRooted _ _ _ _ => by
    unfold ref; infer_instance

instance {Γ : Ctx} (p : Model Γ) : SFinite p.ref := sFinite_ref p

/-- **The density is measurable jointly in all the variables.** -/
theorem measurable_dens : {Γ : Ctx} → (p : Model Γ) → Measurable p.dens
  | _, nil => measurable_const
  | _, draw p D => ((measurable_dens p).comp measurable_fst).mul D.measurable_dens
  | _, assign p _ _ => (measurable_dens p).comp measurable_fst
  | _, drawRooted p e _ D => ((measurable_dens p).comp measurable_fst).mul
      (D.measurable_dens.comp ((measurable_fst.comp (e.measurable.comp measurable_fst)).prodMk
        measurable_snd))

theorem dens_ne_top : {Γ : Ctx} → (p : Model Γ) → ∀ z, p.dens z ≠ ∞
  | _, nil => fun _ => ENNReal.one_ne_top
  | _, draw p D => fun z => ENNReal.mul_ne_top (dens_ne_top p z.1) (D.dens_ne_top z.1 z.2)
  | _, assign p _ _ => fun z => dens_ne_top p z.1
  | _, drawRooted p _ _ D => fun z => ENNReal.mul_ne_top (dens_ne_top p z.1) (D.dens_ne_top _ z.2)

/-- The law of a model is a probability measure. -/
theorem isProbabilityMeasure_law : {Γ : Ctx} → (p : Model Γ) → IsProbabilityMeasure p.law
  | _, nil => by unfold law; infer_instance
  | _, draw p D => by
    have := isProbabilityMeasure_law p
    unfold law; infer_instance
  | _, assign p f hf => by
    have := isProbabilityMeasure_law p
    unfold law
    exact (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk hf).aemeasurable).2 this
  | _, drawRooted p e _ D => by
    have := isProbabilityMeasure_law p
    unfold law; infer_instance

instance {Γ : Ctx} (p : Model Γ) : IsProbabilityMeasure p.law := isProbabilityMeasure_law p

/-- Carrying a measure with a density along the graph of `f`. -/
theorem map_graph_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {g : α → ℝ≥0∞} (hg : Measurable g) {f : α → β} (hf : Measurable f) :
    (μ.withDensity g).map (fun a => (a, f a))
      = (μ.map fun a => (a, f a)).withDensity fun z => g z.1 := by
  have hφ : Measurable fun a => (a, f a) := measurable_id.prodMk hf
  ext S hS
  rw [Measure.map_apply hφ hS, withDensity_apply _ (hφ hS), withDensity_apply _ hS]
  exact (setLIntegral_map hS (hg.comp measurable_fst) hφ).symm

/-- The step of `law_eq_withDensity` at `drawRooted`: a law `ν.withDensity f` on the variables so
far, `ν` split by `e` as `μ' × Leb` with `rootAge` the Lebesgue factor, followed by `D` at `rootAge`,
is `μ' × D.ref` carried so that `rootAge` is the outcome's root age, with the density `f · D.dens`. -/
theorem compProd_rooted {α Γ' T : Type} [MeasurableSpace α] [MeasurableSpace Γ'] [MeasurableSpace T]
    {ν : Measure α} [SFinite ν] {f : α → ℝ≥0∞} (hf : Measurable f) (e : α ≃ᵐ Γ' × PositiveReal)
    (μ' : Measure Γ') [SFinite μ'] (D : RootedDist Γ' T) (he : ν.map e = μ'.prod posRef) :
    ν.withDensity f ⊗ₘ D.kernel.comap e e.measurable
      = ((μ'.prod D.ref).map fun z => (e.symm (z.1, D.height z.2), z.2)).withDensity
          fun z => f z.1 * D.dens (e z.1).1 z.2 := by
  set κ := D.kernel.comap e e.measurable
  set φ : Γ' × T → α × T := fun z => (e.symm (z.1, D.height z.2), z.2)
  have hφ : Measurable φ :=
    (e.symm.measurable.comp (measurable_fst.prodMk (D.measurable_height.comp measurable_snd))).prodMk
      measurable_snd
  have hν : ν = (μ'.prod posRef).map e.symm := by
    rw [← he, Measure.map_map e.symm.measurable e.measurable]
    simp
  ext S hS
  have hslice : Measurable fun a => κ a (Prod.mk a ⁻¹' S) := Kernel.measurable_kernel_prodMk_left hS
  set G : α → ℝ≥0∞ := fun a => f a * κ a (Prod.mk a ⁻¹' S)
  have hG : Measurable G := hf.mul hslice
  -- the integrand of the disintegration identity at the others `g'`
  set F : Γ' → PositiveReal × T → ℝ≥0∞ := fun g' q =>
    f (e.symm (g', q.1)) * S.indicator 1 (e.symm (g', q.1), q.2)
  have hF : ∀ g', Measurable (F g') := fun g' =>
    (hf.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_fst))).mul
      ((measurable_const.indicator hS).comp
        ((e.symm.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
  have hGF : ∀ g' R, G (e.symm (g', R)) = ∫⁻ t, F g' (R, t) ∂D.kernel (g', R) := by
    intro g' R
    simp only [G, F, κ, Kernel.comap_apply, MeasurableEquiv.apply_symm_apply]
    have hm : Measurable fun t => S.indicator (1 : α × T → ℝ≥0∞) (e.symm (g', R), t) :=
      (measurable_const.indicator hS).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul (f (e.symm (g', R))) hm,
      ← lintegral_indicator_one (measurable_prodMk_left hS)]
    rfl
  have hd : Measurable (S.indicator fun z : α × T => f z.1 * D.dens (e z.1).1 z.2) :=
    ((hf.comp measurable_fst).mul (D.measurable_dens.comp
      ((measurable_fst.comp (e.measurable.comp measurable_fst)).prodMk measurable_snd))).indicator hS
  rw [Measure.compProd_apply hS, lintegral_withDensity_eq_lintegral_mul _ hf hslice,
    withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_map hd hφ]
  change ∫⁻ a, G a ∂ν = _
  rw [hν, lintegral_map_equiv,
    lintegral_prod (fun z => G (e.symm z)) (hG.comp e.symm.measurable).aemeasurable,
    lintegral_prod (fun z => S.indicator (fun z : α × T => f z.1 * D.dens (e z.1).1 z.2) (φ z))
      (hd.comp hφ).aemeasurable]
  refine lintegral_congr fun g' => ?_
  simp_rw [hGF g']
  rw [D.disint g' (hF g')]
  refine lintegral_congr fun t => ?_
  simp only [φ, F]
  by_cases hm : (e.symm (g', D.height t), t) ∈ S
  · simp [Set.indicator_of_mem hm, MeasurableEquiv.apply_symm_apply, mul_comm]
  · simp [Set.indicator_of_notMem hm]

/-- **The joint density of a model**: its law is the product reference measure with the product
of the per-statement densities. -/
theorem law_eq_withDensity : {Γ : Ctx} → (p : Model Γ) → p.WellRooted →
    p.law = p.ref.withDensity p.dens
  | _, nil, _ => by simp [law, ref, dens]
  | _, draw p D, hw => by
    show p.law ⊗ₘ D.kernel = (p.ref.prod D.ref).withDensity fun z => p.dens z.1 * D.dens z.1 z.2
    rw [law_eq_withDensity p hw]
    exact D.compProd_eq_withDensity (measurable_dens p)
  | _, assign p f hf, hw => by
    show p.law.map (fun g => (g, f g)) = (p.ref.map fun g => (g, f g)).withDensity fun z => p.dens z.1
    rw [law_eq_withDensity p hw]
    exact map_graph_withDensity _ (measurable_dens p) hf
  | _, drawRooted p e μ' D, hw => by
    show p.law ⊗ₘ D.kernel.comap e e.measurable
      = ((μ'.prod D.ref).map fun z => (e.symm (z.1, D.height z.2), z.2)).withDensity
          fun z => p.dens z.1 * D.dens (e z.1).1 z.2
    rw [law_eq_withDensity p hw.1]
    exact compProd_rooted (measurable_dens p) e μ' D hw.2

/-- **The posterior given data drawn last**: for a model `p` followed by `x ~ D(args)` with `x`
observed in a finite set, the posterior of the variables of `p` is `p.ref` with the joint density
`p.dens · D.dens` over the evidence. -/
theorem posterior_eq_withDensity' {Γ : Ctx} (p : Model Γ) {X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype X] (D : PSDistribution Γ.carrier X) (x : X)
    (hw : p.WellRooted) :
    posterior p.law (fun x g => D.dens g x) x
      = p.ref.withDensity fun g =>
          (evidence p.law (fun x g => D.dens g x) x)⁻¹ * (p.dens g * D.dens g x) :=
  PhyloLean.posterior_eq_withDensity (law_eq_withDensity p hw) (measurable_dens p)
    (D.measurable_dens.comp (measurable_id.prodMk measurable_const))

/-- Swapping the last two variables: the split `e` of `drawRooted` when `rootAge` was drawn one
statement before the last. -/
def swapLast (α β γ : Type) [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] :
    (α × β) × γ ≃ᵐ (α × γ) × β :=
  (MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl α) MeasurableEquiv.prodComm)).trans
    MeasurableEquiv.prodAssoc.symm

@[simp] theorem swapLast_apply {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (z : (α × β) × γ) : swapLast α β γ z = ((z.1.1, z.2), z.1.2) := rfl

/-- Swapping the last two factors of a product measure. -/
theorem map_swapLast {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (κ : Measure γ) [SFinite μ] [SFinite ν] [SFinite κ] :
    ((μ.prod ν).prod κ).map (swapLast α β γ) = (μ.prod κ).prod ν := by
  have h1 := measurePreserving_prodAssoc μ ν κ
  have h2 : MeasurePreserving (Prod.map id Prod.swap) (μ.prod (ν.prod κ)) (μ.prod (κ.prod ν)) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap)
  have h3 := (measurePreserving_prodAssoc μ κ ν).symm MeasurableEquiv.prodAssoc
  exact ((h3.comp h2).comp h1).map_eq

end Model

/-! ### An example: a coalescent tree and an alignment -/

section Example

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

open Classical in
/-- `PhyloCTMC(tree, qMatrix)` on all time-trees: Felsenstein's likelihood on the trees with all
the taxa (`phyloCTMC`), and, by convention, the uniform law on the others, which the tree priors
give probability `0`. -/
noncomputable def ctmcTreeDens (m : ℕ) (a : TimeTree ι × QMatrix S) (x : Fin m → ι → S) : ℝ≥0∞ :=
  if a.1.tips = Finset.univ then seqLik (a.2.1.1 : Matrix S S ℝ) a.2.1.2 x a.1
  else (Fintype.card (Fin m → ι → S) : ℝ≥0∞)⁻¹

theorem measurable_ctmcTreeDens (m : ℕ) :
    Measurable (Function.uncurry (ctmcTreeDens (ι := ι) (S := S) m)) := by
  classical
  refine measurable_from_prod_countable_left fun x => ?_
  have hp : Measurable fun a : TimeTree ι × QMatrix S => (a.2 : (S → S → ℝ) × (S → ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have hQ : ∀ i j, Measurable fun a : TimeTree ι × QMatrix S => (a.2.1.1 : Matrix S S ℝ) i j :=
    fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_fst.comp hp))
  have hπ : ∀ b, Measurable fun a : TimeTree ι × QMatrix S => a.2.1.2 b :=
    fun b => (measurable_pi_apply b).comp (measurable_snd.comp hp)
  have h3 := (measurable_seqLik_param hQ hπ x).comp (Measurable.prodMk measurable_id measurable_fst)
  simp only [Function.comp_def] at h3
  have hset : MeasurableSet {a : TimeTree ι × QMatrix S | a.1.tips = Finset.univ} :=
    measurable_fst (TimeTree.measurableSet_tips_eq Finset.univ)
  unfold ctmcTreeDens
  exact Measurable.ite hset h3 measurable_const

/-- **`PhyloCTMC(tree, qMatrix)` with the tree from a tree prior** on alignments of `m` sites. -/
theorem nonempty_of_qMatrix (Q : QMatrix S) : Nonempty S := by
  rcases isEmpty_or_nonempty S with h | h
  · have := Q.2.2.2.1; simp at this
  · exact h

theorem card_alignments_ne_zero (m : ℕ) (Q : QMatrix S) :
    (Fintype.card (Fin m → ι → S) : ℝ≥0∞) ≠ 0 := by
  have := nonempty_of_qMatrix Q
  exact_mod_cast Fintype.card_ne_zero

noncomputable def phyloCTMCTree (m : ℕ) :
    PSDistribution (TimeTree ι × QMatrix S) (Fin m → ι → S) where
  ref := Measure.count
  dens := ctmcTreeDens m
  measurable_dens := measurable_ctmcTreeDens m
  dens_ne_top a x := by
    unfold ctmcTreeDens
    split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.inv_ne_top.2 (card_alignments_ne_zero m a.2)
  isProb a := by
    classical
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype]
    unfold ctmcTreeDens
    split_ifs with h
    · exact sum_seqLik a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 h
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (card_alignments_ne_zero m a.2) (by simp)

theorem ctmcTreeDens_of_tips (m : ℕ) {a : TimeTree ι × QMatrix S} (h : a.1.tips = Finset.univ)
    (x : Fin m → ι → S) : ctmcTreeDens m a x = seqLik (a.2.1.1 : Matrix S S ℝ) a.2.1.2 x a.1 := by
  classical
  unfold ctmcTreeDens
  simp only [h, ↓reduceIte]

/-- **The model `tree ~ Coalescent(populationSize = θ, taxa); alignment ~ PhyloCTMC(tree, Q)`**, with
`θ` and `Q` fixed and the taxa sampled at the ages `s`. -/
noncomputable def coalCTMC (s : ι → NonNegativeReal) (θ : PositiveReal) (Q : QMatrix S) (m : ℕ) :
    Model ⟨(Unit × TimeTree ι) × (Fin m → ι → S)⟩ :=
  (Model.nil.draw ((coalescent s).comap (fun _ : Unit => θ) measurable_const)).draw
    ((phyloCTMCTree m).comap (fun g : Unit × TimeTree ι => (g.2, Q))
      (measurable_snd.prodMk measurable_const))

/-- **Its joint law**: `refMeasure s × count` (after the empty context) with the density
`treeDens θ s 0 t · (Felsenstein's likelihood of x on t)`. -/
theorem coalCTMC_law (s : ι → NonNegativeReal) (θ : PositiveReal) (Q : QMatrix S) (m : ℕ) :
    (coalCTMC s θ Q m).law
      = (((Measure.dirac ()).prod (refMeasure fun i => (s i : ℝ))).prod Measure.count).withDensity
          fun z => treeDens θ.1 (fun i => (s i : ℝ)) 0 z.1.2 * ctmcTreeDens m (z.1.2, Q) z.2 := by
  rw [Model.law_eq_withDensity _ (by simp [coalCTMC, Model.WellRooted])]
  congr 1
  funext z
  simp only [coalCTMC, Model.dens_draw, Model.dens, one_mul]
  rfl

end Example

/-! ### An example: a prior on the root age, drawn before another variable -/

section RootAgeExample

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The model `rootAge ~ LogNormal(m, s); birthRate ~ LogNormal(m', s');
tree ~ BirthDeath(birthRate, d, ρ, rootAge, taxa)`**: the root age is drawn two statements before
the tree, with the birth rate in between. -/
noncomputable def bdRootAgeModel (hn : 2 ≤ Fintype.card ι) (m : ℝ) (s : PositiveReal) (m' : ℝ)
    (s' : PositiveReal) (d : NonNegativeReal) (ρ : PosProbability) :
    Model ⟨((Unit × PositiveReal) × PositiveReal) × TimeTree ι⟩ :=
  ((Model.nil.draw (logNormal.comap (fun _ : Unit => (m, s)) measurable_const)).draw
      (logNormal.comap (fun _ : Unit × PositiveReal => (m', s')) measurable_const)).drawRooted
    (Model.swapLast Unit PositiveReal PositiveReal) ((Measure.dirac ()).prod posRef)
    ((birthDeathRooted hn).comap (fun g : Unit × PositiveReal => (g.2, d, ρ))
      (measurable_snd.prodMk measurable_const))

theorem wellRooted_bdRootAgeModel (hn : 2 ≤ Fintype.card ι) (m : ℝ) (s : PositiveReal) (m' : ℝ)
    (s' : PositiveReal) (d : NonNegativeReal) (ρ : PosProbability) :
    (bdRootAgeModel (ι := ι) hn m s m' s' d ρ).WellRooted :=
  ⟨⟨⟩, Model.map_swapLast _ _ _⟩

/-- **Its joint law**: the reference measure is that of the birth rate and of the tree, the root
age being the tree's root height `rootH t`, with the density
`LogNormal(rootH t; m, s) · LogNormal(b; m', s') · rootJointDens 1_{(0,∞)} (bdDepth b d ρ) t`: the
prior on the root age at the tree's root, times the prior on the birth rate, times the density of
the tree given its root age. -/
theorem bdRootAgeModel_law (hn : 2 ≤ Fintype.card ι) (m : ℝ) (s : PositiveReal) (m' : ℝ)
    (s' : PositiveReal) (d : NonNegativeReal) (ρ : PosProbability) :
    (bdRootAgeModel (ι := ι) hn m s m' s' d ρ).law
      = ((((Measure.dirac ()).prod posRef).prod (refMeasure fun _ : ι => (0 : ℝ))).map
          fun z : (Unit × PositiveReal) × TimeTree ι =>
            ((((z.1.1, toPos (rootH z.2)), z.1.2), z.2) :
              ((Unit × PositiveReal) × PositiveReal) × TimeTree ι)).withDensity
        fun z : ((Unit × PositiveReal) × PositiveReal) × TimeTree ι => logNormalPDF m s z.1.1.2 * logNormalPDF m' s' z.1.2 *
          rootJointDens ((Set.Ioi (0 : ℝ)).indicator 1) (bdDepth z.1.2 d ρ) z.2 := by
  rw [Model.law_eq_withDensity _ (wellRooted_bdRootAgeModel hn m s m' s' d ρ)]
  congr 1
  funext z
  simp only [bdRootAgeModel, Model.dens, one_mul]
  rfl

end RootAgeExample

end PhyloLean.Spec
