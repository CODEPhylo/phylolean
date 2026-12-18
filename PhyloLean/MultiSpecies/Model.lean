import PhyloLean.MultiSpecies.Stopped
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# The multispecies coalescent

A species tree has a branch above each species and above each speciation. Each branch has its own
time change `Λ`, so its own population sizes. A species carries the gene tips sampled from it.
Within each branch the lineages coalesce from the bottom of the branch to its top, by the coalescent
stopped at the top (`MultiSpecies/Stopped.lean`); at a speciation the lineages that reach the tops of
the two daughter branches are pooled; above the root the coalescent runs until one lineage is left.

The model is built from Markov kernels on the state `(blocks, genealogy)`, one per branch, composed up
the tree. The genealogy is one matrix of heights for all the gene tips: a branch writes only the
entries between its own blocks, so the two daughters of a speciation can be run one after the other on
the same matrix.

| Object | Meaning |
|---|---|
| `SpeciesTree ι` | a species tree whose species carry sets of gene tips `ι`, with a time change on each branch |
| `branchK Λ top k t₀` | the coalescent on one branch from height `t₀` to `top`: the kernel `(𝒜, T) ↦ coalUntil Λ top k 𝒜 T t₀` |
| `rootK Λ k t₀` | the coalescent above the root: the kernel `(𝒜, T) ↦ coal Λ k 𝒜 T t₀` |
| `poolK κ` | run `κ` from the genealogy and pool its blocks with the blocks already there |
| `below t`, `above t top` | the blocks and genealogy at the bottom of the branch of `t`, and at height `top` above it |
| `msc t s` | **the multispecies coalescent**: the law of the genealogy of the gene tips, sampled at heights `s` |

| Theorem | Statement |
|---|---|
| `branchK_apply`, `rootK_apply` | the kernels are the stopped and the full coalescent |
| `lintegral_above` | the branch above `t` runs from what reaches its bottom |
| `lintegral_below_node` | **at a speciation the lineages reaching the tops of the two daughter branches are pooled** |
| `msc_leaf_univ` | **one species: the multispecies coalescent is the coalescent** |
-/

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### Species trees -/

/-- A species tree. A species `leaf A b Λ` carries the gene tips `A` sampled from it; its branch
starts at height `b` and has the time change `Λ`. A speciation `node h Λ l r` at height `h` joins the
branches above `l` and `r`; the branch above it has the time change `Λ`. -/
inductive SpeciesTree (ι : Type*) where
  | leaf (A : Finset ι) (b : ℝ) (Λ : ℝ ≃o ℝ)
  | node (h : ℝ) (Λ : ℝ ≃o ℝ) (l r : SpeciesTree ι)

namespace SpeciesTree

variable {ι : Type*}

/-- The time change of the branch above the root of the tree. -/
def rate : SpeciesTree ι → ℝ ≃o ℝ
  | leaf _ _ Λ => Λ
  | node _ Λ _ _ => Λ

/-- The height of the bottom of the branch above the root of the tree. -/
def bottom : SpeciesTree ι → ℝ
  | leaf _ b _ => b
  | node h _ _ _ => h

/-- The gene tips sampled from the species of the tree. -/
def tips [DecidableEq ι] : SpeciesTree ι → Finset ι
  | leaf A _ _ => A
  | node _ _ l r => l.tips ∪ r.tips

end SpeciesTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The kernel of a branch -/

/-- The clocks of `k` coalescences. -/
noncomputable abbrev clocksK (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Measure (Fin k → Sym2 (Finset ι) → ℝ) :=
  Measure.pi fun _ : Fin k => clocks (Sym2 (Finset ι))

theorem measurable_runUntil_state (Λ : ℝ ≃o ℝ) (top : ℝ) (k : ℕ) (t₀ : ℝ) :
    Measurable fun x : (Finset (Finset ι) × Gen ι) × (Fin k → Sym2 (Finset ι) → ℝ) =>
      runUntil Λ top k x.1.1 x.1.2 t₀ x.2 :=
  measurable_comp_discrete
    (g := fun 𝒜 (x : (Finset (Finset ι) × Gen ι) × (Fin k → Sym2 (Finset ι) → ℝ)) =>
      runUntil Λ top k 𝒜 x.1.2 t₀ x.2)
    (fun 𝒜 => (measurable_runUntil Λ top k 𝒜).comp
      (measurable_fst.snd.prodMk (measurable_const.prodMk measurable_snd)))
    measurable_fst.fst

theorem measurable_run_state (Λ : ℝ ≃o ℝ) (k : ℕ) (t₀ : ℝ) :
    Measurable fun x : (Finset (Finset ι) × Gen ι) × (Fin k → Sym2 (Finset ι) → ℝ) =>
      run Λ k x.1.1 x.1.2 t₀ x.2 :=
  measurable_comp_discrete
    (g := fun 𝒜 (x : (Finset (Finset ι) × Gen ι) × (Fin k → Sym2 (Finset ι) → ℝ)) =>
      run Λ k 𝒜 x.1.2 t₀ x.2)
    (fun 𝒜 => (measurable_run Λ k 𝒜).comp
      (measurable_fst.snd.prodMk (measurable_const.prodMk measurable_snd)))
    measurable_fst.fst

/-- The state with the clocks of `k` coalescences beside it. -/
noncomputable def withClocks (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Kernel (Finset (Finset ι) × Gen ι) ((Finset (Finset ι) × Gen ι) × (Fin k → Sym2 (Finset ι) → ℝ)) :=
  Kernel.deterministic id measurable_id ×ₖ Kernel.const _ (clocksK ι k)

instance (k : ℕ) : IsMarkovKernel (withClocks ι k) := by
  unfold withClocks; infer_instance

theorem lintegral_withClocks (k : ℕ) (x : Finset (Finset ι) × Gen ι)
    {g : (Finset (Finset ι) × Gen ι) × (Fin k → Sym2 (Finset ι) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂withClocks ι k x = ∫⁻ E, g (x, E) ∂clocksK ι k := by
  rw [withClocks, Kernel.lintegral_deterministic_prod _ _ _ hg, Kernel.const_apply]
  rfl

/-- The coalescent on one branch, from height `t₀` stopped at `top`, as a kernel on states. -/
noncomputable def branchK (Λ : ℝ ≃o ℝ) (top : ℝ) (k : ℕ) (t₀ : ℝ) :
    Kernel (Finset (Finset ι) × Gen ι) (Finset (Finset ι) × Gen ι) :=
  (withClocks ι k).map fun x => runUntil Λ top k x.1.1 x.1.2 t₀ x.2

instance (Λ : ℝ ≃o ℝ) (top : ℝ) (k : ℕ) (t₀ : ℝ) : IsMarkovKernel (branchK (ι := ι) Λ top k t₀) :=
  Kernel.IsMarkovKernel.map _ (measurable_runUntil_state Λ top k t₀)

theorem lintegral_branchK (Λ : ℝ ≃o ℝ) (top : ℝ) (k : ℕ) (t₀ : ℝ) (x : Finset (Finset ι) × Gen ι)
    {F : Finset (Finset ι) × Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂branchK Λ top k t₀ x = ∫⁻ y, F y ∂coalUntil Λ top k x.1 x.2 t₀ := by
  rw [branchK, Kernel.lintegral_map _ (measurable_runUntil_state Λ top k t₀) _ hF,
    lintegral_withClocks k x (g := fun y => F (runUntil Λ top k y.1.1 y.1.2 t₀ y.2))
      (hF.comp (measurable_runUntil_state Λ top k t₀)), coalUntil,
    lintegral_map hF (measurable_runUntil_clocks _ _ _ _ _ _)]

/-- **The kernel of a branch is the coalescent stopped at the top of the branch.** -/
theorem branchK_apply (Λ : ℝ ≃o ℝ) (top : ℝ) (k : ℕ) (t₀ : ℝ) (x : Finset (Finset ι) × Gen ι) :
    branchK Λ top k t₀ x = coalUntil Λ top k x.1 x.2 t₀ := by
  ext s hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_branchK _ _ _ _ _ (measurable_one.indicator hs)]

/-- The coalescent above the root, from height `t₀`, as a kernel from states to genealogies. -/
noncomputable def rootK (Λ : ℝ ≃o ℝ) (k : ℕ) (t₀ : ℝ) : Kernel (Finset (Finset ι) × Gen ι) (Gen ι) :=
  (withClocks ι k).map fun x => run Λ k x.1.1 x.1.2 t₀ x.2

instance (Λ : ℝ ≃o ℝ) (k : ℕ) (t₀ : ℝ) : IsMarkovKernel (rootK (ι := ι) Λ k t₀) :=
  Kernel.IsMarkovKernel.map _ (measurable_run_state Λ k t₀)

theorem lintegral_rootK (Λ : ℝ ≃o ℝ) (k : ℕ) (t₀ : ℝ) (x : Finset (Finset ι) × Gen ι)
    {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, F G ∂rootK Λ k t₀ x = ∫⁻ G, F G ∂coal Λ k x.1 x.2 t₀ := by
  rw [rootK, Kernel.lintegral_map _ (measurable_run_state Λ k t₀) _ hF,
    lintegral_withClocks k x (g := fun y => F (run Λ k y.1.1 y.1.2 t₀ y.2))
      (hF.comp (measurable_run_state Λ k t₀)), coal,
    lintegral_map hF (measurable_run_clocks _ _ _ _ _)]

/-- **The kernel above the root is the coalescent.** -/
theorem rootK_apply (Λ : ℝ ≃o ℝ) (k : ℕ) (t₀ : ℝ) (x : Finset (Finset ι) × Gen ι) :
    rootK Λ k t₀ x = coal Λ k x.1 x.2 t₀ := by
  ext s hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_rootK _ _ _ _ (measurable_one.indicator hs)]

/-! ### Pooling at a speciation -/

/-- Run `κ` from the genealogy of the state, and pool the blocks it returns with those of the state. -/
noncomputable def poolK (κ : Kernel (Gen ι) (Finset (Finset ι) × Gen ι)) :
    Kernel (Finset (Finset ι) × Gen ι) (Finset (Finset ι) × Gen ι) :=
  (Kernel.deterministic Prod.fst measurable_fst ×ₖ κ.comap Prod.snd measurable_snd).map
    fun x => (x.1 ∪ x.2.1, x.2.2)

theorem measurable_pool :
    Measurable fun x : Finset (Finset ι) × (Finset (Finset ι) × Gen ι) => (x.1 ∪ x.2.1, x.2.2) := by
  refine Measurable.prodMk ?_ measurable_snd.snd
  exact measurable_comp_discrete (g := fun 𝒜 (x : Finset (Finset ι) × (Finset (Finset ι) × Gen ι)) =>
    𝒜 ∪ x.2.1) (fun 𝒜 => measurable_comp_discrete
      (g := fun 𝒜' (_ : Finset (Finset ι) × (Finset (Finset ι) × Gen ι)) => 𝒜 ∪ 𝒜')
      (fun _ => measurable_const) measurable_snd.fst) measurable_fst

instance (κ : Kernel (Gen ι) (Finset (Finset ι) × Gen ι)) [IsMarkovKernel κ] :
    IsMarkovKernel (poolK κ) := by
  unfold poolK
  exact Kernel.IsMarkovKernel.map _ measurable_pool

theorem lintegral_poolK (κ : Kernel (Gen ι) (Finset (Finset ι) × Gen ι)) [IsSFiniteKernel κ]
    (x : Finset (Finset ι) × Gen ι) {F : Finset (Finset ι) × Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂poolK κ x = ∫⁻ y, F (x.1 ∪ y.1, y.2) ∂κ x.2 := by
  rw [poolK, Kernel.lintegral_map _ measurable_pool _ hF]
  exact (Kernel.lintegral_deterministic_prod measurable_fst (κ.comap Prod.snd measurable_snd) x
    (g := fun y => F (y.1 ∪ y.2.1, y.2.2)) (hF.comp measurable_pool)).trans
      (by rw [Kernel.comap_apply])

/-! ### The model -/

/-- The number of coalescences allowed above the root: enough for all the gene tips. -/
abbrev mscSteps (ι : Type*) [Fintype ι] : ℕ := Fintype.card ι - 1

/-- The number of coalescences allowed on a branch: at least the number of blocks of any state, so
the run on a branch always stops at the top and not for want of steps. Any larger number gives the
same law. -/
abbrev branchSteps (ι : Type*) [Fintype ι] : ℕ := 2 ^ Fintype.card ι

theorem card_le_branchSteps (𝒜 : Finset (Finset ι)) : 𝒜.card ≤ branchSteps ι + 1 := by
  have := Finset.card_le_univ 𝒜
  rw [Fintype.card_finset] at this
  show 𝒜.card ≤ 2 ^ Fintype.card ι + 1
  omega

/-- The blocks and genealogy at the bottom of the branch above the root of `t`, from the genealogy
`T`: at a species, each of its gene tips on its own; at a speciation, the lineages reaching the tops
of the two daughter branches, pooled. -/
noncomputable def below : SpeciesTree ι → Kernel (Gen ι) (Finset (Finset ι) × Gen ι)
  | .leaf A _ _ =>
    Kernel.deterministic (fun T => (A.image fun i => {i}, T)) (measurable_const.prodMk measurable_id)
  | .node h _ l r =>
    poolK (branchK r.rate h (branchSteps ι) r.bottom ∘ₖ below r) ∘ₖ
      (branchK l.rate h (branchSteps ι) l.bottom ∘ₖ below l)

/-- The blocks and genealogy at height `top` on the branch above the root of `t`. -/
noncomputable def above (t : SpeciesTree ι) (top : ℝ) : Kernel (Gen ι) (Finset (Finset ι) × Gen ι) :=
  branchK t.rate top (branchSteps ι) t.bottom ∘ₖ below t

instance isMarkovKernel_below : ∀ t : SpeciesTree ι, IsMarkovKernel (below t)
  | .leaf _ _ _ => by unfold below; infer_instance
  | .node _ _ l r => by
    have := isMarkovKernel_below l
    have := isMarkovKernel_below r
    unfold below; infer_instance

instance (t : SpeciesTree ι) (top : ℝ) : IsMarkovKernel (above t top) := by
  unfold above; infer_instance

theorem below_node (h : ℝ) (Λ : ℝ ≃o ℝ) (l r : SpeciesTree ι) :
    below (.node h Λ l r) = poolK (above r h) ∘ₖ above l h := rfl

/-- **The multispecies coalescent**: the law of the genealogy of the gene tips, sampled at the
heights `s`. Up the species tree, each branch runs the coalescent stopped at its top; above the root
the coalescent runs to the end. -/
noncomputable def msc (t : SpeciesTree ι) (s : ι → ℝ) : Measure (Gen ι) :=
  (rootK t.rate (mscSteps ι) t.bottom ∘ₖ below t) (startGen s)

instance (t : SpeciesTree ι) (s : ι → ℝ) : IsProbabilityMeasure (msc t s) := by
  unfold msc; infer_instance

/-! ### Unfolding the model -/

/-- The branch above `t` runs the stopped coalescent from what reaches its bottom. -/
theorem lintegral_above (t : SpeciesTree ι) (top : ℝ) (T : Gen ι)
    {F : Finset (Finset ι) × Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂above t top T
      = ∫⁻ x, ∫⁻ y, F y ∂coalUntil t.rate top (branchSteps ι) x.1 x.2 t.bottom ∂below t T := by
  rw [above, Kernel.lintegral_comp _ _ _ hF]
  exact lintegral_congr fun x => lintegral_branchK _ _ _ _ x hF

/-- **At a speciation the lineages reaching the tops of the two daughter branches are pooled**: the
left daughter runs first, then the right one from the genealogy the left one left. -/
theorem lintegral_below_node (h : ℝ) (Λ : ℝ ≃o ℝ) (l r : SpeciesTree ι) (T : Gen ι)
    {F : Finset (Finset ι) × Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂below (.node h Λ l r) T
      = ∫⁻ x, ∫⁻ y, F (x.1 ∪ y.1, y.2) ∂above r h x.2 ∂above l h T := by
  rw [below_node, Kernel.lintegral_comp _ _ _ hF]
  exact lintegral_congr fun x => lintegral_poolK _ x hF

/-- The genealogy from the state at the bottom of the root branch. -/
theorem lintegral_msc (t : SpeciesTree ι) (s : ι → ℝ) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, F G ∂msc t s
      = ∫⁻ x, ∫⁻ G, F G ∂coal t.rate (mscSteps ι) x.1 x.2 t.bottom ∂below t (startGen s) := by
  rw [msc, Kernel.lintegral_comp _ _ _ hF]
  exact lintegral_congr fun x => lintegral_rootK _ _ _ x hF

/-- **One species: the multispecies coalescent is the coalescent.** With all the gene tips in one
species whose branch starts at `b`, the genealogy has the law of the coalescent from height `b`. -/
theorem msc_leaf_univ (b : ℝ) (Λ : ℝ ≃o ℝ) (s : ι → ℝ) :
    msc (.leaf Finset.univ b Λ) s = prior Λ s b := by
  rw [msc, Kernel.comp_apply, below, Kernel.deterministic_apply, Measure.dirac_bind
    (Kernel.measurable _)]
  exact rootK_apply _ _ _ _

end PhyloLean
