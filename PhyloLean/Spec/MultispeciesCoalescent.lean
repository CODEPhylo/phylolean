import PhyloLean.Exec.MSCCorrect
import PhyloLean.MultiSpecies.Loci
import PhyloLean.MultiSpecies.TreeDensity
import PhyloLean.Spec.Oriented
import PhyloLean.Spec.PhyloCTMCBranchRates

/-!
# The multispecies coalescent on a species tree with a vector of population sizes

The multispecies coalescent in the form of a PhyloSpec component
`MultispeciesCoalescent(speciesTree, populationSizes, taxa)`: the species tree is a time-tree on all
the species, `populationSizes` a vector of positive sizes, one for each branch of the species tree,
and each gene tip (the taxa of the gene tree) has a species and a sampling age. PhyloSpec has no
such component yet, so nothing here is tagged as a binding.

**The order of the sizes.** A branch of the species tree is named by its clade, the set of species
below it. The branch above the root has a size too, so a tree on `k` species has `2k - 1` sizes. The
entry at position `i` is the size of the `i`-th clade of the species tree, ordered by size and then
colexicographically, by the order of the species (`cladeIndex`, `Substitution/BranchRates.lean`).
The root clade comes last, at position `2k - 2`, so the other branches take the positions that the
rates of `PhyloCTMC(tree, qMatrix, branchRates)` have. PhyloSpec leaves the order open
(CODEPhylo/phylospec#211).

**The species and the gene tips.** The species map `a` and the sampling ages `s` are data. A species
may have no gene tip. Lineages coalesce in the branch of a species from the age of the species in
the species tree, or from their sampling age when it is above.

| Object | Meaning |
|---|---|
| `OrientedTimeTree.speciesTree a ρ o` | the species tree of the library from a time-tree `o` on the species, the size `ρ C` on the branch above the clade `C` |
| `Spec.numClades σ` | `2k - 1`, the number of clades of a tree on the `k` species `σ` |
| `Spec.cladeSizesOf N K` | the size of each clade of a tree with the clades `K`, read from the vector `N` |
| `Spec.speciesTreeOf a N o` | the species tree of `o` with the sizes `N` |
| `Spec.multispeciesDens a N S s` | **the density of the gene tree** in the species tree `S`, a time-tree |
| `Spec.multispeciesCoalescent a s` | **the distribution of the gene tree**, with the arguments `(S, N)` |
| `Spec.multispeciesCoalescentOriented a s` | the same on oriented gene trees |

| Theorem | Statement |
|---|---|
| `OrientedTimeTree.wellFormed_speciesTree`, `diff_speciesTree`, `tips_speciesTree_eq_univ` | the species tree of a well-formed time-tree on all the species meets the hypotheses of `mscTree_eq_withDensity` |
| `OrientedTimeTree.Iso.mscDens_speciesTree` | **the density does not depend on the orientation of the species tree** |
| `Spec.cladeSizesOf_eq`, `Spec.cladeIndex_root` | each clade has an entry of the vector, the root clade the last |
| `Spec.measurable_multispeciesDens` | the density is measurable jointly in the species tree, the sizes and the gene tree |
| `Spec.multispeciesCoalescent_law` | **the law is `mscTree` of the species tree, for any orientation of it** |
| `Spec.multispeciesCoalescent_dens_eq` | the density at a gene tree is `exp (logMSC …)`, or `0` where the gene tree does not fit in the species tree |
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### The time change of a constant size -/

/-- The rate at which a pair of lineages coalesces under `sizeRate N`. -/
noncomputable def sizeRateSlope (N : ℝ) : ℝ := if 0 < N then N⁻¹ else 1

theorem measurable_sizeRateSlope : Measurable sizeRateSlope :=
  Measurable.ite measurableSet_Ioi measurable_inv measurable_const

theorem sizeRate_apply (N y : ℝ) : sizeRate N y = sizeRateSlope N * y := by
  unfold sizeRate sizeRateSlope
  split_ifs with h
  · show N⁻¹ * y = _
    rfl
  · show (1 : ℝ)⁻¹ * y = _
    rw [inv_one]

theorem deriv_sizeRate (N y : ℝ) : deriv (sizeRate N) y = sizeRateSlope N := by
  have e : (sizeRate N : ℝ → ℝ) = fun y => sizeRateSlope N * y := funext (sizeRate_apply N)
  rw [e]
  exact ((hasDerivAt_id y).const_mul (sizeRateSlope N)).deriv.trans (mul_one _)

theorem diffOffCountable_sizeRate (N : ℝ) : DiffOffCountable (sizeRate N) := by
  unfold sizeRate
  split_ifs with h
  · exact diffOffCountable_of_isConstRate h (isConstRate_constRate N h)
  · exact diffOffCountable_of_isConstRate one_pos (isConstRate_constRate 1 one_pos)

variable {σ : Type*} [DecidableEq σ] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The species tree of a time-tree on the species -/

namespace OrientedTimeTree

/-- **The species tree of the library from a time-tree on the species.** The species `i` carries the
gene tips `j` with `a j = i`, and the branch above the clade `C` has the constant population size
`ρ C`. -/
noncomputable def speciesTree (a : ι → σ) (ρ : Finset σ → ℝ) : OrientedTimeTree σ → SpeciesTree ι
  | leaf i t => .leaf (Finset.univ.filter fun j => a j = i) t (sizeRate (ρ {i}))
  | node h l r => .node h (sizeRate (ρ (tips l ∪ tips r))) (speciesTree a ρ l) (speciesTree a ρ r)

variable (a : ι → σ) (ρ : Finset σ → ℝ)

/-- The gene tips below a species tree are those of its species. -/
theorem tips_speciesTree : ∀ o : OrientedTimeTree σ,
    (o.speciesTree a ρ).tips = Finset.univ.filter fun j => a j ∈ o.tips
  | leaf i t => by ext j; simp [speciesTree, SpeciesTree.tips]
  | node h l r => by
    ext j
    simp [speciesTree, SpeciesTree.tips, tips_speciesTree l, tips_speciesTree r]

theorem bottom_speciesTree (o : OrientedTimeTree σ) : (o.speciesTree a ρ).bottom = o.height := by
  cases o <;> rfl

/-- It is the species tree over the species themselves, carried to the gene tips by `a`. -/
theorem genes_speciesTree [Fintype σ] : ∀ o : OrientedTimeTree σ,
    (o.speciesTree id ρ).genes a = o.speciesTree a ρ
  | leaf i t => by simp [speciesTree, SpeciesTree.genes]
  | node h l r => by
    simp [speciesTree, SpeciesTree.genes, genes_speciesTree l, genes_speciesTree r]

/-- The species tree of a well-formed time-tree is well formed. -/
theorem wellFormed_speciesTree : ∀ {o : OrientedTimeTree σ}, o.WellFormed →
    (o.speciesTree a ρ).WellFormed
  | leaf _ _, _ => trivial
  | node h l r, ⟨hd, hl, hr, hwl, hwr⟩ => by
    refine ⟨?_, ?_, ?_, wellFormed_speciesTree hwl, wellFormed_speciesTree hwr⟩
    · rw [bottom_speciesTree]; exact hl
    · rw [bottom_speciesTree]; exact hr
    · rw [tips_speciesTree, tips_speciesTree, Finset.disjoint_left]
      intro j hj hj'
      exact Finset.disjoint_left.1 hd (Finset.mem_filter.1 hj).2 (Finset.mem_filter.1 hj').2

/-- Its time changes are differentiable. -/
theorem diff_speciesTree : ∀ o : OrientedTimeTree σ, (o.speciesTree a ρ).Diff
  | leaf _ _ => diffOffCountable_sizeRate _
  | node _ l r => ⟨diffOffCountable_sizeRate _, diff_speciesTree l, diff_speciesTree r⟩

/-- The species of a time-tree on all the species carry all the gene tips. -/
theorem tips_speciesTree_eq_univ [Fintype σ] {o : OrientedTimeTree σ}
    (ho : o.tips = Finset.univ) : (o.speciesTree a ρ).tips = Finset.univ := by
  rw [tips_speciesTree, ho]; simp

/-! ### The orientation of the species tree -/

section Orientation

variable {a ρ} {o o' : OrientedTimeTree σ}

theorem Iso.tips_speciesTree (h : Iso o o') :
    (o'.speciesTree a ρ).tips = (o.speciesTree a ρ).tips := by
  rw [OrientedTimeTree.tips_speciesTree, OrientedTimeTree.tips_speciesTree, h.tips_eq]

theorem Iso.low_speciesTree (h : Iso o o') :
    (o'.speciesTree a ρ).low = (o.speciesTree a ρ).low := by
  induction h with
  | leaf i t => rfl
  | node k hl hr ihl ihr => simp only [speciesTree, SpeciesTree.low, ihl, ihr]
  | swap k hl hr ihl ihr =>
    simp only [speciesTree, SpeciesTree.low, ihl, ihr]
    rw [min_comm (SpeciesTree.low _) (SpeciesTree.low _)]

theorem Iso.surv_speciesTree (h : Iso o o') : ∀ (top : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t₀ u : ℝ), (o'.speciesTree a ρ).surv top 𝒜 T t₀ u = (o.speciesTree a ρ).surv top 𝒜 T t₀ u := by
  induction h with
  | leaf i t => intros; rfl
  | node k hl hr ihl ihr =>
    intro top 𝒜 T t₀ u
    simp only [speciesTree, SpeciesTree.surv, ihl, ihr, hl.tips_eq, hr.tips_eq,
      hl.tips_speciesTree, hr.tips_speciesTree]
  | @swap k l l' r r' hl hr ihl ihr =>
    intro top 𝒜 T t₀ u
    have e : tips r' ∪ tips l' = tips l ∪ tips r := by
      rw [hl.tips_eq, hr.tips_eq, Finset.union_comm]
    have e' : (r'.speciesTree a ρ).tips ∪ (l'.speciesTree a ρ).tips
        = (l.speciesTree a ρ).tips ∪ (r.speciesTree a ρ).tips := by
      rw [hl.tips_speciesTree, hr.tips_speciesTree, Finset.union_comm]
    simp only [speciesTree, SpeciesTree.surv, ihl, ihr, e, e']
    ring

theorem Iso.stepUntil_speciesTree (h : Iso o o') : ∀ (top : ℝ) (𝒜 : Finset (Finset ι))
    (T : Gen ι) (t₀ : ℝ) (p : Sym2 (Finset ι)) (u : ℝ),
    (o'.speciesTree a ρ).stepUntil top 𝒜 T t₀ p u
      = (o.speciesTree a ρ).stepUntil top 𝒜 T t₀ p u := by
  induction h with
  | leaf i t => intros; rfl
  | node k hl hr ihl ihr =>
    intro top 𝒜 T t₀ p u
    simp only [speciesTree, SpeciesTree.stepUntil, ihl, ihr, hl.tips_eq, hr.tips_eq,
      hl.tips_speciesTree, hr.tips_speciesTree, hl.surv_speciesTree, hr.surv_speciesTree]
  | @swap k l l' r r' hl hr ihl ihr =>
    intro top 𝒜 T t₀ p u
    have e : tips r' ∪ tips l' = tips l ∪ tips r := by
      rw [hl.tips_eq, hr.tips_eq, Finset.union_comm]
    have e' : (r'.speciesTree a ρ).tips ∪ (l'.speciesTree a ρ).tips
        = (l.speciesTree a ρ).tips ∪ (r.speciesTree a ρ).tips := by
      rw [hl.tips_speciesTree, hr.tips_speciesTree, Finset.union_comm]
    simp only [speciesTree, SpeciesTree.stepUntil, ihl, ihr, e, e', hl.surv_speciesTree,
      hr.surv_speciesTree]
    ring

/-- The density of the next coalescence does not depend on the orientation of the species tree. -/
theorem Iso.mscStep_speciesTree (h : Iso o o') :
    mscStep (o'.speciesTree a ρ) = mscStep (o.speciesTree a ρ) := by
  funext 𝒜 T t₀ p u
  cases h with
  | leaf i t => rfl
  | node k hl hr =>
    simp only [speciesTree, mscStep, hl.tips_eq, hr.tips_eq, hl.tips_speciesTree,
      hr.tips_speciesTree, hl.surv_speciesTree, hr.surv_speciesTree, hl.stepUntil_speciesTree,
      hr.stepUntil_speciesTree]
  | @swap k l l' r r' hl hr =>
    have e : tips r' ∪ tips l' = tips l ∪ tips r := by
      rw [hl.tips_eq, hr.tips_eq, Finset.union_comm]
    have e' : (r'.speciesTree a ρ).tips ∪ (l'.speciesTree a ρ).tips
        = (l.speciesTree a ρ).tips ∪ (r.speciesTree a ρ).tips := by
      rw [hl.tips_speciesTree, hr.tips_speciesTree, Finset.union_comm]
    simp only [speciesTree, mscStep, e, e', hl.surv_speciesTree, hr.surv_speciesTree,
      hl.stepUntil_speciesTree, hr.stepUntil_speciesTree]
    ring

/-- **The density of the gene tree does not depend on the orientation of the species tree.** -/
theorem Iso.mscDens_speciesTree (h : Iso o o') (s : ι → ℝ) :
    mscDens (o'.speciesTree a ρ) s = mscDens (o.speciesTree a ρ) s := by
  rw [mscDens, mscDens, h.mscStep_speciesTree, h.low_speciesTree]

end Orientation

end OrientedTimeTree

/-! ### The density is finite -/

theorem varStepDens_ne_top (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) (u : ℝ) : varStepDens Λ 𝒜 T t₀ p u ≠ ∞ := by
  rw [varStepDens_eq]
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

theorem SpeciesTree.surv_ne_top : ∀ (t : SpeciesTree ι) (top : ℝ) (𝒜 : Finset (Finset ι))
    (T : Gen ι) (t₀ u : ℝ), t.surv top 𝒜 T t₀ u ≠ ∞
  | leaf _ _ _, _, _, _, _, _ => ENNReal.ofReal_ne_top
  | node h _ l r, _, _, _, _, _ =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (surv_ne_top l h _ _ _ _) (surv_ne_top r h _ _ _ _))
      ENNReal.ofReal_ne_top

theorem SpeciesTree.stepUntil_ne_top : ∀ (t : SpeciesTree ι) (top : ℝ) (𝒜 : Finset (Finset ι))
    (T : Gen ι) (t₀ : ℝ) (p : Sym2 (Finset ι)) (u : ℝ), t.stepUntil top 𝒜 T t₀ p u ≠ ∞
  | leaf _ _ _, _, _, _, _, _, _ => by
    unfold stepUntil
    split_ifs
    · exact varStepDens_ne_top _ _ _ _ _ _
    · exact ENNReal.zero_ne_top
  | node h _ l r, _, _, _, _, _, _ => by
    unfold stepUntil
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (stepUntil_ne_top l h _ _ _ _ _) (surv_ne_top r h _ _ _ _),
        ENNReal.mul_ne_top (surv_ne_top l h _ _ _ _) (stepUntil_ne_top r h _ _ _ _ _)⟩,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (surv_ne_top l h _ _ _ _)
        (surv_ne_top r h _ _ _ _)) ?_⟩
    split_ifs
    · exact varStepDens_ne_top _ _ _ _ _ _
    · exact ENNReal.zero_ne_top

theorem mscStep_ne_top (t : SpeciesTree ι) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) (u : ℝ) : mscStep t 𝒜 T t₀ p u ≠ ∞ := by
  cases t with
  | leaf A b Λ =>
    simp only [mscStep]
    split_ifs
    · exact varStepDens_ne_top _ _ _ _ _ _
    · exact ENNReal.zero_ne_top
  | node h Λ l r =>
    unfold mscStep
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (l.stepUntil_ne_top h _ _ _ _ _) (r.surv_ne_top h _ _ _ _),
        ENNReal.mul_ne_top (l.surv_ne_top h _ _ _ _) (r.stepUntil_ne_top h _ _ _ _ _)⟩,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (l.surv_ne_top h _ _ _ _)
        (r.surv_ne_top h _ _ _ _)) ?_⟩
    split_ifs
    · exact varStepDens_ne_top _ _ _ _ _ _
    · exact ENNReal.zero_ne_top

/-- The density of the gene tree is finite. -/
theorem mscDens_ne_top [Nonempty ι] (t : SpeciesTree ι) (s : ι → ℝ) (g : TimeTree ι) :
    mscDens t s g ≠ ∞ := by
  unfold mscDens treeDensOf
  refine ENNReal.sum_ne_top.2 fun r _ => ?_
  split_ifs
  · exact histDensOf_ne_top (mscStep_ne_top t) _ _ _ _ _ _
  · exact ENNReal.zero_ne_top

/-! ### Joint measurability in the species tree, the sizes and the gene tree -/

section Measurability

variable {Ψ : Type*} [MeasurableSpace Ψ]

theorem measurable_survUntil_sizeRate {N top t₀ : Ψ → ℝ} {T : Ψ → Gen ι} (hN : Measurable N)
    (htop : Measurable top) (hT : Measurable T) (ht : Measurable t₀) (𝒜 : Finset (Finset ι)) :
    Measurable fun y => survUntil (sizeRate (N y)) (top y) 𝒜 (T y) (t₀ y) := by
  unfold survUntil
  simp only [sizeRate_apply]
  have hr := measurable_sizeRateSlope.comp hN
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.neg ?_))
  refine Finset.measurable_sum _ fun q _ => ?_
  exact ((hr.mul htop).sub (hr.mul ((measurable_pairStart q).comp (hT.prodMk ht)))).max
    measurable_const

theorem measurable_varStepDens_sizeRate {N t₀ u : Ψ → ℝ} {T : Ψ → Gen ι} (hN : Measurable N)
    (hT : Measurable T) (ht : Measurable t₀) (hu : Measurable u) (𝒜 : Finset (Finset ι))
    (p : Sym2 (Finset ι)) :
    Measurable fun y => varStepDens (sizeRate (N y)) 𝒜 (T y) (t₀ y) p (u y) := by
  simp only [varStepDens_eq, sizeRate_apply, deriv_sizeRate]
  have hr := measurable_sizeRateSlope.comp hN
  have hp : ∀ q, Measurable fun y => pairStart (T y) (t₀ y) q := fun q =>
    (measurable_pairStart q).comp (hT.prodMk ht)
  refine Measurable.ite (measurableSet_lt (hp p) hu) ?_ measurable_const
  refine ENNReal.measurable_ofReal.comp (hr.mul (Real.measurable_exp.comp (Measurable.neg ?_)))
  exact Finset.measurable_sum _ fun q _ =>
    ((hr.mul hu).sub (hr.mul (hp q))).max measurable_const

open OrientedTimeTree

variable (a : ι → σ) {G : Ψ → Gen σ} {ρ : Ψ → Finset σ → ℝ} {T : Ψ → Gen ι} {t₀ u : Ψ → ℝ}

theorem measurable_surv_ofShape (hG : Measurable G) (hρ : ∀ C, Measurable fun y => ρ y C)
    (hT : Measurable T) (ht : Measurable t₀) (hu : Measurable u) (𝒜 : Finset (Finset ι)) :
    ∀ (τ : Shape σ) {top : Ψ → ℝ}, Measurable top → Measurable fun y =>
      ((ofShape τ (G y)).speciesTree a (ρ y)).surv (top y) 𝒜 (T y) (t₀ y) (u y)
  | .leaf i, top, htop => by
    simp only [ofShape, speciesTree, SpeciesTree.surv]
    exact measurable_survUntil_sizeRate (hρ _) (hu.min htop) hT
      (ht.max ((measurable_entry' i i).comp hG)) _
  | .node l r, top, htop => by
    have hh : Measurable fun y => G y l.someTip r.someTip := (measurable_entry' _ _).comp hG
    simp only [ofShape, speciesTree, SpeciesTree.surv, tips_speciesTree, tips_ofShape]
    exact ((measurable_surv_ofShape hG hρ hT ht hu 𝒜 l hh).mul
      (measurable_surv_ofShape hG hρ hT ht hu 𝒜 r hh)).mul
      (measurable_survUntil_sizeRate (hρ _) (hu.min htop) hT (ht.max hh) _)

open Classical in
theorem measurable_stepUntil_ofShape (hG : Measurable G) (hρ : ∀ C, Measurable fun y => ρ y C)
    (hT : Measurable T) (ht : Measurable t₀) (hu : Measurable u) (𝒜 : Finset (Finset ι))
    (p : Sym2 (Finset ι)) :
    ∀ (τ : Shape σ) {top : Ψ → ℝ}, Measurable top → Measurable fun y =>
      ((ofShape τ (G y)).speciesTree a (ρ y)).stepUntil (top y) 𝒜 (T y) (t₀ y) p (u y)
  | .leaf i, top, htop => by
    simp only [ofShape, speciesTree, SpeciesTree.stepUntil]
    exact Measurable.ite ((MeasurableSet.const _).inter (measurableSet_le hu htop))
      (measurable_varStepDens_sizeRate (hρ _) hT (ht.max ((measurable_entry' i i).comp hG)) hu _ p)
      measurable_const
  | .node l r, top, htop => by
    have hh : Measurable fun y => G y l.someTip r.someTip := (measurable_entry' _ _).comp hG
    have sl := measurable_surv_ofShape a hG hρ hT ht hu 𝒜 l hh
    have sr := measurable_surv_ofShape a hG hρ hT ht hu 𝒜 r hh
    simp only [ofShape, speciesTree, SpeciesTree.stepUntil, tips_speciesTree, tips_ofShape]
    exact (((measurable_stepUntil_ofShape hG hρ hT ht hu 𝒜 p l hh).mul sr).add
      (sl.mul (measurable_stepUntil_ofShape hG hρ hT ht hu 𝒜 p r hh))).add
      ((sl.mul sr).mul
        (Measurable.ite ((MeasurableSet.const _).inter (measurableSet_le hu htop))
          (measurable_varStepDens_sizeRate (hρ _) hT (ht.max hh) hu _ p) measurable_const))

open Classical in
theorem measurable_mscStep_ofShape (hG : Measurable G) (hρ : ∀ C, Measurable fun y => ρ y C)
    (hT : Measurable T) (ht : Measurable t₀) (hu : Measurable u) (𝒜 : Finset (Finset ι))
    (p : Sym2 (Finset ι)) (τ : Shape σ) : Measurable fun y =>
      mscStep ((ofShape τ (G y)).speciesTree a (ρ y)) 𝒜 (T y) (t₀ y) p (u y) := by
  cases τ with
  | leaf i =>
    simp only [ofShape, speciesTree, mscStep]
    exact Measurable.ite (MeasurableSet.const _)
      (measurable_varStepDens_sizeRate (hρ _) hT (ht.max ((measurable_entry' i i).comp hG)) hu _ p)
      measurable_const
  | node l r =>
    have hh : Measurable fun y => G y l.someTip r.someTip := (measurable_entry' _ _).comp hG
    have sl := measurable_surv_ofShape a hG hρ hT ht hu 𝒜 l hh
    have sr := measurable_surv_ofShape a hG hρ hT ht hu 𝒜 r hh
    simp only [ofShape, speciesTree, mscStep, tips_speciesTree, tips_ofShape]
    exact (((measurable_stepUntil_ofShape a hG hρ hT ht hu 𝒜 p l hh).mul sr).add
      (sl.mul (measurable_stepUntil_ofShape a hG hρ hT ht hu 𝒜 p r hh))).add
      ((sl.mul sr).mul
        (Measurable.ite (MeasurableSet.const _)
          (measurable_varStepDens_sizeRate (hρ _) hT (ht.max hh) hu _ p) measurable_const))

theorem measurable_low_ofShape (hG : Measurable G) : ∀ τ : Shape σ,
    Measurable fun y => ((ofShape τ (G y)).speciesTree a (ρ y)).low
  | .leaf i => (measurable_entry' i i).comp hG
  | .node l r => ((measurable_entry' l.someTip r.someTip).comp hG).min
      ((measurable_low_ofShape hG l).min (measurable_low_ofShape hG r))

/-- The density on tree space is measurable jointly in a parameter of the step density and of the
starting height, and the tree. -/
theorem measurable_treeDensOf_start_param
    {D : Ψ → Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hD : ∀ (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)),
      Measurable fun y : Ψ × (Gen ι × ℝ × ℝ) => D y.1 𝒜 y.2.1 y.2.2.1 p y.2.2.2)
    (s : ι → ℝ) (ht : Measurable t₀) :
    Measurable fun z : Ψ × TimeTree ι => treeDensOf (D z.1) s (t₀ z.1) z.2 := by
  unfold treeDensOf
  refine Finset.measurable_sum _ fun r _ => Measurable.ite ?_ ?_ measurable_const
  · exact measurable_snd (TimeTree.measurable_toGen (measurableSet_rankedOfGen_eq_some r.1))
  · have hx : Measurable fun z : Ψ × TimeTree ι => rankHeights z.2.toGen (Fintype.card ι - 1) :=
      ((measurable_rankHeights _).comp TimeTree.measurable_toGen).comp measurable_snd
    exact (measurable_histDensOf_param hD _ _ _).comp
      (measurable_fst.prodMk (measurable_const.prodMk ((ht.comp measurable_fst).prodMk hx)))

/-- For species trees of one shape the density of the gene tree is measurable jointly in the heights
of the species tree, the sizes and the gene tree. -/
theorem measurable_mscDens_ofShape (hG : Measurable G) (hρ : ∀ C, Measurable fun y => ρ y C)
    (s : ι → ℝ) (τ : Shape σ) : Measurable fun z : Ψ × TimeTree ι =>
      mscDens ((ofShape τ (G z.1)).speciesTree a (ρ z.1)) s z.2 :=
  measurable_treeDensOf_start_param
    (D := fun y => mscStep ((ofShape τ (G y)).speciesTree a (ρ y)))
    (fun 𝒜 p => measurable_mscStep_ofShape a (hG.comp measurable_fst)
      (fun C => (hρ C).comp measurable_fst) measurable_snd.fst measurable_snd.snd.fst
      measurable_snd.snd.snd 𝒜 p τ) s (measurable_low_ofShape a hG τ)

end Measurability

/-! ### The distribution -/

namespace Spec

variable {σ : Type*} [Fintype σ] [LinearOrder σ] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of clades of a rooted binary tree on all the species, the root clade included: the
number of branches of a species tree, the branch above the root included. -/
abbrev numClades (σ : Type*) [Fintype σ] : ℕ := 2 * Fintype.card σ - 1

/-- The population size of each clade of a species tree with the clades `K`, read from a vector of
positive sizes in the order of the clades. -/
noncomputable def cladeSizesOf (N : Fin (numClades σ) → PositiveReal) (K : Finset (Finset σ)) :
    Finset σ → ℝ :=
  vecRates (fun i => (N i : ℝ)) K

theorem cladeSizesOf_pos (N : Fin (numClades σ) → PositiveReal) (K : Finset (Finset σ))
    (C : Finset σ) : 0 < cladeSizesOf N K C :=
  vecRates_pos (fun i => (N i).2) K C

theorem card_clusters_eq_numClades {S : TimeTree σ} (hS : S.tips = Finset.univ) :
    S.clusters.card = numClades σ := by
  rw [TimeTree.card_clusters, ← TimeTree.card_tips, hS, Finset.card_univ]

/-- Every clade of a species tree on all the species has a position in the vector. -/
theorem cladeIndex_lt_numClades {S : TimeTree σ} (hS : S.tips = Finset.univ) {C : Finset σ}
    (hC : C ∈ S.clusters) : cladeIndex S.clusters C < numClades σ :=
  card_clusters_eq_numClades hS ▸ cladeIndex_lt_card hC

/-- **The size of a clade is the entry at its position**; the value `vecRates` has past the end of
the vector is not read. -/
theorem cladeSizesOf_eq {S : TimeTree σ} (hS : S.tips = Finset.univ)
    (N : Fin (numClades σ) → PositiveReal) {C : Finset σ} (hC : C ∈ S.clusters) :
    cladeSizesOf N S.clusters C = N ⟨cladeIndex S.clusters C, cladeIndex_lt_numClades hS hC⟩ := by
  unfold cladeSizesOf vecRates
  rw [dite_eq_left (cladeIndex_lt_numClades hS hC)]

/-- **The root clade is the last**: the size of the branch above the root is the entry `2k - 2`. -/
theorem cladeIndex_root {S : TimeTree σ} (hS : S.tips = Finset.univ) :
    cladeIndex S.clusters S.tips = numClades σ - 1 := by
  have h1 := cladeIndex_lt_numClades hS (TimeTree.tips_mem_clusters S)
  have h2 := (cladeIndex_lt_iff (TimeTree.tips_mem_clusters S)
    (fun D hD => TimeTree.subset_tips_of_mem_clusters hD) (TimeTree.tips_mem_clusters S)).not.2
      (not_not.2 rfl)
  rw [card_clusters_eq_numClades hS] at h2
  omega

/-- **The species tree of the library from the arguments of the component**: the time-tree `o` on
the species, the population sizes `N` in the order of its clades, and the species `a j` of each gene
tip `j`. -/
noncomputable def speciesTreeOf (a : ι → σ) (N : Fin (numClades σ) → PositiveReal)
    (o : OrientedTimeTree σ) : SpeciesTree ι :=
  o.speciesTree a (cladeSizesOf N o.clusters)

/-- **The density of the gene tree in the species tree `S`** with the population sizes `N`:
`mscDens` of the species tree of any orientation of `S`. -/
noncomputable def multispeciesDens (a : ι → σ) (N : Fin (numClades σ) → PositiveReal)
    (S : TimeTree σ) (s : ι → ℝ) : TimeTree ι → ℝ≥0∞ :=
  Quotient.lift (fun o => mscDens (speciesTreeOf a N o.1) s)
    (fun _ _ (h : OrientedTimeTree.Iso _ _) => by
      simp only [speciesTreeOf, h.clusters_eq, h.mscDens_speciesTree]) S

theorem multispeciesDens_mk (a : ι → σ) (N : Fin (numClades σ) → PositiveReal)
    (o : OrientedTimeTree σ) (ho : o.WellFormed) (s : ι → ℝ) :
    multispeciesDens a N (TimeTree.mk o ho) s = mscDens (speciesTreeOf a N o) s := rfl

/-- **The density is measurable jointly in the sizes, the species tree and the gene tree.** -/
theorem measurable_multispeciesDens (a : ι → σ) (s : ι → ℝ) :
    Measurable fun z : ((Fin (numClades σ) → PositiveReal) × TimeTree σ) × TimeTree ι =>
      multispeciesDens a z.1.1 z.1.2 s z.2 := by
  have hg : ∀ τ : Shape σ, Measurable
      fun z : ((Fin (numClades σ) → PositiveReal) × TimeTree σ) × TimeTree ι =>
        mscDens ((OrientedTimeTree.ofShape τ z.1.2.toGen).speciesTree a
          (cladeSizesOf z.1.1 τ.clusters)) s z.2 := fun τ =>
    measurable_mscDens_ofShape a
      (G := fun y : (Fin (numClades σ) → PositiveReal) × TimeTree σ => y.2.toGen)
      (ρ := fun y => cladeSizesOf y.1 τ.clusters)
      (TimeTree.measurable_toGen.comp measurable_snd)
      (fun C => measurable_vecRates (fun i => measurable_subtype_coe.comp
        ((measurable_pi_apply i).comp measurable_fst)) τ.clusters C) s τ
  have key : ∀ (τ : Shape σ) (z : ((Fin (numClades σ) → PositiveReal) × TimeTree σ) × TimeTree ι),
      z.1.2 ∈ TimeTree.shapeSet τ → multispeciesDens a z.1.1 z.1.2 s z.2
        = mscDens ((OrientedTimeTree.ofShape τ z.1.2.toGen).speciesTree a
          (cladeSizesOf z.1.1 τ.clusters)) s z.2 := fun τ z hz => by
    conv_lhs => rw [TimeTree.eq_mk_ofShape hz]
    rw [multispeciesDens_mk, speciesTreeOf, OrientedTimeTree.clusters_ofShape]
  intro B hB
  have e : (fun z : ((Fin (numClades σ) → PositiveReal) × TimeTree σ) × TimeTree ι =>
      multispeciesDens a z.1.1 z.1.2 s z.2) ⁻¹' B
      = ⋃ τ : Shape σ, ((fun z => z.1.2) ⁻¹' TimeTree.shapeSet τ) ∩
        (fun z => mscDens ((OrientedTimeTree.ofShape τ z.1.2.toGen).speciesTree a
          (cladeSizesOf z.1.1 τ.clusters)) s z.2) ⁻¹' B := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hzB
      obtain ⟨o, ho, hz⟩ := TimeTree.exists_rep z.1.2
      have hτ : z.1.2 ∈ TimeTree.shapeSet (OrientedTimeTree.shape o) :=
        hz ▸ TimeTree.mem_shapeSet_shape ho
      exact ⟨_, hτ, key _ z hτ ▸ hzB⟩
    · rintro ⟨τ, hτ, hzB⟩
      rw [key τ z hτ]
      exact hzB
  rw [e]
  exact MeasurableSet.iUnion fun τ =>
    ((measurable_snd.comp measurable_fst) (TimeTree.measurableSet_shapeSet τ)).inter (hg τ hB)

variable [Nonempty ι]

/-- **For each species tree and vector of sizes, the law of the gene tree is the reference measure
with the density `multispeciesDens`**, for any orientation `o` of the species tree. -/
theorem mscTree_speciesTreeOf (a : ι → σ) (N : Fin (numClades σ) → PositiveReal)
    (o : OrientedTimeTree σ) (ho : o.WellFormed) (htips : o.tips = Finset.univ) (s : ι → ℝ) :
    mscTree (speciesTreeOf a N o) s
      = (refMeasure s).withDensity (multispeciesDens a N (TimeTree.mk o ho) s) :=
  mscTree_eq_withDensity _ (OrientedTimeTree.wellFormed_speciesTree a _ ho)
    (OrientedTimeTree.diff_speciesTree a _ o) (OrientedTimeTree.tips_speciesTree_eq_univ a _ htips)
    s

/-- The arguments: the species tree, on all the species, and the population sizes in the order of
its clades. -/
abbrev MultispeciesArgs (σ : Type*) [Fintype σ] [LinearOrder σ] : Type _ :=
  FullTree σ × (Fin (numClades σ) → PositiveReal)

/-- **`MultispeciesCoalescent(speciesTree, populationSizes, taxa)`**: the gene tree of the gene tips
`ι`, the tip `j` of the species `a j` and sampled at the age `s j`, in the species tree, with the
constant population size `populationSizes[i]` on the branch above the `i`-th clade of the species
tree, by size and then colexicographically, the root clade last. -/
@[cites rannala2003]
noncomputable def multispeciesCoalescent (a : ι → σ) (s : ι → NonNegativeReal) :
    PSDistribution (MultispeciesArgs σ) (TimeTree ι) where
  ref := refMeasure fun j => (s j : ℝ)
  dens x := multispeciesDens a x.2 x.1.1 fun j => (s j : ℝ)
  measurable_dens := by
    have hm : Measurable fun z : MultispeciesArgs σ × TimeTree ι => ((z.1.2, z.1.1.1), z.2) :=
      ((measurable_snd.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd
    have h := (measurable_multispeciesDens a fun j => (s j : ℝ)).comp hm
    simp only [Function.comp_def] at h
    exact h
  dens_ne_top x g := by
    obtain ⟨o, ho, h⟩ := TimeTree.exists_rep x.1.1
    rw [h, multispeciesDens_mk]
    exact mscDens_ne_top _ _ _
  isProb x := by
    obtain ⟨o, ho, h⟩ := TimeTree.exists_rep x.1.1
    have ht : o.tips = Finset.univ := by
      have h1 := x.1.2
      rw [h] at h1
      exact h1
    rw [h, ← mscTree_speciesTreeOf a x.2 o ho ht]
    infer_instance

/-- **The law of `MultispeciesCoalescent(speciesTree = S, populationSizes = N, taxa)` is the
multispecies coalescent `mscTree` in the species tree of any orientation `o` of `S`.** -/
theorem multispeciesCoalescent_law (a : ι → σ) (s : ι → NonNegativeReal) (o : OrientedTimeTree σ)
    (ho : o.WellFormed) (htips : (TimeTree.mk o ho).tips = Finset.univ)
    (N : Fin (numClades σ) → PositiveReal) :
    (multispeciesCoalescent a s).law (⟨TimeTree.mk o ho, htips⟩, N)
      = mscTree (speciesTreeOf a N o) fun j => (s j : ℝ) :=
  (mscTree_speciesTreeOf a N o ho htips _).symm

/-- `MultispeciesCoalescent(speciesTree, populationSizes, taxa)` on oriented gene trees. -/
noncomputable def multispeciesCoalescentOriented (a : ι → σ) (s : ι → NonNegativeReal) :=
  (multispeciesCoalescent a s).oriented (fun j => (s j : ℝ)) (fun j => (s j).2) rfl

end Spec

/-! ### The program -/

section Program

open HTree

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The species tree as the program takes it: `OrientedTimeTree.speciesTree` with lists of gene
tips. -/
noncomputable def OrientedTimeTree.toSTree {σ : Type*} [DecidableEq σ] (a : ι → σ)
    (ρ : Finset σ → ℝ) : OrientedTimeTree σ → STree ℝ ι
  | leaf i t => .leaf (Finset.univ.filter fun j => a j = i).toList t (ρ {i})
  | node h l r => .node h (ρ (tips l ∪ tips r)) (toSTree a ρ l) (toSTree a ρ r)

theorem OrientedTimeTree.toSpecies_toSTree {σ : Type*} [DecidableEq σ] (a : ι → σ)
    (ρ : Finset σ → ℝ) : ∀ o : OrientedTimeTree σ, (o.toSTree a ρ).toSpecies = o.speciesTree a ρ
  | leaf i t => by simp [toSTree, speciesTree, STree.toSpecies]
  | node h l r => by
    simp only [toSTree, speciesTree, STree.toSpecies, toSpecies_toSTree a ρ l,
      toSpecies_toSTree a ρ r]

/-- A species tree given as data is well formed when its sizes are positive and the species tree it
stands for is that of a well-formed time-tree. -/
theorem OrientedTimeTree.wf_toSTree {σ : Type*} [DecidableEq σ] (a : ι → σ) {ρ : Finset σ → ℝ}
    (hρ : ∀ C, 0 < ρ C) : ∀ {o : OrientedTimeTree σ}, o.WellFormed → (o.toSTree a ρ).WF
  | leaf _ _, _ => hρ _
  | node h l r, hw => by
    have hs := wellFormed_speciesTree a ρ hw
    obtain ⟨h1, h2, h3, -, -⟩ := hs
    rw [← toSpecies_toSTree, STree.bottom_toSpecies] at h1 h2
    rw [← toSpecies_toSTree, ← toSpecies_toSTree, STree.tips_toSpecies, STree.tips_toSpecies] at h3
    refine ⟨h1, h2, hρ _, fun j hj hj' => ?_, wf_toSTree a hρ hw.2.2.2.1,
      wf_toSTree a hρ hw.2.2.2.2⟩
    exact Finset.disjoint_left.1 h3 (List.mem_toFinset.2 hj) (List.mem_toFinset.2 hj')

variable [Nonempty ι] {σ : Type*} [Fintype σ] [LinearOrder σ]

/-- **The program computes the density of the distribution.** For a species tree `S` given to the
program that stands for the time-tree `o` with the sizes `N`, and a well-formed gene tree `g` on all
the gene tips with distinct node heights, sampled at the ages `s` of its leaves, the density at `g`
is `exp (logMSC S g)` when every coalescence of `g` is in a branch of `S`, and `0` otherwise. -/
theorem Spec.multispeciesCoalescent_dens_eq (a : ι → σ) (s : ι → Spec.NonNegativeReal)
    (o : OrientedTimeTree σ) (ho : o.WellFormed) (htips : (TimeTree.mk o ho).tips = Finset.univ)
    (N : Fin (Spec.numClades σ) → Spec.PositiveReal) {S : STree ℝ ι} (hS : S.WF)
    (hSo : S.toSpecies = Spec.speciesTreeOf a N o) {g : HTree ℝ ι} (hw : WF g)
    (ht : tipSet g = Finset.univ) (hd : (toOriented g).DistinctHeights)
    (hs : ∀ j, (s j : ℝ) = ages g j) :
    (Spec.multispeciesCoalescent a s).dens (⟨TimeTree.mk o ho, htips⟩, N) (toTime g hw)
      = if mscFits S g then ENNReal.ofReal (Real.exp (logMSC S g)) else 0 := by
  rw [← mscDens_eq hS hw ht hd, hSo, ← funext hs]
  rfl

/-- The species tree `o.toSTree` with the sizes `N` is one the program computes the density with. -/
theorem Spec.multispeciesCoalescent_dens_toSTree (a : ι → σ) (s : ι → Spec.NonNegativeReal)
    (o : OrientedTimeTree σ) (ho : o.WellFormed) (htips : (TimeTree.mk o ho).tips = Finset.univ)
    (N : Fin (Spec.numClades σ) → Spec.PositiveReal) {g : HTree ℝ ι} (hw : WF g)
    (ht : tipSet g = Finset.univ) (hd : (toOriented g).DistinctHeights)
    (hs : ∀ j, (s j : ℝ) = ages g j) :
    (Spec.multispeciesCoalescent a s).dens (⟨TimeTree.mk o ho, htips⟩, N) (toTime g hw)
      = if mscFits (o.toSTree a (Spec.cladeSizesOf N o.clusters)) g then
          ENNReal.ofReal (Real.exp (logMSC (o.toSTree a (Spec.cladeSizesOf N o.clusters)) g))
        else 0 :=
  Spec.multispeciesCoalescent_dens_eq a s o ho htips N
    (OrientedTimeTree.wf_toSTree a (Spec.cladeSizesOf_pos N _) ho)
    (OrientedTimeTree.toSpecies_toSTree a _ o) hw ht hd hs

end Program

end PhyloLean
