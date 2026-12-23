import PhyloLean.Cites
import PhyloLean.MultiSpecies.Model
import PhyloLean.Coalescent.LineageCount

/-!
# The density of the multispecies coalescent

On one branch, from the state `(𝒜, T, t₀)` and stopped at `top`, the coalescent makes `j` merges, of
the pairs `L 0, …, L (j-1)` at the heights `x 0, …, x (j-1)`, and the blocks left then survive to the
top. Its law is a sum over `j` and `L` of a density in `x`: the product of the densities of the
merges, each below the top, and the probability that nothing more merges by the top. Up the species
tree the density of the gene genealogy is the product of these over the branches, with the density
of the coalescent above the root.

| Object | Meaning |
|---|---|
| `stopDens Λ top j 𝒜 T t₀ L x` | `∏ varStepDens` of the merges `L` at heights `x ≤ top`, times `survUntil` of the state reached |
| `endState j 𝒜 T L x` | the blocks and genealogy after the merges `L` at heights `x` |
| `histSum Λ top F j 𝒜 T t₀` | `∑_L ∫ stopDens · F(endState) dx` over the histories of length `j` |

| Theorem | Statement |
|---|---|
| `histSum_zero`, `histSum_succ` | no merge: `survUntil · F(𝒜, T)`; one more merge: first a merge of `p` at `σ ≤ top`, then the rest |
| `lintegral_coalUntil_eq` | **the law of the coalescent stopped at the top of a branch, as a sum over the histories of a density** |
| `lintegral_above_eq` | **the branch above each node of the species tree contributes this density** |
| `survUntil_constRate` | for a constant population size `θ`, the survival is `exp(-∫_{(t₀, top]} C(k(u), 2) du / θ)` |
-/

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The density of a history on one branch -/

open Classical in
/-- The density of the merges `L` at the heights `x`, all at or below `top`, on a branch with time
change `Λ`, followed by no merge up to `top`. -/
noncomputable def stopDens (Λ : ℝ ≃o ℝ) (top : ℝ) : (j : ℕ) → Finset (Finset ι) → Gen ι → ℝ →
    (Fin j → Sym2 (Finset ι)) → (Fin j → ℝ) → ℝ≥0∞
  | 0, 𝒜, T, t₀, _, _ => survUntil Λ top 𝒜 T t₀
  | j + 1, 𝒜, T, t₀, L, x =>
    if L 0 ∈ pairsOf 𝒜 ∧ x 0 ≤ top then
      varStepDens Λ 𝒜 T t₀ (L 0) (x 0) *
        stopDens Λ top j (mergePair 𝒜 (L 0)) (mergeState 𝒜 T (x 0) (L 0)).2.1 (x 0)
          (fun i => L i.succ) (fun i => x i.succ)
    else 0

/-- The blocks and genealogy after the merges `L` at the heights `x`. -/
def endState : (j : ℕ) → Finset (Finset ι) → Gen ι → (Fin j → Sym2 (Finset ι)) → (Fin j → ℝ) →
    Finset (Finset ι) × Gen ι
  | 0, 𝒜, T, _, _ => (𝒜, T)
  | j + 1, 𝒜, T, L, x =>
    endState j (mergePair 𝒜 (L 0)) (mergeState 𝒜 T (x 0) (L 0)).2.1
      (fun i => L i.succ) (fun i => x i.succ)

/-- The part of the law of the stopped coalescent with `j` merges, integrated against `F`. -/
noncomputable def histSum (Λ : ℝ ≃o ℝ) (top : ℝ) (F : Finset (Finset ι) × Gen ι → ℝ≥0∞) (j : ℕ)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) : ℝ≥0∞ :=
  ∑ L : Fin j → Sym2 (Finset ι),
    ∫⁻ x : Fin j → ℝ, stopDens Λ top j 𝒜 T t₀ L x * F (endState j 𝒜 T L x)

/-! ### Measurability -/

theorem measurable_survUntil (Λ : ℝ ≃o ℝ) (top : ℝ) (𝒜 : Finset (Finset ι)) :
    Measurable fun y : Gen ι × ℝ => survUntil Λ top 𝒜 y.1 y.2 := by
  unfold survUntil
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.neg ?_))
  refine Finset.measurable_sum _ fun q _ => ?_
  exact (measurable_const.sub ((measurable_orderIso Λ).comp (measurable_pairStart q))).max
    measurable_const

attribute [local irreducible] survUntil varStepDens mergeState in
theorem measurable_stopDens (Λ : ℝ ≃o ℝ) (top : ℝ) (j : ℕ) :
    ∀ (𝒜 : Finset (Finset ι)) (L : Fin j → Sym2 (Finset ι)),
    Measurable fun y : Gen ι × ℝ × (Fin j → ℝ) => stopDens Λ top j 𝒜 y.1 y.2.1 L y.2.2 := by
  induction j with
  | zero =>
    intro 𝒜 L
    simp only [stopDens]
    exact (measurable_survUntil Λ top 𝒜).comp (measurable_fst.prodMk measurable_snd.fst)
  | succ j ih =>
    intro 𝒜 L
    simp only [stopDens]
    have hx0 : Measurable fun y : Gen ι × ℝ × (Fin (j + 1) → ℝ) => y.2.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd.snd
    have hrest : Measurable fun y : Gen ι × ℝ × (Fin (j + 1) → ℝ) => fun i : Fin j => y.2.2 i.succ :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd.snd
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (MeasurableSet.const _).inter (measurableSet_le hx0 measurable_const)
    · refine Measurable.mul ?_ ?_
      · exact (measurable_varStepDens Λ 𝒜 (L 0)).comp
          (measurable_fst.prodMk (measurable_snd.fst.prodMk hx0))
      · exact (ih (mergePair 𝒜 (L 0)) fun i => L i.succ).comp
          ((((measurable_mergeState 𝒜 (L 0)).comp (measurable_fst.prodMk hx0)).snd.fst).prodMk
            (hx0.prodMk hrest))

theorem measurable_endState (j : ℕ) :
    ∀ (𝒜 : Finset (Finset ι)) (L : Fin j → Sym2 (Finset ι)),
    Measurable fun y : Gen ι × (Fin j → ℝ) => endState j 𝒜 y.1 L y.2 := by
  induction j with
  | zero => intro 𝒜 L; exact measurable_const.prodMk measurable_fst
  | succ j ih =>
    intro 𝒜 L
    simp only [endState]
    have hx0 : Measurable fun y : Gen ι × (Fin (j + 1) → ℝ) => y.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    have hrest : Measurable fun y : Gen ι × (Fin (j + 1) → ℝ) => fun i : Fin j => y.2 i.succ :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd
    exact (ih (mergePair 𝒜 (L 0)) fun i => L i.succ).comp
      ((((measurable_mergeState 𝒜 (L 0)).comp (measurable_fst.prodMk hx0)).snd.fst).prodMk hrest)

theorem measurable_histTerm (Λ : ℝ ≃o ℝ) (top : ℝ) {F : Finset (Finset ι) × Gen ι → ℝ≥0∞}
    (hF : Measurable F) (j : ℕ) (𝒜 : Finset (Finset ι)) (L : Fin j → Sym2 (Finset ι)) :
    Measurable fun y : (Gen ι × ℝ) × (Fin j → ℝ) =>
      stopDens Λ top j 𝒜 y.1.1 y.1.2 L y.2 * F (endState j 𝒜 y.1.1 L y.2) :=
  ((measurable_stopDens Λ top j 𝒜 L).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
    (hF.comp ((measurable_endState j 𝒜 L).comp (measurable_fst.fst.prodMk measurable_snd)))

theorem measurable_histSum (Λ : ℝ ≃o ℝ) (top : ℝ) {F : Finset (Finset ι) × Gen ι → ℝ≥0∞}
    (hF : Measurable F) (j : ℕ) (𝒜 : Finset (Finset ι)) :
    Measurable fun y : Gen ι × ℝ => histSum Λ top F j 𝒜 y.1 y.2 :=
  Finset.measurable_sum _ fun L _ => (measurable_histTerm Λ top hF j 𝒜 L).lintegral_prod_right'

/-! ### One merge at a time -/

/-- Integrating over the heights, the first height apart from the others. -/
theorem lintegral_fin_succ {j : ℕ} {g : ℝ × (Fin j → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : Fin (j + 1) → ℝ, g (x 0, fun i => x i.succ) = ∫⁻ σ, ∫⁻ x', g (σ, x') := by
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => (volume : Measure ℝ)) 0
  have hrw : ∀ x : Fin (j + 1) → ℝ, g (x 0, fun i => x i.succ)
      = g (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0 x) := fun x => rfl
  simp_rw [hrw]
  rw [volume_pi, mp.lintegral_comp hg, lintegral_prod _ hg.aemeasurable]
  rfl

theorem histSum_zero (Λ : ℝ ≃o ℝ) (top : ℝ) (F : Finset (Finset ι) × Gen ι → ℝ≥0∞)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    histSum Λ top F 0 𝒜 T t₀ = survUntil Λ top 𝒜 T t₀ * F (𝒜, T) := by
  simp only [histSum, stopDens, endState, Finset.univ_unique, Finset.sum_singleton]
  rw [lintegral_const, volume_pi, Measure.pi_of_empty]
  simp

open Classical in
attribute [local irreducible] survUntil varStepDens mergeState in
/-- **One more merge**: the histories of length `j + 1` are a merge of a pair `p` at a height
`σ ≤ top`, with density `varStepDens`, followed by a history of length `j` from the merged state. -/
theorem histSum_succ (Λ : ℝ ≃o ℝ) (top : ℝ) {F : Finset (Finset ι) × Gen ι → ℝ≥0∞}
    (hF : Measurable F) (j : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    histSum Λ top F (j + 1) 𝒜 T t₀
      = ∑ p ∈ pairsOf 𝒜, ∫⁻ σ in Set.Iic top, varStepDens Λ 𝒜 T t₀ p σ *
          histSum Λ top F j (mergePair 𝒜 p) (mergeState 𝒜 T σ p).2.1 σ := by
  -- the rest, after a merge of `p` at `σ`
  let K : Sym2 (Finset ι) → (Fin j → Sym2 (Finset ι)) → ℝ × (Fin j → ℝ) → ℝ≥0∞ := fun p L y =>
    stopDens Λ top j (mergePair 𝒜 p) (mergeState 𝒜 T y.1 p).2.1 y.1 L y.2 *
      F (endState j (mergePair 𝒜 p) (mergeState 𝒜 T y.1 p).2.1 L y.2)
  have hK : ∀ p L, Measurable (K p L) := fun p L =>
    (measurable_histTerm Λ top hF j (mergePair 𝒜 p) L).comp
      (((((measurable_mergeState 𝒜 p).comp (measurable_const.prodMk measurable_fst)).snd.fst).prodMk
        measurable_fst).prodMk measurable_snd)
  have hv : ∀ p, Measurable fun σ : ℝ => varStepDens Λ 𝒜 T t₀ p σ := fun p =>
    (measurable_varStepDens Λ 𝒜 p).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let g : Sym2 (Finset ι) → (Fin j → Sym2 (Finset ι)) → ℝ × (Fin j → ℝ) → ℝ≥0∞ := fun p L y =>
    if p ∈ pairsOf 𝒜 ∧ y.1 ≤ top then varStepDens Λ 𝒜 T t₀ p y.1 * K p L y else 0
  have hg : ∀ p L, Measurable (g p L) := fun p L =>
    Measurable.ite ((MeasurableSet.const _).inter (measurableSet_le measurable_fst measurable_const))
      (((hv p).comp measurable_fst).mul (hK p L)) measurable_const
  -- split the history and the heights
  have hsplit : ∀ L : Fin (j + 1) → Sym2 (Finset ι),
      ∫⁻ x : Fin (j + 1) → ℝ, stopDens Λ top (j + 1) 𝒜 T t₀ L x * F (endState (j + 1) 𝒜 T L x)
        = ∫⁻ σ, ∫⁻ x', g (L 0) (fun i => L i.succ) (σ, x') := by
    intro L
    rw [← lintegral_fin_succ (hg (L 0) fun i => L i.succ)]
    refine lintegral_congr fun x => ?_
    simp only [stopDens, endState, g, K]
    split_ifs <;> simp [mul_assoc]
  have hinner : ∀ p L σ, ∫⁻ x', g p L (σ, x')
      = if p ∈ pairsOf 𝒜 ∧ σ ≤ top then varStepDens Λ 𝒜 T t₀ p σ * ∫⁻ x', K p L (σ, x') else 0 := by
    intro p L σ
    simp only [g]
    split_ifs
    · exact lintegral_const_mul _ ((hK p L).comp (measurable_const.prodMk measurable_id))
    · simp
  have hsum : ∀ L : Fin (j + 1) → Sym2 (Finset ι),
      ∫⁻ x : Fin (j + 1) → ℝ, stopDens Λ top (j + 1) 𝒜 T t₀ L x * F (endState (j + 1) 𝒜 T L x)
        = (fun q : Sym2 (Finset ι) × (Fin j → Sym2 (Finset ι)) =>
            ∫⁻ σ, if q.1 ∈ pairsOf 𝒜 ∧ σ ≤ top then
              varStepDens Λ 𝒜 T t₀ q.1 σ * ∫⁻ x', K q.1 q.2 (σ, x') else 0)
            (L 0, fun i => L i.succ) := by
    intro L
    rw [hsplit]
    simp only [hinner]
  rw [histSum]
  simp_rw [hsum]
  rw [← (Fin.consEquiv fun _ : Fin (j + 1) => Sym2 (Finset ι)).sum_comp]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  rw [Fintype.sum_prod_type]
  rw [← Finset.sum_subset (Finset.subset_univ (pairsOf 𝒜))]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hmeas : ∀ L : Fin j → Sym2 (Finset ι), Measurable fun σ : ℝ =>
        (if p ∈ pairsOf 𝒜 ∧ σ ≤ top then
          varStepDens Λ 𝒜 T t₀ p σ * ∫⁻ x', K p L (σ, x') else 0) := fun L =>
      Measurable.ite ((MeasurableSet.const _).inter (measurableSet_le measurable_id measurable_const))
        ((hv p).mul (hK p L).lintegral_prod_right') measurable_const
    rw [← lintegral_finsetSum _ fun L _ => hmeas L, ← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun σ => ?_
    by_cases hσ : σ ≤ top
    · rw [Set.indicator_of_mem (show σ ∈ Set.Iic top from hσ)]
      simp only [hp, hσ, and_self, ↓reduceIte, histSum, K]
      rw [Finset.mul_sum]
    · rw [Set.indicator_of_notMem (show σ ∉ Set.Iic top from hσ)]
      simp [hσ]
  · intro p _ hp
    refine Finset.sum_eq_zero fun L _ => ?_
    simp [hp]

/-! ### The law of the stopped coalescent -/

attribute [local irreducible] varStepDens mergeState histSum survUntil in
/-- **The law of the coalescent stopped at the top of a branch.** With enough steps for the blocks
present, the integral of `F` is the sum over the number `j` of merges and their pairs `L` of
`∫ stopDens · F(endState) dx`: the density of the merges below the top, times the probability that
nothing more merges by the top. -/
@[cites tavare1984 takahata1989
  "the coalescent within a branch, stopped at its top"]
theorem lintegral_coalUntil_eq {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ) (top : ℝ)
    {F : Finset (Finset ι) × Gen ι → ℝ≥0∞} (hF : Measurable F) (k : ℕ) :
    ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ), 𝒜.card ≤ k + 1 →
    ∫⁻ S, F S ∂coalUntil Λ top k 𝒜 T t₀ = ∑' j, histSum Λ top F j 𝒜 T t₀ := by
  induction k with
  | zero =>
    intro 𝒜 T t₀ h𝒜
    have h0 : pairsOf 𝒜 = ∅ := by
      rw [← Finset.card_eq_zero, card_pairsOf]
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have hrest : ∀ j, histSum Λ top F (j + 1) 𝒜 T t₀ = 0 := by
      intro j
      simp [histSum_succ Λ top hF, h0]
    simp only [hrest, tsum_zero, add_zero, histSum_zero, survUntil_of_card_le_one Λ top h𝒜, one_mul,
      coalUntil_zero]
    exact lintegral_dirac' _ hF
  | succ k ih =>
    intro 𝒜 T t₀ h𝒜
    rw [lintegral_coalUntil_succ hΛ top k 𝒜 T t₀ hF, tsum_eq_zero_add' CompleteLattice.summable,
      histSum_zero]
    congr 1
    simp_rw [histSum_succ Λ top hF]
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmerge : (mergePair 𝒜 p).card ≤ k + 1 := by
      induction p using Sym2.ind with
      | _ X Y =>
        obtain ⟨hne, hX, hY⟩ := isPair_mk_iff.1 (mem_pairsOf.1 hp)
        have := card_mergeBlocks_le hX hY hne
        simp only [mergePair_mk]
        omega
    have hm : ∀ j, Measurable fun σ : ℝ => varStepDens Λ 𝒜 T t₀ p σ *
        histSum Λ top F j (mergePair 𝒜 p) (mergeState 𝒜 T σ p).2.1 σ := fun j =>
      ((measurable_varStepDens Λ 𝒜 p).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
        ((measurable_histSum Λ top hF j (mergePair 𝒜 p)).comp
          ((((measurable_mergeState 𝒜 p).comp
            (measurable_const.prodMk measurable_id)).snd.fst).prodMk measurable_id))
    rw [← lintegral_tsum fun j => (hm j).aemeasurable]
    refine lintegral_congr fun σ => ?_
    rw [ih _ _ _ hmerge, mul_comm, ENNReal.tsum_mul_left]

/-! ### Up the species tree -/

/-- **The branch above each node of the species tree contributes the density of the stopped
coalescent**: from the state at the bottom of the branch, the merges on the branch have density
`stopDens` with the time change of the branch. -/
theorem lintegral_above_eq (t : SpeciesTree ι) (hΛ : DiffOffCountable t.rate) (top : ℝ) (T : Gen ι)
    {F : Finset (Finset ι) × Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂above t top T
      = ∫⁻ x, ∑' j, histSum t.rate top F j x.1 x.2 t.bottom ∂below t T := by
  rw [lintegral_above t top T hF]
  exact lintegral_congr fun x =>
    lintegral_coalUntil_eq hΛ top hF _ x.1 x.2 t.bottom (card_le_branchSteps x.1)

/-! ### The survival in terms of the number of lineages -/

/-- For a constant population size `θ`, the probability that nothing merges by `top` is
`exp(-∫_{(t₀, top]} C(k(u), 2) du / θ)`, with `k(u)` the number of lineages present at `u`. -/
theorem survUntil_constRate {θ : ℝ} (hθ : 0 < θ) (top : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t₀ : ℝ) :
    survUntil (constRate θ hθ) top 𝒜 T t₀
      = ENNReal.ofReal
          (Real.exp (-(∫ u in Set.Ioc t₀ top, ((lineages 𝒜 T t₀ u).choose 2 : ℝ)) / θ)) := by
  rw [survUntil, ← sum_pairStart_eq_integral]
  congr 2
  rw [neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [constRate_apply]
  rw [← mul_sub, inv_mul_eq_div, ← max_div_div_right hθ.le, zero_div]

end PhyloLean
