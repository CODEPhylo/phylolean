import PhyloLean.Coalescent.VaryingDensity
import PhyloLean.Coalescent.MergeGraft

/-!
# The coalescent stopped at a height

Within one branch of a species tree the lineages coalesce from the bottom of the branch up to its
top, and those still apart at the top are passed to the parent branch. This is the coalescent of
`Coalescent/Genealogy.lean`, driven by the same clocks, with a merge allowed only when its ring is
at or below the top. The time change `Λ` of the branch carries its population sizes: nothing about
them is needed beyond `Λ`.

| Object | Meaning |
|---|---|
| `runUntil Λ top k 𝒜 T t₀ E` | the blocks and genealogy at height `top`, from the state `(𝒜, T, t₀)`, with at most `k` merges |
| `coalUntil Λ top k 𝒜 T t₀` | its law under independent clocks |
| `survUntil Λ top 𝒜 T t₀` | `exp(-∑_q (Λ top - Λ (start q))⁺)`, over the pairs `q` of `𝒜`: no merge by `top` |

| Theorem | Statement |
|---|---|
| `measurable_runUntil` | the stopped run is a measurable function of the genealogy, the time and the clocks |
| `clocks_noMerge` | the probability of no merge by `top` is `survUntil` |
| `lintegral_runUntil_succ` | **one step of the stopped run: no merge, with probability `survUntil`, or a merge of `p` at `σ ≤ top`, with density `varStepDens`, then the stopped run from the new state** |
| `lintegral_coalUntil_succ` | the same for the law `coalUntil` |
| `survUntil_of_card_le_one` | with fewer than two blocks nothing can merge |
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The stopped run -/

open Classical in
/-- The blocks and genealogy at height `top`, from the state `(𝒜, T, t₀)`: each step merges the
first pair to ring if it rings at or below `top`, and otherwise the run stops. At most `k` merges. -/
noncomputable def runUntil (Λ : ℝ ≃o ℝ) (top : ℝ) : (k : ℕ) → Finset (Finset ι) → Gen ι → ℝ →
    (Fin k → Sym2 (Finset ι) → ℝ) → Finset (Finset ι) × Gen ι
  | 0, 𝒜, T, _, _ => (𝒜, T)
  | k + 1, 𝒜, T, t₀, E =>
    if IsPair 𝒜 (firstPair Λ 𝒜 T t₀ (E 0)).2 ∧ (firstPair Λ 𝒜 T t₀ (E 0)).1 ≤ top then
      runUntil Λ top k (mergePair 𝒜 (firstPair Λ 𝒜 T t₀ (E 0)).2)
        (mergeState 𝒜 T (firstPair Λ 𝒜 T t₀ (E 0)).1 (firstPair Λ 𝒜 T t₀ (E 0)).2).2.1
        (firstPair Λ 𝒜 T t₀ (E 0)).1 fun i => E i.succ
    else (𝒜, T)

/-- The law of the stopped run under independent clocks. -/
noncomputable def coalUntil (Λ : ℝ ≃o ℝ) (top : ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t₀ : ℝ) : Measure (Finset (Finset ι) × Gen ι) :=
  (Measure.pi fun _ : Fin k => clocks (Sym2 (Finset ι))).map (runUntil Λ top k 𝒜 T t₀)

/-- The probability that nothing merges by `top`, from the state `(𝒜, T, t₀)`. -/
noncomputable def survUntil (Λ : ℝ ≃o ℝ) (top : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-∑ q ∈ pairsOf 𝒜, max (Λ top - Λ (pairStart T t₀ q)) 0))

theorem survUntil_of_card_le_one (Λ : ℝ ≃o ℝ) (top : ℝ) {𝒜 : Finset (Finset ι)}
    (h : 𝒜.card ≤ 1) (T : Gen ι) (t₀ : ℝ) : survUntil Λ top 𝒜 T t₀ = 1 := by
  have h0 : pairsOf 𝒜 = ∅ := by
    rw [← Finset.card_eq_zero, card_pairsOf]
    exact Nat.choose_eq_zero_of_lt (by omega)
  simp [survUntil, h0]

/-! ### Measurability -/

attribute [local irreducible] firstPair in
theorem measurable_runUntil (Λ : ℝ ≃o ℝ) (top : ℝ) (k : ℕ) : ∀ 𝒜 : Finset (Finset ι),
    Measurable fun x : Gen ι × ℝ × (Fin k → Sym2 (Finset ι) → ℝ) =>
      runUntil Λ top k 𝒜 x.1 x.2.1 x.2.2 := by
  induction k with
  | zero => intro 𝒜; exact measurable_const.prodMk measurable_fst
  | succ k ih =>
    intro 𝒜
    simp only [runUntil]
    have h0 : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        ((x.1, x.2.1, x.2.2 0) : Gen ι × ℝ × (Sym2 (Finset ι) → ℝ)) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_pi_apply (0 : Fin (k + 1))).comp (measurable_snd.comp measurable_snd)))
    have hfp : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        firstPair Λ 𝒜 x.1 x.2.1 (x.2.2 0) := (measurable_firstPair Λ 𝒜).comp h0
    have hrest : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        fun i : Fin k => x.2.2 i.succ :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    refine Measurable.ite ?_ ?_ (measurable_const.prodMk measurable_fst)
    · exact (measurableSet_ok_comp (ok := fun _ p => IsPair 𝒜 p)
        (fun _ => MeasurableSet.const _) hfp.snd).inter (measurableSet_le hfp.fst measurable_const)
    · have hg : ∀ p : Sym2 (Finset ι),
          Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
            runUntil Λ top k (mergePair 𝒜 p)
              (mergeState 𝒜 x.1 (firstPair Λ 𝒜 x.1 x.2.1 (x.2.2 0)).1 p).2.1
              (firstPair Λ 𝒜 x.1 x.2.1 (x.2.2 0)).1 fun i => x.2.2 i.succ := fun p =>
        (ih (mergePair 𝒜 p)).comp
          ((((measurable_mergeState 𝒜 p).comp (measurable_fst.prodMk hfp.fst)).snd.fst).prodMk
            (hfp.fst.prodMk hrest))
      exact measurable_comp_discrete
        (g := fun p (x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ)) =>
          runUntil Λ top k (mergePair 𝒜 p)
            (mergeState 𝒜 x.1 (firstPair Λ 𝒜 x.1 x.2.1 (x.2.2 0)).1 p).2.1
            (firstPair Λ 𝒜 x.1 x.2.1 (x.2.2 0)).1 fun i => x.2.2 i.succ) hg hfp.snd

theorem measurable_runUntil_clocks (Λ : ℝ ≃o ℝ) (top : ℝ) (k : ℕ) (𝒜 : Finset (Finset ι))
    (T : Gen ι) (t₀ : ℝ) : Measurable (runUntil Λ top k 𝒜 T t₀) :=
  (measurable_runUntil Λ top k 𝒜).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

instance (Λ : ℝ ≃o ℝ) (top : ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    IsProbabilityMeasure (coalUntil Λ top k 𝒜 T t₀) :=
  ⟨by rw [coalUntil, Measure.map_apply (measurable_runUntil_clocks Λ top k 𝒜 T t₀)
      MeasurableSet.univ]; simp⟩

/-! ### No merge by the top -/

/-- No merge by `top` is the event that every pair of blocks rings above `top`. -/
theorem noMerge_iff (Λ : ℝ ≃o ℝ) (top : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Sym2 (Finset ι) → ℝ) :
    ¬ (IsPair 𝒜 (firstPair Λ 𝒜 T t₀ E).2 ∧ (firstPair Λ 𝒜 T t₀ E).1 ≤ top)
      ↔ ∀ q ∈ pairsOf 𝒜, top < pairRing Λ T t₀ E q := by
  constructor
  · intro h q hq
    obtain ⟨h1, -, h3⟩ := firstPair_spec Λ 𝒜 T t₀ E ⟨q, mem_pairsOf.1 hq⟩
    exact lt_of_lt_of_le (not_le.1 fun hle => h ⟨h1, hle⟩) (h3 q (mem_pairsOf.1 hq))
  · rintro h ⟨h1, hle⟩
    obtain ⟨-, h2, -⟩ := firstPair_spec Λ 𝒜 T t₀ E ⟨_, h1⟩
    have := h _ (mem_pairsOf.2 h1)
    rw [← h2] at this
    exact absurd hle (not_le.2 this)

/-- **The probability of no merge by `top`** is `exp(-∑_q (Λ top - Λ (start q))⁺)`. -/
theorem clocks_noMerge (Λ : ℝ ≃o ℝ) (top : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    clocks (Sym2 (Finset ι))
        {E | ¬ (IsPair 𝒜 (firstPair Λ 𝒜 T t₀ E).2 ∧ (firstPair Λ 𝒜 T t₀ E).1 ≤ top)}
      = survUntil Λ top 𝒜 T t₀ := by
  classical
  have hset : {E : Sym2 (Finset ι) → ℝ |
        ¬ (IsPair 𝒜 (firstPair Λ 𝒜 T t₀ E).2 ∧ (firstPair Λ 𝒜 T t₀ E).1 ≤ top)}
      = {E | ∀ q ∈ pairsOf 𝒜, Λ top < Λ (pairStart T t₀ q) + 1 * E q} := by
    ext E
    rw [Set.mem_ofPred_eq, noMerge_iff, Set.mem_ofPred_eq]
    refine forall₂_congr fun q _ => ?_
    rw [one_mul, pairRing, lt_ring_iff]
  rw [hset, clocks_survival_finset one_pos, survUntil, div_one]

/-! ### One step -/

/-- The stopped run with `k` more merges, from the state after `p` merges at `σ`, integrated over its
clocks. -/
noncomputable def afterMerge (Λ : ℝ ≃o ℝ) (top : ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (F : Finset (Finset ι) × Gen ι → ℝ≥0∞) (σ : ℝ) (p : Sym2 (Finset ι)) : ℝ≥0∞ :=
  ∫⁻ E, F (runUntil Λ top k (mergePair 𝒜 p) (mergeState 𝒜 T σ p).2.1 σ E)
    ∂Measure.pi fun _ : Fin k => clocks (Sym2 (Finset ι))

theorem measurable_afterMerge (Λ : ℝ ≃o ℝ) (top : ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    {F : Finset (Finset ι) × Gen ι → ℝ≥0∞} (hF : Measurable F) (p : Sym2 (Finset ι)) :
    Measurable fun σ => afterMerge Λ top k 𝒜 T F σ p := by
  have h : Measurable fun y : ℝ × (Fin k → Sym2 (Finset ι) → ℝ) =>
      F (runUntil Λ top k (mergePair 𝒜 p) (mergeState 𝒜 T y.1 p).2.1 y.1 y.2) :=
    hF.comp ((measurable_runUntil Λ top k (mergePair 𝒜 p)).comp
      ((((measurable_mergeState 𝒜 p).comp
        (measurable_const.prodMk measurable_fst)).snd.fst).prodMk
          (measurable_fst.prodMk measurable_snd)))
  exact h.lintegral_prod_right'

attribute [local irreducible] firstPair in
/-- **One step of the coalescent stopped at `top`.** Either nothing merges by `top`, with
probability `survUntil`, and the state is kept; or a pair `p` of blocks merges at a height
`σ ≤ top`, with density `varStepDens`, and the stopped run goes on from the merged state. -/
theorem lintegral_runUntil_succ {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ) (top : ℝ) (k : ℕ)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    {F : Finset (Finset ι) × Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ E, F (runUntil Λ top (k + 1) 𝒜 T t₀ E)
        ∂Measure.pi (fun _ : Fin (k + 1) => clocks (Sym2 (Finset ι)))
      = survUntil Λ top 𝒜 T t₀ * F (𝒜, T)
        + ∑ p ∈ pairsOf 𝒜, ∫⁻ σ in Set.Iic top,
            afterMerge Λ top k 𝒜 T F σ p * varStepDens Λ 𝒜 T t₀ p σ := by
  classical
  set C : Set (Sym2 (Finset ι) → ℝ) :=
    {E | IsPair 𝒜 (firstPair Λ 𝒜 T t₀ E).2 ∧ (firstPair Λ 𝒜 T t₀ E).1 ≤ top} with hC
  have hfp := measurable_firstPair_clocks Λ 𝒜 T t₀
  have hCm : MeasurableSet C :=
    (measurableSet_ok_comp (ok := fun _ p => IsPair 𝒜 p) (fun _ => MeasurableSet.const _)
      hfp.snd).inter (measurableSet_le hfp.fst measurable_const)
  -- split the clocks into the first family and the rest
  let H : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) → ℝ≥0∞ := fun y =>
    F (runUntil Λ top (k + 1) 𝒜 T t₀ (Fin.cons y.1 y.2))
  have hcons : Measurable fun y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) =>
      (Fin.cons y.1 y.2 : Fin (k + 1) → Sym2 (Finset ι) → ℝ) := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; exact measurable_fst
    · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
  have hH : Measurable H := hF.comp ((measurable_runUntil_clocks Λ top (k + 1) 𝒜 T t₀).comp hcons)
  have mp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => clocks (Sym2 (Finset ι))) 0
  have hrw : ∀ E : Fin (k + 1) → Sym2 (Finset ι) → ℝ, F (runUntil Λ top (k + 1) 𝒜 T t₀ E) =
      H (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Sym2 (Finset ι) → ℝ) 0 E) := by
    intro E
    simp only [H]
    congr 2
    exact (Fin.cons_self_tail E).symm
  simp_rw [hrw]
  rw [mp.lintegral_comp hH, lintegral_prod _ hH.aemeasurable]
  -- the inner integral, as a function of the first clocks
  have hinner : ∀ E₀ : Sym2 (Finset ι) → ℝ,
      ∫⁻ E', H (E₀, E') ∂Measure.pi (fun _ : Fin k => clocks (Sym2 (Finset ι)))
        = Cᶜ.indicator (fun _ => F (𝒜, T)) E₀
          + ∑ p ∈ pairsOf 𝒜, {E : Sym2 (Finset ι) → ℝ | (firstPair Λ 𝒜 T t₀ E).2 = p}.indicator
              (fun E => (Set.Iic top).indicator
                (fun σ => afterMerge Λ top k 𝒜 T F σ p) (firstPair Λ 𝒜 T t₀ E).1) E₀ := by
    intro E₀
    by_cases hE : IsPair 𝒜 (firstPair Λ 𝒜 T t₀ E₀).2 ∧ (firstPair Λ 𝒜 T t₀ E₀).1 ≤ top
    · have hsum : ∑ p ∈ pairsOf 𝒜, {E : Sym2 (Finset ι) → ℝ | (firstPair Λ 𝒜 T t₀ E).2 = p}.indicator
            (fun E => (Set.Iic top).indicator
              (fun σ => afterMerge Λ top k 𝒜 T F σ p) (firstPair Λ 𝒜 T t₀ E).1) E₀
          = afterMerge Λ top k 𝒜 T F (firstPair Λ 𝒜 T t₀ E₀).1 (firstPair Λ 𝒜 T t₀ E₀).2 := by
        rw [Finset.sum_eq_single (firstPair Λ 𝒜 T t₀ E₀).2]
        · rw [Set.indicator_of_mem (show E₀ ∈ {E : Sym2 (Finset ι) → ℝ |
              (firstPair Λ 𝒜 T t₀ E).2 = (firstPair Λ 𝒜 T t₀ E₀).2} from rfl),
            Set.indicator_of_mem (show (firstPair Λ 𝒜 T t₀ E₀).1 ∈ Set.Iic top from hE.2)]
        · intro q _ hq
          exact Set.indicator_of_notMem (show E₀ ∉ {E : Sym2 (Finset ι) → ℝ |
            (firstPair Λ 𝒜 T t₀ E).2 = q} from fun h => hq h.symm) _
        · intro h
          exact absurd (mem_pairsOf.2 hE.1) h
      rw [Set.indicator_of_notMem (show E₀ ∉ Cᶜ from fun h => h hE), zero_add, hsum]
      simp only [H, afterMerge, runUntil, Fin.cons_zero, Fin.cons_succ, hE, and_self,
        ↓reduceIte]
    · have hsum : ∑ p ∈ pairsOf 𝒜, {E : Sym2 (Finset ι) → ℝ | (firstPair Λ 𝒜 T t₀ E).2 = p}.indicator
            (fun E => (Set.Iic top).indicator
              (fun σ => afterMerge Λ top k 𝒜 T F σ p) (firstPair Λ 𝒜 T t₀ E).1) E₀ = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        by_cases hpq : (firstPair Λ 𝒜 T t₀ E₀).2 = q
        · rw [Set.indicator_of_mem (show E₀ ∈ {E : Sym2 (Finset ι) → ℝ |
              (firstPair Λ 𝒜 T t₀ E).2 = q} from hpq)]
          exact Set.indicator_of_notMem (fun h => hE ⟨hpq ▸ mem_pairsOf.1 hq, h⟩) _
        · exact Set.indicator_of_notMem hpq _
      rw [Set.indicator_of_mem (show E₀ ∈ Cᶜ from hE), hsum, add_zero]
      simp only [H, runUntil, Fin.cons_zero, hE, ↓reduceIte]
      rw [lintegral_const, measure_univ, mul_one]
  simp_rw [hinner]
  have hterm : ∀ p : Sym2 (Finset ι), Measurable fun E : Sym2 (Finset ι) → ℝ =>
      {E : Sym2 (Finset ι) → ℝ | (firstPair Λ 𝒜 T t₀ E).2 = p}.indicator
        (fun E => (Set.Iic top).indicator
          (fun σ => afterMerge Λ top k 𝒜 T F σ p) (firstPair Λ 𝒜 T t₀ E).1) E := fun p =>
    (((measurable_afterMerge Λ top k 𝒜 T hF p).indicator measurableSet_Iic).comp hfp.fst).indicator
      (hfp.snd (MeasurableSet.of_discrete (s := {p})))
  rw [lintegral_add_left (measurable_const.indicator hCm.compl),
    lintegral_finsetSum _ fun p _ => hterm p, lintegral_indicator_const hCm.compl,
    mul_comm]
  congr 1
  · congr 1
    exact clocks_noMerge Λ top 𝒜 T t₀
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [lintegral_firstPair_var hΛ 𝒜 T t₀ (mem_pairsOf.1 hp)
      ((measurable_afterMerge Λ top k 𝒜 T hF p).indicator measurableSet_Iic),
      ← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun σ => ?_
    by_cases hσ : σ ∈ Set.Iic top
    · simp only [Set.indicator_of_mem hσ]
    · simp only [Set.indicator_of_notMem hσ, zero_mul]

/-- **One step of the coalescent stopped at `top`**, for its law. -/
theorem lintegral_coalUntil_succ {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ) (top : ℝ) (k : ℕ)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    {F : Finset (Finset ι) × Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ S, F S ∂coalUntil Λ top (k + 1) 𝒜 T t₀
      = survUntil Λ top 𝒜 T t₀ * F (𝒜, T)
        + ∑ p ∈ pairsOf 𝒜, ∫⁻ σ in Set.Iic top,
            (∫⁻ S, F S ∂coalUntil Λ top k (mergePair 𝒜 p) (mergeState 𝒜 T σ p).2.1 σ)
              * varStepDens Λ 𝒜 T t₀ p σ := by
  rw [coalUntil, lintegral_map hF (measurable_runUntil_clocks _ _ _ _ _ _),
    lintegral_runUntil_succ hΛ top k 𝒜 T t₀ hF]
  congr 1
  refine Finset.sum_congr rfl fun p _ => lintegral_congr fun σ => ?_
  rw [afterMerge, coalUntil, lintegral_map hF (measurable_runUntil_clocks _ _ _ _ _ _)]

/-- With no merges left the stopped run keeps the state. -/
theorem coalUntil_zero (Λ : ℝ ≃o ℝ) (top : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    coalUntil Λ top 0 𝒜 T t₀ = Measure.dirac (𝒜, T) := by
  rw [coalUntil]
  have : runUntil Λ top 0 𝒜 T t₀ = fun _ => (𝒜, T) := rfl
  rw [this, Measure.map_const, measure_univ, one_smul]

end PhyloLean
