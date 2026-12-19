import PhyloLean.Coalescent.GenDensity

/-!
# The classic Bayesian skyline

The coalescent in which the population size changes after given numbers of coalescences: the
`j`-th coalescence has size `θ_j`, constant within each group of coalescences (Drummond et al.
2005). The size depends on how many coalescences have happened, not on the time, so this is not a
time change of the coalescent.

**The process.** With a constant size `θ` the clock of a pair started at `a` rings at `a + θ E`, `E`
a mean-one exponential variable. So the skyline is the coalescent at rate one (`Λ = refl`) with the
clocks of the `j`-th coalescence scaled by `θ_j`: the clock laws differ from step to step.

| Object | Meaning |
|---|---|
| `clocksSeq μ k` | independent clocks for `k` coalescences, those of the coalescence with `j + 1` still to come having law `μ j` |
| `histDensIdx d` | the density along a history with the step density `d j` when `j + 1` coalescences are still to come |

| `sizeClocks θ` | clocks of mean `θ`: at rate one, a constant size `θ` |
| `skyStepDens θ` | the step density from a partition with `m` blocks: `stepDens (θ (n - m))` |
| `skyPrior θ s t₀`, `skyTreePrior θ s t₀` | **the classic skyline**, the `c`-th coalescence at the size `θ c`, as a law on matrices and on time-trees |

| Theorem | Statement |
|---|---|
| `history_times_law_idx` | **the law of the history and the heights for step-dependent clocks**: as `history_times_law_of` |
| `histDensIdx_eq_histDensOf` | step densities that depend on the step only through the number of blocks are a single one |
| `lintegral_firstPair_sizeClocks` | with clocks of mean `θ` at rate one, the first coalescence has the density `stepDens θ` |
| `skyPrior_ranked_heights` | the heights along the history of each ranked tree have the density `histDensOf (skyStepDens θ)` |
| `skyTreePrior_eq_withDensity` | **`skyTreePrior θ s t₀ = (refMeasure s).withDensity (treeDensOf (skyStepDens θ) s t₀)`** |
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent clocks for `k` coalescences: those of the `i`-th, with `k - i` still to come,
have law `μ (k - 1 - i)`. -/
noncomputable def clocksSeq (μ : ℕ → Measure (Sym2 (Finset ι) → ℝ)) (k : ℕ) :
    Measure (Fin k → Sym2 (Finset ι) → ℝ) :=
  Measure.pi fun i : Fin k => μ (k - 1 - i)

instance (μ : ℕ → Measure (Sym2 (Finset ι) → ℝ)) [∀ j, IsProbabilityMeasure (μ j)] (k : ℕ) :
    IsProbabilityMeasure (clocksSeq μ k) := by
  unfold clocksSeq; infer_instance

/-- The density along a history for the step densities `d`: the product over the coalescences of
`d j`, `j + 1` the number still to come, each from the state reached. -/
noncomputable def histDensIdx (d : ℕ → Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞) :
    (k : ℕ) → Finset (Finset ι) → Gen ι → ℝ → List (Sym2 (Finset ι)) → (Fin k → ℝ) → ℝ≥0∞
  | 0, _, _, _, _, _ => 1
  | _ + 1, _, _, _, [], _ => 0
  | k + 1, 𝒜, T, t₀, p :: L, x =>
    d k 𝒜 T t₀ p (x 0) *
      histDensIdx d k (mergePair 𝒜 p) (mergeState 𝒜 T (x 0) p).2.1 (x 0) L fun i => x i.succ

/-- The density along a history is a measurable function of the genealogy, the time and the
heights. -/
theorem measurable_histDensIdx {d : ℕ → Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hdm : ∀ (j : ℕ) (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)),
      Measurable fun y : Gen ι × ℝ × ℝ => d j 𝒜 y.1 y.2.1 p y.2.2) (k : ℕ) :
    ∀ (𝒜 : Finset (Finset ι)) (L : List (Sym2 (Finset ι))),
    Measurable fun y : Gen ι × ℝ × (Fin k → ℝ) => histDensIdx d k 𝒜 y.1 y.2.1 L y.2.2 := by
  induction k with
  | zero =>
    intro 𝒜 L
    simp only [histDensIdx]
    exact measurable_const
  | succ k ih =>
    intro 𝒜 L
    cases L with
    | nil =>
      simp only [histDensIdx]
      exact measurable_const
    | cons p L =>
      simp only [histDensIdx]
      have hx0 : Measurable fun y : Gen ι × ℝ × (Fin (k + 1) → ℝ) => y.2.2 0 :=
        (measurable_pi_apply (0 : Fin (k + 1))).comp (measurable_snd.comp measurable_snd)
      have h1 : Measurable fun y : Gen ι × ℝ × (Fin (k + 1) → ℝ) =>
          d k 𝒜 y.1 y.2.1 p (y.2.2 0) :=
        (hdm k 𝒜 p).comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hx0))
      have hms : Measurable fun y : Gen ι × ℝ × (Fin (k + 1) → ℝ) =>
          (mergeState 𝒜 y.1 (y.2.2 0) p).2.1 :=
        ((measurable_mergeState 𝒜 p).comp (measurable_fst.prodMk hx0)).snd.fst
      have htail : Measurable fun y : Gen ι × ℝ × (Fin (k + 1) → ℝ) =>
          fun i : Fin k => y.2.2 i.succ :=
        measurable_pi_iff.2 fun i =>
          (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
      exact h1.mul ((ih (mergePair 𝒜 p) L).comp (hms.prodMk (hx0.prodMk htail)))

/-! ### The joint law of the history and the heights -/

attribute [local irreducible] step firstPair in
/-- **The density of the coalescent with dated tips, for any step density.** If `d` gives the law
of the first coalescence from every state, then from any state the probability that the `k`
coalescences have the history `L` and heights in `A` is the integral over `A` of
`histDensIdx d k 𝒜 T t₀ L`. -/
theorem history_times_law_idx {Λ : ℝ ≃o ℝ}
    (μ : ℕ → Measure (Sym2 (Finset ι) → ℝ)) [∀ j, IsProbabilityMeasure (μ j)]
    {d : ℕ → Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hd : ∀ (j : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (p : Sym2 (Finset ι)),
      IsPair 𝒜 p → ∀ g : ℝ → ℝ≥0∞, Measurable g →
        ∫⁻ E, {E : Sym2 (Finset ι) → ℝ | (firstPair Λ 𝒜 T t₀ E).2 = p}.indicator
            (fun E => g (firstPair Λ 𝒜 T t₀ E).1) E ∂μ j
          = ∫⁻ σ, g σ * d j 𝒜 T t₀ p σ)
    (hdm : ∀ (j : ℕ) (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)),
      Measurable fun y : Gen ι × ℝ × ℝ => d j 𝒜 y.1 y.2.1 p y.2.2)
    (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t₀ : ℝ) (L : List (Sym2 (Finset ι))) (hL : IsHistory 𝒜 L) (hlen : L.length = k)
    {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    clocksSeq μ k
        {E | history Λ k 𝒜 T t₀ E = L ∧ times Λ k 𝒜 T t₀ E ∈ A}
      = ∫⁻ x in A, histDensIdx d k 𝒜 T t₀ L x := by
  induction k generalizing 𝒜 T t₀ L with
  | zero =>
    have hnil : L = [] := List.length_eq_zero_iff.1 hlen
    subst hnil
    rcases Set.eq_empty_or_nonempty A with rfl | hne
    · simp
    · have hAu : A = Set.univ := Subsingleton.eq_univ_of_nonempty hne
      subst hAu
      have hset : {E : Fin 0 → Sym2 (Finset ι) → ℝ |
          history Λ 0 𝒜 T t₀ E = [] ∧ times Λ 0 𝒜 T t₀ E ∈ Set.univ} = Set.univ :=
        Set.eq_univ_of_forall fun E => ⟨rfl, Set.mem_univ _⟩
      rw [hset, measure_univ]
      have h1 : ∀ x, histDensIdx d 0 𝒜 T t₀ [] x = 1 := fun _ => rfl
      simp only [h1, Measure.restrict_univ, lintegral_one]
      rw [volume_pi, Measure.pi_of_empty]
      simp
  | succ k ih =>
    cases L with
    | nil => simp at hlen
    | cons p L' =>
      obtain ⟨hp, hL'⟩ := hL
      have hlen' : L'.length = k := by simpa using hlen
      -- the density of what follows the first coalescence, at height `y.1`
      let h : ℝ × (Fin k → ℝ) → ℝ≥0∞ := fun y =>
        histDensIdx d k (mergePair 𝒜 p) (mergeState 𝒜 T y.1 p).2.1 y.1 L' y.2
      have hhm : Measurable h :=
        (measurable_histDensIdx hdm k (mergePair 𝒜 p) L').comp
          ((((measurable_mergeState 𝒜 p).comp
            (measurable_const.prodMk measurable_fst)).snd.fst).prodMk
              (measurable_fst.prodMk measurable_snd))
      let f : ℝ × (Fin k → ℝ) → ℝ≥0∞ := fun y =>
        A.indicator 1 (Fin.cons y.1 y.2 : Fin (k + 1) → ℝ) * h y
      have hcons : Measurable fun y : ℝ × (Fin k → ℝ) => (Fin.cons y.1 y.2 : Fin (k + 1) → ℝ) :=
        measurable_finCons measurable_fst measurable_snd
      have hfm : Measurable f := ((measurable_one.indicator hA).comp hcons).mul hhm
      let G : ℝ → ℝ≥0∞ := fun σ => ∫⁻ x', f (σ, x')
      have hGm : Measurable G := hfm.lintegral_prod_right'
      have hsd : Measurable fun y : ℝ × (Fin k → ℝ) => d k 𝒜 T t₀ p y.1 :=
        (hdm k 𝒜 p).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_fst))
      -- the event, as a set of (first clocks, remaining clocks)
      let S : Set ((Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ)) :=
        {y | (firstPair Λ 𝒜 T t₀ y.1).2 = p ∧
          history Λ k (step Λ 𝒜 T t₀ y.1).1 (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2
            = L' ∧
          (Fin.cons (firstPair Λ 𝒜 T t₀ y.1).1
            (times Λ k (step Λ 𝒜 T t₀ y.1).1 (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2
              y.2) : Fin (k + 1) → ℝ) ∈ A}
      have hS : MeasurableSet S := by
        have h1 : MeasurableSet {y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) |
            (firstPair Λ 𝒜 T t₀ y.1).2 = p} :=
          measurable_fst ((measurable_firstPair_clocks Λ 𝒜 T t₀).snd
            (MeasurableSet.of_discrete (s := {p})))
        have h2 : MeasurableSet {y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) |
            history Λ k (step Λ 𝒜 T t₀ y.1).1 (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2
              = L'} :=
          (measurable_history_after_step Λ k 𝒜 T t₀)
            (MeasurableSpace.measurableSet_top (s := {L'}))
        have h3 : MeasurableSet {y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) |
            (Fin.cons (firstPair Λ 𝒜 T t₀ y.1).1
              (times Λ k (step Λ 𝒜 T t₀ y.1).1 (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2
                y.2) : Fin (k + 1) → ℝ) ∈ A} :=
          (measurable_finCons
            (((measurable_firstPair_clocks Λ 𝒜 T t₀).comp measurable_fst).fst)
            (measurable_times_after_step Λ k 𝒜 T t₀)) hA
        exact h1.inter (h2.inter h3)
      have mp : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Sym2 (Finset ι) → ℝ) 0)
          (clocksSeq μ (k + 1)) ((μ k).prod (clocksSeq μ k)) := by
        have e1 : clocksSeq μ (k + 1) = Measure.pi fun i : Fin (k + 1) => μ (k - i) := by
          simp only [clocksSeq, Nat.add_sub_cancel]
        have e2 : clocksSeq μ k
            = Measure.pi fun j : Fin k => μ (k - ((Fin.succAbove (0 : Fin (k + 1)) j : Fin (k + 1)) : ℕ)) := by
          simp only [clocksSeq, Fin.succAbove_zero, Fin.val_succ]
          congr 1
          funext j
          congr 1
          omega
        rw [e1, e2]
        have := measurePreserving_piFinSuccAbove (fun i : Fin (k + 1) => μ (k - i)) 0
        simpa using this
      have hset : {E : Fin (k + 1) → Sym2 (Finset ι) → ℝ |
            history Λ (k + 1) 𝒜 T t₀ E = p :: L' ∧ times Λ (k + 1) 𝒜 T t₀ E ∈ A}
          = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Sym2 (Finset ι) → ℝ) 0)
            ⁻¹' S := by
        ext E
        change ((firstPair Λ 𝒜 T t₀ (E 0)).2 ::
            history Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1
              (step Λ 𝒜 T t₀ (E 0)).2.2 (fun i => E i.succ) = p :: L' ∧
            (Fin.cons (firstPair Λ 𝒜 T t₀ (E 0)).1
              (times Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1
                (step Λ 𝒜 T t₀ (E 0)).2.2 fun i => E i.succ) : Fin (k + 1) → ℝ) ∈ A) ↔
          ((firstPair Λ 𝒜 T t₀ (E 0)).2 = p ∧
            history Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1
              (step Λ 𝒜 T t₀ (E 0)).2.2 (fun i => E i.succ) = L' ∧
            (Fin.cons (firstPair Λ 𝒜 T t₀ (E 0)).1
              (times Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1
                (step Λ 𝒜 T t₀ (E 0)).2.2 fun i => E i.succ) : Fin (k + 1) → ℝ) ∈ A)
        rw [List.cons.injEq, and_assoc]
      rw [hset, mp.measure_preimage_equiv, Measure.prod_apply hS]
      -- the section over the first clocks
      have hsec : ∀ E : Sym2 (Finset ι) → ℝ,
          clocksSeq μ k (Prod.mk E ⁻¹' S)
            = Set.indicator {E : Sym2 (Finset ι) → ℝ | (firstPair Λ 𝒜 T t₀ E).2 = p}
                (fun E => G (firstPair Λ 𝒜 T t₀ E).1) E := by
        intro E
        by_cases hW : (firstPair Λ 𝒜 T t₀ E).2 = p
        · rw [Set.indicator_of_mem (show E ∈ {E : Sym2 (Finset ι) → ℝ |
            (firstPair Λ 𝒜 T t₀ E).2 = p} from hW)]
          have hstep := step_eq_of_firstPair_snd hW hp
          set σ : ℝ := (firstPair Λ 𝒜 T t₀ E).1 with hσ
          have hpre : Prod.mk E ⁻¹' S = {E' : Fin k → Sym2 (Finset ι) → ℝ |
              history Λ k (mergePair 𝒜 p) (mergeState 𝒜 T σ p).2.1 σ E' = L' ∧
              times Λ k (mergePair 𝒜 p) (mergeState 𝒜 T σ p).2.1 σ E'
                ∈ {x' : Fin k → ℝ | (Fin.cons σ x' : Fin (k + 1) → ℝ) ∈ A}} := by
            ext E'
            change ((firstPair Λ 𝒜 T t₀ E).2 = p ∧
                history Λ k (step Λ 𝒜 T t₀ E).1 (step Λ 𝒜 T t₀ E).2.1 (step Λ 𝒜 T t₀ E).2.2 E'
                  = L' ∧
                (Fin.cons σ (times Λ k (step Λ 𝒜 T t₀ E).1 (step Λ 𝒜 T t₀ E).2.1
                  (step Λ 𝒜 T t₀ E).2.2 E') : Fin (k + 1) → ℝ) ∈ A) ↔
              (history Λ k (mergePair 𝒜 p) (mergeState 𝒜 T σ p).2.1 σ E' = L' ∧
                (Fin.cons σ (times Λ k (mergePair 𝒜 p) (mergeState 𝒜 T σ p).2.1 σ E') :
                  Fin (k + 1) → ℝ) ∈ A)
            rw [hstep, mergeState_fst, mergeState_snd_snd]
            exact and_iff_right hW
          have hA' : MeasurableSet {x' : Fin k → ℝ | (Fin.cons σ x' : Fin (k + 1) → ℝ) ∈ A} :=
            (measurable_finCons (measurable_const (a := σ)) measurable_id) hA
          rw [hpre, ih (mergePair 𝒜 p) _ σ L' hL' hlen' hA', ← lintegral_indicator hA']
          refine lintegral_congr fun x' => ?_
          by_cases hx : (Fin.cons σ x' : Fin (k + 1) → ℝ) ∈ A
          · rw [Set.indicator_of_mem (show x' ∈ {x' : Fin k → ℝ |
              (Fin.cons σ x' : Fin (k + 1) → ℝ) ∈ A} from hx)]
            show _ = A.indicator 1 (Fin.cons σ x' : Fin (k + 1) → ℝ) * h (σ, x')
            rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
          · rw [Set.indicator_of_notMem (show x' ∉ {x' : Fin k → ℝ |
              (Fin.cons σ x' : Fin (k + 1) → ℝ) ∈ A} from hx)]
            show _ = A.indicator 1 (Fin.cons σ x' : Fin (k + 1) → ℝ) * h (σ, x')
            rw [Set.indicator_of_notMem hx, zero_mul]
        · rw [Set.indicator_of_notMem (show E ∉ {E : Sym2 (Finset ι) → ℝ |
            (firstPair Λ 𝒜 T t₀ E).2 = p} from hW)]
          have hpre : Prod.mk E ⁻¹' S = ∅ := by
            ext E'
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hmem
            exact hW hmem.1
          rw [hpre, measure_empty]
      simp_rw [hsec]
      rw [hd k 𝒜 T t₀ p hp G hGm]
      -- the right side, with the first height split off
      have hR : ∫⁻ x in A, histDensIdx d (k + 1) 𝒜 T t₀ (p :: L') x
          = ∫⁻ x : Fin (k + 1) → ℝ,
              (fun y : ℝ × (Fin k → ℝ) => f y * d k 𝒜 T t₀ p y.1)
                (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 x) := by
        rw [← lintegral_indicator hA]
        refine lintegral_congr fun x => ?_
        have hx : (Fin.cons (x 0) (fun i : Fin k => x i.succ) : Fin (k + 1) → ℝ) = x :=
          Fin.cons_self_tail x
        show A.indicator (histDensIdx d (k + 1) 𝒜 T t₀ (p :: L')) x
          = A.indicator 1 (Fin.cons (x 0) (fun i : Fin k => x i.succ) : Fin (k + 1) → ℝ)
              * h (x 0, fun i : Fin k => x i.succ) * d k 𝒜 T t₀ p (x 0)
        rw [hx]
        by_cases hxA : x ∈ A
        · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hxA, Pi.one_apply, one_mul,
            mul_comm]
          rfl
        · rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxA, zero_mul, zero_mul]
      have hFm : Measurable fun y : ℝ × (Fin k → ℝ) => f y * d k 𝒜 T t₀ p y.1 :=
        hfm.mul hsd
      rw [hR, (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).lintegral_comp
        hFm, Measure.volume_eq_prod, lintegral_prod _ hFm.aemeasurable]
      refine lintegral_congr fun σ => ?_
      exact (lintegral_mul_const _ (hfm.comp measurable_prodMk_left)).symm


/-! ### Step densities that depend on the state only through its number of blocks -/

/-- Merging a pair of blocks of a partition leaves one block fewer. -/
theorem card_mergePair {𝒜 : Finset (Finset ι)} (hV : Valid 𝒜) {p : Sym2 (Finset ι)}
    (hp : IsPair 𝒜 p) : (mergePair 𝒜 p).card + 1 = 𝒜.card := by
  induction p using Sym2.ind with
  | _ X Y =>
    obtain ⟨hne, hmem⟩ := hp
    exact card_mergeBlocks hV (hmem X (Sym2.mem_mk_left X Y)) (hmem Y (Sym2.mem_mk_right X Y))
      fun h => hne (Sym2.mk_isDiag_iff.2 h)

/-- When the step density `d j`, with `j + 1` coalescences to come, is `D` on the partitions with
`j + 2` blocks, the density along a history is `histDensOf D`. -/
theorem histDensIdx_eq_histDensOf
    {d : ℕ → Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (h : ∀ (j : ℕ) (𝒜 : Finset (Finset ι)), 𝒜.card = j + 2 → d j 𝒜 = D 𝒜) :
    ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (L : List (Sym2 (Finset ι)))
      (x : Fin k → ℝ), Valid 𝒜 → IsHistory 𝒜 L → 𝒜.card = k + 1 →
      histDensIdx d k 𝒜 T t₀ L x = histDensOf D k 𝒜 T t₀ L x
  | 0, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, [], _, _, _, _ => rfl
  | k + 1, 𝒜, T, t₀, p :: L, x, hV, hL, hc => by
    simp only [histDensIdx, histDensOf]
    have hm := card_mergePair hV hL.1
    rw [h k 𝒜 (by omega), histDensIdx_eq_histDensOf h k _ _ _ L _ (valid_mergePair hV hL.1) hL.2
      (by omega)]

/-! ### Clocks for a constant size -/

/-- Independent clocks of mean `θ`: the clocks of the coalescent at rate one when the population
size is `θ`. -/
noncomputable def sizeClocks (θ : ℝ) : Measure (Sym2 (Finset ι) → ℝ) :=
  (clocks (Sym2 (Finset ι))).map fun E p => θ * E p

theorem measurable_scale (θ : ℝ) :
    Measurable fun E : Sym2 (Finset ι) → ℝ => fun p => θ * E p :=
  by fun_prop

instance (θ : ℝ) : IsProbabilityMeasure (sizeClocks (ι := ι) θ) := by
  unfold sizeClocks
  exact (Measure.isProbabilityMeasure_map_iff (measurable_scale θ).aemeasurable).2 inferInstance

/-- Clocks of positive mean are positive almost surely. -/
theorem sizeClocks_pos_ae {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ E ∂sizeClocks (ι := ι) θ, ∀ p, 0 < E p := by
  unfold sizeClocks
  rw [ae_map_iff (measurable_scale θ).aemeasurable
    (measurableSet_forall_of_countable fun p => measurableSet_lt measurable_const
      (measurable_pi_apply p))]
  filter_upwards [clocks_pos_ae (P := Sym2 (Finset ι))] with E hE p
  exact mul_pos hθ (hE p)

/-- The rate-one time change: a clock started at `a` and driven by `x` rings at `a + x`. -/
theorem isConstRate_refl : IsConstRate (OrderIso.refl ℝ) 1 := fun a x => by
  simp [ring]

/-- At rate one, scaling the clocks by `θ` is running them at constant size `θ`. -/
theorem firstPair_refl_scale {θ : ℝ} (hθ : 0 < θ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Sym2 (Finset ι) → ℝ) :
    firstPair (OrderIso.refl ℝ) 𝒜 T t₀ (fun p => θ * E p) = firstPair (constRate θ hθ) 𝒜 T t₀ E := by
  unfold firstPair
  congr 1
  funext p
  rw [pairRing_of_isConstRate isConstRate_refl, pairRing_of_isConstRate (isConstRate_constRate θ hθ),
    one_mul]

/-- **The law of the first coalescence with clocks of mean `θ`**, at rate one: the density is
`stepDens θ`. -/
theorem lintegral_firstPair_sizeClocks {θ : ℝ} (hθ : 0 < θ)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    {p : Sym2 (Finset ι)} (hp : IsPair 𝒜 p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ E, {E : Sym2 (Finset ι) → ℝ | (firstPair (OrderIso.refl ℝ) 𝒜 T t₀ E).2 = p}.indicator
        (fun E => g (firstPair (OrderIso.refl ℝ) 𝒜 T t₀ E).1) E ∂sizeClocks θ
      = ∫⁻ σ, g σ * stepDens θ 𝒜 T t₀ p σ := by
  have hF := measurable_firstPair_clocks (OrderIso.refl ℝ) 𝒜 T t₀
  have hm : Measurable fun E : Sym2 (Finset ι) → ℝ =>
      {E : Sym2 (Finset ι) → ℝ | (firstPair (OrderIso.refl ℝ) 𝒜 T t₀ E).2 = p}.indicator
        (fun E => g (firstPair (OrderIso.refl ℝ) 𝒜 T t₀ E).1) E :=
    (hg.comp hF.fst).indicator (hF.snd (MeasurableSet.of_discrete (s := {p})))
  unfold sizeClocks
  rw [lintegral_map hm (measurable_scale θ),
    ← lintegral_firstPair hθ (isConstRate_constRate θ hθ) 𝒜 T t₀ hp hg]
  refine lintegral_congr fun E => ?_
  simp only [Set.indicator, Set.mem_setOf_eq, firstPair_refl_scale hθ]

/-- With positive clocks at every step, all the clocks are positive almost surely. -/
theorem clocksSeq_pos_ae (μ : ℕ → Measure (Sym2 (Finset ι) → ℝ)) [∀ j, IsProbabilityMeasure (μ j)]
    (h : ∀ j, ∀ᵐ E ∂μ j, ∀ p, 0 < E p) (k : ℕ) :
    ∀ᵐ E ∂clocksSeq μ k, ∀ i p, 0 < E i p := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (μ := fun i : Fin k => μ (k - 1 - i)) i).quasiMeasurePreserving.ae
    (h _)

/-! ### The classic skyline -/

/-- The clocks of the coalescence with `j + 1` still to come: of mean `θ c`, `c` the number of
coalescences before it. -/
noncomputable def skyClocks (θ : ℕ → ℝ) (j : ℕ) : Measure (Sym2 (Finset ι) → ℝ) :=
  sizeClocks (θ (Fintype.card ι - 2 - j))

instance (θ : ℕ → ℝ) (j : ℕ) : IsProbabilityMeasure (skyClocks (ι := ι) θ j) := by
  unfold skyClocks; infer_instance

/-- **The step density of the classic skyline**: from a partition with `m` blocks, `n - m`
coalescences have happened, and the next one is at constant size `θ (n - m)`. -/
noncomputable def skyStepDens (θ : ℕ → ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) (σ : ℝ) : ℝ≥0∞ :=
  stepDens (θ (Fintype.card ι - 𝒜.card)) 𝒜 T t₀ p σ

theorem measurable_skyStepDens (θ : ℕ → ℝ) (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)) :
    Measurable fun y : Gen ι × ℝ × ℝ => skyStepDens θ 𝒜 y.1 y.2.1 p y.2.2 :=
  measurable_stepDens _ 𝒜 p

/-- **The classic Bayesian skyline, as a law on matrices of coalescence heights**: the coalescent
with sampling times `s` and floor `t₀` whose `c`-th coalescence, counted from the tips from `0`,
is at constant population size `θ c`. -/
noncomputable def skyPrior (θ : ℕ → ℝ) (s : ι → ℝ) (t₀ : ℝ) : Measure (Gen ι) :=
  (clocksSeq (skyClocks θ) (Fintype.card ι - 1)).map
    (run (OrderIso.refl ℝ) (Fintype.card ι - 1) (singletons ι) (startGen s) t₀)

instance (θ : ℕ → ℝ) (s : ι → ℝ) (t₀ : ℝ) : IsProbabilityMeasure (skyPrior θ s t₀) := by
  unfold skyPrior
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_run_clocks _ _ _ _ t₀).aemeasurable).2 inferInstance

/-- **The classic Bayesian skyline, as a law on time-trees.** -/
noncomputable def skyTreePrior [Nonempty ι] (θ : ℕ → ℝ) (s : ι → ℝ) (t₀ : ℝ) :
    Measure (TimeTree ι) :=
  (skyPrior θ s t₀).map treeOfGen

instance [Nonempty ι] (θ : ℕ → ℝ) (s : ι → ℝ) (t₀ : ℝ) :
    IsProbabilityMeasure (skyTreePrior θ s t₀) := by
  unfold skyTreePrior
  exact (Measure.isProbabilityMeasure_map_iff measurable_treeOfGen.aemeasurable).2 inferInstance

/-- The skyline's step densities, indexed by the number of coalescences still to come, are
`skyStepDens θ` on partitions with the right number of blocks. -/
theorem skyStepDens_idx (θ : ℕ → ℝ) (j : ℕ) (𝒜 : Finset (Finset ι)) (hc : 𝒜.card = j + 2) :
    (fun j : ℕ => (stepDens (θ (Fintype.card ι - 2 - j)) :
      Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞)) j 𝒜 = skyStepDens θ 𝒜 := by
  have e : Fintype.card ι - 2 - j = Fintype.card ι - 𝒜.card := by omega
  funext T t₀ p σ
  simp only [skyStepDens, e]

/-- With positive sizes, the run has the ranked tree `r` with heights in `A` almost surely exactly
when its history builds `r` and the heights of its coalescences are in `A`. -/
theorem ae_skyRun_mem_iff {θ : ℕ → ℝ} (hθ : ∀ c, 0 < θ c) (s : ι → ℝ) (t₀ : ℝ)
    (hn : 1 ≤ Fintype.card ι)
    (r : RankedTree ι) (hr : r.tips = Finset.univ) (L : List (Sym2 (Finset ι)))
    (hL : IsHistory (singletons ι) L) (hlen : L.length = Fintype.card ι - 1)
    (hrL : r.rankedClusters = clustersOfHistory L) (A : Set (Fin (Fintype.card ι - 1) → ℝ)) :
    ∀ᵐ E ∂clocksSeq (skyClocks θ) (Fintype.card ι - 1),
      (rankedOfGen (run (OrderIso.refl ℝ) (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E)
          = some r ∧
        heightsOf (run (OrderIso.refl ℝ) (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E)
          (Fintype.card ι - 1) L ∈ A) ↔
      (history (OrderIso.refl ℝ) (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E = L ∧
        times (OrderIso.refl ℝ) (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E ∈ A) := by
  filter_upwards [clocksSeq_pos_ae (skyClocks θ) (fun j => sizeClocks_pos_ae (hθ _))
    (Fintype.card ι - 1)] with E hE
  have hc : (singletons ι).card = Fintype.card ι - 1 + 1 := by rw [card_singletons_eq]; omega
  have hH := isHistory_history_of_valid (OrderIso.refl ℝ) _ _ (startGen s) t₀ E valid_singletons hc
  have hiff : rankedOfGen (run (OrderIso.refl ℝ) (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E) = some r
      ↔ history (OrderIso.refl ℝ) (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E = L := by
    rw [rankedOfGen_run_eq_iff s t₀ hn E hE r hr, hrL]
    constructor
    · intro h
      exact (history_eq_of_clustersOfHistory_eq valid_singletons hL hH.1
        (hlen.trans hH.2.symm) h).symm
    · intro h
      rw [h]
  have hheights := heightsOf_run (OrderIso.refl ℝ) _ _ (startGen s) t₀ E valid_singletons hc hE
  constructor
  · rintro ⟨h1, h2⟩
    have hh := hiff.1 h1
    refine ⟨hh, ?_⟩
    rw [← hheights, hh]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨hiff.2 h1, ?_⟩
    rw [← hheights, h1] at h2
    exact h2

/-- **The density of the classic skyline, under the law of the matrix.** For a ranked tree `r`
built by the history `L`, the probability that the matrix has ranked tree `r` and heights in `A`
along `L` is the integral over `A` of `histDensOf (skyStepDens θ)`. -/
theorem skyPrior_ranked_heights {θ : ℕ → ℝ} (hθ : ∀ c, 0 < θ c) (s : ι → ℝ) (t₀ : ℝ)
    (hn : 1 ≤ Fintype.card ι) (r : RankedTree ι) (hr : r.tips = Finset.univ)
    (L : List (Sym2 (Finset ι))) (hL : IsHistory (singletons ι) L)
    (hlen : L.length = Fintype.card ι - 1) (hrL : r.rankedClusters = clustersOfHistory L)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    skyPrior θ s t₀ {G | rankedOfGen G = some r ∧ heightsOf G (Fintype.card ι - 1) L ∈ A}
      = ∫⁻ x in A, histDensOf (skyStepDens θ) (Fintype.card ι - 1) (singletons ι) (startGen s)
          t₀ L x := by
  have hm : MeasurableSet
      {G : Gen ι | rankedOfGen G = some r ∧ heightsOf G (Fintype.card ι - 1) L ∈ A} :=
    (measurableSet_rankedOfGen_eq_some r).inter ((measurable_heightsOf _ L) hA)
  have hc : (singletons ι).card = Fintype.card ι - 1 + 1 := by rw [card_singletons_eq]; omega
  have hidx : ∀ x, histDensOf (skyStepDens θ) (Fintype.card ι - 1) (singletons ι) (startGen s)
      t₀ L x = histDensIdx (fun j : ℕ => (stepDens (θ (Fintype.card ι - 2 - j)) :
        Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞))
        (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ L x := fun x =>
    (histDensIdx_eq_histDensOf (skyStepDens_idx θ) _ _ _ _ L x valid_singletons hL hc).symm
  simp_rw [hidx]
  unfold skyPrior
  rw [Measure.map_apply (measurable_run_clocks _ _ _ _ t₀) hm,
    ← history_times_law_idx (skyClocks θ)
      (fun j 𝒜 T t₀ p hp g hg => lintegral_firstPair_sizeClocks (hθ _) 𝒜 T t₀ hp hg)
      (fun j 𝒜 p => measurable_stepDens _ 𝒜 p) _ _ _ _ L hL hlen hA]
  exact measure_congr (Filter.eventuallyEq_set.2
    (ae_skyRun_mem_iff hθ s t₀ hn r hr L hL hlen hrL A))

/-- **The classic skyline is a density on tree space.** With positive sizes, the law of the
time-tree is the reference measure `refMeasure s` with the density `treeDensOf (skyStepDens θ)`. -/
theorem skyTreePrior_eq_withDensity [Nonempty ι] {θ : ℕ → ℝ} (hθ : ∀ c, 0 < θ c)
    (s : ι → ℝ) (t₀ : ℝ) :
    skyTreePrior θ s t₀ = (refMeasure s).withDensity (treeDensOf (skyStepDens θ) s t₀) := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  refine map_treeOfGen_eq_withDensity _ (measurable_skyStepDens θ) s t₀ ?_ ?_ ?_
  · unfold skyPrior
    refine (ae_map_iff (measurable_run_clocks _ _ _ _ t₀).aemeasurable
      (measurableSet_setOf_isTimeTree_distinct (ι := ι))).2 ?_
    filter_upwards [clocksSeq_pos_ae (skyClocks θ) (fun j => sizeClocks_pos_ae (hθ _))
      (Fintype.card ι - 1)] with E hE
    obtain ⟨t, ht, hG, hd, -⟩ := exists_timeTree_run (Λ := OrderIso.refl ℝ) s t₀ hn E hE
    exact ⟨t, ht, hG, hd⟩
  · have hS : MeasurableSet {G : Gen ι | ∀ i, G i i = s i} :=
      measurableSet_forall_of_countable fun i =>
        measurableSet_eq_fun (measurable_entry i i) measurable_const
    unfold skyPrior
    rw [ae_map_iff (measurable_run_clocks _ _ _ _ t₀).aemeasurable hS]
    refine Filter.Eventually.of_forall fun E i => ?_
    rw [run_apply_of_mem_block _ _ _ _ t₀ E valid_singletons {i}
      (mem_singletons_iff.2 ⟨i, rfl⟩) i (Finset.mem_singleton_self i) i
      (Finset.mem_singleton_self i)]
    simp [startGen]
  · intro r hr A hA
    obtain ⟨hL, hlen, hrL⟩ := historyOf_spec r hr
    rw [setOf_rankHeights_eq r hr A]
    exact skyPrior_ranked_heights hθ s t₀ hn r hr _ hL hlen hrL hA

end PhyloLean
