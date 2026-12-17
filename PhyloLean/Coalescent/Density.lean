import PhyloLean.Coalescent.HistoryLaw
import PhyloLean.Probability.FirstRing

/-!
# The density of the coalescent with dated tips

The joint law of the history of a run (which pairs merged, in order) and of the heights of the
coalescences has a density with respect to Lebesgue measure on the heights. No assumption is made
on the sampling times. The population size is constant, `θ`: the time change `Λ` of the process
satisfies `IsConstRate Λ θ`, as `constRate θ` does.

| Object | Meaning |
|---|---|
| `stepDens θ 𝒜 T t₀ p σ` | the density at `σ` of "the pair `p` merges first, at height `σ`": `(1/θ) exp(-(1/θ) ∑_q (σ - start q)⁺)` over the pairs `q` present, for `σ` after the start of `p` |
| `lintegral_firstPair` | the law of the first coalescence: which pair, and when |
| `times Λ k 𝒜 T t₀ E` | the heights of the `k` coalescences of `run Λ k 𝒜 T t₀ E`, in order |
| `histDens θ k 𝒜 T t₀ L x` | the product of `stepDens` along the history `L` with heights `x` |
| `history_times_law` | the probability that the history is `L` and the heights lie in `A` is the integral of `histDens` over `A` |
| `IsStepDens Λ D`, `histDensOf D`, `history_times_law_of` | the same for any step density `D` of a time change `Λ`: a measurable density of the first coalescence from every state gives the density of the whole history |

For each pair `q` present, `(σ - start q)⁺` is the time for which `q` has been able to merge, so
the sum in the exponent is `∫ C(k(u), 2) du` over the interval since the last event, with `k(u)`
the number of lineages present at height `u`: the usual density of the coalescent with serially
sampled tips.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The first pair to merge -/

theorem mergeState_snd_snd (𝒜 : Finset (Finset ι)) (T : Gen ι) (σ : ℝ) (p : Sym2 (Finset ι)) :
    (mergeState 𝒜 T σ p).2.2 = σ := by
  induction p using Sym2.ind with
  | _ X Y => rfl

/-- The step, when the pair that merges first is known. -/
theorem step_eq_of_firstPair_snd {Λ : ℝ ≃o ℝ} {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ : ℝ}
    {E : Sym2 (Finset ι) → ℝ} {p : Sym2 (Finset ι)} (h : (firstPair Λ 𝒜 T t₀ E).2 = p)
    (hp : IsPair 𝒜 p) :
    step Λ 𝒜 T t₀ E = mergeState 𝒜 T (firstPair Λ 𝒜 T t₀ E).1 p := by
  unfold step
  rw [h, if_pos hp]

/-- A pair whose clock rings strictly before those of the other pairs is the first to merge. -/
theorem firstPair_eq_of_first {Λ : ℝ ≃o ℝ} {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ : ℝ}
    {p : Sym2 (Finset ι)} (hp : IsPair 𝒜 p) {E : Sym2 (Finset ι) → ℝ}
    (h : ∀ q, IsPair 𝒜 q → q ≠ p → pairRing Λ T t₀ E p < pairRing Λ T t₀ E q) :
    firstPair Λ 𝒜 T t₀ E = (pairRing Λ T t₀ E p, p) :=
  firstAlarm_eq_of_unique (IsPair 𝒜) (pairRing Λ T t₀ E) Finset.univ.toList s(∅, ∅)
    (not_isPair_diag 𝒜 ∅) (C := p) (Finset.mem_toList.2 (Finset.mem_univ p)) hp
    (fun q _ hq hne => h q hq hne)

/-- With no ties, the clock of the pair that merges first rings strictly before the others. -/
theorem first_of_firstPair_snd {Λ : ℝ ≃o ℝ} {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ : ℝ}
    {p : Sym2 (Finset ι)} (hp : IsPair 𝒜 p) {E : Sym2 (Finset ι) → ℝ}
    (hE : ∀ a b, a ≠ b → pairRing Λ T t₀ E a ≠ pairRing Λ T t₀ E b)
    (h : (firstPair Λ 𝒜 T t₀ E).2 = p) :
    ∀ q, IsPair 𝒜 q → q ≠ p → pairRing Λ T t₀ E p < pairRing Λ T t₀ E q := by
  have hspec := firstAlarm_spec (IsPair 𝒜) (pairRing Λ T t₀ E) Finset.univ.toList s(∅, ∅)
    (not_isPair_diag 𝒜 ∅)
  have h' : (firstAlarm (IsPair 𝒜) (pairRing Λ T t₀ E) Finset.univ.toList s(∅, ∅)).2 = p := h
  have hok : IsPair 𝒜
      (firstAlarm (IsPair 𝒜) (pairRing Λ T t₀ E) Finset.univ.toList s(∅, ∅)).2 := by
    rw [h']; exact hp
  obtain ⟨-, hτeq, hle⟩ := hspec.2.1 hok
  intro q hq hne
  have h1 := hle q (Finset.mem_toList.2 (Finset.mem_univ q)) hq
  rw [hτeq, h'] at h1
  exact lt_of_le_of_ne h1 (hE p q (Ne.symm hne))

/-- The density at `σ` of "the pair `p` is the first to merge, at height `σ`", from the state
`(𝒜, T, t₀)`: `(1/θ) exp(-(1/θ) ∑_q (σ - start q)⁺)` over the pairs `q` of `𝒜`, for `σ` after the
start of `p`, and `0` before. -/
noncomputable def stepDens (θ : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) (σ : ℝ) : ℝ≥0∞ :=
  firstRingDens θ (pairStart T t₀) (pairsOf 𝒜) p σ

theorem pairRing_of_isConstRate {θ : ℝ} {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ θ) (T : Gen ι) (t₀ : ℝ)
    (E : Sym2 (Finset ι) → ℝ) (p : Sym2 (Finset ι)) :
    pairRing Λ T t₀ E p = pairStart T t₀ p + θ * E p :=
  hΛ _ _

/-- **The law of the first coalescence**, for a constant population size `θ`. On the event that
the pair `p` merges first, the height of the merge has density `stepDens θ 𝒜 T t₀ p`. -/
theorem lintegral_firstPair {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ θ)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    {p : Sym2 (Finset ι)} (hp : IsPair 𝒜 p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ E, {E : Sym2 (Finset ι) → ℝ | (firstPair Λ 𝒜 T t₀ E).2 = p}.indicator
        (fun E => g (firstPair Λ 𝒜 T t₀ E).1) E ∂clocks (Sym2 (Finset ι))
      = ∫⁻ σ, g σ * stepDens θ 𝒜 T t₀ p σ := by
  unfold stepDens
  rw [← lintegral_clocks_first hθ (pairStart T t₀) (pairsOf 𝒜) (mem_pairsOf.2 hp) hg]
  apply lintegral_congr_ae
  filter_upwards [ae_no_ties (Λ := Λ) T t₀] with E hE
  by_cases h : (firstPair Λ 𝒜 T t₀ E).2 = p
  · have hfirst := first_of_firstPair_snd hp hE h
    have hW : E ∈ {E : Sym2 (Finset ι) → ℝ | ∀ q ∈ pairsOf 𝒜, q ≠ p →
        pairStart T t₀ p + θ * E p < pairStart T t₀ q + θ * E q} := fun q hq hne => by
      have h1 := hfirst q (mem_pairsOf.1 hq) hne
      rwa [pairRing_of_isConstRate hΛ, pairRing_of_isConstRate hΛ] at h1
    rw [Set.indicator_of_mem (show E ∈ {E : Sym2 (Finset ι) → ℝ |
        (firstPair Λ 𝒜 T t₀ E).2 = p} from h), Set.indicator_of_mem hW,
      firstPair_eq_of_first hp hfirst]
    show g (pairRing Λ T t₀ E p) = _
    rw [pairRing_of_isConstRate hΛ]
  · have hW : E ∉ {E : Sym2 (Finset ι) → ℝ | ∀ q ∈ pairsOf 𝒜, q ≠ p →
        pairStart T t₀ p + θ * E p < pairStart T t₀ q + θ * E q} := fun hW =>
      h (by
        rw [firstPair_eq_of_first hp fun q hq hne => by
          rw [pairRing_of_isConstRate hΛ, pairRing_of_isConstRate hΛ]
          exact hW q (mem_pairsOf.2 hq) hne])
    rw [Set.indicator_of_notMem (show E ∉ {E : Sym2 (Finset ι) → ℝ |
        (firstPair Λ 𝒜 T t₀ E).2 = p} from h), Set.indicator_of_notMem hW]

/-! ### The heights of the coalescences -/

/-- The heights of the `k` coalescences of `run Λ k 𝒜 T t₀ E`, in order. -/
noncomputable def times (Λ : ℝ ≃o ℝ) : (k : ℕ) → Finset (Finset ι) → Gen ι → ℝ →
    (Fin k → Sym2 (Finset ι) → ℝ) → Fin k → ℝ
  | 0, _, _, _, _ => fun i => i.elim0
  | k + 1, 𝒜, T, t₀, E =>
    (Fin.cons (firstPair Λ 𝒜 T t₀ (E 0)).1
      (times Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1 (step Λ 𝒜 T t₀ (E 0)).2.2
        fun i => E i.succ) : Fin (k + 1) → ℝ)

/-- Putting a measurable first coordinate in front of a measurable vector is measurable. -/
theorem measurable_finCons {X : Type*} [MeasurableSpace X] {k : ℕ} {f : X → ℝ}
    {g : X → Fin k → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => (Fin.cons (f x) (g x) : Fin (k + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hf
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp hg

attribute [local irreducible] step firstPair in
/-- The heights are a measurable function of the genealogy, the time and the clocks. -/
theorem measurable_times (Λ : ℝ ≃o ℝ) (k : ℕ) : ∀ 𝒜 : Finset (Finset ι),
    Measurable fun x : Gen ι × ℝ × (Fin k → Sym2 (Finset ι) → ℝ) =>
      times Λ k 𝒜 x.1 x.2.1 x.2.2 := by
  induction k with
  | zero =>
    intro 𝒜
    exact measurable_pi_iff.2 fun i => i.elim0
  | succ k ih =>
    intro 𝒜
    simp only [times]
    have h0 : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        ((x.1, x.2.1, x.2.2 0) : Gen ι × ℝ × (Sym2 (Finset ι) → ℝ)) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_pi_apply (0 : Fin (k + 1))).comp (measurable_snd.comp measurable_snd)))
    have hst : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        step Λ 𝒜 x.1 x.2.1 (x.2.2 0) := (measurable_step Λ 𝒜).comp h0
    have hfp : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        (firstPair Λ 𝒜 x.1 x.2.1 (x.2.2 0)).1 := ((measurable_firstPair Λ 𝒜).comp h0).fst
    have hrest : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        fun i : Fin k => x.2.2 i.succ :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    have hg : ∀ 𝒜' : Finset (Finset ι),
        Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
          times Λ k 𝒜' (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.1 (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.2
            fun i => x.2.2 i.succ := fun 𝒜' =>
      (ih 𝒜').comp (hst.snd.fst.prodMk (hst.snd.snd.prodMk hrest))
    have hH : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        times Λ k (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).1 (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.1
          (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.2 fun i => x.2.2 i.succ :=
      measurable_comp_discrete
        (g := fun 𝒜' (x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ)) =>
          times Λ k 𝒜' (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.1 (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.2
            fun i => x.2.2 i.succ) hg hst.fst
    exact measurable_finCons hfp hH

attribute [local irreducible] step firstPair in
/-- The heights after the first step, as a function of the first clocks and the rest. -/
theorem measurable_times_after_step (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t₀ : ℝ) :
    Measurable fun y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) =>
      times Λ k (step Λ 𝒜 T t₀ y.1).1 (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2 := by
  have hst : Measurable fun y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) =>
      step Λ 𝒜 T t₀ y.1 := (measurable_step_clocks Λ 𝒜 T t₀).comp measurable_fst
  have hg : ∀ 𝒜' : Finset (Finset ι),
      Measurable fun y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) =>
        times Λ k 𝒜' (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2 := fun 𝒜' =>
    (measurable_times Λ k 𝒜').comp (hst.snd.fst.prodMk (hst.snd.snd.prodMk measurable_snd))
  exact measurable_comp_discrete
    (g := fun 𝒜' (y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ)) =>
      times Λ k 𝒜' (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2) hg hst.fst

/-! ### The density along a history -/

/-- The density of the heights `x` of the coalescences along the history `L`, from the state
`(𝒜, T, t₀)`: the product over the coalescences of `stepDens`, each from the state reached. It is
`0` when `L` is shorter than the number `k` of coalescences. -/
noncomputable def histDens (θ : ℝ) : (k : ℕ) → Finset (Finset ι) → Gen ι → ℝ →
    List (Sym2 (Finset ι)) → (Fin k → ℝ) → ℝ≥0∞
  | 0, _, _, _, _, _ => 1
  | _ + 1, _, _, _, [], _ => 0
  | k + 1, 𝒜, T, t₀, p :: L, x =>
    stepDens θ 𝒜 T t₀ p (x 0) *
      histDens θ k (mergePair 𝒜 p) (mergeState 𝒜 T (x 0) p).2.1 (x 0) L fun i => x i.succ

theorem measurable_stepDens (θ : ℝ) (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)) :
    Measurable fun y : Gen ι × ℝ × ℝ => stepDens θ 𝒜 y.1 y.2.1 p y.2.2 := by
  unfold stepDens firstRingDens
  have hps : ∀ q, Measurable fun y : Gen ι × ℝ × ℝ => pairStart y.1 y.2.1 q := fun q =>
    (measurable_pairStart q).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hσ : Measurable fun y : Gen ι × ℝ × ℝ => y.2.2 := measurable_snd.comp measurable_snd
  refine Measurable.ite (measurableSet_lt (hps p) hσ) ?_ measurable_const
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp ?_))
  refine (Measurable.neg ?_).div_const θ
  exact Finset.measurable_sum _ fun q _ => (hσ.sub (hps q)).max measurable_const

/-- The density along a history is a measurable function of the genealogy, the time and the
heights. -/
theorem measurable_histDens (θ : ℝ) (k : ℕ) : ∀ (𝒜 : Finset (Finset ι))
    (L : List (Sym2 (Finset ι))),
    Measurable fun y : Gen ι × ℝ × (Fin k → ℝ) => histDens θ k 𝒜 y.1 y.2.1 L y.2.2 := by
  induction k with
  | zero =>
    intro 𝒜 L
    simp only [histDens]
    exact measurable_const
  | succ k ih =>
    intro 𝒜 L
    cases L with
    | nil =>
      simp only [histDens]
      exact measurable_const
    | cons p L =>
      simp only [histDens]
      have hx0 : Measurable fun y : Gen ι × ℝ × (Fin (k + 1) → ℝ) => y.2.2 0 :=
        (measurable_pi_apply (0 : Fin (k + 1))).comp (measurable_snd.comp measurable_snd)
      have h1 : Measurable fun y : Gen ι × ℝ × (Fin (k + 1) → ℝ) =>
          stepDens θ 𝒜 y.1 y.2.1 p (y.2.2 0) :=
        (measurable_stepDens θ 𝒜 p).comp
          (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hx0))
      have hms : Measurable fun y : Gen ι × ℝ × (Fin (k + 1) → ℝ) =>
          (mergeState 𝒜 y.1 (y.2.2 0) p).2.1 :=
        ((measurable_mergeState 𝒜 p).comp (measurable_fst.prodMk hx0)).snd.fst
      have htail : Measurable fun y : Gen ι × ℝ × (Fin (k + 1) → ℝ) =>
          fun i : Fin k => y.2.2 i.succ :=
        measurable_pi_iff.2 fun i =>
          (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
      exact h1.mul ((ih (mergePair 𝒜 p) L).comp (hms.prodMk (hx0.prodMk htail)))

/-! ### Any step density -/

/-- The density along a history for a step density `d`: the product over the coalescences of `d`,
each from the state reached. `histDens θ` is the case `d = stepDens θ`. -/
noncomputable def histDensOf (d : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞) :
    (k : ℕ) → Finset (Finset ι) → Gen ι → ℝ → List (Sym2 (Finset ι)) → (Fin k → ℝ) → ℝ≥0∞
  | 0, _, _, _, _, _ => 1
  | _ + 1, _, _, _, [], _ => 0
  | k + 1, 𝒜, T, t₀, p :: L, x =>
    d 𝒜 T t₀ p (x 0) *
      histDensOf d k (mergePair 𝒜 p) (mergeState 𝒜 T (x 0) p).2.1 (x 0) L fun i => x i.succ

theorem histDens_eq_histDensOf (θ : ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (L : List (Sym2 (Finset ι))) (x : Fin k → ℝ),
    histDens θ k 𝒜 T t₀ L x = histDensOf (stepDens θ) k 𝒜 T t₀ L x
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, [], _ => rfl
  | k + 1, 𝒜, T, t₀, p :: L, x => by
    simp only [histDens, histDensOf]
    rw [histDens_eq_histDensOf θ k]

/-- A step density for the time change `Λ`: measurable in the genealogy, the time and the height,
and giving from every state the law of the first coalescence. -/
def IsStepDens (Λ : ℝ ≃o ℝ) (d : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞) :
    Prop :=
  (∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (p : Sym2 (Finset ι)), IsPair 𝒜 p →
    ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ E, {E : Sym2 (Finset ι) → ℝ | (firstPair Λ 𝒜 T t₀ E).2 = p}.indicator
          (fun E => g (firstPair Λ 𝒜 T t₀ E).1) E ∂clocks (Sym2 (Finset ι))
        = ∫⁻ σ, g σ * d 𝒜 T t₀ p σ) ∧
  ∀ (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)),
    Measurable fun y : Gen ι × ℝ × ℝ => d 𝒜 y.1 y.2.1 p y.2.2

/-- For a constant population size `θ`, `stepDens θ` is a step density. -/
theorem isStepDens_stepDens {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ θ) :
    IsStepDens Λ (stepDens θ : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞) :=
  ⟨fun 𝒜 T t₀ _ hp _ hg => lintegral_firstPair hθ hΛ 𝒜 T t₀ hp hg,
    fun 𝒜 p => measurable_stepDens θ 𝒜 p⟩

/-- The density along a history is a measurable function of the genealogy, the time and the
heights. -/
theorem measurable_histDensOf {d : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hdm : ∀ (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)),
      Measurable fun y : Gen ι × ℝ × ℝ => d 𝒜 y.1 y.2.1 p y.2.2) (k : ℕ) :
    ∀ (𝒜 : Finset (Finset ι)) (L : List (Sym2 (Finset ι))),
    Measurable fun y : Gen ι × ℝ × (Fin k → ℝ) => histDensOf d k 𝒜 y.1 y.2.1 L y.2.2 := by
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
      have hx0 : Measurable fun y : Gen ι × ℝ × (Fin (k + 1) → ℝ) => y.2.2 0 :=
        (measurable_pi_apply (0 : Fin (k + 1))).comp (measurable_snd.comp measurable_snd)
      have h1 : Measurable fun y : Gen ι × ℝ × (Fin (k + 1) → ℝ) =>
          d 𝒜 y.1 y.2.1 p (y.2.2 0) :=
        (hdm 𝒜 p).comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hx0))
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
`histDensOf d k 𝒜 T t₀ L`. -/
theorem history_times_law_of {Λ : ℝ ≃o ℝ}
    {d : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞} (hd : IsStepDens Λ d)
    (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t₀ : ℝ) (L : List (Sym2 (Finset ι))) (hL : IsHistory 𝒜 L) (hlen : L.length = k)
    {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin k => clocks (Sym2 (Finset ι)))
        {E | history Λ k 𝒜 T t₀ E = L ∧ times Λ k 𝒜 T t₀ E ∈ A}
      = ∫⁻ x in A, histDensOf d k 𝒜 T t₀ L x := by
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
      have h1 : ∀ x, histDensOf d 0 𝒜 T t₀ [] x = 1 := fun _ => rfl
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
        histDensOf d k (mergePair 𝒜 p) (mergeState 𝒜 T y.1 p).2.1 y.1 L' y.2
      have hhm : Measurable h :=
        (measurable_histDensOf hd.2 k (mergePair 𝒜 p) L').comp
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
      have hsd : Measurable fun y : ℝ × (Fin k → ℝ) => d 𝒜 T t₀ p y.1 :=
        (hd.2 𝒜 p).comp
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
      have mp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (k + 1) => clocks (Sym2 (Finset ι))) 0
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
          (Measure.pi fun _ : Fin k => clocks (Sym2 (Finset ι))) (Prod.mk E ⁻¹' S)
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
      rw [hd.1 𝒜 T t₀ p hp G hGm]
      -- the right side, with the first height split off
      have hR : ∫⁻ x in A, histDensOf d (k + 1) 𝒜 T t₀ (p :: L') x
          = ∫⁻ x : Fin (k + 1) → ℝ,
              (fun y : ℝ × (Fin k → ℝ) => f y * d 𝒜 T t₀ p y.1)
                (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 x) := by
        rw [← lintegral_indicator hA]
        refine lintegral_congr fun x => ?_
        have hx : (Fin.cons (x 0) (fun i : Fin k => x i.succ) : Fin (k + 1) → ℝ) = x :=
          Fin.cons_self_tail x
        show A.indicator (histDensOf d (k + 1) 𝒜 T t₀ (p :: L')) x
          = A.indicator 1 (Fin.cons (x 0) (fun i : Fin k => x i.succ) : Fin (k + 1) → ℝ)
              * h (x 0, fun i : Fin k => x i.succ) * d 𝒜 T t₀ p (x 0)
        rw [hx]
        by_cases hxA : x ∈ A
        · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hxA, Pi.one_apply, one_mul,
            mul_comm]
          rfl
        · rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxA, zero_mul, zero_mul]
      have hFm : Measurable fun y : ℝ × (Fin k → ℝ) => f y * d 𝒜 T t₀ p y.1 :=
        hfm.mul hsd
      rw [hR, (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).lintegral_comp
        hFm, Measure.volume_eq_prod, lintegral_prod _ hFm.aemeasurable]
      refine lintegral_congr fun σ => ?_
      exact (lintegral_mul_const _ (hfm.comp measurable_prodMk_left)).symm


/-- **The density of the coalescent with dated tips**, for a constant population size `θ`. From
any state, the probability that the `k` coalescences have the history `L` and heights in `A` is
the integral over `A` of `histDens θ k 𝒜 T t₀ L`. -/
theorem history_times_law {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ θ)
    (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t₀ : ℝ) (L : List (Sym2 (Finset ι))) (hL : IsHistory 𝒜 L) (hlen : L.length = k)
    {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin k => clocks (Sym2 (Finset ι)))
        {E | history Λ k 𝒜 T t₀ E = L ∧ times Λ k 𝒜 T t₀ E ∈ A}
      = ∫⁻ x in A, histDens θ k 𝒜 T t₀ L x := by
  simp_rw [histDens_eq_histDensOf]
  exact history_times_law_of (isStepDens_stepDens hθ hΛ) k 𝒜 T t₀ L hL hlen hA

end PhyloLean
