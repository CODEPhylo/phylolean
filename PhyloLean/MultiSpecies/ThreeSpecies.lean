import PhyloLean.Cites
import PhyloLean.MultiSpecies.Density

/-!
# Three species: the gene tree matches the species tree with probability `1 - (2/3) e^{-t}`

The species tree `((A, B), C)` with one gene sampled at height `0` from each species: `0` from `A`,
`1` from `B`, `2` from `C`. The genes of `A` and `B` can first meet on the internal branch, from the
speciation at `h₁` to the one at `h₂`. If they merge there, the gene tree is `((0, 1), 2)`. If not,
the three lineages enter the root branch together and each of the three pairs is equally likely to
merge first. So the gene tree matches the species tree with probability `1 - (2/3) e^{-t}`, where
`t = Λ₁ h₂ - Λ₁ h₁` is the length of the internal branch in coalescent units. The time changes of
the other branches do not enter.

| Theorem | Statement |
|---|---|
| `coalUntil_of_card_le_one` | with at most one block nothing merges |
| `lintegral_coalUntil_pair` | two blocks: no merge by the top, or a merge at `σ ≤ top` with density `varStepDens` |
| `coal_three_singletons` | from three single tips starting together, `(0, 1)` merge first with probability `1/3` |
| `msc_threeSpecies` | **`P(gene tree = ((0, 1), 2)) = 1 - (2/3) exp(-(Λ₁ h₂ - Λ₁ h₁))`** |
-/

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### At most two blocks -/

theorem not_exists_isPair_of_card_le_one {𝒜 : Finset (Finset ι)} (h : 𝒜.card ≤ 1) :
    ¬ ∃ p, IsPair 𝒜 p := by
  rintro ⟨p, hp⟩
  induction p using Sym2.ind with
  | _ X Y =>
    obtain ⟨hne, hX, hY⟩ := isPair_mk_iff.1 hp
    exact hne (Finset.card_le_one.1 h X hX Y hY)

theorem runUntil_of_card_le_one (Λ : ℝ ≃o ℝ) (top : ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι))
    (T : Gen ι) (t₀ : ℝ) (E : Fin k → Sym2 (Finset ι) → ℝ), 𝒜.card ≤ 1 →
    runUntil Λ top k 𝒜 T t₀ E = (𝒜, T)
  | 0, _, _, _, _, _ => rfl
  | k + 1, 𝒜, T, t₀, E, h => by
    have hfp : ¬ IsPair 𝒜 (firstPair Λ 𝒜 T t₀ (E 0)).2 := fun hp =>
      not_exists_isPair_of_card_le_one h ⟨_, hp⟩
    simp only [runUntil, hfp, false_and, ↓reduceIte]

/-- With at most one block the stopped coalescent keeps the state. -/
theorem coalUntil_of_card_le_one (Λ : ℝ ≃o ℝ) (top : ℝ) (k : ℕ) {𝒜 : Finset (Finset ι)}
    (T : Gen ι) (t₀ : ℝ) (h : 𝒜.card ≤ 1) : coalUntil Λ top k 𝒜 T t₀ = Measure.dirac (𝒜, T) := by
  rw [coalUntil]
  have : runUntil Λ top k 𝒜 T t₀ = fun _ => (𝒜, T) :=
    funext fun E => runUntil_of_card_le_one Λ top k 𝒜 T t₀ E h
  rw [this, Measure.map_const, measure_univ, one_smul]

theorem run_of_card_le_one (Λ : ℝ ≃o ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ)
    (E : Fin k → Sym2 (Finset ι) → ℝ), 𝒜.card ≤ 1 → run Λ k 𝒜 T t E = T
  | 0, _, _, _, _, _ => rfl
  | k + 1, 𝒜, T, t, E, h => by
    simp only [run]
    rw [step_of_no_pair (not_exists_isPair_of_card_le_one h)]
    exact run_of_card_le_one Λ k 𝒜 T t _ h

theorem pairsOf_pair {X Y : Finset ι} (h : X ≠ Y) : pairsOf {X, Y} = {s(X, Y)} := by
  ext p
  induction p using Sym2.ind with
  | _ A B =>
    rw [mem_pairsOf, isPair_mk_iff, Finset.mem_singleton, Sym2.eq_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, hA | hA, hB | hB⟩ <;> subst hA hB <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [h, Ne.symm h]

theorem mergeBlocks_pair {X Y : Finset ι} (h : X ≠ Y) : mergeBlocks {X, Y} X Y = {X ∪ Y} := by
  rw [mergeBlocks, Finset.erase_insert (by simpa using h), Finset.erase_singleton]
  rfl

/-- **Two blocks**: either nothing merges by `top`, or the two merge at `σ ≤ top` with density
`varStepDens`, and then nothing more can happen. -/
theorem lintegral_coalUntil_pair {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ) (top : ℝ) (k : ℕ)
    {X Y : Finset ι} (h : X ≠ Y) (T : Gen ι) (t₀ : ℝ)
    {F : Finset (Finset ι) × Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ S, F S ∂coalUntil Λ top (k + 1) {X, Y} T t₀
      = survUntil Λ top {X, Y} T t₀ * F ({X, Y}, T)
        + ∫⁻ σ in Set.Iic top, F ({X ∪ Y}, mergeGen T σ X Y) *
            varStepDens Λ {X, Y} T t₀ s(X, Y) σ := by
  rw [lintegral_coalUntil_succ hΛ top k _ T t₀ hF, pairsOf_pair h, Finset.sum_singleton]
  congr 1
  refine lintegral_congr fun σ => ?_
  simp only [mergePair_mk, mergeState_mk, mergeBlocks_pair h]
  rw [coalUntil_of_card_le_one _ _ _ _ _ (Finset.card_singleton _).le, lintegral_dirac' _ hF]

theorem survUntil_ne_top (Λ : ℝ ≃o ℝ) (top : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    survUntil Λ top 𝒜 T t₀ ≠ ∞ := ENNReal.ofReal_ne_top

/-- With two blocks the density of their merge below `top` has mass `1 - survUntil`. -/
theorem lintegral_varStepDens_pair {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ) (top : ℝ)
    {X Y : Finset ι} (h : X ≠ Y) (T : Gen ι) (t₀ : ℝ) :
    ∫⁻ σ in Set.Iic top, varStepDens Λ {X, Y} T t₀ s(X, Y) σ = 1 - survUntil Λ top {X, Y} T t₀ := by
  have := lintegral_coalUntil_pair hΛ top 0 h T t₀ (F := fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one, one_mul] at this
  rw [this, ENNReal.add_sub_cancel_left (survUntil_ne_top _ _ _ _ _)]

theorem step_pair (Λ : ℝ ≃o ℝ) {X Y : Finset ι} (h : X ≠ Y) (T : Gen ι) (t : ℝ)
    (E : Sym2 (Finset ι) → ℝ) :
    step Λ {X, Y} T t E
      = ({X ∪ Y}, mergeGen T (pairRing Λ T t E s(X, Y)) X Y, pairRing Λ T t E s(X, Y)) := by
  have hp : IsPair {X, Y} s(X, Y) := isPair_mk_iff.2 ⟨h, by simp, by simp⟩
  obtain ⟨h1, h2, -⟩ := firstPair_spec Λ {X, Y} T t E ⟨_, hp⟩
  have hfp2 : (firstPair Λ {X, Y} T t E).2 = s(X, Y) := by
    have := mem_pairsOf.2 h1
    rwa [pairsOf_pair h, Finset.mem_singleton] at this
  have hfp : firstPair Λ {X, Y} T t E = (pairRing Λ T t E s(X, Y), s(X, Y)) := by
    exact Prod.ext (by rw [h2, hfp2]) hfp2
  rw [step_eq_of_firstPair hfp hp, mergeBlocks_pair h]

theorem lt_pairRing (Λ : ℝ ≃o ℝ) (T : Gen ι) (t : ℝ) {E : Sym2 (Finset ι) → ℝ}
    (q : Sym2 (Finset ι)) (hE : 0 < E q) : t < pairRing Λ T t E q :=
  lt_of_le_of_lt (le_pairStart T t q) (lt_ring Λ _ hE)

theorem birth_singleton (T : Gen ι) (i : ι) (t : ℝ) : birth T {i} t = max (T i i) t := by
  simp [birth, Finset.fold_singleton]

/-- All the clocks are positive, almost surely. -/
theorem clocksK_pos_ae (k : ℕ) : ∀ᵐ E ∂clocksK ι k, ∀ i p, 0 < E i p := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (μ := fun _ : Fin k => clocks (Sym2 (Finset ι))) i)
    |>.quasiMeasurePreserving.ae clocks_pos_ae

/-! ### The coalescent above the root -/

/-- The event that the gene tree is `((0, 1), 2)`: `0` and `1` meet before `0` and `2`. -/
def threeEvent : Set (Gen (Fin 3)) := {G | G 0 1 < G 0 2}

theorem measurableSet_threeEvent : MeasurableSet threeEvent :=
  measurableSet_lt ((measurable_pi_apply 1).comp (measurable_pi_apply 0))
    ((measurable_pi_apply 2).comp (measurable_pi_apply 0))

/-- Two coalescences, the first of `X` and `Y` at `σ₀`, the second of `X ∪ Y` and `Z`. -/
theorem run_two {Λ : ℝ ≃o ℝ} {𝒜 : Finset (Finset ι)} {T : Gen ι} {t σ₀ : ℝ}
    {E : Fin 2 → Sym2 (Finset ι) → ℝ} {X Y Z : Finset ι}
    (hstep : step Λ 𝒜 T t (E 0) = mergeState 𝒜 T σ₀ s(X, Y))
    (hm : mergeBlocks 𝒜 X Y = {X ∪ Y, Z}) (hne : X ∪ Y ≠ Z) :
    run Λ 2 𝒜 T t E = mergeGen (mergeGen T σ₀ X Y)
      (pairRing Λ (mergeGen T σ₀ X Y) σ₀ (E 1) s(X ∪ Y, Z)) (X ∪ Y) Z := by
  show run Λ 1 (step Λ 𝒜 T t (E 0)).1 (step Λ 𝒜 T t (E 0)).2.1 (step Λ 𝒜 T t (E 0)).2.2
    (fun i => E i.succ) = _
  rw [hstep, mergeState_mk, hm]
  show (step Λ {X ∪ Y, Z} (mergeGen T σ₀ X Y) σ₀ (E 1)).2.1 = _
  rw [step_pair Λ hne]

/-- From the blocks `{0, 1}` and `{2}`, with `0` and `1` merged at `σ` below the start `h`, the
gene tree is `((0, 1), 2)` almost surely. -/
theorem coal_merged (Λ : ℝ ≃o ℝ) {σ h : ℝ} (hσ : σ < h) (T : Gen (Fin 3)) :
    coal Λ 2 {{0, 1}, {2}} (mergeGen T σ {0} {1}) h threeEvent = 1 := by
  rw [coal, Measure.map_apply (measurable_run_clocks _ _ _ _ _) measurableSet_threeEvent]
  have hX : ({0, 1} : Finset (Fin 3)) ≠ {2} := by decide
  have hae : ∀ᵐ E ∂clocksK (Fin 3) 2,
      E ∈ run Λ 2 {{0, 1}, {2}} (mergeGen T σ {0} {1}) h ⁻¹' threeEvent := by
    filter_upwards [clocksK_pos_ae 2] with E hE
    show run Λ 1 (step Λ {{0, 1}, {2}} (mergeGen T σ {0} {1}) h (E 0)).1
      (step Λ {{0, 1}, {2}} (mergeGen T σ {0} {1}) h (E 0)).2.1
      (step Λ {{0, 1}, {2}} (mergeGen T σ {0} {1}) h (E 0)).2.2 (fun i => E i.succ) ∈ threeEvent
    rw [step_pair Λ hX, run_of_card_le_one _ _ _ _ _ _ (Finset.card_singleton _).le]
    have hτ := lt_pairRing Λ (mergeGen T σ {0} {1}) h (E := E 0) s({0, 1}, {2}) (hE 0 _)
    simp only [threeEvent, Set.mem_ofPred_eq, mergeGen]
    simp
    linarith
  exact (prob_compl_eq_zero_iff ((measurable_run_clocks _ _ _ _ _) measurableSet_threeEvent)).1
    (ae_iff.1 hae)

/-- **From three single tips starting together at `h`, the gene tree is `((0, 1), 2)` with
probability `1/3`**: each pair is equally likely to merge first. -/
theorem coal_three_singletons (Λ : ℝ ≃o ℝ) {h : ℝ} (hh : 0 ≤ h) :
    coal Λ 2 {{0}, {1}, {2}} (startGen fun _ => 0) h threeEvent = 3⁻¹ := by
  set 𝒜 : Finset (Finset (Fin 3)) := {{0}, {1}, {2}} with h𝒜
  set T₀ : Gen (Fin 3) := startGen fun _ => 0 with hT₀
  rw [coal, Measure.map_apply (measurable_run_clocks _ _ _ _ _) measurableSet_threeEvent]
  have h01 : IsPair 𝒜 s({0}, {1}) := isPair_mk_iff.2 ⟨by decide, by decide, by decide⟩
  -- on positive clocks, the gene tree is `((0, 1), 2)` exactly when `0` and `1` merge first
  have key : ∀ E : Fin 2 → Sym2 (Finset (Fin 3)) → ℝ, (∀ i p, 0 < E i p) →
      (run Λ 2 𝒜 T₀ h E ∈ threeEvent ↔ (firstPair Λ 𝒜 T₀ h (E 0)).2 = s({0}, {1})) := by
    intro E hE
    obtain ⟨hpair, -, -⟩ := firstPair_spec Λ 𝒜 T₀ h (E 0) ⟨_, h01⟩
    have hstep := step_eq_of_firstPair_snd (Λ := Λ) (𝒜 := 𝒜) (T := T₀) (t₀ := h) (E := E 0)
      rfl hpair
    set σ₀ := (firstPair Λ 𝒜 T₀ h (E 0)).1
    generalize (firstPair Λ 𝒜 T₀ h (E 0)).2 = p at hpair hstep ⊢
    induction p using Sym2.ind with
    | _ X Y =>
      obtain ⟨hne, hX, hY⟩ := isPair_mk_iff.1 hpair
      simp only [h𝒜, Finset.mem_insert, Finset.mem_singleton] at hX hY
      have hτ : ∀ (U : Gen (Fin 3)) (q : Sym2 (Finset (Fin 3))), σ₀ < pairRing Λ U σ₀ (E 1) q :=
        fun U q => lt_pairRing Λ U σ₀ q (hE 1 q)
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [run_two hstep (Z := {2}) (by decide) (by decide)]
        simp only [threeEvent, Set.mem_ofPred_eq, mergeGen]
        simp
        exact hτ _ _
      · rw [run_two hstep (Z := {1}) (by decide) (by decide)]
        simp only [threeEvent, Set.mem_ofPred_eq, mergeGen]
        simp
        exact (hτ _ _).le
      · rw [run_two hstep (Z := {2}) (by decide) (by decide)]
        simp only [threeEvent, Set.mem_ofPred_eq, mergeGen]
        simp [Sym2.eq_swap]
        exact hτ _ _
      · exact absurd rfl hne
      · rw [run_two hstep (Z := {0}) (by decide) (by decide)]
        simp only [threeEvent, Set.mem_ofPred_eq, mergeGen]
        simp
      · rw [run_two hstep (Z := {1}) (by decide) (by decide)]
        simp only [threeEvent, Set.mem_ofPred_eq, mergeGen]
        simp
        exact (hτ _ _).le
      · rw [run_two hstep (Z := {0}) (by decide) (by decide)]
        simp only [threeEvent, Set.mem_ofPred_eq, mergeGen]
        simp
      · exact absurd rfl hne
  have hae : run Λ 2 𝒜 T₀ h ⁻¹' threeEvent
      =ᵐ[clocksK (Fin 3) 2] {E | (firstPair Λ 𝒜 T₀ h (E 0)).2 = s({0}, {1})} := by
    filter_upwards [clocksK_pos_ae 2] with E hE
    exact key E hE
  rw [measure_congr hae]
  have hset : MeasurableSet {E₀ : Sym2 (Finset (Fin 3)) → ℝ |
      (firstPair Λ 𝒜 T₀ h E₀).2 = s({0}, {1})} :=
    (measurable_firstPair_clocks Λ 𝒜 T₀ h).snd (MeasurableSet.of_discrete (s := {s({0}, {1})}))
  have hpre := (measurePreserving_eval (μ := fun _ : Fin 2 => clocks (Sym2 (Finset (Fin 3)))) 0)
    |>.measure_preimage hset.nullMeasurableSet
  refine hpre.trans ?_
  have hstart : ∀ q, IsPair 𝒜 q → pairStart T₀ h q = h := by
    intro q hq
    induction q using Sym2.ind with
    | _ X Y =>
      obtain ⟨-, hX, hY⟩ := isPair_mk_iff.1 hq
      simp only [h𝒜, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rw [pairStart_mk]
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
        simp [birth_singleton, hT₀, startGen, hh]
  rw [clocks_firstPair_eq 𝒜 T₀ h h hstart h01]
  have hc : 𝒜.card = 3 := by decide
  rw [hc]
  norm_num

/-! ### The three-species tree -/

/-- The species tree `((A, B), C)`: the gene `0` from `A`, `1` from `B`, `2` from `C`, all sampled
at height `0`; `A` and `B` split at `h₁`, and their ancestor and `C` at `h₂`. -/
def threeSpecies (Λa Λb Λc Λ₁ Λr : ℝ ≃o ℝ) (h₁ h₂ : ℝ) : SpeciesTree (Fin 3) :=
  .node h₂ Λr (.node h₁ Λ₁ (.leaf {0} 0 Λa) (.leaf {1} 0 Λb)) (.leaf {2} 0 Λc)

/-- A species with a single gene passes it up its branch unchanged. -/
theorem lintegral_above_leaf_single (i : ι) (b : ℝ) (Λ : ℝ ≃o ℝ) (top : ℝ) (T : Gen ι)
    {F : Finset (Finset ι) × Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂above (.leaf {i} b Λ) top T = F ({{i}}, T) := by
  rw [lintegral_above _ _ _ hF, below, Kernel.deterministic_apply, lintegral_dirac]
  simp only [Finset.image_singleton, SpeciesTree.rate, SpeciesTree.bottom]
  rw [coalUntil_of_card_le_one _ _ _ _ _ (Finset.card_singleton _).le, lintegral_dirac' _ hF]

/-- **Three species: the gene tree matches the species tree with probability
`1 - (2/3) e^{-t}`**, `t = Λ₁ h₂ - Λ₁ h₁` the length of the internal branch in coalescent units.
The time changes of the other branches do not enter. -/
@[cites hudson1983 pamilo1988
  "three species, one gene each: the gene tree matches the species tree with probability `1 - \
  (2/3) e^{-t}`"
  "here for any population sizes outside the internal branch"]
theorem msc_threeSpecies (Λa Λb Λc Λr : ℝ ≃o ℝ) {Λ₁ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ₁)
    {h₁ h₂ : ℝ} (h0 : 0 ≤ h₁) (h12 : h₁ ≤ h₂) :
    msc (threeSpecies Λa Λb Λc Λ₁ Λr h₁ h₂) (fun _ => 0) threeEvent
      = ENNReal.ofReal (1 - 2 / 3 * Real.exp (-(Λ₁ h₂ - Λ₁ h₁))) := by
  set T₀ : Gen (Fin 3) := startGen fun _ => 0 with hT₀
  -- the probability of the event from the state at the bottom of the root branch
  let Φ : Finset (Finset (Fin 3)) × Gen (Fin 3) → ℝ≥0∞ := fun x =>
    rootK Λr (mscSteps (Fin 3)) h₂ x threeEvent
  have hΦ : Measurable Φ := Kernel.measurable_coe _ measurableSet_threeEvent
  let Ψ : Finset (Finset (Fin 3)) × Gen (Fin 3) → ℝ≥0∞ := fun x => Φ (x.1 ∪ {{2}}, x.2)
  have hΨ : Measurable Ψ :=
    hΦ.comp (((measurable_from_top (f := fun 𝒜 : Finset (Finset (Fin 3)) => 𝒜 ∪ {{2}})).comp
      measurable_fst).prodMk measurable_snd)
  let H : Finset (Finset (Fin 3)) × Gen (Fin 3) → ℝ≥0∞ := fun x =>
    ∫⁻ y, Ψ y ∂branchK Λ₁ h₂ (branchSteps (Fin 3)) h₁ x
  have hH : Measurable H := hΨ.lintegral_kernel
  have hpool : ∀ {G : Finset (Finset (Fin 3)) × Gen (Fin 3) → ℝ≥0∞}, Measurable G →
      ∀ 𝒜 : Finset (Finset (Fin 3)),
      Measurable fun y : Finset (Finset (Fin 3)) × Gen (Fin 3) => G (𝒜 ∪ y.1, y.2) :=
    fun hG 𝒜 => hG.comp (measurable_pool.comp (measurable_const.prodMk measurable_id))
  -- unfold the model
  have step1 : msc (threeSpecies Λa Λb Λc Λ₁ Λr h₁ h₂) (fun _ => 0) threeEvent
      = ∫⁻ x, Φ x ∂below (threeSpecies Λa Λb Λc Λ₁ Λr h₁ h₂) T₀ := by
    rw [← lintegral_indicator_one measurableSet_threeEvent,
      lintegral_msc _ _ (measurable_one.indicator measurableSet_threeEvent)]
    refine lintegral_congr fun x => ?_
    rw [lintegral_indicator_one measurableSet_threeEvent]
    show _ = rootK Λr (mscSteps (Fin 3)) h₂ x threeEvent
    rw [rootK_apply]
    rfl
  have step2 : ∫⁻ x, Φ x ∂below (threeSpecies Λa Λb Λc Λ₁ Λr h₁ h₂) T₀
      = ∫⁻ x, Ψ x ∂above (.node h₁ Λ₁ (.leaf {0} 0 Λa) (.leaf {1} 0 Λb)) h₂ T₀ := by
    rw [threeSpecies, lintegral_below_node _ _ _ _ _ hΦ]
    refine lintegral_congr fun x => ?_
    exact lintegral_above_leaf_single 2 0 Λc h₂ x.2 (hpool hΦ x.1)
  have step3 : ∫⁻ x, Ψ x ∂above (.node h₁ Λ₁ (.leaf {0} 0 Λa) (.leaf {1} 0 Λb)) h₂ T₀
      = ∫⁻ y, Ψ y ∂coalUntil Λ₁ h₂ (branchSteps (Fin 3)) {{0}, {1}} T₀ h₁ := by
    rw [above, Kernel.lintegral_comp _ _ _ hΨ]
    change ∫⁻ x, H x ∂below (.node h₁ Λ₁ (.leaf {0} 0 Λa) (.leaf {1} 0 Λb)) T₀ = _
    rw [lintegral_below_node _ _ _ _ _ hH,
      lintegral_above_leaf_single 0 0 Λa h₁ T₀ (measurable_comp_discrete
        (g := fun 𝒜 (x : Finset (Finset (Fin 3)) × Gen (Fin 3)) =>
          ∫⁻ y, H (𝒜 ∪ y.1, y.2) ∂above (.leaf {1} 0 Λb) h₁ x.2)
        (fun 𝒜 => (hpool hH 𝒜).lintegral_kernel.comp measurable_snd) measurable_fst),
      lintegral_above_leaf_single 1 0 Λb h₁ T₀ (hpool hH _)]
    simp only [H]
    rw [lintegral_branchK _ _ _ _ _ hΨ]
    rfl
  -- the internal branch
  have h01 : ({0} : Finset (Fin 3)) ≠ {1} := by decide
  have hsteps : branchSteps (Fin 3) = 7 + 1 := rfl
  rw [step1, step2, step3, hsteps, lintegral_coalUntil_pair hΛ h₂ 7 h01 T₀ h₁ hΨ]
  -- no merge on the internal branch: the three lineages start together at `h₂`
  have hP1 : Ψ ({{0}, {1}}, T₀) = 3⁻¹ := by
    simp only [Ψ, Φ, rootK_apply]
    exact coal_three_singletons Λr (h0.trans h12)
  -- a merge at `σ < h₂`: the gene tree is `((0, 1), 2)`
  have hP2 : ∀ σ ∈ Set.Iio h₂, Ψ ({{0} ∪ {1}}, mergeGen T₀ σ {0} {1})
      * varStepDens Λ₁ {{0}, {1}} T₀ h₁ s({0}, {1}) σ
      = varStepDens Λ₁ {{0}, {1}} T₀ h₁ s({0}, {1}) σ := by
    intro σ hσ
    simp only [Ψ, Φ, rootK_apply]
    have hb : ({{0} ∪ {1}} ∪ {{2}} : Finset (Finset (Fin 3))) = {{0, 1}, {2}} := by decide
    rw [hb, show mscSteps (Fin 3) = 2 from rfl, coal_merged Λr hσ, one_mul]
  rw [hP1, ← setLIntegral_congr Iio_ae_eq_Iic, setLIntegral_congr_fun measurableSet_Iio hP2,
    setLIntegral_congr Iio_ae_eq_Iic, lintegral_varStepDens_pair hΛ h₂ h01 T₀ h₁]
  -- the survival on the internal branch
  have hsurv : survUntil Λ₁ h₂ {{0}, {1}} T₀ h₁ = ENNReal.ofReal (Real.exp (-(Λ₁ h₂ - Λ₁ h₁))) := by
    rw [survUntil, pairsOf_pair h01, Finset.sum_singleton, pairStart_mk, birth_singleton,
      birth_singleton]
    simp only [hT₀, startGen, ite_true, max_eq_right h0, max_self]
    rw [max_eq_left (sub_nonneg.2 (Λ₁.monotone h12))]
  rw [hsurv]
  set e := Real.exp (-(Λ₁ h₂ - Λ₁ h₁)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Λ₁.monotone h12])
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ he0,
    show (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 3⁻¹ by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
    ← ENNReal.ofReal_mul he0, ← ENNReal.ofReal_add (by positivity) (by linarith)]
  congr 1
  ring

end PhyloLean
