import PhyloLean.Coalescent.History
import PhyloLean.Coalescent.MergeGraft
import PhyloLean.Coalescent.Singletons
import PhyloLean.Coalescent.StepClock
import Mathlib.Data.Sym.Card

/-!
# The law of the history when all lineages start together

When every lineage present has the same birth, the pair that merges first is uniform among the
pairs present, and what follows does not depend on when it merged. So every possible history of
`k` coalescences has the same probability.

| Object | Meaning |
|---|---|
| `pairsOf 𝒜` | the pairs of distinct blocks of `𝒜`; there are `C(|𝒜|, 2)` of them |
| `firstSet 𝒜 p` | the clocks for which the clock of `p` is strictly the first among the pairs of `𝒜` |
| `clocks_firstPair_eq` | from equal births, each pair is the first to merge with probability `1 / C(|𝒜|, 2)` |
| `history_prob` | from equal births, each possible history has probability `1 / ∏ C(k + 1 - j, 2)` |
| `history_prob_prior` | the same for the coalescent with contemporaneous tips |
| `prod_choose_two` | `∏_{j < n - 1} C(n - j, 2) = n! (n - 1)! / 2^(n - 1)` |
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The pairs present -/

open Classical in
/-- The pairs of distinct blocks of `𝒜`. -/
noncomputable def pairsOf (𝒜 : Finset (Finset ι)) : Finset (Sym2 (Finset ι)) :=
  Finset.univ.filter (IsPair 𝒜)

theorem mem_pairsOf {𝒜 : Finset (Finset ι)} {p : Sym2 (Finset ι)} :
    p ∈ pairsOf 𝒜 ↔ IsPair 𝒜 p := by
  simp [pairsOf]

/-- There are `C(|𝒜|, 2)` pairs of distinct blocks. -/
theorem card_pairsOf (𝒜 : Finset (Finset ι)) : (pairsOf 𝒜).card = 𝒜.card.choose 2 := by
  classical
  rw [← Sym2.card_image_offDiag]
  congr 1
  ext p
  induction p using Sym2.ind with
  | _ X Y =>
    rw [mem_pairsOf, isPair_mk_iff, Finset.mem_image]
    constructor
    · rintro ⟨hne, hX, hY⟩
      exact ⟨(X, Y), Finset.mem_offDiag.2 ⟨hX, hY, hne⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, hab, h⟩
      rw [Finset.mem_offDiag] at hab
      have h' : s(a, b) = s(X, Y) := h
      rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hab.2.2, hab.1, hab.2.1⟩
      · exact ⟨hab.2.2.symm, hab.2.1, hab.1⟩

/-! ### The first pair is uniform -/

/-- The clocks for which the clock of `p` is strictly the first among the pairs of `𝒜`. -/
def firstSet (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)) : Set (Sym2 (Finset ι) → ℝ) :=
  {E | ∀ q, IsPair 𝒜 q → q ≠ p → E p < E q}

/-- With equal starts and no ties, `p` merges first exactly when its clock is the first. -/
theorem firstPair_snd_eq_iff {Λ : ℝ ≃o ℝ} {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ τ : ℝ}
    (hτ : ∀ q, IsPair 𝒜 q → pairStart T t₀ q = τ) {p : Sym2 (Finset ι)} (hp : IsPair 𝒜 p)
    {E : Sym2 (Finset ι) → ℝ}
    (hE : ∀ a b, a ≠ b → pairRing Λ T t₀ E a ≠ pairRing Λ T t₀ E b) :
    (firstPair Λ 𝒜 T t₀ E).2 = p ↔ E ∈ firstSet 𝒜 p := by
  have hspec := firstAlarm_spec (IsPair 𝒜) (pairRing Λ T t₀ E) Finset.univ.toList s(∅, ∅)
    (not_isPair_diag 𝒜 ∅)
  constructor
  · intro h
    have h' : (firstAlarm (IsPair 𝒜) (pairRing Λ T t₀ E) Finset.univ.toList s(∅, ∅)).2 = p := h
    have hok : IsPair 𝒜
        (firstAlarm (IsPair 𝒜) (pairRing Λ T t₀ E) Finset.univ.toList s(∅, ∅)).2 := by
      rw [h']; exact hp
    obtain ⟨-, hτeq, hle⟩ := hspec.2.1 hok
    intro q hq hne
    have h1 := hle q (Finset.mem_toList.2 (Finset.mem_univ q)) hq
    rw [hτeq, h'] at h1
    have h2 : pairRing Λ T t₀ E p < pairRing Λ T t₀ E q := lt_of_le_of_ne h1 (hE p q (Ne.symm hne))
    unfold pairRing at h2
    rw [hτ p hp, hτ q hq, ring_lt_ring_iff] at h2
    linarith
  · intro h
    have key := firstAlarm_eq_of_unique (IsPair 𝒜) (pairRing Λ T t₀ E) Finset.univ.toList
      s(∅, ∅) (not_isPair_diag 𝒜 ∅) (C := p) (Finset.mem_toList.2 (Finset.mem_univ p)) hp
      (fun q _ hq hne => by
        have := h q hq hne
        unfold pairRing
        rw [hτ p hp, hτ q hq, ring_lt_ring_iff]
        linarith)
    have : firstPair Λ 𝒜 T t₀ E = (pairRing Λ T t₀ E p, p) := key
    rw [this]

/-- By symmetry of the clocks, the clock of each pair is the first with the same probability. -/
theorem clocks_firstSet_eq (𝒜 : Finset (Finset ι)) {p q : Sym2 (Finset ι)} (hp : IsPair 𝒜 p)
    (hq : IsPair 𝒜 q) :
    clocks (Sym2 (Finset ι)) (firstSet 𝒜 p) = clocks (Sym2 (Finset ι)) (firstSet 𝒜 q) := by
  have mp := measurePreserving_clocks_reindex (Equiv.swap p q)
  rw [← mp.measure_preimage_equiv (firstSet 𝒜 q)]
  congr 1
  have key : ∀ (E : Sym2 (Finset ι) → ℝ) (a : Sym2 (Finset ι)),
      (MeasurableEquiv.piCongrLeft (fun _ : Sym2 (Finset ι) => ℝ) (Equiv.swap p q)) E a
        = E (Equiv.swap p q a) := by
    intro E a
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : Sym2 (Finset ι) => ℝ) (Equiv.swap p q) E
      (Equiv.swap p q a)
    rw [Equiv.swap_apply_self] at this
    exact this
  have hpair : ∀ r, IsPair 𝒜 r → IsPair 𝒜 (Equiv.swap p q r) := by
    intro r hr
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact hq
    · exact hp
    · exact hr
  ext E
  simp only [Set.mem_preimage, firstSet, Set.mem_ofPred_eq, key, Equiv.swap_apply_right]
  constructor
  · intro h r hr hne
    have h1 := h (Equiv.swap p q r) (hpair r hr) (fun hc => hne (by
      have := congrArg (Equiv.swap p q) hc
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this))
    exact h1
  · intro h r hr hne
    have h1 := h (Equiv.swap p q r) (hpair r hr) (fun hc => hne (by
      have := congrArg (Equiv.swap p q) hc
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this))
    rwa [Equiv.swap_apply_self] at h1

/-- From equal starts, each pair present is the first to merge with probability
`1 / C(|𝒜|, 2)`. -/
theorem clocks_firstPair_eq {Λ : ℝ ≃o ℝ} (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ τ : ℝ)
    (hτ : ∀ q, IsPair 𝒜 q → pairStart T t₀ q = τ) {p : Sym2 (Finset ι)} (hp : IsPair 𝒜 p) :
    clocks (Sym2 (Finset ι)) {E | (firstPair Λ 𝒜 T t₀ E).2 = p}
      = ((𝒜.card.choose 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  set μ := clocks (Sym2 (Finset ι)) with hμ
  let W : Sym2 (Finset ι) → Set (Sym2 (Finset ι) → ℝ) := fun q =>
    {E | (firstPair Λ 𝒜 T t₀ E).2 = q}
  have hWm : ∀ q, MeasurableSet (W q) := fun q =>
    (measurable_firstPair_clocks Λ 𝒜 T t₀).snd (MeasurableSet.of_discrete (s := {q}))
  have hWA : ∀ q, IsPair 𝒜 q → μ (W q) = μ (firstSet 𝒜 q) := by
    intro q hq
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [ae_no_ties T t₀] with E hE
    exact firstPair_snd_eq_iff hτ hq hE
  have hall : ∀ q ∈ pairsOf 𝒜, μ (W q) = μ (W p) := by
    intro q hq
    rw [mem_pairsOf] at hq
    rw [hWA q hq, hWA p hp, clocks_firstSet_eq 𝒜 hq hp]
  have hdisj : Set.PairwiseDisjoint (↑(pairsOf 𝒜)) W := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun E ha hb => hab ?_
    have ha' : (firstPair Λ 𝒜 T t₀ E).2 = a := ha
    have hb' : (firstPair Λ 𝒜 T t₀ E).2 = b := hb
    rw [← ha', hb']
  have hunion : (⋃ q ∈ pairsOf 𝒜, W q) = Set.univ := by
    refine Set.eq_univ_of_forall fun E => ?_
    obtain ⟨X, Y, hX, hY, hXY, hfp, -⟩ := step_eq Λ 𝒜 T t₀ ⟨p, hp⟩ E
    refine Set.mem_biUnion (x := s(X, Y)) (mem_pairsOf.2 (isPair_mk_iff.2 ⟨hXY, hX, hY⟩)) ?_
    change (firstPair Λ 𝒜 T t₀ E).2 = s(X, Y)
    rw [hfp]
  have hsum : ∑ q ∈ pairsOf 𝒜, μ (W q) = 1 := by
    rw [← measure_biUnion_finset hdisj fun q _ => hWm q, hunion, measure_univ]
  rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, card_pairsOf] at hsum
  rw [mul_comm] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left hsum

/-! ### Measurability of the history -/

section Measurable

/-- Histories carry the discrete σ-algebra. -/
local instance instMeasurableSpaceHistory : MeasurableSpace (List (Sym2 (Finset ι))) := ⊤

local instance : DiscreteMeasurableSpace (List (Sym2 (Finset ι))) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

attribute [local irreducible] step firstPair in
/-- The history is a measurable function of the genealogy, the time and the clocks. -/
theorem measurable_history (Λ : ℝ ≃o ℝ) (k : ℕ) : ∀ 𝒜 : Finset (Finset ι),
    Measurable fun x : Gen ι × ℝ × (Fin k → Sym2 (Finset ι) → ℝ) =>
      history Λ k 𝒜 x.1 x.2.1 x.2.2 := by
  induction k with
  | zero => intro 𝒜; exact measurable_const
  | succ k ih =>
    intro 𝒜
    simp only [history]
    have h0 : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        ((x.1, x.2.1, x.2.2 0) : Gen ι × ℝ × (Sym2 (Finset ι) → ℝ)) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_pi_apply (0 : Fin (k + 1))).comp (measurable_snd.comp measurable_snd)))
    have hst : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        step Λ 𝒜 x.1 x.2.1 (x.2.2 0) := (measurable_step Λ 𝒜).comp h0
    have hfp : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        (firstPair Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2 := ((measurable_firstPair Λ 𝒜).comp h0).snd
    have hrest : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        fun i : Fin k => x.2.2 i.succ :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    have hg : ∀ 𝒜' : Finset (Finset ι),
        Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
          history Λ k 𝒜' (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.1 (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.2
            fun i => x.2.2 i.succ := fun 𝒜' =>
      (ih 𝒜').comp (hst.snd.fst.prodMk (hst.snd.snd.prodMk hrest))
    have hH : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        history Λ k (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).1 (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.1
          (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.2 fun i => x.2.2 i.succ :=
      measurable_comp_discrete
        (g := fun 𝒜' (x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ)) =>
          history Λ k 𝒜' (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.1 (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.2
            fun i => x.2.2 i.succ) hg hst.fst
    have hc : ∀ q : Sym2 (Finset ι),
        Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
          q :: history Λ k (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).1 (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.1
            (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.2 fun i => x.2.2 i.succ := fun q =>
      (measurable_of_countable fun L : List (Sym2 (Finset ι)) => q :: L).comp hH
    exact measurable_comp_discrete
      (g := fun q (x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ)) =>
        q :: history Λ k (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).1 (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.1
          (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.2 fun i => x.2.2 i.succ) hc hfp

theorem measurable_history_clocks (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    Measurable (history Λ k 𝒜 T t₀) :=
  (measurable_history Λ k 𝒜).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

attribute [local irreducible] step firstPair in
/-- The history after the first step, as a function of the first clocks and the rest. -/
theorem measurable_history_after_step (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t₀ : ℝ) :
    Measurable fun y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) =>
      history Λ k (step Λ 𝒜 T t₀ y.1).1 (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2 := by
  have hst : Measurable fun y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) =>
      step Λ 𝒜 T t₀ y.1 := (measurable_step_clocks Λ 𝒜 T t₀).comp measurable_fst
  have hg : ∀ 𝒜' : Finset (Finset ι),
      Measurable fun y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) =>
        history Λ k 𝒜' (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2 := fun 𝒜' =>
    (measurable_history Λ k 𝒜').comp (hst.snd.fst.prodMk (hst.snd.snd.prodMk measurable_snd))
  exact measurable_comp_discrete
    (g := fun 𝒜' (y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ)) =>
      history Λ k 𝒜' (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2) hg hst.fst

/-- The event that the run has a given history is measurable. -/
theorem measurableSet_history_eq (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (L : List (Sym2 (Finset ι))) : MeasurableSet {E | history Λ k 𝒜 T t₀ E = L} :=
  (measurable_history_clocks Λ k 𝒜 T t₀) (MeasurableSet.of_discrete (s := {L}))

/-! ### Equal births are kept by a merge -/

/-- If all blocks have birth `τ` and two of them merge at `σ ≥ τ`, then looked at from `σ` every
block of the new state has birth `σ`. -/
theorem birth_merge_eq {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ τ : ℝ}
    (hb : ∀ Z ∈ 𝒜, birth T Z t₀ = τ) {X Y : Finset ι} (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) {σ : ℝ}
    (hσ : τ ≤ σ) : ∀ Z ∈ mergeBlocks 𝒜 X Y, birth (mergeGen T σ X Y) Z σ = σ := by
  intro Z hZ
  refine le_antisymm ?_ (le_birth _ _ _)
  rw [birth_le_iff]
  refine ⟨le_rfl, fun i hi j hj => ?_⟩
  unfold mergeGen
  split_ifs with h
  · exact le_rfl
  · rcases mem_mergeBlocks.1 hZ with rfl | ⟨hZ𝒜, -, -⟩
    · rcases Finset.mem_union.1 hi with hiX | hiY
      · rcases Finset.mem_union.1 hj with hjX | hjY
        · exact (le_birth_of_mem T t₀ hiX hjX).trans ((hb X hX).le.trans hσ)
        · exact absurd (Or.inl ⟨hiX, hjY⟩) h
      · rcases Finset.mem_union.1 hj with hjX | hjY
        · exact absurd (Or.inr ⟨hiY, hjX⟩) h
        · exact (le_birth_of_mem T t₀ hiY hjY).trans ((hb Y hY).le.trans hσ)
    · exact (le_birth_of_mem T t₀ hi hj).trans ((hb Z hZ𝒜).le.trans hσ)

/-! ### Every history is equally likely -/

attribute [local irreducible] step firstPair in
/-- From a state whose blocks all have the same birth, each possible history of the `k`
coalescences has probability `1 / ∏_{j < k} C(k + 1 - j, 2)`. -/
theorem history_prob {Λ : ℝ ≃o ℝ} (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (hV : Valid 𝒜) (hcard : 𝒜.card = k + 1)
    (hb : ∃ τ, ∀ Z ∈ 𝒜, birth T Z t₀ = τ)
    (L : List (Sym2 (Finset ι))) (hL : IsHistory 𝒜 L) (hlen : L.length = k) :
    (Measure.pi fun _ : Fin k => clocks (Sym2 (Finset ι))) {E | history Λ k 𝒜 T t₀ E = L}
      = (∏ j ∈ Finset.range k, (((k + 1 - j).choose 2 : ℕ) : ℝ≥0∞))⁻¹ := by
  induction k generalizing 𝒜 T t₀ L with
  | zero =>
    have hnil : L = [] := List.length_eq_zero_iff.1 hlen
    subst hnil
    have : {E : Fin 0 → Sym2 (Finset ι) → ℝ | history Λ 0 𝒜 T t₀ E = []} = Set.univ :=
      Set.eq_univ_of_forall fun E => rfl
    rw [this, measure_univ]
    simp
  | succ k ih =>
    obtain ⟨τ, hτ⟩ := hb
    cases L with
    | nil => simp at hlen
    | cons p L' =>
      obtain ⟨hp, hL'⟩ := hL
      have hlen' : L'.length = k := by simpa using hlen
      set μ := clocks (Sym2 (Finset ι)) with hμ
      set c : ℝ≥0∞ := (∏ j ∈ Finset.range k, (((k + 1 - j).choose 2 : ℕ) : ℝ≥0∞))⁻¹ with hc
      have hstart : ∀ q, IsPair 𝒜 q → pairStart T t₀ q = τ := by
        intro q hq
        induction q using Sym2.ind with
        | _ X Y =>
          obtain ⟨-, hX, hY⟩ := isPair_mk_iff.1 hq
          rw [pairStart_mk, hτ X hX, hτ Y hY, max_self]
      let S : Set ((Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ)) :=
        {y | (firstPair Λ 𝒜 T t₀ y.1).2 = p ∧
          history Λ k (step Λ 𝒜 T t₀ y.1).1 (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2
            = L'}
      have hWm : MeasurableSet {E : Sym2 (Finset ι) → ℝ | (firstPair Λ 𝒜 T t₀ E).2 = p} :=
        (measurable_firstPair_clocks Λ 𝒜 T t₀).snd (MeasurableSet.of_discrete (s := {p}))
      have hS : MeasurableSet S := by
        have h1 : MeasurableSet {y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) |
            (firstPair Λ 𝒜 T t₀ y.1).2 = p} := measurable_fst hWm
        have h2 : MeasurableSet {y : (Sym2 (Finset ι) → ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) |
            history Λ k (step Λ 𝒜 T t₀ y.1).1 (step Λ 𝒜 T t₀ y.1).2.1 (step Λ 𝒜 T t₀ y.1).2.2 y.2
              = L'} :=
          (measurable_history_after_step Λ k 𝒜 T t₀) (MeasurableSet.of_discrete (s := {L'}))
        exact h1.inter h2
      have mp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (k + 1) => clocks (Sym2 (Finset ι))) 0
      have hset : {E : Fin (k + 1) → Sym2 (Finset ι) → ℝ | history Λ (k + 1) 𝒜 T t₀ E = p :: L'}
          = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Sym2 (Finset ι) → ℝ) 0)
            ⁻¹' S := by
        ext E
        change (firstPair Λ 𝒜 T t₀ (E 0)).2 ::
            history Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1
              (step Λ 𝒜 T t₀ (E 0)).2.2 (fun i => E i.succ) = p :: L' ↔
          (firstPair Λ 𝒜 T t₀ (E 0)).2 = p ∧
            history Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1
              (step Λ 𝒜 T t₀ (E 0)).2.2 (fun i => E i.succ) = L'
        rw [List.cons.injEq]
      rw [hset, mp.measure_preimage_equiv, Measure.prod_apply hS]
      have hae : ∀ᵐ E ∂μ, (Measure.pi fun _ : Fin k => clocks (Sym2 (Finset ι))) (Prod.mk E ⁻¹' S)
          = Set.indicator {E : Sym2 (Finset ι) → ℝ | (firstPair Λ 𝒜 T t₀ E).2 = p}
              (fun _ => c) E := by
        filter_upwards [clocks_pos_ae (P := Sym2 (Finset ι))] with E hE
        by_cases hW : (firstPair Λ 𝒜 T t₀ E).2 = p
        · rw [Set.indicator_of_mem (show E ∈ {E : Sym2 (Finset ι) → ℝ |
            (firstPair Λ 𝒜 T t₀ E).2 = p} from hW)]
          have hpre : Prod.mk E ⁻¹' S = {E' : Fin k → Sym2 (Finset ι) → ℝ |
              history Λ k (step Λ 𝒜 T t₀ E).1 (step Λ 𝒜 T t₀ E).2.1 (step Λ 𝒜 T t₀ E).2.2 E'
                = L'} := by
            ext E'
            change ((firstPair Λ 𝒜 T t₀ E).2 = p ∧ _) ↔ _
            exact and_iff_right hW
          rw [hpre]
          obtain ⟨X, Y, hX, hY, hXY, hfp, hstep⟩ := step_eq Λ 𝒜 T t₀ ⟨p, hp⟩ E
          have hpXY : s(X, Y) = p := by rw [hfp] at hW; exact hW
          subst hpXY
          rw [hstep]
          have hσ : τ ≤ ring Λ (max (birth T X t₀) (birth T Y t₀)) (E s(X, Y)) := by
            rw [hτ X hX, hτ Y hY, max_self]
            exact le_ring Λ _ (hE s(X, Y)).le
          refine ih _ _ _ (hV.mergeBlocks hX hY hXY) ?_
            ⟨_, birth_merge_eq hτ hX hY hσ⟩ L' hL' hlen'
          have := card_mergeBlocks hV hX hY hXY
          omega
        · rw [Set.indicator_of_notMem (show E ∉ {E : Sym2 (Finset ι) → ℝ |
            (firstPair Λ 𝒜 T t₀ E).2 = p} from hW)]
          have hpre : Prod.mk E ⁻¹' S = ∅ := by
            ext E'
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro h
            exact hW h.1
          rw [hpre, measure_empty]
      rw [lintegral_congr_ae hae, lintegral_indicator_const hWm,
        clocks_firstPair_eq 𝒜 T t₀ τ hstart hp, hcard, Finset.prod_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr ?_)]
      rw [Nat.cast_ne_zero]
      have : 0 < (k + 1 + 1).choose 2 := Nat.choose_pos (by omega)
      omega

end Measurable

/-! ### The coalescent with contemporaneous tips -/

theorem birth_startGen_singleton_le_iff (s : ι → ℝ) (i : ι) (t₀ c : ℝ) :
    birth (startGen s) {i} t₀ ≤ c ↔ t₀ ≤ c ∧ s i ≤ c := by
  rw [birth_le_iff]
  constructor
  · rintro ⟨h, h'⟩
    have := h' i (Finset.mem_singleton_self i) i (Finset.mem_singleton_self i)
    simp only [startGen, if_true] at this
    exact ⟨h, this⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, fun a ha b hb => ?_⟩
    rw [Finset.mem_singleton] at ha hb
    subst ha; subst hb
    simp only [startGen, if_true]
    exact h'

/-- With contemporaneous tips, each possible history of the coalescent has probability
`1 / ∏_{j < n - 1} C(n - j, 2)`. -/
theorem history_prob_prior {Λ : ℝ ≃o ℝ} (s : ι → ℝ) (t₀ : ℝ) (hs : ∀ i j, s i = s j)
    (hn : 1 ≤ Fintype.card ι) (L : List (Sym2 (Finset ι))) (hL : IsHistory (singletons ι) L)
    (hlen : L.length = Fintype.card ι - 1) :
    (Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι)))
        {E | history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E = L}
      = (∏ j ∈ Finset.range (Fintype.card ι - 1),
          (((Fintype.card ι - j).choose 2 : ℕ) : ℝ≥0∞))⁻¹ := by
  have hi : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i₀⟩ := hi
  have hb : ∃ τ, ∀ Z ∈ singletons ι, birth (startGen s) Z t₀ = τ := by
    refine ⟨birth (startGen s) {i₀} t₀, fun Z hZ => ?_⟩
    obtain ⟨i, rfl⟩ := mem_singletons_iff.1 hZ
    apply le_antisymm
    · rw [birth_startGen_singleton_le_iff, hs i i₀, ← birth_startGen_singleton_le_iff]
    · rw [birth_startGen_singleton_le_iff, hs i₀ i, ← birth_startGen_singleton_le_iff]
  have h := history_prob (Λ := Λ) (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ valid_singletons
    (by rw [card_singletons_eq]; omega) hb L hL hlen
  rw [Nat.sub_add_cancel hn] at h
  exact h

/-! ### The number of histories -/

/-- `∏_{j < m} C(m + 1 - j, 2) · 2^m = (m + 1)! m!`. -/
theorem prod_choose_two_mul (m : ℕ) :
    (∏ j ∈ Finset.range m, (m + 1 - j).choose 2) * 2 ^ m = (m + 1).factorial * m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    have h2 : (m + 1 + 1).choose 2 * 2 = (m + 1 + 1) * (m + 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 1 + 1)).two_dvd
    calc (∏ j ∈ Finset.range m, (m + 1 - j).choose 2) * (m + 1 + 1).choose 2 * 2 ^ (m + 1)
        = ((∏ j ∈ Finset.range m, (m + 1 - j).choose 2) * 2 ^ m) * ((m + 1 + 1).choose 2 * 2) := by
          ring
      _ = (m + 1).factorial * m.factorial * ((m + 1 + 1) * (m + 1)) := by rw [ih, h2]
      _ = (m + 1 + 1).factorial * (m + 1).factorial := by
          rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; ring

/-- The number of possible histories of the coalescent on `n` tips, in product form:
`∏_{j < n - 1} C(n - j, 2) · 2^(n - 1) = n! (n - 1)!`. -/
theorem prod_choose_two_mul' {n : ℕ} (hn : 1 ≤ n) :
    (∏ j ∈ Finset.range (n - 1), (n - j).choose 2) * 2 ^ (n - 1)
      = n.factorial * (n - 1).factorial := by
  have h := prod_choose_two_mul (n - 1)
  rw [Nat.sub_add_cancel hn] at h
  exact h

/-- `∏_{j < n - 1} C(n - j, 2) = n! (n - 1)! / 2^(n - 1)`, the number of ranked trees on `n`
labelled leaves. -/
theorem prod_choose_two {n : ℕ} (hn : 1 ≤ n) :
    ∏ j ∈ Finset.range (n - 1), (n - j).choose 2
      = n.factorial * (n - 1).factorial / 2 ^ (n - 1) := by
  rw [← prod_choose_two_mul' hn, Nat.mul_div_cancel _ (by positivity)]

end PhyloLean
