import PhyloLean.MultiSpecies.GeneTree

/-!
# The step density of the multispecies coalescent

Facts on `SpeciesTree.surv`, the probability that nothing merges, on `SpeciesTree.stepUntil`, the
density of the next coalescence in the branches of a subtree, and on `mscStep`, that of the whole
species tree.

| Object | Meaning |
|---|---|
| `pairGen T σ p` | the matrix after the pair `p` merges at `σ` |
| `AgreeOn C T T'` | the two matrices have the same entries within `C` |

| Theorem | Statement |
|---|---|
| `measurable_mscStep` | the step density is measurable in the matrix, the time and the height |
| `mscStep_ne_zero` | it is zero unless `p` is a pair of blocks and `σ` is after the start of `p` |
| `surv_congr`, `stepUntil_congr` | both read only the blocks and the entries within the tips of the subtree |
| `surv_mul` | **no merge from `a` to `σ` is no merge from `a` to `c` and none from `c` to `σ`** |
| `surv_mul_stepUntil` | **a next merge at `σ > c` is no merge from `a` to `c`, then a next merge at `σ` from `c`** |
| `surv_of_top_le`, `stepUntil_eq_zero_of_top_lt` | nothing merges above the top |
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The matrix after a merge -/

/-- The matrix after the pair `p` merges at height `σ`. -/
def pairGen (T : Gen ι) (σ : ℝ) : Sym2 (Finset ι) → Gen ι :=
  Sym2.lift ⟨fun X Y => mergeGen T σ X Y, fun X Y => mergeGen_comm T σ X Y⟩

theorem mergeState_gen (𝒜 : Finset (Finset ι)) (T : Gen ι) (σ : ℝ) (p : Sym2 (Finset ι)) :
    (mergeState 𝒜 T σ p).2.1 = pairGen T σ p := by
  induction p using Sym2.ind with
  | _ X Y => rfl

theorem measurable_pairGen (p : Sym2 (Finset ι)) :
    Measurable fun y : Gen ι × ℝ => pairGen y.1 y.2 p := by
  simp_rw [← mergeState_gen ∅]
  exact (measurable_mergeState ∅ p).snd.fst

/-- The two matrices have the same entries within `C`. -/
def AgreeOn (C : Finset ι) (T T' : Gen ι) : Prop := ∀ i ∈ C, ∀ j ∈ C, T i j = T' i j

theorem AgreeOn.mono {C D : Finset ι} {T T' : Gen ι} (h : AgreeOn D T T') (hC : C ⊆ D) :
    AgreeOn C T T' := fun i hi j hj => h i (hC hi) j (hC hj)

theorem AgreeOn.symm {C : Finset ι} {T T' : Gen ι} (h : AgreeOn C T T') : AgreeOn C T' T :=
  fun i hi j hj => (h i hi j hj).symm

/-! ### Blocks within a set of tips -/

theorem mem_blocksIn {𝒜 : Finset (Finset ι)} {C Z : Finset ι} :
    Z ∈ blocksIn 𝒜 C ↔ Z ∈ 𝒜 ∧ Z ⊆ C := by simp [blocksIn]

theorem blocksIn_univ (𝒜 : Finset (Finset ι)) : blocksIn 𝒜 Finset.univ = 𝒜 := by
  ext Z; simp [mem_blocksIn]

theorem blocksIn_eq_of_subset {𝒜 𝒜' : Finset (Finset ι)} {C D : Finset ι} (hC : C ⊆ D)
    (h : blocksIn 𝒜 D = blocksIn 𝒜' D) : blocksIn 𝒜 C = blocksIn 𝒜' C := by
  ext Z
  have := congrArg (Z ∈ ·) h
  simp only [mem_blocksIn, eq_iff_iff] at this ⊢
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(this.1 ⟨h1, h2.trans hC⟩).1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(this.2 ⟨h1, h2.trans hC⟩).1, h2⟩

theorem isPair_of_blocksIn {𝒜 : Finset (Finset ι)} {C : Finset ι} {p : Sym2 (Finset ι)}
    (h : IsPair (blocksIn 𝒜 C) p) : IsPair 𝒜 p :=
  ⟨h.1, fun X hX => (mem_blocksIn.1 (h.2 X hX)).1⟩

theorem pairsOf_blocksIn_mono {𝒜 : Finset (Finset ι)} {C D : Finset ι} (hC : C ⊆ D) :
    pairsOf (blocksIn 𝒜 C) ⊆ pairsOf (blocksIn 𝒜 D) := fun p hp => by
  rw [mem_pairsOf] at hp ⊢
  exact ⟨hp.1, fun X hX => mem_blocksIn.2
    ⟨(mem_blocksIn.1 (hp.2 X hX)).1, (mem_blocksIn.1 (hp.2 X hX)).2.trans hC⟩⟩

/-- A merge of two blocks within `A` is a merge of the blocks within `A`. -/
theorem mergePair_blocksIn {𝒜 : Finset (Finset ι)} {A : Finset ι} {p : Sym2 (Finset ι)}
    (hp : p ∈ pairsOf (blocksIn 𝒜 A)) :
    mergePair (blocksIn 𝒜 A) p = blocksIn (mergePair 𝒜 p) A := by
  induction p using Sym2.ind with
  | _ X Y =>
    obtain ⟨-, hX, hY⟩ := isPair_mk.1 (mem_pairsOf.1 hp)
    rw [mem_blocksIn] at hX hY
    ext Z
    simp only [mergePair_mk, mem_mergeBlocks, mem_blocksIn]
    constructor
    · rintro (rfl | h)
      · exact ⟨Or.inl rfl, Finset.union_subset hX.2 hY.2⟩
      · tauto
    · tauto

/-- A merge of two nonempty blocks within `D` leaves the blocks within a set disjoint from `D`. -/
theorem blocksIn_mergePair_of_disjoint {𝒜 : Finset (Finset ι)} {C D : Finset ι}
    (h0 : ∅ ∉ 𝒜) (hCD : Disjoint C D) {p : Sym2 (Finset ι)} (hp : p ∈ pairsOf (blocksIn 𝒜 D)) :
    blocksIn (mergePair 𝒜 p) C = blocksIn 𝒜 C := by
  have key : ∀ Z, Z ∈ 𝒜 → Z ⊆ D → ¬ Z ⊆ C := fun Z hZ hD hC => by
    have : Z = ∅ := by
      have := Finset.subset_inter hC hD
      rwa [Finset.disjoint_iff_inter_eq_empty.1 hCD, Finset.subset_empty] at this
    exact h0 (this ▸ hZ)
  induction p using Sym2.ind with
  | _ X Y =>
    obtain ⟨-, hX, hY⟩ := isPair_mk.1 (mem_pairsOf.1 hp)
    rw [mem_blocksIn] at hX hY
    have h1 := key X hX.1 hX.2
    have h2 := key Y hY.1 hY.2
    ext Z
    simp only [mergePair_mk, mem_mergeBlocks, mem_blocksIn]
    constructor
    · rintro ⟨rfl | h, hZ⟩
      · exact absurd (Finset.subset_union_left.trans hZ) h1
      · exact ⟨h.1, hZ⟩
    · rintro ⟨h, hZ⟩
      exact ⟨Or.inr ⟨h, fun e => h1 (e ▸ hZ), fun e => h2 (e ▸ hZ)⟩, hZ⟩

theorem empty_notMem_mergePair {𝒜 : Finset (Finset ι)} (h0 : ∅ ∉ 𝒜) {p : Sym2 (Finset ι)}
    (hp : IsPair 𝒜 p) : ∅ ∉ mergePair 𝒜 p := by
  induction p using Sym2.ind with
  | _ X Y =>
    obtain ⟨-, hX, hY⟩ := isPair_mk.1 hp
    rw [mergePair_mk, mem_mergeBlocks]
    rintro (h | h)
    · exact h0 ((Finset.union_eq_empty.1 h.symm).1 ▸ hX)
    · exact h0 h.1

/-- A merge of two blocks within `D` writes only entries within `D`. -/
theorem pairGen_apply_of_notMem {𝒜 : Finset (Finset ι)} {D : Finset ι} {p : Sym2 (Finset ι)}
    (hp : p ∈ pairsOf (blocksIn 𝒜 D)) (T : Gen ι) (σ : ℝ) {i j : ι} (hij : ¬ (i ∈ D ∧ j ∈ D)) :
    pairGen T σ p i j = T i j := by
  induction p using Sym2.ind with
  | _ X Y =>
    obtain ⟨-, hX, hY⟩ := isPair_mk.1 (mem_pairsOf.1 hp)
    rw [mem_blocksIn] at hX hY
    show mergeGen T σ X Y i j = T i j
    unfold mergeGen
    rw [if_neg]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hij ⟨hX.2 h1, hY.2 h2⟩
    · exact hij ⟨hY.2 h1, hX.2 h2⟩

/-! ### The start of a pair -/

/-- The start from a later floor. -/
theorem pairStart_floor (T : Gen ι) {a c : ℝ} (b : ℝ) (hac : a ≤ c) (q : Sym2 (Finset ι)) :
    pairStart T (max c b) q = max (pairStart T (max a b) q) c := by
  rw [← pairStart_max, max_right_comm, max_eq_right hac]

theorem pairStart_congr_blocks {𝒜 : Finset (Finset ι)} {A : Finset ι} {T T' : Gen ι}
    (hT : AgreeOn A T T') (t : ℝ) {q : Sym2 (Finset ι)} (hq : q ∈ pairsOf (blocksIn 𝒜 A)) :
    pairStart T t q = pairStart T' t q := by
  induction q using Sym2.ind with
  | _ X Y =>
    obtain ⟨-, hX, hY⟩ := isPair_mk.1 (mem_pairsOf.1 hq)
    rw [mem_blocksIn] at hX hY
    rw [pairStart_mk, pairStart_mk, birth_congr t (hT.mono hX.2), birth_congr t (hT.mono hY.2)]

/-! ### One branch -/

theorem survUntil_congr (Λ : ℝ ≃o ℝ) (top : ℝ) {𝒜 : Finset (Finset ι)} {A : Finset ι}
    {T T' : Gen ι} (hT : AgreeOn A T T') (t : ℝ) :
    survUntil Λ top (blocksIn 𝒜 A) T t = survUntil Λ top (blocksIn 𝒜 A) T' t := by
  unfold survUntil
  rw [Finset.sum_congr rfl fun q hq => by rw [pairStart_congr_blocks hT t hq]]

theorem varStepDens_congr (Λ : ℝ ≃o ℝ) {𝒜 : Finset (Finset ι)} {A : Finset ι}
    {T T' : Gen ι} (hT : AgreeOn A T T') (t : ℝ) {p : Sym2 (Finset ι)}
    (hp : p ∈ pairsOf (blocksIn 𝒜 A)) (σ : ℝ) :
    varStepDens Λ (blocksIn 𝒜 A) T t p σ = varStepDens Λ (blocksIn 𝒜 A) T' t p σ := by
  rw [varStepDens_eq, varStepDens_eq, pairStart_congr_blocks hT t hp,
    Finset.sum_congr rfl fun q hq => by rw [pairStart_congr_blocks hT t hq]]

/-- With nothing starting below `x` nothing merges by `x`. -/
theorem survUntil_eq_one (Λ : ℝ ≃o ℝ) {x t : ℝ} (h : x ≤ t) (𝒜 : Finset (Finset ι)) (T : Gen ι) :
    survUntil Λ x 𝒜 T t = 1 := by
  unfold survUntil
  rw [Finset.sum_eq_zero fun q _ => max_eq_right
    (sub_nonpos.2 (Λ.monotone (h.trans (le_pairStart T t q))))]
  simp

theorem exp_sum_add {κ : Type*} (s : Finset κ) (f g : κ → ℝ) :
    Real.exp (-∑ q ∈ s, (f q + g q))
      = Real.exp (-∑ q ∈ s, f q) * Real.exp (-∑ q ∈ s, g q) := by
  rw [Finset.sum_add_distrib, neg_add, Real.exp_add]

/-- The time with both blocks present splits at `c`. -/
theorem max_sub_split {C S P W : ℝ} (hCS : C ≤ S) :
    max (min S P - W) 0 = max (min C P - W) 0 + max (min S P - max W C) 0 := by
  rcases le_total S P with h1 | h1 <;> rcases le_total C P with h2 | h2 <;>
    rcases le_total W C with h3 | h3 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2, h3] <;>
    rcases le_total 0 (S - W) with h4 | h4 <;> rcases le_total 0 (C - W) with h5 | h5 <;>
    rcases le_total 0 (P - W) with h6 | h6 <;> rcases le_total 0 (S - C) with h7 | h7 <;>
    rcases le_total 0 (P - C) with h8 | h8 <;>
    simp only [max_eq_left, max_eq_right, h4, h5, h6, h7, h8] <;> linarith

theorem survUntil_mul (Λ : ℝ ≃o ℝ) (top b : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) {a c σ : ℝ}
    (hac : a ≤ c) (hcσ : c ≤ σ) :
    survUntil Λ (min σ top) 𝒜 T (max a b)
      = survUntil Λ (min c top) 𝒜 T (max a b) * survUntil Λ (min σ top) 𝒜 T (max c b) := by
  unfold survUntil
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← exp_sum_add]
  congr 3
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pairStart_floor T b hac, Λ.monotone.map_min, Λ.monotone.map_min, Λ.monotone.map_max]
  exact max_sub_split (Λ.monotone hcσ)

theorem survUntil_mul_varStepDens (Λ : ℝ ≃o ℝ) {top : ℝ} (b : ℝ) (𝒜 : Finset (Finset ι))
    (T : Gen ι) {a c σ : ℝ} (hac : a ≤ c) (hcσ : c < σ) (hσ : σ ≤ top) (p : Sym2 (Finset ι)) :
    varStepDens Λ 𝒜 T (max a b) p σ
      = survUntil Λ (min c top) 𝒜 T (max a b) * varStepDens Λ 𝒜 T (max c b) p σ := by
  rw [varStepDens_eq, varStepDens_eq, pairStart_floor T b hac]
  by_cases h : pairStart T (max a b) p < σ
  · rw [if_pos h, if_pos (max_lt h hcσ)]
    unfold survUntil
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← exp_sum_add]
    congr 4
    refine Finset.sum_congr rfl fun q _ => ?_
    have := max_sub_split (P := Λ top) (W := Λ (pairStart T (max a b) q)) (Λ.monotone hcσ.le)
    rw [min_eq_left (Λ.monotone hσ)] at this
    rw [pairStart_floor T b hac, Λ.monotone.map_min, Λ.monotone.map_max, this]
  · rw [if_neg h, if_neg fun h' => h ((le_max_left _ _).trans_lt h'), mul_zero]

theorem varStepDens_ne_zero {Λ : ℝ ≃o ℝ} {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ : ℝ}
    {p : Sym2 (Finset ι)} {σ : ℝ} (h : varStepDens Λ 𝒜 T t₀ p σ ≠ 0) : pairStart T t₀ p < σ := by
  by_contra h'
  exact h (by rw [varStepDens_eq, if_neg h'])

theorem pairStart_mono (T : Gen ι) {t t' : ℝ} (h : t ≤ t') (q : Sym2 (Finset ι)) :
    pairStart T t q ≤ pairStart T t' q := by
  rw [← max_eq_right h, pairStart_max]; exact le_max_left _ _

theorem measurable_survUntil_joint (Λ : ℝ ≃o ℝ) (top b : ℝ) (𝒜 : Finset (Finset ι)) :
    Measurable fun y : Gen ι × ℝ × ℝ => survUntil Λ (min y.2.2 top) 𝒜 y.1 (max y.2.1 b) := by
  unfold survUntil
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.neg ?_))
  refine Finset.measurable_sum _ fun q _ => ?_
  exact (((measurable_orderIso Λ).comp (measurable_snd.snd.min measurable_const)).sub
    ((measurable_orderIso Λ).comp ((measurable_pairStart q).comp
      (measurable_fst.prodMk (measurable_snd.fst.max measurable_const))))).max measurable_const

theorem measurable_varStepDens_floor (Λ : ℝ ≃o ℝ) (b : ℝ) (𝒜 : Finset (Finset ι))
    (p : Sym2 (Finset ι)) :
    Measurable fun y : Gen ι × ℝ × ℝ => varStepDens Λ 𝒜 y.1 (max y.2.1 b) p y.2.2 :=
  (measurable_varStepDens Λ 𝒜 p).comp
    (measurable_fst.prodMk ((measurable_snd.fst.max measurable_const).prodMk measurable_snd.snd))

/-! ### The branches of a subtree -/

namespace SpeciesTree

theorem measurable_surv : ∀ (t : SpeciesTree ι) (top : ℝ) (𝒜 : Finset (Finset ι)),
    Measurable fun y : Gen ι × ℝ × ℝ => t.surv top 𝒜 y.1 y.2.1 y.2.2
  | leaf _ _ Λ, _, _ => measurable_survUntil_joint Λ _ _ _
  | node h Λ l r, _, 𝒜 =>
    ((measurable_surv l h 𝒜).mul (measurable_surv r h 𝒜)).mul
      (measurable_survUntil_joint Λ _ h _)

open Classical in
theorem measurable_stepUntil : ∀ (t : SpeciesTree ι) (top : ℝ) (𝒜 : Finset (Finset ι))
    (p : Sym2 (Finset ι)), Measurable fun y : Gen ι × ℝ × ℝ => t.stepUntil top 𝒜 y.1 y.2.1 p y.2.2
  | leaf _ _ Λ, _, _, p =>
    Measurable.ite ((MeasurableSet.const _).inter
      (measurableSet_le measurable_snd.snd measurable_const))
      (measurable_varStepDens_floor Λ _ _ p) measurable_const
  | node h Λ l r, _, 𝒜, p =>
    (((measurable_stepUntil l h 𝒜 p).mul (measurable_surv r h 𝒜)).add
      ((measurable_surv l h 𝒜).mul (measurable_stepUntil r h 𝒜 p))).add
      (((measurable_surv l h 𝒜).mul (measurable_surv r h 𝒜)).mul
        (Measurable.ite ((MeasurableSet.const _).inter
          (measurableSet_le measurable_snd.snd measurable_const))
          (measurable_varStepDens_floor Λ _ _ p) measurable_const))

theorem stepUntil_ne_zero : ∀ (t : SpeciesTree ι) {top : ℝ} {𝒜 : Finset (Finset ι)} {T : Gen ι}
    {a : ℝ} {p : Sym2 (Finset ι)} {σ : ℝ}, t.stepUntil top 𝒜 T a p σ ≠ 0 →
    p ∈ pairsOf (blocksIn 𝒜 t.tips) ∧ pairStart T a p < σ
  | leaf A b Λ, top, 𝒜, T, a, p, σ, h => by
    simp only [stepUntil] at h
    split_ifs at h with h1
    · exact ⟨h1.1, (pairStart_mono T (le_max_left a b) p).trans_lt (varStepDens_ne_zero h)⟩
    · exact absurd rfl h
  | node h₀ Λ l r, top, 𝒜, T, a, p, σ, h => by
    simp only [stepUntil] at h
    by_cases h1 : l.stepUntil h₀ 𝒜 T a p σ = 0
    · by_cases h2 : r.stepUntil h₀ 𝒜 T a p σ = 0
      · rw [h1, h2, zero_mul, mul_zero, zero_add, zero_add] at h
        have h3 := right_ne_zero_of_mul h
        split_ifs at h3 with h4
        · exact ⟨h4.1, (pairStart_mono T (le_max_left a h₀) p).trans_lt (varStepDens_ne_zero h3)⟩
        · exact absurd rfl h3
      · obtain ⟨h3, h4⟩ := stepUntil_ne_zero r h2
        exact ⟨pairsOf_blocksIn_mono Finset.subset_union_right h3, h4⟩
    · obtain ⟨h3, h4⟩ := stepUntil_ne_zero l h1
      exact ⟨pairsOf_blocksIn_mono Finset.subset_union_left h3, h4⟩

theorem lt_of_stepUntil_ne_zero (t : SpeciesTree ι) {top : ℝ} {𝒜 : Finset (Finset ι)} {T : Gen ι}
    {a : ℝ} {p : Sym2 (Finset ι)} {σ : ℝ} (h : t.stepUntil top 𝒜 T a p σ ≠ 0) : a < σ :=
  (le_pairStart T a p).trans_lt (t.stepUntil_ne_zero h).2

/-- No merge in the branches of `t` is at a height above the top. -/
theorem stepUntil_eq_zero_of_top_lt : ∀ (t : SpeciesTree ι), t.WellFormed → ∀ {top : ℝ},
    t.bottom ≤ top → ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (a : ℝ) (p : Sym2 (Finset ι)) {σ : ℝ},
    top < σ → t.stepUntil top 𝒜 T a p σ = 0
  | leaf A b Λ, _, top, _, 𝒜, T, a, p, σ, hσ => by
    simp only [stepUntil]
    exact if_neg fun h => not_lt.2 h.2 hσ
  | node h Λ l r, hw, top, hb, 𝒜, T, a, p, σ, hσ => by
    simp only [stepUntil]
    have hh : h < σ := lt_of_le_of_lt hb hσ
    rw [stepUntil_eq_zero_of_top_lt l hw.2.2.2.1 hw.1.le 𝒜 T a p hh,
      stepUntil_eq_zero_of_top_lt r hw.2.2.2.2 hw.2.1.le 𝒜 T a p hh,
      if_neg fun h => not_lt.2 h.2 hσ]
    simp

/-- From a floor at or above the top nothing merges. -/
theorem surv_of_top_le : ∀ (t : SpeciesTree ι), t.WellFormed → ∀ {top : ℝ},
    t.bottom ≤ top → ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) {a : ℝ} (σ : ℝ),
    top ≤ a → t.surv top 𝒜 T a σ = 1
  | leaf A b Λ, _, top, _, 𝒜, T, a, σ, ha =>
    survUntil_eq_one Λ (((min_le_right _ _).trans ha).trans (le_max_left _ _)) _ _
  | node h Λ l r, hw, top, hb, 𝒜, T, a, σ, ha => by
    have hh : h ≤ a := le_trans hb ha
    simp only [surv]
    rw [surv_of_top_le l hw.2.2.2.1 hw.1.le 𝒜 T σ hh,
      surv_of_top_le r hw.2.2.2.2 hw.2.1.le 𝒜 T σ hh,
      survUntil_eq_one Λ (((min_le_right _ _).trans ha).trans (le_max_left _ _)), one_mul, one_mul]

/-- With no pair of blocks nothing merges. -/
theorem surv_of_no_pair : ∀ (t : SpeciesTree ι) (top : ℝ) {𝒜 : Finset (Finset ι)} {T : Gen ι}
    {a σ : ℝ}, pairsOf (blocksIn 𝒜 t.tips) = ∅ → t.surv top 𝒜 T a σ = 1
  | leaf A b Λ, top, 𝒜, T, a, σ, h => by
    have h' : pairsOf (blocksIn 𝒜 A) = ∅ := h
    simp [surv, survUntil, h']
  | node h₀ Λ l r, top, 𝒜, T, a, σ, h => by
    have h' : pairsOf (blocksIn 𝒜 (l.tips ∪ r.tips)) = ∅ := h
    have hl := Finset.subset_empty.1 (h' ▸ pairsOf_blocksIn_mono (𝒜 := 𝒜)
      (Finset.subset_union_left (s₁ := l.tips) (s₂ := r.tips)))
    have hr := Finset.subset_empty.1 (h' ▸ pairsOf_blocksIn_mono (𝒜 := 𝒜)
      (Finset.subset_union_right (s₁ := l.tips) (s₂ := r.tips)))
    simp only [surv, surv_of_no_pair l h₀ hl, surv_of_no_pair r h₀ hr]
    simp [survUntil, h']

/-- The survival is constant above the top. -/
theorem surv_eq_top : ∀ (t : SpeciesTree ι), t.WellFormed → ∀ {top : ℝ},
    t.bottom ≤ top → ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (a : ℝ) {σ : ℝ},
    top ≤ σ → t.surv top 𝒜 T a σ = t.surv top 𝒜 T a top
  | leaf A b Λ, _, top, _, 𝒜, T, a, σ, hσ => by
    simp only [surv]; rw [min_eq_right hσ, min_self]
  | node h Λ l r, hw, top, hb, 𝒜, T, a, σ, hσ => by
    have hb' : h ≤ top := hb
    simp only [surv]
    rw [min_eq_right hσ, min_self,
      surv_eq_top l hw.2.2.2.1 hw.1.le 𝒜 T a (hb'.trans hσ),
      surv_eq_top r hw.2.2.2.2 hw.2.1.le 𝒜 T a (hb'.trans hσ),
      surv_eq_top l hw.2.2.2.1 hw.1.le 𝒜 T a hb', surv_eq_top r hw.2.2.2.2 hw.2.1.le 𝒜 T a hb']

theorem surv_congr : ∀ (t : SpeciesTree ι) (top : ℝ) {𝒜 𝒜' : Finset (Finset ι)} {T T' : Gen ι},
    blocksIn 𝒜 t.tips = blocksIn 𝒜' t.tips → AgreeOn t.tips T T' → ∀ a σ : ℝ,
    t.surv top 𝒜 T a σ = t.surv top 𝒜' T' a σ
  | leaf A b Λ, top, 𝒜, 𝒜', T, T', h𝒜, hT, a, σ => by
    have h𝒜' : blocksIn 𝒜 A = blocksIn 𝒜' A := h𝒜
    have hT' : AgreeOn A T T' := hT
    simp only [surv]; rw [survUntil_congr Λ _ hT', h𝒜']
  | node h Λ l r, top, 𝒜, 𝒜', T, T', h𝒜, hT, a, σ => by
    have h𝒜' : blocksIn 𝒜 (l.tips ∪ r.tips) = blocksIn 𝒜' (l.tips ∪ r.tips) := h𝒜
    have hT' : AgreeOn (l.tips ∪ r.tips) T T' := hT
    simp only [surv]
    rw [survUntil_congr Λ _ hT', h𝒜',
      surv_congr l h (blocksIn_eq_of_subset Finset.subset_union_left h𝒜)
        (hT.mono Finset.subset_union_left),
      surv_congr r h (blocksIn_eq_of_subset Finset.subset_union_right h𝒜)
        (hT.mono Finset.subset_union_right)]

theorem stepUntil_congr : ∀ (t : SpeciesTree ι) (top : ℝ) {𝒜 𝒜' : Finset (Finset ι)}
    {T T' : Gen ι}, blocksIn 𝒜 t.tips = blocksIn 𝒜' t.tips → AgreeOn t.tips T T' →
    ∀ (a : ℝ) (p : Sym2 (Finset ι)) (σ : ℝ),
    t.stepUntil top 𝒜 T a p σ = t.stepUntil top 𝒜' T' a p σ
  | leaf A b Λ, top, 𝒜, 𝒜', T, T', h𝒜, hT, a, p, σ => by
    have h𝒜' : blocksIn 𝒜 A = blocksIn 𝒜' A := h𝒜
    have hT' : AgreeOn A T T' := hT
    simp only [stepUntil]
    by_cases hp : p ∈ pairsOf (blocksIn 𝒜 A) ∧ σ ≤ top
    · rw [if_pos hp, if_pos (h𝒜' ▸ hp), varStepDens_congr Λ hT' _ hp.1, h𝒜']
    · rw [if_neg hp, if_neg (h𝒜' ▸ hp)]
  | node h Λ l r, top, 𝒜, 𝒜', T, T', h𝒜, hT, a, p, σ => by
    have h𝒜' : blocksIn 𝒜 (l.tips ∪ r.tips) = blocksIn 𝒜' (l.tips ∪ r.tips) := h𝒜
    have hT' : AgreeOn (l.tips ∪ r.tips) T T' := hT
    have hl := blocksIn_eq_of_subset (Finset.subset_union_left (s₁ := l.tips) (s₂ := r.tips)) h𝒜
    have hr := blocksIn_eq_of_subset (Finset.subset_union_right (s₁ := l.tips) (s₂ := r.tips)) h𝒜
    have hTl : AgreeOn l.tips T T' := hT.mono Finset.subset_union_left
    have hTr : AgreeOn r.tips T T' := hT.mono Finset.subset_union_right
    simp only [stepUntil]
    rw [surv_congr l h hl hTl, surv_congr r h hr hTr, stepUntil_congr l h hl hTl,
      stepUntil_congr r h hr hTr]
    congr 2
    by_cases hp : p ∈ pairsOf (blocksIn 𝒜 (l.tips ∪ r.tips)) ∧ σ ≤ top
    · rw [if_pos hp, if_pos (h𝒜' ▸ hp), varStepDens_congr Λ hT' _ hp.1, h𝒜']
    · rw [if_neg hp, if_neg (h𝒜' ▸ hp)]

/-- **No merge from `a` to `σ` is no merge from `a` to `c` and none from `c` to `σ`.** -/
theorem surv_mul : ∀ (t : SpeciesTree ι) (top : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    {a c σ : ℝ}, a ≤ c → c ≤ σ →
    t.surv top 𝒜 T a σ = t.surv top 𝒜 T a c * t.surv top 𝒜 T c σ
  | leaf A b Λ, top, 𝒜, T, a, c, σ, hac, hcσ => survUntil_mul Λ top b _ T hac hcσ
  | node h Λ l r, top, 𝒜, T, a, c, σ, hac, hcσ => by
    simp only [surv]
    rw [surv_mul l h 𝒜 T hac hcσ, surv_mul r h 𝒜 T hac hcσ, survUntil_mul Λ top h _ T hac hcσ]
    ring

/-- **A next merge at `σ > c` is no merge from `a` to `c`, then a next merge at `σ` from `c`.** -/
theorem surv_mul_stepUntil : ∀ (t : SpeciesTree ι), t.WellFormed → ∀ (top : ℝ)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) {a c σ : ℝ} (p : Sym2 (Finset ι)), a ≤ c → c < σ →
    t.stepUntil top 𝒜 T a p σ = t.surv top 𝒜 T a c * t.stepUntil top 𝒜 T c p σ
  | leaf A b Λ, _, top, 𝒜, T, a, c, σ, p, hac, hcσ => by
    simp only [surv, stepUntil]
    split_ifs with hp
    · exact survUntil_mul_varStepDens Λ b _ T hac hcσ hp.2 p
    · rw [mul_zero]
  | node h Λ l r, hw, top, 𝒜, T, a, c, σ, p, hac, hcσ => by
    simp only [surv, stepUntil]
    have hbr : (if p ∈ pairsOf (blocksIn 𝒜 (l.tips ∪ r.tips)) ∧ σ ≤ top then
          varStepDens Λ (blocksIn 𝒜 (l.tips ∪ r.tips)) T (max a h) p σ else 0)
        = survUntil Λ (min c top) (blocksIn 𝒜 (l.tips ∪ r.tips)) T (max a h) *
          (if p ∈ pairsOf (blocksIn 𝒜 (l.tips ∪ r.tips)) ∧ σ ≤ top then
            varStepDens Λ (blocksIn 𝒜 (l.tips ∪ r.tips)) T (max c h) p σ else 0) := by
      split_ifs with hp
      · exact survUntil_mul_varStepDens Λ h _ T hac hcσ hp.2 p
      · rw [mul_zero]
    rw [hbr, surv_mul l h 𝒜 T hac hcσ.le, surv_mul r h 𝒜 T hac hcσ.le,
      surv_mul_stepUntil l hw.2.2.2.1 h 𝒜 T p hac hcσ,
      surv_mul_stepUntil r hw.2.2.2.2 h 𝒜 T p hac hcσ]
    rcases le_or_gt σ h with hσ | hσ
    · rw [survUntil_eq_one Λ (((min_le_left _ _).trans (hcσ.le.trans hσ)).trans (le_max_right a h))]
      ring
    · rw [stepUntil_eq_zero_of_top_lt l hw.2.2.2.1 hw.1.le 𝒜 T c p hσ,
        stepUntil_eq_zero_of_top_lt r hw.2.2.2.2 hw.2.1.le 𝒜 T c p hσ]
      ring

end SpeciesTree

/-! ### The whole species tree -/

open Classical in
/-- The step density of the multispecies coalescent is measurable in the matrix, the time and the
height. -/
theorem measurable_mscStep (t : SpeciesTree ι) (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)) :
    Measurable fun y : Gen ι × ℝ × ℝ => mscStep t 𝒜 y.1 y.2.1 p y.2.2 := by
  cases t with
  | leaf A b Λ =>
    exact Measurable.ite (MeasurableSet.const _) (measurable_varStepDens_floor Λ _ _ p)
      measurable_const
  | node h Λ l r =>
    exact (((l.measurable_stepUntil h 𝒜 p).mul (r.measurable_surv h 𝒜)).add
      ((l.measurable_surv h 𝒜).mul (r.measurable_stepUntil h 𝒜 p))).add
      (((l.measurable_surv h 𝒜).mul (r.measurable_surv h 𝒜)).mul
        (Measurable.ite (MeasurableSet.const _)
          (measurable_varStepDens_floor Λ _ _ p) measurable_const))

/-- It is zero unless `p` is a pair of blocks and `σ` is after the start of `p`. -/
theorem mscStep_ne_zero (t : SpeciesTree ι) {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ : ℝ}
    {p : Sym2 (Finset ι)} {σ : ℝ} (h : mscStep t 𝒜 T t₀ p σ ≠ 0) :
    IsPair 𝒜 p ∧ pairStart T t₀ p < σ := by
  cases t with
  | leaf A b Λ =>
    simp only [mscStep] at h
    split_ifs at h with h1
    · exact ⟨isPair_of_blocksIn (mem_pairsOf.1 h1),
        (pairStart_mono T (le_max_left _ b) p).trans_lt (varStepDens_ne_zero h)⟩
    · exact absurd rfl h
  | node h₀ Λ l r =>
    simp only [mscStep] at h
    by_cases h1 : l.stepUntil h₀ 𝒜 T t₀ p σ = 0
    · by_cases h2 : r.stepUntil h₀ 𝒜 T t₀ p σ = 0
      · rw [h1, h2, zero_mul, mul_zero, zero_add, zero_add] at h
        have h3 := right_ne_zero_of_mul h
        split_ifs at h3 with h4
        · exact ⟨isPair_of_blocksIn (mem_pairsOf.1 h4),
            (pairStart_mono T (le_max_left _ h₀) p).trans_lt (varStepDens_ne_zero h3)⟩
        · exact absurd rfl h3
      · obtain ⟨h3, h4⟩ := r.stepUntil_ne_zero h2
        exact ⟨isPair_of_blocksIn (mem_pairsOf.1 h3), h4⟩
    · obtain ⟨h3, h4⟩ := l.stepUntil_ne_zero h1
      exact ⟨isPair_of_blocksIn (mem_pairsOf.1 h3), h4⟩

end PhyloLean
