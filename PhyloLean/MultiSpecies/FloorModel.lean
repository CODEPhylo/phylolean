import PhyloLean.MultiSpecies.StepDensity

/-!
# The multispecies coalescent from any state

`below t` and `above t top` of `MultiSpecies/Model.lean` start from the single gene tips and from
the bottom of each branch. Here is the same model from any set of blocks `𝒜` and any floor `a`: in
each branch the coalescent runs on the blocks within the tips of the branch, from the later of the
floor and the bottom of the branch. It is a kernel in the matrix and the floor.

| Object | Meaning |
|---|---|
| `branchF Λ top`, `rootF Λ k` | the stopped and the full coalescent, as kernels in the blocks, the matrix and the time |
| `midBlocks 𝒜 C D` | the blocks of `𝒜` within `C ∪ D` that are within neither `C` nor `D` |
| `fromFloor t top 𝒜` | the blocks and the matrix at height `top` above `t`, from the blocks `𝒜`, as a kernel in the matrix and the floor |
| `OffMap C φ` | `φ` keeps the entries within `C`, and changes the others without regard to those within `C` |

| Theorem | Statement |
|---|---|
| `lintegral_fromFloor_node` | the left daughter, then the right one, then the branch above |
| `fromFloor_congr` | the model reads only the blocks within the tips of the subtree |
| `ae_fromFloor` | **it writes only the entries within the tips of the subtree** |
| `lintegral_fromFloor_offMap` | **it commutes with a change of the entries outside them** |
| `lintegral_branch_step` | one step of the coalescent on a branch |
| `lintegral_above_eq_fromFloor` | from the single tips and a low floor it is `above t top` |
-/

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The state: the blocks and the matrix. -/
abbrev BState (ι : Type*) := Finset (Finset ι) × Gen ι

/-! ### One branch, as a kernel in the state and the time -/

/-- The argument with the clocks of `k` coalescences beside it. -/
noncomputable def besideClocks (α : Type*) [MeasurableSpace α] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (k : ℕ) : Kernel α (α × (Fin k → Sym2 (Finset ι) → ℝ)) :=
  Kernel.deterministic id measurable_id ×ₖ Kernel.const _ (clocksK ι k)

instance {α : Type*} [MeasurableSpace α] (k : ℕ) : IsMarkovKernel (besideClocks α ι k) := by
  unfold besideClocks; infer_instance

theorem besideClocks_map_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (k : ℕ)
    {g : α × (Fin k → Sym2 (Finset ι) → ℝ) → β} (hg : Measurable g) (x : α) :
    (besideClocks α ι k).map g x = (clocksK ι k).map fun E => g (x, E) := by
  have hg' : Measurable fun E => g (x, E) := hg.comp (measurable_const.prodMk measurable_id)
  ext s hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    Kernel.lintegral_map _ hg _ (measurable_one.indicator hs),
    lintegral_map (measurable_one.indicator hs) hg', besideClocks,
    Kernel.lintegral_deterministic_prod (g := fun y => s.indicator 1 (g y)) _ _ _
      ((measurable_one.indicator hs).comp hg),
    Kernel.const_apply]
  rfl

theorem measurable_runUntil_all (Λ : ℝ ≃o ℝ) (top : ℝ) (k : ℕ) :
    Measurable fun x : (BState ι × ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) =>
      runUntil Λ top k x.1.1.1 x.1.1.2 x.1.2 x.2 :=
  measurable_comp_discrete
    (g := fun 𝒜 (x : (BState ι × ℝ) × (Fin k → Sym2 (Finset ι) → ℝ)) =>
      runUntil Λ top k 𝒜 x.1.1.2 x.1.2 x.2)
    (fun 𝒜 => (measurable_runUntil Λ top k 𝒜).comp
      (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    measurable_fst.fst.fst

theorem measurable_run_all (Λ : ℝ ≃o ℝ) (k : ℕ) :
    Measurable fun x : (BState ι × ℝ) × (Fin k → Sym2 (Finset ι) → ℝ) =>
      run Λ k x.1.1.1 x.1.1.2 x.1.2 x.2 :=
  measurable_comp_discrete
    (g := fun 𝒜 (x : (BState ι × ℝ) × (Fin k → Sym2 (Finset ι) → ℝ)) =>
      run Λ k 𝒜 x.1.1.2 x.1.2 x.2)
    (fun 𝒜 => (measurable_run Λ k 𝒜).comp
      (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    measurable_fst.fst.fst

/-- The coalescent on a branch stopped at `top`, as a kernel in the blocks, the matrix and the
time. -/
noncomputable def branchF (Λ : ℝ ≃o ℝ) (top : ℝ) : Kernel (BState ι × ℝ) (BState ι) :=
  (besideClocks _ ι (branchSteps ι)).map fun x => runUntil Λ top _ x.1.1.1 x.1.1.2 x.1.2 x.2

instance (Λ : ℝ ≃o ℝ) (top : ℝ) : IsMarkovKernel (branchF (ι := ι) Λ top) :=
  Kernel.IsMarkovKernel.map _ (measurable_runUntil_all Λ top _)

theorem branchF_apply (Λ : ℝ ≃o ℝ) (top : ℝ) (x : BState ι × ℝ) :
    branchF Λ top x = coalUntil Λ top (branchSteps ι) x.1.1 x.1.2 x.2 :=
  besideClocks_map_apply _ (measurable_runUntil_all Λ top _) x

/-- The full coalescent, as a kernel in the blocks, the matrix and the time. -/
noncomputable def rootF (Λ : ℝ ≃o ℝ) (k : ℕ) : Kernel (BState ι × ℝ) (Gen ι) :=
  (besideClocks _ ι k).map fun x => run Λ k x.1.1.1 x.1.1.2 x.1.2 x.2

instance (Λ : ℝ ≃o ℝ) (k : ℕ) : IsMarkovKernel (rootF (ι := ι) Λ k) :=
  Kernel.IsMarkovKernel.map _ (measurable_run_all Λ k)

theorem rootF_apply (Λ : ℝ ≃o ℝ) (k : ℕ) (x : BState ι × ℝ) :
    rootF Λ k x = coal Λ k x.1.1 x.1.2 x.2 :=
  besideClocks_map_apply _ (measurable_run_all Λ k) x

/-! ### The model -/

/-- The blocks of `𝒜` within `C ∪ D` that are within neither `C` nor `D`. -/
def midBlocks (𝒜 : Finset (Finset ι)) (C D : Finset ι) : Finset (Finset ι) :=
  (blocksIn 𝒜 (C ∪ D)).filter fun Z => ¬ Z ⊆ C ∧ ¬ Z ⊆ D

theorem measurable_blocks {α : Type*} [MeasurableSpace α] {f g : α → Finset (Finset ι)}
    (hf : Measurable f) (hg : Measurable g) (ℳ : Finset (Finset ι)) :
    Measurable fun x => f x ∪ g x ∪ ℳ :=
  (Measurable.of_discrete
    (f := fun y : Finset (Finset ι) × Finset (Finset ι) => y.1 ∪ y.2 ∪ ℳ)).comp (hf.prodMk hg)

/-- The state from which the branch above a speciation at `h` starts, when the daughters return the
blocks `z.1` and the state `z.2`. -/
def joinState (h : ℝ) (ℳ : Finset (Finset ι)) (a : ℝ) (z : Finset (Finset ι) × BState ι) :
    BState ι × ℝ := ((z.1 ∪ z.2.1 ∪ ℳ, z.2.2), max a h)

theorem measurable_joinState (h : ℝ) (ℳ : Finset (Finset ι)) :
    Measurable fun y : ℝ × (Finset (Finset ι) × BState ι) => joinState h ℳ y.1 y.2 :=
  ((measurable_blocks measurable_snd.fst measurable_snd.snd.fst ℳ).prodMk
    measurable_snd.snd.snd).prodMk (measurable_fst.max measurable_const)

/-- The blocks and the matrix at height `top` above `t`, from the blocks `𝒜`, as a kernel in the
matrix and the floor `a`: each branch runs on the blocks within its tips, from the later of the
floor and its bottom. -/
noncomputable def fromFloor : SpeciesTree ι → ℝ → Finset (Finset ι) → Kernel (Gen ι × ℝ) (BState ι)
  | .leaf A b Λ, top, 𝒜 =>
    (branchF Λ top).comap (fun y => ((blocksIn 𝒜 A, y.1), max y.2 b))
      ((measurable_const.prodMk measurable_fst).prodMk (measurable_snd.max measurable_const))
  | .node h Λ l r, top, 𝒜 =>
    (fromFloor l h 𝒜 ⊗ₖ
      ((fromFloor r h 𝒜).comap (fun x : (Gen ι × ℝ) × BState ι => (x.2.2, x.1.2))
          (measurable_snd.snd.prodMk measurable_fst.snd) ⊗ₖ
        (branchF Λ top).comap
          (fun x : ((Gen ι × ℝ) × BState ι) × BState ι =>
            joinState h (midBlocks 𝒜 l.tips r.tips) x.1.1.2 (x.1.2.1, x.2))
          ((measurable_joinState h _).comp (measurable_fst.fst.snd.prodMk
            (measurable_fst.snd.fst.prodMk measurable_snd))))).map fun z => z.2.2

instance isMarkovKernel_fromFloor : ∀ (t : SpeciesTree ι) (top : ℝ) (𝒜 : Finset (Finset ι)),
    IsMarkovKernel (fromFloor t top 𝒜)
  | .leaf _ _ _, _, _ => by unfold fromFloor; infer_instance
  | .node h _ l r, _, 𝒜 => by
    have := isMarkovKernel_fromFloor l h 𝒜
    have := isMarkovKernel_fromFloor r h 𝒜
    unfold fromFloor
    exact Kernel.IsMarkovKernel.map _ measurable_snd.snd

/-- The two daughters of a speciation at `h`, the left one first, from the matrix `T` and the floor
`a`, integrated against a function of the blocks of the left one and the state the right one
leaves. -/
noncomputable def daughters (l r : SpeciesTree ι) (h : ℝ) (𝒜 : Finset (Finset ι))
    (G : Finset (Finset ι) × BState ι → ℝ≥0∞) (T : Gen ι) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ S, ∫⁻ S', G (S.1, S') ∂fromFloor r h 𝒜 (S.2, a) ∂fromFloor l h 𝒜 (T, a)

theorem measurable_lintegral_fromFloor (t : SpeciesTree ι) (top : ℝ) (𝒜 : Finset (Finset ι))
    {α : Type*} [MeasurableSpace α] {G : α × BState ι → ℝ≥0∞} (hG : Measurable G)
    {u : α → Gen ι × ℝ} (hu : Measurable u) :
    Measurable fun x => ∫⁻ S, G (x, S) ∂fromFloor t top 𝒜 (u x) :=
  hG.lintegral_kernel_prod_right' (κ := (fromFloor t top 𝒜).comap u hu)

theorem lintegral_fromFloor_leaf (A : Finset ι) (b : ℝ) (Λ : ℝ ≃o ℝ) (top : ℝ)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) (a : ℝ) (F : BState ι → ℝ≥0∞) :
    ∫⁻ S, F S ∂fromFloor (.leaf A b Λ) top 𝒜 (T, a)
      = ∫⁻ S, F S ∂branchF Λ top ((blocksIn 𝒜 A, T), max a b) := rfl

/-- **The left daughter, then the right one, then the branch above.** -/
theorem lintegral_fromFloor_node (h : ℝ) (Λ : ℝ ≃o ℝ) (l r : SpeciesTree ι) (top : ℝ)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) (a : ℝ) {F : BState ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ S, F S ∂fromFloor (.node h Λ l r) top 𝒜 (T, a)
      = daughters l r h 𝒜 (fun z => ∫⁻ S, F S ∂branchF Λ top
          (joinState h (midBlocks 𝒜 l.tips r.tips) a z)) T a := by
  rw [fromFloor, Kernel.lintegral_map _ measurable_snd.snd _ hF,
    Kernel.lintegral_compProd (f := fun z : BState ι × BState ι × BState ι => F z.2.2) _ _ _
      (hF.comp measurable_snd.snd)]
  refine lintegral_congr fun S => ?_
  exact Kernel.lintegral_compProd (f := fun z : BState ι × BState ι => F z.2) _ _ _
    (hF.comp measurable_snd)

/-! ### The model reads only the blocks within the tips -/

theorem midBlocks_congr {𝒜 𝒜' : Finset (Finset ι)} {C D : Finset ι}
    (h : blocksIn 𝒜 (C ∪ D) = blocksIn 𝒜' (C ∪ D)) : midBlocks 𝒜 C D = midBlocks 𝒜' C D := by
  unfold midBlocks; rw [h]

theorem fromFloor_congr : ∀ (t : SpeciesTree ι) (top : ℝ) {𝒜 𝒜' : Finset (Finset ι)},
    blocksIn 𝒜 t.tips = blocksIn 𝒜' t.tips → fromFloor t top 𝒜 = fromFloor t top 𝒜'
  | .leaf A b Λ, top, 𝒜, 𝒜', h => by
    have h' : blocksIn 𝒜 A = blocksIn 𝒜' A := h
    unfold fromFloor
    simp only [h']
  | .node h Λ l r, top, 𝒜, 𝒜', h𝒜 => by
    have h' : blocksIn 𝒜 (l.tips ∪ r.tips) = blocksIn 𝒜' (l.tips ∪ r.tips) := h𝒜
    unfold fromFloor
    simp only [fromFloor_congr l h (blocksIn_eq_of_subset Finset.subset_union_left h'),
      fromFloor_congr r h (blocksIn_eq_of_subset Finset.subset_union_right h'), midBlocks_congr h']

/-! ### One branch writes only within its tips -/

theorem firstAlarm_congr_ok {K : Type*} {ok : K → Prop} {τ τ' : K → ℝ}
    (h : ∀ k, ok k → τ k = τ' k) (l : List K) (k₀ : K) :
    firstAlarm ok τ l k₀ = firstAlarm ok τ' l k₀ := by
  classical
  induction l with
  | nil => rfl
  | cons C l ih =>
    rw [firstAlarm_cons, firstAlarm_cons, ih]
    by_cases hC : ok C
    · rw [h C hC]
    · rw [if_neg fun h' => hC h'.1, if_neg fun h' => hC h'.1]

theorem blocksIn_of_subset {𝒜 : Finset (Finset ι)} {C : Finset ι} (h : ∀ Z ∈ 𝒜, Z ⊆ C) :
    blocksIn 𝒜 C = 𝒜 := by
  ext Z
  rw [mem_blocksIn]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', h Z h'⟩⟩

theorem firstPair_congr_on (Λ : ℝ ≃o ℝ) {𝒜 : Finset (Finset ι)} {C : Finset ι}
    (h𝒜 : ∀ Z ∈ 𝒜, Z ⊆ C) {T T' : Gen ι} (hT : AgreeOn C T T') (t : ℝ) (E : Sym2 (Finset ι) → ℝ) :
    firstPair Λ 𝒜 T t E = firstPair Λ 𝒜 T' t E := by
  refine firstAlarm_congr_ok (fun q hq => ?_) _ _
  unfold pairRing
  rw [pairStart_congr_blocks (𝒜 := 𝒜) hT t (by rw [blocksIn_of_subset h𝒜]; exact mem_pairsOf.2 hq)]

theorem mergePair_subset {𝒜 : Finset (Finset ι)} {C : Finset ι} (h𝒜 : ∀ Z ∈ 𝒜, Z ⊆ C)
    {p : Sym2 (Finset ι)} (hp : IsPair 𝒜 p) : ∀ Z ∈ mergePair 𝒜 p, Z ⊆ C := by
  induction p using Sym2.ind with
  | _ X Y =>
    obtain ⟨-, hX, hY⟩ := isPair_mk.1 hp
    intro Z hZ
    rw [mergePair_mk, mem_mergeBlocks] at hZ
    rcases hZ with rfl | hZ
    · exact Finset.union_subset (h𝒜 X hX) (h𝒜 Y hY)
    · exact h𝒜 Z hZ.1

/-- `φ` keeps the entries within `C`, and its value at another entry depends on that entry alone. -/
structure OffMap (C : Finset ι) (φ : Gen ι → Gen ι) : Prop where
  on : ∀ T, AgreeOn C (φ T) T
  off : ∀ (T T' : Gen ι) (i j : ι), ¬ (i ∈ C ∧ j ∈ C) → T i j = T' i j → φ T i j = φ T' i j

theorem OffMap.mono {C D : Finset ι} {φ : Gen ι → Gen ι} (h : OffMap D φ) (hC : C ⊆ D) :
    OffMap C φ where
  on T := (h.on T).mono hC
  off T T' i j _ hT := by
    by_cases hD : i ∈ D ∧ j ∈ D
    · rw [h.on T i hD.1 j hD.2, h.on T' i hD.1 j hD.2, hT]
    · exact h.off T T' i j hD hT

theorem pairGen_apply_congr {T T' : Gen ι} {i j : ι} (h : T i j = T' i j) (σ : ℝ)
    (p : Sym2 (Finset ι)) : pairGen T σ p i j = pairGen T' σ p i j := by
  induction p using Sym2.ind with
  | _ X Y =>
    show mergeGen T σ X Y i j = mergeGen T' σ X Y i j
    unfold mergeGen; rw [h]

/-- A merge of two blocks within a set disjoint from `C` is a change outside `C`. -/
theorem offMap_pairGen {𝒜 : Finset (Finset ι)} {C D : Finset ι} (hCD : Disjoint C D)
    {q : Sym2 (Finset ι)} (hq : q ∈ pairsOf (blocksIn 𝒜 D)) (σ : ℝ) :
    OffMap C fun T => pairGen T σ q where
  on T _ hi _ _ := pairGen_apply_of_notMem hq T σ fun h => Finset.disjoint_left.1 hCD hi h.1
  off _ _ _ _ _ h := pairGen_apply_congr h σ q

theorem OffMap.pairGen_comm {𝒜 : Finset (Finset ι)} {C : Finset ι} {φ : Gen ι → Gen ι}
    (h : OffMap C φ) {p : Sym2 (Finset ι)} (hp : p ∈ pairsOf (blocksIn 𝒜 C)) (T : Gen ι) (σ : ℝ) :
    pairGen (φ T) σ p = φ (pairGen T σ p) := by
  funext i j
  by_cases hij : i ∈ C ∧ j ∈ C
  · rw [h.on _ i hij.1 j hij.2]
    exact pairGen_apply_congr (h.on T i hij.1 j hij.2) σ p
  · rw [pairGen_apply_of_notMem hp _ σ hij]
    exact h.off _ _ i j hij (pairGen_apply_of_notMem hp T σ hij).symm

attribute [local irreducible] firstPair in
theorem runUntil_offMap (Λ : ℝ ≃o ℝ) (top : ℝ) {C : Finset ι} {φ : Gen ι → Gen ι}
    (hφ : OffMap C φ) (k : ℕ) : ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ)
    (E : Fin k → Sym2 (Finset ι) → ℝ), (∀ Z ∈ 𝒜, Z ⊆ C) →
    runUntil Λ top k 𝒜 (φ T) t E
      = ((runUntil Λ top k 𝒜 T t E).1, φ (runUntil Λ top k 𝒜 T t E).2) := by
  induction k with
  | zero => intro 𝒜 T t E _; rfl
  | succ k ih =>
    intro 𝒜 T t E h𝒜
    simp only [runUntil, mergeState_gen]
    rw [firstPair_congr_on Λ h𝒜 (hφ.on T)]
    split_ifs with hp
    · rw [hφ.pairGen_comm (𝒜 := 𝒜) (by rw [blocksIn_of_subset h𝒜]; exact mem_pairsOf.2 hp.1),
        ih _ _ _ _ (mergePair_subset h𝒜 hp.1)]
    · rfl

/-- The states a run within the tips `C` can reach from `T`: blocks within `C`, and the entries of
`T` outside `C`. -/
def reach (C : Finset ι) (T : Gen ι) : Set (BState ι) :=
  {S | (∀ Z ∈ S.1, Z ⊆ C) ∧ ∀ i j, ¬ (i ∈ C ∧ j ∈ C) → S.2 i j = T i j}

theorem measurableSet_reach (C : Finset ι) (T : Gen ι) : MeasurableSet (reach C T) := by
  show MeasurableSet ({S : BState ι | ∀ Z ∈ S.1, Z ⊆ C} ∩
    {S : BState ι | ∀ i j, ¬ (i ∈ C ∧ j ∈ C) → S.2 i j = T i j})
  refine MeasurableSet.inter ?_ ?_
  · exact measurable_fst (MeasurableSet.of_discrete
      (s := {𝒜 : Finset (Finset ι) | ∀ Z ∈ 𝒜, Z ⊆ C}))
  · have : {S : BState ι | ∀ i j, ¬ (i ∈ C ∧ j ∈ C) → S.2 i j = T i j}
        = ⋂ i, ⋂ j, {S : BState ι | ¬ (i ∈ C ∧ j ∈ C) → S.2 i j = T i j} := by
      ext S; simp
    show MeasurableSet {S : BState ι | ∀ i j, ¬ (i ∈ C ∧ j ∈ C) → S.2 i j = T i j}
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases h : i ∈ C ∧ j ∈ C
    · simp [h]
    · simp only [h, not_false_eq_true, forall_true_left]
      exact measurableSet_eq_fun
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd))
        measurable_const

attribute [local irreducible] firstPair in
theorem runUntil_mem_reach (Λ : ℝ ≃o ℝ) (top : ℝ) {C : Finset ι} (k : ℕ) :
    ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ) (E : Fin k → Sym2 (Finset ι) → ℝ),
    (∀ Z ∈ 𝒜, Z ⊆ C) → runUntil Λ top k 𝒜 T t E ∈ reach C T := by
  induction k with
  | zero => intro 𝒜 T t E h; exact ⟨h, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro 𝒜 T t E h𝒜
    simp only [runUntil, mergeState_gen]
    split_ifs with hp
    · obtain ⟨h1, h2⟩ := ih _ (pairGen T (firstPair Λ 𝒜 T t (E 0)).1 (firstPair Λ 𝒜 T t (E 0)).2)
        (firstPair Λ 𝒜 T t (E 0)).1 (fun i => E i.succ) (mergePair_subset h𝒜 hp.1)
      refine ⟨h1, fun i j hij => (h2 i j hij).trans ?_⟩
      exact pairGen_apply_of_notMem (𝒜 := 𝒜)
        (by rw [blocksIn_of_subset h𝒜]; exact mem_pairsOf.2 hp.1) _ _ hij
    · exact ⟨h𝒜, fun _ _ _ => rfl⟩

theorem ae_branchF (Λ : ℝ ≃o ℝ) (top : ℝ) {C : Finset ι} {𝒜 : Finset (Finset ι)}
    (h : ∀ Z ∈ 𝒜, Z ⊆ C) (T : Gen ι) (t : ℝ) :
    ∀ᵐ S ∂branchF Λ top ((𝒜, T), t), S ∈ reach C T := by
  rw [branchF_apply, coalUntil, ae_map_iff (p := fun S => S ∈ reach C T)
    (measurable_runUntil_clocks _ _ _ _ _ _).aemeasurable
    (measurableSet_reach C T)]
  exact Filter.Eventually.of_forall fun E => runUntil_mem_reach Λ top _ 𝒜 T t E h

theorem lintegral_branchF_offMap (Λ : ℝ ≃o ℝ) (top : ℝ) {C : Finset ι} {φ : Gen ι → Gen ι}
    (hφ : OffMap C φ) (hφm : Measurable φ) {𝒜 : Finset (Finset ι)} (h : ∀ Z ∈ 𝒜, Z ⊆ C)
    (T : Gen ι) (t : ℝ) {F : BState ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ S, F S ∂branchF Λ top ((𝒜, φ T), t) = ∫⁻ S, F (S.1, φ S.2) ∂branchF Λ top ((𝒜, T), t) := by
  rw [branchF_apply, branchF_apply, coalUntil, coalUntil,
    lintegral_map hF (measurable_runUntil_clocks _ _ _ _ _ _),
    lintegral_map (f := fun S : BState ι => F (S.1, φ S.2))
      (hF.comp (measurable_fst.prodMk (hφm.comp measurable_snd)))
      (measurable_runUntil_clocks _ _ _ _ _ _)]
  refine lintegral_congr fun E => ?_
  simp only
  rw [runUntil_offMap Λ top hφ _ 𝒜 T t E h]

/-! ### The branches of a subtree write only within its tips -/

theorem ae_iff_lintegral_compl {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) : (∀ᵐ x ∂μ, x ∈ s) ↔ ∫⁻ x, sᶜ.indicator 1 x ∂μ = 0 := by
  rw [lintegral_indicator_one hs.compl]; rfl

theorem joinState_subset {𝒜 : Finset (Finset ι)} {C D : Finset ι} {z : Finset (Finset ι) × BState ι}
    (h1 : ∀ Z ∈ z.1, Z ⊆ C) (h2 : ∀ Z ∈ z.2.1, Z ⊆ D) (h a : ℝ) :
    ∀ Z ∈ (joinState h (midBlocks 𝒜 C D) a z).1.1, Z ⊆ C ∪ D := by
  intro Z hZ
  simp only [joinState, Finset.mem_union] at hZ
  rcases hZ with (hZ | hZ) | hZ
  · exact (h1 Z hZ).trans Finset.subset_union_left
  · exact (h2 Z hZ).trans Finset.subset_union_right
  · exact (mem_blocksIn.1 (Finset.mem_filter.1 hZ).1).2

theorem measurable_branch_join (Λ : ℝ ≃o ℝ) (top h : ℝ) (ℳ : Finset (Finset ι)) (a : ℝ)
    {F : BState ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun z => ∫⁻ S, F S ∂branchF Λ top (joinState h ℳ a z) :=
  (hF.lintegral_kernel (κ := branchF Λ top)).comp
    ((measurable_joinState h ℳ).comp (measurable_const.prodMk measurable_id))

/-- **A subtree writes only the entries within its tips**, and returns blocks within them. -/
theorem ae_fromFloor : ∀ (t : SpeciesTree ι) (top : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (a : ℝ),
    ∀ᵐ S ∂fromFloor t top 𝒜 (T, a), S ∈ reach t.tips T
  | .leaf A b Λ, top, 𝒜, T, a =>
    ae_branchF Λ top (C := A) (fun _ hZ => (mem_blocksIn.1 hZ).2) T (max a b)
  | .node h Λ l r, top, 𝒜, T, a => by
    have hm := measurableSet_reach (SpeciesTree.node h Λ l r).tips T
    rw [ae_iff_lintegral_compl hm,
      lintegral_fromFloor_node _ _ _ _ _ _ _ _ (measurable_one.indicator hm.compl), daughters]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_fromFloor l h 𝒜 T a] with S hS
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_fromFloor r h 𝒜 S.2 a] with S' hS'
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_branchF Λ top (joinState_subset (𝒜 := 𝒜) (z := (S.1, S')) hS.1 hS'.1 h a)
      S'.2 (max a h)] with S'' hS''
    refine Set.indicator_of_notMem (Set.notMem_compl_iff.2 ?_) _
    refine ⟨hS''.1, fun i j hij => ?_⟩
    have hij' : ¬ (i ∈ l.tips ∪ r.tips ∧ j ∈ l.tips ∪ r.tips) := hij
    rw [hS''.2 i j hij',
      hS'.2 i j fun h => hij' ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2⟩,
      hS.2 i j fun h => hij' ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2⟩]

/-- **A subtree commutes with a change of the entries outside its tips.** -/
theorem lintegral_fromFloor_offMap : ∀ (t : SpeciesTree ι) (top : ℝ) (𝒜 : Finset (Finset ι))
    (T : Gen ι) (a : ℝ) {φ : Gen ι → Gen ι}, OffMap t.tips φ → Measurable φ →
    ∀ {F : BState ι → ℝ≥0∞}, Measurable F →
    ∫⁻ S, F S ∂fromFloor t top 𝒜 (φ T, a) = ∫⁻ S, F (S.1, φ S.2) ∂fromFloor t top 𝒜 (T, a)
  | .leaf A b Λ, top, 𝒜, T, a, φ, hφ, hφm, F, hF =>
    lintegral_branchF_offMap Λ top (C := A) hφ hφm (fun _ hZ => (mem_blocksIn.1 hZ).2) T _ hF
  | .node h Λ l r, top, 𝒜, T, a, φ, hφ, hφm, F, hF => by
    have hF' : Measurable fun S : BState ι => F (S.1, φ S.2) :=
      hF.comp (measurable_fst.prodMk (hφm.comp measurable_snd))
    have hG := measurable_branch_join Λ top h (midBlocks 𝒜 l.tips r.tips) a hF
    rw [lintegral_fromFloor_node _ _ _ _ _ _ _ _ hF, lintegral_fromFloor_node _ _ _ _ _ _ _ _ hF',
      daughters, daughters,
      lintegral_fromFloor_offMap l h 𝒜 T a (hφ.mono Finset.subset_union_left) hφm
        (F := fun S => ∫⁻ S', ∫⁻ S'', F S'' ∂branchF Λ top
          (joinState h (midBlocks 𝒜 l.tips r.tips) a (S.1, S')) ∂fromFloor r h 𝒜 (S.2, a))
        (measurable_lintegral_fromFloor r h 𝒜
          (hG.comp (measurable_fst.fst.prodMk measurable_snd))
          (measurable_snd.prodMk measurable_const))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_fromFloor l h 𝒜 T a] with S hS
    rw [lintegral_fromFloor_offMap r h 𝒜 S.2 a (hφ.mono Finset.subset_union_right) hφm
      (F := fun S' => ∫⁻ S'', F S'' ∂branchF Λ top
        (joinState h (midBlocks 𝒜 l.tips r.tips) a (S.1, S')))
      (hG.comp (measurable_const.prodMk measurable_id))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_fromFloor r h 𝒜 S.2 a] with S' hS'
    exact lintegral_branchF_offMap Λ top hφ hφm
      (joinState_subset (𝒜 := 𝒜) (z := (S.1, S')) hS.1 hS'.1 h a) S'.2 (max a h) hF

/-! ### One step on a branch -/

open Classical in
/-- **One step of the coalescent on a branch**, the number of steps allowed playing no part. -/
theorem lintegral_branch_step {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ) (top : ℝ)
    (ℬ : Finset (Finset ι)) (T : Gen ι) (t : ℝ) {F : BState ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ S, F S ∂branchF Λ top ((ℬ, T), t)
      = survUntil Λ top ℬ T t * F (ℬ, T)
        + ∑ p, ∫⁻ σ, (if p ∈ pairsOf ℬ ∧ σ ≤ top then varStepDens Λ ℬ T t p σ else 0) *
            ∫⁻ S, F S ∂branchF Λ top ((mergePair ℬ p, pairGen T σ p), σ) := by
  obtain ⟨k, hk⟩ : ∃ k, branchSteps ι = k + 1 :=
    ⟨2 ^ Fintype.card ι - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have hcard : ℬ.card ≤ k + 1 := by
    have := Finset.card_le_univ ℬ
    rw [Fintype.card_finset] at this
    rw [← hk]; exact this
  simp only [branchF_apply]
  have h1 := lintegral_coalUntil_succ hΛ top k ℬ T t hF
  rw [← hk] at h1
  rw [h1]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (pairsOf ℬ))]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun σ => ?_
    have hm : (mergePair ℬ p).card ≤ k := by
      induction p using Sym2.ind with
      | _ X Y =>
        obtain ⟨hne, hX, hY⟩ := isPair_mk.1 (mem_pairsOf.1 hp)
        have := card_mergeBlocks_le hX hY hne
        simp only [mergePair_mk]
        omega
    by_cases hσ : σ ≤ top
    · rw [Set.indicator_of_mem (show σ ∈ Set.Iic top from hσ), if_pos ⟨hp, hσ⟩, mergeState_gen,
        lintegral_coalUntil_eq hΛ top hF k _ _ _ (by omega),
        lintegral_coalUntil_eq hΛ top hF (branchSteps ι) _ _ _ (by omega), mul_comm]
    · rw [Set.indicator_of_notMem (show σ ∉ Set.Iic top from hσ), if_neg fun h => hσ h.2, zero_mul]
  · intro p _ hp
    simp [hp]

/-! ### From the single tips -/

theorem blocksIn_singletons (A : Finset ι) : blocksIn (singletons ι) A = A.image fun i => {i} := by
  ext Z
  simp only [mem_blocksIn, singletons, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, Finset.singleton_subset_iff.1 h, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, Finset.singleton_subset_iff.2 hi⟩

theorem midBlocks_singletons (C D : Finset ι) : midBlocks (singletons ι) C D = ∅ := by
  unfold midBlocks
  rw [Finset.filter_eq_empty_iff]
  intro Z hZ
  rw [blocksIn_singletons, Finset.mem_image] at hZ
  obtain ⟨i, hi, rfl⟩ := hZ
  simp only [Finset.singleton_subset_iff]
  have := Finset.mem_union.1 hi
  tauto

/-- From the single tips and a floor below every branch the model is `above t top`. -/
theorem lintegral_above_eq_fromFloor : ∀ (t : SpeciesTree ι) (top : ℝ) (T : Gen ι) {a : ℝ},
    a ≤ t.low → ∀ {F : BState ι → ℝ≥0∞}, Measurable F →
    ∫⁻ S, F S ∂above t top T = ∫⁻ S, F S ∂fromFloor t top (singletons ι) (T, a)
  | .leaf A b Λ, top, T, a, ha, F, hF => by
    have ha' : a ≤ b := ha
    rw [lintegral_above _ _ _ hF, lintegral_fromFloor_leaf, branchF_apply, blocksIn_singletons,
      max_eq_right ha', below, Kernel.lintegral_deterministic']
    · rfl
    · have hm : Measurable fun x : BState ι => ∫⁻ S, F S ∂branchF Λ top (x, b) :=
        (hF.lintegral_kernel (κ := branchF Λ top)).comp (measurable_id.prodMk measurable_const)
      simp only [branchF_apply] at hm
      exact hm
  | .node h Λ l r, top, T, a, ha, F, hF => by
    have ha1 : a ≤ h := ha.trans (min_le_left _ _)
    have ha2 : a ≤ l.low := ha.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ha3 : a ≤ r.low := ha.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hm : Measurable fun x : BState ι => ∫⁻ S, F S ∂branchF Λ top (x, h) :=
      (hF.lintegral_kernel (κ := branchF Λ top)).comp (measurable_id.prodMk measurable_const)
    have hu : Measurable fun z : Finset (Finset ι) × BState ι => (z.1 ∪ z.2.1, z.2.2) :=
      measurable_pool
    rw [lintegral_above _ _ _ hF, lintegral_fromFloor_node _ _ _ _ _ _ _ _ hF, daughters,
      midBlocks_singletons]
    simp only [← branchF_apply Λ top ((_, _), _), SpeciesTree.rate, SpeciesTree.bottom, joinState,
      Finset.union_empty, max_eq_right ha1]
    rw [lintegral_below_node h Λ l r T (F := fun x => ∫⁻ S, F S ∂branchF Λ top ((x.1, x.2), h)) hm]
    have e : ∀ S : BState ι, ∫⁻ y, ∫⁻ S', F S' ∂branchF Λ top ((S.1 ∪ y.1, y.2), h) ∂above r h S.2
        = ∫⁻ y, ∫⁻ S', F S' ∂branchF Λ top ((S.1 ∪ y.1, y.2), h)
          ∂fromFloor r h (singletons ι) (S.2, a) := fun S =>
      lintegral_above_eq_fromFloor r h S.2 ha3
        (hm.comp (hu.comp (measurable_const.prodMk measurable_id)))
    simp only [e]
    exact lintegral_above_eq_fromFloor l h T ha2
      (measurable_lintegral_fromFloor r h _
        (hm.comp (hu.comp (measurable_fst.fst.prodMk measurable_snd)))
        (measurable_snd.prodMk measurable_const))

end PhyloLean
