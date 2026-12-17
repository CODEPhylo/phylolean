import PhyloLean.Coalescent.Prior

/-!
# Measurability of the coalescent step, the run and the reattachment
-/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite sets of tips carry the discrete σ-algebra. -/
scoped instance instMeasurableSpaceFinset : MeasurableSpace (Finset ι) := ⊤
scoped instance instMeasurableSpaceBlocks : MeasurableSpace (Finset (Finset ι)) := ⊤
scoped instance instMeasurableSpacePair : MeasurableSpace (Sym2 (Finset ι)) := ⊤

section FirstAlarm

variable {X K : Type*} [MeasurableSpace X] [MeasurableSpace K] [DiscreteMeasurableSpace K]
  [Countable K]

theorem measurableSet_ok_comp {ok : X → K → Prop} (hok : ∀ k, MeasurableSet {x | ok x k})
    {g : X → K} (hg : Measurable g) : MeasurableSet {x | ok x (g x)} := by
  have : {x | ok x (g x)} = ⋃ k, (g ⁻¹' {k}) ∩ {x | ok x k} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨g x, rfl, h⟩
    · rintro ⟨k, rfl, h⟩; exact h
  rw [this]
  exact MeasurableSet.iUnion fun k => (hg (measurableSet_singleton k)).inter (hok k)

theorem measurable_firstAlarm {ok : X → K → Prop} {τ : X → K → ℝ}
    (hok : ∀ k, MeasurableSet {x | ok x k}) (hτ : ∀ k, Measurable fun x => τ x k)
    (l : List K) (k₀ : K) : Measurable fun x => firstAlarm (ok x) (τ x) l k₀ := by
  induction l with
  | nil => simp
  | cons C l ih =>
    simp only [firstAlarm_cons]
    refine Measurable.ite ?_ ((hτ C).prodMk measurable_const) ih
    have h1 : MeasurableSet {x | ok x (firstAlarm (ok x) (τ x) l k₀).2} :=
      measurableSet_ok_comp hok ih.snd
    have h2 : MeasurableSet {x | τ x C < (firstAlarm (ok x) (τ x) l k₀).1} :=
      measurableSet_lt (hτ C) ih.fst
    have : {x | ok x (firstAlarm (ok x) (τ x) l k₀).2 → τ x C < (firstAlarm (ok x) (τ x) l k₀).1}
        = {x | ok x (firstAlarm (ok x) (τ x) l k₀).2}ᶜ ∪
          {x | τ x C < (firstAlarm (ok x) (τ x) l k₀).1} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]; tauto
    have h3 : MeasurableSet {x | ok x (firstAlarm (ok x) (τ x) l k₀).2 →
        τ x C < (firstAlarm (ok x) (τ x) l k₀).1} := by
      rw [this]; exact h1.compl.union h2
    exact (hok C).inter h3

end FirstAlarm

/-- The birth of a block is a measurable function of the genealogy and the time. -/
theorem measurable_birth (X : Finset ι) : Measurable fun p : Gen ι × ℝ => birth p.1 X p.2 := by
  unfold birth
  induction (X ×ˢ X) using Finset.induction_on with
  | empty => simpa using measurable_snd
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact Measurable.max ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)) ih

/-- A function that is measurable for each value of a discrete variable stays measurable when the
discrete variable is itself a measurable function of the argument. -/
theorem measurable_comp_discrete {X K Y : Type*} [MeasurableSpace X] [MeasurableSpace K]
    [MeasurableSingletonClass K] [Countable K] [MeasurableSpace Y] {g : K → X → Y}
    (hg : ∀ k, Measurable (g k)) {d : X → K} (hd : Measurable d) :
    Measurable fun x => g (d x) x := by
  have h : Measurable fun p : X × K => g p.2 p.1 := measurable_from_prod_countable_left hg
  exact h.comp (measurable_id.prodMk hd)

theorem measurable_pairStart (p : Sym2 (Finset ι)) :
    Measurable fun x : Gen ι × ℝ => pairStart x.1 x.2 p := by
  induction p using Sym2.ind with
  | _ X Y =>
    simp only [pairStart_mk]
    exact (measurable_birth X).max (measurable_birth Y)

theorem measurable_mergeGen (X Y : Finset ι) :
    Measurable fun x : Gen ι × ℝ => mergeGen x.1 x.2 X Y := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  unfold mergeGen
  by_cases h : (i ∈ X ∧ j ∈ Y) ∨ (i ∈ Y ∧ j ∈ X)
  · simp only [h, ite_true]; exact measurable_snd
  · simp only [h, ite_false]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)

theorem measurable_mergeState (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)) :
    Measurable fun x : Gen ι × ℝ => mergeState 𝒜 x.1 x.2 p := by
  induction p using Sym2.ind with
  | _ X Y =>
    simp only [mergeState_mk]
    exact measurable_const.prodMk ((measurable_mergeGen X Y).prodMk measurable_snd)

theorem measurable_firstPair (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) :
    Measurable fun x : Gen ι × ℝ × (Sym2 (Finset ι) → ℝ) => firstPair Λ 𝒜 x.1 x.2.1 x.2.2 := by
  unfold firstPair
  refine measurable_firstAlarm (X := Gen ι × ℝ × (Sym2 (Finset ι) → ℝ)) (K := Sym2 (Finset ι))
    (ok := fun _ p => IsPair 𝒜 p) (τ := fun x p => pairRing Λ x.1 x.2.1 x.2.2 p)
    (fun k => MeasurableSet.const _) (fun k => ?_) _ _
  have h1 : Measurable fun x : Gen ι × ℝ × (Sym2 (Finset ι) → ℝ) => pairStart x.1 x.2.1 k :=
    (measurable_pairStart k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun x : Gen ι × ℝ × (Sym2 (Finset ι) → ℝ) => x.2.2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  exact Measurable.ring Λ h1 h2

/-- One coalescence is a measurable function of the genealogy, the time and the clocks. -/
theorem measurable_step (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) :
    Measurable fun x : Gen ι × ℝ × (Sym2 (Finset ι) → ℝ) => step Λ 𝒜 x.1 x.2.1 x.2.2 := by
  unfold step
  have hfp := measurable_firstPair Λ 𝒜
  refine Measurable.ite ?_ ?_ ?_
  · exact measurableSet_ok_comp (ok := fun _ p => IsPair 𝒜 p) (fun k => MeasurableSet.const _)
      hfp.snd
  · have hg : ∀ p : Sym2 (Finset ι), Measurable fun x : Gen ι × ℝ × (Sym2 (Finset ι) → ℝ) =>
        mergeState 𝒜 x.1 (firstPair Λ 𝒜 x.1 x.2.1 x.2.2).1 p := fun p =>
      (measurable_mergeState 𝒜 p).comp (measurable_fst.prodMk hfp.fst)
    exact measurable_comp_discrete (g := fun p (x : Gen ι × ℝ × (Sym2 (Finset ι) → ℝ)) =>
      mergeState 𝒜 x.1 (firstPair Λ 𝒜 x.1 x.2.1 x.2.2).1 p) hg hfp.snd
  · exact measurable_const.prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

attribute [local irreducible] step in
/-- The run is a measurable function of the genealogy, the time and the clocks. -/
theorem measurable_run (Λ : ℝ ≃o ℝ) (k : ℕ) : ∀ 𝒜 : Finset (Finset ι),
    Measurable fun x : Gen ι × ℝ × (Fin k → Sym2 (Finset ι) → ℝ) => run Λ k 𝒜 x.1 x.2.1 x.2.2 := by
  induction k with
  | zero => intro 𝒜; exact measurable_fst
  | succ k ih =>
    intro 𝒜
    simp only [run]
    -- the state after the first step, and the remaining clocks
    have hst : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        step Λ 𝒜 x.1 x.2.1 (x.2.2 0) :=
      have h0 : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
          ((x.1, x.2.1, x.2.2 0) : Gen ι × ℝ × (Sym2 (Finset ι) → ℝ)) :=
        measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_pi_apply (0 : Fin (k + 1))).comp (measurable_snd.comp measurable_snd)))
      (measurable_step Λ 𝒜).comp h0
    have hrest : Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
        fun i : Fin k => x.2.2 i.succ :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    have hg : ∀ 𝒜' : Finset (Finset ι),
        Measurable fun x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ) =>
          run Λ k 𝒜' (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.1 (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.2
            fun i => x.2.2 i.succ := fun 𝒜' =>
      (ih 𝒜').comp (hst.snd.fst.prodMk (hst.snd.snd.prodMk hrest))
    exact measurable_comp_discrete (g := fun 𝒜' (x : Gen ι × ℝ × (Fin (k + 1) → Sym2 (Finset ι) → ℝ)) =>
      run Λ k 𝒜' (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.1 (step Λ 𝒜 x.1 x.2.1 (x.2.2 0)).2.2
        fun i => x.2.2 i.succ) hg hst.fst

theorem measurable_run_clocks (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    Measurable (run Λ k 𝒜 T t₀) :=
  (measurable_run Λ k 𝒜).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

instance (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    IsProbabilityMeasure (coal Λ k 𝒜 T t₀) :=
  ⟨by rw [coal, Measure.map_apply (measurable_run_clocks Λ k 𝒜 T t₀) MeasurableSet.univ]; simp⟩

instance (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ) : IsProbabilityMeasure (prior Λ s t₀) := by
  unfold prior; infer_instance

end PhyloLean
