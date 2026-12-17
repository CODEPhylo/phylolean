import PhyloLean.Coalescent.Density
import PhyloLean.Coalescent.TreeLaw

/-!
# The density of the coalescent on tree space

`history_times_law` is a statement about the clocks. Here it becomes a statement about the law
`prior` of the matrix and the law `treePrior` of the time-tree: for each ranked tree, the heights
of its interior vertices, in order of rank, have the density `histDens` with respect to Lebesgue
measure, for a constant population size `θ` (a time change `Λ` with `IsConstRate Λ θ`). With contemporaneous tips the density is the product of `(1/θ) exp(-C(m, 2) Δ / θ)` over
the intervals between coalescences.

| Object | Meaning |
|---|---|
| `run_apply_of_mem_block` | later coalescences do not change the entries within a block |
| `heightsOf G k L` | the heights in `G` of the lineages made by the merges of the history `L`, in order |
| `heightsOf_run` | with positive clocks these are the heights of the coalescences of the run |
| `exists_history_of_ranked` | every ranked tree on all the tips is built by a possible history |
| `prior_ranked_heights` | under `prior`, the probability of the ranked tree `r` with heights in `A` is the integral of `histDens` over `A` |
| `treePrior_ranked_heights` | the same under `treePrior`, as a statement about time-trees |
| `contDens θ k τ x` | `∏_j (1/θ) exp(-C(k + 1 - j, 2) (x j - x (j - 1)) / θ)` on `τ < x 0 < x 1 < ...`, and `0` elsewhere |
| `histDens_eq_contDens` | from a state whose blocks all have the same birth `τ`, `histDens` is `contDens` |
| `treePrior_ranked_heights_contemporaneous` | with contemporaneous tips the density of the heights of each ranked tree is `contDens` |
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The heights of the merged lineages, read off the matrix -/

theorem mergeGen_of_not {T : Gen ι} {σ : ℝ} {X Y : Finset ι} {a b : ι}
    (h : ¬ ((a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X))) : mergeGen T σ X Y a b = T a b :=
  if_neg h

theorem mergeGen_of_cross {T : Gen ι} {σ : ℝ} {X Y : Finset ι} {a b : ι}
    (h : (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)) : mergeGen T σ X Y a b = σ :=
  if_pos h

/-- Later coalescences do not change the entries of the matrix within a block. -/
theorem run_apply_of_mem_block (Λ : ℝ ≃o ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Fin k → Sym2 (Finset ι) → ℝ), Valid 𝒜 → ∀ Z ∈ 𝒜, ∀ a ∈ Z, ∀ b ∈ Z,
    run Λ k 𝒜 T t₀ E a b = T a b := by
  intro k
  induction k with
  | zero => intro 𝒜 T t₀ E _ Z _ a _ b _; rfl
  | succ k ih =>
    intro 𝒜 T t₀ E hV Z hZ a ha b hb
    change run Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1 (step Λ 𝒜 T t₀ (E 0)).2.2
      (fun i => E i.succ) a b = T a b
    by_cases hpair : ∃ p, IsPair 𝒜 p
    · obtain ⟨X, Y, hX, hY, hXY, -, hstep⟩ := step_eq Λ 𝒜 T t₀ hpair (E 0)
      rw [hstep]
      have hV' := hV.mergeBlocks hX hY hXY
      have hdXY := hV.disjoint X hX Y hY hXY
      by_cases hZX : Z = X
      · subst hZX
        rw [ih _ _ _ _ hV' (Z ∪ Y) (mem_mergeBlocks.2 (Or.inl rfl)) a
          (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb)]
        refine mergeGen_of_not ?_
        rintro (⟨-, hbY⟩ | ⟨haY, -⟩)
        · exact Finset.disjoint_left.1 hdXY hb hbY
        · exact Finset.disjoint_left.1 hdXY ha haY
      · by_cases hZY : Z = Y
        · subst hZY
          rw [ih _ _ _ _ hV' (X ∪ Z) (mem_mergeBlocks.2 (Or.inl rfl)) a
            (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb)]
          refine mergeGen_of_not ?_
          rintro (⟨haX, -⟩ | ⟨-, hbX⟩)
          · exact Finset.disjoint_left.1 hdXY haX ha
          · exact Finset.disjoint_left.1 hdXY hbX hb
        · rw [ih _ _ _ _ hV' Z (mem_mergeBlocks.2 (Or.inr ⟨hZ, hZX, hZY⟩)) a ha b hb]
          refine mergeGen_of_not ?_
          rintro (⟨haX, -⟩ | ⟨haY, -⟩)
          · exact Finset.disjoint_left.1 (hV.disjoint Z hZ X hX hZX) ha haX
          · exact Finset.disjoint_left.1 (hV.disjoint Z hZ Y hY hZY) ha haY
    · rw [step_of_no_pair hpair]
      exact ih 𝒜 T t₀ _ hV Z hZ a ha b hb

/-- The heights in the matrix `G` of the lineages made by the merges of the history `L`, in
order: entry `j` is the height of the union of the `j`-th pair. -/
noncomputable def heightsOf (G : Gen ι) : (k : ℕ) → List (Sym2 (Finset ι)) → Fin k → ℝ
  | 0, _ => fun i => i.elim0
  | _ + 1, [] => fun _ => 0
  | k + 1, p :: L =>
    (Fin.cons (clusterHeight G (pairUnion p)) (heightsOf G k L) : Fin (k + 1) → ℝ)

/-- The heights of the merged lineages are a measurable function of the matrix. -/
theorem measurable_heightsOf (k : ℕ) : ∀ L : List (Sym2 (Finset ι)),
    Measurable fun G : Gen ι => heightsOf G k L := by
  induction k with
  | zero =>
    intro L
    exact measurable_pi_iff.2 fun i => i.elim0
  | succ k ih =>
    intro L
    cases L with
    | nil =>
      simp only [heightsOf]
      exact measurable_const
    | cons p L =>
      simp only [heightsOf]
      exact measurable_finCons (measurable_clusterHeight _) (ih L)

/-- **The heights read off the finished run are the heights of the coalescences.** With positive
clocks, the lineage made by the `j`-th merge has, in the finished matrix, the height at which the
merge happened. -/
theorem heightsOf_run (Λ : ℝ ≃o ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t₀ : ℝ) (E : Fin k → Sym2 (Finset ι) → ℝ), Valid 𝒜 → 𝒜.card = k + 1 →
    (∀ i p, 0 < E i p) →
    heightsOf (run Λ k 𝒜 T t₀ E) k (history Λ k 𝒜 T t₀ E) = times Λ k 𝒜 T t₀ E := by
  intro k
  induction k with
  | zero =>
    intro 𝒜 T t₀ E _ _ _
    funext i
    exact i.elim0
  | succ k ih =>
    intro 𝒜 T t₀ E hV hc hE
    obtain ⟨X, Y, hX, hY, hXY, hfp, hstep⟩ :=
      step_eq Λ 𝒜 T t₀ (exists_isPair_of_two_le (by omega)) (E 0)
    have hcard := card_mergeBlocks hV hX hY hXY
    have hV' := hV.mergeBlocks hX hY hXY
    set σ := ring Λ (max (birth T X t₀) (birth T Y t₀)) (E 0 s(X, Y)) with hσ
    have hσge : max (birth T X t₀) (birth T Y t₀) ≤ σ := le_ring Λ _ (hE 0 s(X, Y)).le
    have hh : history Λ (k + 1) 𝒜 T t₀ E
        = s(X, Y) :: history Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ fun i => E i.succ := by
      change (firstPair Λ 𝒜 T t₀ (E 0)).2 :: history Λ k (step Λ 𝒜 T t₀ (E 0)).1
        (step Λ 𝒜 T t₀ (E 0)).2.1 (step Λ 𝒜 T t₀ (E 0)).2.2 (fun i => E i.succ) = _
      rw [hfp, hstep]
    have ht : times Λ (k + 1) 𝒜 T t₀ E
        = (Fin.cons σ (times Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ fun i => E i.succ) :
            Fin (k + 1) → ℝ) := by
      change (Fin.cons (firstPair Λ 𝒜 T t₀ (E 0)).1 (times Λ k (step Λ 𝒜 T t₀ (E 0)).1
        (step Λ 𝒜 T t₀ (E 0)).2.1 (step Λ 𝒜 T t₀ (E 0)).2.2 fun i => E i.succ) :
          Fin (k + 1) → ℝ) = _
      rw [hfp, hstep]
    have hr : run Λ (k + 1) 𝒜 T t₀ E
        = run Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ fun i => E i.succ := by
      change run Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1
        (step Λ 𝒜 T t₀ (E 0)).2.2 (fun i => E i.succ) = _
      rw [hstep]
    rw [hh, ht, hr]
    simp only [heightsOf, pairUnion_mk]
    rw [ih (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ (fun i => E i.succ) hV' (by omega)
      fun i p => hE i.succ p]
    congr 1
    -- the height of `X ∪ Y` in the finished matrix is `σ`
    have hentry : ∀ a ∈ X ∪ Y, ∀ b ∈ X ∪ Y,
        run Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ (fun i => E i.succ) a b
          = mergeGen T σ X Y a b := fun a ha b hb =>
      run_apply_of_mem_block Λ k _ _ _ _ hV' (X ∪ Y) (mem_mergeBlocks.2 (Or.inl rfl)) a ha b hb
    refine clusterHeight_eq (fun a ha b hb _ => ?_) ?_
    · rw [hentry a ha b hb]
      by_cases h : (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)
      · rw [mergeGen_of_cross h]
      · rw [mergeGen_of_not h]
        rcases Finset.mem_union.1 ha with haX | haY
        · rcases Finset.mem_union.1 hb with hbX | hbY
          · exact (le_birth_of_mem T t₀ haX hbX).trans ((le_max_left _ _).trans hσge)
          · exact absurd (Or.inl ⟨haX, hbY⟩) h
        · rcases Finset.mem_union.1 hb with hbX | hbY
          · exact absurd (Or.inr ⟨haY, hbX⟩) h
          · exact (le_birth_of_mem T t₀ haY hbY).trans ((le_max_right _ _).trans hσge)
    · obtain ⟨a, ha⟩ := hV.nonempty X hX
      obtain ⟨b, hb⟩ := hV.nonempty Y hY
      have hab : a ≠ b := fun e =>
        Finset.disjoint_left.1 (hV.disjoint X hX Y hY hXY) ha (e ▸ hb)
      refine ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_right _ hb, hab, ?_⟩
      rw [hentry a (Finset.mem_union_left _ ha) b (Finset.mem_union_right _ hb)]
      exact mergeGen_of_cross (Or.inl ⟨ha, hb⟩)

/-! ### Ranked trees and histories -/

/-- **Every ranked tree on all the tips is built by a possible history.** -/
theorem exists_history_of_ranked (hn : 1 ≤ Fintype.card ι) (r : RankedTree ι)
    (hr : r.tips = Finset.univ) :
    ∃ L : List (Sym2 (Finset ι)), IsHistory (singletons ι) L ∧ L.length = Fintype.card ι - 1 ∧
      r.rankedClusters = clustersOfHistory L := by
  have hμ := ranked_uniform_clocks (Λ := OrderIso.refl ℝ) (fun _ : ι => (0 : ℝ)) 0
    (fun _ _ => rfl) hn r hr
  have hne : (Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι)))
      {E | rankedOfGen (run (OrderIso.refl ℝ) (Fintype.card ι - 1) (singletons ι)
        (startGen fun _ : ι => (0 : ℝ)) 0 E) = some r} ≠ 0 := by
    rw [hμ]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  obtain ⟨E, hE1, hE2⟩ := ((frequently_ae_mem_iff.2 hne).and_eventually
    (ae_pos_pi (Fintype.card ι - 1) (Sym2 (Finset ι)))).exists
  have hH := isHistory_history_of_valid (OrderIso.refl ℝ) _ _ (startGen fun _ : ι => (0 : ℝ)) 0 E
    valid_singletons (by rw [card_singletons_eq]; omega)
  exact ⟨_, hH.1, hH.2,
    (rankedOfGen_run_eq_iff (fun _ : ι => (0 : ℝ)) 0 hn E hE2 r hr).1 hE1⟩

/-- With positive clocks, the run has the ranked tree `r` with heights in `A` exactly when its
history is the one that builds `r` and the heights of its coalescences are in `A`. -/
theorem ae_run_mem_iff {Λ : ℝ ≃o ℝ} (s : ι → ℝ) (t₀ : ℝ) (hn : 1 ≤ Fintype.card ι)
    (r : RankedTree ι) (hr : r.tips = Finset.univ) (L : List (Sym2 (Finset ι)))
    (hL : IsHistory (singletons ι) L) (hlen : L.length = Fintype.card ι - 1)
    (hrL : r.rankedClusters = clustersOfHistory L) (A : Set (Fin (Fintype.card ι - 1) → ℝ)) :
    ∀ᵐ E ∂(Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι))),
      (rankedOfGen (run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E) = some r ∧
        heightsOf (run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E)
          (Fintype.card ι - 1) L ∈ A) ↔
      (history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E = L ∧
        times Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E ∈ A) := by
  filter_upwards [ae_pos_pi (Fintype.card ι - 1) (Sym2 (Finset ι))] with E hE
  have hc : (singletons ι).card = Fintype.card ι - 1 + 1 := by rw [card_singletons_eq]; omega
  have hH := isHistory_history_of_valid Λ _ _ (startGen s) t₀ E valid_singletons hc
  have hiff : rankedOfGen (run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E) = some r
      ↔ history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E = L := by
    rw [rankedOfGen_run_eq_iff s t₀ hn E hE r hr, hrL]
    constructor
    · intro h
      exact (history_eq_of_clustersOfHistory_eq valid_singletons hL hH.1
        (hlen.trans hH.2.symm) h).symm
    · intro h
      rw [h]
  have hheights := heightsOf_run Λ _ _ (startGen s) t₀ E valid_singletons hc hE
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

/-! ### The density under the law of the matrix and of the time-tree -/

/-- **The density of the coalescent with dated tips, under the law of the matrix, for any step density** `D` of the time change `Λ`: as `prior_ranked_heights`, with `histDensOf D`. -/
theorem prior_ranked_heights_of {Λ : ℝ ≃o ℝ} {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞} (hD : IsStepDens Λ D)
    (s : ι → ℝ) (t₀ : ℝ)
    (hn : 1 ≤ Fintype.card ι) (r : RankedTree ι) (hr : r.tips = Finset.univ)
    (L : List (Sym2 (Finset ι))) (hL : IsHistory (singletons ι) L)
    (hlen : L.length = Fintype.card ι - 1) (hrL : r.rankedClusters = clustersOfHistory L)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    prior Λ s t₀ {G | rankedOfGen G = some r ∧ heightsOf G (Fintype.card ι - 1) L ∈ A}
      = ∫⁻ x in A, histDensOf D (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ L x := by
  have hm : MeasurableSet
      {G : Gen ι | rankedOfGen G = some r ∧ heightsOf G (Fintype.card ι - 1) L ∈ A} :=
    (measurableSet_rankedOfGen_eq_some r).inter ((measurable_heightsOf _ L) hA)
  unfold prior coal
  rw [Measure.map_apply (measurable_run_clocks Λ _ _ _ t₀) hm,
    ← history_times_law_of hD _ _ _ _ L hL hlen hA]
  exact measure_congr (Filter.eventuallyEq_set.2
    (ae_run_mem_iff s t₀ hn r hr L hL hlen hrL A))

/-- **The density of the coalescent with dated tips, under the law of the matrix**, for a constant
population size `θ`. For a ranked
tree `r` built by the history `L`, the probability under `prior` that the matrix has ranked tree
`r` and that the heights of its interior vertices, in order of rank, lie in `A`, is the integral
over `A` of `histDens`. -/
theorem prior_ranked_heights {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ θ)
    (s : ι → ℝ) (t₀ : ℝ)
    (hn : 1 ≤ Fintype.card ι) (r : RankedTree ι) (hr : r.tips = Finset.univ)
    (L : List (Sym2 (Finset ι))) (hL : IsHistory (singletons ι) L)
    (hlen : L.length = Fintype.card ι - 1) (hrL : r.rankedClusters = clustersOfHistory L)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    prior Λ s t₀ {G | rankedOfGen G = some r ∧ heightsOf G (Fintype.card ι - 1) L ∈ A}
      = ∫⁻ x in A, histDens θ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ L x := by
  simp_rw [histDens_eq_histDensOf]
  apply prior_ranked_heights_of (isStepDens_stepDens hθ hΛ) <;> assumption


/-- The time-trees on all the tips with ranked tree `r` and heights in `A`, in terms of the
matrix. -/
theorem setOf_toRanked_heights_eq (r : RankedTree ι) (L : List (Sym2 (Finset ι)))
    (A : Set (Fin (Fintype.card ι - 1) → ℝ)) :
    {t : TimeTree ι | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
        heightsOf t.toGen (Fintype.card ι - 1) L ∈ A}
      = {t : TimeTree ι | t.tips = Finset.univ}
        ∩ TimeTree.toGen ⁻¹' {G : Gen ι | rankedOfGen G = some r ∧
            heightsOf G (Fintype.card ι - 1) L ∈ A} := by
  ext t
  constructor
  · rintro ⟨hd, ht, hr', hA'⟩
    refine ⟨ht, ?_, hA'⟩
    show rankedOfGen t.toGen = some r
    rw [rankedOfGen_eq t ht rfl hd, hr']
  · rintro ⟨ht, h, hA'⟩
    obtain ⟨u, hd, hu, hG, hr'⟩ := rankedOfGen_eq_some_iff.1 h
    have hut : u = t := TimeTree.ext_toGen (hu.trans (Eq.symm ht)) fun a _ b _ => by rw [hG]
    subst hut
    exact ⟨hd, ht, hr', hA'⟩

/-- **The density of the coalescent with dated tips, on time-trees, for any step density** `D` of the time change `Λ`: as `treePrior_ranked_heights`, with `histDensOf D`. -/
theorem treePrior_ranked_heights_of [Nonempty ι] {Λ : ℝ ≃o ℝ} {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞} (hD : IsStepDens Λ D) (s : ι → ℝ) (t₀ : ℝ)
    (r : RankedTree ι) (hr : r.tips = Finset.univ)
    (L : List (Sym2 (Finset ι))) (hL : IsHistory (singletons ι) L)
    (hlen : L.length = Fintype.card ι - 1) (hrL : r.rankedClusters = clustersOfHistory L)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    treePrior Λ s t₀
        {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
          heightsOf t.toGen (Fintype.card ι - 1) L ∈ A}
      = ∫⁻ x in A, histDensOf D (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ L x := by
  have hm : MeasurableSet
      {G : Gen ι | rankedOfGen G = some r ∧ heightsOf G (Fintype.card ι - 1) L ∈ A} :=
    (measurableSet_rankedOfGen_eq_some r).inter ((measurable_heightsOf _ L) hA)
  rw [setOf_toRanked_heights_eq]
  have hae : ({t : TimeTree ι | t.tips = Finset.univ}
        ∩ TimeTree.toGen ⁻¹' {G : Gen ι | rankedOfGen G = some r ∧
            heightsOf G (Fintype.card ι - 1) L ∈ A} : Set (TimeTree ι))
      =ᵐ[treePrior Λ s t₀] TimeTree.toGen ⁻¹' {G : Gen ι | rankedOfGen G = some r ∧
            heightsOf G (Fintype.card ι - 1) L ∈ A} := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_treePrior (Λ := Λ) s t₀] with t ht
    exact ⟨fun h => h.2, fun h => ⟨ht.1, h⟩⟩
  rw [measure_congr hae, ← Measure.map_apply TimeTree.measurable_toGen hm,
    map_toGen_treePrior]
  exact prior_ranked_heights_of hD s t₀ Fintype.card_pos r hr L hL hlen hrL hA

/-- **The density of the coalescent with dated tips, on time-trees**, for a constant population
size `θ`. For a ranked tree `r` built
by the history `L`, the probability that a draw from `treePrior` has ranked tree `r` and that the
heights of its interior vertices, in order of rank, lie in `A`, is the integral over `A` of
`histDens`. -/
theorem treePrior_ranked_heights [Nonempty ι] {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ θ) (s : ι → ℝ) (t₀ : ℝ)
    (r : RankedTree ι) (hr : r.tips = Finset.univ)
    (L : List (Sym2 (Finset ι))) (hL : IsHistory (singletons ι) L)
    (hlen : L.length = Fintype.card ι - 1) (hrL : r.rankedClusters = clustersOfHistory L)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    treePrior Λ s t₀
        {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
          heightsOf t.toGen (Fintype.card ι - 1) L ∈ A}
      = ∫⁻ x in A, histDens θ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ L x := by
  simp_rw [histDens_eq_histDensOf]
  apply treePrior_ranked_heights_of (isStepDens_stepDens hθ hΛ) <;> assumption


/-! ### Contemporaneous tips -/

/-- The density of the heights of `k` coalescences from `k + 1` lineages all present from time
`τ`: `∏_j (1/θ) exp(-C(k + 1 - j, 2) (x j - x (j - 1)) / θ)` with `x (-1) = τ`, on
`τ < x 0 < x 1 < ...`, and `0` elsewhere. -/
noncomputable def contDens (θ : ℝ) : (k : ℕ) → ℝ → (Fin k → ℝ) → ℝ≥0∞
  | 0, _, _ => 1
  | k + 1, τ, x =>
    (if τ < x 0 then
        ENNReal.ofReal (θ⁻¹ * Real.exp (-((((k + 1 + 1).choose 2 : ℕ) : ℝ) * (x 0 - τ)) / θ))
      else 0) * contDens θ k (x 0) fun i => x i.succ

/-- From a state in which every pair can merge from time `τ`, the density of the first
coalescence is `(1/θ) exp(-C(|𝒜|, 2) (σ - τ) / θ)` after `τ`. -/
theorem stepDens_of_equal_starts {θ : ℝ} (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ τ : ℝ)
    (hτ : ∀ q, IsPair 𝒜 q → pairStart T t₀ q = τ) {p : Sym2 (Finset ι)} (hp : IsPair 𝒜 p)
    (σ : ℝ) :
    stepDens θ 𝒜 T t₀ p σ
      = if τ < σ then
          ENNReal.ofReal (θ⁻¹ * Real.exp (-(((𝒜.card.choose 2 : ℕ) : ℝ) * (σ - τ)) / θ))
        else 0 := by
  unfold stepDens firstRingDens
  rw [hτ p hp]
  by_cases h : τ < σ
  · rw [if_pos h, if_pos h]
    have hsum : ∑ q ∈ pairsOf 𝒜, max (σ - pairStart T t₀ q) 0
        = ((𝒜.card.choose 2 : ℕ) : ℝ) * (σ - τ) := by
      rw [Finset.sum_congr rfl fun q hq => by
        rw [hτ q (mem_pairsOf.1 hq), max_eq_left (by linarith)]]
      rw [Finset.sum_const, card_pairsOf, nsmul_eq_mul]
    rw [hsum]
  · rw [if_neg h, if_neg h]

/-- **With equal births the density is a product over the intervals between coalescences.** From
a state whose blocks all have birth `τ`, the density along any possible history is `contDens`: it
does not depend on the history. -/
theorem histDens_eq_contDens {θ : ℝ} : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ τ : ℝ),
    Valid 𝒜 → 𝒜.card = k + 1 → (∀ Z ∈ 𝒜, birth T Z t₀ = τ) →
    ∀ L : List (Sym2 (Finset ι)), IsHistory 𝒜 L → L.length = k → ∀ x : Fin k → ℝ,
    histDens θ k 𝒜 T t₀ L x = contDens θ k τ x := by
  intro k
  induction k with
  | zero =>
    intro 𝒜 T t₀ τ _ _ _ L _ _ x
    simp [histDens, contDens]
  | succ k ih =>
    intro 𝒜 T t₀ τ hV hcard hb L hL hlen x
    cases L with
    | nil => simp at hlen
    | cons p L' =>
      obtain ⟨hp, hL'⟩ := hL
      have hlen' : L'.length = k := by simpa using hlen
      have hstart : ∀ q, IsPair 𝒜 q → pairStart T t₀ q = τ := by
        intro q hq
        induction q using Sym2.ind with
        | _ X Y =>
          obtain ⟨-, hX, hY⟩ := isPair_mk_iff.1 hq
          rw [pairStart_mk, hb X hX, hb Y hY, max_self]
      simp only [histDens, contDens]
      rw [stepDens_of_equal_starts 𝒜 T t₀ τ hstart hp, hcard]
      by_cases h : τ < x 0
      · rw [if_pos h]
        congr 1
        induction p using Sym2.ind with
        | _ X Y =>
          obtain ⟨hXY, hX, hY⟩ := isPair_mk_iff.1 hp
          have hc := card_mergeBlocks hV hX hY hXY
          exact ih (mergeBlocks 𝒜 X Y) (mergeGen T (x 0) X Y) (x 0) (x 0)
            (hV.mergeBlocks hX hY hXY) (by omega) (birth_merge_eq hb hX hY h.le) L' hL' hlen' _
      · rw [if_neg h, zero_mul, zero_mul]

/-- With contemporaneous tips every tip has the same birth. -/
theorem birth_startGen_singleton_eq (s : ι → ℝ) (i : ι) (t₀ : ℝ) :
    birth (startGen s) {i} t₀ = max t₀ (s i) := by
  apply le_antisymm
  · rw [birth_startGen_singleton_le_iff]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  · exact max_le ((birth_startGen_singleton_le_iff s i t₀ _).1 le_rfl).1
      ((birth_startGen_singleton_le_iff s i t₀ _).1 le_rfl).2

/-- **The density of the coalescent with contemporaneous tips, on time-trees**, for a constant
population size `θ`. When all the tips
are sampled at the time `s₀`, the probability that a draw from `treePrior` has the ranked tree `r`
and that the heights of its interior vertices, in order of rank, lie in `A`, is the integral over
`A` of `∏_j (1/θ) exp(-C(n - j, 2) (x j - x (j - 1)) / θ)`, with `x (-1) = max t₀ s₀`. The density
is the same for every ranked tree. -/
theorem treePrior_ranked_heights_contemporaneous [Nonempty ι] {θ : ℝ} (hθ : 0 < θ)
    {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ θ) (s : ι → ℝ)
    (t₀ s₀ : ℝ) (hs : ∀ i, s i = s₀) (r : RankedTree ι) (hr : r.tips = Finset.univ)
    (L : List (Sym2 (Finset ι))) (hL : IsHistory (singletons ι) L)
    (hlen : L.length = Fintype.card ι - 1) (hrL : r.rankedClusters = clustersOfHistory L)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    treePrior Λ s t₀
        {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
          heightsOf t.toGen (Fintype.card ι - 1) L ∈ A}
      = ∫⁻ x in A, contDens θ (Fintype.card ι - 1) (max t₀ s₀) x := by
  rw [treePrior_ranked_heights hθ hΛ s t₀ r hr L hL hlen hrL hA]
  have hc : (singletons ι).card = Fintype.card ι - 1 + 1 := by
    rw [card_singletons_eq]
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    omega
  have hb : ∀ Z ∈ singletons ι, birth (startGen s) Z t₀ = max t₀ s₀ := by
    intro Z hZ
    obtain ⟨i, rfl⟩ := mem_singletons_iff.1 hZ
    rw [birth_startGen_singleton_eq, hs i]
  refine lintegral_congr fun x => ?_
  exact histDens_eq_contDens _ _ _ _ _ valid_singletons hc hb L hL hlen x

end PhyloLean
