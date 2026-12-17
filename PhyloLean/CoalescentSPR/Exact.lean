import PhyloLean.CoalescentSPR.Invariance
import PhyloLean.Coalescent.MergeGraft
import PhyloLean.Coalescent.Laminar

/-!
# A time-tree has exactly `2n - 2` non-root subtrees, almost surely

`Laminar.lean` shows that any matrix has at most `2n - 2` proper clusters. Here: when all clocks
are positive, every block of every state passed through by the run is a cluster of the finished
genealogy. The `n` tips and the `n - 1` merged blocks give `2n - 1` clusters, one of which is the
whole tip set.
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace PhyloLean.CoalescentSPR

open PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Exact

theorem Valid.eq_of_mem {𝒜 : Finset (Finset ι)} (hV : Valid 𝒜) {Z Z' : Finset ι} (hZ : Z ∈ 𝒜)
    (hZ' : Z' ∈ 𝒜) {i : ι} (hi : i ∈ Z) (hi' : i ∈ Z') : Z = Z' := by
  by_contra hne
  exact Finset.disjoint_left.1 (hV.disjoint Z hZ Z' hZ' hne) hi hi'

theorem only_block {𝒜 : Finset (Finset ι)} (hV : Valid 𝒜) (hcard : 𝒜.card ≤ 1) {Z : Finset ι}
    (hZ : Z ∈ 𝒜) (j : ι) : j ∈ Z := by
  obtain ⟨Z', hZ', hj⟩ := hV.cover j
  have : Z' = Z := Finset.card_le_one.1 hcard _ hZ' _ hZ
  exact this ▸ hj

theorem noSep_block {𝒜 : Finset (Finset ι)} (hV : Valid 𝒜) {Z : Finset ι} (hZ : Z ∈ 𝒜) {i j : ι}
    (hi : i ∈ Z) (hj : j ∈ Z) : HB.NoSep 𝒜 i j := by
  intro W hW W' hW' hiW hjW'
  rw [Valid.eq_of_mem hV hW hZ hiW hi, Valid.eq_of_mem hV hW' hZ hjW' hj]

/-- With positive clocks, a block meets every tip outside it strictly after its own birth. -/
theorem lt_run (Λ : ℝ ≃o ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Fin k → Sym2 (Finset ι) → ℝ), Valid 𝒜 → 𝒜.card ≤ k + 1 → (∀ m p, 0 < E m p) →
    ∀ Z ∈ 𝒜, ∀ a ∈ Z, ∀ j, j ∉ Z → birth T Z t₀ < run Λ k 𝒜 T t₀ E a j := by
  intro k
  induction k with
  | zero =>
    intro 𝒜 T t₀ E hV hcard hE Z hZ a ha j hj
    exact absurd (only_block hV (by omega) hZ j) hj
  | succ k ih =>
    intro 𝒜 T t₀ E hV hcard hE Z hZ a ha j hj
    by_cases h1 : 𝒜.card ≤ 1
    · exact absurd (only_block hV h1 hZ j) hj
    have hE' : ∀ (m : Fin k) p, 0 < E m.succ p := fun m p => hE _ p
    -- the case in which the block is one of the two that merge
    have caseX : ∀ X Y : Finset ι, X ∈ 𝒜 → Y ∈ 𝒜 → X ≠ Y → ∀ σ : ℝ, birth T X t₀ < σ →
        ∀ a ∈ X, ∀ j, j ∉ X →
        birth T X t₀ < run Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ (fun i => E i.succ) a j := by
      intro X Y hX hY hXY σ hσ a ha j hj
      have hV' := hV.mergeBlocks hX hY hXY
      have hc' : (mergeBlocks 𝒜 X Y).card ≤ k + 1 := by
        have := card_mergeBlocks hV hX hY hXY; omega
      have hXYmem : X ∪ Y ∈ mergeBlocks 𝒜 X Y := mem_mergeBlocks.2 (Or.inl rfl)
      by_cases hjY : j ∈ Y
      · rw [HB.run_eq Λ k _ _ _ _ a j (noSep_block hV' hXYmem (Finset.mem_union_left _ ha)
          (Finset.mem_union_right _ hjY))]
        have : mergeGen T σ X Y a j = σ := if_pos (Or.inl ⟨ha, hjY⟩)
        rw [this]; exact hσ
      · have := ih (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ _ hV' hc' hE' (X ∪ Y) hXYmem a
          (Finset.mem_union_left _ ha) j (by simp [hj, hjY])
        exact (hσ.trans_le (le_birth _ _ _)).trans this
    obtain ⟨X, Y, hX, hY, hXY, -, hstep⟩ :=
      step_eq Λ 𝒜 T t₀ (exists_isPair_of_two_le (by omega)) (E 0)
    set σ := ring Λ (max (birth T X t₀) (birth T Y t₀)) (E 0 s(X, Y)) with hσdef
    have hrun : run Λ (k + 1) 𝒜 T t₀ E
        = run Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ (fun i => E i.succ) := by
      change run Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1
        (step Λ 𝒜 T t₀ (E 0)).2.2 (fun i => E i.succ) = _
      rw [hstep]
    have hpos : max (birth T X t₀) (birth T Y t₀) < σ := lt_ring Λ _ (hE 0 s(X, Y))
    have hσX : birth T X t₀ < σ := by
      have := le_max_left (birth T X t₀) (birth T Y t₀); linarith
    have hσY : birth T Y t₀ < σ := by
      have := le_max_right (birth T X t₀) (birth T Y t₀); linarith
    rw [hrun]
    by_cases hZX : Z = X
    · subst hZX; exact caseX Z Y hX hY hXY σ hσX a ha j hj
    by_cases hZY : Z = Y
    · subst hZY
      rw [mergeBlocks_comm, mergeGen_comm]
      exact caseX Z X hY hX (Ne.symm hXY) σ hσY a ha j hj
    have hV' := hV.mergeBlocks hX hY hXY
    have hc' : (mergeBlocks 𝒜 X Y).card ≤ k + 1 := by
      have := card_mergeBlocks hV hX hY hXY; omega
    have hZmem : Z ∈ mergeBlocks 𝒜 X Y := mem_mergeBlocks.2 (Or.inr ⟨hZ, hZX, hZY⟩)
    have := ih (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ _ hV' hc' hE' Z hZmem a ha j hj
    refine lt_of_le_of_lt ?_ this
    rw [birth_le_iff]
    refine ⟨((le_birth T X t₀).trans hσX.le).trans (le_birth _ _ _), fun i hi i' hi' => ?_⟩
    have hiX : i ∉ X := fun h => Finset.disjoint_left.1 (hV.disjoint Z hZ X hX hZX) hi h
    have hiY : i ∉ Y := fun h => Finset.disjoint_left.1 (hV.disjoint Z hZ Y hY hZY) hi h
    have he : mergeGen T σ X Y i i' = T i i' :=
      if_neg (by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [hiX h, hiY h])
    rw [← he]
    exact le_birth_of_mem _ σ hi hi'

/-- With positive clocks, every block of the state is a subtree of the finished genealogy. -/
theorem block_cluster (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Fin k → Sym2 (Finset ι) → ℝ) (hV : Valid 𝒜) (hcard : 𝒜.card ≤ k + 1)
    (hE : ∀ m p, 0 < E m p) {Z : Finset ι} (hZ : Z ∈ 𝒜) :
    IsCluster Finset.univ (run Λ k 𝒜 T t₀ E) Z := by
  intro i hi i' hi' a ha j hj
  rw [HB.run_eq Λ k 𝒜 T t₀ E i i' (noSep_block hV hZ hi hi')]
  exact (le_birth_of_mem T t₀ hi hi').trans_lt
    (lt_run Λ k 𝒜 T t₀ E hV hcard hE Z hZ a ha j (Finset.mem_sdiff.1 hj).2)

theorem sat_self {𝒜 : Finset (Finset ι)} (hV : Valid 𝒜) {B Z : Finset ι} (hB : B ∈ 𝒜)
    (hZ : Z ∈ 𝒜) : Z ⊆ B ∨ Disjoint Z B := by
  by_cases h : Z = B
  · exact Or.inl (h ▸ Finset.Subset.refl _)
  · exact Or.inr (hV.disjoint Z hZ B hB h)

theorem not_sat {𝒜 : Finset (Finset ι)} (hV : Valid 𝒜) {X Y : Finset ι} (hX : X ∈ 𝒜)
    (hY : Y ∈ 𝒜) (hXY : X ≠ Y) : ¬ (X ∪ Y ⊆ X ∨ Disjoint (X ∪ Y) X) := by
  rintro (h | h)
  · obtain ⟨y, hy⟩ := hV.nonempty Y hY
    exact Finset.disjoint_left.1 (hV.disjoint X hX Y hY hXY) (h (Finset.mem_union_right _ hy)) hy
  · obtain ⟨x, hx⟩ := hV.nonempty X hX
    exact Finset.disjoint_left.1 h (Finset.mem_union_left _ hx) hx

/-- With positive clocks, the blocks of all the states passed through are `2k + 1` distinct
nonempty subtrees of the finished genealogy. -/
theorem family (Λ : ℝ ≃o ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Fin k → Sym2 (Finset ι) → ℝ), Valid 𝒜 → 𝒜.card = k + 1 → (∀ m p, 0 < E m p) →
    ∃ ℱ : Finset (Finset ι), 𝒜 ⊆ ℱ ∧ ℱ.card = 2 * k + 1 ∧
      (∀ B ∈ ℱ, B.Nonempty ∧ IsCluster Finset.univ (run Λ k 𝒜 T t₀ E) B) ∧
      ∀ B ∈ ℱ, ∀ Z ∈ 𝒜, Z ⊆ B ∨ Disjoint Z B := by
  intro k
  induction k with
  | zero =>
    intro 𝒜 T t₀ E hV hcard hE
    exact ⟨𝒜, Finset.Subset.refl _, by omega,
      fun B hB => ⟨hV.nonempty B hB, block_cluster Λ 0 𝒜 T t₀ E hV (by omega) hE hB⟩,
      fun B hB Z hZ => sat_self hV hB hZ⟩
  | succ k ih =>
    intro 𝒜 T t₀ E hV hcard hE
    have hE' : ∀ (m : Fin k) p, 0 < E m.succ p := fun m p => hE _ p
    obtain ⟨X, Y, hX, hY, hXY, -, hstep⟩ :=
      step_eq Λ 𝒜 T t₀ (exists_isPair_of_two_le (by omega)) (E 0)
    set σ := ring Λ (max (birth T X t₀) (birth T Y t₀)) (E 0 s(X, Y)) with hσdef
    have hrun : run Λ (k + 1) 𝒜 T t₀ E
        = run Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ (fun i => E i.succ) := by
      change run Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1
        (step Λ 𝒜 T t₀ (E 0)).2.2 (fun i => E i.succ) = _
      rw [hstep]
    have hV' := hV.mergeBlocks hX hY hXY
    have hc' : (mergeBlocks 𝒜 X Y).card = k + 1 := by
      have := card_mergeBlocks hV hX hY hXY; omega
    have hXYmem : X ∪ Y ∈ mergeBlocks 𝒜 X Y := mem_mergeBlocks.2 (Or.inl rfl)
    obtain ⟨ℱ', hsub, hcard', hmem, hsat⟩ :=
      ih (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ (fun i => E i.succ) hV' hc' hE'
    have hXn : X ∉ ℱ' := fun h => not_sat hV hX hY hXY (hsat X h _ hXYmem)
    have hYn : Y ∉ ℱ' := fun h => by
      have := hsat Y h _ hXYmem
      rw [Finset.union_comm] at this
      exact not_sat hV hY hX (Ne.symm hXY) this
    refine ⟨insert X (insert Y ℱ'), ?_, ?_, ?_, ?_⟩
    · intro Z hZ
      by_cases hZX : Z = X
      · rw [hZX]; exact Finset.mem_insert_self _ _
      by_cases hZY : Z = Y
      · rw [hZY]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (hsub (mem_mergeBlocks.2 (Or.inr ⟨hZ, hZX, hZY⟩))))
    · rw [Finset.card_insert_of_notMem (by
          rw [Finset.mem_insert]; rintro (h | h); exacts [hXY h, hXn h]),
        Finset.card_insert_of_notMem hYn, hcard']
      omega
    · intro B hB
      rw [Finset.mem_insert, Finset.mem_insert] at hB
      rcases hB with rfl | rfl | hB
      · exact ⟨hV.nonempty B hX, block_cluster Λ (k + 1) 𝒜 T t₀ E hV (by omega) hE hX⟩
      · exact ⟨hV.nonempty B hY, block_cluster Λ (k + 1) 𝒜 T t₀ E hV (by omega) hE hY⟩
      · rw [hrun]; exact hmem B hB
    · intro B hB Z hZ
      rw [Finset.mem_insert, Finset.mem_insert] at hB
      rcases hB with rfl | rfl | hB
      · exact sat_self hV hX hZ
      · exact sat_self hV hY hZ
      · by_cases hZX : Z = X
        · rcases hsat B hB _ hXYmem with h | h
          · exact Or.inl (hZX ▸ Finset.subset_union_left.trans h)
          · exact Or.inr (hZX ▸ h.mono_left Finset.subset_union_left)
        by_cases hZY : Z = Y
        · rcases hsat B hB _ hXYmem with h | h
          · exact Or.inl (hZY ▸ Finset.subset_union_right.trans h)
          · exact Or.inr (hZY ▸ h.mono_left Finset.subset_union_right)
        · exact hsat B hB Z (mem_mergeBlocks.2 (Or.inr ⟨hZ, hZX, hZY⟩))

open Classical in
theorem measurableSet_card (c : ℕ) :
    MeasurableSet {G : Gen ι |
      ((properSets ι).filter fun B => IsCluster Finset.univ G B).card = c} := by
  have hf : Measurable fun G : Gen ι =>
      ((properSets ι).filter fun B => IsCluster Finset.univ G B).card := by
    simp_rw [Finset.card_filter]
    exact Finset.measurable_sum _ fun B _ =>
      Measurable.ite (measurableSet_isCluster _ B) measurable_const measurable_const
  exact hf (measurableSet_singleton c)

end Exact

open Classical in
/-- Under the coalescent with dated tips a time-tree has exactly `2n - 2` non-root subtrees,
almost surely. -/
theorem ae_card_clusters_eq (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ) (hn : 1 ≤ Fintype.card ι) :
    ∀ᵐ G ∂prior Λ s t₀,
      ((properSets ι).filter fun B => IsCluster Finset.univ G B).card = 2 * Fintype.card ι - 2 := by
  unfold prior coal
  rw [ae_map_iff (measurable_run_clocks Λ _ _ _ t₀).aemeasurable (Exact.measurableSet_card _)]
  filter_upwards [PhyloLean.ae_pos_pi (Fintype.card ι - 1) (Sym2 (Finset ι))] with E hE
  obtain ⟨ℱ, -, hcard, hmem, -⟩ := Exact.family Λ (Fintype.card ι - 1) (singletons ι)
    (startGen s) t₀ E (reached_singletons s t₀).toValid (by rw [card_singletons]; omega) hE
  refine le_antisymm (card_clusters_le _) ?_
  have hsub : ℱ.erase Finset.univ ⊆ (properSets ι).filter fun B =>
      IsCluster Finset.univ (run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E) B := by
    intro B hB
    rw [Finset.mem_erase] at hB
    rw [Finset.mem_filter]
    refine ⟨?_, (hmem B hB.2).2⟩
    simp only [properSets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(hmem B hB.2).1, hB.1⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.pred_card_le_card_erase (s := ℱ) (a := Finset.univ)
  omega

end PhyloLean.CoalescentSPR
