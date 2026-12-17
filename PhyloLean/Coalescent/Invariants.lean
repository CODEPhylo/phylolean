import PhyloLean.Coalescent.Restart

/-!
# What a coalescence does to the state

`Valid 𝒜`: the blocks are nonempty, pairwise disjoint and cover the tips.
`step_eq`: with at least two blocks, the step merges two distinct blocks `X`, `Y` at the height
`σ = max (birth X) (birth Y) + Λ E`, and the new state is valid.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The blocks are nonempty, pairwise disjoint and cover the tips. -/
structure Valid (𝒜 : Finset (Finset ι)) : Prop where
  nonempty : ∀ Z ∈ 𝒜, Z.Nonempty
  disjoint : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → Disjoint Z Z'
  cover : ∀ i : ι, ∃ Z ∈ 𝒜, i ∈ Z

theorem isPair_mk_iff {𝒜 : Finset (Finset ι)} {X Y : Finset ι} :
    IsPair 𝒜 s(X, Y) ↔ X ≠ Y ∧ X ∈ 𝒜 ∧ Y ∈ 𝒜 := by
  simp [IsPair, Sym2.mk_isDiag_iff]

theorem exists_isPair_of_two_le {𝒜 : Finset (Finset ι)} (h : 2 ≤ 𝒜.card) : ∃ p, IsPair 𝒜 p := by
  obtain ⟨X, hX, Y, hY, hXY⟩ := Finset.one_lt_card.1 h
  exact ⟨s(X, Y), isPair_mk_iff.2 ⟨hXY, hX, hY⟩⟩

theorem Valid.mergeBlocks {𝒜 : Finset (Finset ι)} (h𝒜 : Valid 𝒜) {X Y : Finset ι} (hX : X ∈ 𝒜)
    (hY : Y ∈ 𝒜) (_hXY : X ≠ Y) : Valid (mergeBlocks 𝒜 X Y) := by
  have hmem : ∀ Z, Z ∈ PhyloLean.mergeBlocks 𝒜 X Y ↔ Z = X ∪ Y ∨ (Z ≠ Y ∧ Z ≠ X ∧ Z ∈ 𝒜) := by
    intro Z; simp [PhyloLean.mergeBlocks]
  refine ⟨fun Z hZ => ?_, fun Z hZ Z' hZ' hne => ?_, fun i => ?_⟩
  · rcases (hmem Z).1 hZ with rfl | ⟨-, -, h⟩
    · exact (h𝒜.nonempty X hX).mono Finset.subset_union_left
    · exact h𝒜.nonempty Z h
  · rcases (hmem Z).1 hZ with rfl | ⟨hZY, hZX, hZm⟩ <;>
      rcases (hmem Z').1 hZ' with rfl | ⟨hZ'Y, hZ'X, hZ'm⟩
    · exact absurd rfl hne
    · rw [Finset.disjoint_union_left]
      exact ⟨h𝒜.disjoint X hX Z' hZ'm (Ne.symm hZ'X), h𝒜.disjoint Y hY Z' hZ'm (Ne.symm hZ'Y)⟩
    · rw [Finset.disjoint_union_right]
      exact ⟨h𝒜.disjoint Z hZm X hX hZX, h𝒜.disjoint Z hZm Y hY hZY⟩
    · exact h𝒜.disjoint Z hZm Z' hZ'm hne
  · obtain ⟨Z, hZ, hi⟩ := h𝒜.cover i
    by_cases h1 : Z = X
    · exact ⟨X ∪ Y, (hmem _).2 (Or.inl rfl), Finset.mem_union_left _ (h1 ▸ hi)⟩
    by_cases h2 : Z = Y
    · exact ⟨X ∪ Y, (hmem _).2 (Or.inl rfl), Finset.mem_union_right _ (h2 ▸ hi)⟩
    · exact ⟨Z, (hmem _).2 (Or.inr ⟨h2, h1, hZ⟩), hi⟩

theorem card_mergeBlocks {𝒜 : Finset (Finset ι)} (h𝒜 : Valid 𝒜) {X Y : Finset ι} (hX : X ∈ 𝒜)
    (hY : Y ∈ 𝒜) (hXY : X ≠ Y) : (mergeBlocks 𝒜 X Y).card + 1 = 𝒜.card := by
  have hnot : X ∪ Y ∉ (𝒜.erase X).erase Y := by
    intro hmem
    have h1 : X ∪ Y ∈ 𝒜 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    have h2 : X ∪ Y ≠ X := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem)
    have hd := h𝒜.disjoint (X ∪ Y) h1 X hX h2
    have hXne := h𝒜.nonempty X hX
    obtain ⟨i, hi⟩ := hXne
    exact Finset.disjoint_left.1 hd (Finset.mem_union_left _ hi) hi
  unfold mergeBlocks
  rw [Finset.card_insert_of_notMem hnot,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hXY, hY⟩),
    Finset.card_erase_of_mem hX]
  have : 2 ≤ 𝒜.card := Finset.one_lt_card.2 ⟨X, hX, Y, hY, hXY⟩
  omega

/-- The form of the step when there are at least two blocks. -/
theorem step_eq (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (hpair : ∃ p, IsPair 𝒜 p)
    (E : Sym2 (Finset ι) → ℝ) :
    ∃ X Y : Finset ι, X ∈ 𝒜 ∧ Y ∈ 𝒜 ∧ X ≠ Y ∧
      firstPair Λ 𝒜 T t₀ E = (ring Λ (max (birth T X t₀) (birth T Y t₀)) (E s(X, Y)), s(X, Y)) ∧
      step Λ 𝒜 T t₀ E = (mergeBlocks 𝒜 X Y,
        mergeGen T (ring Λ (max (birth T X t₀) (birth T Y t₀)) (E s(X, Y))) X Y,
        ring Λ (max (birth T X t₀) (birth T Y t₀)) (E s(X, Y))) := by
  have hspec := firstAlarm_spec (IsPair 𝒜) (pairRing Λ T t₀ E) Finset.univ.toList s(∅, ∅)
    (not_isPair_diag 𝒜 ∅)
  have hok : IsPair 𝒜 (firstPair Λ 𝒜 T t₀ E).2 := by
    obtain ⟨p, hp⟩ := hpair
    exact hspec.1.2 ⟨p, by simp, hp⟩
  obtain ⟨-, hval, -⟩ := hspec.2.1 hok
  have hstep : step Λ 𝒜 T t₀ E
      = mergeState 𝒜 T (firstPair Λ 𝒜 T t₀ E).1 (firstPair Λ 𝒜 T t₀ E).2 := by
    unfold step; rw [if_pos hok]
  have hval' : (firstPair Λ 𝒜 T t₀ E).1 = pairRing Λ T t₀ E (firstPair Λ 𝒜 T t₀ E).2 := hval
  revert hok hstep hval'
  generalize hfp : firstPair Λ 𝒜 T t₀ E = fp
  obtain ⟨σ, p⟩ := fp
  induction p using Sym2.ind with
  | _ X Y =>
    intro hok hstep hval'
    obtain ⟨hne, hX, hY⟩ := isPair_mk_iff.1 hok
    simp only [pairRing, pairStart_mk] at hval'
    subst hval'
    exact ⟨X, Y, hX, hY, hne, rfl, by rw [hstep]; rfl⟩

end PhyloLean
