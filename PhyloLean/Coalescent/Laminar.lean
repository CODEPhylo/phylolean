import PhyloLean.Cites
import PhyloLean.Coalescent.Prior

/-!
# The subtrees of a matrix form a laminar family

For any matrix `G`, two clusters are nested or disjoint, so the proper nonempty clusters number at
most `2n - 2`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Laminar

variable {α : Type*} [DecidableEq α]

/-- A laminar family: any two members are nested or disjoint. -/
def Lam (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

theorem collide_unique {F : Finset (Finset α)} (hL : Lam F) {x : α} {B₁ B₂ : Finset α}
    (h1 : B₁.Nonempty) (hx2 : x ∉ B₂) (hi1 : insert x B₁ ∈ F) (h2 : B₂ ∈ F)
    (hsub : B₁ ⊆ B₂) : B₂ ⊆ B₁ := by
  obtain ⟨a, ha⟩ := h1
  rcases hL _ hi1 _ h2 with h | h | h
  · exact absurd (h (mem_insert_self x B₁)) hx2
  · intro b hb
    rcases mem_insert.1 (h hb) with rfl | hb'
    · exact absurd hb hx2
    · exact hb'
  · exact (disjoint_left.1 h (mem_insert_of_mem ha) (hsub ha)).elim

/-- A laminar family of nonempty subsets of `S` has at most `2 |S| - 1` members. -/
theorem card_le : ∀ (n : ℕ) (S : Finset α) (F : Finset (Finset α)), S.card = n →
    (∀ A ∈ F, A.Nonempty ∧ A ⊆ S) → Lam F → F.card ≤ 2 * S.card - 1 := by
  intro n
  induction n with
  | zero =>
    intro S F hS hF _
    have : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      obtain ⟨⟨a, ha⟩, hsub⟩ := hF A hA
      rw [Finset.card_eq_zero] at hS
      have := hsub ha
      rw [hS] at this
      simp at this
    rw [this]; simp
  | succ m ih =>
    intro S F hS hF hL
    obtain ⟨x, hx⟩ : S.Nonempty := by rw [← Finset.card_pos]; omega
    by_cases hm : m = 0
    · have hsub : F ⊆ {S} := by
        intro A hA
        obtain ⟨hne, hAS⟩ := hF A hA
        rw [mem_singleton]
        exact Finset.eq_of_subset_of_card_le hAS (by have := hne.card_pos; omega)
      have := Finset.card_le_card hsub
      rw [card_singleton] at this
      omega
    · set F' := F.erase {x} with hF'
      set D := F'.filter (fun B => x ∉ B ∧ insert x B ∈ F') with hD
      set I := F'.image (fun B => B.erase x) with hI
      have hF'mem : ∀ B ∈ F', B ∈ F ∧ B ≠ {x} := fun B hB =>
        ⟨mem_of_mem_erase hB, ne_of_mem_erase hB⟩
      have hIcard : I.card ≤ 2 * (S.erase x).card - 1 := by
        refine ih (S.erase x) I (by rw [card_erase_of_mem hx]; omega) ?_ ?_
        · intro A hA
          obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
          obtain ⟨hBF, hBx⟩ := hF'mem B hB
          obtain ⟨hne, hBS⟩ := hF B hBF
          refine ⟨?_, Finset.erase_subset_erase x hBS⟩
          rw [Finset.nonempty_iff_ne_empty]
          intro he
          apply hBx
          rw [Finset.erase_eq_empty_iff] at he
          rcases he with he | he
          · exact absurd he hne.ne_empty
          · exact he
        · intro A hA B hB
          obtain ⟨A', hA', rfl⟩ := mem_image.1 hA
          obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
          rcases hL A' (hF'mem A' hA').1 B' (hF'mem B' hB').1 with h | h | h
          · exact Or.inl (erase_subset_erase x h)
          · exact Or.inr (Or.inl (erase_subset_erase x h))
          · exact Or.inr (Or.inr (h.mono (erase_subset _ _) (erase_subset _ _)))
      have hDcard : D.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro B₁ h1 B₂ h2
        rw [hD, mem_filter] at h1 h2
        obtain ⟨h1F, h1x, h1i⟩ := h1
        obtain ⟨h2F, h2x, h2i⟩ := h2
        have n1 := (hF B₁ (hF'mem _ h1F).1).1
        have n2 := (hF B₂ (hF'mem _ h2F).1).1
        have key : B₁ ⊆ B₂ ∨ B₂ ⊆ B₁ := by
          rcases hL _ (hF'mem _ h1i).1 _ (hF'mem _ h2i).1 with h | h | h
          · left; intro a ha
            rcases mem_insert.1 (h (mem_insert_of_mem ha)) with rfl | h'
            · exact absurd ha h1x
            · exact h'
          · right; intro a ha
            rcases mem_insert.1 (h (mem_insert_of_mem ha)) with rfl | h'
            · exact absurd ha h2x
            · exact h'
          · exact (disjoint_left.1 h (mem_insert_self _ _) (mem_insert_self _ _)).elim
        rcases key with h | h
        · exact Subset.antisymm h
            (collide_unique hL n1 h2x (hF'mem _ h1i).1 (hF'mem _ h2F).1 h)
        · exact Subset.antisymm
            (collide_unique hL n2 h1x (hF'mem _ h2i).1 (hF'mem _ h1F).1 h) h
      have hinj : Set.InjOn (fun B : Finset α => B.erase x) ↑(F' \ D) := by
        intro A hA B hB hAB
        have hA' : A ∈ F' ∧ A ∉ D := by simpa using hA
        have hB' : B ∈ F' ∧ B ∉ D := by simpa using hB
        have hAB' : A.erase x = B.erase x := hAB
        by_cases ha : x ∈ A <;> by_cases hb : x ∈ B
        · calc A = insert x (A.erase x) := (insert_erase ha).symm
            _ = insert x (B.erase x) := by rw [hAB']
            _ = B := insert_erase hb
        · exfalso
          apply hB'.2
          rw [hD, mem_filter]
          refine ⟨hB'.1, hb, ?_⟩
          have : insert x B = A := by
            calc insert x B = insert x (B.erase x) := by rw [erase_eq_of_notMem hb]
              _ = insert x (A.erase x) := by rw [hAB']
              _ = A := insert_erase ha
          rw [this]; exact hA'.1
        · exfalso
          apply hA'.2
          rw [hD, mem_filter]
          refine ⟨hA'.1, ha, ?_⟩
          have : insert x A = B := by
            calc insert x A = insert x (A.erase x) := by rw [erase_eq_of_notMem ha]
              _ = insert x (B.erase x) := by rw [hAB']
              _ = B := insert_erase hb
          rw [this]; exact hB'.1
        · rw [erase_eq_of_notMem ha, erase_eq_of_notMem hb] at hAB'
          exact hAB'
      have h1 : (F' \ D).card ≤ I.card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact card_le_card (image_subset_image sdiff_subset)
      have h2 : (F' \ D).card + D.card = F'.card :=
        card_sdiff_add_card_eq_card (filter_subset _ _)
      have h3 : F.card - 1 ≤ F'.card := Finset.pred_card_le_card_erase
      have h4 : (S.erase x).card = m := by rw [card_erase_of_mem hx]; omega
      omega

/-- Two clusters of any matrix are nested or disjoint. -/
theorem cluster_nested {G : Gen ι} {B B' : Finset ι} (h : IsCluster univ G B)
    (h' : IsCluster univ G B') : B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B' := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨j, hj, hj'⟩ := Finset.not_subset.1 h1
  obtain ⟨k, hk', hk⟩ := Finset.not_subset.1 h2
  obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.1 h3
  have a := h i hi j hj i hi k (by simp [hk])
  have b := h' i hi' k hk' i hi' j (by simp [hj'])
  exact lt_asymm a b

end Laminar

open Classical in
/-- For any matrix, at most `2n - 2` proper nonempty sets of tips are clusters. -/
@[cites buneman1971 semple2003
  "a rooted tree is its set of clusters, a laminar family (hierarchy) with `2n - 1` members"
  with PhyloLean.Laminar.Lam]
theorem card_clusters_le (G : Gen ι) :
    ((properSets ι).filter fun B => IsCluster Finset.univ G B).card ≤ 2 * Fintype.card ι - 2 := by
  set C := (properSets ι).filter fun B => IsCluster Finset.univ G B with hC
  have hmem : ∀ B ∈ C, B.Nonempty ∧ B ≠ univ ∧ IsCluster univ G B := by
    intro B hB
    rw [hC, mem_filter, properSets, mem_filter] at hB
    exact ⟨hB.1.2.1, hB.1.2.2, hB.2⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : C = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro B hB
      obtain ⟨i, _⟩ := (hmem B hB).1
      exact hι.elim i
    rw [this]; simp
  · have hu : (univ : Finset ι) ∉ C := fun h => (hmem _ h).2.1 rfl
    have key : (insert univ C).card ≤ 2 * (univ : Finset ι).card - 1 := by
      refine Laminar.card_le _ univ (insert univ C) rfl ?_ ?_
      · intro A hA
        rcases mem_insert.1 hA with rfl | hA
        · exact ⟨univ_nonempty, subset_univ _⟩
        · exact ⟨(hmem A hA).1, subset_univ _⟩
      · intro A hA B hB
        rcases mem_insert.1 hB with rfl | hB
        · exact Or.inl (subset_univ _)
        rcases mem_insert.1 hA with rfl | hA
        · exact Or.inr (Or.inl (subset_univ _))
        exact Laminar.cluster_nested (hmem A hA).2.2 (hmem B hB).2.2
    rw [card_insert_of_notMem hu, card_univ] at key
    omega

end PhyloLean
