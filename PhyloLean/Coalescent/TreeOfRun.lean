import PhyloLean.Coalescent.History
import PhyloLean.Coalescent.Singletons
import PhyloLean.TimeTree.Ranked

/-!
# The run of the coalescent is a time-tree

Deterministic, for clocks that are all positive: the finished run from the single tips is the
matrix of a time-tree with distinct node heights, and the interior vertex of rank `j` of its
ranked tree is the lineage made by the `j`-th merge.

| Object | Meaning |
|---|---|
| `TreeOfRun.Forest 𝒜 T t₀ F` | `F` gives every block of `𝒜` a time-tree with that tip set and the entries of `T`, all node heights distinct and at most `t₀` |
| `TreeOfRun.exists_tree` | from a state with such a forest, the finished run is the matrix of one tree, and the later merges get the later ranks |
| `isHistory_history` | the history of the run from the single tips is a possible history of full length |
| `exists_timeTree_run` | the finished run from the single tips is the matrix of a time-tree with distinct heights, whose ranked clusters are the merges in order |
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace TreeOfRun

/-- The height of the root of a well-formed tree is one of the entries of its matrix. -/
theorem exists_height_entry {o : OrientedTimeTree ι} (ho : o.WellFormed) :
    ∃ a ∈ o.tips, ∃ b ∈ o.tips, o.toGen a b = o.height := by
  cases o with
  | leaf i t => exact ⟨i, by simp, i, by simp, OrientedTimeTree.toGen_leaf i t⟩
  | node h l r =>
    obtain ⟨a, ha⟩ := l.tips_nonempty
    obtain ⟨b, hb⟩ := r.tips_nonempty
    exact ⟨a, by simp [ha], b, by simp [hb], OrientedTimeTree.toGen_node_cross h ho.1 ha hb⟩

theorem mem_mergeBlocks_iff {𝒜 : Finset (Finset ι)} {X Y Z : Finset ι} :
    Z ∈ mergeBlocks 𝒜 X Y ↔ Z = X ∪ Y ∨ (Z ≠ Y ∧ Z ≠ X ∧ Z ∈ 𝒜) := by
  simp [mergeBlocks]

/-- The union of two distinct blocks is not a block. -/
theorem union_notMem {𝒜 : Finset (Finset ι)} (hV : Valid 𝒜) {X Y : Finset ι} (hX : X ∈ 𝒜)
    (hY : Y ∈ 𝒜) (hXY : X ≠ Y) : X ∪ Y ∉ 𝒜 := by
  intro h
  have hd := hV.disjoint X hX Y hY hXY
  by_cases e : X ∪ Y = X
  · obtain ⟨j, hj⟩ := hV.nonempty Y hY
    have : j ∈ X := e ▸ Finset.mem_union_right X hj
    exact Finset.disjoint_left.1 hd this hj
  · obtain ⟨i, hi⟩ := hV.nonempty X hX
    exact Finset.disjoint_left.1 (hV.disjoint _ h X hX e) (Finset.mem_union_left Y hi) hi

/-- A union over the blocks after a merge, when the merged block carries the two old values and
one new element. -/
theorem biUnion_merge {β : Type*} [DecidableEq β] {𝒜 : Finset (Finset ι)} {X Y : Finset ι}
    (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (g g' : Finset ι → Finset β) (c : β)
    (hU : g' (X ∪ Y) = insert c (g X ∪ g Y)) (hZ : ∀ Z ∈ 𝒜, g' Z = g Z) :
    (mergeBlocks 𝒜 X Y).biUnion g' = insert c (𝒜.biUnion g) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_insert]
  constructor
  · rintro ⟨Z, hZ', hx⟩
    rcases mem_mergeBlocks_iff.1 hZ' with rfl | ⟨-, -, hZm⟩
    · rw [hU, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr ⟨X, hX, hx⟩
      · exact Or.inr ⟨Y, hY, hx⟩
    · rw [hZ Z hZm] at hx
      exact Or.inr ⟨Z, hZm, hx⟩
  · rintro (rfl | ⟨Z, hZm, hx⟩)
    · exact ⟨X ∪ Y, mem_mergeBlocks_iff.2 (Or.inl rfl), by rw [hU]; exact Finset.mem_insert_self _ _⟩
    · by_cases h1 : Z = X
      · subst h1
        exact ⟨Z ∪ Y, mem_mergeBlocks_iff.2 (Or.inl rfl), by
          rw [hU]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)⟩
      by_cases h2 : Z = Y
      · subst h2
        exact ⟨X ∪ Z, mem_mergeBlocks_iff.2 (Or.inl rfl), by
          rw [hU]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)⟩
      · exact ⟨Z, mem_mergeBlocks_iff.2 (Or.inr ⟨h2, h1, hZm⟩), by rw [hZ Z hZm]; exact hx⟩

/-- A forest for the state `(𝒜, T, t₀)`: every block has a well-formed tree with that tip set and
the entries of `T`; node heights are distinct, within and between trees, and at most `t₀`. -/
structure Forest (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (F : Finset ι → OrientedTimeTree ι) : Prop where
  wf : ∀ Z ∈ 𝒜, (F Z).WellFormed
  tips : ∀ Z ∈ 𝒜, (F Z).tips = Z
  gen : ∀ Z ∈ 𝒜, ∀ a ∈ Z, ∀ b ∈ Z, (F Z).toGen a b = T a b
  distinct : ∀ Z ∈ 𝒜, (F Z).DistinctHeights
  disj : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → Disjoint (F Z).nodeHeights (F Z').nodeHeights
  le : ∀ Z ∈ 𝒜, ∀ x ∈ (F Z).nodeHeights, x ≤ t₀

/-- The node heights of a forest. -/
noncomputable def oldH (𝒜 : Finset (Finset ι)) (F : Finset ι → OrientedTimeTree ι) : Finset ℝ :=
  𝒜.biUnion fun Z => (F Z).nodeHeights

/-- The interior nodes of a forest, with their heights. -/
noncomputable def oldC (𝒜 : Finset (Finset ι)) (F : Finset ι → OrientedTimeTree ι) :
    Finset (Finset ι × ℝ) :=
  𝒜.biUnion fun Z => (F Z).nodeClusters

/-- The history of a run from a valid state is a possible history of full length. -/
theorem isHistory_aux (Λ : ℝ ≃o ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Fin k → Sym2 (Finset ι) → ℝ), Valid 𝒜 → 𝒜.card = k + 1 →
    IsHistory 𝒜 (history Λ k 𝒜 T t₀ E) ∧ (history Λ k 𝒜 T t₀ E).length = k := by
  intro k
  induction k with
  | zero => intro 𝒜 T t₀ E _ _; exact ⟨trivial, rfl⟩
  | succ k ih =>
    intro 𝒜 T t₀ E hV hc
    obtain ⟨X, Y, hX, hY, hXY, hfp, hstep⟩ :=
      step_eq Λ 𝒜 T t₀ (exists_isPair_of_two_le (by omega)) (E 0)
    have hcard := card_mergeBlocks hV hX hY hXY
    set σ := ring Λ (max (birth T X t₀) (birth T Y t₀)) (E 0 s(X, Y)) with hσ
    have hrec := ih (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ (fun i => E i.succ)
      (hV.mergeBlocks hX hY hXY) (by omega)
    have hh : history Λ (k + 1) 𝒜 T t₀ E
        = s(X, Y) :: history Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ fun i => E i.succ := by
      change (firstPair Λ 𝒜 T t₀ (E 0)).2 :: history Λ k (step Λ 𝒜 T t₀ (E 0)).1
        (step Λ 𝒜 T t₀ (E 0)).2.1 (step Λ 𝒜 T t₀ (E 0)).2.2 (fun i => E i.succ) = _
      rw [hfp, hstep]
    rw [hh]
    exact ⟨⟨isPair_mk_iff.2 ⟨hXY, hX, hY⟩, hrec.1⟩, by simp [hrec.2]⟩

/-- From a state with a forest, with positive clocks, the finished run is the matrix of one
well-formed tree with distinct node heights. Its node heights are those of the forest and later
ones, and the `j`-th merge still to come gives the interior node whose rank is `j` more than the
number of nodes of the forest. -/
theorem exists_tree {Λ : ℝ ≃o ℝ} : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (F : Finset ι → OrientedTimeTree ι) (E : Fin k → Sym2 (Finset ι) → ℝ), Valid 𝒜 →
    𝒜.card = k + 1 → Forest 𝒜 T t₀ F → (∀ i p, 0 < E i p) →
    ∃ o : OrientedTimeTree ι, o.WellFormed ∧ o.tips = Finset.univ ∧
      o.toGen = run Λ k 𝒜 T t₀ E ∧ o.DistinctHeights ∧ oldH 𝒜 F ⊆ o.nodeHeights ∧
      (∀ x ∈ o.nodeHeights, x ∈ oldH 𝒜 F ∨ t₀ < x) ∧
      o.nodeClusters.image (fun p => (p.1, rankIn o.nodeHeights p.2))
        = (oldC 𝒜 F).image (fun p => (p.1, rankIn o.nodeHeights p.2)) ∪
          (((history Λ k 𝒜 T t₀ E).zipIdx (oldH 𝒜 F).card).map
            fun q => (pairUnion q.1, q.2)).toFinset := by
  intro k
  induction k with
  | zero =>
    intro 𝒜 T t₀ F E hV hc hF hE
    obtain ⟨Z, rfl⟩ := Finset.card_eq_one.1 hc
    have hZ : Z = Finset.univ := Finset.eq_univ_of_forall fun i => by
      obtain ⟨Z', hZ', hi⟩ := hV.cover i
      rw [Finset.mem_singleton] at hZ'
      exact hZ' ▸ hi
    have hm : Z ∈ ({Z} : Finset (Finset ι)) := Finset.mem_singleton_self Z
    refine ⟨F Z, hF.wf Z hm, (hF.tips Z hm).trans hZ, ?_, hF.distinct Z hm, ?_, ?_, ?_⟩
    · funext a b
      exact hF.gen Z hm a (hZ ▸ Finset.mem_univ a) b (hZ ▸ Finset.mem_univ b)
    · simp [oldH]
    · intro x hx; left; simpa [oldH] using hx
    · simp [oldC, history]
  | succ k ih =>
    intro 𝒜 T t₀ F E hV hc hF hE
    obtain ⟨X, Y, hX, hY, hXY, hfp, hstep⟩ :=
      step_eq Λ 𝒜 T t₀ (exists_isPair_of_two_le (by omega)) (E 0)
    have hcard := card_mergeBlocks hV hX hY hXY
    set σ := ring Λ (max (birth T X t₀) (birth T Y t₀)) (E 0 s(X, Y)) with hσ
    have hpos : max (birth T X t₀) (birth T Y t₀) < σ := lt_ring Λ _ (hE 0 _)
    have hσX : birth T X t₀ < σ := lt_of_le_of_lt (le_max_left _ _) hpos
    have hσY : birth T Y t₀ < σ := lt_of_le_of_lt (le_max_right _ _) hpos
    have ht₀σ : t₀ < σ := lt_of_le_of_lt (le_birth T X t₀) hσX
    have hdXY : Disjoint X Y := hV.disjoint X hX Y hY hXY
    have hUnot := union_notMem hV hX hY hXY
    have hhX : (F X).height < σ := by
      obtain ⟨a, ha, b, hb, hab⟩ := exists_height_entry (hF.wf X hX)
      rw [hF.tips X hX] at ha hb
      rw [← hab, hF.gen X hX a ha b hb]
      exact lt_of_le_of_lt (le_birth_of_mem T t₀ ha hb) hσX
    have hhY : (F Y).height < σ := by
      obtain ⟨a, ha, b, hb, hab⟩ := exists_height_entry (hF.wf Y hY)
      rw [hF.tips Y hY] at ha hb
      rw [← hab, hF.gen Y hY a ha b hb]
      exact lt_of_le_of_lt (le_birth_of_mem T t₀ ha hb) hσY
    set new : OrientedTimeTree ι := OrientedTimeTree.node σ (F X) (F Y) with hnew
    set F' : Finset ι → OrientedTimeTree ι := Function.update F (X ∪ Y) new with hF'def
    have hF'U : F' (X ∪ Y) = new := Function.update_self _ _ _
    have hF'Z : ∀ Z ∈ 𝒜, F' Z = F Z := fun Z hZ =>
      Function.update_of_ne (by rintro rfl; exact hUnot hZ) _ _
    have hdT : Disjoint (F X).tips (F Y).tips := by
      rw [hF.tips X hX, hF.tips Y hY]; exact hdXY
    have hσnot : ∀ Z ∈ 𝒜, σ ∉ (F Z).nodeHeights := fun Z hZ h =>
      absurd (hF.le Z hZ σ h) (not_le.2 ht₀σ)
    have hnewH : new.nodeHeights = insert σ ((F X).nodeHeights ∪ (F Y).nodeHeights) := rfl
    have hnewC : new.nodeClusters
        = insert (X ∪ Y, σ) ((F X).nodeClusters ∪ (F Y).nodeClusters) := by
      change insert ((F X).tips ∪ (F Y).tips, σ) _ = _
      rw [hF.tips X hX, hF.tips Y hY]
    have hnotX : ∀ Z ∈ 𝒜, Z ≠ X → ∀ a ∈ Z, a ∉ X := fun Z hZ hne a ha hx =>
      Finset.disjoint_left.1 (hV.disjoint Z hZ X hX hne) ha hx
    have hnotY : ∀ Z ∈ 𝒜, Z ≠ Y → ∀ a ∈ Z, a ∉ Y := fun Z hZ hne a ha hx =>
      Finset.disjoint_left.1 (hV.disjoint Z hZ Y hY hne) ha hx
    have hFor : Forest (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ F' := by
      refine ⟨fun Z hZ' => ?_, fun Z hZ' => ?_, fun Z hZ' a ha b hb => ?_, fun Z hZ' => ?_,
        fun Z hZ' Z' hZ'' hne => ?_, fun Z hZ' x hx => ?_⟩
      · rcases mem_mergeBlocks_iff.1 hZ' with rfl | ⟨-, -, hZ⟩
        · rw [hF'U]
          exact ⟨hdT, hhX, hhY, hF.wf X hX, hF.wf Y hY⟩
        · rw [hF'Z Z hZ]; exact hF.wf Z hZ
      · rcases mem_mergeBlocks_iff.1 hZ' with rfl | ⟨-, -, hZ⟩
        · rw [hF'U]
          change (F X).tips ∪ (F Y).tips = _
          rw [hF.tips X hX, hF.tips Y hY]
        · rw [hF'Z Z hZ]; exact hF.tips Z hZ
      · rcases mem_mergeBlocks_iff.1 hZ' with rfl | ⟨hZY, hZX, hZ⟩
        · rw [hF'U]
          rcases Finset.mem_union.1 ha with haX | haY <;> rcases Finset.mem_union.1 hb with hbX | hbY
          · have haY : a ∉ Y := fun h => Finset.disjoint_left.1 hdXY haX h
            have hbY : b ∉ Y := fun h => Finset.disjoint_left.1 hdXY hbX h
            rw [hnew, OrientedTimeTree.toGen_node_left σ (F Y)
              (by rw [hF.tips X hX]; exact haX) (by rw [hF.tips X hX]; exact hbX),
              hF.gen X hX a haX b hbX]
            simp [mergeGen, haY, hbY]
          · rw [hnew, OrientedTimeTree.toGen_node_cross σ hdT
              (by rw [hF.tips X hX]; exact haX) (by rw [hF.tips Y hY]; exact hbY)]
            simp [mergeGen, haX, hbY]
          · rw [hnew, OrientedTimeTree.toGen_node_cross' σ hdT
              (by rw [hF.tips Y hY]; exact haY) (by rw [hF.tips X hX]; exact hbX)]
            simp [mergeGen, haY, hbX]
          · have haX : a ∉ X := fun h => Finset.disjoint_left.1 hdXY h haY
            have hbX : b ∉ X := fun h => Finset.disjoint_left.1 hdXY h hbY
            rw [hnew, OrientedTimeTree.toGen_node_right σ hdT
              (by rw [hF.tips Y hY]; exact haY) (by rw [hF.tips Y hY]; exact hbY),
              hF.gen Y hY a haY b hbY]
            simp [mergeGen, haX, hbX]
        · rw [hF'Z Z hZ, hF.gen Z hZ a ha b hb]
          have h1 := hnotX Z hZ hZX a ha
          have h2 := hnotY Z hZ hZY a ha
          simp [mergeGen, h1, h2]
      · rcases mem_mergeBlocks_iff.1 hZ' with rfl | ⟨-, -, hZ⟩
        · rw [hF'U]
          exact ⟨hσnot X hX, hσnot Y hY, hF.disj X hX Y hY hXY, hF.distinct X hX,
            hF.distinct Y hY⟩
        · rw [hF'Z Z hZ]; exact hF.distinct Z hZ
      · have key : ∀ Z ∈ 𝒜, Z ≠ X → Z ≠ Y → Disjoint new.nodeHeights (F Z).nodeHeights := by
          intro Z hZ hZX hZY
          rw [hnewH, Finset.disjoint_insert_left, Finset.disjoint_union_left]
          exact ⟨hσnot Z hZ, hF.disj X hX Z hZ (Ne.symm hZX), hF.disj Y hY Z hZ (Ne.symm hZY)⟩
        rcases mem_mergeBlocks_iff.1 hZ' with rfl | ⟨hZY, hZX, hZ⟩ <;>
          rcases mem_mergeBlocks_iff.1 hZ'' with rfl | ⟨hZ'Y, hZ'X, hZ2⟩
        · exact absurd rfl hne
        · rw [hF'U, hF'Z Z' hZ2]; exact key Z' hZ2 hZ'X hZ'Y
        · rw [hF'U, hF'Z Z hZ]; exact (key Z hZ hZX hZY).symm
        · rw [hF'Z Z hZ, hF'Z Z' hZ2]; exact hF.disj Z hZ Z' hZ2 hne
      · rcases mem_mergeBlocks_iff.1 hZ' with rfl | ⟨-, -, hZ⟩
        · rw [hF'U, hnewH, Finset.mem_insert, Finset.mem_union] at hx
          rcases hx with rfl | hx | hx
          · exact le_rfl
          · exact (hF.le X hX x hx).trans ht₀σ.le
          · exact (hF.le Y hY x hx).trans ht₀σ.le
        · rw [hF'Z Z hZ] at hx
          exact (hF.le Z hZ x hx).trans ht₀σ.le
    have hH' : oldH (mergeBlocks 𝒜 X Y) F' = insert σ (oldH 𝒜 F) :=
      biUnion_merge hX hY (fun Z => (F Z).nodeHeights) (fun Z => (F' Z).nodeHeights) σ
        (by rw [hF'U, hnewH])
        (fun Z hZ => by rw [hF'Z Z hZ])
    have hC' : oldC (mergeBlocks 𝒜 X Y) F' = insert (X ∪ Y, σ) (oldC 𝒜 F) :=
      biUnion_merge hX hY (fun Z => (F Z).nodeClusters) (fun Z => (F' Z).nodeClusters) (X ∪ Y, σ)
        (by rw [hF'U, hnewC])
        (fun Z hZ => by rw [hF'Z Z hZ])
    have hσold : σ ∉ oldH 𝒜 F := by
      intro h
      obtain ⟨Z, hZ, hx⟩ := Finset.mem_biUnion.1 h
      exact hσnot Z hZ hx
    have holdle : ∀ x ∈ oldH 𝒜 F, x ≤ t₀ := by
      intro x h
      obtain ⟨Z, hZ, hx⟩ := Finset.mem_biUnion.1 h
      exact hF.le Z hZ x hx
    obtain ⟨o, hwf, htips, hgen, hdist, hsub, hnewo, hC⟩ :=
      ih (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ F' (fun i => E i.succ)
        (hV.mergeBlocks hX hY hXY) (by omega) hFor (fun i p => hE i.succ p)
    have hrun : run Λ (k + 1) 𝒜 T t₀ E
        = run Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ fun i => E i.succ := by
      change run Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1
        (step Λ 𝒜 T t₀ (E 0)).2.2 (fun i => E i.succ) = _
      rw [hstep]
    have hh : history Λ (k + 1) 𝒜 T t₀ E
        = s(X, Y) :: history Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ fun i => E i.succ := by
      change (firstPair Λ 𝒜 T t₀ (E 0)).2 :: history Λ k (step Λ 𝒜 T t₀ (E 0)).1
        (step Λ 𝒜 T t₀ (E 0)).2.1 (step Λ 𝒜 T t₀ (E 0)).2.2 (fun i => E i.succ) = _
      rw [hfp, hstep]
    have hsub' : oldH 𝒜 F ⊆ o.nodeHeights := fun x hx =>
      hsub (by rw [hH']; exact Finset.mem_insert_of_mem hx)
    have hrank : rankIn o.nodeHeights σ = (oldH 𝒜 F).card := by
      unfold rankIn
      congr 1
      ext x
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩
        rcases hnewo x hx with h | h
        · rw [hH', Finset.mem_insert] at h
          rcases h with rfl | h
          · exact absurd hlt (lt_irrefl _)
          · exact h
        · exact absurd hlt (not_lt.2 h.le)
      · intro hx
        exact ⟨hsub' hx, lt_of_le_of_lt (holdle x hx) ht₀σ⟩
    refine ⟨o, hwf, htips, hgen.trans hrun.symm, hdist, hsub', ?_, ?_⟩
    · intro x hx
      rcases hnewo x hx with h | h
      · rw [hH', Finset.mem_insert] at h
        rcases h with rfl | h
        · exact Or.inr ht₀σ
        · exact Or.inl h
      · exact Or.inr (ht₀σ.trans h)
    · rw [hC, hC', hH', hh, Finset.card_insert_of_notMem hσold, Finset.image_insert,
        List.zipIdx_cons, List.map_cons, List.toFinset_cons, Finset.insert_union,
        Finset.union_insert]
      simp only [hrank, pairUnion_mk]

end TreeOfRun

/-! ### The run from the single tips -/

/-- The history of a run from a valid state with `k + 1` blocks is a possible history of length
`k`, whatever the clocks. -/
theorem isHistory_history_of_valid (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Fin k → Sym2 (Finset ι) → ℝ) (hV : Valid 𝒜) (hc : 𝒜.card = k + 1) :
    IsHistory 𝒜 (history Λ k 𝒜 T t₀ E) ∧ (history Λ k 𝒜 T t₀ E).length = k :=
  TreeOfRun.isHistory_aux Λ k 𝒜 T t₀ E hV hc

/-- With positive clocks the history of the run from the single tips is a possible history of full
length. (Positivity is not needed for this; it is kept so the statement sits beside
`exists_timeTree_run`.) -/
theorem isHistory_history {Λ : ℝ ≃o ℝ} (s : ι → ℝ) (t₀ : ℝ) (hn : 1 ≤ Fintype.card ι)
    (E : Fin (Fintype.card ι - 1) → Sym2 (Finset ι) → ℝ) (hE : ∀ i p, 0 < E i p) :
    IsHistory (singletons ι) (history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E) ∧
    (history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E).length
      = Fintype.card ι - 1 :=
  isHistory_history_of_valid Λ _ _ _ _ E valid_singletons (by rw [card_singletons_eq]; omega)

open Classical in
/-- The forest at the start: every tip on its own, at its sampling time. -/
noncomputable def leafForest (s : ι → ℝ) (i₀ : ι) (Z : Finset ι) : OrientedTimeTree ι :=
  if h : ∃ i, Z = {i} then OrientedTimeTree.leaf h.choose (s h.choose)
  else OrientedTimeTree.leaf i₀ 0

theorem leafForest_singleton (s : ι → ℝ) (i₀ i : ι) :
    leafForest s i₀ {i} = OrientedTimeTree.leaf i (s i) := by
  unfold leafForest
  rw [dif_pos ⟨i, rfl⟩]
  generalize_proofs h
  have e := Finset.singleton_injective h.choose_spec
  rw [← e]

theorem forest_singletons (s : ι → ℝ) (t₀ : ℝ) (i₀ : ι) :
    TreeOfRun.Forest (singletons ι) (startGen s) t₀ (leafForest s i₀) := by
  refine ⟨fun Z hZ => ?_, fun Z hZ => ?_, fun Z hZ a ha b hb => ?_, fun Z hZ => ?_,
    fun Z hZ Z' hZ' hne => ?_, fun Z hZ x hx => ?_⟩ <;>
    obtain ⟨i, rfl⟩ := mem_singletons_iff.1 hZ
  · rw [leafForest_singleton]; trivial
  · rw [leafForest_singleton]; rfl
  · rw [Finset.mem_singleton] at ha hb
    subst ha; subst hb
    rw [leafForest_singleton, OrientedTimeTree.toGen_leaf]
    simp [startGen]
  · rw [leafForest_singleton]; trivial
  · rw [leafForest_singleton]
    exact Finset.disjoint_empty_left _
  · rw [leafForest_singleton] at hx
    exact absurd hx (Finset.notMem_empty x)

theorem oldH_singletons (s : ι → ℝ) (i₀ : ι) :
    TreeOfRun.oldH (singletons ι) (leafForest s i₀) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨Z, hZ, hx⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨i, rfl⟩ := mem_singletons_iff.1 hZ
  rw [leafForest_singleton] at hx
  exact Finset.notMem_empty x hx

theorem oldC_singletons (s : ι → ℝ) (i₀ : ι) :
    TreeOfRun.oldC (singletons ι) (leafForest s i₀) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨Z, hZ, hx⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨i, rfl⟩ := mem_singletons_iff.1 hZ
  rw [leafForest_singleton] at hx
  exact Finset.notMem_empty x hx

/-- With positive clocks, the finished run from the single tips is the matrix of a time-tree with
distinct node heights. The interior vertex of rank `j` of its ranked tree is the lineage made by
the `j`-th merge. -/
theorem exists_timeTree_run {Λ : ℝ ≃o ℝ} (s : ι → ℝ) (t₀ : ℝ) (hn : 1 ≤ Fintype.card ι)
    (E : Fin (Fintype.card ι - 1) → Sym2 (Finset ι) → ℝ) (hE : ∀ i p, 0 < E i p) :
    ∃ t : TimeTree ι, t.tips = Finset.univ ∧
      t.toGen = run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E ∧
      ∃ h : t.DistinctHeights,
        (t.toRanked h).rankedClusters
          = (((history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E).zipIdx.map
              fun q => (pairUnion q.1, q.2)).toFinset) := by
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨o, hwf, htips, hgen, hdist, -, -, hC⟩ :=
    TreeOfRun.exists_tree (Fintype.card ι - 1) (singletons ι) (startGen s) t₀
      (leafForest s i₀) E valid_singletons (by rw [card_singletons_eq]; omega)
      (forest_singletons s t₀ i₀) hE
  refine ⟨TimeTree.mk o hwf, htips, hgen, hdist, ?_⟩
  rw [TimeTree.toRanked_mk o hwf hdist, RankedTree.rankedClusters_mk,
    OrientedTimeTree.rankedClusters_toRanked, hC, oldC_singletons, oldH_singletons]
  simp

end PhyloLean
