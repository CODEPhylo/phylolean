import PhyloLean.Coalescent.Markov

/-!
# After a merge, the coalescent is the coalescent without one block, with that block riding along

`coal_merge_eq_map_graft`: from a state in which the blocks `X` and `Y` have just merged at time
`σ`, the law of the finished genealogy is the law of the finished genealogy of the system without
`X`, with `X` grafted on the lineage `Y` at height `σ`.

The proof couples one coalescence of the two systems. The block `W` of the system without `X` that
contains `Y` corresponds to the block `W ∪ X` of the merged system; exchanging the two labels
(`relabel`) preserves the law of the clocks, and with the relabelled clocks the same pair fires at
the same time in both systems (almost surely: no ties). `Rel` is the relation between the two
states that this preserves.
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Measurability of the graft -/

theorem measurable_fold_max {α : Type*} [MeasurableSpace α] (C : Finset ι) {g : ι → α → ℝ}
    (hg : ∀ r, Measurable (g r)) {b : α → ℝ} (hb : Measurable b) :
    Measurable fun x => C.fold max (b x) fun r => g r x := by
  induction C using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact (hg a).max ih

/-- The graft is a measurable function of the genealogy and the height. -/
theorem measurable_graft_prod (B C : Finset ι) :
    Measurable fun p : Gen ι × ℝ => graft B p.1 p.2 C := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have hent : ∀ a b : ι, Measurable fun p : Gen ι × ℝ => p.1 a b := fun a b =>
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp measurable_fst)
  unfold graft
  by_cases h1 : i ∈ B ∧ j ∉ B
  · simp only [if_pos h1]
    exact measurable_fold_max C (fun r => hent r j) measurable_snd
  · by_cases h2 : i ∉ B ∧ j ∈ B
    · simp only [if_neg h1, if_pos h2]
      exact measurable_fold_max C (fun r => hent r i) measurable_snd
    · simp only [if_neg h1, if_neg h2]
      exact hent i j

/-- The graft is a measurable function of the genealogy. -/
theorem measurable_graft (B : Finset ι) (h : ℝ) (C : Finset ι) :
    Measurable fun R : Gen ι => graft B R h C :=
  (measurable_graft_prod B C).comp (measurable_id.prodMk measurable_const)

/-! ### Small facts on folds, blocks and the first pair -/

theorem fold_max_const {C : Finset ι} (hC : C.Nonempty) (σ τ : ℝ) :
    C.fold max σ (fun _ => τ) = max σ τ := by
  apply le_antisymm
  · rw [Finset.fold_max_le]
    exact ⟨le_max_left _ _, fun _ _ => le_max_right _ _⟩
  · obtain ⟨r, hr⟩ := hC
    apply max_le
    · exact (Finset.le_fold_max σ).2 (Or.inl le_rfl)
    · exact (Finset.le_fold_max τ).2 (Or.inr ⟨r, hr, le_rfl⟩)

theorem mem_mergeBlocks {𝒜 : Finset (Finset ι)} {A B Z : Finset ι} :
    Z ∈ mergeBlocks 𝒜 A B ↔ Z = A ∪ B ∨ (Z ∈ 𝒜 ∧ Z ≠ A ∧ Z ≠ B) := by
  simp only [mergeBlocks, Finset.mem_insert, Finset.mem_erase]
  tauto

theorem isPair_mk {𝒜 : Finset (Finset ι)} {A B : Finset ι} :
    IsPair 𝒜 s(A, B) ↔ A ≠ B ∧ A ∈ 𝒜 ∧ B ∈ 𝒜 := by
  simp only [IsPair, Sym2.mk_isDiag_iff, Sym2.ball, ne_eq]

theorem not_isPair_default (𝒜 : Finset (Finset ι)) : ¬ IsPair 𝒜 s(∅, ∅) := fun h =>
  (isPair_mk.1 h).1 rfl

/-- The union of two blocks of a family of disjoint nonempty blocks is not a block. -/
theorem union_notMem {𝒜 : Finset (Finset ι)}
    (hdisj : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → Disjoint Z Z') (hne : ∀ Z ∈ 𝒜, Z.Nonempty)
    {A B : Finset ι} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) (hAB : A ≠ B) : A ∪ B ∉ 𝒜 := by
  intro h
  obtain ⟨a, ha⟩ := hne A hA
  obtain ⟨b, hb⟩ := hne B hB
  by_cases hU : A ∪ B = A
  · have hbA : b ∈ A := by rw [← hU]; exact Finset.mem_union_right _ hb
    exact Finset.disjoint_left.1 (hdisj A hA B hB hAB) hbA hb
  · exact Finset.disjoint_left.1 (hdisj _ h A hA hU) (Finset.mem_union_left _ ha) ha

theorem mergeBlocks_disj {𝒜 : Finset (Finset ι)} {A B : Finset ι} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜)
    (hdisj : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → Disjoint Z Z') :
    ∀ Z ∈ mergeBlocks 𝒜 A B, ∀ Z' ∈ mergeBlocks 𝒜 A B, Z ≠ Z' → Disjoint Z Z' := by
  intro Z hZ Z' hZ' hne
  rw [mem_mergeBlocks] at hZ hZ'
  rcases hZ with hZ | ⟨hZ, hZA, hZB⟩ <;> rcases hZ' with hZ' | ⟨hZ', hZ'A, hZ'B⟩
  · exact absurd (hZ.trans hZ'.symm) hne
  · rw [hZ]
    exact Finset.disjoint_union_left.2
      ⟨hdisj _ hA _ hZ' (Ne.symm hZ'A), hdisj _ hB _ hZ' (Ne.symm hZ'B)⟩
  · rw [hZ']
    exact Finset.disjoint_union_right.2 ⟨hdisj _ hZ _ hA hZA, hdisj _ hZ _ hB hZB⟩
  · exact hdisj _ hZ _ hZ' hne

theorem mergeBlocks_nonempty {𝒜 : Finset (Finset ι)} {A B : Finset ι} (hA : A ∈ 𝒜)
    (hne : ∀ Z ∈ 𝒜, Z.Nonempty) : ∀ Z ∈ mergeBlocks 𝒜 A B, Z.Nonempty := by
  intro Z hZ
  rw [mem_mergeBlocks] at hZ
  rcases hZ with hZ | ⟨hZ, -, -⟩
  · rw [hZ]; exact (hne A hA).mono Finset.subset_union_left
  · exact hne Z hZ

theorem mergeBlocks_cover {𝒜 : Finset (Finset ι)} {A B : Finset ι} {j : ι}
    (h : ∃ Z ∈ 𝒜, j ∈ Z) : ∃ Z ∈ mergeBlocks 𝒜 A B, j ∈ Z := by
  obtain ⟨Z, hZ, hj⟩ := h
  by_cases hZA : Z = A
  · exact ⟨A ∪ B, mem_mergeBlocks.2 (Or.inl rfl), Finset.mem_union_left _ (hZA ▸ hj)⟩
  · by_cases hZB : Z = B
    · exact ⟨A ∪ B, mem_mergeBlocks.2 (Or.inl rfl), Finset.mem_union_right _ (hZB ▸ hj)⟩
    · exact ⟨Z, mem_mergeBlocks.2 (Or.inr ⟨hZ, hZA, hZB⟩), hj⟩

theorem card_mergeBlocks_le {𝒜 : Finset (Finset ι)} {A B : Finset ι} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜)
    (hAB : A ≠ B) : (mergeBlocks 𝒜 A B).card + 1 ≤ 𝒜.card := by
  have h1 : (mergeBlocks 𝒜 A B).card ≤ ((𝒜.erase A).erase B).card + 1 := Finset.card_insert_le _ _
  have hB' : B ∈ 𝒜.erase A := Finset.mem_erase.2 ⟨Ne.symm hAB, hB⟩
  have h2 : ((𝒜.erase A).erase B).card = (𝒜.erase A).card - 1 := Finset.card_erase_of_mem hB'
  have h3 : (𝒜.erase A).card = 𝒜.card - 1 := Finset.card_erase_of_mem hA
  have h4 : 0 < (𝒜.erase A).card := Finset.card_pos.2 ⟨B, hB'⟩
  omega

theorem card_le_one_of_no_pair {𝒜 : Finset (Finset ι)} (h : ¬ ∃ p, IsPair 𝒜 p) : 𝒜.card ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb => by
    by_contra hne
    exact h ⟨s(a, b), isPair_mk.2 ⟨hne, ha, hb⟩⟩

theorem firstPair_spec (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ)
    (E : Sym2 (Finset ι) → ℝ) (hpair : ∃ p, IsPair 𝒜 p) :
    IsPair 𝒜 (firstPair Λ 𝒜 T t E).2 ∧
      (firstPair Λ 𝒜 T t E).1 = pairRing Λ T t E (firstPair Λ 𝒜 T t E).2 ∧
      ∀ C, IsPair 𝒜 C → (firstPair Λ 𝒜 T t E).1 ≤ pairRing Λ T t E C := by
  obtain ⟨h1, h2, -⟩ := firstAlarm_spec (IsPair 𝒜) (pairRing Λ T t E) Finset.univ.toList s(∅, ∅)
    (not_isPair_default 𝒜)
  have hok : IsPair 𝒜 (firstPair Λ 𝒜 T t E).2 := by
    obtain ⟨p, hp⟩ := hpair
    exact h1.2 ⟨p, by simp, hp⟩
  obtain ⟨-, hτ, hle⟩ := h2 hok
  exact ⟨hok, hτ, fun C hC => hle C (by simp) hC⟩

theorem firstPair_eq_of_unique (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ)
    (E : Sym2 (Finset ι) → ℝ) {C : Sym2 (Finset ι)} (hC : IsPair 𝒜 C)
    (hmin : ∀ C', IsPair 𝒜 C' → C' ≠ C → pairRing Λ T t E C < pairRing Λ T t E C') :
    firstPair Λ 𝒜 T t E = (pairRing Λ T t E C, C) :=
  firstAlarm_eq_of_unique (IsPair 𝒜) (pairRing Λ T t E) Finset.univ.toList s(∅, ∅)
    (not_isPair_default 𝒜) (by simp) hC fun C' _ hC' hne => hmin C' hC' hne

theorem step_eq_of_firstPair {Λ : ℝ ≃o ℝ} {𝒜 : Finset (Finset ι)} {T : Gen ι} {t : ℝ}
    {E : Sym2 (Finset ι) → ℝ} {τ : ℝ} {A B : Finset ι}
    (h : firstPair Λ 𝒜 T t E = (τ, s(A, B))) (hok : IsPair 𝒜 s(A, B)) :
    step Λ 𝒜 T t E = (mergeBlocks 𝒜 A B, mergeGen T τ A B, τ) := by
  unfold step
  rw [h]
  simp only
  rw [if_pos hok]
  rfl

theorem step_of_no_pair {Λ : ℝ ≃o ℝ} {𝒜 : Finset (Finset ι)} {T : Gen ι} {t : ℝ}
    (h : ¬ ∃ p, IsPair 𝒜 p) (E : Sym2 (Finset ι) → ℝ) : step Λ 𝒜 T t E = (𝒜, T, t) := by
  unfold step
  rw [if_neg fun hp => h ⟨_, hp⟩]

theorem lintegral_coal_zero (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ)
    {F : Gen ι → ℝ≥0∞} (hF : Measurable F) : ∫⁻ G, F G ∂coal Λ 0 𝒜 T t = F T := by
  unfold coal
  rw [lintegral_map hF (measurable_run_clocks _ _ _ _ _)]
  simp [run]

/-! ### Exchanging two block labels in the clocks -/

/-- Exchange the labels `W` and `W ∪ X` in a pair of blocks. -/
def relabel (W X : Finset ι) (p : Sym2 (Finset ι)) : Sym2 (Finset ι) :=
  Sym2.map (Equiv.swap W (W ∪ X)) p

theorem relabel_mk (W X A B : Finset ι) :
    relabel W X s(A, B) = s(Equiv.swap W (W ∪ X) A, Equiv.swap W (W ∪ X) B) := rfl

theorem relabel_relabel (W X : Finset ι) (p : Sym2 (Finset ι)) :
    relabel W X (relabel W X p) = p := by
  induction p using Sym2.ind with
  | _ A B => simp [relabel_mk]

/-- `relabel` as an equivalence. -/
def relabelEquiv (W X : Finset ι) : Sym2 (Finset ι) ≃ Sym2 (Finset ι) where
  toFun := relabel W X
  invFun := relabel W X
  left_inv := relabel_relabel W X
  right_inv := relabel_relabel W X

/-- Relabelling the clocks does not change their law. -/
theorem lintegral_clocks_relabel (W X : Finset ι) (g : (Sym2 (Finset ι) → ℝ) → ℝ≥0∞) :
    ∫⁻ E, g (fun p => E (relabel W X p)) ∂clocks (Sym2 (Finset ι))
      = ∫⁻ E, g E ∂clocks (Sym2 (Finset ι)) := by
  have mp := measurePreserving_clocks_reindex (relabelEquiv W X)
  have h := mp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) g
  rw [← h]
  refine lintegral_congr fun E => ?_
  congr 1
  funext p
  have := MeasurableEquiv.piCongrLeft_apply_apply (relabelEquiv W X) (β := fun _ => ℝ) E
    (relabel W X p)
  simp only [relabelEquiv, Equiv.coe_fn_mk, relabel_relabel] at this
  exact this.symm

/-! ### The relation between the merged system and the system without `X` -/

/-- The state `(𝒜m, Tm, t)` of the merged system and the state `(𝒜r, Tr, t)` of the system without
`X` correspond: `W` is the block of the latter that contains `Y`, and `W ∪ X` the block of the
former. -/
structure Rel (X Y : Finset ι) (σ : ℝ) (𝒜r : Finset (Finset ι)) (Tr : Gen ι)
    (𝒜m : Finset (Finset ι)) (Tm : Gen ι) (t : ℝ) (W : Finset ι) : Prop where
  hW : W ∈ 𝒜r
  hYW : Y ⊆ W
  hm : ∀ Z, Z ∈ 𝒜m ↔ Z = W ∪ X ∨ (Z ∈ 𝒜r ∧ Z ≠ W)
  hXd : ∀ Z ∈ 𝒜r, Disjoint X Z
  hdisj : ∀ Z ∈ 𝒜r, ∀ Z' ∈ 𝒜r, Z ≠ Z' → Disjoint Z Z'
  hne : ∀ Z ∈ 𝒜r, Z.Nonempty
  hcov : ∀ j, j ∉ X → ∃ Z ∈ 𝒜r, j ∈ Z
  hT : ∀ i j, (i ∈ X ↔ j ∈ X) → Tm i j = Tr i j
  hXW : ∀ i ∈ X, ∀ j ∈ W, Tm i j = Y.fold max σ fun r => Tr r j
  hWX : ∀ i ∈ X, ∀ j ∈ W, Tm j i = Y.fold max σ fun r => Tr r j
  hσ : σ ≤ t
  hWt : ∀ i ∈ W, ∀ j ∈ W, Tr i j ≤ t
  hXt : ∀ i ∈ X, ∀ j ∈ X, Tr i j ≤ t

namespace Rel

variable {X Y : Finset ι} {σ : ℝ} {𝒜r : Finset (Finset ι)} {Tr : Gen ι}
  {𝒜m : Finset (Finset ι)} {Tm : Gen ι} {t : ℝ} {W : Finset ι}

theorem notMem_union (hXne : X.Nonempty) (rel : Rel X Y σ 𝒜r Tr 𝒜m Tm t W) : W ∪ X ∉ 𝒜r := by
  intro h
  obtain ⟨x, hx⟩ := hXne
  exact Finset.disjoint_left.1 (rel.hXd _ h) hx (Finset.mem_union_right _ hx)

theorem ne_union (hXne : X.Nonempty) (rel : Rel X Y σ 𝒜r Tr 𝒜m Tm t W) : W ≠ W ∪ X := fun h =>
  rel.notMem_union hXne (h ▸ rel.hW)

/-- A block of the merged system is the relabelling of a block of the system without `X`. -/
theorem mem_swap (hXne : X.Nonempty) (rel : Rel X Y σ 𝒜r Tr 𝒜m Tm t W) (Z : Finset ι) :
    Z ∈ 𝒜m ↔ Equiv.swap W (W ∪ X) Z ∈ 𝒜r := by
  rw [rel.hm]
  by_cases h1 : Z = W
  · subst h1
    rw [Equiv.swap_apply_left]
    have := rel.notMem_union hXne
    have := rel.ne_union hXne
    tauto
  · by_cases h2 : Z = W ∪ X
    · subst h2
      rw [Equiv.swap_apply_right]
      have := rel.hW
      tauto
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      tauto

theorem isPair_relabel (hXne : X.Nonempty) (rel : Rel X Y σ 𝒜r Tr 𝒜m Tm t W)
    (q : Sym2 (Finset ι)) : IsPair 𝒜m q ↔ IsPair 𝒜r (relabel W X q) := by
  induction q using Sym2.ind with
  | _ A B =>
    rw [relabel_mk, isPair_mk, isPair_mk, rel.mem_swap hXne A, rel.mem_swap hXne B,
      (Equiv.swap W (W ∪ X)).injective.ne_iff]

theorem birth_W (rel : Rel X Y σ 𝒜r Tr 𝒜m Tm t W) : birth Tr W t = t :=
  le_antisymm ((birth_le_iff _ _ _ _).2 ⟨le_rfl, rel.hWt⟩) (le_birth _ _ _)

theorem birth_union (rel : Rel X Y σ 𝒜r Tr 𝒜m Tm t W) : birth Tm (W ∪ X) t = t := by
  refine le_antisymm ((birth_le_iff _ _ _ _).2 ⟨le_rfl, fun i hi j hj => ?_⟩) (le_birth _ _ _)
  have hXW : ∀ a ∈ X, a ∉ W := fun a ha h =>
    Finset.disjoint_left.1 (rel.hXd W rel.hW) ha h
  have hfold : ∀ b ∈ W, (Y.fold max σ fun r => Tr r b) ≤ t := fun b hb =>
    (Finset.fold_max_le _).2 ⟨rel.hσ, fun r hr => rel.hWt r (rel.hYW hr) b hb⟩
  rcases Finset.mem_union.1 hi with hiW | hiX <;> rcases Finset.mem_union.1 hj with hjW | hjX
  · have : (i ∈ X ↔ j ∈ X) := ⟨fun h => absurd hiW (hXW i h), fun h => absurd hjW (hXW j h)⟩
    rw [rel.hT i j this]
    exact rel.hWt i hiW j hjW
  · rw [rel.hWX j hjX i hiW]
    exact hfold i hiW
  · rw [rel.hXW i hiX j hjW]
    exact hfold j hjW
  · rw [rel.hT i j ⟨fun _ => hjX, fun _ => hiX⟩]
    exact rel.hXt i hiX j hjX

theorem birth_swap (hXne : X.Nonempty) (rel : Rel X Y σ 𝒜r Tr 𝒜m Tm t W) {A : Finset ι}
    (hA : A ∈ 𝒜m) : birth Tm A t = birth Tr (Equiv.swap W (W ∪ X) A) t := by
  rcases (rel.hm A).1 hA with h | ⟨hAr, hAW⟩
  · subst h
    rw [Equiv.swap_apply_right, rel.birth_union, rel.birth_W]
  · have hAU : A ≠ W ∪ X := fun h => rel.notMem_union hXne (h ▸ hAr)
    rw [Equiv.swap_apply_of_ne_of_ne hAW hAU]
    apply birth_congr
    intro i hi j hj
    have hXA : ∀ a ∈ A, a ∉ X := fun a ha h =>
      Finset.disjoint_left.1 (rel.hXd A hAr) h ha
    exact rel.hT i j ⟨fun h => absurd h (hXA i hi), fun h => absurd h (hXA j hj)⟩

theorem pairStart_relabel (hXne : X.Nonempty) (rel : Rel X Y σ 𝒜r Tr 𝒜m Tm t W)
    {q : Sym2 (Finset ι)} (hq : IsPair 𝒜m q) :
    pairStart Tm t q = pairStart Tr t (relabel W X q) := by
  induction q using Sym2.ind with
  | _ A B =>
    obtain ⟨-, hA, hB⟩ := isPair_mk.1 hq
    rw [relabel_mk, pairStart_mk, pairStart_mk, rel.birth_swap hXne hA, rel.birth_swap hXne hB]

/-- With relabelled clocks, a pair of the merged system rings when its counterpart does. -/
theorem pairRing_relabel (hXne : X.Nonempty) (rel : Rel X Y σ 𝒜r Tr 𝒜m Tm t W) (Λ : ℝ ≃o ℝ)
    (E : Sym2 (Finset ι) → ℝ) {q : Sym2 (Finset ι)} (hq : IsPair 𝒜m q) :
    pairRing Λ Tm t (fun p => E (relabel W X p)) q = pairRing Λ Tr t E (relabel W X q) := by
  unfold pairRing
  rw [rel.pairStart_relabel hXne hq]

/-- When every tip outside `X` is in `W`, the merged genealogy is the graft. -/
theorem final (rel : Rel X Y σ 𝒜r Tr 𝒜m Tm t W) (hcard : 𝒜r.card ≤ 1) :
    Tm = graft X Tr σ Y := by
  have hall : ∀ j, j ∉ X → j ∈ W := by
    intro j hj
    obtain ⟨Z, hZ, hjZ⟩ := rel.hcov j hj
    rw [Finset.card_le_one.1 hcard W rel.hW Z hZ]
    exact hjZ
  funext i j
  unfold graft
  by_cases h1 : i ∈ X ∧ j ∉ X
  · rw [if_pos h1]
    exact rel.hXW i h1.1 j (hall j h1.2)
  · by_cases h2 : i ∉ X ∧ j ∈ X
    · rw [if_neg h1, if_pos h2]
      exact rel.hWX j h2.2 i (hall i h2.1)
    · rw [if_neg h1, if_neg h2]
      apply rel.hT
      tauto

/-- The relation survives a merge of two blocks other than `W`. -/
theorem merge_other (hXne : X.Nonempty) (rel : Rel X Y σ 𝒜r Tr 𝒜m Tm t W) {A B : Finset ι}
    (hA : A ∈ 𝒜r) (hB : B ∈ 𝒜r) (hAB : A ≠ B) (hAW : A ≠ W) (hBW : B ≠ W) {τ : ℝ}
    (hτ : t ≤ τ) :
    Rel X Y σ (mergeBlocks 𝒜r A B) (mergeGen Tr τ A B) (mergeBlocks 𝒜m A B)
      (mergeGen Tm τ A B) τ W := by
  have hXA : ∀ i ∈ X, i ∉ A := fun i hi h => Finset.disjoint_left.1 (rel.hXd A hA) hi h
  have hXB : ∀ i ∈ X, i ∉ B := fun i hi h => Finset.disjoint_left.1 (rel.hXd B hB) hi h
  have hWA : ∀ j ∈ W, j ∉ A := fun j hj h =>
    Finset.disjoint_left.1 (rel.hdisj W rel.hW A hA (Ne.symm hAW)) hj h
  have hWB : ∀ j ∈ W, j ∉ B := fun j hj h =>
    Finset.disjoint_left.1 (rel.hdisj W rel.hW B hB (Ne.symm hBW)) hj h
  have hUn : A ∪ B ∉ 𝒜r := union_notMem rel.hdisj rel.hne hA hB hAB
  refine ⟨mem_mergeBlocks.2 (Or.inr ⟨rel.hW, Ne.symm hAW, Ne.symm hBW⟩), rel.hYW, ?_, ?_,
    mergeBlocks_disj hA hB rel.hdisj, mergeBlocks_nonempty hA rel.hne,
    fun j hj => mergeBlocks_cover (rel.hcov j hj), ?_, ?_, ?_, rel.hσ.trans hτ, ?_, ?_⟩
  · intro Z
    rw [mem_mergeBlocks, mem_mergeBlocks, rel.hm Z]
    have h1 : Z = A ∪ B → Z ≠ W := fun h h' => hUn (by rw [← h, h']; exact rel.hW)
    have h2 : Z = W ∪ X → Z ≠ A := fun h h' => rel.notMem_union hXne (by rw [← h, h']; exact hA)
    have h3 : Z = W ∪ X → Z ≠ B := fun h h' => rel.notMem_union hXne (by rw [← h, h']; exact hB)
    tauto
  · intro Z hZ
    rcases mem_mergeBlocks.1 hZ with h | ⟨h, -, -⟩
    · rw [h]
      exact Finset.disjoint_union_right.2 ⟨rel.hXd A hA, rel.hXd B hB⟩
    · exact rel.hXd Z h
  · intro i j hij
    simp only [mergeGen, rel.hT i j hij]
  · intro i hi j hj
    have h1 : mergeGen Tm τ A B i j = Tm i j := by
      simp [mergeGen, hXA i hi, hXB i hi]
    rw [h1, rel.hXW i hi j hj]
    apply Finset.fold_congr
    intro r hr
    simp [mergeGen, hWA r (rel.hYW hr), hWB r (rel.hYW hr)]
  · intro i hi j hj
    have h1 : mergeGen Tm τ A B j i = Tm j i := by
      simp [mergeGen, hWA j hj, hWB j hj]
    rw [h1, rel.hWX i hi j hj]
    apply Finset.fold_congr
    intro r hr
    simp [mergeGen, hWA r (rel.hYW hr), hWB r (rel.hYW hr)]
  · intro i hi j hj
    have h1 : mergeGen Tr τ A B i j = Tr i j := by
      simp [mergeGen, hWA i hi, hWB i hi]
    rw [h1]
    exact (rel.hWt i hi j hj).trans hτ
  · intro i hi j hj
    have h1 : mergeGen Tr τ A B i j = Tr i j := by
      simp [mergeGen, hXA i hi, hXB i hi]
    rw [h1]
    exact (rel.hXt i hi j hj).trans hτ

/-- The relation survives a merge of `W` with another block. -/
theorem merge_W (hXne : X.Nonempty) (hYne : Y.Nonempty) (rel : Rel X Y σ 𝒜r Tr 𝒜m Tm t W)
    {B : Finset ι} (hB : B ∈ 𝒜r) (hBW : B ≠ W) {τ : ℝ} (hτ : t ≤ τ)
    (hτB : ∀ i ∈ B, ∀ j ∈ B, Tr i j ≤ τ) :
    Rel X Y σ (mergeBlocks 𝒜r W B) (mergeGen Tr τ W B) (mergeBlocks 𝒜m (W ∪ X) B)
      (mergeGen Tm τ (W ∪ X) B) τ (W ∪ B) := by
  have hXB : ∀ i ∈ X, i ∉ B := fun i hi h => Finset.disjoint_left.1 (rel.hXd B hB) hi h
  have hXW : ∀ i ∈ X, i ∉ W := fun i hi h => Finset.disjoint_left.1 (rel.hXd W rel.hW) hi h
  have hWB : ∀ j ∈ W, j ∉ B := fun j hj h =>
    Finset.disjoint_left.1 (rel.hdisj W rel.hW B hB (Ne.symm hBW)) hj h
  have hUn : W ∪ B ∉ 𝒜r := union_notMem rel.hdisj rel.hne rel.hW hB (Ne.symm hBW)
  refine ⟨mem_mergeBlocks.2 (Or.inl rfl), rel.hYW.trans Finset.subset_union_left, ?_, ?_,
    mergeBlocks_disj rel.hW hB rel.hdisj, mergeBlocks_nonempty rel.hW rel.hne,
    fun j hj => mergeBlocks_cover (rel.hcov j hj), ?_, ?_, ?_, rel.hσ.trans hτ, ?_, ?_⟩
  · intro Z
    rw [mem_mergeBlocks, mem_mergeBlocks, rel.hm Z, Finset.union_right_comm W X B]
    have h1 : Z ∈ 𝒜r → Z ≠ W ∪ X := fun h h' => rel.notMem_union hXne (h' ▸ h)
    have h2 : Z ∈ 𝒜r → Z ≠ W ∪ B := fun h h' => hUn (h' ▸ h)
    tauto
  · intro Z hZ
    rcases mem_mergeBlocks.1 hZ with h | ⟨h, -, -⟩
    · rw [h]
      exact Finset.disjoint_union_right.2 ⟨rel.hXd W rel.hW, rel.hXd B hB⟩
    · exact rel.hXd Z h
  · intro i j hij
    have key : ((i ∈ W ∪ X ∧ j ∈ B) ∨ (i ∈ B ∧ j ∈ W ∪ X)) ↔
        ((i ∈ W ∧ j ∈ B) ∨ (i ∈ B ∧ j ∈ W)) := by
      simp only [Finset.mem_union]
      by_cases hi : i ∈ X
      · have hj := hij.1 hi
        have := hXB i hi
        have := hXB j hj
        have := hXW i hi
        have := hXW j hj
        tauto
      · have hj : j ∉ X := fun h => hi (hij.2 h)
        tauto
    simp only [mergeGen, key, rel.hT i j hij]
  · intro i hi j hj
    rcases Finset.mem_union.1 hj with hjW | hjB
    · have h1 : mergeGen Tm τ (W ∪ X) B i j = Tm i j := by
        simp [mergeGen, hXB i hi, hWB j hjW]
      rw [h1, rel.hXW i hi j hjW]
      apply Finset.fold_congr
      intro r hr
      simp [mergeGen, hWB j hjW, hWB r (rel.hYW hr)]
    · have h1 : mergeGen Tm τ (W ∪ X) B i j = τ := by
        simp [mergeGen, hi, hjB]
      have h2 : ∀ r ∈ Y, mergeGen Tr τ W B r j = τ := fun r hr => by
        simp [mergeGen, rel.hYW hr, hjB]
      rw [h1, Finset.fold_congr h2, fold_max_const hYne, max_eq_right (rel.hσ.trans hτ)]
  · intro i hi j hj
    rcases Finset.mem_union.1 hj with hjW | hjB
    · have h1 : mergeGen Tm τ (W ∪ X) B j i = Tm j i := by
        simp [mergeGen, hXB i hi, hWB j hjW]
      rw [h1, rel.hWX i hi j hjW]
      apply Finset.fold_congr
      intro r hr
      simp [mergeGen, hWB j hjW, hWB r (rel.hYW hr)]
    · have h1 : mergeGen Tm τ (W ∪ X) B j i = τ := by
        simp [mergeGen, hi, hjB]
      have h2 : ∀ r ∈ Y, mergeGen Tr τ W B r j = τ := fun r hr => by
        simp [mergeGen, rel.hYW hr, hjB]
      rw [h1, Finset.fold_congr h2, fold_max_const hYne, max_eq_right (rel.hσ.trans hτ)]
  · intro i hi j hj
    unfold mergeGen
    split_ifs with h
    · exact le_rfl
    · rcases Finset.mem_union.1 hi with hiW | hiB <;> rcases Finset.mem_union.1 hj with hjW | hjB
      · exact (rel.hWt i hiW j hjW).trans hτ
      · exact absurd (Or.inl ⟨hiW, hjB⟩) h
      · exact absurd (Or.inr ⟨hiB, hjW⟩) h
      · exact hτB i hiB j hjB
  · intro i hi j hj
    have h1 : mergeGen Tr τ W B i j = Tr i j := by
      simp [mergeGen, hXW i hi, hXB i hi]
    rw [h1]
    exact (rel.hXt i hi j hj).trans hτ

/-- One coalescence, coupled: with relabelled clocks for the merged system, positive clocks and no
ties, the two systems make corresponding merges at the same time. -/
theorem step {Λ : ℝ ≃o ℝ} (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (rel : Rel X Y σ 𝒜r Tr 𝒜m Tm t W) (E : Sym2 (Finset ι) → ℝ) (hpos : ∀ p, 0 < E p)
    (hties : ∀ p q, p ≠ q → pairRing Λ Tr t E p ≠ pairRing Λ Tr t E q)
    (hpair : ∃ p, IsPair 𝒜r p) :
    ∃ 𝒜r' Tr' 𝒜m' Tm' τ W', PhyloLean.step Λ 𝒜r Tr t E = (𝒜r', Tr', τ) ∧
      PhyloLean.step Λ 𝒜m Tm t (fun p => E (relabel W X p)) = (𝒜m', Tm', τ) ∧
      Rel X Y σ 𝒜r' Tr' 𝒜m' Tm' τ W' ∧ 𝒜r'.card + 1 ≤ 𝒜r.card := by
  obtain ⟨hok, hτ, hle⟩ := firstPair_spec Λ 𝒜r Tr t E hpair
  generalize hfp : firstPair Λ 𝒜r Tr t E = fp at hok hτ hle
  obtain ⟨τ, p⟩ := fp
  simp only at hok hτ hle
  -- the pair that fires is strictly first
  have hlt : ∀ C, IsPair 𝒜r C → C ≠ p → τ < pairRing Λ Tr t E C := fun C hC hne =>
    lt_of_le_of_ne (hle C hC) (by rw [hτ]; exact hties _ _ (Ne.symm hne))
  -- the merged system fires the relabelled pair at the same time
  have hokm : IsPair 𝒜m (relabel W X p) := by
    rw [rel.isPair_relabel hXne, relabel_relabel]; exact hok
  have hfm : firstPair Λ 𝒜m Tm t (fun q => E (relabel W X q)) = (τ, relabel W X p) := by
    have h := firstPair_eq_of_unique Λ 𝒜m Tm t (fun q => E (relabel W X q)) hokm (by
      intro C' hC' hne
      rw [rel.pairRing_relabel hXne Λ E hokm, rel.pairRing_relabel hXne Λ E hC', relabel_relabel,
        ← hτ]
      refine hlt _ ((rel.isPair_relabel hXne C').1 hC') fun h => hne ?_
      rw [← h, relabel_relabel])
    rw [h, rel.pairRing_relabel hXne Λ E hokm, relabel_relabel, ← hτ]
  -- name the two blocks, the second not being `W`
  obtain ⟨A, B, hp, hBW⟩ : ∃ A B, p = s(A, B) ∧ B ≠ W := by
    obtain ⟨Z1, Z2, hZ⟩ : ∃ Z1 Z2, p = s(Z1, Z2) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) p
    by_cases h2 : Z2 = W
    · refine ⟨Z2, Z1, hZ.trans Sym2.eq_swap, fun h1 => ?_⟩
      rw [hZ] at hok
      exact (isPair_mk.1 hok).1 (h1.trans h2.symm)
    · exact ⟨Z1, Z2, hZ, h2⟩
  subst hp
  obtain ⟨hAB, hA, hB⟩ := isPair_mk.1 hok
  -- the time of the merge is after the current time and after the birth of `B`
  have hτt : t ≤ τ := by
    rw [hτ]
    unfold pairRing
    rw [pairStart_mk]
    exact (le_birth Tr A t).trans ((le_max_left _ _).trans (le_ring Λ _ (hpos _).le))
  have hτB : ∀ i ∈ B, ∀ j ∈ B, Tr i j ≤ τ := by
    intro i hi j hj
    rw [hτ]
    unfold pairRing
    rw [pairStart_mk]
    exact (le_birth_of_mem Tr t hi hj).trans ((le_max_right _ _).trans (le_ring Λ _ (hpos _).le))
  have hBU : B ≠ W ∪ X := fun h => rel.notMem_union hXne (h ▸ hB)
  have hsB : Equiv.swap W (W ∪ X) B = B := Equiv.swap_apply_of_ne_of_ne hBW hBU
  have hstep_r := step_eq_of_firstPair hfp hok
  by_cases hAW : A = W
  · subst hAW
    have hrel : relabel A X s(A, B) = s(A ∪ X, B) := by
      rw [relabel_mk, Equiv.swap_apply_left, hsB]
    rw [hrel] at hfm hokm
    exact ⟨_, _, _, _, τ, A ∪ B, hstep_r, step_eq_of_firstPair hfm hokm,
      rel.merge_W hXne hYne hB hBW hτt hτB, card_mergeBlocks_le hA hB hAB⟩
  · have hAU : A ≠ W ∪ X := fun h => rel.notMem_union hXne (h ▸ hA)
    have hrel : relabel W X s(A, B) = s(A, B) := by
      rw [relabel_mk, Equiv.swap_apply_of_ne_of_ne hAW hAU, hsB]
    rw [hrel] at hfm hokm
    exact ⟨_, _, _, _, τ, W, hstep_r, step_eq_of_firstPair hfm hokm,
      rel.merge_other hXne hA hB hAB hAW hBW hτt, card_mergeBlocks_le hA hB hAB⟩

end Rel

/-! ### The induction over coalescences -/

theorem ae_no_ties {Λ : ℝ ≃o ℝ} (T : Gen ι) (t : ℝ) :
    ∀ᵐ E ∂clocks (Sym2 (Finset ι)), ∀ p q, p ≠ q → pairRing Λ T t E p ≠ pairRing Λ T t E q := by
  rw [ae_all_iff]
  intro p
  rw [ae_all_iff]
  intro q
  by_cases hpq : p = q
  · exact Filter.Eventually.of_forall fun E h => absurd hpq h
  · have h0 := clocks_tie_null_ring Λ (pairStart T t) hpq
    rw [ae_iff]
    refine measure_mono_null (fun E hE => ?_) h0
    simp only [Set.mem_ofPred_eq, Classical.not_imp, not_not] at hE
    exact hE.2

theorem lintegral_coal_rel {Λ : ℝ ≃o ℝ} {X Y : Finset ι} {σ : ℝ} (hXne : X.Nonempty)
    (hYne : Y.Nonempty) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∀ (k : ℕ) (𝒜r : Finset (Finset ι)) (Tr : Gen ι) (𝒜m : Finset (Finset ι)) (Tm : Gen ι)
      (t : ℝ) (W : Finset ι), Rel X Y σ 𝒜r Tr 𝒜m Tm t W → 𝒜r.card ≤ k + 1 →
      ∫⁻ G, F G ∂coal Λ k 𝒜m Tm t = ∫⁻ R, F (graft X R σ Y) ∂coal Λ k 𝒜r Tr t := by
  have hF' : Measurable fun R : Gen ι => F (graft X R σ Y) := hF.comp (measurable_graft X σ Y)
  intro k
  induction k with
  | zero =>
    intro 𝒜r Tr 𝒜m Tm t W rel hcard
    rw [lintegral_coal_zero Λ 𝒜m Tm t hF, lintegral_coal_zero Λ 𝒜r Tr t hF', rel.final hcard]
  | succ k ih =>
    intro 𝒜r Tr 𝒜m Tm t W rel hcard
    rw [lintegral_coal_succ Λ k 𝒜m Tm t hF, lintegral_coal_succ Λ k 𝒜r Tr t hF']
    by_cases hpair : ∃ p, IsPair 𝒜r p
    · rw [← lintegral_clocks_relabel W X (fun E => ∫⁻ G, F G ∂coal Λ k
        (step Λ 𝒜m Tm t E).1 (step Λ 𝒜m Tm t E).2.1 (step Λ 𝒜m Tm t E).2.2)]
      apply lintegral_congr_ae
      filter_upwards [clocks_pos_ae, ae_no_ties (Λ := Λ) Tr t] with E hpos hties
      obtain ⟨𝒜r', Tr', 𝒜m', Tm', τ, W', h1, h2, rel', hc⟩ :=
        rel.step hXne hYne E hpos hties hpair
      simp only [h1, h2]
      exact ih 𝒜r' Tr' 𝒜m' Tm' τ W' rel' (by omega)
    · have hpm : ¬ ∃ p, IsPair 𝒜m p := fun ⟨q, hq⟩ =>
        hpair ⟨_, (rel.isPair_relabel hXne q).1 hq⟩
      simp only [step_of_no_pair hpair, step_of_no_pair hpm, lintegral_const, measure_univ,
        mul_one]
      exact ih 𝒜r Tr 𝒜m Tm t W rel ((card_le_one_of_no_pair hpair).trans (by omega))

/-! ### The statement -/

section Main

variable {Λ : ℝ ≃o ℝ} (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (σ : ℝ)
  {X Y : Finset ι}

/-- The states just after the merge of `X` and `Y` at `σ`, with and without `X`, correspond. -/
theorem rel_start (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (hXY : X ≠ Y)
    (hdisj : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → Disjoint Z Z') (hne : ∀ Z ∈ 𝒜, Z.Nonempty)
    (htips : tips 𝒜 = Finset.univ) (hbX : birth T X σ = σ) (hbY : birth T Y σ = σ) :
    Rel X Y σ (𝒜.erase X) T (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ Y := by
  have hXYd : Disjoint X Y := hdisj X hX Y hY hXY
  have hfold : ∀ j ∈ Y, (Y.fold max σ fun r => T r j) = σ := fun j hj =>
    le_antisymm ((Finset.fold_max_le _).2
      ⟨le_rfl, fun r hr => (le_birth_of_mem T σ hr hj).trans hbY.le⟩)
      ((Finset.le_fold_max σ).2 (Or.inl le_rfl))
  refine ⟨Finset.mem_erase.2 ⟨Ne.symm hXY, hY⟩, Finset.Subset.refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, le_rfl, ?_, ?_⟩
  · intro Z
    rw [mem_mergeBlocks, Finset.mem_erase, Finset.union_comm Y X]
    tauto
  · intro Z hZ
    obtain ⟨hZX, hZ⟩ := Finset.mem_erase.1 hZ
    exact hdisj X hX Z hZ (Ne.symm hZX)
  · intro Z hZ Z' hZ' hneq
    exact hdisj Z (Finset.mem_erase.1 hZ).2 Z' (Finset.mem_erase.1 hZ').2 hneq
  · intro Z hZ
    exact hne Z (Finset.mem_erase.1 hZ).2
  · intro j hj
    have hju : j ∈ tips 𝒜 := by rw [htips]; exact Finset.mem_univ j
    obtain ⟨Z, hZ, hjZ⟩ := Finset.mem_biUnion.1 hju
    exact ⟨Z, Finset.mem_erase.2 ⟨fun h => hj (h ▸ hjZ), hZ⟩, hjZ⟩
  · intro i j hij
    unfold mergeGen
    rw [if_neg]
    rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · exact Finset.disjoint_left.1 hXYd (hij.1 hi) hj
    · exact Finset.disjoint_left.1 hXYd (hij.2 hj) hi
  · intro i hi j hj
    unfold mergeGen
    rw [if_pos (Or.inl ⟨hi, hj⟩), hfold j hj]
  · intro i hi j hj
    unfold mergeGen
    rw [if_pos (Or.inr ⟨hj, hi⟩), hfold j hj]
  · intro i hi j hj
    exact (le_birth_of_mem T σ hi hj).trans hbY.le
  · intro i hi j hj
    exact (le_birth_of_mem T σ hi hj).trans hbX.le

/-- After `X` and `Y` merge at `σ`, the finished genealogy is that of the system without `X`, with
`X` grafted on `Y` at height `σ`: integral form. The hypothesis `𝒜.card ≤ k + 2` says that `k`
coalescences finish the genealogy. -/
theorem lintegral_coal_merge (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (hXY : X ≠ Y)
    (hdisj : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → Disjoint Z Z') (hne : ∀ Z ∈ 𝒜, Z.Nonempty)
    (htips : tips 𝒜 = Finset.univ) (hbX : birth T X σ = σ) (hbY : birth T Y σ = σ)
    (hk : 𝒜.card ≤ k + 2) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, F G ∂coal Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ
      = ∫⁻ R, F (graft X R σ Y) ∂coal Λ k (𝒜.erase X) T σ := by
  refine lintegral_coal_rel (hne X hX) (hne Y hY) hF k _ _ _ _ _ Y
    (rel_start 𝒜 T σ hX hY hXY hdisj hne htips hbX hbY) ?_
  rw [Finset.card_erase_of_mem hX]
  omega

/-- After `X` and `Y` merge at `σ`, the finished genealogy is that of the system without `X`, with
`X` grafted on `Y` at height `σ`. -/
theorem coal_merge_eq_map_graft (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (hXY : X ≠ Y)
    (hdisj : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → Disjoint Z Z') (hne : ∀ Z ∈ 𝒜, Z.Nonempty)
    (htips : tips 𝒜 = Finset.univ) (hbX : birth T X σ = σ) (hbY : birth T Y σ = σ)
    (hk : 𝒜.card ≤ k + 2) :
    coal Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ
      = (coal Λ k (𝒜.erase X) T σ).map fun R => graft X R σ Y := by
  refine Measure.ext fun s hs => ?_
  have h := lintegral_coal_merge (Λ := Λ) k 𝒜 T σ hX hY hXY hdisj hne htips hbX hbY hk
    (F := s.indicator 1) (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs] at h
  rw [h, Measure.map_apply (measurable_graft X σ Y) hs,
    ← lintegral_indicator_one ((measurable_graft X σ Y) hs)]
  rfl

end Main

end PhyloLean
