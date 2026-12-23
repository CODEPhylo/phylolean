import PhyloLean.Cites
import PhyloLean.Coalescent.Consistency
import PhyloLean.Coalescent.MergeGraft
import PhyloLean.Coalescent.AttachRestart
import PhyloLean.Coalescent.StepClock
import PhyloLean.Coalescent.AttachClock

/-!
# Sampling consistency of the coalescent with dated tips

`samplingConsistency`: property (E). The coalescent from a state is the coalescent of the system
without the block `X`, with `X` attached by the rule of the heat-bath move.

The proof is an induction on the number of coalescences. Both sides are decomposed at the first
event: either two blocks of the rest merge first (then the induction hypothesis applies to the new
state), or `X` joins a block first (then `lintegral_coal_merge` applies). The clocks of the pairs
that contain `X` are separated from the others by `lintegral_clocks_comb`.
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Separating the clocks of the pairs that contain `X` -/

open Classical in
/-- The other block of a pair that contains `X`. -/
noncomputable def oth (X : Finset ι) (p : Sym2 (Finset ι)) : Finset ι :=
  if h : X ∈ p then Sym2.Mem.other' h else X

theorem oth_spec {X : Finset ι} {p : Sym2 (Finset ι)} (h : X ∈ p) : s(X, oth X p) = p := by
  simp [oth, h]

theorem oth_mk (X Z : Finset ι) : oth X s(X, Z) = Z :=
  Sym2.congr_right.1 (oth_spec (Sym2.mem_mk_left X Z))

open Classical in
/-- Clocks for the pairs: those of the pairs `s(X, Z)` are read from the family `a` at `Z`, the
others from `E`. -/
noncomputable def comb (X : Finset ι) (a : Finset ι → ℝ) (E : Sym2 (Finset ι) → ℝ) :
    Sym2 (Finset ι) → ℝ := fun p => if X ∈ p then a (oth X p) else E p

theorem comb_mk (X Z : Finset ι) (a : Finset ι → ℝ) (E : Sym2 (Finset ι) → ℝ) :
    comb X a E s(X, Z) = a Z := by
  simp [comb, oth_mk]

theorem comb_of_notMem {X : Finset ι} {p : Sym2 (Finset ι)} (h : X ∉ p) (a : Finset ι → ℝ)
    (E : Sym2 (Finset ι) → ℝ) : comb X a E p = E p := by
  simp [comb, h]

theorem measurable_comb (X : Finset ι) :
    Measurable fun y : (Finset ι → ℝ) × (Sym2 (Finset ι) → ℝ) => comb X y.1 y.2 := by
  refine measurable_pi_iff.2 fun p => ?_
  by_cases h : X ∈ p
  · simp only [comb, h, if_true]; exact (measurable_pi_apply _).comp measurable_fst
  · simp only [comb, h, if_false]; exact (measurable_pi_apply _).comp measurable_snd

theorem map_comb (X : Finset ι) :
    ((clocks (Finset ι)).prod (clocks (Sym2 (Finset ι)))).map (fun y => comb X y.1 y.2)
      = clocks (Sym2 (Finset ι)) := by
  symm
  show Measure.pi (fun _ : Sym2 (Finset ι) => ProbabilityTheory.expMeasure 1) = _
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_comb X) (MeasurableSet.univ_pi hs)]
  classical
  have hpre : (fun y : (Finset ι → ℝ) × (Sym2 (Finset ι) → ℝ) => comb X y.1 y.2) ⁻¹'
        Set.pi Set.univ s
      = (Set.pi Set.univ fun Z => s s(X, Z)) ×ˢ
        (Set.pi Set.univ fun p => if X ∈ p then Set.univ else s p) := by
    ext ⟨a, E⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun Z => ?_, fun p => ?_⟩
      · have := h s(X, Z); rwa [comb_mk] at this
      · by_cases hp : X ∈ p
        · simp [hp]
        · have := h p; rw [comb_of_notMem hp] at this; simpa [hp] using this
    · rintro ⟨h1, h2⟩ p
      by_cases hp : X ∈ p
      · have := h1 (oth X p); rw [oth_spec hp] at this
        have h3 : comb X a E p = a (oth X p) := by simp [comb, hp]
        rw [h3]; exact this
      · have := h2 p; rw [comb_of_notMem hp]; simpa [hp] using this
  rw [hpre, Measure.prod_prod]
  unfold clocks
  rw [Measure.pi_pi, Measure.pi_pi]
  set m := ProbabilityTheory.expMeasure 1
  have h1 : ∏ Z : Finset ι, m (s s(X, Z))
      = ∏ p : Sym2 (Finset ι), if X ∈ p then m (s p) else 1 := by
    rw [← Finset.prod_filter]
    have himg : (Finset.univ.filter fun p : Sym2 (Finset ι) => X ∈ p)
        = Finset.univ.image fun Z => s(X, Z) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hp; exact ⟨oth X p, oth_spec hp⟩
      · rintro ⟨Z, rfl⟩; exact Sym2.mem_mk_left _ _
    rw [himg, Finset.prod_image]
    intro Z _ Z' _ h; exact Sym2.congr_right.1 h
  have h2 : ∏ p : Sym2 (Finset ι), m (if X ∈ p then Set.univ else s p)
      = ∏ p : Sym2 (Finset ι), if X ∈ p then 1 else m (s p) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : X ∈ p <;> simp [hp]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : X ∈ p <;> simp [hp]

/-- The clocks of the pairs that contain `X` are independent of the others. -/
theorem lintegral_clocks_comb (X : Finset ι) {g : (Sym2 (Finset ι) → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ E, g E ∂clocks (Sym2 (Finset ι))
      = ∫⁻ a, ∫⁻ E, g (comb X a E) ∂clocks (Sym2 (Finset ι)) ∂clocks (Finset ι) := by
  conv_lhs => rw [← map_comb X]
  rw [lintegral_map hg (measurable_comb X)]
  exact lintegral_prod (fun y => g (comb X y.1 y.2)) (hg.comp (measurable_comb X)).aemeasurable

theorem pi_clocks_pos_ae (k : ℕ) (P : Type*) [Fintype P] :
    ∀ᵐ Es ∂Measure.pi (fun _ : Fin k => clocks P), ∀ i p, 0 < Es i p := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin k => clocks P) i).quasiMeasurePreserving.ae
    clocks_pos_ae

theorem clocks_coord_ne {P : Type*} [Fintype P] (p : P) (c : ℝ) :
    ∀ᵐ E ∂clocks P, E p ≠ c :=
  Measure.ae_eval_ne (μ := fun _ : P => ProbabilityTheory.expMeasure 1) p c

/-! ### What the run does to the genealogy -/

theorem block_eq_of_mem {𝒜 : Finset (Finset ι)}
    (hdisj : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → Disjoint Z Z') {W A : Finset ι} (hW : W ∈ 𝒜)
    (hA : A ∈ 𝒜) {i : ι} (hiW : i ∈ W) (hiA : i ∈ A) : W = A := by
  by_contra h
  exact Finset.disjoint_left.1 (hdisj W hW A hA h) hiW hiA

/-- With nonnegative clocks and enough steps, the run keeps the entries within a block and writes
entries not below the current time between different blocks. -/
theorem run_props {Λ : ℝ ≃o ℝ} : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ)
    (Es : Fin k → Sym2 (Finset ι) → ℝ),
    (∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → Disjoint Z Z') → (∀ Z ∈ 𝒜, Z.Nonempty) → 𝒜.card ≤ k + 1 →
    (∀ i p, 0 ≤ Es i p) →
    (∀ W ∈ 𝒜, ∀ i ∈ W, ∀ j ∈ W, run Λ k 𝒜 T t Es i j = T i j) ∧
    (∀ W ∈ 𝒜, ∀ W' ∈ 𝒜, W ≠ W' → ∀ i ∈ W, ∀ j ∈ W', t ≤ run Λ k 𝒜 T t Es i j) := by
  intro k
  induction k with
  | zero =>
    intro 𝒜 T t Es hdisj hne hk hpos
    refine ⟨fun W _ i _ j _ => rfl, fun W hW W' hW' hne' => ?_⟩
    exact absurd (Finset.card_le_one.1 (by omega) W hW W' hW') hne'
  | succ k ih =>
    intro 𝒜 T t Es hdisj hne hk hpos
    by_cases hpair : ∃ p, IsPair 𝒜 p
    · obtain ⟨A, B, hA, hB, hAB, hfp, hstep⟩ := step_eq Λ 𝒜 T t hpair (Es 0)
      set τ := ring Λ (max (birth T A t) (birth T B t)) (Es 0 s(A, B)) with hτ
      have htτ : t ≤ τ :=
        (le_birth T A t).trans ((le_max_left _ _).trans (le_ring Λ _ (hpos 0 _)))
      have hrun : run Λ (k + 1) 𝒜 T t Es
          = run Λ k (mergeBlocks 𝒜 A B) (mergeGen T τ A B) τ fun i => Es i.succ := by
        simp only [run]; rw [hstep]
      have hUn : A ∪ B ∉ 𝒜 := union_notMem hdisj hne hA hB hAB
      obtain ⟨ih1, ih2⟩ := ih (mergeBlocks 𝒜 A B) (mergeGen T τ A B) τ (fun i => Es i.succ)
        (mergeBlocks_disj hA hB hdisj) (mergeBlocks_nonempty hA hne)
        (by have := card_mergeBlocks_le hA hB hAB; omega) (fun i p => hpos _ p)
      -- the block of the new system that contains a block of the old
      have hV : ∀ W ∈ 𝒜, ∃ V ∈ mergeBlocks 𝒜 A B, W ⊆ V ∧
          ((W = A ∨ W = B) → V = A ∪ B) ∧ (¬ (W = A ∨ W = B) → V = W) := by
        intro W hW
        by_cases h : W = A ∨ W = B
        · refine ⟨A ∪ B, mem_mergeBlocks.2 (Or.inl rfl), ?_, fun _ => rfl, fun h' => absurd h h'⟩
          rcases h with rfl | rfl
          · exact Finset.subset_union_left
          · exact Finset.subset_union_right
        · rw [not_or] at h
          exact ⟨W, mem_mergeBlocks.2 (Or.inr ⟨hW, h.1, h.2⟩), Finset.Subset.refl _,
            fun h' => by tauto, fun _ => rfl⟩
      have hmg : ∀ W ∈ 𝒜, ∀ i ∈ W, ∀ j ∈ W, mergeGen T τ A B i j = T i j := by
        intro W hW i hi j hj
        unfold mergeGen
        rw [if_neg]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hAB ((block_eq_of_mem hdisj hW hA hi h1).symm.trans
            (block_eq_of_mem hdisj hW hB hj h2))
        · exact hAB ((block_eq_of_mem hdisj hW hA hj h2).symm.trans
            (block_eq_of_mem hdisj hW hB hi h1))
      rw [hrun]
      refine ⟨fun W hW i hi j hj => ?_, fun W hW W' hW' hne' i hi j hj => ?_⟩
      · obtain ⟨V, hVm, hWV, -, -⟩ := hV W hW
        rw [ih1 V hVm i (hWV hi) j (hWV hj)]
        exact hmg W hW i hi j hj
      · obtain ⟨V, hVm, hWV, hV1, hV2⟩ := hV W hW
        obtain ⟨V', hVm', hWV', hV1', hV2'⟩ := hV W' hW'
        by_cases hVV : V = V'
        · -- then the two blocks are the ones that merged
          have hc : (W = A ∨ W = B) ∧ (W' = A ∨ W' = B) := by
            by_contra hcon
            by_cases h1 : W = A ∨ W = B
            · have h2 : ¬ (W' = A ∨ W' = B) := fun h2 => hcon ⟨h1, h2⟩
              rw [hV1 h1, hV2' h2] at hVV
              exact hUn (hVV ▸ hW')
            · by_cases h2 : W' = A ∨ W' = B
              · rw [hV2 h1, hV1' h2] at hVV
                exact hUn (hVV ▸ hW)
              · rw [hV2 h1, hV2' h2] at hVV
                exact hne' hVV
          rw [ih1 V hVm i (hWV hi) j (hVV ▸ hWV' hj)]
          have : mergeGen T τ A B i j = τ := by
            unfold mergeGen
            rw [if_pos]
            rcases hc.1 with rfl | rfl <;> rcases hc.2 with rfl | rfl
            · exact absurd rfl hne'
            · exact Or.inl ⟨hi, hj⟩
            · exact Or.inr ⟨hi, hj⟩
            · exact absurd rfl hne'
          rw [this]; exact htτ
        · exact htτ.trans (ih2 V hVm V' hVm' hVV i (hWV hi) j (hWV' hj))
    · have hcard := card_le_one_of_no_pair hpair
      have hrun : run Λ (k + 1) 𝒜 T t Es = run Λ k 𝒜 T t fun i => Es i.succ := by
        simp only [run]; rw [step_of_no_pair hpair]
      rw [hrun]
      exact ih 𝒜 T t (fun i => Es i.succ) hdisj hne (by omega) (fun i p => hpos _ p)

/-! ### The attachment point when the rest of the tree is known up to a height -/

section Attach

variable {rest : Finset (Finset ι)} {U : Finset ι} {R T : Gen ι} {t x : ℝ} {Λ : ℝ ≃o ℝ}

/-- A set of tips that is not a block either cuts a block or contains tips of two blocks. -/
theorem lineage_dichotomy (hU : ∀ i, i ∈ U ↔ ∃ W ∈ rest, i ∈ W) {C : Finset ι} (hCU : C ⊆ U)
    (hCne : C.Nonempty) (hC : C ∉ rest) :
    (∃ W ∈ rest, ∃ i ∈ C, i ∈ W ∧ ∃ j ∈ W, j ∉ C) ∨
    (∃ W ∈ rest, ∃ W' ∈ rest, W ≠ W' ∧ ∃ i ∈ C, i ∈ W ∧ ∃ j ∈ C, j ∈ W') := by
  obtain ⟨i, hi⟩ := hCne
  obtain ⟨W, hW, hiW⟩ := (hU i).1 (hCU hi)
  by_cases hWC : W ⊆ C
  · right
    have : ∃ j ∈ C, j ∉ W := by
      by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      exact hC (Finset.Subset.antisymm hcon hWC ▸ hW)
    obtain ⟨j, hj, hjW⟩ := this
    obtain ⟨W', hW', hjW'⟩ := (hU j).1 (hCU hj)
    exact ⟨W, hW, W', hW', fun h => hjW (h ▸ hjW'), i, hi, hiW, j, hj, hjW'⟩
  · left
    obtain ⟨j, hj, hjC⟩ := Finset.not_subset.1 hWC
    exact ⟨W, hW, i, hi, hiW, j, hj, hjC⟩

/-- A lineage that is not a block rings after `x`, when different blocks meet at or above `x`. -/
theorem lineageOk_cases (hU : ∀ i, i ∈ U ↔ ∃ W ∈ rest, i ∈ W)
    (h1 : ∀ W ∈ rest, ∀ i ∈ W, ∀ j ∈ W, i ≠ j → R i j ≤ t)
    (h2 : ∀ W ∈ rest, ∀ W' ∈ rest, W ≠ W' → ∀ i ∈ W, ∀ j ∈ W', x ≤ R i j)
    {E : Finset ι → ℝ} (hE : ∀ C, 0 < E C) {C : Finset ι} (hok : LineageOk Λ U R t E C) :
    C ∈ rest ∨ x < lineageRing Λ R t E C := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hCU, hCne, hun⟩ := hok
  have hpos : birth R C t < lineageRing Λ R t E C := lt_ring Λ _ (hE C)
  rcases lineage_dichotomy hU hCU hCne hcon.1 with
    ⟨W, hW, i, hi, hiW, j, hj, hjC⟩ | ⟨W, hW, W', hW', hne, i, hi, hiW, j, hj, hjW'⟩
  · have hjU : j ∈ U \ C := Finset.mem_sdiff.2 ⟨(hU j).2 ⟨W, hW, hj⟩, hjC⟩
    have hij : i ≠ j := fun h => hjC (h ▸ hi)
    have h0 := hun i hi j hjU
    have h3 := h1 W hW i hiW j hj hij
    have h4 := le_birth R C t
    linarith
  · have h3 := h2 W hW W' hW' hne i hiW j hjW'
    have h4 : R i j ≤ birth R C t := le_birth_of_mem R t hi hj
    apply hcon.2
    linarith

/-- A block whose clock rings before `x` is a lineage then. -/
theorem block_lineageOk (hU : ∀ i, i ∈ U ↔ ∃ W ∈ rest, i ∈ W) (hne : ∀ Z ∈ rest, Z.Nonempty)
    (h2 : ∀ W ∈ rest, ∀ W' ∈ rest, W ≠ W' → ∀ i ∈ W, ∀ j ∈ W', x ≤ R i j)
    {E : Finset ι → ℝ} {W : Finset ι} (hW : W ∈ rest) (hlt : lineageRing Λ R t E W < x) :
    LineageOk Λ U R t E W := by
  refine ⟨fun i hi => (hU i).2 ⟨W, hW, hi⟩, hne W hW, fun i hi j hj => ?_⟩
  obtain ⟨hjU, hjW⟩ := Finset.mem_sdiff.1 hj
  obtain ⟨W', hW', hjW'⟩ := (hU j).1 hjU
  have hne' : W ≠ W' := fun h => hjW (h ▸ hjW')
  exact lt_of_lt_of_le hlt (h2 W hW W' hW' hne' i hi j hjW')

theorem attach_eq_of_block_first (hU : ∀ i, i ∈ U ↔ ∃ W ∈ rest, i ∈ W)
    (hne : ∀ Z ∈ rest, Z.Nonempty)
    (h1 : ∀ W ∈ rest, ∀ i ∈ W, ∀ j ∈ W, i ≠ j → R i j ≤ t)
    (h2 : ∀ W ∈ rest, ∀ W' ∈ rest, W ≠ W' → ∀ i ∈ W, ∀ j ∈ W', x ≤ R i j)
    {E : Finset ι → ℝ} (hE : ∀ C, 0 < E C) {W₀ : Finset ι} (hW₀ : W₀ ∈ rest)
    (hmin : ∀ W ∈ rest, W ≠ W₀ → lineageRing Λ R t E W₀ < lineageRing Λ R t E W)
    (hlt : lineageRing Λ R t E W₀ < x) :
    attachAlarm Λ U R t E = (lineageRing Λ R t E W₀, W₀) := by
  unfold attachAlarm
  refine firstAlarm_eq_of_unique _ _ _ _ (not_lineageOk_empty Λ U R t E) (by simp)
    (block_lineageOk hU hne h2 hW₀ hlt) fun C' _ hok' hne' => ?_
  rcases lineageOk_cases hU h1 h2 hE hok' with h | h
  · exact hmin C' h hne'
  · exact hlt.trans h

theorem lt_attach_of_blocks (hU : ∀ i, i ∈ U ↔ ∃ W ∈ rest, i ∈ W)
    (hUne : U.Nonempty)
    (h1 : ∀ W ∈ rest, ∀ i ∈ W, ∀ j ∈ W, i ≠ j → R i j ≤ t)
    (h2 : ∀ W ∈ rest, ∀ W' ∈ rest, W ≠ W' → ∀ i ∈ W, ∀ j ∈ W', x ≤ R i j)
    {E : Finset ι → ℝ} (hE : ∀ C, 0 < E C)
    (hall : ∀ W ∈ rest, x < lineageRing Λ R t E W) : x < (attachAlarm Λ U R t E).1 := by
  obtain ⟨hok, hval⟩ := attachAlarm_ok Λ U hUne R t E
  rw [hval]
  rcases lineageOk_cases hU h1 h2 hE hok with h | h
  · exact hall _ h
  · exact h

end Attach

/-- The time at which the clock of the block `Z` rings for a subtree looking from height `t`. -/
def blockRing (Λ : ℝ ≃o ℝ) (T : Gen ι) (t : ℝ) (a : Finset ι → ℝ) (Z : Finset ι) : ℝ :=
  ring Λ (birth T Z t) (a Z)

/-- The first block to ring: its time and the block. -/
noncomputable def blockAttach (Λ : ℝ ≃o ℝ) (rest : Finset (Finset ι)) (T : Gen ι) (t : ℝ)
    (a : Finset ι → ℝ) : ℝ × Finset ι :=
  firstAlarm (fun Z => Z ∈ rest) (blockRing Λ T t a) Finset.univ.toList ∅

theorem blockAttach_spec (Λ : ℝ ≃o ℝ) {rest : Finset (Finset ι)} (T : Gen ι) (t : ℝ)
    (h0 : ∅ ∉ rest) (hex : rest.Nonempty) (a : Finset ι → ℝ) :
    (blockAttach Λ rest T t a).2 ∈ rest ∧
    (blockAttach Λ rest T t a).1 = blockRing Λ T t a (blockAttach Λ rest T t a).2 ∧
    ∀ W ∈ rest, (blockAttach Λ rest T t a).1 ≤ blockRing Λ T t a W := by
  obtain ⟨h1, h2, -⟩ := firstAlarm_spec (fun Z => Z ∈ rest) (blockRing Λ T t a)
    Finset.univ.toList ∅ h0
  obtain ⟨Z, hZ⟩ := hex
  have hok := h1.2 ⟨Z, by simp, hZ⟩
  obtain ⟨-, hτ, hle⟩ := h2 hok
  exact ⟨hok, hτ, fun W hW => hle W (by simp) hW⟩

theorem measurable_blockAttach (Λ : ℝ ≃o ℝ) (rest : Finset (Finset ι)) (T : Gen ι) (t : ℝ) :
    Measurable (blockAttach Λ rest T t) := by
  unfold blockAttach
  refine measurable_firstAlarm (X := Finset ι → ℝ) (K := Finset ι)
    (ok := fun _ Z => Z ∈ rest) (τ := fun a Z => blockRing Λ T t a Z)
    (fun _ => MeasurableSet.const _) (fun Z => ?_) _ _
  show Measurable fun a : Finset ι → ℝ => ring Λ (birth T Z t) (a Z)
  exact Measurable.ring Λ measurable_const (measurable_pi_apply Z)

/-- Almost surely the clocks are positive and no two blocks ring together. -/
theorem ae_goodA {Λ : ℝ ≃o ℝ} (T : Gen ι) (t : ℝ) :
    ∀ᵐ a ∂clocks (Finset ι), (∀ C, 0 < a C) ∧
      ∀ W W', W ≠ W' → blockRing Λ T t a W ≠ blockRing Λ T t a W' := by
  have h2 : ∀ᵐ a ∂clocks (Finset ι),
      ∀ W W', W ≠ W' → blockRing Λ T t a W ≠ blockRing Λ T t a W' := by
    rw [ae_all_iff]; intro W
    rw [ae_all_iff]; intro W'
    by_cases hWW : W = W'
    · exact Filter.Eventually.of_forall fun a h => absurd hWW h
    · have h0 := clocks_tie_null_ring Λ (fun Z : Finset ι => birth T Z t) hWW
      rw [ae_iff]
      refine measure_mono_null (fun a ha => ?_) h0
      simp only [Set.mem_ofPred_eq, Classical.not_imp, not_not] at ha
      exact ha.2
  filter_upwards [clocks_pos_ae (P := Finset ι), h2] with a h1 h2
  exact ⟨h1, h2⟩

/-- The attachment point, split at the height `x` up to which the rest of the tree is known:
below `x` the subtree joins the first block to ring, and above it starts afresh from `x`. -/
theorem attach_decomp {Λ : ℝ ≃o ℝ} {rest : Finset (Finset ι)} {U : Finset ι}
    {R T : Gen ι} {t x : ℝ} (hU : ∀ i, i ∈ U ↔ ∃ W ∈ rest, i ∈ W)
    (hne : ∀ Z ∈ rest, Z.Nonempty) (hex : rest.Nonempty)
    (h1 : ∀ W ∈ rest, ∀ i ∈ W, ∀ j ∈ W, i ≠ j → R i j ≤ t)
    (h2 : ∀ W ∈ rest, ∀ W' ∈ rest, W ≠ W' → ∀ i ∈ W, ∀ j ∈ W', x ≤ R i j)
    (hRT : ∀ W ∈ rest, birth R W t = birth T W t)
    {F' : ℝ × Finset ι → ℝ≥0∞} (hF' : Measurable F') :
    ∫⁻ a, F' (attachAlarm Λ U R t a) ∂clocks (Finset ι)
      = ∫⁻ a, {a | (blockAttach Λ rest T t a).1 < x}.indicator
            (fun a => F' (blockAttach Λ rest T t a)) a ∂clocks (Finset ι)
        + clocks (Finset ι) {a | x < (blockAttach Λ rest T t a).1}
          * ∫⁻ a, F' (attachAlarm Λ U R (max t x) a) ∂clocks (Finset ι) := by
  have hUne : U.Nonempty := by
    obtain ⟨Z, hZ⟩ := hex
    obtain ⟨i, hi⟩ := hne Z hZ
    exact ⟨i, (hU i).2 ⟨Z, hZ, hi⟩⟩
  have h0 : ∅ ∉ rest := fun h => by simpa using hne ∅ h
  have hm := measurable_attachAlarm_clocks Λ U R t
  set A : Set (Finset ι → ℝ) := {a | x < (attachAlarm Λ U R t a).1} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hm.fst
  set f : (Finset ι → ℝ) → ℝ≥0∞ := fun a => F' (attachAlarm Λ U R t a) with hf
  have hfm : Measurable f := hF'.comp hm
  -- the pointwise description for almost every family of clocks
  have hgood : ∀ᵐ a ∂clocks (Finset ι),
      ((blockAttach Λ rest T t a).1 < x → attachAlarm Λ U R t a = blockAttach Λ rest T t a) ∧
      (¬ (blockAttach Λ rest T t a).1 < x →
        x < (attachAlarm Λ U R t a).1 ∧ x < (blockAttach Λ rest T t a).1) := by
    have hx : ∀ᵐ a ∂clocks (Finset ι), ∀ W : Finset ι, blockRing Λ T t a W ≠ x := by
      rw [ae_all_iff]; intro W
      filter_upwards [clocks_coord_ne (P := Finset ι) W (Λ x - Λ (birth T W t))] with a ha h
      apply ha
      have h' := congrArg Λ h
      unfold blockRing at h'
      rw [apply_ring] at h'
      linarith
    filter_upwards [ae_goodA (Λ := Λ) T t, hx] with a ⟨hpos, hties⟩ hxa
    obtain ⟨hmem, hval, hle⟩ := blockAttach_spec Λ T t h0 hex a
    have hring : ∀ W ∈ rest, lineageRing Λ R t a W = blockRing Λ T t a W := fun W hW => by
      unfold lineageRing blockRing; rw [hRT W hW]
    constructor
    · intro hlt
      have h3 := attach_eq_of_block_first hU hne h1 h2 hpos hmem
        (fun W hW hWne => by
          rw [hring W hW, hring _ hmem, ← hval]
          exact lt_of_le_of_ne (hle W hW) (by rw [hval]; exact hties _ _ (Ne.symm hWne)))
        (by rw [hring _ hmem, ← hval]; exact hlt)
      rw [h3, hring _ hmem, ← hval]
    · intro hnlt
      have hlt : x < (blockAttach Λ rest T t a).1 :=
        lt_of_le_of_ne (not_lt.1 hnlt) (by rw [hval]; exact (hxa _).symm)
      refine ⟨lt_attach_of_blocks hU hUne h1 h2 hpos fun W hW => ?_, hlt⟩
      rw [hring W hW]
      exact lt_of_lt_of_le hlt (hle W hW)
  -- split the integral
  have hsplit : ∫⁻ a, f a ∂clocks (Finset ι)
      = ∫⁻ a, Aᶜ.indicator f a ∂clocks (Finset ι) + ∫⁻ a, A.indicator f a ∂clocks (Finset ι) := by
    rw [← lintegral_add_left (hfm.indicator hAm.compl)]
    refine lintegral_congr fun a => ?_
    by_cases ha : a ∈ A
    · simp [Set.indicator, ha]
    · simp [Set.indicator, ha]
  have hrest := lintegral_attach_restart (Λ := Λ) U hUne R t x hF'
  have hone := lintegral_attach_restart (Λ := Λ) U hUne R t x (G := fun _ => 1) measurable_const
  have hmeasA : clocks (Finset ι) A = ENNReal.ofReal (Real.exp (-attachHazard Λ U R t x)) := by
    have : ∫⁻ a, A.indicator (fun _ => (1 : ℝ≥0∞)) a ∂clocks (Finset ι) = clocks (Finset ι) A := by
      rw [lintegral_indicator hAm]; simp
    rw [← this]
    simpa using hone
  have hAB : clocks (Finset ι) A = clocks (Finset ι) {a | x < (blockAttach Λ rest T t a).1} := by
    apply measure_congr
    filter_upwards [hgood] with a ⟨hg1, hg2⟩
    show x < (attachAlarm Λ U R t a).1 ↔ x < (blockAttach Λ rest T t a).1
    by_cases hlt : (blockAttach Λ rest T t a).1 < x
    · rw [hg1 hlt]
    · exact ⟨fun _ => (hg2 hlt).2, fun _ => (hg2 hlt).1⟩
  have hfirst : ∫⁻ a, Aᶜ.indicator f a ∂clocks (Finset ι)
      = ∫⁻ a, {a | (blockAttach Λ rest T t a).1 < x}.indicator
          (fun a => F' (blockAttach Λ rest T t a)) a ∂clocks (Finset ι) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hgood] with a ⟨hg1, hg2⟩
    by_cases hlt : (blockAttach Λ rest T t a).1 < x
    · have hnA : a ∉ A := by
        show ¬ x < (attachAlarm Λ U R t a).1
        rw [hg1 hlt]; exact not_lt.2 hlt.le
      rw [Set.indicator_of_mem (by exact hnA), Set.indicator_of_mem (by exact hlt)]
      show F' (attachAlarm Λ U R t a) = _
      rw [hg1 hlt]
    · have hA' : a ∈ A := (hg2 hlt).1
      rw [Set.indicator_of_notMem (by exact fun h => h hA'),
        Set.indicator_of_notMem (by exact hlt)]
  rw [hsplit, hfirst, ← hAB, hmeasA]
  congr 1

/-! ### Measurability of the integrals that appear -/

section Meas

attribute [local irreducible] run step firstPair attachAlarm graft reattach

/-- An integral against the coalescent is a measurable function of the state and a parameter. -/
theorem measurable_lintegral_coal {Y : Type*} [MeasurableSpace Y] (Λ : ℝ ≃o ℝ) (k : ℕ)
    {Φ : Y × Gen ι → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun z : Y × Finset (Finset ι) × Gen ι × ℝ =>
      ∫⁻ R, Φ (z.1, R) ∂coal Λ k z.2.1 z.2.2.1 z.2.2.2 := by
  have hg : ∀ 𝒜 : Finset (Finset ι), Measurable fun z : Y × Finset (Finset ι) × Gen ι × ℝ =>
      ∫⁻ R, Φ (z.1, R) ∂coal Λ k 𝒜 z.2.2.1 z.2.2.2 := by
    intro 𝒜
    have hrw : ∀ z : Y × Finset (Finset ι) × Gen ι × ℝ,
        ∫⁻ R, Φ (z.1, R) ∂coal Λ k 𝒜 z.2.2.1 z.2.2.2
        = ∫⁻ Es, Φ (z.1, run Λ k 𝒜 z.2.2.1 z.2.2.2 Es)
            ∂Measure.pi (fun _ : Fin k => clocks (Sym2 (Finset ι))) := by
      intro z
      unfold coal
      exact lintegral_map (f := fun R => Φ (z.1, R))
        (hΦ.comp (measurable_const.prodMk measurable_id)) (measurable_run_clocks _ _ _ _ _)
    simp_rw [hrw]
    have h0 : Measurable fun w : (Y × Finset (Finset ι) × Gen ι × ℝ) ×
        (Fin k → Sym2 (Finset ι) → ℝ) =>
        ((w.1.2.2.1, w.1.2.2.2, w.2) : Gen ι × ℝ × (Fin k → Sym2 (Finset ι) → ℝ)) :=
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
        ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
          measurable_snd)
    have hj : Measurable fun w : (Y × Finset (Finset ι) × Gen ι × ℝ) ×
        (Fin k → Sym2 (Finset ι) → ℝ) => Φ (w.1.1, run Λ k 𝒜 w.1.2.2.1 w.1.2.2.2 w.2) :=
      hΦ.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_run Λ k 𝒜).comp h0))
    exact hj.lintegral_prod_right'
  exact measurable_comp_discrete
    (g := fun 𝒜 (z : Y × Finset (Finset ι) × Gen ι × ℝ) =>
      ∫⁻ R, Φ (z.1, R) ∂coal Λ k 𝒜 z.2.2.1 z.2.2.2) hg (measurable_fst.comp measurable_snd)

theorem measurable_graft_key (B : Finset ι) :
    Measurable fun z : Gen ι × ℝ × Finset ι => graft B z.1 z.2.1 z.2.2 := by
  have hg : ∀ C : Finset ι, Measurable fun z : Gen ι × ℝ × Finset ι => graft B z.1 z.2.1 C :=
    fun C => by
      have h0 : Measurable fun z : Gen ι × ℝ × Finset ι => ((z.1, z.2.1) : Gen ι × ℝ) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      exact (measurable_graft_prod B C).comp h0
  exact measurable_comp_discrete
    (g := fun C (z : Gen ι × ℝ × Finset ι) => graft B z.1 z.2.1 C) hg
    (measurable_snd.comp measurable_snd)

theorem measurable_reattach (Λ : ℝ ≃o ℝ) (U B : Finset ι) :
    Measurable fun z : Gen ι × ℝ × (Finset ι → ℝ) => reattach Λ U B z.1 z.2.1 z.2.2 := by
  have hre : (fun z : Gen ι × ℝ × (Finset ι → ℝ) => reattach Λ U B z.1 z.2.1 z.2.2)
      = fun z => graft B z.1 (attachAlarm Λ (U \ B) z.1 z.2.1 z.2.2).1
        (attachAlarm Λ (U \ B) z.1 z.2.1 z.2.2).2 := by
    funext z; unfold reattach; rfl
  rw [hre]
  have ha := measurable_attachAlarm Λ (U \ B)
  have h0 : Measurable fun z : Gen ι × ℝ × (Finset ι → ℝ) =>
      ((z.1, (attachAlarm Λ (U \ B) z.1 z.2.1 z.2.2).1,
        (attachAlarm Λ (U \ B) z.1 z.2.1 z.2.2).2) : Gen ι × ℝ × Finset ι) :=
    measurable_fst.prodMk (ha.fst.prodMk ha.snd)
  exact (measurable_graft_key B).comp h0

end Meas

section Meas2

attribute [local irreducible] reattach

/-- The mean of `F` over the reattachments of `X` to `R` from height `τ`. -/
noncomputable def reMean (Λ : ℝ ≃o ℝ) (X : Finset ι) (F : Gen ι → ℝ≥0∞) (R : Gen ι) (τ : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, F (reattach Λ Finset.univ X R τ a) ∂clocks (Finset ι)

theorem measurable_reMean (Λ : ℝ ≃o ℝ) (X : Finset ι) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun z : ℝ × Gen ι => reMean Λ X F z.2 z.1 := by
  have h0 : Measurable fun w : (ℝ × Gen ι) × (Finset ι → ℝ) =>
      ((w.1.2, w.1.1, w.2) : Gen ι × ℝ × (Finset ι → ℝ)) :=
    (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hj : Measurable fun w : (ℝ × Gen ι) × (Finset ι → ℝ) =>
      F (reattach Λ Finset.univ X w.1.2 w.1.1 w.2) :=
    hF.comp ((measurable_reattach Λ Finset.univ X).comp h0)
  exact Measurable.lintegral_prod_right' (ν := clocks (Finset ι))
    (f := fun w : (ℝ × Gen ι) × (Finset ι → ℝ) => F (reattach Λ Finset.univ X w.1.2 w.1.1 w.2)) hj

end Meas2

/-! ### The state after a merge -/

theorem Reached.merge {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ : ℝ} (h : Reached 𝒜 T t₀)
    {Y Z : Finset ι} (hY : Y ∈ 𝒜) (hZ : Z ∈ 𝒜) (hYZ : Y ≠ Z) {σ : ℝ} (hσ : t₀ ≤ σ) :
    Reached (mergeBlocks 𝒜 Y Z) (mergeGen T σ Y Z) σ := by
  refine { toValid := h.toValid.mergeBlocks hY hZ hYZ, past := ?_ }
  intro W hW i hi j hj hij
  unfold mergeGen
  by_cases hc : (i ∈ Y ∧ j ∈ Z) ∨ (i ∈ Z ∧ j ∈ Y)
  · rw [if_pos hc]
  · rw [if_neg hc]
    rcases mem_mergeBlocks.1 hW with rfl | ⟨hWm, -, -⟩
    · rcases Finset.mem_union.1 hi with hi' | hi' <;> rcases Finset.mem_union.1 hj with hj' | hj'
      · exact (h.past Y hY i hi' j hj' hij).trans hσ
      · exact absurd (Or.inl ⟨hi', hj'⟩) hc
      · exact absurd (Or.inr ⟨hi', hj'⟩) hc
      · exact (h.past Z hZ i hi' j hj' hij).trans hσ
    · exact (h.past W hWm i hi j hj hij).trans hσ

/-- After one coalescence and a run that finishes the tree, with nonnegative clocks: the entries
within a block are kept, and different blocks meet at or after the first coalescence. -/
theorem run_after_step_props {Λ : ℝ ≃o ℝ} (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t : ℝ) (E : Sym2 (Finset ι) → ℝ) (Es : Fin k → Sym2 (Finset ι) → ℝ)
    (hdisj : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → Disjoint Z Z') (hne : ∀ Z ∈ 𝒜, Z.Nonempty)
    (hk : 𝒜.card ≤ k + 2) (hpair : ∃ p, IsPair 𝒜 p) (hpos : ∀ i p, 0 ≤ Es i p) :
    (∀ W ∈ 𝒜, ∀ i ∈ W, ∀ j ∈ W,
      run Λ k (step Λ 𝒜 T t E).1 (step Λ 𝒜 T t E).2.1 (step Λ 𝒜 T t E).2.2 Es i j = T i j) ∧
    (∀ W ∈ 𝒜, ∀ W' ∈ 𝒜, W ≠ W' → ∀ i ∈ W, ∀ j ∈ W', (firstPair Λ 𝒜 T t E).1 ≤
      run Λ k (step Λ 𝒜 T t E).1 (step Λ 𝒜 T t E).2.1 (step Λ 𝒜 T t E).2.2 Es i j) := by
  obtain ⟨A, B, hA, hB, hAB, hfp, hstep⟩ := step_eq Λ 𝒜 T t hpair E
  set τ := ring Λ (max (birth T A t) (birth T B t)) (E s(A, B)) with hτ
  rw [hstep, hfp]
  simp only
  have hUn : A ∪ B ∉ 𝒜 := union_notMem hdisj hne hA hB hAB
  obtain ⟨ih1, ih2⟩ := run_props (Λ := Λ) k (mergeBlocks 𝒜 A B) (mergeGen T τ A B) τ Es
    (mergeBlocks_disj hA hB hdisj) (mergeBlocks_nonempty hA hne)
    (by have := card_mergeBlocks_le hA hB hAB; omega) hpos
  have hV : ∀ W ∈ 𝒜, ∃ V ∈ mergeBlocks 𝒜 A B, W ⊆ V ∧
      ((W = A ∨ W = B) → V = A ∪ B) ∧ (¬ (W = A ∨ W = B) → V = W) := by
    intro W hW
    by_cases h : W = A ∨ W = B
    · refine ⟨A ∪ B, mem_mergeBlocks.2 (Or.inl rfl), ?_, fun _ => rfl, fun h' => absurd h h'⟩
      rcases h with rfl | rfl
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    · rw [not_or] at h
      exact ⟨W, mem_mergeBlocks.2 (Or.inr ⟨hW, h.1, h.2⟩), Finset.Subset.refl _,
        fun h' => by tauto, fun _ => rfl⟩
  have hmg : ∀ W ∈ 𝒜, ∀ i ∈ W, ∀ j ∈ W, mergeGen T τ A B i j = T i j := by
    intro W hW i hi j hj
    unfold mergeGen
    rw [if_neg]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hAB ((block_eq_of_mem hdisj hW hA hi h1).symm.trans
        (block_eq_of_mem hdisj hW hB hj h2))
    · exact hAB ((block_eq_of_mem hdisj hW hA hj h2).symm.trans
        (block_eq_of_mem hdisj hW hB hi h1))
  refine ⟨fun W hW i hi j hj => ?_, fun W hW W' hW' hne' i hi j hj => ?_⟩
  · obtain ⟨V, hVm, hWV, -, -⟩ := hV W hW
    rw [ih1 V hVm i (hWV hi) j (hWV hj)]
    exact hmg W hW i hi j hj
  · obtain ⟨V, hVm, hWV, hV1, hV2⟩ := hV W hW
    obtain ⟨V', hVm', hWV', hV1', hV2'⟩ := hV W' hW'
    by_cases hVV : V = V'
    · have hc : (W = A ∨ W = B) ∧ (W' = A ∨ W' = B) := by
        by_contra hcon
        by_cases h1 : W = A ∨ W = B
        · have h2 : ¬ (W' = A ∨ W' = B) := fun h2 => hcon ⟨h1, h2⟩
          rw [hV1 h1, hV2' h2] at hVV
          exact hUn (hVV ▸ hW')
        · by_cases h2 : W' = A ∨ W' = B
          · rw [hV2 h1, hV1' h2] at hVV
            exact hUn (hVV ▸ hW)
          · rw [hV2 h1, hV2' h2] at hVV
            exact hne' hVV
      rw [ih1 V hVm i (hWV hi) j (hVV ▸ hWV' hj)]
      have : mergeGen T τ A B i j = τ := by
        unfold mergeGen
        rw [if_pos]
        rcases hc.1 with rfl | rfl <;> rcases hc.2 with rfl | rfl
        · exact absurd rfl hne'
        · exact Or.inl ⟨hi, hj⟩
        · exact Or.inr ⟨hi, hj⟩
        · exact absurd rfl hne'
      rw [this]
    · exact ih2 V hVm V' hVm' hVV i (hWV hi) j (hWV' hj)

/-! ### The first coalescence of the full system, with the clocks separated -/

section Step

variable {Λ : ℝ ≃o ℝ} {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ : ℝ} {X : Finset ι}

theorem notMem_of_isPair_erase {p : Sym2 (Finset ι)} (h : IsPair (𝒜.erase X) p) : X ∉ p :=
  fun hX => Finset.notMem_erase X 𝒜 (h.2 X hX)

theorem isPair_of_erase {p : Sym2 (Finset ι)} (h : IsPair (𝒜.erase X) p) : IsPair 𝒜 p :=
  ⟨h.1, fun Z hZ => Finset.mem_of_mem_erase (h.2 Z hZ)⟩

theorem isPair_cases {p : Sym2 (Finset ι)} (h : IsPair 𝒜 p) :
    IsPair (𝒜.erase X) p ∨ ∃ Z ∈ 𝒜.erase X, p = s(X, Z) := by
  induction p using Sym2.ind with
  | _ A B =>
    obtain ⟨hAB, hA, hB⟩ := isPair_mk.1 h
    by_cases h1 : A = X
    · subst h1
      exact Or.inr ⟨B, Finset.mem_erase.2 ⟨Ne.symm hAB, hB⟩, rfl⟩
    · by_cases h2 : B = X
      · subst h2
        exact Or.inr ⟨A, Finset.mem_erase.2 ⟨hAB, hA⟩, Sym2.eq_swap⟩
      · exact Or.inl (isPair_mk.2 ⟨hAB, Finset.mem_erase.2 ⟨h1, hA⟩, Finset.mem_erase.2 ⟨h2, hB⟩⟩)

theorem birth_at (T : Gen ι) (X Z : Finset ι) (t₀ : ℝ) :
    birth T Z (birth T X t₀) = max (birth T X t₀) (birth T Z t₀) := by
  have h := birth_max T Z t₀ (birth T X t₀)
  rw [max_eq_right (le_birth T X t₀)] at h
  rw [h, max_comm]

theorem pairRing_comb_mk (Λ : ℝ ≃o ℝ) (T : Gen ι) (t₀ : ℝ) (X Z : Finset ι) (a : Finset ι → ℝ)
    (E : Sym2 (Finset ι) → ℝ) :
    pairRing Λ T t₀ (comb X a E) s(X, Z) = blockRing Λ T (birth T X t₀) a Z := by
  unfold pairRing blockRing
  rw [pairStart_mk, comb_mk, birth_at]

theorem pairRing_comb_of_notMem (Λ : ℝ ≃o ℝ) (T : Gen ι) (t₀ : ℝ) {X : Finset ι}
    {p : Sym2 (Finset ι)} (h : X ∉ p) (a : Finset ι → ℝ) (E : Sym2 (Finset ι) → ℝ) :
    pairRing Λ T t₀ (comb X a E) p = pairRing Λ T t₀ E p := by
  unfold pairRing
  rw [comb_of_notMem h]

/-- If the first block to ring does so before every pair of the rest, `X` joins that block. -/
theorem step_comb_X (hR : Reached 𝒜 T t₀) (hX : X ∈ 𝒜) (hex : (𝒜.erase X).Nonempty)
    {a : Finset ι → ℝ}
    (hties : ∀ W W', W ≠ W' →
      blockRing Λ T (birth T X t₀) a W ≠ blockRing Λ T (birth T X t₀) a W')
    {E : Sym2 (Finset ι) → ℝ}
    (hfirst : ∀ p, IsPair (𝒜.erase X) p →
      (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < pairRing Λ T t₀ E p) :
    step Λ 𝒜 T t₀ (comb X a E)
      = (mergeBlocks 𝒜 X (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2,
        mergeGen T (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 X
          (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2,
        (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1) := by
  have h0 : ∅ ∉ 𝒜.erase X := fun h => by
    simpa using hR.nonempty ∅ (Finset.mem_of_mem_erase h)
  obtain ⟨hmem, hval, hle⟩ := blockAttach_spec Λ T (birth T X t₀) h0 hex a
  set ba := blockAttach Λ (𝒜.erase X) T (birth T X t₀) a with hba
  have hZ : ba.2 ∈ 𝒜 := Finset.mem_of_mem_erase hmem
  have hZX : X ≠ ba.2 := (Finset.ne_of_mem_erase hmem).symm
  have hC : IsPair 𝒜 s(X, ba.2) := isPair_mk.2 ⟨hZX, hX, hZ⟩
  have hfp := firstPair_eq_of_unique Λ 𝒜 T t₀ (comb X a E) hC (fun C' hC' hne' => by
    rw [pairRing_comb_mk, ← hval]
    rcases isPair_cases (X := X) hC' with h | ⟨W, hW, rfl⟩
    · rw [pairRing_comb_of_notMem Λ T t₀ (notMem_of_isPair_erase h)]
      exact hfirst C' h
    · rw [pairRing_comb_mk]
      have hWne : W ≠ ba.2 := fun h => hne' (by rw [h])
      exact lt_of_le_of_ne (hle W hW) (by rw [hval]; exact hties _ _ (Ne.symm hWne)))
  rw [pairRing_comb_mk, ← hval] at hfp
  exact step_eq_of_firstPair hfp hC

/-- If a pair of the rest rings before every block, the full system makes the rest's step. -/
theorem step_comb_rest (hR : Reached 𝒜 T t₀) (hX : X ∈ 𝒜) {a : Finset ι → ℝ}
    {E : Sym2 (Finset ι) → ℝ} (hpair : ∃ p, IsPair (𝒜.erase X) p)
    (hnoties : ∀ p q, p ≠ q → pairRing Λ T t₀ E p ≠ pairRing Λ T t₀ E q)
    (hlt : (firstPair Λ (𝒜.erase X) T t₀ E).1
      < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1) :
    ∃ Y Z : Finset ι, Y ∈ 𝒜.erase X ∧ Z ∈ 𝒜.erase X ∧ Y ≠ Z ∧
      (firstPair Λ (𝒜.erase X) T t₀ E).1
        = ring Λ (max (birth T Y t₀) (birth T Z t₀)) (E s(Y, Z)) ∧
      step Λ (𝒜.erase X) T t₀ E = (mergeBlocks (𝒜.erase X) Y Z,
        mergeGen T (firstPair Λ (𝒜.erase X) T t₀ E).1 Y Z, (firstPair Λ (𝒜.erase X) T t₀ E).1) ∧
      step Λ 𝒜 T t₀ (comb X a E) = (mergeBlocks 𝒜 Y Z,
        mergeGen T (firstPair Λ (𝒜.erase X) T t₀ E).1 Y Z,
        (firstPair Λ (𝒜.erase X) T t₀ E).1) := by
  have h0 : ∅ ∉ 𝒜.erase X := fun h => by
    simpa using hR.nonempty ∅ (Finset.mem_of_mem_erase h)
  obtain ⟨Y, Z, hY, hZ, hYZ, hfp, hstep⟩ := step_eq Λ (𝒜.erase X) T t₀ hpair E
  obtain ⟨-, -, hmin⟩ := firstPair_spec Λ (𝒜.erase X) T t₀ E hpair
  have hex : (𝒜.erase X).Nonempty := ⟨Y, hY⟩
  obtain ⟨-, -, hle⟩ := blockAttach_spec Λ T (birth T X t₀) h0 hex a
  rw [hfp] at hlt hmin ⊢
  simp only at hlt hmin ⊢
  set σ := ring Λ (max (birth T Y t₀) (birth T Z t₀)) (E s(Y, Z)) with hσ
  have hCr : IsPair (𝒜.erase X) s(Y, Z) := isPair_mk.2 ⟨hYZ, hY, hZ⟩
  have hC : IsPair 𝒜 s(Y, Z) := isPair_of_erase hCr
  have hring : pairRing Λ T t₀ E s(Y, Z) = σ := rfl
  have hfp' := firstPair_eq_of_unique Λ 𝒜 T t₀ (comb X a E) hC (fun C' hC' hne' => by
    rw [pairRing_comb_of_notMem Λ T t₀ (notMem_of_isPair_erase hCr), hring]
    rcases isPair_cases (X := X) hC' with h | ⟨W, hW, rfl⟩
    · rw [pairRing_comb_of_notMem Λ T t₀ (notMem_of_isPair_erase h)]
      exact lt_of_le_of_ne (hmin C' h) (by rw [← hring]; exact hnoties _ _ (Ne.symm hne'))
    · rw [pairRing_comb_mk]
      exact lt_of_lt_of_le hlt (hle W hW))
  rw [pairRing_comb_of_notMem Λ T t₀ (notMem_of_isPair_erase hCr), hring] at hfp'
  exact ⟨Y, Z, hY, hZ, hYZ, rfl, hstep, step_eq_of_firstPair hfp' hC⟩

end Step

/-! ### The main identity -/

theorem reMean_eq (Λ : ℝ ≃o ℝ) (X : Finset ι) (F : Gen ι → ℝ≥0∞) (R : Gen ι) (τ : ℝ) :
    reMean Λ X F R τ = ∫⁻ a, (fun hc : ℝ × Finset ι => F (graft X R hc.1 hc.2))
      (attachAlarm Λ (Finset.univ \ X) R τ a) ∂clocks (Finset ι) := rfl

theorem measurable_indicator_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S : Set β} (hS : MeasurableSet S) {g : α × β → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun w : α × β => S.indicator (fun b => g (w.1, b)) w.2 := by
  have h : (fun w : α × β => S.indicator (fun b => g (w.1, b)) w.2)
      = (Prod.snd ⁻¹' S).indicator g := by
    funext w
    by_cases hw : w.2 ∈ S
    · have hw' : w ∈ Prod.snd ⁻¹' S := hw
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
    · have hw' : w ∉ Prod.snd ⁻¹' S := hw
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
  rw [h]
  exact hg.indicator (measurable_snd hS)

theorem measurable_indicator_rel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : α → β → Prop} (hP : MeasurableSet {w : α × β | P w.1 w.2}) {g : α → β → ℝ≥0∞}
    (hg : Measurable fun w : α × β => g w.1 w.2) :
    Measurable fun w : α × β => {b | P w.1 b}.indicator (fun b => g w.1 b) w.2 := by
  have h : (fun w : α × β => {b | P w.1 b}.indicator (fun b => g w.1 b) w.2)
      = {w : α × β | P w.1 w.2}.indicator (fun w => g w.1 w.2) := by
    funext w
    by_cases hw : P w.1 w.2
    · have h1 : w.2 ∈ {b | P w.1 b} := hw
      have h2 : w ∈ {w : α × β | P w.1 w.2} := hw
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : w.2 ∉ {b | P w.1 b} := hw
      have h2 : w ∉ {w : α × β | P w.1 w.2} := hw
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [h]
  exact hg.indicator hP

theorem joint_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {b : β → ℝ}
    (hb : Measurable b) {s : α → ℝ} (hs : Measurable s) {g1 : α × β → ℝ≥0∞}
    (hg1 : Measurable g1) {g2 : α → ℝ≥0∞} (hg2 : Measurable g2) :
    Measurable fun w : α × β => {a | b a < s w.1}.indicator (fun a => g1 (w.1, a)) w.2
      + {a | s w.1 < b a}.indicator (fun _ => g2 w.1) w.2 := by
  have hS1 : MeasurableSet {w : α × β | b w.2 < s w.1} :=
    measurableSet_lt (hb.comp measurable_snd) (hs.comp measurable_fst)
  have hS2 : MeasurableSet {w : α × β | s w.1 < b w.2} :=
    measurableSet_lt (hs.comp measurable_fst) (hb.comp measurable_snd)
  have hj1 := measurable_indicator_rel (P := fun (x : α) (a : β) => b a < s x) hS1
    (g := fun x a => g1 (x, a)) hg1
  have hj2 := measurable_indicator_rel (P := fun (x : α) (a : β) => s x < b a) hS2
    (g := fun x _ => g2 x) (hg2.comp measurable_fst)
  exact hj1.add hj2

theorem measurable_lintegral_coal_comp {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (Λ : ℝ ≃o ℝ) (k : ℕ) {Φ : Y × Gen ι → ℝ≥0∞} (hΦ : Measurable Φ) {y : Z → Y} (hy : Measurable y)
    {st : Z → Finset (Finset ι) × Gen ι × ℝ} (hst : Measurable st) :
    Measurable fun z => ∫⁻ R, Φ (y z, R) ∂coal Λ k (st z).1 (st z).2.1 (st z).2.2 :=
  Measurable.comp (g := fun z : Y × Finset (Finset ι) × Gen ι × ℝ =>
      ∫⁻ R, Φ (z.1, R) ∂coal Λ k z.2.1 z.2.2.1 z.2.2.2) (f := fun z => (y z, st z))
    (measurable_lintegral_coal Λ k hΦ) (hy.prodMk hst)

theorem measurable_reMean_at (Λ : ℝ ≃o ℝ) (X : Finset ι) {F : Gen ι → ℝ≥0∞} (hF : Measurable F)
    (τ : ℝ) : Measurable fun R : Gen ι => reMean Λ X F R τ :=
  Measurable.comp (g := fun z : ℝ × Gen ι => reMean Λ X F z.2 z.1) (f := fun R => (τ, R))
    (measurable_reMean Λ X hF) (measurable_const.prodMk measurable_id)

section Main

attribute [local irreducible] step firstPair run attachAlarm graft blockAttach

variable {Λ : ℝ ≃o ℝ} {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ : ℝ} {X : Finset ι}

theorem tips_eq_univ (h : Valid 𝒜) : tips 𝒜 = Finset.univ := by
  ext i
  simp only [tips, Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
  exact h.cover i

theorem mem_rest_iff (h : Valid 𝒜) (hX : X ∈ 𝒜) (i : ι) :
    i ∈ Finset.univ \ X ↔ ∃ W ∈ 𝒜.erase X, i ∈ W := by
  constructor
  · intro hi
    have hiX : i ∉ X := (Finset.mem_sdiff.1 hi).2
    obtain ⟨Z, hZ, hiZ⟩ := h.cover i
    exact ⟨Z, Finset.mem_erase.2 ⟨fun hZX => hiX (hZX ▸ hiZ), hZ⟩, hiZ⟩
  · rintro ⟨W, hW, hiW⟩
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hiX => ?_⟩
    exact Finset.disjoint_left.1 (h.disjoint W (Finset.mem_of_mem_erase hW) X hX
      (Finset.ne_of_mem_erase hW)) hiW hiX

theorem birth_eq_of_le (T : Gen ι) (Z : Finset ι) {s ρ : ℝ} (h1 : s ≤ ρ)
    (h2 : birth T Z s ≤ ρ) : birth T Z ρ = ρ := by
  have h := birth_max T Z s ρ
  rw [max_eq_right h1] at h
  rw [h]; exact max_eq_right h2

theorem erase_mergeBlocks {Y Z : Finset ι} (hXY : X ≠ Y ∪ Z) :
    (mergeBlocks 𝒜 Y Z).erase X = mergeBlocks (𝒜.erase X) Y Z := by
  ext W
  simp only [Finset.mem_erase, mem_mergeBlocks]
  constructor
  · rintro ⟨hWX, h | ⟨h1, h2, h3⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨hWX, h1⟩, h2, h3⟩
  · rintro (h | ⟨⟨hWX, h1⟩, h2, h3⟩)
    · exact ⟨fun hW => hXY (hW.symm.trans h), Or.inl h⟩
    · exact ⟨hWX, Or.inr ⟨h1, h2, h3⟩⟩

/-- The first block to ring does so after the birth of `X`, and both are born by then. -/
theorem blockAttach_facts (hR : Reached 𝒜 T t₀) (hX : X ∈ 𝒜)
    (hex : (𝒜.erase X).Nonempty) {a : Finset ι → ℝ} (ha : ∀ C, 0 < a C) :
    (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2 ∈ (𝒜.erase X) ∧ t₀ ≤ (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 ∧
      birth T X (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 = (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 ∧
      birth T (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 = (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 := by
  have h0 : ∅ ∉ (𝒜.erase X) := fun h => by
    simpa using hR.nonempty ∅ (Finset.mem_of_mem_erase h)
  obtain ⟨hmem, hval, -⟩ := blockAttach_spec Λ T (birth T X t₀) h0 hex a
  have hpos := lt_ring Λ (birth T (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2 (birth T X t₀)) (ha (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2)
  have h1 := le_birth T (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2 (birth T X t₀)
  have h2 := le_birth T X t₀
  have hρ : (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 = ring Λ (birth T (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2 (birth T X t₀)) (a (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2) := hval
  refine ⟨hmem, by linarith, birth_eq_of_le T X (s := t₀) (by linarith) (by linarith),
    birth_eq_of_le T _ (s := (birth T X t₀)) (by linarith) (by linarith)⟩

/-- If `X` joins a block before any pair of the rest merges, the tree is that of the rest
started at that time, with `X` grafted on the block. -/
theorem coal_X_first (hR : Reached 𝒜 T t₀) (hX : X ∈ 𝒜)
    (hex : (𝒜.erase X).Nonempty) (k : ℕ) (hk : 𝒜.card ≤ k + 2) {a : Finset ι → ℝ}
    (ha : ∀ C, 0 < a C)
    (hties : ∀ W W', W ≠ W' → blockRing Λ T (birth T X t₀) a W ≠ blockRing Λ T (birth T X t₀) a W')
    {E : Sym2 (Finset ι) → ℝ}
    (hfirst : ∀ p, IsPair (𝒜.erase X) p → (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < pairRing Λ T t₀ E p)
    {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, F G ∂coal Λ k (step Λ 𝒜 T t₀ (comb X a E)).1 (step Λ 𝒜 T t₀ (comb X a E)).2.1 (step Λ 𝒜 T t₀ (comb X a E)).2.2
      = ∫⁻ R, F (graft X R (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2) ∂coal Λ k (𝒜.erase X) T (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 := by
  obtain ⟨hmem, -, hbX, hbZ⟩ := blockAttach_facts hR hX hex ha
  rw [step_comb_X hR hX hex hties hfirst]
  exact lintegral_coal_merge (k := k) (𝒜 := 𝒜) (T := T) (σ := (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1) hX
    (Finset.mem_of_mem_erase hmem) (Finset.ne_of_mem_erase hmem).symm hR.disjoint hR.nonempty
    (tips_eq_univ hR.toValid) hbX hbZ hk hF

theorem lintegral_coal_congr_pos {f g : Gen ι → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ)
    (h : ∀ Es : Fin k → Sym2 (Finset ι) → ℝ, (∀ i p, 0 ≤ Es i p) →
      f (run Λ k 𝒜 T t Es) = g (run Λ k 𝒜 T t Es)) :
    ∫⁻ R, f R ∂coal Λ k 𝒜 T t = ∫⁻ R, g R ∂coal Λ k 𝒜 T t := by
  unfold coal
  rw [lintegral_map hf (measurable_run_clocks _ _ _ _ _),
    lintegral_map hg (measurable_run_clocks _ _ _ _ _)]
  refine lintegral_congr_ae ?_
  filter_upwards [pi_clocks_pos_ae k (Sym2 (Finset ι))] with Es hEs
  exact h Es fun i p => (hEs i p).le

/-- The mean of `F` over the genealogies of a state with `X` grafted at the point `hc`. -/
noncomputable def graftMean (Λ : ℝ ≃o ℝ) (k : ℕ) (X : Finset ι) (F : Gen ι → ℝ≥0∞)
    (s : Finset (Finset ι) × Gen ι × ℝ) (hc : ℝ × Finset ι) : ℝ≥0∞ :=
  ∫⁻ R, F (graft X R hc.1 hc.2) ∂coal Λ k s.1 s.2.1 s.2.2

theorem measurable_graft_F (X : Finset ι) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun z : (ℝ × Finset ι) × Gen ι => F (graft X z.2 z.1.1 z.1.2) := by
  have h0 : Measurable fun z : (ℝ × Finset ι) × Gen ι =>
      ((z.2, z.1.1, z.1.2) : Gen ι × ℝ × Finset ι) :=
    measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))
  exact hF.comp ((measurable_graft_key X).comp h0)

theorem measurable_graftMean (Λ : ℝ ≃o ℝ) (k : ℕ) (X : Finset ι) {F : Gen ι → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable fun z : (ℝ × Finset ι) × Finset (Finset ι) × Gen ι × ℝ =>
      graftMean Λ k X F z.2 z.1 :=
  measurable_lintegral_coal Λ k (measurable_graft_F X hF)

theorem measurable_graft_F_at (X : Finset ι) {F : Gen ι → ℝ≥0∞} (hF : Measurable F)
    (c : ℝ × Finset ι) : Measurable fun R : Gen ι => F (graft X R c.1 c.2) :=
  Measurable.comp (g := fun z : (ℝ × Finset ι) × Gen ι => F (graft X z.2 z.1.1 z.1.2))
    (f := fun R => (c, R)) (measurable_graft_F X hF) (measurable_const.prodMk measurable_id)

theorem measurable_graftMean_comp {Z : Type*} [MeasurableSpace Z] (Λ : ℝ ≃o ℝ) (k : ℕ)
    (X : Finset ι) {F : Gen ι → ℝ≥0∞} (hF : Measurable F)
    {st : Z → Finset (Finset ι) × Gen ι × ℝ} (hst : Measurable st)
    {hc : Z → ℝ × Finset ι} (hhc : Measurable hc) :
    Measurable fun z => graftMean Λ k X F (st z) (hc z) :=
  measurable_lintegral_coal_comp Λ k
    (Φ := fun z : (ℝ × Finset ι) × Gen ι => F (graft X z.2 z.1.1 z.1.2))
    (measurable_graft_F X hF) hhc hst

/-- After the first coalescence of the rest: the mean of `F` over the rest of its run and the
reattachment of `X` from that coalescence on. -/
noncomputable def restMean (Λ : ℝ ≃o ℝ) (k : ℕ) (X : Finset ι) (F : Gen ι → ℝ≥0∞)
    (rest : Finset (Finset ι)) (T : Gen ι) (t₀ t : ℝ) (E : Sym2 (Finset ι) → ℝ) : ℝ≥0∞ :=
  ∫⁻ R, reMean Λ X F R (max t (firstPair Λ rest T t₀ E).1)
    ∂coal Λ k (step Λ rest T t₀ E).1 (step Λ rest T t₀ E).2.1 (step Λ rest T t₀ E).2.2

theorem measurable_restMean (Λ : ℝ ≃o ℝ) (k : ℕ) (X : Finset ι) {F : Gen ι → ℝ≥0∞}
    (hF : Measurable F) (rest : Finset (Finset ι)) (T : Gen ι) (t₀ t : ℝ) :
    Measurable (restMean Λ k X F rest T t₀ t) :=
  measurable_lintegral_coal_comp Λ k (Φ := fun z : ℝ × Gen ι => reMean Λ X F z.2 z.1)
    (measurable_reMean Λ X hF) (y := fun E => max t (firstPair Λ rest T t₀ E).1)
    (measurable_const.max (measurable_firstPair_clocks Λ rest T t₀).fst)
    (st := fun E => step Λ rest T t₀ E) (measurable_step_clocks Λ rest T t₀)

theorem left_expand (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (X : Finset ι) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, F G ∂coal Λ (k + 1) 𝒜 T t₀
      = ∫⁻ a, ∫⁻ E, ∫⁻ G, F G ∂coal Λ k (step Λ 𝒜 T t₀ (comb X a E)).1 (step Λ 𝒜 T t₀ (comb X a E)).2.1 (step Λ 𝒜 T t₀ (comb X a E)).2.2
          ∂clocks (Sym2 (Finset ι)) ∂clocks (Finset ι) := by
  rw [lintegral_coal_succ Λ k 𝒜 T t₀ hF]
  have hg : Measurable fun E' : Sym2 (Finset ι) → ℝ =>
      ∫⁻ G, F G ∂coal Λ k (step Λ 𝒜 T t₀ E').1 (step Λ 𝒜 T t₀ E').2.1
        (step Λ 𝒜 T t₀ E').2.2 :=
    measurable_lintegral_coal_comp (Y := Unit) Λ k (Φ := fun z : Unit × Gen ι => F z.2)
      (hF.comp measurable_snd) (y := fun _ => ()) measurable_const
      (st := fun E' => step Λ 𝒜 T t₀ E') (measurable_step_clocks Λ 𝒜 T t₀)
  exact lintegral_clocks_comb X hg

/-- The right side after the first coalescence of the rest, split at that coalescence. -/
theorem right_inner (hR : Reached 𝒜 T t₀) (hX : X ∈ 𝒜) (k : ℕ)
    (hk : (𝒜.erase X).card ≤ k + 2) (hpair : ∃ p, IsPair (𝒜.erase X) p) (hex : (𝒜.erase X).Nonempty)
    {F : Gen ι → ℝ≥0∞} (hF : Measurable F) (E : Sym2 (Finset ι) → ℝ) :
    ∫⁻ R, reMean Λ X F R (birth T X t₀) ∂coal Λ k (step Λ (𝒜.erase X) T t₀ E).1 (step Λ (𝒜.erase X) T t₀ E).2.1 (step Λ (𝒜.erase X) T t₀ E).2.2
      = ∫⁻ a, ({a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) a
        + {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun _ => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) a) ∂clocks (Finset ι) := by
  have hdisj : ∀ Z ∈ (𝒜.erase X), ∀ Z' ∈ (𝒜.erase X), Z ≠ Z' → Disjoint Z Z' := fun Z hZ Z' hZ' h =>
    hR.disjoint Z (Finset.mem_of_mem_erase hZ) Z' (Finset.mem_of_mem_erase hZ') h
  have hne : ∀ Z ∈ (𝒜.erase X), Z.Nonempty := fun Z hZ => hR.nonempty Z (Finset.mem_of_mem_erase hZ)
  have hba := measurable_blockAttach Λ (𝒜.erase X) T (birth T X t₀)
  have hS1 : MeasurableSet {a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1} := measurableSet_lt hba.fst measurable_const
  have hS2 : MeasurableSet {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1} := measurableSet_lt measurable_const hba.fst
  have hj : Measurable fun w : Gen ι × (Finset ι → ℝ) =>
      {a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => F (graft X w.1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2)) w.2 := by
    have hg : Measurable fun w : Gen ι × (Finset ι → ℝ) =>
        F (graft X w.1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) w.2).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) w.2).2) :=
      (measurable_graft_F X hF).comp ((hba.comp measurable_snd).prodMk measurable_fst)
    exact measurable_indicator_snd hS1 hg
  have hD1 : Measurable fun R : Gen ι => ∫⁻ a, {a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => F (graft X R (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2)) a ∂clocks (Finset ι) :=
    Measurable.lintegral_prod_right' (ν := clocks (Finset ι))
      (f := fun w : Gen ι × (Finset ι → ℝ) =>
        {a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => F (graft X w.1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2)) w.2) hj
  have hD2 : ∀ τ : ℝ, Measurable fun R : Gen ι => reMean Λ X F R τ :=
    measurable_reMean_at Λ X hF
  have e1 : ∫⁻ R, reMean Λ X F R (birth T X t₀) ∂coal Λ k (step Λ (𝒜.erase X) T t₀ E).1 (step Λ (𝒜.erase X) T t₀ E).2.1 (step Λ (𝒜.erase X) T t₀ E).2.2
      = ∫⁻ R, (∫⁻ a, {a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => F (graft X R (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2)) a ∂clocks (Finset ι)
          + clocks (Finset ι) {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1} * reMean Λ X F R (max (birth T X t₀) (firstPair Λ (𝒜.erase X) T t₀ E).1))
          ∂coal Λ k (step Λ (𝒜.erase X) T t₀ E).1 (step Λ (𝒜.erase X) T t₀ E).2.1 (step Λ (𝒜.erase X) T t₀ E).2.2 := by
    refine lintegral_coal_congr_pos (hD2 _) (hD1.add ((hD2 _).const_mul _)) Λ k _ _ _
      fun Es hEs => ?_
    obtain ⟨p1, p2⟩ := run_after_step_props k (𝒜.erase X) T t₀ E Es hdisj hne hk hpair hEs
    exact attach_decomp (mem_rest_iff hR.toValid hX) hne hex
      (fun W hW i hi j hj' hij => by
        rw [p1 W hW i hi j hj']
        exact (hR.past W (Finset.mem_of_mem_erase hW) i hi j hj' hij).trans (le_birth T X t₀))
      p2 (fun W hW => birth_congr _ fun i hi j hj' => p1 W hW i hi j hj')
      (F' := fun hc => F (graft X (run Λ k (step Λ (𝒜.erase X) T t₀ E).1 (step Λ (𝒜.erase X) T t₀ E).2.1 (step Λ (𝒜.erase X) T t₀ E).2.2 Es) hc.1 hc.2))
      (Measurable.comp (g := fun z : (ℝ × Finset ι) × Gen ι => F (graft X z.2 z.1.1 z.1.2))
        (f := fun hc : ℝ × Finset ι => (hc, (run Λ k (step Λ (𝒜.erase X) T t₀ E).1 (step Λ (𝒜.erase X) T t₀ E).2.1 (step Λ (𝒜.erase X) T t₀ E).2.2 Es))) (measurable_graft_F X hF)
        (measurable_id.prodMk measurable_const))
  have e2 : ∫⁻ R, (∫⁻ a, {a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => F (graft X R (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2)) a ∂clocks (Finset ι)
          + clocks (Finset ι) {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1} * reMean Λ X F R (max (birth T X t₀) (firstPair Λ (𝒜.erase X) T t₀ E).1))
          ∂coal Λ k (step Λ (𝒜.erase X) T t₀ E).1 (step Λ (𝒜.erase X) T t₀ E).2.1 (step Λ (𝒜.erase X) T t₀ E).2.2
      = ∫⁻ R, ∫⁻ a, {a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => F (graft X R (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2)) a ∂clocks (Finset ι) ∂coal Λ k (step Λ (𝒜.erase X) T t₀ E).1 (step Λ (𝒜.erase X) T t₀ E).2.1 (step Λ (𝒜.erase X) T t₀ E).2.2
        + clocks (Finset ι) {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1} * ∫⁻ R, reMean Λ X F R (max (birth T X t₀) (firstPair Λ (𝒜.erase X) T t₀ E).1) ∂coal Λ k (step Λ (𝒜.erase X) T t₀ E).1 (step Λ (𝒜.erase X) T t₀ E).2.1 (step Λ (𝒜.erase X) T t₀ E).2.2 := by
    rw [lintegral_add_left hD1, lintegral_const_mul _ (hD2 _)]
  have e3 : ∫⁻ R, ∫⁻ a, {a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => F (graft X R (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2)) a ∂clocks (Finset ι) ∂coal Λ k (step Λ (𝒜.erase X) T t₀ E).1 (step Λ (𝒜.erase X) T t₀ E).2.1 (step Λ (𝒜.erase X) T t₀ E).2.2
      = ∫⁻ a, {a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) a
          ∂clocks (Finset ι) := by
    refine (lintegral_lintegral_swap (f := fun (R : Gen ι) (a : Finset ι → ℝ) =>
      {a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => F (graft X R (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2)) a) hj.aemeasurable).trans ?_
    refine lintegral_congr fun a => ?_
    by_cases h : (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1
    · have hm : a ∈ {a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1} := h
      simp only [Set.indicator_of_mem hm]
      rfl
    · have hm : a ∉ {a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1} := h
      simp only [Set.indicator_of_notMem hm, lintegral_zero]
  have e4 : clocks (Finset ι) {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1} * ∫⁻ R, reMean Λ X F R (max (birth T X t₀) (firstPair Λ (𝒜.erase X) T t₀ E).1) ∂coal Λ k (step Λ (𝒜.erase X) T t₀ E).1 (step Λ (𝒜.erase X) T t₀ E).2.1 (step Λ (𝒜.erase X) T t₀ E).2.2
      = ∫⁻ a, {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun _ => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) a
          ∂clocks (Finset ι) := by
    rw [lintegral_indicator_const hS2, mul_comm]
    rfl
  have e5 : ∫⁻ a, ({a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) a
        + {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun _ => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) a) ∂clocks (Finset ι)
      = ∫⁻ a, {a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) a
          ∂clocks (Finset ι)
        + ∫⁻ a, {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun _ => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) a
          ∂clocks (Finset ι) :=
    lintegral_add_left (((measurable_graftMean Λ k X hF).comp
      (hba.prodMk measurable_const)).indicator hS1) _
  rw [e5, e1, e2, e3, e4]

theorem right_joint (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (X : Finset ι)
    (k : ℕ) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun w : (Sym2 (Finset ι) → ℝ) × (Finset ι → ℝ) =>
      ({a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ w.1).1}.indicator (fun a => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ w.1) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) w.2
        + {a | (firstPair Λ (𝒜.erase X) T t₀ w.1).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun _ => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) w.1) w.2) := by
  have hba : Measurable fun a : Finset ι → ℝ => (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a) :=
    measurable_blockAttach Λ (𝒜.erase X) T (birth T X t₀)
  have hst : Measurable fun w : (Sym2 (Finset ι) → ℝ) × (Finset ι → ℝ) => (step Λ (𝒜.erase X) T t₀ w.1) :=
    Measurable.comp (g := step Λ (𝒜.erase X) T t₀) (f := Prod.fst)
      (measurable_step_clocks Λ (𝒜.erase X) T t₀) measurable_fst
  have hhc : Measurable fun w : (Sym2 (Finset ι) → ℝ) × (Finset ι → ℝ) => (blockAttach Λ (𝒜.erase X) T (birth T X t₀) w.2) :=
    Measurable.comp (g := fun a : Finset ι → ℝ => (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) (f := Prod.snd) hba measurable_snd
  exact joint_aux (b := fun a : Finset ι → ℝ => (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1) hba.fst
    (s := fun E : Sym2 (Finset ι) → ℝ => (firstPair Λ (𝒜.erase X) T t₀ E).1)
    (measurable_firstPair_clocks Λ (𝒜.erase X) T t₀).fst
    (g1 := fun w : (Sym2 (Finset ι) → ℝ) × (Finset ι → ℝ) =>
      graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ w.1) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) w.2))
    (measurable_graftMean_comp Λ k X hF hst hhc)
    (g2 := restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀))
    (measurable_restMean Λ k X hF (𝒜.erase X) T t₀ (birth T X t₀))

theorem right_swap (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (X : Finset ι)
    (k : ℕ) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ E, ∫⁻ a, ({a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) a
        + {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun _ => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) a) ∂clocks (Finset ι) ∂clocks (Sym2 (Finset ι))
      = ∫⁻ a, ∫⁻ E, ({a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) a
        + {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun _ => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) a) ∂clocks (Sym2 (Finset ι)) ∂clocks (Finset ι) :=
  lintegral_lintegral_swap (μ := clocks (Sym2 (Finset ι))) (ν := clocks (Finset ι))
    (f := fun (E : Sym2 (Finset ι) → ℝ) (a : Finset ι → ℝ) =>
      ({a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) a
        + {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun _ => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) a)) (right_joint Λ 𝒜 T t₀ X k hF).aemeasurable

theorem right_first (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (X : Finset ι)
    (k : ℕ) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ R, reMean Λ X F R (birth T X t₀) ∂coal Λ (k + 1) (𝒜.erase X) T t₀
      = ∫⁻ E, ∫⁻ R, reMean Λ X F R (birth T X t₀) ∂coal Λ k (step Λ (𝒜.erase X) T t₀ E).1 (step Λ (𝒜.erase X) T t₀ E).2.1 (step Λ (𝒜.erase X) T t₀ E).2.2 ∂clocks (Sym2 (Finset ι)) :=
  lintegral_coal_succ Λ k (𝒜.erase X) T t₀ (measurable_reMean_at Λ X hF (birth T X t₀))

theorem right_expand (hR : Reached 𝒜 T t₀) (hX : X ∈ 𝒜) (k : ℕ)
    (hk : (𝒜.erase X).card ≤ k + 2) (hpair : ∃ p, IsPair (𝒜.erase X) p) (hex : (𝒜.erase X).Nonempty)
    {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ R, reMean Λ X F R (birth T X t₀) ∂coal Λ (k + 1) (𝒜.erase X) T t₀
      = ∫⁻ a, ∫⁻ E, ({a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) a
        + {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun _ => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) a)
          ∂clocks (Sym2 (Finset ι)) ∂clocks (Finset ι) := by
  rw [right_first Λ 𝒜 T t₀ X k hF, ← right_swap Λ 𝒜 T t₀ X k hF]
  exact lintegral_congr fun E => right_inner hR hX k hk hpair hex hF E

/-- For given clocks of the blocks, the two sides agree after integrating the clocks of the
pairs of the rest. -/
theorem per_a (k : ℕ) {F : Gen ι → ℝ≥0∞} (hF : Measurable F)
    (IH : ∀ (𝒜' : Finset (Finset ι)) (T' : Gen ι) (t₀' : ℝ), Reached 𝒜' T' t₀' →
      𝒜'.card = k + 2 → X ∈ 𝒜' →
      ∫⁻ G, F G ∂coal Λ (k + 1) 𝒜' T' t₀'
        = ∫⁻ R, reMean Λ X F R (birth T' X t₀') ∂coal Λ k (𝒜'.erase X) T' t₀')
    (hR : Reached 𝒜 T t₀) (hcard : 𝒜.card = k + 3) (hX : X ∈ 𝒜)
    (hpair : ∃ p, IsPair (𝒜.erase X) p) (hex : (𝒜.erase X).Nonempty) {a : Finset ι → ℝ}
    (ha : ∀ C, 0 < a C)
    (hties : ∀ W W', W ≠ W' → blockRing Λ T (birth T X t₀) a W ≠ blockRing Λ T (birth T X t₀) a W') :
    ∫⁻ E, ∫⁻ G, F G ∂coal Λ (k + 1) (step Λ 𝒜 T t₀ (comb X a E)).1 (step Λ 𝒜 T t₀ (comb X a E)).2.1 (step Λ 𝒜 T t₀ (comb X a E)).2.2 ∂clocks (Sym2 (Finset ι))
      = ∫⁻ E, ({a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) a
        + {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun _ => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) a) ∂clocks (Sym2 (Finset ι)) := by
  obtain ⟨hmem, ht0ρ, -, -⟩ := blockAttach_facts hR hX hex ha
  have hfpm := (measurable_firstPair_clocks Λ (𝒜.erase X) T t₀).fst
  have hS1 : MeasurableSet {E | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1} := measurableSet_lt measurable_const hfpm
  have hS2 : MeasurableSet {E | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1} := measurableSet_lt hfpm measurable_const
  -- the left side, case by case
  have hL : ∫⁻ E, ∫⁻ G, F G ∂coal Λ (k + 1) (step Λ 𝒜 T t₀ (comb X a E)).1 (step Λ 𝒜 T t₀ (comb X a E)).2.1 (step Λ 𝒜 T t₀ (comb X a E)).2.2 ∂clocks (Sym2 (Finset ι))
      = ∫⁻ E, ({E | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun _ => (∫⁻ R, F (graft X R (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2) ∂coal Λ (k + 1) (𝒜.erase X) T (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1)) E
          + {E | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun E => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) E)
          ∂clocks (Sym2 (Finset ι)) := by
    refine lintegral_congr_ae ?_
    have hEρ : ∀ᵐ E ∂clocks (Sym2 (Finset ι)), ∀ p, pairRing Λ T t₀ E p ≠ (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 := by
      rw [ae_all_iff]; intro p
      filter_upwards [clocks_coord_ne (P := Sym2 (Finset ι)) p
        (Λ (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 - Λ (pairStart T t₀ p))] with E hE h
      apply hE
      have h' := congrArg Λ h
      unfold pairRing at h'
      rw [apply_ring] at h'
      linarith
    filter_upwards [clocks_pos_ae (P := Sym2 (Finset ι)), ae_no_ties (Λ := Λ) T t₀, hEρ]
      with E hEpos hnt hEρ
    show ∫⁻ G, F G ∂coal Λ (k + 1) (step Λ 𝒜 T t₀ (comb X a E)).1 (step Λ 𝒜 T t₀ (comb X a E)).2.1 (step Λ 𝒜 T t₀ (comb X a E)).2.2
      = {E | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun _ => (∫⁻ R, F (graft X R (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2) ∂coal Λ (k + 1) (𝒜.erase X) T (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1)) E
          + {E | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun E => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) E
    by_cases hlt : (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1
    · obtain ⟨Y, Z, hY, hZ, hYZ, hfp, hstepr, hstep⟩ := step_comb_rest hR hX hpair hnt hlt
      have hY' := Finset.mem_of_mem_erase hY
      have hZ' := Finset.mem_of_mem_erase hZ
      have hXY : X ≠ Y := (Finset.ne_of_mem_erase hY).symm
      have hXZ : X ≠ Z := (Finset.ne_of_mem_erase hZ).symm
      have hσ : t₀ ≤ (firstPair Λ (𝒜.erase X) T t₀ E).1 := by
        rw [hfp]
        exact (le_birth T Y t₀).trans ((le_max_left _ _).trans (le_ring Λ _ (hEpos s(Y, Z)).le))
      have hm1 : E ∉ {E | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1} := fun h => absurd h (not_lt.2 hlt.le)
      have hm2 : E ∈ {E | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1} := hlt
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, zero_add]
      have e1 : ∫⁻ G, F G ∂coal Λ (k + 1) (step Λ 𝒜 T t₀ (comb X a E)).1 (step Λ 𝒜 T t₀ (comb X a E)).2.1 (step Λ 𝒜 T t₀ (comb X a E)).2.2
          = ∫⁻ G, F G ∂coal Λ (k + 1) (mergeBlocks 𝒜 Y Z) (mergeGen T (firstPair Λ (𝒜.erase X) T t₀ E).1 Y Z) (firstPair Λ (𝒜.erase X) T t₀ E).1 := by
        rw [hstep]
      have e2 : restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E
          = ∫⁻ R, reMean Λ X F R (max (birth T X t₀) (firstPair Λ (𝒜.erase X) T t₀ E).1)
              ∂coal Λ k (mergeBlocks (𝒜.erase X) Y Z) (mergeGen T (firstPair Λ (𝒜.erase X) T t₀ E).1 Y Z) (firstPair Λ (𝒜.erase X) T t₀ E).1 := by
        unfold restMean
        rw [hstepr]
      have herase := erase_mergeBlocks (𝒜 := 𝒜) (X := X) (Y := Y) (Z := Z)
        (fun h => union_notMem hR.disjoint hR.nonempty hY' hZ' hYZ (h ▸ hX))
      have hbirth : birth (mergeGen T (firstPair Λ (𝒜.erase X) T t₀ E).1 Y Z) X (firstPair Λ (𝒜.erase X) T t₀ E).1 = max (birth T X t₀) (firstPair Λ (𝒜.erase X) T t₀ E).1 := by
        have h1 : birth (mergeGen T (firstPair Λ (𝒜.erase X) T t₀ E).1 Y Z) X (firstPair Λ (𝒜.erase X) T t₀ E).1 = birth T X (firstPair Λ (𝒜.erase X) T t₀ E).1 := by
          refine birth_congr _ fun i hi j hj => ?_
          unfold mergeGen
          rw [if_neg]
          rintro (⟨h1, -⟩ | ⟨-, h2⟩)
          · exact Finset.disjoint_left.1 (hR.disjoint X hX Y hY' hXY) hi h1
          · exact Finset.disjoint_left.1 (hR.disjoint X hX Y hY' hXY) hj h2
        rw [h1]
        have h2 := birth_max T X t₀ (firstPair Λ (𝒜.erase X) T t₀ E).1
        rw [max_eq_right hσ] at h2
        exact h2
      rw [e1, e2, IH _ _ _ (hR.merge hY' hZ' hYZ hσ)
        (by have := card_mergeBlocks hR.toValid hY' hZ' hYZ; omega)
        (mem_mergeBlocks.2 (Or.inr ⟨hX, hXY, hXZ⟩)), herase, hbirth]
    · have hfs := firstPair_spec Λ (𝒜.erase X) T t₀ E hpair
      have hne' : (firstPair Λ (𝒜.erase X) T t₀ E).1 ≠ (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 := by rw [hfs.2.1]; exact hEρ _
      have hgt : (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1 := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne')
      have hm1 : E ∈ {E | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1} := hgt
      have hm2 : E ∉ {E | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1} := hlt
      rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, add_zero]
      exact coal_X_first hR hX hex (k + 1) (by omega) ha hties
        (fun p hp => lt_of_lt_of_le hgt (hfs.2.2 p hp)) hF
  -- the part of the right side on which `X` joins first
  have hmid : ∫⁻ E, {E | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun E => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) E
        ∂clocks (Sym2 (Finset ι))
      = ∫⁻ E, {E | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun _ => (∫⁻ R, F (graft X R (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2) ∂coal Λ (k + 1) (𝒜.erase X) T (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1)) E ∂clocks (Sym2 (Finset ι)) := by
    have hG : Measurable fun s : Finset (Finset ι) × Gen ι × ℝ =>
        graftMean Λ k X F s (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a) :=
      measurable_graftMean_comp Λ k X hF (st := fun s => s) measurable_id
        (hc := fun _ => (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) measurable_const
    have h1 := lintegral_step_restart (Λ := Λ) (𝒜.erase X) T t₀ (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 hpair hG
    have h2 := lintegral_step_restart (Λ := Λ) (𝒜.erase X) T t₀ (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 hpair
      (G := fun _ => (∫⁻ R, F (graft X R (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2) ∂coal Λ (k + 1) (𝒜.erase X) T (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1)) measurable_const
    have h3 : ∫⁻ E, graftMean Λ k X F (step Λ (𝒜.erase X) T (max t₀ (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1) E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)
        ∂clocks (Sym2 (Finset ι)) = (∫⁻ R, F (graft X R (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2) ∂coal Λ (k + 1) (𝒜.erase X) T (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1) := by
      rw [max_eq_right ht0ρ]
      exact (lintegral_coal_succ Λ k (𝒜.erase X) T (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1
        (F := fun R => F (graft X R (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2))
        (measurable_graft_F_at X hF (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a))).symm
    rw [h3] at h1
    rw [lintegral_const, measure_univ, mul_one] at h2
    exact h1.trans h2.symm
  have hRsplit : ∫⁻ E, ({a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) a
        + {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun _ => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) a) ∂clocks (Sym2 (Finset ι))
      = ∫⁻ E, {E | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun E => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) E
          ∂clocks (Sym2 (Finset ι))
        + ∫⁻ E, {E | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun E => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) E
          ∂clocks (Sym2 (Finset ι)) := by
    have hform : ∀ E : Sym2 (Finset ι) → ℝ, ({a | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun a => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) a
        + {a | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun _ => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) a)
        = {E | (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 < (firstPair Λ (𝒜.erase X) T t₀ E).1}.indicator (fun E => graftMean Λ k X F (step Λ (𝒜.erase X) T t₀ E) (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) E
          + {E | (firstPair Λ (𝒜.erase X) T t₀ E).1 < (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1}.indicator (fun E => restMean Λ k X F (𝒜.erase X) T t₀ (birth T X t₀) E) E := fun E => rfl
    rw [lintegral_congr hform]
    exact lintegral_add_left ((measurable_graftMean_comp Λ k X hF
      (st := fun E => (step Λ (𝒜.erase X) T t₀ E)) (measurable_step_clocks Λ (𝒜.erase X) T t₀)
      (hc := fun _ => (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a)) measurable_const).indicator hS1) _
  rw [hL, hRsplit, hmid, lintegral_add_left (measurable_const.indicator hS1)]

theorem sc_step (k : ℕ) {F : Gen ι → ℝ≥0∞} (hF : Measurable F)
    (IH : ∀ (𝒜' : Finset (Finset ι)) (T' : Gen ι) (t₀' : ℝ), Reached 𝒜' T' t₀' →
      𝒜'.card = k + 2 → X ∈ 𝒜' →
      ∫⁻ G, F G ∂coal Λ (k + 1) 𝒜' T' t₀'
        = ∫⁻ R, reMean Λ X F R (birth T' X t₀') ∂coal Λ k (𝒜'.erase X) T' t₀')
    (hR : Reached 𝒜 T t₀) (hcard : 𝒜.card = k + 3) (hX : X ∈ 𝒜) :
    ∫⁻ G, F G ∂coal Λ (k + 2) 𝒜 T t₀
      = ∫⁻ R, reMean Λ X F R (birth T X t₀) ∂coal Λ (k + 1) (𝒜.erase X) T t₀ := by
  have hcr : (𝒜.erase X).card = k + 2 := by rw [Finset.card_erase_of_mem hX, hcard]; rfl
  have hpair := exists_isPair_of_two_le (𝒜 := (𝒜.erase X)) (by omega)
  have hex : (𝒜.erase X).Nonempty := Finset.card_pos.1 (by omega)
  refine (left_expand Λ (k + 1) 𝒜 T t₀ X hF).trans ?_
  refine Eq.trans ?_ (right_expand hR hX k (by omega) hpair hex hF).symm
  refine lintegral_congr_ae ?_
  filter_upwards [ae_goodA T (birth T X t₀)] with a ha
  exact per_a k hF IH hR hcard hX hpair hex ha.1 ha.2

theorem sc_zero {F : Gen ι → ℝ≥0∞} (hF : Measurable F)
    (hR : Reached 𝒜 T t₀) (hcard : 𝒜.card = 2) (hX : X ∈ 𝒜) :
    ∫⁻ G, F G ∂coal Λ 1 𝒜 T t₀
      = ∫⁻ R, reMean Λ X F R (birth T X t₀) ∂coal Λ 0 (𝒜.erase X) T t₀ := by
  have hcr : (𝒜.erase X).card = 1 := by rw [Finset.card_erase_of_mem hX, hcard]
  have hex : (𝒜.erase X).Nonempty := Finset.card_pos.1 (by omega)
  have hone : ∀ W ∈ (𝒜.erase X), ∀ W' ∈ (𝒜.erase X), W = W' := Finset.card_le_one.1 hcr.le
  have hnopair : ∀ p, ¬ IsPair (𝒜.erase X) p := by
    intro p
    induction p using Sym2.ind with
    | _ A B =>
      intro h
      obtain ⟨hAB, hA, hB⟩ := isPair_mk.1 h
      exact hAB (hone A hA B hB)
  have hne : ∀ Z ∈ (𝒜.erase X), Z.Nonempty := fun Z hZ => hR.nonempty Z (Finset.mem_of_mem_erase hZ)
  have h0 : ∅ ∉ (𝒜.erase X) := fun h => by simpa using hne ∅ h
  have hm : Measurable fun R : Gen ι => reMean Λ X F R (birth T X t₀) :=
    measurable_reMean_at Λ X hF _
  refine (left_expand Λ 0 𝒜 T t₀ X hF).trans ?_
  rw [lintegral_coal_zero Λ _ T t₀ hm, reMean_eq]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_goodA T (birth T X t₀)] with a ha
  have hE : ∀ E : Sym2 (Finset ι) → ℝ, ∫⁻ G, F G ∂coal Λ 0 (step Λ 𝒜 T t₀ (comb X a E)).1 (step Λ 𝒜 T t₀ (comb X a E)).2.1 (step Λ 𝒜 T t₀ (comb X a E)).2.2
      = F (graft X T (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2) := fun E => by
    rw [coal_X_first hR hX hex 0 (by omega) ha.1 ha.2
      (fun p hp => absurd hp (hnopair p)) hF]
    exact lintegral_coal_zero Λ _ T _ (measurable_graft_F_at X hF (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a))
  rw [lintegral_congr hE, lintegral_const, measure_univ, mul_one]
  obtain ⟨hmem, hval, hle⟩ := blockAttach_spec Λ T (birth T X t₀) h0 hex a
  have hatt : attachAlarm Λ (Finset.univ \ X) T (birth T X t₀) a = (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a) := by
    have hring : lineageRing Λ T (birth T X t₀) a (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).2 = (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 := hval.symm
    have h3 := attach_eq_of_block_first (x := (blockAttach Λ (𝒜.erase X) T (birth T X t₀) a).1 + 1)
      (mem_rest_iff hR.toValid hX) hne
      (fun W hW i hi j hj hij =>
        (hR.past W (Finset.mem_of_mem_erase hW) i hi j hj hij).trans (le_birth T X t₀))
      (fun W hW W' hW' hne' => absurd (hone W hW W' hW') hne') ha.1 hmem
      (fun W hW hWne => absurd (hone W hW _ hmem) hWne)
      (by rw [hring]; linarith)
    rw [h3, hring]
  rw [hatt]

end Main

/-- **Sampling consistency** of the coalescent with dated tips, property (E). -/
@[cites kingman1982a
  "sampling consistency: removing a lineage leaves the coalescent of the rest"]
theorem samplingConsistency {Λ : ℝ ≃o ℝ} : SamplingConsistency ι Λ := by
  intro k
  induction k with
  | zero =>
    intro 𝒜 T t₀ X hR hcard hX F hF
    exact sc_zero hF hR hcard hX
  | succ k ih =>
    intro 𝒜 T t₀ X hR hcard hX F hF
    exact sc_step k hF (fun 𝒜' T' t₀' h1 h2 h3 => ih 𝒜' T' t₀' X h1 h2 h3 F hF) hR hcard hX

end PhyloLean
