import PhyloLean.CoalescentSPR.Fibre
import PhyloLean.Coalescent.SamplingConsistency
import PhyloLean.Coalescent.RankedLaw

/-!
# The heat-bath property of the coalescent

**The coalescent is invariant under the coalescent SPR move**: on the event that `B` is the tip set of a
subtree, reattaching `B` from its own height by the coalescent's conditional law leaves the law of
the genealogy unchanged (`heatBath_invariant`, for every state of the run; `prior_heatBath`, for the
coalescent with dated tips and any population size history). This is why the conditional coalescent
rearrangement of Beerli and Felsenstein (1999) needs no acceptance step under the prior.

`reattach_facts`: pointwise facts about a reattached genealogy.
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace PhyloLean.CoalescentSPR

open PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace HB

/-! ### Entries of the run -/

/-- No two distinct blocks contain `i` and `j`: the entry `(i, j)` is never written again. -/
def NoSep (𝒜 : Finset (Finset ι)) (i j : ι) : Prop :=
  ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, i ∈ Z → j ∈ Z' → Z = Z'

theorem NoSep.merge {𝒜 : Finset (Finset ι)} {i j : ι} (h : NoSep 𝒜 i j) {X Y : Finset ι}
    (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) : NoSep (mergeBlocks 𝒜 X Y) i j := by
  intro W hW W' hW' hi hj
  rw [mem_mergeBlocks] at hW hW'
  rcases hW with hW | ⟨hW, hWX, hWY⟩ <;> rcases hW' with hW' | ⟨hW', hW'X, hW'Y⟩
  · rw [hW, hW']
  · exfalso
    rw [hW] at hi
    rcases Finset.mem_union.1 hi with hi | hi
    · exact hW'X (h X hX W' hW' hi hj).symm
    · exact hW'Y (h Y hY W' hW' hi hj).symm
  · exfalso
    rw [hW'] at hj
    rcases Finset.mem_union.1 hj with hj | hj
    · exact hWX (h W hW X hX hi hj)
    · exact hWY (h W hW Y hY hi hj)
  · exact h W hW W' hW' hi hj

theorem mergeGen_of_noSep {𝒜 : Finset (Finset ι)} {i j : ι} (h : NoSep 𝒜 i j) {X Y : Finset ι}
    (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (hXY : X ≠ Y) (T : Gen ι) (σ : ℝ) :
    mergeGen T σ X Y i j = T i j := by
  unfold mergeGen
  rw [if_neg]
  rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
  · exact hXY (h X hX Y hY hi hj)
  · exact hXY (h Y hY X hX hi hj).symm

theorem mergeGen_written {X Y : Finset ι} {i j : ι} (hw : (i ∈ X ∧ j ∈ Y) ∨ (i ∈ Y ∧ j ∈ X))
    (T : Gen ι) (σ : ℝ) : mergeGen T σ X Y i j = σ := by
  unfold mergeGen
  rw [if_pos hw]

/-- An entry that no two distinct blocks separate is never rewritten. -/
theorem run_eq (Λ : ℝ ≃o ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ)
    (E : Fin k → Sym2 (Finset ι) → ℝ) (i j : ι), NoSep 𝒜 i j →
    run Λ k 𝒜 T t E i j = T i j := by
  intro k
  induction k with
  | zero => intro 𝒜 T t E i j _; rfl
  | succ k ih =>
    intro 𝒜 T t E i j h
    rw [run]
    by_cases hpair : ∃ p, IsPair 𝒜 p
    · obtain ⟨X, Y, hX, hY, hXY, -, hstep⟩ := step_eq Λ 𝒜 T t hpair (E 0)
      rw [hstep]
      exact (ih _ _ _ _ i j (h.merge hX hY)).trans (mergeGen_of_noSep h hX hY hXY T _)
    · rw [step_of_no_pair hpair]
      exact ih _ _ _ _ i j h

theorem noSep_merge_of_mem {𝒜 : Finset (Finset ι)} (h𝒜 : Valid 𝒜) {X Y : Finset ι} (hX : X ∈ 𝒜)
    (hY : Y ∈ 𝒜) (hXY : X ≠ Y) {i j : ι} (hi : i ∈ X ∪ Y) (hj : j ∈ X ∪ Y) :
    NoSep (mergeBlocks 𝒜 X Y) i j := by
  have hV := h𝒜.mergeBlocks hX hY hXY
  have hU : X ∪ Y ∈ mergeBlocks 𝒜 X Y := mem_mergeBlocks.2 (Or.inl rfl)
  have key : ∀ W ∈ mergeBlocks 𝒜 X Y, ∀ a, a ∈ X ∪ Y → a ∈ W → W = X ∪ Y := by
    intro W hW a ha haW
    by_contra hne
    exact Finset.disjoint_left.1 (hV.disjoint W hW _ hU hne) haW ha
  intro W hW W' hW' hiW hjW'
  rw [key W hW i hi hiW, key W' hW' j hj hjW']

/-- If two tips in distinct blocks are no longer separated after a merge, the merge wrote their
entry. -/
theorem written_of_noSep_merge {𝒜 : Finset (Finset ι)} (h𝒜 : Valid 𝒜) {X Y Z Z' : Finset ι}
    (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (hZ : Z ∈ 𝒜) (hZ' : Z' ∈ 𝒜) (hne : Z ≠ Z') {i j : ι}
    (hi : i ∈ Z) (hj : j ∈ Z') (h : NoSep (mergeBlocks 𝒜 X Y) i j) :
    (i ∈ X ∧ j ∈ Y) ∨ (i ∈ Y ∧ j ∈ X) := by
  have hU : X ∪ Y ∈ mergeBlocks 𝒜 X Y := mem_mergeBlocks.2 (Or.inl rfl)
  have hd := Finset.disjoint_left.1 (h𝒜.disjoint Z hZ Z' hZ' hne)
  by_cases hZX : Z = X
  · by_cases hZ'Y : Z' = Y
    · exact Or.inl ⟨hZX ▸ hi, hZ'Y ▸ hj⟩
    · exfalso
      have hZ'X : Z' ≠ X := fun e => hne (hZX.trans e.symm)
      have hmem : Z' ∈ mergeBlocks 𝒜 X Y := mem_mergeBlocks.2 (Or.inr ⟨hZ', hZ'X, hZ'Y⟩)
      have e := h _ hU Z' hmem (Finset.mem_union_left _ (hZX ▸ hi)) hj
      exact hd hi (e ▸ Finset.mem_union_left _ (hZX ▸ hi))
  · by_cases hZY : Z = Y
    · by_cases hZ'X : Z' = X
      · exact Or.inr ⟨hZY ▸ hi, hZ'X ▸ hj⟩
      · exfalso
        have hZ'Y : Z' ≠ Y := fun e => hne (hZY.trans e.symm)
        have hmem : Z' ∈ mergeBlocks 𝒜 X Y := mem_mergeBlocks.2 (Or.inr ⟨hZ', hZ'X, hZ'Y⟩)
        have e := h _ hU Z' hmem (Finset.mem_union_right _ (hZY ▸ hi)) hj
        exact hd hi (e ▸ Finset.mem_union_right _ (hZY ▸ hi))
    · exfalso
      have hmemZ : Z ∈ mergeBlocks 𝒜 X Y := mem_mergeBlocks.2 (Or.inr ⟨hZ, hZX, hZY⟩)
      by_cases hZ'X : Z' = X
      · have e := h Z hmemZ _ hU hi (Finset.mem_union_left _ (hZ'X ▸ hj))
        exact hd (e ▸ Finset.mem_union_left _ (hZ'X ▸ hj)) hj
      · by_cases hZ'Y : Z' = Y
        · have e := h Z hmemZ _ hU hi (Finset.mem_union_right _ (hZ'Y ▸ hj))
          exact hd (e ▸ Finset.mem_union_right _ (hZ'Y ▸ hj)) hj
        · have hmem : Z' ∈ mergeBlocks 𝒜 X Y := mem_mergeBlocks.2 (Or.inr ⟨hZ', hZ'X, hZ'Y⟩)
          exact hne (h Z hmemZ Z' hmem hi hj)

/-- With nonnegative clocks and enough steps, every entry of the finished genealogy that was
not yet fixed is at least the current time. -/
theorem le_run (Λ : ℝ ≃o ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ)
    (E : Fin k → Sym2 (Finset ι) → ℝ) (i j : ι) (c : ℝ), Valid 𝒜 → 𝒜.card ≤ k + 1 →
    (∀ m p, 0 ≤ E m p) → c ≤ t → (NoSep 𝒜 i j → c ≤ T i j) →
    c ≤ run Λ k 𝒜 T t E i j := by
  intro k
  induction k with
  | zero =>
    intro 𝒜 T t E i j c h𝒜 hcard _ _ hT
    apply hT
    intro Z hZ Z' hZ' _ _
    exact Finset.card_le_one.1 (by omega) Z hZ Z' hZ'
  | succ k ih =>
    intro 𝒜 T t E i j c h𝒜 hcard hE hc hT
    by_cases hN : NoSep 𝒜 i j
    · rw [run_eq Λ _ _ _ _ _ _ _ hN]; exact hT hN
    · unfold NoSep at hN
      push Not at hN
      obtain ⟨Z, hZ, Z', hZ', hi, hj, hne⟩ := hN
      have hpair : ∃ p, IsPair 𝒜 p := ⟨s(Z, Z'), isPair_mk.2 ⟨hne, hZ, hZ'⟩⟩
      obtain ⟨X, Y, hX, hY, hXY, -, hstep⟩ := step_eq Λ 𝒜 T t hpair (E 0)
      rw [run, hstep]
      have hσ : t ≤ ring Λ (max (birth T X t) (birth T Y t)) (E 0 s(X, Y)) := by
        have h1 := le_birth T X t
        have h2 := le_max_left (birth T X t) (birth T Y t)
        have h3 := le_ring Λ (max (birth T X t) (birth T Y t)) (hE 0 s(X, Y))
        linarith
      have hcard' : (mergeBlocks 𝒜 X Y).card ≤ k + 1 := by
        have := card_mergeBlocks h𝒜 hX hY hXY; omega
      refine ih _ _ _ _ i j c (h𝒜.mergeBlocks hX hY hXY) hcard' (fun m p => hE m.succ p)
        (hc.trans hσ) ?_
      intro hN'
      have hw := written_of_noSep_merge h𝒜 hX hY hZ hZ' hne hi hj hN'
      exact (hc.trans hσ).trans (mergeGen_written hw T _).ge

/-! ### Almost sure positivity of all the clocks of a run -/

theorem lintegral_coal_congr (Λ : ℝ ≃o ℝ) (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ)
    {f g : Gen ι → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ E : Fin k → Sym2 (Finset ι) → ℝ, (∀ m p, 0 < E m p) →
      f (run Λ k 𝒜 T t E) = g (run Λ k 𝒜 T t E)) :
    ∫⁻ G, f G ∂coal Λ k 𝒜 T t = ∫⁻ G, g G ∂coal Λ k 𝒜 T t := by
  unfold coal
  rw [lintegral_map hf (measurable_run_clocks _ _ _ _ _),
    lintegral_map hg (measurable_run_clocks _ _ _ _ _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos_pi k (Sym2 (Finset ι))] with E hE using h E hE

/-! ### Congruence of the attachment and the graft -/

theorem attachAlarm_congr (Λ : ℝ ≃o ℝ) (U : Finset ι) {G G' : Gen ι}
    (h : ∀ i ∈ U, ∀ j ∈ U, G i j = G' i j) (t : ℝ) (E : Finset ι → ℝ) :
    attachAlarm Λ U G t E = attachAlarm Λ U G' t E := by
  have hring : ∀ C, C ⊆ U → lineageRing Λ G t E C = lineageRing Λ G' t E C := by
    intro C hC
    unfold lineageRing
    rw [birth_congr t fun i hi j hj => h i (hC hi) j (hC hj)]
  have hok : LineageOk Λ U G t E = LineageOk Λ U G' t E := by
    funext C
    apply propext
    constructor
    · rintro ⟨hC, hne, hu⟩
      refine ⟨hC, hne, ?_⟩
      intro i hi j hj
      rw [← hring C hC, ← h i (hC hi) j (Finset.mem_sdiff.1 hj).1]
      exact hu i hi j hj
    · rintro ⟨hC, hne, hu⟩
      refine ⟨hC, hne, ?_⟩
      intro i hi j hj
      rw [hring C hC, h i (hC hi) j (Finset.mem_sdiff.1 hj).1]
      exact hu i hi j hj
  unfold attachAlarm
  rw [← hok]
  exact firstAlarm_congr _ _ _ fun C _ hC => hring C hC.1

theorem graft_in {B : Finset ι} {i j : ι} (hi : i ∈ B) (hj : j ∈ B) (G : Gen ι) (h : ℝ)
    (C : Finset ι) : graft B G h C i j = G i j := by
  unfold graft
  rw [if_neg (fun hh => hh.2 hj), if_neg (fun hh => hh.1 hi)]

theorem graft_out {B : Finset ι} {i j : ι} (hi : i ∉ B) (hj : j ∉ B) (G : Gen ι) (h : ℝ)
    (C : Finset ι) : graft B G h C i j = G i j := by
  unfold graft
  rw [if_neg (fun hh => hi hh.1), if_neg (fun hh => hj hh.2)]

theorem graft_cross {B : Finset ι} {i j : ι} (hi : i ∈ B) (hj : j ∉ B) (G : Gen ι) (h : ℝ)
    (C : Finset ι) : graft B G h C i j = C.fold max h fun r => G r j := by
  unfold graft
  rw [if_pos ⟨hi, hj⟩]

theorem graft_congr {B C : Finset ι} {G G' : Gen ι} (hin : ∀ i ∈ B, ∀ j ∈ B, G i j = G' i j)
    (hout : ∀ i, i ∉ B → ∀ j, j ∉ B → G i j = G' i j) (hC : ∀ r ∈ C, r ∉ B) (h : ℝ) :
    graft B G h C = graft B G' h C := by
  funext i j
  unfold graft
  by_cases h1 : i ∈ B ∧ j ∉ B
  · rw [if_pos h1, if_pos h1]
    exact Finset.fold_congr fun r hr => hout r (hC r hr) j h1.2
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : i ∉ B ∧ j ∈ B
    · rw [if_pos h2, if_pos h2]
      exact Finset.fold_congr fun r hr => hout r (hC r hr) i h2.1
    · rw [if_neg h2, if_neg h2]
      by_cases hi : i ∈ B
      · have hj : j ∈ B := by
          by_contra hj; exact h1 ⟨hi, hj⟩
        exact hin i hi j hj
      · have hj : j ∉ B := fun hj => h2 ⟨hi, hj⟩
        exact hout i hi j hj

theorem reattach_congr (Λ : ℝ ≃o ℝ) {B : Finset ι} (hU : (Finset.univ \ B).Nonempty) {G G' : Gen ι}
    (hin : ∀ i ∈ B, ∀ j ∈ B, G i j = G' i j)
    (hout : ∀ i, i ∉ B → ∀ j, j ∉ B → G i j = G' i j) (x : ℝ) (E : Finset ι → ℝ) :
    reattach Λ Finset.univ B G x E = reattach Λ Finset.univ B G' x E := by
  unfold reattach
  have ha : attachAlarm Λ (Finset.univ \ B) G x E = attachAlarm Λ (Finset.univ \ B) G' x E :=
    attachAlarm_congr Λ _ (fun i hi j hj => hout i (by simpa using hi) j (by simpa using hj)) x E
  rw [← ha]
  apply graft_congr hin hout
  intro r hr
  have := (attachAlarm_ok Λ _ hU G x E).1.1 hr
  simpa using this

theorem proper_iff {B : Finset ι} : B ∈ properSets ι ↔ B.Nonempty ∧ B ≠ Finset.univ := by
  simp [properSets]

theorem exists_notMem {B : Finset ι} (h : B ≠ Finset.univ) : ∃ j, j ∉ B := by
  by_contra hc
  push Not at hc
  exact h (Finset.eq_univ_iff_forall.2 hc)

theorem sdiff_nonempty {B : Finset ι} (h : B ≠ Finset.univ) : (Finset.univ \ B).Nonempty := by
  obtain ⟨j, hj⟩ := exists_notMem h
  exact ⟨j, by simp [hj]⟩

end HB

open HB in
/-- Pointwise facts about a reattached genealogy, for positive clocks. -/
theorem reattach_facts (Λ : ℝ ≃o ℝ) {B : Finset ι} (hB : B ∈ properSets ι) (G : Gen ι)
    (t : ℝ) (ht : ∀ i ∈ B, ∀ j ∈ B, G i j ≤ t) (E : Finset ι → ℝ) (hE : ∀ C, 0 < E C) :
    IsCluster Finset.univ (reattach Λ Finset.univ B G t E) B ∧
    crossMin B (reattach Λ Finset.univ B G t E) = (attachAlarm Λ (Finset.univ \ B) G t E).1 ∧
    (∀ t₀, birth (reattach Λ Finset.univ B G t E) B t₀ = birth G B t₀) ∧
    (∀ x E', reattach Λ Finset.univ B (reattach Λ Finset.univ B G t E) x E'
        = reattach Λ Finset.univ B G x E') := by
  obtain ⟨hBne, hBu⟩ := proper_iff.1 hB
  have hU := sdiff_nonempty hBu
  have hok := attachAlarm_ok Λ (Finset.univ \ B) hU G t E
  have hre : reattach Λ Finset.univ B G t E
      = graft B G (attachAlarm Λ (Finset.univ \ B) G t E).1
        (attachAlarm Λ (Finset.univ \ B) G t E).2 := rfl
  rw [hre]
  generalize attachAlarm Λ (Finset.univ \ B) G t E = a at hok ⊢
  obtain ⟨h, C⟩ := a
  obtain ⟨⟨hCU, hCne, -⟩, hh⟩ := hok
  change h = ring Λ (birth G C t) (E C) at hh
  change C ⊆ Finset.univ \ B at hCU
  change C.Nonempty at hCne
  show IsCluster Finset.univ (graft B G h C) B ∧ crossMin B (graft B G h C) = h ∧
    (∀ t₀, birth (graft B G h C) B t₀ = birth G B t₀) ∧
    (∀ x E', reattach Λ Finset.univ B (graft B G h C) x E' = reattach Λ Finset.univ B G x E')
  have hpos : birth G C t < h := hh ▸ lt_ring Λ _ (hE C)
  have hbt : t ≤ birth G C t := le_birth G C t
  have hth : t < h := by linarith
  have hfold : ∀ j, h ≤ C.fold max h fun r => G r j := fun j =>
    (Finset.le_fold_max h).2 (Or.inl le_rfl)
  have hCB : ∀ r ∈ C, r ∉ B := fun r hr => by
    have := hCU hr; simpa using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi i' hi' k hk j hj
    have hj' : j ∉ B := by simpa using hj
    rw [graft_in hi hi', graft_cross hk hj']
    exact lt_of_le_of_lt (ht i hi i' hi') (lt_of_lt_of_le hth (hfold j))
  · obtain ⟨b, hb⟩ := hBne
    obtain ⟨r, hr⟩ := hCne
    have hrB := hCB r hr
    have hmem : (b, r) ∈ B ×ˢ Bᶜ := by simp [hb, hrB]
    unfold crossMin
    rw [dif_pos ⟨(b, r), hmem⟩]
    apply le_antisymm
    · refine (Finset.inf'_le _ hmem).trans ?_
      show graft B G h C b r ≤ h
      rw [graft_cross hb hrB, Finset.fold_max_le]
      refine ⟨le_rfl, fun x hx => ?_⟩
      have := le_birth_of_mem G t hx hr
      linarith
    · refine Finset.le_inf' _ _ fun p hp => ?_
      have hp' := Finset.mem_product.1 hp
      have hp2 : p.2 ∉ B := by simpa using hp'.2
      show h ≤ graft B G h C p.1 p.2
      rw [graft_cross hp'.1 hp2]
      exact hfold _
  · intro t₀
    exact birth_congr t₀ fun i hi j hj => graft_in hi hj G h C
  · intro x E'
    exact reattach_congr Λ hU (fun i hi j hj => graft_in hi hj G h C)
      (fun i hi j hj => graft_out hi hj G h C) x E'

namespace HB

/-! ### Measurability -/

open Classical in
theorem meas_ite (B : Finset ι) {f : Gen ι → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun G => if IsCluster Finset.univ G B then f G else 0 :=
  Measurable.ite (measurableSet_isCluster Finset.univ B) hf measurable_const

attribute [local irreducible] reattach in
theorem meas_fib (Λ : ℝ ≃o ℝ) (B : Finset ι) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) {τ : Gen ι → ℝ}
    (hτ : Measurable τ) :
    Measurable fun G => ∫⁻ E, F (reattach Λ Finset.univ B G (τ G) E) ∂clocks (Finset ι) := by
  have h0 : Measurable fun q : Gen ι × (Finset ι → ℝ) =>
      ((q.1, τ q.1, q.2) : Gen ι × ℝ × (Finset ι → ℝ)) :=
    measurable_fst.prodMk ((hτ.comp measurable_fst).prodMk measurable_snd)
  have h1 : Measurable fun q : Gen ι × (Finset ι → ℝ) =>
      F (reattach Λ Finset.univ B q.1 (τ q.1) q.2) :=
    hF.comp ((measurable_reattach Λ Finset.univ B).comp h0)
  exact h1.lintegral_prod_right'

theorem meas_birth (B : Finset ι) (t : ℝ) : Measurable fun G : Gen ι => birth G B t :=
  (measurable_birth B).comp (measurable_id.prodMk measurable_const)

/-! ### Blocks inside a saturated set -/

theorem exists_two {𝒜 : Finset (Finset ι)} (h𝒜 : Valid 𝒜) {B : Finset ι} (hB : B ∈ saturated 𝒜)
    (hBA : B ∉ 𝒜) : ∃ i j Z Z', i ∈ B ∧ j ∈ B ∧ Z ∈ 𝒜 ∧ Z' ∈ 𝒜 ∧ Z ≠ Z' ∧ i ∈ Z ∧ j ∈ Z' := by
  obtain ⟨hBp, hsat⟩ := Finset.mem_filter.1 hB
  obtain ⟨⟨i, hi⟩, -⟩ := proper_iff.1 hBp
  obtain ⟨Z, hZ, hiZ⟩ := h𝒜.cover i
  have hZB : Z ⊆ B := by
    rcases hsat Z hZ with h | h
    · exact h
    · exact absurd hi (Finset.disjoint_left.1 h hiZ)
  have hex : ∃ j ∈ B, j ∉ Z := by
    by_contra hc
    push Not at hc
    exact hBA ((Finset.Subset.antisymm hZB hc) ▸ hZ)
  obtain ⟨j, hj, hjZ⟩ := hex
  obtain ⟨Z', hZ', hjZ'⟩ := h𝒜.cover j
  exact ⟨i, j, Z, Z', hi, hj, hZ, hZ', fun e => hjZ (e ▸ hjZ'), hiZ, hjZ'⟩

theorem two_le_card {𝒜 : Finset (Finset ι)} (h𝒜 : Valid 𝒜) {B : Finset ι}
    (hB : B ∈ saturated 𝒜) : 2 ≤ 𝒜.card := by
  by_cases hBA : B ∈ 𝒜
  · obtain ⟨hBp, -⟩ := Finset.mem_filter.1 hB
    obtain ⟨j, hj⟩ := exists_notMem (proper_iff.1 hBp).2
    obtain ⟨Z', hZ', hjZ'⟩ := h𝒜.cover j
    exact Finset.one_lt_card.2 ⟨B, hBA, Z', hZ', fun e => hj (e ▸ hjZ')⟩
  · obtain ⟨i, j, Z, Z', -, -, hZ, hZ', hne, -, -⟩ := exists_two h𝒜 hB hBA
    exact Finset.one_lt_card.2 ⟨Z, hZ, Z', hZ', hne⟩

theorem reached_merge {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ σ : ℝ} (hR : Reached 𝒜 T t₀)
    {X Y : Finset ι} (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (hXY : X ≠ Y) (hσ : t₀ ≤ σ) :
    Reached (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ where
  toValid := hR.toValid.mergeBlocks hX hY hXY
  past := by
    intro Z hZ i hi j hj hij
    unfold mergeGen
    split_ifs with hw
    · exact le_rfl
    · rcases mem_mergeBlocks.1 hZ with hZe | ⟨hZ, -, -⟩
      · rw [hZe] at hi hj
        rcases Finset.mem_union.1 hi with hi | hi <;> rcases Finset.mem_union.1 hj with hj | hj
        · exact (hR.past X hX i hi j hj hij).trans hσ
        · exact absurd (Or.inl ⟨hi, hj⟩) hw
        · exact absurd (Or.inr ⟨hi, hj⟩) hw
        · exact (hR.past Y hY i hi j hj hij).trans hσ
      · exact (hR.past Z hZ i hi j hj hij).trans hσ

/-- After a merge that puts one of the merged blocks inside `B` and the other outside, `B` is not
a subtree of any genealogy the run finishes with. -/
theorem not_cluster (Λ : ℝ ≃o ℝ) {𝒜 : Finset (Finset ι)} (h𝒜 : Valid 𝒜) {X Y : Finset ι}
    (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (hXY : X ≠ Y) (T : Gen ι) (σ : ℝ) (k : ℕ)
    (hcard : (mergeBlocks 𝒜 X Y).card ≤ k + 1) {B : Finset ι} (hBA : B ∉ 𝒜) {P : Finset ι}
    (hP : P ∈ 𝒜) (hPB : P ⊆ B) {i j : ι} (hiP : i ∈ P) (hjB : j ∉ B)
    (hw : (i ∈ X ∧ j ∈ Y) ∨ (i ∈ Y ∧ j ∈ X)) (Ec : Fin k → Sym2 (Finset ι) → ℝ)
    (hEc : ∀ m p, 0 ≤ Ec m p) :
    ¬ IsCluster Finset.univ (run Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ Ec) B := by
  intro hc
  have hex : ∃ i' ∈ B, i' ∉ P := by
    by_contra hcon
    push Not at hcon
    exact hBA ((Finset.Subset.antisymm hPB hcon) ▸ hP)
  obtain ⟨i', hi'B, hi'P⟩ := hex
  obtain ⟨Z', hZ', hi'Z'⟩ := h𝒜.cover i'
  have hne : P ≠ Z' := fun e => hi'P (e ▸ hi'Z')
  have hiU : i ∈ X ∪ Y := by
    rcases hw with ⟨h, _⟩ | ⟨h, _⟩
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
  have hjU : j ∈ X ∪ Y := by
    rcases hw with ⟨_, h⟩ | ⟨_, h⟩
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ h
  have h1 : run Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ Ec i j = σ := by
    rw [run_eq Λ _ _ _ _ _ i j (noSep_merge_of_mem h𝒜 hX hY hXY hiU hjU), mergeGen_written hw]
  have h2 : σ ≤ run Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ Ec i i' :=
    le_run Λ k _ _ _ Ec i i' σ (h𝒜.mergeBlocks hX hY hXY) hcard hEc le_rfl fun hN =>
      (mergeGen_written (written_of_noSep_merge h𝒜 hX hY hP hZ' hne hiP hi'Z' hN) T σ).ge
  have h3 := hc i (hPB hiP) i' hi'B i (hPB hiP) j (by simp [hjB])
  rw [h1] at h3
  linarith

/-! ### The case of a block -/

open Classical in
theorem case_block (Λ : ℝ ≃o ℝ) (hE : SamplingConsistency ι Λ) (k : ℕ)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (hR : Reached 𝒜 T t₀) (hcard : 𝒜.card = k + 2)
    {B : Finset ι} (hBp : B ∈ properSets ι) (hBA : B ∈ 𝒜) {F : Gen ι → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ G, (if IsCluster Finset.univ G B then F G else 0) ∂coal Λ (k + 1) 𝒜 T t₀
      = ∫⁻ G, (if IsCluster Finset.univ G B then
            ∫⁻ E, F (reattach Λ Finset.univ B G (birth G B t₀) E) ∂clocks (Finset ι) else 0)
          ∂coal Λ (k + 1) 𝒜 T t₀ := by
  have hm1 := meas_ite B hF
  have hm2 := meas_ite B (meas_fib Λ B hF (meas_birth B t₀))
  have e1 := hE k 𝒜 T t₀ B hR hcard hBA _ hm1
  have e2 := hE k 𝒜 T t₀ B hR hcard hBA _ hm2
  refine e1.trans (Eq.trans ?_ e2.symm)
  refine lintegral_coal_congr Λ k _ T t₀ (meas_fib Λ B hm1 measurable_const)
    (meas_fib Λ B hm2 measurable_const) ?_
  intro Ec _
  generalize hRdef : run Λ k (𝒜.erase B) T t₀ Ec = R
  have hRT : ∀ i ∈ B, ∀ j ∈ B, R i j = T i j := by
    intro i hi j hj
    rw [← hRdef]
    refine run_eq Λ _ _ _ _ _ i j ?_
    intro Z hZ Z' hZ' hiZ _
    exfalso
    have hZ𝒜 := Finset.mem_of_mem_erase hZ
    have hZne := Finset.ne_of_mem_erase hZ
    exact Finset.disjoint_left.1 (hR.disjoint Z hZ𝒜 B hBA hZne) hiZ hi
  have ht : ∀ i ∈ B, ∀ j ∈ B, R i j ≤ birth T B t₀ := fun i hi j hj => by
    rw [hRT i hi j hj]; exact le_birth_of_mem T t₀ hi hj
  have hbR : birth R B t₀ = birth T B t₀ := birth_congr t₀ hRT
  have hL : ∫⁻ E₀, (if IsCluster Finset.univ (reattach Λ Finset.univ B R (birth T B t₀) E₀) B
        then F (reattach Λ Finset.univ B R (birth T B t₀) E₀) else 0) ∂clocks (Finset ι)
      = ∫⁻ E₀, F (reattach Λ Finset.univ B R (birth T B t₀) E₀) ∂clocks (Finset ι) := by
    refine lintegral_congr_ae ?_
    filter_upwards [clocks_pos_ae (P := Finset ι)] with E₀ hE₀
    rw [if_pos (reattach_facts Λ hBp R _ ht E₀ hE₀).1]
  have hRr : ∫⁻ E₀, (if IsCluster Finset.univ (reattach Λ Finset.univ B R (birth T B t₀) E₀) B
        then ∫⁻ E, F (reattach Λ Finset.univ B (reattach Λ Finset.univ B R (birth T B t₀) E₀)
          (birth (reattach Λ Finset.univ B R (birth T B t₀) E₀) B t₀) E) ∂clocks (Finset ι)
        else 0) ∂clocks (Finset ι)
      = ∫⁻ E₀, F (reattach Λ Finset.univ B R (birth T B t₀) E₀) ∂clocks (Finset ι) := by
    have hc : ∫⁻ _E₀ : Finset ι → ℝ, (∫⁻ E, F (reattach Λ Finset.univ B R (birth T B t₀) E)
          ∂clocks (Finset ι)) ∂clocks (Finset ι)
        = ∫⁻ E, F (reattach Λ Finset.univ B R (birth T B t₀) E) ∂clocks (Finset ι) := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [← hc]
    refine lintegral_congr_ae ?_
    filter_upwards [clocks_pos_ae (P := Finset ι)] with E₀ hE₀
    obtain ⟨h1, -, h3, h4⟩ := reattach_facts Λ hBp R _ ht E₀ hE₀
    rw [if_pos h1, h3 t₀, hbR]
    simp only [h4]
  exact hL.trans hRr.symm

/-! ### The induction -/

open Classical in
theorem main (Λ : ℝ ≃o ℝ) (hE : SamplingConsistency ι Λ) :
    ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ), Reached 𝒜 T t₀ → 𝒜.card = k + 1 →
    ∀ {B : Finset ι}, B ∈ saturated 𝒜 → ∀ {F : Gen ι → ℝ≥0∞}, Measurable F →
    ∫⁻ G, (if IsCluster Finset.univ G B then F G else 0) ∂coal Λ k 𝒜 T t₀
      = ∫⁻ G, (if IsCluster Finset.univ G B then
            ∫⁻ E, F (reattach Λ Finset.univ B G (birth G B t₀) E) ∂clocks (Finset ι) else 0)
          ∂coal Λ k 𝒜 T t₀ := by
  intro k
  induction k with
  | zero =>
    intro 𝒜 T t₀ hR hcard B hB F hF
    have := two_le_card hR.toValid hB
    omega
  | succ k ih =>
    intro 𝒜 T t₀ hR hcard B hB F hF
    obtain ⟨hBp, hsat⟩ := Finset.mem_filter.1 hB
    by_cases hBA : B ∈ 𝒜
    · exact case_block Λ hE k 𝒜 T t₀ hR (by omega) hBp hBA hF
    · have hm1 := meas_ite B hF
      have hm2 := meas_ite B (meas_fib Λ B hF (meas_birth B t₀))
      refine (lintegral_coal_succ Λ k 𝒜 T t₀ hm1).trans
        (Eq.trans ?_ (lintegral_coal_succ Λ k 𝒜 T t₀ hm2).symm)
      refine lintegral_congr_ae ?_
      filter_upwards [clocks_pos_ae (P := Sym2 (Finset ι))] with E₁ hE₁
      have h2 : 2 ≤ 𝒜.card := by omega
      obtain ⟨X, Y, hX, hY, hXY, -, hstep⟩ :=
        step_eq Λ 𝒜 T t₀ (exists_isPair_of_two_le h2) E₁
      generalize hσdef : ring Λ (max (birth T X t₀) (birth T Y t₀)) (E₁ s(X, Y)) = σ at hstep
      have hσ : t₀ ≤ σ := by
        have h1 := le_birth T X t₀
        have h2 := le_max_left (birth T X t₀) (birth T Y t₀)
        have h3 := lt_ring Λ (max (birth T X t₀) (birth T Y t₀)) (hE₁ s(X, Y))
        rw [hσdef] at h3
        linarith
      rw [hstep]
      show ∫⁻ G, (if IsCluster Finset.univ G B then F G else 0)
            ∂coal Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ
          = ∫⁻ G, (if IsCluster Finset.univ G B then
              ∫⁻ E, F (reattach Λ Finset.univ B G (birth G B t₀) E) ∂clocks (Finset ι) else 0)
            ∂coal Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ
      have hV := hR.toValid
      have hV' : Valid (mergeBlocks 𝒜 X Y) := hV.mergeBlocks hX hY hXY
      have hc' : (mergeBlocks 𝒜 X Y).card = k + 1 := by
        have := card_mergeBlocks hV hX hY hXY; omega
      have hR' : Reached (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ :=
        reached_merge hR hX hY hXY hσ
      -- the case in which the merged block is inside or outside `B`
      have hsatcase : (X ∪ Y ⊆ B ∨ Disjoint (X ∪ Y) B) →
          ∫⁻ G, (if IsCluster Finset.univ G B then F G else 0)
            ∂coal Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ
          = ∫⁻ G, (if IsCluster Finset.univ G B then
              ∫⁻ E, F (reattach Λ Finset.univ B G (birth G B t₀) E) ∂clocks (Finset ι) else 0)
            ∂coal Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ := by
        intro hU
        have hB' : B ∈ saturated (mergeBlocks 𝒜 X Y) :=
          Finset.mem_filter.2 ⟨hBp, fun Z hZ => by
            rcases mem_mergeBlocks.1 hZ with hZe | ⟨hZ, -, -⟩
            · rw [hZe]; exact hU
            · exact hsat Z hZ⟩
        refine (ih _ _ _ hR' hc' hB' hF).trans ?_
        obtain ⟨i, j, Z, Z', hi, hj, hZ, hZ', hne, hiZ, hjZ'⟩ := exists_two hV hB hBA
        refine lintegral_coal_congr Λ k _ _ _ (meas_ite B (meas_fib Λ B hF (meas_birth B σ)))
          hm2 ?_
        intro Ec hEc
        generalize hGdef : run Λ k (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ Ec = G
        have hge : σ ≤ G i j := by
          rw [← hGdef]
          exact le_run Λ k _ _ _ Ec i j σ hV' (by omega) (fun m p => (hEc m p).le) le_rfl
            fun hN => (mergeGen_written
              (written_of_noSep_merge hV hX hY hZ hZ' hne hiZ hjZ' hN) T σ).ge
        have h1 : σ ≤ birth G B t₀ := hge.trans (le_birth_of_mem G t₀ hi hj)
        have hb : birth G B σ = birth G B t₀ := by
          have h2 := birth_max G B t₀ σ
          rwa [max_eq_right hσ, max_eq_left h1] at h2
        rw [hb]
      rcases hsat X hX with hXB | hXB <;> rcases hsat Y hY with hYB | hYB
      · exact hsatcase (Or.inl (Finset.union_subset hXB hYB))
      · obtain ⟨i, hi⟩ := hV.nonempty X hX
        obtain ⟨j, hj⟩ := hV.nonempty Y hY
        refine lintegral_coal_congr Λ k _ _ _ hm1 hm2 fun Ec hEc => ?_
        have hnc := not_cluster Λ hV hX hY hXY T σ k (by omega) hBA hX hXB hi
          (Finset.disjoint_left.1 hYB hj) (Or.inl ⟨hi, hj⟩) Ec fun m p => (hEc m p).le
        rw [if_neg hnc, if_neg hnc]
      · obtain ⟨i, hi⟩ := hV.nonempty Y hY
        obtain ⟨j, hj⟩ := hV.nonempty X hX
        refine lintegral_coal_congr Λ k _ _ _ hm1 hm2 fun Ec hEc => ?_
        have hnc := not_cluster Λ hV hX hY hXY T σ k (by omega) hBA hY hYB hi
          (Finset.disjoint_left.1 hXB hj) (Or.inr ⟨hi, hj⟩) Ec fun m p => (hEc m p).le
        rw [if_neg hnc, if_neg hnc]
      · exact hsatcase (Or.inr (Finset.disjoint_union_left.2 ⟨hXB, hYB⟩))

end HB

open Classical in
/-- The heat-bath property: on the event that `B` is the tip set of a subtree, the coalescent is
invariant under reattaching `B` from its own height. -/
theorem heatBath_invariant (Λ : ℝ ≃o ℝ) (hE : SamplingConsistency ι Λ) (k : ℕ)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (hR : Reached 𝒜 T t₀) (hcard : 𝒜.card = k + 1)
    {B : Finset ι} (hB : B ∈ saturated 𝒜) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, (if IsCluster Finset.univ G B then F G else 0) ∂coal Λ k 𝒜 T t₀
      = ∫⁻ G, (if IsCluster Finset.univ G B then
            ∫⁻ E, F (reattach Λ Finset.univ B G (birth G B t₀) E) ∂clocks (Finset ι) else 0)
          ∂coal Λ k 𝒜 T t₀ :=
  HB.main Λ hE k 𝒜 T t₀ hR hcard hB hF

/-! ### The coalescent with dated tips -/

theorem mem_singletons {Z : Finset ι} : Z ∈ singletons ι ↔ ∃ i, Z = {i} := by
  simp [singletons, eq_comm]

theorem reached_singletons (s : ι → ℝ) (t₀ : ℝ) : Reached (singletons ι) (startGen s) t₀ := by
  refine ⟨⟨fun Z hZ => ?_, fun Z hZ Z' hZ' hne => ?_, fun i => ⟨{i}, mem_singletons.2 ⟨i, rfl⟩,
    Finset.mem_singleton_self i⟩⟩, fun Z hZ i hi j hj hij => ?_⟩
  · obtain ⟨i, rfl⟩ := mem_singletons.1 hZ; exact Finset.singleton_nonempty i
  · obtain ⟨i, rfl⟩ := mem_singletons.1 hZ
    obtain ⟨j, rfl⟩ := mem_singletons.1 hZ'
    rw [Finset.disjoint_singleton]
    rintro rfl; exact hne rfl
  · obtain ⟨a, rfl⟩ := mem_singletons.1 hZ
    rw [Finset.mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hij

theorem card_singletons : (singletons ι).card = Fintype.card ι := by
  unfold singletons
  rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

theorem saturated_singletons : saturated (singletons ι) = properSets ι := by
  unfold saturated
  refine Finset.filter_true_of_mem fun B _ Z hZ => ?_
  obtain ⟨i, rfl⟩ := mem_singletons.1 hZ
  by_cases hi : i ∈ B
  · exact Or.inl (Finset.singleton_subset_iff.2 hi)
  · exact Or.inr (Finset.disjoint_singleton_left.2 hi)

/-- The law after no coalescence is a point mass. -/
theorem coal_zero (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    coal Λ 0 𝒜 T t₀ = Measure.dirac T := by
  unfold coal
  have : run Λ 0 𝒜 T t₀ = fun _ => T := rfl
  rw [this, Measure.map_const]
  simp

section Prior

variable (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ)

open Classical in
/-- The heat-bath property of the coalescent with dated tips: on the event that `B` is a subtree,
reattaching `B` by the rule of the move leaves the law unchanged. -/
theorem prior_heatBath (hn : 1 ≤ Fintype.card ι) {B : Finset ι} (hB : B ∈ properSets ι)
    {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, (if IsCluster Finset.univ G B then F G else 0) ∂prior Λ s t₀
      = ∫⁻ G, (if IsCluster Finset.univ G B then
            ∫⁻ E, F (reattach Λ Finset.univ B G (birth G B t₀) E) ∂clocks (Finset ι) else 0)
          ∂prior Λ s t₀ := by
  unfold prior
  exact heatBath_invariant Λ (samplingConsistency (Λ := Λ)) _ _ _ _ (reached_singletons s t₀)
    (by rw [card_singletons]; omega) (by rw [saturated_singletons]; exact hB) hF

end Prior

end PhyloLean.CoalescentSPR
