import PhyloLean.Coalescent.AttachMeasurable
import PhyloLean.Coalescent.Restart

/-!
# Memorylessness of the attachment point

`lintegral_attach_restart`: on the event that a detached subtree has not found a parent by height
`x`, its attachment point is distributed as the attachment point looked for from `max t x` on.
The probability of that event is `exp (-attachHazard Λ U R t x)`.
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The smaller of `x` and the height at which the lineage `C` of `R` on `U` merges with another. -/
def capDeath (U : Finset ι) (R : Gen ι) (C : Finset ι) (x : ℝ) : ℝ :=
  (C ×ˢ (U \ C)).fold min x fun p => R p.1 p.2

/-- The hazard accumulated by height `x` by a subtree looking for a parent from height `t` on. -/
noncomputable def attachHazard (Λ : ℝ ≃o ℝ) (U : Finset ι) (R : Gen ι) (t x : ℝ) : ℝ :=
  ∑ C ∈ U.powerset.filter (·.Nonempty), max (Λ (capDeath U R C x) - Λ (birth R C t)) 0

theorem capDeath_le (U : Finset ι) (R : Gen ι) (C : Finset ι) (x : ℝ) : capDeath U R C x ≤ x :=
  (Finset.fold_min_le x).2 (Or.inl le_rfl)

theorem lt_capDeath_iff (U : Finset ι) (R : Gen ι) (C : Finset ι) (x y : ℝ) :
    y < capDeath U R C x ↔ y < x ∧ Unmerged U R C y := by
  unfold capDeath Unmerged
  rw [Finset.lt_fold_min]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, fun i hi j hj => h' (i, j) (Finset.mem_product.2 ⟨hi, hj⟩)⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, fun p hp => ?_⟩
    rw [Finset.mem_product] at hp
    exact h' _ hp.1 _ hp.2

theorem le_capDeath_of_unmerged {U : Finset ι} {R : Gen ι} {C : Finset ι} {x y : ℝ}
    (hyx : y ≤ x) (h : Unmerged U R C y) : y ≤ capDeath U R C x := by
  unfold capDeath
  rw [Finset.le_fold_min]
  refine ⟨hyx, fun p hp => ?_⟩
  rw [Finset.mem_product] at hp
  exact (h _ hp.1 _ hp.2).le

theorem capDeath_eq_of_unmerged {U : Finset ι} {R : Gen ι} {C : Finset ι} {x y : ℝ}
    (hxy : x ≤ y) (h : Unmerged U R C y) : capDeath U R C x = x :=
  le_antisymm (capDeath_le U R C x)
    (le_capDeath_of_unmerged le_rfl fun i hi j hj => lt_of_le_of_lt hxy (h i hi j hj))

theorem lt_of_capDeath_lt {U : Finset ι} {R : Gen ι} {C : Finset ι} {x y : ℝ}
    (h : capDeath U R C x < y) (hu : Unmerged U R C y) : x < y := by
  by_contra hn
  have := le_capDeath_of_unmerged (not_lt.1 hn) hu
  linarith

theorem Unmerged.mono {U : Finset ι} {R : Gen ι} {C : Finset ι} {y y' : ℝ}
    (h : Unmerged U R C y') (hyy : y ≤ y') : Unmerged U R C y :=
  fun i hi j hj => lt_of_le_of_lt hyy (h i hi j hj)

theorem continuous_capDeath (U : Finset ι) (R : Gen ι) (C : Finset ι) :
    Continuous fun x => capDeath U R C x := by
  unfold capDeath
  induction (C ×ˢ (U \ C)) using Finset.induction_on with
  | empty => simp only [Finset.fold_empty]; exact continuous_id
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact continuous_const.min ih

theorem continuous_attachHazard (Λ : ℝ ≃o ℝ) (U : Finset ι) (R : Gen ι) (t : ℝ) :
    Continuous fun x => attachHazard Λ U R t x := by
  unfold attachHazard
  exact continuous_finsetSum _ fun C _ =>
    ((Λ.continuous.comp (continuous_capDeath U R C)).sub continuous_const).max continuous_const

theorem not_lineageOk_empty (Λ : ℝ ≃o ℝ) (U : Finset ι) (R : Gen ι) (t : ℝ) (E : Finset ι → ℝ) :
    ¬ LineageOk Λ U R t E ∅ := fun h => by simpa using h.2.1

theorem lineageOk_tips (Λ : ℝ ≃o ℝ) (U : Finset ι) (hU : U.Nonempty) (R : Gen ι) (t : ℝ)
    (E : Finset ι → ℝ) : LineageOk Λ U R t E U :=
  ⟨Finset.Subset.refl _, hU, fun i _ j hj => by simp at hj⟩

/-- The result of `attachAlarm` is a lineage, and its time is the ring of that lineage. -/
theorem attachAlarm_ok (Λ : ℝ ≃o ℝ) (U : Finset ι) (hU : U.Nonempty) (R : Gen ι) (t : ℝ)
    (E : Finset ι → ℝ) :
    LineageOk Λ U R t E (attachAlarm Λ U R t E).2 ∧
    (attachAlarm Λ U R t E).1 = lineageRing Λ R t E (attachAlarm Λ U R t E).2 := by
  have hspec := firstAlarm_spec (LineageOk Λ U R t E) (lineageRing Λ R t E) Finset.univ.toList ∅
    (not_lineageOk_empty Λ U R t E)
  have hok := hspec.1.2 ⟨U, by simp, lineageOk_tips Λ U hU R t E⟩
  exact ⟨hok, (hspec.2.1 hok).2.1⟩

/-- The attachment height is at most the ring of every lineage. -/
theorem attachAlarm_le (Λ : ℝ ≃o ℝ) (U : Finset ι) (hU : U.Nonempty) (R : Gen ι) (t : ℝ)
    (E : Finset ι → ℝ) {C : Finset ι} (hC : LineageOk Λ U R t E C) :
    (attachAlarm Λ U R t E).1 ≤ lineageRing Λ R t E C := by
  have hspec := firstAlarm_spec (LineageOk Λ U R t E) (lineageRing Λ R t E) Finset.univ.toList ∅
    (not_lineageOk_empty Λ U R t E)
  have hok := hspec.1.2 ⟨U, by simp, lineageOk_tips Λ U hU R t E⟩
  exact (hspec.2.1 hok).2.2 C (by simp) hC

/-! ### The attachment point as a function of the ring times -/

/-- `C` is a lineage of `R` on `U` at the time `τ C`. -/
def okOf (U : Finset ι) (R : Gen ι) (τ : Finset ι → ℝ) (C : Finset ι) : Prop :=
  C ⊆ U ∧ C.Nonempty ∧ Unmerged U R C (τ C)

/-- The attachment point given the ring times of all lineages. -/
noncomputable def attachOf (U : Finset ι) (R : Gen ι) (τ : Finset ι → ℝ) : ℝ × Finset ι :=
  firstAlarm (okOf U R τ) τ Finset.univ.toList ∅

theorem attachAlarm_eq_attachOf (Λ : ℝ ≃o ℝ) (U : Finset ι) (R : Gen ι) (t : ℝ) (E : Finset ι → ℝ) :
    attachAlarm Λ U R t E = attachOf U R (lineageRing Λ R t E) := rfl

theorem attachOf_congr {U : Finset ι} {R : Gen ι} {τ τ' : Finset ι → ℝ}
    (h : ∀ C, okOf U R τ C ↔ okOf U R τ' C) (hτ : ∀ C, okOf U R τ C → τ C = τ' C) :
    attachOf U R τ = attachOf U R τ' := by
  have hok : okOf U R τ = okOf U R τ' := funext fun C => propext (h C)
  unfold attachOf
  rw [← hok]
  exact firstAlarm_congr _ _ _ fun C _ hC => hτ C hC

theorem measurable_attachOf (U : Finset ι) (R : Gen ι) : Measurable (attachOf U R) := by
  unfold attachOf
  refine measurable_firstAlarm (X := Finset ι → ℝ) (K := Finset ι)
    (ok := fun τ C => okOf U R τ C) (τ := fun τ C => τ C) (fun C => ?_)
    (fun C => measurable_pi_apply C) _ _
  have : {τ : Finset ι → ℝ | okOf U R τ C}
      = {_τ : Finset ι → ℝ | C ⊆ U ∧ C.Nonempty} ∩
        ⋂ i ∈ C, ⋂ j ∈ U \ C, {τ : Finset ι → ℝ | τ C < R i j} := by
    ext τ
    simp only [okOf, Unmerged, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
  rw [this]
  refine (MeasurableSet.const _).inter ?_
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ =>
    MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
  exact measurableSet_lt (measurable_pi_apply C) measurable_const

open Classical in
/-- Memorylessness of the attachment point. -/
theorem lintegral_attach_restart {Λ : ℝ ≃o ℝ} (U : Finset ι) (hU : U.Nonempty)
    (R : Gen ι) (t x : ℝ) {G : ℝ × Finset ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ E, {E | x < (attachAlarm Λ U R t E).1}.indicator (fun E => G (attachAlarm Λ U R t E)) E
        ∂clocks (Finset ι)
      = ENNReal.ofReal (Real.exp (-attachHazard Λ U R t x))
        * ∫⁻ E, G (attachAlarm Λ U R (max t x) E) ∂clocks (Finset ι) := by
  let El : Finset ι → Prop := fun C => C ⊆ U ∧ C.Nonempty
  -- a lineage that merges at `capDeath < x` accumulates hazard only until then: start its clock
  -- later, by the `Λ`-time between `capDeath` and `x`
  let a : Finset ι → ℝ := fun C =>
    if El C then ring Λ (birth R C t) (Λ x - Λ (capDeath U R C x)) else x + 1
  let F : (Finset ι → ℝ) → ℝ≥0∞ := fun τ => G (attachOf U R τ)
  have hF : Measurable F := hG.comp (measurable_attachOf U R)
  have hmain := lintegral_clocks_restart_ring Λ a x hF
  have ha : ∀ C, El C → a C = ring Λ (birth R C t) (Λ x - Λ (capDeath U R C x)) := fun C hC => by
    simp only [a, hC, if_true]
  have hsum : ∑ C, max (Λ x - Λ (a C)) 0
      = ∑ C ∈ U.powerset.filter (·.Nonempty),
          max (Λ (capDeath U R C x) - Λ (birth R C t)) 0 := by
    have hfilt : U.powerset.filter (·.Nonempty) = Finset.univ.filter El := by
      ext C; simp [El]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases hC : El C
    · rw [if_pos hC, ha C hC, apply_ring]
      congr 1; ring
    · have h1 : a C = x + 1 := by simp only [a, hC, if_false]
      have hlt : Λ x < Λ (x + 1) := Λ.lt_iff_lt.2 (lt_add_one x)
      rw [if_neg hC, h1]
      exact max_eq_right (by linarith)
  have hconst : Real.exp (-(∑ C, max (Λ x - Λ (a C)) 0)) = Real.exp (-attachHazard Λ U R t x) := by
    rw [hsum]; rfl
  rw [hconst] at hmain
  -- the shifted clock, in `Λ`-time
  have hshift : ∀ (E : Finset ι → ℝ) C, El C →
      Λ (ring Λ (a C) (E C))
        = Λ (lineageRing Λ R t E C) + (Λ x - Λ (capDeath U R C x)) := by
    intro E C hC
    rw [ha C hC]
    unfold lineageRing
    rw [apply_ring, apply_ring, apply_ring]
    ring
  have hxiff : ∀ (E : Finset ι → ℝ) C, El C →
      (x < ring Λ (a C) (E C) ↔ capDeath U R C x < lineageRing Λ R t E C) := by
    intro E C hC
    rw [← Λ.lt_iff_lt, hshift E C hC, ← Λ.lt_iff_lt (x := capDeath U R C x)]
    constructor <;> intro h <;> linarith
  have hge0 : ∀ (E : Finset ι → ℝ) C, El C →
      lineageRing Λ R t E C ≤ ring Λ (a C) (E C) := by
    intro E C hC
    rw [← Λ.le_iff_le, hshift E C hC]
    have := Λ.monotone (capDeath_le U R C x)
    linarith
  have hsame0 : ∀ (E : Finset ι → ℝ) C, El C → capDeath U R C x = x →
      ring Λ (a C) (E C) = lineageRing Λ R t E C := by
    intro E C hC hcap
    apply Λ.injective
    rw [hshift E C hC, hcap, sub_self, add_zero]
  have hL : ∫⁻ E, {E | x < (attachAlarm Λ U R t E).1}.indicator
        (fun E => G (attachAlarm Λ U R t E)) E ∂clocks (Finset ι)
      = ∫⁻ E, {E | ∀ C, x < ring Λ (a C) (E C)}.indicator
          (fun E => F fun C => ring Λ (a C) (E C)) E ∂clocks (Finset ι) := by
    refine lintegral_congr_ae ?_
    have hties : ∀ᵐ E ∂clocks (Finset ι),
        ∀ C, E C ≠ Λ (capDeath U R C x) - Λ (birth R C t) := by
      rw [ae_all_iff]
      intro C
      rw [ae_iff]
      simp only [not_not]
      exact Measure.pi_hyperplane _ _ _
    filter_upwards [clocks_pos_ae (P := Finset ι), hties] with E hE hT
    have hne : ∀ C, lineageRing Λ R t E C ≠ capDeath U R C x := by
      intro C h
      apply hT C
      have h' := congrArg Λ h
      unfold lineageRing at h'
      rw [apply_ring] at h'
      linarith
    have hok := attachAlarm_ok Λ U hU R t E
    have hiff : x < (attachAlarm Λ U R t E).1 ↔ ∀ C, x < ring Λ (a C) (E C) := by
      constructor
      · intro hlt C
        by_cases hC : El C
        · rw [hxiff E C hC]
          by_contra hnot
          have hlt' : lineageRing Λ R t E C < capDeath U R C x :=
            lt_of_le_of_ne (not_lt.1 hnot) (hne C)
          obtain ⟨h1, h2⟩ := (lt_capDeath_iff U R C x _).1 hlt'
          have := attachAlarm_le Λ U hU R t E (C := C) ⟨hC.1, hC.2, h2⟩
          linarith
        · simp only [a, hC, if_false]
          exact (lt_add_one x).trans (lt_ring Λ _ (hE C))
      · intro hall
        have hCs : El (attachAlarm Λ U R t E).2 := ⟨hok.1.1, hok.1.2.1⟩
        have h2 : capDeath U R (attachAlarm Λ U R t E).2 x
            < lineageRing Λ R t E (attachAlarm Λ U R t E).2 :=
          (hxiff E _ hCs).1 (hall (attachAlarm Λ U R t E).2)
        rw [hok.2]
        exact lt_of_capDeath_lt h2 hok.1.2.2
    by_cases hlt : x < (attachAlarm Λ U R t E).1
    · have hall := hiff.1 hlt
      rw [Set.indicator_of_mem (by exact hlt), Set.indicator_of_mem (by exact hall)]
      have hcap : ∀ C, okOf U R (lineageRing Λ R t E) C → capDeath U R C x = x := by
        rintro C ⟨hs, hn, hu⟩
        have hd : capDeath U R C x < lineageRing Λ R t E C := (hxiff E C ⟨hs, hn⟩).1 (hall C)
        exact capDeath_eq_of_unmerged (lt_of_capDeath_lt hd hu).le hu
      have heq : attachAlarm Λ U R t E = attachOf U R fun C => ring Λ (a C) (E C) := by
        rw [attachAlarm_eq_attachOf]
        refine attachOf_congr (fun C => ⟨?_, ?_⟩) ?_
        · intro hC
          obtain ⟨hs, hn, hu⟩ := hC
          refine ⟨hs, hn, ?_⟩
          change Unmerged U R C (ring Λ (a C) (E C))
          rw [hsame0 E C ⟨hs, hn⟩ (hcap C ⟨hs, hn, hu⟩)]
          exact hu
        · rintro ⟨hs, hn, hu⟩
          refine ⟨hs, hn, ?_⟩
          have hu' : Unmerged U R C (ring Λ (a C) (E C)) := hu
          exact hu'.mono (hge0 E C ⟨hs, hn⟩)
        · intro C hC
          rw [hsame0 E C ⟨hC.1, hC.2.1⟩ (hcap C hC)]
      change G (attachAlarm Λ U R t E) = G (attachOf U R fun C => ring Λ (a C) (E C))
      rw [heq]
    · rw [Set.indicator_of_notMem (by exact hlt),
        Set.indicator_of_notMem (by exact fun hh => hlt (hiff.2 hh))]
  have hR : ∫⁻ E, G (attachAlarm Λ U R (max t x) E) ∂clocks (Finset ι)
      = ∫⁻ E, F (fun C => ring Λ (max (a C) x) (E C)) ∂clocks (Finset ι) := by
    refine lintegral_congr_ae ?_
    filter_upwards [clocks_pos_ae (P := Finset ι)] with E hE
    -- on a lineage that is unmerged after `x`, the two families of rings agree
    have hsame : ∀ C, El C → capDeath U R C x = x →
        lineageRing Λ R (max t x) E C = ring Λ (max (a C) x) (E C) := by
      intro C hC hcap
      rw [ha C hC, hcap, sub_self, ring_zero]
      unfold lineageRing
      rw [birth_max]
    have hgeR : ∀ C, x ≤ lineageRing Λ R (max t x) E C := fun C =>
      (le_max_right t x).trans ((le_birth R C (max t x)).trans (le_ring Λ _ (hE C).le))
    have heq : attachAlarm Λ U R (max t x) E
        = attachOf U R fun C => ring Λ (max (a C) x) (E C) := by
      rw [attachAlarm_eq_attachOf]
      refine attachOf_congr (fun C => ⟨?_, ?_⟩) ?_
      · rintro ⟨hs, hn, hu⟩
        have hcap := capDeath_eq_of_unmerged (hgeR C) hu
        refine ⟨hs, hn, ?_⟩
        change Unmerged U R C (ring Λ (max (a C) x) (E C))
        rw [← hsame C ⟨hs, hn⟩ hcap]
        exact hu
      · rintro ⟨hs, hn, hu⟩
        have hu' : Unmerged U R C (ring Λ (max (a C) x) (E C)) := hu
        have hge : x ≤ ring Λ (max (a C) x) (E C) :=
          (le_max_right (a C) x).trans (le_ring Λ _ (hE C).le)
        have hcap := capDeath_eq_of_unmerged hge hu'
        refine ⟨hs, hn, ?_⟩
        rw [hsame C ⟨hs, hn⟩ hcap]
        exact hu'
      · rintro C ⟨hs, hn, hu⟩
        exact hsame C ⟨hs, hn⟩ (capDeath_eq_of_unmerged (hgeR C) hu)
    change G (attachAlarm Λ U R (max t x) E)
      = G (attachOf U R fun C => ring Λ (max (a C) x) (E C))
    rw [heq]
  rw [hL, hR, hmain]

end PhyloLean
