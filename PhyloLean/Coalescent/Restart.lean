import PhyloLean.Coalescent.Markov

/-!
# Memorylessness at the first coalescence

`lintegral_step_restart`: on the event that nothing has merged by height `h`, the next coalescence
is distributed as the first coalescence of the same system looked at from time `max t₀ h`.
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first alarm only reads the times of the allowed keys of the list. -/
theorem firstAlarm_congr {K : Type*} (ok : K → Prop) {τ τ' : K → ℝ} (l : List K) (k₀ : K)
    (h : ∀ C ∈ l, ok C → τ C = τ' C) : firstAlarm ok τ l k₀ = firstAlarm ok τ' l k₀ := by
  induction l with
  | nil => rfl
  | cons C l ih =>
    have ih' := ih fun C' hC' => h C' (List.mem_cons_of_mem _ hC')
    rw [firstAlarm_cons, firstAlarm_cons, ih']
    by_cases hC : ok C
    · rw [h C (by simp) hC]
    · simp [hC]

theorem pairStart_max (T : Gen ι) (t₀ h : ℝ) (p : Sym2 (Finset ι)) :
    pairStart T (max t₀ h) p = max (pairStart T t₀ p) h := by
  induction p using Sym2.ind with
  | _ X Y =>
    simp only [pairStart_mk, birth_max]
    rw [max_max_max_comm, max_self]

/-- The state after the first of the rings `τ` among the pairs of `𝒜`. -/
noncomputable def mergeFirst (𝒜 : Finset (Finset ι)) (T : Gen ι) (τ : Sym2 (Finset ι) → ℝ) :
    Finset (Finset ι) × Gen ι × ℝ :=
  mergeState 𝒜 T (firstAlarm (IsPair 𝒜) τ Finset.univ.toList s(∅, ∅)).1
    (firstAlarm (IsPair 𝒜) τ Finset.univ.toList s(∅, ∅)).2

theorem not_isPair_diag (𝒜 : Finset (Finset ι)) (X : Finset ι) : ¬ IsPair 𝒜 s(X, X) := by
  intro h; exact h.1 (by simp)

theorem measurable_mergeFirst (𝒜 : Finset (Finset ι)) (T : Gen ι) :
    Measurable (mergeFirst 𝒜 T) := by
  unfold mergeFirst
  have hfa : Measurable fun τ : Sym2 (Finset ι) → ℝ =>
      firstAlarm (IsPair 𝒜) τ Finset.univ.toList s(∅, ∅) :=
    measurable_firstAlarm (X := Sym2 (Finset ι) → ℝ) (K := Sym2 (Finset ι))
      (ok := fun _ p => IsPair 𝒜 p) (τ := fun x p => x p)
      (fun k => MeasurableSet.const _) (fun k => measurable_pi_apply k) _ _
  have hg : ∀ p : Sym2 (Finset ι), Measurable fun τ : Sym2 (Finset ι) → ℝ =>
      mergeState 𝒜 T (firstAlarm (IsPair 𝒜) τ Finset.univ.toList s(∅, ∅)).1 p := fun p => by
    have h0 : Measurable fun τ : Sym2 (Finset ι) → ℝ =>
        ((T, (firstAlarm (IsPair 𝒜) τ Finset.univ.toList s(∅, ∅)).1) : Gen ι × ℝ) :=
      measurable_const.prodMk hfa.fst
    exact (measurable_mergeState 𝒜 p).comp h0
  exact measurable_comp_discrete (g := fun p (τ : Sym2 (Finset ι) → ℝ) =>
    mergeState 𝒜 T (firstAlarm (IsPair 𝒜) τ Finset.univ.toList s(∅, ∅)).1 p) hg hfa.snd

/-- When there is a pair to merge, the step is `mergeFirst` of any rings that agree with the pair
rings on the pairs of `𝒜`. -/
theorem step_eq_mergeFirst (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (hpair : ∃ p, IsPair 𝒜 p) (E : Sym2 (Finset ι) → ℝ) (τ : Sym2 (Finset ι) → ℝ)
    (hτ : ∀ p, IsPair 𝒜 p → τ p = pairRing Λ T t₀ E p) :
    step Λ 𝒜 T t₀ E = mergeFirst 𝒜 T τ := by
  have hfa : firstPair Λ 𝒜 T t₀ E = firstAlarm (IsPair 𝒜) τ Finset.univ.toList s(∅, ∅) := by
    unfold firstPair
    exact firstAlarm_congr _ _ _ fun p _ hp => (hτ p hp).symm
  have hok : IsPair 𝒜 (firstPair Λ 𝒜 T t₀ E).2 := by
    obtain ⟨p, hp⟩ := hpair
    exact ((firstAlarm_spec (IsPair 𝒜) (pairRing Λ T t₀ E) Finset.univ.toList s(∅, ∅)
      (not_isPair_diag 𝒜 ∅)).1).2 ⟨p, by simp, hp⟩
  unfold step mergeFirst
  rw [if_pos hok, hfa]

open Classical in
/-- Memorylessness at the first coalescence. -/
theorem lintegral_step_restart {Λ : ℝ ≃o ℝ} (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ h : ℝ)
    (hpair : ∃ p, IsPair 𝒜 p) {G : Finset (Finset ι) × Gen ι × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ E, {E | h < (firstPair Λ 𝒜 T t₀ E).1}.indicator (fun E => G (step Λ 𝒜 T t₀ E)) E
        ∂clocks (Sym2 (Finset ι))
      = ENNReal.ofReal (Real.exp (-(∑ p ∈ Finset.univ.filter (IsPair 𝒜),
            max (Λ h - Λ (pairStart T t₀ p)) 0)))
        * ∫⁻ E, G (step Λ 𝒜 T (max t₀ h) E) ∂clocks (Sym2 (Finset ι)) := by
  -- starts: the pair starts on pairs, and something after `h` elsewhere
  let a : Sym2 (Finset ι) → ℝ := fun p => if IsPair 𝒜 p then pairStart T t₀ p else h + 1
  let F : (Sym2 (Finset ι) → ℝ) → ℝ≥0∞ := fun τ => G (mergeFirst 𝒜 T τ)
  have hF : Measurable F := hG.comp (measurable_mergeFirst 𝒜 T)
  have hmain := lintegral_clocks_restart_ring Λ a h hF
  have hsum : ∑ p, max (Λ h - Λ (a p)) 0 = ∑ p ∈ Finset.univ.filter (IsPair 𝒜),
      max (Λ h - Λ (pairStart T t₀ p)) 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : IsPair 𝒜 p
    · simp [a, hp]
    · have hlt : Λ h < Λ (h + 1) := Λ.lt_iff_lt.2 (lt_add_one h)
      simp only [a, hp, if_false]
      exact max_eq_right (by linarith)
  rw [hsum] at hmain
  have hL : ∫⁻ E, {E | h < (firstPair Λ 𝒜 T t₀ E).1}.indicator (fun E => G (step Λ 𝒜 T t₀ E)) E
        ∂clocks (Sym2 (Finset ι))
      = ∫⁻ E, {E | ∀ p, h < ring Λ (a p) (E p)}.indicator (fun E => F fun p => ring Λ (a p) (E p)) E
        ∂clocks (Sym2 (Finset ι)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [clocks_pos_ae (P := Sym2 (Finset ι))] with E hE
    have hstep : step Λ 𝒜 T t₀ E = mergeFirst 𝒜 T fun p => ring Λ (a p) (E p) :=
      step_eq_mergeFirst Λ 𝒜 T t₀ hpair E _ fun p hp => by simp [a, hp, pairRing]
    have hspec := firstAlarm_spec (IsPair 𝒜) (pairRing Λ T t₀ E) Finset.univ.toList s(∅, ∅)
      (not_isPair_diag 𝒜 ∅)
    have hok : IsPair 𝒜 (firstPair Λ 𝒜 T t₀ E).2 := by
      obtain ⟨p, hp⟩ := hpair
      exact hspec.1.2 ⟨p, by simp, hp⟩
    obtain ⟨-, hval, hmin⟩ := hspec.2.1 hok
    have hiff : h < (firstPair Λ 𝒜 T t₀ E).1 ↔ ∀ p, h < ring Λ (a p) (E p) := by
      constructor
      · intro hlt p
        by_cases hp : IsPair 𝒜 p
        · have := hmin p (by simp) hp
          have h2 : pairRing Λ T t₀ E p = ring Λ (a p) (E p) := by simp [a, hp, pairRing]
          rw [← h2]
          exact lt_of_lt_of_le hlt this
        · simp only [a, hp, if_false]
          exact (lt_add_one h).trans (lt_ring Λ _ (hE p))
      · intro hall
        have := hall (firstPair Λ 𝒜 T t₀ E).2
        have h2 : pairRing Λ T t₀ E (firstPair Λ 𝒜 T t₀ E).2
            = ring Λ (a (firstPair Λ 𝒜 T t₀ E).2) (E (firstPair Λ 𝒜 T t₀ E).2) := by
          simp [a, hok, pairRing]
        change h < (firstAlarm (IsPair 𝒜) (pairRing Λ T t₀ E) Finset.univ.toList s(∅, ∅)).1
        rw [hval]
        change h < pairRing Λ T t₀ E (firstPair Λ 𝒜 T t₀ E).2
        rw [h2]
        exact this
    by_cases hlt : h < (firstPair Λ 𝒜 T t₀ E).1
    · rw [Set.indicator_of_mem (by exact hlt), Set.indicator_of_mem (by exact hiff.1 hlt), hstep]
    · rw [Set.indicator_of_notMem (by exact hlt),
        Set.indicator_of_notMem (by exact fun hh => hlt (hiff.2 hh))]
  have hR : ∫⁻ E, G (step Λ 𝒜 T (max t₀ h) E) ∂clocks (Sym2 (Finset ι))
      = ∫⁻ E, F (fun p => ring Λ (max (a p) h) (E p)) ∂clocks (Sym2 (Finset ι)) := by
    refine lintegral_congr fun E => ?_
    have hstep : step Λ 𝒜 T (max t₀ h) E = mergeFirst 𝒜 T fun p => ring Λ (max (a p) h) (E p) :=
      step_eq_mergeFirst Λ 𝒜 T (max t₀ h) hpair E _ fun p hp => by
        simp [a, hp, pairRing, pairStart_max]
    rw [hstep]
  rw [hL, hR, hmain]

end PhyloLean
