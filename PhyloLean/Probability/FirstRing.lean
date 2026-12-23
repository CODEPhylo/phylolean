import PhyloLean.Cites
import PhyloLean.Probability.Clocks

/-!
# The first clock to ring, and when

For independent clocks `a q + θ * E q`, the joint law of which clock of a finite set `J` rings
first and the time at which it rings has a density with respect to Lebesgue measure.

| Object | Meaning |
|---|---|
| `clocks_survival_finset` | the probability that no clock of `J` has rung by time `t` |
| `lintegral_comp_affine` | the change of variables `σ = a + θ * x` on the line |
| `firstRingDens θ a J p σ` | `(1/θ) exp(-(1/θ) ∑_{q ∈ J} (σ - a q)⁺)` for `σ` after the start `a p`, and `0` before |
| `lintegral_clocks_first` | on the event that `p` rings strictly before every other clock of `J`, its ringing time has density `firstRingDens θ a J p` |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.deprecated false

namespace PhyloLean

/-- The probability that no clock of the finite set `J` has rung by time `t`. -/
theorem clocks_survival_finset {P : Type*} [Fintype P] [DecidableEq P] {θ : ℝ} (hθ : 0 < θ)
    (a : P → ℝ) (J : Finset P) (t : ℝ) :
    clocks P {E | ∀ q ∈ J, t < a q + θ * E q}
      = ENNReal.ofReal (Real.exp (-(∑ q ∈ J, max (t - a q) 0) / θ)) := by
  have hset : {E : P → ℝ | ∀ q ∈ J, t < a q + θ * E q}
      = Set.univ.pi fun q => if q ∈ J then {x : ℝ | t < a q + θ * x} else Set.univ := by
    ext E
    constructor
    · intro h q _
      show E q ∈ (if q ∈ J then {x : ℝ | t < a q + θ * x} else Set.univ)
      by_cases hq : q ∈ J
      · rw [if_pos hq]; exact h q hq
      · rw [if_neg hq]; exact Set.mem_univ _
    · intro h q hq
      have : E q ∈ (if q ∈ J then {x : ℝ | t < a q + θ * x} else Set.univ) :=
        h q (Set.mem_univ q)
      rw [if_pos hq] at this
      exact this
  have hm : ∀ q, expMeasure 1 (if q ∈ J then {x : ℝ | t < a q + θ * x} else Set.univ)
      = if q ∈ J then ENNReal.ofReal (Real.exp (-(max (t - a q) 0) / θ)) else 1 := by
    intro q
    by_cases hq : q ∈ J
    · rw [if_pos hq, if_pos hq]; exact expMeasure_survival hθ _ _
    · rw [if_neg hq, if_neg hq]; exact measure_univ
  unfold clocks
  rw [hset, Measure.pi_pi]
  simp_rw [hm]
  rw [Finset.prod_ite_mem, Finset.univ_inter,
    ← ENNReal.ofReal_prod_of_nonneg (fun q _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- The change of variables `σ = a + θ * x` on the line. -/
theorem lintegral_comp_affine {θ : ℝ} (hθ : 0 < θ) (a : ℝ) {K : ℝ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ x, K (a + θ * x) = ENNReal.ofReal θ⁻¹ * ∫⁻ σ, K σ := by
  have h1 : ∫⁻ x, K (a + θ * x) = ∫⁻ u, K (a + u) ∂(Measure.map (fun x => θ * x) volume) :=
    (lintegral_map (hK.comp (measurable_const_add a)) (measurable_const_mul θ)).symm
  rw [h1, Real.map_volume_mul_left hθ.ne', lintegral_smul_measure, abs_of_pos (inv_pos.2 hθ),
    lintegral_add_left_eq_self, smul_eq_mul]

/-- The density of the time at which the clock `p` rings, on the event that it is the first of the
clocks of `J`: `(1/θ) exp(-(1/θ) ∑_{q ∈ J} (σ - a q)⁺)` after the start `a p` of the clock. -/
noncomputable def firstRingDens {P : Type*} (θ : ℝ) (a : P → ℝ) (J : Finset P) (p : P) (σ : ℝ) :
    ℝ≥0∞ :=
  if a p < σ then ENNReal.ofReal (θ⁻¹ * Real.exp (-(∑ q ∈ J, max (σ - a q) 0) / θ)) else 0

/-- **The first clock to ring, and when.** On the event that the clock `p` rings strictly before
every other clock of `J`, the time at which it rings has density `firstRingDens θ a J p`. -/
@[cites norris1997
  "memorylessness of exponential clocks; the first of several independent clocks"
  "standard"
  with PhyloLean.clocks_restrict_map]
theorem lintegral_clocks_first {P : Type*} [Fintype P] [DecidableEq P] {θ : ℝ} (hθ : 0 < θ)
    (a : P → ℝ) (J : Finset P) {p : P} (hp : p ∈ J) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ E, {E : P → ℝ | ∀ q ∈ J, q ≠ p → a p + θ * E p < a q + θ * E q}.indicator
        (fun E => g (a p + θ * E p)) E ∂clocks P
      = ∫⁻ σ, g σ * firstRingDens θ a J p σ := by
  classical
  set W : Set (P → ℝ) := {E | ∀ q ∈ J, q ≠ p → a p + θ * E p < a q + θ * E q} with hW
  -- the survival of the other clocks
  set S : ℝ → ℝ≥0∞ := fun σ =>
    ENNReal.ofReal (Real.exp (-(∑ q ∈ J.erase p, max (σ - a q) 0) / θ)) with hSdef
  have hSm : Measurable S := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine (Measurable.neg ?_).div_const θ
    exact Finset.measurable_sum _ fun q _ => (measurable_id.sub measurable_const).max measurable_const
  have hWm : MeasurableSet W := by
    have e : W = ⋂ q : P, {E : P → ℝ | q ∈ J → q ≠ p → a p + θ * E p < a q + θ * E q} := by
      ext E
      simp only [hW, Set.mem_iInter]
      exact Iff.rfl
    rw [e]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : q ∈ J ∧ q ≠ p
    · have e' : {E : P → ℝ | q ∈ J → q ≠ p → a p + θ * E p < a q + θ * E q}
          = {E : P → ℝ | a p + θ * E p < a q + θ * E q} := by
        ext E
        exact ⟨fun h => h hq.1 hq.2, fun h _ _ => h⟩
      rw [e']
      exact measurableSet_lt (by fun_prop) (by fun_prop)
    · have e' : {E : P → ℝ | q ∈ J → q ≠ p → a p + θ * E p < a q + θ * E q} = Set.univ := by
        ext E
        exact ⟨fun _ => Set.mem_univ _, fun _ h1 h2 => absurd ⟨h1, h2⟩ hq⟩
      rw [e']
      exact MeasurableSet.univ
  have hFm : Measurable (W.indicator fun E : P → ℝ => g (a p + θ * E p)) :=
    (hg.comp (by fun_prop)).indicator hWm
  -- split off the clock `p`
  have he := (measurePreserving_clocks_split (P := P) (fun i => i ≠ p)).symm
  have hpp : ¬ (p ≠ p) := fun h => h rfl
  have hcomp : Measurable fun yz : ({i // i ≠ p} → ℝ) × ({i // ¬ i ≠ p} → ℝ) =>
      W.indicator (fun E : P → ℝ => g (a p + θ * E p))
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P => ℝ) (fun i => i ≠ p)).symm yz) :=
    hFm.comp he.measurable
  rw [← he.lintegral_comp hFm, lintegral_prod_symm _ hcomp.aemeasurable]
  -- the inner integral, over the other clocks
  have hinner : ∀ z : {i // ¬ i ≠ p} → ℝ,
      ∫⁻ y, W.indicator (fun E : P → ℝ => g (a p + θ * E p))
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P => ℝ) (fun i => i ≠ p)).symm (y, z))
          ∂clocks {i // i ≠ p}
        = (fun x : ℝ => g (a p + θ * x) * S (a p + θ * x)) (z ⟨p, hpp⟩) := by
    intro z
    set σ : ℝ := a p + θ * z ⟨p, hpp⟩ with hσ
    set J' : Finset {i // i ≠ p} := Finset.univ.filter fun q => q.1 ∈ J with hJ'
    have hval : ∀ y : {i // i ≠ p} → ℝ,
        W.indicator (fun E : P → ℝ => g (a p + θ * E p))
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P => ℝ) (fun i => i ≠ p)).symm (y, z))
        = {y : {i // i ≠ p} → ℝ | ∀ q ∈ J', σ < a q.1 + θ * y q}.indicator (fun _ => g σ) y := by
      intro y
      have hpv : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P => ℝ) (fun i => i ≠ p)).symm
          (y, z) p = z ⟨p, hpp⟩ := by
        simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
        rw [dif_neg hpp]
      have hqv : ∀ (q : P) (hq : q ≠ p),
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P => ℝ) (fun i => i ≠ p)).symm
            (y, z) q = y ⟨q, hq⟩ := by
        intro q hq
        simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
        rw [dif_pos hq]
      have hiff : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P => ℝ) (fun i => i ≠ p)).symm
            (y, z) ∈ W ↔ y ∈ {y : {i // i ≠ p} → ℝ | ∀ q ∈ J', σ < a q.1 + θ * y q} := by
        constructor
        · intro h q hq
          have hqJ : q.1 ∈ J := (Finset.mem_filter.1 hq).2
          have := h q.1 hqJ q.2
          rw [hpv, hqv q.1 q.2] at this
          exact this
        · intro h q hqJ hq
          have := h ⟨q, hq⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hqJ⟩)
          rw [hpv, hqv q hq]
          exact this
      by_cases hmem : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P => ℝ)
          (fun i => i ≠ p)).symm (y, z) ∈ W
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.1 hmem), hpv]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (fun h => hmem (hiff.2 h))]
    have hset : MeasurableSet {y : {i // i ≠ p} → ℝ | ∀ q ∈ J', σ < a q.1 + θ * y q} := by
      have e : {y : {i // i ≠ p} → ℝ | ∀ q ∈ J', σ < a q.1 + θ * y q}
          = ⋂ q : {i // i ≠ p}, {y : {i // i ≠ p} → ℝ | q ∈ J' → σ < a q.1 + θ * y q} := by
        ext y
        simp only [Set.mem_iInter]
        exact Iff.rfl
      rw [e]
      refine MeasurableSet.iInter fun q => ?_
      by_cases hq : q ∈ J'
      · have e' : {y : {i // i ≠ p} → ℝ | q ∈ J' → σ < a q.1 + θ * y q}
            = {y : {i // i ≠ p} → ℝ | σ < a q.1 + θ * y q} := by
          ext y
          exact ⟨fun h => h hq, fun h _ => h⟩
        rw [e']
        exact measurableSet_lt measurable_const (by fun_prop)
      · have e' : {y : {i // i ≠ p} → ℝ | q ∈ J' → σ < a q.1 + θ * y q} = Set.univ := by
          ext y
          exact ⟨fun _ => Set.mem_univ _, fun _ h => absurd h hq⟩
        rw [e']
        exact MeasurableSet.univ
    have hsum : ∑ q ∈ J', max (σ - a q.1) 0 = ∑ q ∈ J.erase p, max (σ - a q) 0 := by
      have hmap : J'.map (Function.Embedding.subtype fun i => i ≠ p) = J.erase p := by
        ext q
        simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_erase, hJ',
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨q', hq', rfl⟩
          exact ⟨q'.2, hq'⟩
        · rintro ⟨hq, hqJ⟩
          exact ⟨⟨q, hq⟩, hqJ, rfl⟩
      rw [← hmap, Finset.sum_map]
      rfl
    simp_rw [hval]
    rw [lintegral_indicator hset, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, clocks_survival_finset hθ (fun q : {i // i ≠ p} => a q.1) J' σ, hsum]
  simp_rw [hinner]
  -- the outer integral, over the clock `p`
  have hGm : Measurable fun x : ℝ => g (a p + θ * x) * S (a p + θ * x) :=
    (hg.comp (by fun_prop)).mul (hSm.comp (by fun_prop))
  have houter : ∫⁻ z : {i // ¬ i ≠ p} → ℝ,
        (fun x : ℝ => g (a p + θ * x) * S (a p + θ * x)) (z ⟨p, hpp⟩) ∂clocks {i // ¬ i ≠ p}
      = ∫⁻ x, g (a p + θ * x) * S (a p + θ * x) ∂expMeasure 1 :=
    (measurePreserving_eval (μ := fun _ : {i // ¬ i ≠ p} => expMeasure 1) ⟨p, hpp⟩).lintegral_comp
      hGm
  rw [houter]
  -- change of variables on the line
  have hpdf : Measurable (exponentialPDF 1) := by
    unfold exponentialPDF; fun_prop
  set K : ℝ → ℝ≥0∞ := fun σ => exponentialPDF 1 ((σ - a p) / θ) * (g σ * S σ) with hKdef
  have hKm : Measurable K :=
    (hpdf.comp ((measurable_id.sub measurable_const).div_const θ)).mul (hg.mul hSm)
  have hK : ∀ x : ℝ, (exponentialPDF 1 * fun x : ℝ => g (a p + θ * x) * S (a p + θ * x)) x
      = K (a p + θ * x) := by
    intro x
    have hx : (a p + θ * x - a p) / θ = x := by
      field_simp
      ring
    simp only [Pi.mul_apply, hKdef, hx]
  rw [expMeasure_one_eq, lintegral_withDensity_eq_lintegral_mul _ hpdf hGm]
  simp_rw [hK]
  rw [lintegral_comp_affine hθ (a p) hKm, ← lintegral_const_mul _ hKm]
  apply lintegral_congr_ae
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (a p))] with σ hσ
  have hσne : σ ≠ a p := hσ
  simp only [hKdef, firstRingDens]
  rcases lt_or_gt_of_ne hσne with h | h
  · rw [exponentialPDF_of_neg (div_neg_of_neg_of_pos (by linarith) hθ), if_neg (not_lt.2 h.le)]
    simp
  · rw [exponentialPDF_of_nonneg (div_nonneg (by linarith) hθ.le), if_pos h]
    have hsplit : ∑ q ∈ J, max (σ - a q) 0
        = (σ - a p) + ∑ q ∈ J.erase p, max (σ - a q) 0 := by
      rw [← Finset.add_sum_erase J _ hp, max_eq_left (by linarith)]
    have hreal : θ⁻¹ * Real.exp (-(∑ q ∈ J, max (σ - a q) 0) / θ)
        = θ⁻¹ * (1 * Real.exp (-(1 * ((σ - a p) / θ))))
          * Real.exp (-(∑ q ∈ J.erase p, max (σ - a q) 0) / θ) := by
      rw [hsplit, mul_assoc, one_mul, one_mul, ← Real.exp_add]
      congr 2
      ring
    have hE : ENNReal.ofReal (θ⁻¹ * Real.exp (-(∑ q ∈ J, max (σ - a q) 0) / θ))
        = ENNReal.ofReal θ⁻¹ * ENNReal.ofReal (1 * Real.exp (-(1 * ((σ - a p) / θ))))
          * ENNReal.ofReal (Real.exp (-(∑ q ∈ J.erase p, max (σ - a q) 0) / θ)) := by
      rw [hreal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    rw [hE]
    simp only [hSdef]
    generalize ENNReal.ofReal θ⁻¹ = A
    generalize ENNReal.ofReal (1 * Real.exp (-(1 * ((σ - a p) / θ)))) = B
    generalize ENNReal.ofReal (Real.exp (-(∑ q ∈ J.erase p, max (σ - a q) 0) / θ)) = C
    ring

/-- `Λ` is the time change of a constant population size `θ`: every clock rings at
`a + θ * x`. This holds for `constRate θ hθ`, and for it shifted by a constant. -/
def IsConstRate (Λ : ℝ ≃o ℝ) (θ : ℝ) : Prop := ∀ a x, ring Λ a x = a + θ * x

theorem isConstRate_constRate (θ : ℝ) (hθ : 0 < θ) : IsConstRate (constRate θ hθ) θ :=
  ring_constRate θ hθ

end PhyloLean
