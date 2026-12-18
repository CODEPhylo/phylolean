import Mathlib.Probability.Distributions.Exponential
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Finite families of independent exponential clocks

`clocks P` is the law of independent mean-one exponential variables indexed by a finite type `P`.
A clock is `a p + θ * E p`: it starts at `a p` and rings after an exponential time of mean `θ`.
The file proves memorylessness of such a family, the survival probability of its minimum, that
two clocks almost surely ring at different times, and bookkeeping for splitting and reindexing.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PhyloLean

/-! ## One clock -/

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

lemma expMeasure_one_eq : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl

instance : NullSingletonClass (expMeasure 1) := by
  rw [expMeasure_one_eq]; infer_instance

/-- Memorylessness of one exponential clock, in integral form. -/
theorem lintegral_expMeasure_restart {θ : ℝ} (hθ : 0 < θ) (a t : ℝ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, {x | t < a + θ * x}.indicator (fun x => F (a + θ * x)) x ∂expMeasure 1
      = ENNReal.ofReal (Real.exp (-(max (t - a) 0) / θ))
        * ∫⁻ x, F (max a t + θ * x) ∂expMeasure 1 := by
  set c : ℝ := max (t - a) 0 / θ with hc
  have hc0 : 0 ≤ c := div_nonneg (le_max_right _ _) hθ.le
  have hθc : θ * c = max (t - a) 0 := by rw [hc]; field_simp
  have hmax : max a t = a + θ * c := by
    rw [hθc]
    rcases le_total t a with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hS : MeasurableSet {x : ℝ | t < a + θ * x} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hpdf : Measurable (exponentialPDF 1) := by
    unfold exponentialPDF; fun_prop
  have hG : Measurable fun x => F (a + θ * x) := hF.comp (by fun_prop)
  have hG' : Measurable fun x => F (max a t + θ * x) := hF.comp (by fun_prop)
  rw [expMeasure_one_eq, lintegral_withDensity_eq_lintegral_mul _ hpdf (hG.indicator hS),
    lintegral_withDensity_eq_lintegral_mul _ hpdf hG', ← lintegral_const_mul _ (hpdf.mul hG')]
  -- translate the right side by `c`
  have htr : ∫⁻ y, ENNReal.ofReal (Real.exp (-(max (t - a) 0) / θ))
        * (exponentialPDF 1 * fun x => F (max a t + θ * x)) y
      = ∫⁻ x, ENNReal.ofReal (Real.exp (-(max (t - a) 0) / θ))
        * (exponentialPDF 1 * fun x => F (max a t + θ * x)) (x - c) :=
    (lintegral_sub_right_eq_self
      (fun y => ENNReal.ofReal (Real.exp (-(max (t - a) 0) / θ))
        * (exponentialPDF 1 * fun x => F (max a t + θ * x)) y) c).symm
  rw [htr]
  apply lintegral_congr_ae
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with x hx
  have hxc : x ≠ c := hx
  have hexp : -(max (t - a) 0) / θ = -c := by rw [hc]; ring
  simp only [Pi.mul_apply, hexp]
  rcases lt_or_gt_of_ne hxc with h | h
  · -- below `c`: both sides vanish
    rw [exponentialPDF_of_neg (show x - c < 0 by linarith)]
    simp only [zero_mul, mul_zero]
    by_cases hx0 : x < 0
    · rw [exponentialPDF_of_neg hx0, zero_mul]
    · have hnot : x ∉ {x : ℝ | t < a + θ * x} := by
        simp only [mem_ofPred_eq, not_lt]
        have hcpos : 0 < c := lt_of_le_of_lt (not_lt.mp hx0) h
        have hta : max (t - a) 0 = t - a := by
          by_contra hne
          have : max (t - a) 0 = 0 := by
            rcases max_choice (t - a) 0 with h1 | h1
            · exact absurd h1 hne
            · exact h1
          rw [this] at hθc
          have : c = 0 := by
            rcases mul_eq_zero.mp hθc with h2 | h2
            · exact absurd h2 hθ.ne'
            · exact h2
          linarith
        have : θ * x < θ * c := mul_lt_mul_of_pos_left h hθ
        rw [hθc, hta] at this
        linarith
      rw [indicator_of_notMem hnot, mul_zero]
  · -- above `c`
    have hx0 : 0 ≤ x := by linarith
    have hin : x ∈ {x : ℝ | t < a + θ * x} := by
      simp only [mem_ofPred_eq]
      have h1 : θ * c < θ * x := mul_lt_mul_of_pos_left h hθ
      have h2 : t - a ≤ θ * c := by rw [hθc]; exact le_max_left _ _
      linarith
    rw [indicator_of_mem hin, exponentialPDF_of_nonneg hx0,
      exponentialPDF_of_nonneg (show 0 ≤ x - c by linarith), hmax]
    have harg : a + θ * c + θ * (x - c) = a + θ * x := by ring
    rw [harg, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    rw [one_mul, one_mul, one_mul, one_mul, ← Real.exp_add]
    congr 1; ring

/-- Memorylessness of one exponential clock, as an identity of measures. -/
theorem expMeasure_restrict_map {θ : ℝ} (hθ : 0 < θ) (a t : ℝ) :
    ((expMeasure 1).restrict {x | t < a + θ * x}).map (fun x => a + θ * x)
      = ENNReal.ofReal (Real.exp (-(max (t - a) 0) / θ))
        • (expMeasure 1).map (fun x => max a t + θ * x) := by
  have hS : MeasurableSet {x : ℝ | t < a + θ * x} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hg : Measurable fun x : ℝ => a + θ * x := by fun_prop
  have hg' : Measurable fun x : ℝ => max a t + θ * x := by fun_prop
  ext A hA
  have hF : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hA
  have h := lintegral_expMeasure_restart hθ a t hF
  rw [smul_apply, smul_eq_mul, ← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map hF hg, lintegral_map hF hg', ← lintegral_indicator hS]
  exact h

/-- The probability that one clock has not rung by time `t`. -/
theorem expMeasure_survival {θ : ℝ} (hθ : 0 < θ) (a t : ℝ) :
    expMeasure 1 {x | t < a + θ * x} = ENNReal.ofReal (Real.exp (-(max (t - a) 0) / θ)) := by
  have hS : MeasurableSet {x : ℝ | t < a + θ * x} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h := lintegral_expMeasure_restart hθ a t (F := fun _ => 1) measurable_const
  simpa [lintegral_indicator hS] using h

/-! ## Families of clocks -/

/-- Independent mean-one exponential variables indexed by a finite type. -/
noncomputable def clocks (P : Type*) [Fintype P] : Measure (P → ℝ) :=
  Measure.pi fun _ => expMeasure 1

instance {P : Type*} [Fintype P] : IsProbabilityMeasure (clocks P) := by
  unfold clocks; infer_instance

/-- Scaling every factor of a finite product measure scales the product by the product of the
constants. -/
lemma pi_smul_measure {P : Type*} [Fintype P] (c : P → ℝ≥0∞) (hc : ∀ p, c p ≠ ∞)
    (ν : P → Measure ℝ) [∀ p, IsFiniteMeasure (ν p)] :
    Measure.pi (fun p => c p • ν p) = (∏ p, c p) • Measure.pi ν := by
  have : ∀ p, IsFiniteMeasure (c p • ν p) := fun p =>
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (hc p).lt_top (measure_lt_top _ _)⟩
  refine Measure.pi_eq fun s _ => ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  simp [smul_apply]

/-- Memorylessness of a family of clocks, as an identity of measures. -/
theorem clocks_restrict_map {P : Type*} [Fintype P] {θ : ℝ} (hθ : 0 < θ) (a : P → ℝ) (t : ℝ) :
    ((clocks P).restrict {E | ∀ p, t < a p + θ * E p}).map (fun E p => a p + θ * E p)
      = ENNReal.ofReal (Real.exp (-(∑ p, max (t - a p) 0) / θ))
        • (clocks P).map (fun E p => max (a p) t + θ * E p) := by
  have hset : {E : P → ℝ | ∀ p, t < a p + θ * E p}
      = Set.univ.pi fun p => {x : ℝ | t < a p + θ * x} := by
    ext E; simp
  have hg : ∀ p, Measurable fun x : ℝ => a p + θ * x := fun p => by fun_prop
  have hg' : ∀ p, Measurable fun x : ℝ => max (a p) t + θ * x := fun p => by fun_prop
  have hprob : ∀ p, IsProbabilityMeasure ((expMeasure 1).map fun x => max (a p) t + θ * x) :=
    fun p => (Measure.isProbabilityMeasure_map_iff (hg' p).aemeasurable).mpr inferInstance
  unfold clocks
  rw [hset, Measure.restrict_pi_pi,
    Measure.pi_map_pi (f := fun p x => a p + θ * x) (fun p => (hg p).aemeasurable),
    Measure.pi_map_pi (f := fun p x => max (a p) t + θ * x) (fun p => (hg' p).aemeasurable)]
  simp_rw [expMeasure_restrict_map hθ]
  rw [pi_smul_measure _ (fun p => ENNReal.ofReal_ne_top)]
  congr 1
  rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Memorylessness of the family: on the event that every clock `a p + θ * E p` is after `t`,
the family is distributed as clocks restarted at `max (a p) t`. -/
theorem lintegral_clocks_restart {P : Type*} [Fintype P] {θ : ℝ} (hθ : 0 < θ) (a : P → ℝ) (t : ℝ)
    {F : (P → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ E, {E | ∀ p, t < a p + θ * E p}.indicator (fun E => F fun p => a p + θ * E p) E ∂clocks P
      = ENNReal.ofReal (Real.exp (-(∑ p, max (t - a p) 0) / θ))
        * ∫⁻ E, F (fun p => max (a p) t + θ * E p) ∂clocks P := by
  have hS : MeasurableSet {E : P → ℝ | ∀ p, t < a p + θ * E p} := by
    have : {E : P → ℝ | ∀ p, t < a p + θ * E p} = ⋂ p, {E | t < a p + θ * E p} := by
      ext E; simp
    rw [this]
    exact MeasurableSet.iInter fun p => measurableSet_lt measurable_const (by fun_prop)
  have hg : Measurable fun (E : P → ℝ) p => a p + θ * E p := by fun_prop
  have hg' : Measurable fun (E : P → ℝ) p => max (a p) t + θ * E p := by fun_prop
  have h := congrArg (fun μ => ∫⁻ y, F y ∂μ) (clocks_restrict_map (P := P) hθ a t)
  rw [lintegral_map hF hg, lintegral_smul_measure, lintegral_map hF hg', smul_eq_mul] at h
  rw [lintegral_indicator hS]
  exact h

/-- The probability that no clock of the family has rung by time `t`. -/
theorem clocks_survival {P : Type*} [Fintype P] {θ : ℝ} (hθ : 0 < θ) (a : P → ℝ) (t : ℝ) :
    clocks P {E | ∀ p, t < a p + θ * E p}
      = ENNReal.ofReal (Real.exp (-(∑ p, max (t - a p) 0) / θ)) := by
  have hS : MeasurableSet {E : P → ℝ | ∀ p, t < a p + θ * E p} := by
    have : {E : P → ℝ | ∀ p, t < a p + θ * E p} = ⋂ p, {E | t < a p + θ * E p} := by
      ext E; simp
    rw [this]
    exact MeasurableSet.iInter fun p => measurableSet_lt measurable_const (by fun_prop)
  have h := lintegral_clocks_restart (P := P) hθ a t (F := fun _ => 1) measurable_const
  simpa [lintegral_indicator hS] using h

/-- Clocks are positive almost surely. -/
theorem clocks_pos_ae {P : Type*} [Fintype P] : ∀ᵐ E ∂clocks P, ∀ p, 0 < E p := by
  have h := clocks_survival (P := P) one_pos (fun _ => 0) 0
  simp only [zero_add, one_mul, sub_self, max_self, Finset.sum_const_zero, neg_zero, zero_div,
    Real.exp_zero, ENNReal.ofReal_one] at h
  have hS : MeasurableSet {E : P → ℝ | ∀ p, 0 < E p} := by
    have : {E : P → ℝ | ∀ p, 0 < E p} = ⋂ p, {E | 0 < E p} := by ext E; simp
    rw [this]
    exact MeasurableSet.iInter fun p => measurableSet_lt measurable_const (measurable_pi_apply p)
  rw [ae_iff]
  have hc : {E : P → ℝ | ¬ ∀ p, 0 < E p} = {E : P → ℝ | ∀ p, 0 < E p}ᶜ := rfl
  rw [hc, prob_compl_eq_zero_iff hS]
  exact h

/-! ## Splitting and reindexing -/

/-- Clocks split over a predicate on the index into two independent families. -/
theorem measurePreserving_clocks_split {P : Type*} [Fintype P] (q : P → Prop) [DecidablePred q] :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P => ℝ) q)
      (clocks P) ((clocks {p // q p}).prod (clocks {p // ¬ q p})) :=
  measurePreserving_piEquivPiSubtypeProd (fun _ : P => expMeasure 1) q

/-- Clocks reindexed along an equivalence of index types are clocks. -/
theorem measurePreserving_clocks_reindex {P P' : Type*} [Fintype P] [Fintype P'] (f : P' ≃ P) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : P => ℝ) f) (clocks P') (clocks P) :=
  measurePreserving_piCongrLeft (fun _ : P => expMeasure 1) f

/-- Two different clocks ring at different times, almost surely. -/
theorem clocks_tie_null {P : Type*} [Fintype P] {θ : ℝ} (hθ : 0 < θ) (a : P → ℝ) {p q : P}
    (hpq : p ≠ q) : clocks P {E | a p + θ * E p = a q + θ * E q} = 0 := by
  classical
  have hS : MeasurableSet {E : P → ℝ | a p + θ * E p = a q + θ * E q} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  -- split off the coordinate `p`
  have he := (measurePreserving_clocks_split (P := P) (fun i => i ≠ p)).symm
  rw [← he.measure_preimage hS.nullMeasurableSet,
    Measure.measure_prod_null (he.measurable hS)]
  refine Filter.Eventually.of_forall fun x => ?_
  have hp : ¬ (p ≠ p) := fun h => h rfl
  have hsub : (Prod.mk x ⁻¹' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P => ℝ)
        (fun i => i ≠ p)).symm ⁻¹' {E : P → ℝ | a p + θ * E p = a q + θ * E q}))
      ⊆ {y : {i // ¬ i ≠ p} → ℝ | y ⟨p, hp⟩ = (a q + θ * x ⟨q, hpq.symm⟩ - a p) / θ} := by
    intro y hy
    simp only [mem_preimage, mem_ofPred_eq, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
      dite_eq_right hp, dite_eq_left hpq.symm] at hy
    simp only [mem_ofPred_eq]
    field_simp
    linarith
  exact measure_mono_null hsub (Measure.pi_hyperplane _ _ _)

/-! ## Time changes

A population size that varies in time enters through its cumulative coalescent intensity `Λ`, an
increasing bijection of the line: `Λ t = ∫ du / θ(u)`. A clock that starts at `a` and is driven by
the mean-one exponential variable `x` rings at `ring Λ a x = Λ⁻¹(Λ a + x)`. For a constant
population size `θ`, `Λ t = t / θ` and the clock rings at `a + θ * x`. -/

/-- The time at which a clock that starts at `a` rings, when it is driven by the mean-one
exponential variable `x` and time is measured by `Λ`: `Λ⁻¹(Λ a + x)`. -/
def ring (Λ : ℝ ≃o ℝ) (a x : ℝ) : ℝ := Λ.symm (Λ a + x)

theorem apply_ring (Λ : ℝ ≃o ℝ) (a x : ℝ) : Λ (ring Λ a x) = Λ a + x :=
  Λ.apply_symm_apply _

theorem lt_ring_iff {Λ : ℝ ≃o ℝ} {a x t : ℝ} : t < ring Λ a x ↔ Λ t < Λ a + x := by
  rw [← Λ.lt_iff_lt, apply_ring]

theorem le_ring_iff {Λ : ℝ ≃o ℝ} {a x t : ℝ} : t ≤ ring Λ a x ↔ Λ t ≤ Λ a + x := by
  rw [← Λ.le_iff_le, apply_ring]

theorem ring_lt_iff {Λ : ℝ ≃o ℝ} {a x t : ℝ} : ring Λ a x < t ↔ Λ a + x < Λ t := by
  rw [← Λ.lt_iff_lt, apply_ring]

theorem ring_le_iff {Λ : ℝ ≃o ℝ} {a x t : ℝ} : ring Λ a x ≤ t ↔ Λ a + x ≤ Λ t := by
  rw [← Λ.le_iff_le, apply_ring]

@[simp] theorem ring_zero (Λ : ℝ ≃o ℝ) (a : ℝ) : ring Λ a 0 = a := by
  rw [ring, add_zero, Λ.symm_apply_apply]

/-- A clock rings after it starts. -/
theorem lt_ring (Λ : ℝ ≃o ℝ) (a : ℝ) {x : ℝ} (hx : 0 < x) : a < ring Λ a x := by
  rw [lt_ring_iff]; linarith

theorem le_ring (Λ : ℝ ≃o ℝ) (a : ℝ) {x : ℝ} (hx : 0 ≤ x) : a ≤ ring Λ a x := by
  rw [le_ring_iff]; linarith

theorem ring_lt_ring_iff {Λ : ℝ ≃o ℝ} {a b x y : ℝ} :
    ring Λ a x < ring Λ b y ↔ Λ a + x < Λ b + y := by
  rw [← Λ.lt_iff_lt, apply_ring, apply_ring]

theorem ring_le_ring_iff {Λ : ℝ ≃o ℝ} {a b x y : ℝ} :
    ring Λ a x ≤ ring Λ b y ↔ Λ a + x ≤ Λ b + y := by
  rw [← Λ.le_iff_le, apply_ring, apply_ring]

theorem ring_eq_ring_iff {Λ : ℝ ≃o ℝ} {a b x y : ℝ} :
    ring Λ a x = ring Λ b y ↔ Λ a + x = Λ b + y :=
  Λ.symm.injective.eq_iff

/-- A clock that has not rung by `t` rings when the same clock restarted at `max a t` rings, with
the part of the exponential variable already used taken off. -/
theorem ring_eq_ring_max {Λ : ℝ ≃o ℝ} {a x t : ℝ} :
    ring Λ a x = ring Λ (max a t) (x - max (Λ t - Λ a) 0) := by
  rw [ring_eq_ring_iff, Λ.monotone.map_max]
  rcases le_total (Λ t) (Λ a) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem measurable_orderIso (Λ : ℝ ≃o ℝ) : Measurable Λ := Λ.continuous.measurable

/-- The ringing time is a measurable function of the start and the exponential variable. -/
theorem measurable_ring (Λ : ℝ ≃o ℝ) : Measurable fun p : ℝ × ℝ => ring Λ p.1 p.2 :=
  (measurable_orderIso Λ.symm).comp
    (((measurable_orderIso Λ).comp measurable_fst).add measurable_snd)

theorem Measurable.ring {X : Type*} [MeasurableSpace X] (Λ : ℝ ≃o ℝ) {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => ring Λ (f x) (g x) :=
  (measurable_ring Λ).comp (hf.prodMk hg)

/-- The time change of a constant population size `θ`: `Λ t = t / θ`. -/
noncomputable def constRate (θ : ℝ) (hθ : 0 < θ) : ℝ ≃o ℝ := (OrderIso.mulLeft₀ θ hθ).symm

theorem constRate_apply (θ : ℝ) (hθ : 0 < θ) (t : ℝ) : constRate θ hθ t = θ⁻¹ * t := rfl

theorem constRate_symm_apply (θ : ℝ) (hθ : 0 < θ) (t : ℝ) : (constRate θ hθ).symm t = θ * t :=
  rfl

/-- With a constant population size `θ` the clock rings at `a + θ * x`. -/
theorem ring_constRate (θ : ℝ) (hθ : 0 < θ) (a x : ℝ) : ring (constRate θ hθ) a x = a + θ * x := by
  rw [ring, constRate_symm_apply, constRate_apply]
  field_simp

/-- Memorylessness of a family of clocks under a time change: on the event that no clock has rung
by `t`, the family is distributed as clocks restarted at `max (a p) t`. -/
theorem lintegral_clocks_restart_ring {P : Type*} [Fintype P] (Λ : ℝ ≃o ℝ) (a : P → ℝ) (t : ℝ)
    {F : (P → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ E, {E | ∀ p, t < ring Λ (a p) (E p)}.indicator (fun E => F fun p => ring Λ (a p) (E p)) E
        ∂clocks P
      = ENNReal.ofReal (Real.exp (-(∑ p, max (Λ t - Λ (a p)) 0)))
        * ∫⁻ E, F (fun p => ring Λ (max (a p) t) (E p)) ∂clocks P := by
  have hF' : Measurable fun τ : P → ℝ => F fun p => Λ.symm (τ p) :=
    hF.comp (measurable_pi_iff.2 fun p => (measurable_orderIso Λ.symm).comp (measurable_pi_apply p))
  have h := lintegral_clocks_restart (P := P) one_pos (fun p => Λ (a p)) (Λ t) hF'
  simp only [one_mul, div_one] at h
  have hset : {E : P → ℝ | ∀ p, t < ring Λ (a p) (E p)} = {E : P → ℝ | ∀ p, Λ t < Λ (a p) + E p} := by
    ext E
    exact forall_congr' fun p => lt_ring_iff
  have hmax : ∀ (E : P → ℝ) (p : P), ring Λ (max (a p) t) (E p)
      = Λ.symm (max (Λ (a p)) (Λ t) + E p) := fun E p => by
    rw [ring, Λ.monotone.map_max]
  rw [hset]
  simp only [hmax]
  exact h

/-- The probability that no clock of the family has rung by time `t`, under a time change. -/
theorem clocks_survival_ring {P : Type*} [Fintype P] (Λ : ℝ ≃o ℝ) (a : P → ℝ) (t : ℝ) :
    clocks P {E | ∀ p, t < ring Λ (a p) (E p)}
      = ENNReal.ofReal (Real.exp (-(∑ p, max (Λ t - Λ (a p)) 0))) := by
  have h := clocks_survival (P := P) one_pos (fun p => Λ (a p)) (Λ t)
  simp only [one_mul, div_one] at h
  have hset : {E : P → ℝ | ∀ p, t < ring Λ (a p) (E p)} = {E : P → ℝ | ∀ p, Λ t < Λ (a p) + E p} := by
    ext E
    exact forall_congr' fun p => lt_ring_iff
  rw [hset]
  exact h

/-- Two different clocks ring at different times, almost surely, under a time change. -/
theorem clocks_tie_null_ring {P : Type*} [Fintype P] (Λ : ℝ ≃o ℝ) (a : P → ℝ) {p q : P}
    (hpq : p ≠ q) : clocks P {E | ring Λ (a p) (E p) = ring Λ (a q) (E q)} = 0 := by
  have h := clocks_tie_null (P := P) one_pos (fun p => Λ (a p)) hpq
  simp only [one_mul] at h
  have hset : {E : P → ℝ | ring Λ (a p) (E p) = ring Λ (a q) (E q)}
      = {E : P → ℝ | Λ (a p) + E p = Λ (a q) + E q} := by
    ext E
    exact ring_eq_ring_iff
  rw [hset]
  exact h

end PhyloLean
