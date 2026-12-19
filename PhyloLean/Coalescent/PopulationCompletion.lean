import PhyloLean.Coalescent.PopulationTimeChange

/-!
# The probability of completion with contemporaneous tips

`popNorm_eq` (`PopulationTimeChange.lean`) gives the probability that the coalescent with the size
`f` completes as `Z = P(T_MRCA < I∞)` under the standard coalescent with the tips at `I(s i)`.
When every tip is sampled at the present, the standard coalescent has the waiting times between
coalescences independent and exponential with the rates `C(n, 2), C(n - 1, 2), ..., C(2, 2)`,
and the heights are their partial sums (`treePrior_rankHeights_contemporaneous`, derived from the
density `contDens` on each ranked tree). So `Z = P(E₁ + ... + E_{n-1} < I∞)`
(`popNorm_eq_coalWaits`). With two tips `Z = 1 - e^{-I∞}` (`popNorm_two`); for the exponential
size `N₀ e^{-g u}` with `g < 0`, `I∞ = 1 / (|g| N₀)` and `Z = 1 - exp(-1 / (|g| N₀))`
(`popNorm_exponential_two`).

| Object | Meaning |
|---|---|
| `coalRate k j` | `C(k + 1 - j, 2)`, the rate of the coalescence of rank `j` among `k` from `k + 1` lineages |
| `coalWaits k` | independent exponential waiting times with the rates `coalRate k j` |
| `coalWaitsOf θ k` | the same with constant size `θ`: the rates `coalRate k j / θ` |
| `incrHeights k τ e` | the partial sums `τ + e 0, τ + e 0 + e 1, ...` |

| Theorem | Statement |
|---|---|
| `lintegral_contDensOf`, `lintegral_contDens` | `(∏_j C_j) ∫ contDens θ k τ x · g x dx = E[g(incrHeights k τ e)]` under `coalWaitsOf θ k` (`θ = 1`: `coalWaits k`) |
| `card_rankedTrees_eq_prod_coalRate` | the number of ranked trees is `∏_j C(n - j, 2)` |
| `treePrior_rankHeights_contemporaneous` | **with contemporaneous tips the heights in order of rank of the standard coalescent are `incrHeights` of `coalWaits`** |
| `popNorm_eq_coalWaits` | **contemporaneous tips at the present: `Z = P(∑_j E_j < I∞)`** |
| `intensityLim_eq_of_tendsto`, `intensityLim_exponential_of_neg` | `I∞` as a limit; `I∞ = 1 / (|g| N₀)` for `N₀ e^{-g u}`, `g < 0` |
| `popNorm_two` | two tips at the present: `Z = 1 - e^{-I∞}` |
| `popNorm_exponential_two` | **exponential size, `g < 0`, two tips: `Z = 1 - exp(-1 / (|g| N₀))`** |
-/

open MeasureTheory ProbabilityTheory Finset Set Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

instance (r : ℝ) : SigmaFinite (expMeasure r) :=
  SigmaFinite.withDensity_ofReal _

/-! ### Heights from independent exponential increments -/

/-- The rate of the coalescence of rank `j` among `k` coalescences from `k + 1` lineages:
`C(k + 1 - j, 2)`, the number of pairs of the `k + 1 - j` lineages then present. -/
def coalRate (k : ℕ) (j : Fin k) : ℝ := ((k + 1 - (j : ℕ)).choose 2 : ℕ)

theorem coalRate_pos (k : ℕ) (j : Fin k) : 0 < coalRate k j := by
  unfold coalRate
  exact_mod_cast Nat.choose_pos (by omega)

theorem coalRate_succ_zero (k : ℕ) : coalRate (k + 1) 0 = (((k + 1 + 1).choose 2 : ℕ) : ℝ) := by
  simp [coalRate]

theorem coalRate_succ_succ (k : ℕ) (j : Fin k) : coalRate (k + 1) j.succ = coalRate k j := by
  simp only [coalRate, Fin.val_succ]
  have : k + 1 + 1 - ((j : ℕ) + 1) = k + 1 - (j : ℕ) := by omega
  rw [this]

instance (k : ℕ) (j : Fin k) : IsProbabilityMeasure (expMeasure (coalRate k j)) :=
  isProbabilityMeasure_expMeasure (coalRate_pos k j)

/-- The law of the waiting times of the coalescent with `k + 1` contemporaneous lineages and
pairs merging at rate `1`: independent exponential variables with the rates `C(k + 1 - j, 2)`. -/
noncomputable def coalWaits (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun j => expMeasure (coalRate k j)

instance (k : ℕ) : IsProbabilityMeasure (coalWaits k) := by
  unfold coalWaits; infer_instance

/-- The law of the waiting times of the coalescent with `k + 1` contemporaneous lineages and
constant size `θ`: independent exponential variables with the rates `C(k + 1 - j, 2) / θ`. -/
noncomputable def coalWaitsOf (θ : ℝ) (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun j => expMeasure (coalRate k j / θ)

theorem isProbabilityMeasure_coalWaitsOf {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    IsProbabilityMeasure (coalWaitsOf θ k) := by
  have : ∀ j, IsProbabilityMeasure (expMeasure (coalRate k j / θ)) := fun j =>
    isProbabilityMeasure_expMeasure (div_pos (coalRate_pos k j) hθ)
  unfold coalWaitsOf; infer_instance

theorem coalWaitsOf_one (k : ℕ) : coalWaitsOf 1 k = coalWaits k := by
  simp [coalWaitsOf, coalWaits]

/-- The heights reached from `τ` by the increments `e`: `τ + e 0`, `τ + e 0 + e 1`, ... -/
def incrHeights : (k : ℕ) → ℝ → (Fin k → ℝ) → Fin k → ℝ
  | 0, _, _ => Fin.elim0
  | k + 1, τ, e => Fin.cons (τ + e 0) (incrHeights k (τ + e 0) fun i => e i.succ)

theorem measurable_incrHeights : ∀ k : ℕ,
    Measurable fun p : ℝ × (Fin k → ℝ) => incrHeights k p.1 p.2
  | 0 => measurable_pi_iff.2 fun i => i.elim0
  | k + 1 => by
    have h0 : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) => p.1 + p.2 0 :=
      measurable_fst.add ((measurable_pi_apply 0).comp measurable_snd)
    have ht : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) => fun i : Fin k => p.2 i.succ :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd
    have hr := (measurable_incrHeights k).comp (h0.prodMk ht)
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [incrHeights] using h0
    · simp only [incrHeights, Fin.cons_succ]
      exact (measurable_pi_apply j).comp hr

/-- With nonnegative increments, every height is below `c` exactly when the last one is. -/
theorem forall_incrHeights_lt_iff {c : ℝ≥0∞} : ∀ (k : ℕ) (τ : ℝ) (e : Fin k → ℝ),
    (∀ j, 0 ≤ e j) → ENNReal.ofReal τ < c →
    ((∀ j, ENNReal.ofReal (incrHeights k τ e j) < c) ↔ ENNReal.ofReal (τ + ∑ j, e j) < c)
  | 0, τ, e, _, hτ => by simpa using hτ
  | k + 1, τ, e, he, hτ => by
    rw [Fin.forall_fin_succ, Fin.sum_univ_succ, ← add_assoc]
    simp only [incrHeights, Fin.cons_zero, Fin.cons_succ]
    by_cases h : ENNReal.ofReal (τ + e 0) < c
    · rw [forall_incrHeights_lt_iff k _ _ (fun j => he j.succ) h]
      exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
    · refine iff_of_false (fun h' => h h'.1) fun h' => h (lt_of_le_of_lt ?_ h')
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ => he j.succ))

theorem measurable_pi_fin_cons (k : ℕ) :
    Measurable fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

theorem measurable_contDens_param (θ : ℝ) : ∀ k : ℕ,
    Measurable fun p : ℝ × (Fin k → ℝ) => contDens θ k p.1 p.2
  | 0 => measurable_const
  | k + 1 => by
    have ht : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) => ((p.2 0, fun i : Fin k => p.2 i.succ) :
        ℝ × (Fin k → ℝ)) :=
      ((measurable_pi_apply 0).comp measurable_snd).prodMk
        (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd)
    simp only [contDens]
    refine Measurable.mul (Measurable.ite (measurableSet_lt measurable_fst
      ((measurable_pi_apply 0).comp measurable_snd)) ?_ measurable_const)
      ((measurable_contDens_param θ k).comp ht)
    exact ENNReal.measurable_ofReal.comp (by fun_prop)

/-- Integrating over the heights, the first apart from the others. -/
theorem lintegral_pi_fin_cons {j : ℕ} {F : ℝ × (Fin j → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : Fin (j + 1) → ℝ, F (x 0, fun i => x i.succ) = ∫⁻ σ, ∫⁻ x', F (σ, x') := by
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => (volume : Measure ℝ)) 0
  have hrw : ∀ x : Fin (j + 1) → ℝ, F (x 0, fun i => x i.succ)
      = F (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0 x) := fun x => rfl
  simp_rw [hrw]
  rw [volume_pi, mp.lintegral_comp hF, lintegral_prod _ hF.aemeasurable]
  rfl

/-- **The density of the heights with contemporaneous lineages is that of partial sums of
independent exponential waiting times**: `contDens θ k τ`, times the product of the numbers of
pairs `C(k + 1 - j, 2)`, integrates `g` as the law of `τ + e 0, τ + e 0 + e 1, ...` under
`coalWaitsOf θ k`. -/
theorem lintegral_contDensOf {θ : ℝ} (hθ : 0 < θ) : ∀ (k : ℕ) (τ : ℝ)
    {g : (Fin k → ℝ) → ℝ≥0∞}, Measurable g →
    (∏ j, ENNReal.ofReal (coalRate k j)) * ∫⁻ x, contDens θ k τ x * g x
      = ∫⁻ e, g (incrHeights k τ e) ∂coalWaitsOf θ k
  | 0, τ, g, hg => by
    have hc : ∀ x : Fin 0 → ℝ, g x = g Fin.elim0 := fun x => congrArg g (Subsingleton.elim _ _)
    have := isProbabilityMeasure_coalWaitsOf hθ 0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, contDens, hc]
    rw [lintegral_const, lintegral_const, volume_pi, Measure.pi_of_empty]
    simp only [measure_univ]
  | k + 1, τ, g, hg => by
    have hC0 : 0 < coalRate (k + 1) 0 := coalRate_pos _ _
    have hθC : 0 < coalRate (k + 1) 0 / θ := div_pos hC0 hθ
    have := isProbabilityMeasure_coalWaitsOf hθ k
    have := isProbabilityMeasure_coalWaitsOf hθ (k + 1)
    have : IsProbabilityMeasure (expMeasure (coalRate (k + 1) 0 / θ)) :=
      isProbabilityMeasure_expMeasure hθC
    have hcons := measurable_pi_fin_cons k
    -- the right side: the first waiting time apart from the others
    obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ≥0∞,
        K = fun σ => ∫⁻ e', g (Fin.cons σ (incrHeights k σ e')) ∂coalWaitsOf θ k := ⟨_, rfl⟩
    have hKm : Measurable K := by
      have : Measurable fun p : ℝ × (Fin k → ℝ) => g (Fin.cons p.1 (incrHeights k p.1 p.2)) :=
        hg.comp (hcons.comp (measurable_fst.prodMk (measurable_incrHeights k)))
      rw [hK]
      exact this.lintegral_prod_right'
    have hR : ∫⁻ e, g (incrHeights (k + 1) τ e) ∂coalWaitsOf θ (k + 1)
        = ∫⁻ σ, exponentialPDF (coalRate (k + 1) 0 / θ) (σ - τ) * K σ := by
      have mp := measurePreserving_piFinSuccAbove
        (fun j : Fin (k + 1) => expMeasure (coalRate (k + 1) j / θ)) 0
      have e1 : (Measure.pi fun j : Fin k => expMeasure (coalRate (k + 1)
          ((0 : Fin (k + 1)).succAbove j) / θ)) = coalWaitsOf θ k := by
        unfold coalWaitsOf
        refine congrArg Measure.pi (funext fun j => ?_)
        rw [Fin.succAbove_zero, coalRate_succ_succ]
      rw [e1] at mp
      obtain ⟨H, hHdef⟩ : ∃ H : ℝ × (Fin k → ℝ) → ℝ≥0∞,
          H = fun p => g (Fin.cons (τ + p.1) (incrHeights k (τ + p.1) p.2)) := ⟨_, rfl⟩
      have hH : Measurable H := by
        rw [hHdef]
        exact hg.comp (hcons.comp ((measurable_const.add measurable_fst).prodMk
          ((measurable_incrHeights k).comp ((measurable_const.add measurable_fst).prodMk
            measurable_snd))))
      have hrw : ∀ e : Fin (k + 1) → ℝ, g (incrHeights (k + 1) τ e)
          = H (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 e) := fun e => by
        rw [hHdef]; rfl
      simp_rw [hrw]
      unfold coalWaitsOf
      rw [mp.lintegral_comp hH, lintegral_prod _ hH.aemeasurable]
      have hin : ∀ y, ∫⁻ e', H (y, e') ∂coalWaitsOf θ k = K (τ + y) := fun y => by
        rw [hHdef, hK]
      simp_rw [hin]
      have hpdf : Measurable (exponentialPDF (coalRate (k + 1) 0 / θ)) := by
        exact ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal _)
      show ∫⁻ y, K (τ + y) ∂(volume.withDensity (exponentialPDF (coalRate (k + 1) 0 / θ))) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ hpdf (g := fun y => K (τ + y))
        (hKm.comp (measurable_const_add τ))]
      rw [← lintegral_add_right_eq_self
        (fun σ => exponentialPDF (coalRate (k + 1) 0 / θ) (σ - τ) * K σ) τ]
      refine lintegral_congr fun y => ?_
      simp only [Pi.mul_apply, add_sub_cancel_right, add_comm τ y]
    -- the left side: the first height apart from the others
    obtain ⟨D, hDdef⟩ : ∃ D : ℝ → ℝ≥0∞, D = fun σ => if τ < σ then
        ENNReal.ofReal (θ⁻¹ * Real.exp (-((((k + 1 + 1).choose 2 : ℕ) : ℝ) * (σ - τ)) / θ))
      else 0 := ⟨_, rfl⟩
    have hDm : Measurable D := by
      rw [hDdef]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const
    have hDt : ∀ σ, D σ ≠ ∞ := fun σ => by rw [hDdef]; dsimp only; split_ifs <;> simp
    obtain ⟨F, hFdef⟩ : ∃ F : ℝ × (Fin k → ℝ) → ℝ≥0∞,
        F = fun p => D p.1 * (contDens θ k p.1 p.2 * g (Fin.cons p.1 p.2)) := ⟨_, rfl⟩
    have hF : Measurable F := by
      rw [hFdef]
      exact (hDm.comp measurable_fst).mul ((measurable_contDens_param θ k).mul (hg.comp hcons))
    have hL : ∫⁻ x, contDens θ (k + 1) τ x * g x
        = ∫⁻ σ, D σ * ∫⁻ x', contDens θ k σ x' * g (Fin.cons σ x') := by
      have hrw : ∀ x : Fin (k + 1) → ℝ, contDens θ (k + 1) τ x * g x
          = F (x 0, fun i => x i.succ) := by
        intro x
        rw [hFdef, hDdef]
        simp only [contDens]
        rw [mul_assoc]
        congr 3
        exact (Fin.cons_self_tail x).symm
      simp_rw [hrw]
      rw [lintegral_pi_fin_cons hF]
      refine lintegral_congr fun σ => ?_
      rw [hFdef]
      exact lintegral_const_mul' _ _ (hDt σ)
    rw [hR, hL, Fin.prod_univ_succ]
    simp only [coalRate_succ_succ]
    rw [mul_assoc, ← lintegral_const_mul' _ _
      (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton τ)] with σ hσ
    have hστ : σ ≠ τ := hσ
    rw [mul_left_comm _ (D σ), lintegral_contDensOf hθ k σ (g := fun x' => g (Fin.cons σ x'))
      (hg.comp (hcons.comp (measurable_const.prodMk measurable_id))), hK, ← mul_assoc]
    congr 1
    rcases lt_or_gt_of_ne hστ with h | h
    · rw [hDdef]
      simp only [if_neg (not_lt.2 h.le), mul_zero]
      exact (exponentialPDF_of_neg (by linarith)).symm
    · rw [hDdef]
      simp only [if_pos h]
      rw [exponentialPDF_of_nonneg (by linarith), ← ENNReal.ofReal_mul hC0.le,
        coalRate_succ_zero]
      congr 1
      rw [show -((((k + 1 + 1).choose 2 : ℕ) : ℝ) / θ * (σ - τ))
          = -((((k + 1 + 1).choose 2 : ℕ) : ℝ) * (σ - τ)) / θ by ring]
      ring

/-- `lintegral_contDensOf` at `θ = 1`. -/
theorem lintegral_contDens (k : ℕ) (τ : ℝ) {g : (Fin k → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∏ j, ENNReal.ofReal (coalRate k j)) * ∫⁻ x, contDens 1 k τ x * g x
      = ∫⁻ e, g (incrHeights k τ e) ∂coalWaits k := by
  rw [← coalWaitsOf_one]
  exact lintegral_contDensOf one_pos k τ hg

theorem measurable_incrHeights_apply (k : ℕ) (τ : ℝ) : Measurable (incrHeights k τ) :=
  (measurable_incrHeights k).comp (measurable_const.prodMk measurable_id)

theorem expMeasure_Iio_zero (r : ℝ) : expMeasure r (Iio 0) = 0 := by
  show volume.withDensity (exponentialPDF r) (Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio,
    setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0) fun x hx => exponentialPDF_of_neg hx,
    lintegral_zero]

/-- The waiting times are nonnegative. -/
theorem ae_coalWaits_nonneg (k : ℕ) : ∀ᵐ e ∂coalWaits k, ∀ j, 0 ≤ e j := by
  rw [ae_all_iff]
  intro j
  rw [ae_iff]
  have e : {e : Fin k → ℝ | ¬ 0 ≤ e j} = Function.eval j ⁻¹' Iio 0 := by
    ext e; simp
  rw [e]
  exact Measure.pi_eval_preimage_null _ (expMeasure_Iio_zero _)

/-- The density `contDens 1 k τ`, times the product of the rates, gives a set `B` of heights the
probability that the partial sums of the waiting times are in `B`. -/
theorem prod_coalRate_mul_setLIntegral_contDensOf {θ : ℝ} (hθ : 0 < θ) (k : ℕ) (τ : ℝ)
    {B : Set (Fin k → ℝ)} (hB : MeasurableSet B) :
    (∏ j, ENNReal.ofReal (coalRate k j)) * ∫⁻ x in B, contDens θ k τ x
      = coalWaitsOf θ k (incrHeights k τ ⁻¹' B) := by
  have h := lintegral_contDensOf hθ k τ (measurable_one.indicator hB)
  rw [← lintegral_indicator_one ((measurable_incrHeights_apply k τ) hB)]
  convert h using 2
  · rw [← lintegral_indicator hB]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ B <;> simp [hx]
  · funext e
    by_cases he : incrHeights k τ e ∈ B <;> simp [he]

theorem prod_coalRate_mul_setLIntegral_contDens (k : ℕ) (τ : ℝ) {B : Set (Fin k → ℝ)}
    (hB : MeasurableSet B) :
    (∏ j, ENNReal.ofReal (coalRate k j)) * ∫⁻ x in B, contDens 1 k τ x
      = coalWaits k (incrHeights k τ ⁻¹' B) := by
  rw [← coalWaitsOf_one]
  exact prod_coalRate_mul_setLIntegral_contDensOf one_pos k τ hB

/-! ### Contemporaneous tips -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under the standard coalescent with contemporaneous tips, the probability that the heights in
order of rank are in `B` is the number of ranked trees times the integral of `contDens` over `B`. -/
theorem treePrior_rankHeights_mem_contemporaneous [Nonempty ι] (s : ι → ℝ) (t₀ s₀ : ℝ)
    (hs : ∀ i, s i = s₀) {B : Set (Fin (Fintype.card ι - 1) → ℝ)} (hB : MeasurableSet B) :
    treePrior stdRate s t₀ {t | rankHeights t.toGen (Fintype.card ι - 1) ∈ B}
      = (Fintype.card (RankedTrees ι) : ℝ≥0∞) *
          ∫⁻ x in B, contDens 1 (Fintype.card ι - 1) (max t₀ s₀) x := by
  set S : RankedTrees ι → Set (TimeTree ι) := fun r =>
    {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r.1 ∧
      rankHeights t.toGen (Fintype.card ι - 1) ∈ B}
  have hSm : ∀ r, MeasurableSet (S r) := by
    intro r
    have e : S r = {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r.1}
        ∩ TimeTree.toGen ⁻¹' ((fun G : Gen ι => rankHeights G (Fintype.card ι - 1)) ⁻¹' B) := by
      ext t
      exact ⟨fun ⟨hd, h1, h2, h3⟩ => ⟨⟨hd, h1, h2⟩, h3⟩, fun ⟨⟨hd, h1, h2⟩, h3⟩ =>
        ⟨hd, h1, h2, h3⟩⟩
    rw [e]
    exact (measurableSet_setOf_toRanked_eq r.1).inter
      (TimeTree.measurable_toGen ((measurable_rankHeights _) hB))
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro r r' hne
    exact Set.disjoint_left.2 fun t ⟨hd, _, h2, _⟩ ⟨hd', _, h2', _⟩ =>
      hne (Subtype.ext (h2.symm.trans h2'))
  have hae : {t : TimeTree ι | rankHeights t.toGen (Fintype.card ι - 1) ∈ B}
      =ᵐ[treePrior stdRate s t₀] ⋃ r, S r := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_treePrior (Λ := stdRate) s t₀] with t ht
    simp only [mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨t.toRanked ht.2, by rw [TimeTree.tips_toRanked, ht.1]⟩, ht.2, ht.1, rfl, h⟩
    · rintro ⟨r, hd, -, -, h⟩
      exact h
  rw [measure_congr hae, measure_iUnion hdisj hSm, tsum_fintype]
  have hr : ∀ r : RankedTrees ι, treePrior stdRate s t₀ (S r)
      = ∫⁻ x in B, contDens 1 (Fintype.card ι - 1) (max t₀ s₀) x := fun r =>
    treePrior_ranked_rankHeights_contemporaneous one_pos (isConstRate_constRate 1 one_pos)
      s t₀ s₀ hs r.1 r.2 hB
  rw [Finset.sum_congr rfl fun r _ => hr r, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- **The number of ranked trees is the product of the numbers of pairs**: `∏_j C(n - j, 2)`, read
off the standard coalescent with every tip at `0`, whose heights have total mass `1`. -/
theorem card_rankedTrees_eq_prod_coalRate [Nonempty ι] :
    (Fintype.card (RankedTrees ι) : ℝ≥0∞)
      = ∏ j, ENNReal.ofReal (coalRate (Fintype.card ι - 1) j) := by
  have h1 := treePrior_rankHeights_mem_contemporaneous (fun _ : ι => (0 : ℝ)) 0 0 (fun _ => rfl)
    MeasurableSet.univ
  have h2 := prod_coalRate_mul_setLIntegral_contDens (Fintype.card ι - 1) (max 0 0)
    MeasurableSet.univ
  rw [show {t : TimeTree ι | rankHeights t.toGen (Fintype.card ι - 1) ∈ (Set.univ : Set _)}
    = Set.univ from eq_univ_of_forall fun _ => mem_univ _, measure_univ] at h1
  rw [preimage_univ, measure_univ] at h2
  set I := ∫⁻ x in (Set.univ : Set (Fin (Fintype.card ι - 1) → ℝ)),
    contDens 1 (Fintype.card ι - 1) (max 0 0) x
  have hI0 : I ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact one_ne_zero h1
  have hP0 : (∏ j, ENNReal.ofReal (coalRate (Fintype.card ι - 1) j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => (ENNReal.ofReal_pos.2 (coalRate_pos _ j)).ne'
  have hItop : I ≠ ∞ := fun h => by
    rw [h, ENNReal.mul_top hP0] at h2; exact ENNReal.top_ne_one h2
  exact (ENNReal.mul_left_inj hI0 hItop).1 (h1.symm.trans h2.symm)

/-- **The heights of the standard coalescent with contemporaneous tips are partial sums of
independent exponential waiting times.** With every tip sampled at `s₀`, the heights in order of
rank are `τ + e 0, τ + e 0 + e 1, ...`, `τ = max t₀ s₀`, with `e` independent exponential
variables of rates `C(n - j, 2)`, `n` the number of tips. -/
theorem treePrior_rankHeights_contemporaneous [Nonempty ι] (s : ι → ℝ) (t₀ s₀ : ℝ)
    (hs : ∀ i, s i = s₀) {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    treePrior stdRate s t₀ {t | rankHeights t.toGen (Fintype.card ι - 1) ∈ A}
      = coalWaits (Fintype.card ι - 1)
          (incrHeights (Fintype.card ι - 1) (max t₀ s₀) ⁻¹' A) := by
  rw [treePrior_rankHeights_mem_contemporaneous s t₀ s₀ hs hA, card_rankedTrees_eq_prod_coalRate,
    prod_coalRate_mul_setLIntegral_contDens _ _ hA]

/-! ### The probability of completion with contemporaneous tips -/

theorem SizeFun.intensityLim_pos (f : SizeFun) : 0 < f.intensityLim := by
  have h : 0 < f.intensity 1 := f.intensity_zero ▸ f.strictMono_intensity one_pos
  exact (ENNReal.ofReal_pos.2 h).trans_le (le_iSup (fun t => ENNReal.ofReal (f.intensity t)) 1)

/-- The limit of the intensity is its limit as a real number, when it converges. -/
theorem SizeFun.intensityLim_eq_of_tendsto (f : SizeFun) {L : ℝ}
    (h : Tendsto f.intensity atTop (𝓝 L)) : f.intensityLim = ENNReal.ofReal L :=
  tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hab =>
    ENNReal.ofReal_le_ofReal (f.strictMono_intensity.monotone hab)) (ENNReal.tendsto_ofReal h)

/-- **The probability of completion with contemporaneous tips**: with every tip sampled at the
present, `Z = P(E₁ + ... + E_{n-1} < I∞)`, the `E_j` independent exponential waiting times with
the rates `C(n - j, 2)` of the standard coalescent (`coalWaits`). -/
theorem popNorm_eq_coalWaits [Nonempty ι] (f : SizeFun) (s : ι → ℝ) (hs : ∀ i, s i = 0) :
    popNorm f s 0
      = coalWaits (Fintype.card ι - 1) {e | ENNReal.ofReal (∑ j, e j) < f.intensityLim} := by
  rw [popNorm_eq]
  have hs' : ∀ i, (f.intensity ∘ s) i = 0 := fun i => by
    rw [Function.comp_apply, hs i, f.intensity_zero]
  have hA : MeasurableSet {x : Fin (Fintype.card ι - 1) → ℝ |
      ∀ j, ENNReal.ofReal (x j) < f.intensityLim} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt
      (ENNReal.measurable_ofReal.comp (measurable_pi_apply j)) measurable_const
  have h := treePrior_rankHeights_contemporaneous (f.intensity ∘ s) 0 0 hs' hA
  rw [max_self] at h
  refine h.trans (measure_congr (Filter.eventuallyEq_set.2 ?_))
  filter_upwards [ae_coalWaits_nonneg (Fintype.card ι - 1)] with e he
  have := forall_incrHeights_lt_iff (c := f.intensityLim) (Fintype.card ι - 1) 0 e he
    (by rw [ENNReal.ofReal_zero]; exact f.intensityLim_pos)
  rw [zero_add] at this
  exact this

/-- One waiting time, of rate `1`: the probability that it is below `L > 0` is `1 - e^{-L}`. -/
theorem coalWaits_one {L : ℝ} (hL : 0 < L) :
    coalWaits 1 {e | ENNReal.ofReal (∑ j, e j) < ENNReal.ofReal L}
      = ENNReal.ofReal (1 - Real.exp (-L)) := by
  have hset : {e : Fin 1 → ℝ | ENNReal.ofReal (∑ j, e j) < ENNReal.ofReal L}
      = Set.pi Set.univ fun _ => Iio L := by
    ext e
    simp only [mem_setOf_eq, Fin.sum_univ_one, Set.mem_pi, Set.mem_univ, Set.mem_Iio, forall_const,
      ENNReal.ofReal_lt_ofReal_iff hL]
    exact ⟨fun h i => by rwa [Subsingleton.elim i 0], fun h => h 0⟩
  have hr : coalRate 1 0 = 1 := by simp [coalRate]
  rw [hset, coalWaits, Measure.pi_pi, Fin.prod_univ_one, hr]
  have hc : Iio L = (Ici L)ᶜ := by ext; simp
  rw [hc, measure_compl measurableSet_Ici (measure_ne_top _ _), measure_univ,
    ← measure_congr (Ioi_ae_eq_Ici (μ := expMeasure 1))]
  have h := expMeasure_survival one_pos 0 L
  simp only [zero_add, one_mul, sub_zero, max_eq_left hL.le, div_one] at h
  rw [show Ioi L = {x : ℝ | L < x} from rfl, h, ENNReal.ofReal_sub _ (Real.exp_pos _).le,
    ENNReal.ofReal_one]

/-- **Two tips sampled at the present**: `Z = 1 - e^{-I∞}`. -/
theorem popNorm_two [Nonempty ι] (f : SizeFun) (s : ι → ℝ) (hs : ∀ i, s i = 0)
    (hn : Fintype.card ι = 2) {L : ℝ} (hL : f.intensityLim = ENNReal.ofReal L) :
    popNorm f s 0 = ENNReal.ofReal (1 - Real.exp (-L)) := by
  have hL0 : 0 < L := by
    have := f.intensityLim_pos
    rw [hL] at this
    exact ENNReal.ofReal_pos.1 this
  rw [popNorm_eq_coalWaits f s hs, hL]
  have hk : Fintype.card ι - 1 = 1 := by omega
  rw [hk]
  exact coalWaits_one hL0

/-- The limit of the intensity of the exponential size `N₀ e^{-g u}` with `g < 0` is
`1 / (|g| N₀)`. -/
theorem intensityLim_exponential_of_neg {N₀ g : ℝ} (hN₀ : 0 < N₀) (hg : g < 0) :
    (SizeFun.exponential N₀ g hN₀).intensityLim = ENNReal.ofReal (-g * N₀)⁻¹ := by
  refine SizeFun.intensityLim_eq_of_tendsto _ ?_
  refine (tendsto_intensity_exponential_of_neg hN₀ hg).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [SizeFun.intensity_eq _ ht]
  rfl

/-- **The exponential size with a negative growth rate, two tips at the present**: the
probability of completion is `Z = 1 - exp(-1 / (|g| N₀))`. -/
theorem popNorm_exponential_two [Nonempty ι] {N₀ g : ℝ} (hN₀ : 0 < N₀) (hg : g < 0)
    (s : ι → ℝ) (hs : ∀ i, s i = 0) (hn : Fintype.card ι = 2) :
    popNorm (SizeFun.exponential N₀ g hN₀) s 0
      = ENNReal.ofReal (1 - Real.exp (-(-g * N₀)⁻¹)) :=
  popNorm_two _ s hs hn (intensityLim_exponential_of_neg hN₀ hg)

end PhyloLean
