import PhyloLean.BirthDeath.Forward.Linear

/-!
# Exactly one sampled descendant

The probability `q_A h` that the process started from one lineage at height `h` leaves exactly one
sampled tip, at a height in `A`, satisfies by the first step

  `q h = ρ 1_A(0) e^{-r h} + ∫₀ʰ e^{-r (h - y)} (2 λ p₀(y) q(y) + ψ 1_A(y)) dy`:

a birth leaves one sampled tip when one daughter leaves one and the other none. Its solution is

  `q_A h = g h · (4 ρ 1_A(0) + ∫₀ʰ 1_A(s) ψ / g(s) ds)`,

with `g` the solution of its equation (`EdgeSolution`), `1/B²` of `SamplingFunctions` when `c₁ > 0`.
So the tip of a lineage with one sampled descendant is at the present with weight `4 ρ g h`, and
sampled at `s ∈ (0, h)` with density `ψ g h / g s`: these are the edge and tip factors of the
birth-death-sampling density, `g top / g bot` for an edge and `ψ` or `4 ρ` for a tip.

| Object | Meaning |
|---|---|
| `Planar.oneIn A` | the outcomes with one tip, at a height in `A` |
| `bdsOne hp A h` | the probability that a lineage at height `h` leaves one sampled tip, in `A` |
| `edgeOne ψ ρ g A h` | `g h · (4 ρ 1_A(0) + ∫₀ʰ 1_A(s) ψ / g s ds)` |
| `bdsOneG A h` | the same with Stadler's `g` |

| Theorem | Statement |
|---|---|
| `bdsOne_eq` | the integral equation of the first step |
| `EdgeSolution.bdsOne_eq` | **the probability of one sampled tip in `A` is `edgeOne`**, by `EdgeSolution.eq_edgeLin` |
| `bdsOne_eq_bdsOneG` | the same with Stadler's closed form |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace Planar

/-- The outcomes with one tip, at a height in `A`. -/
def oneIn (A : Set ℝ) : Set Planar := {a | a.count = 1 ∧ a.2.1 0 ∈ A}

theorem measurableSet_oneIn {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet (oneIn A) :=
  (measurable_fst (Set.to_countable {k : ℕ | k = 1}).measurableSet).inter
    (((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)) hA)

theorem join_preimage_oneIn (y : ℝ) (A : Set ℝ) :
    (fun z : Planar × Planar => join y z.1 z.2) ⁻¹' oneIn A
      = noSample ×ˢ oneIn A ∪ oneIn A ×ˢ noSample := by
  ext ⟨a, b⟩
  simp only [mem_preimage, mem_union, mem_prod, oneIn, noSample, mem_ofPred_eq]
  unfold join
  by_cases ha : a.1 = 0
  · simp [ha]
  · by_cases hb : b.1 = 0
    · simp [ha, hb]
    · simp only [ha, hb, ite_false, false_and, and_false, or_false, iff_false, not_and]
      intro h
      change a.1 + b.1 = 1 at h
      omega

theorem disjoint_oneIn (A : Set ℝ) :
    Disjoint (noSample ×ˢ oneIn A) (oneIn A ×ˢ noSample) := by
  rw [Set.disjoint_left]
  rintro ⟨a, b⟩ ⟨ha, -⟩ ⟨ha', -⟩
  simp only [noSample, oneIn, mem_ofPred_eq] at ha ha'
  omega

theorem empty_notMem_oneIn (A : Set ℝ) : empty ∉ oneIn A := by simp [oneIn, empty]

theorem tip_mem_oneIn {A : Set ℝ} {y : ℝ} : tip y ∈ oneIn A ↔ y ∈ A := by simp [oneIn, tip]

end Planar

variable {lam mu psi rho : ℝ} (hp : BdsParams lam mu psi rho)

/-- The probability that a lineage at height `h` leaves one sampled tip, at a height in `A`, in
`ℝ≥0∞`. -/
noncomputable def bdsOneE (A : Set ℝ) (h : ℝ) : ℝ≥0∞ := bdsLaw hp h (Planar.oneIn A)

/-- The first step for one sampled tip. -/
theorem bdsOneE_eq {A : Set ℝ} (hA : MeasurableSet A) (h : ℝ) :
    bdsOneE hp A h = ∫⁻ u, (if u < h then
        ENNReal.ofReal (lam / bdsRate lam mu psi) * (2 * (bdsExtE hp (h - u) * bdsOneE hp A (h - u)))
          + ENNReal.ofReal (psi / bdsRate lam mu psi) * A.indicator 1 (h - u)
      else ENNReal.ofReal rho * A.indicator 1 0) ∂expMeasure (bdsRate lam mu psi) := by
  unfold bdsOneE
  conv_lhs => rw [← bdsStep_bdsLaw hp]
  rw [bdsStep_apply _ h (Planar.measurableSet_oneIn hA)]
  refine lintegral_congr fun u => ?_
  split_ifs
  · rw [bdsEvent_apply, bdsBirth_apply _ _ (Planar.measurableSet_oneIn hA),
      Planar.join_preimage_oneIn, measure_union (Planar.disjoint_oneIn A)
        ((Planar.measurableSet_oneIn hA).prod Planar.measurableSet_noSample),
      Measure.prod_prod, Measure.prod_prod,
      Measure.dirac_apply' _ (Planar.measurableSet_oneIn hA),
      indicator_of_notMem (Planar.empty_notMem_oneIn A),
      Measure.dirac_apply' _ (Planar.measurableSet_oneIn hA)]
    unfold bdsExtE
    by_cases hy : h - u ∈ A
    · rw [indicator_of_mem (Planar.tip_mem_oneIn.2 hy), indicator_of_mem hy, Pi.one_apply,
        Pi.one_apply]; ring
    · rw [indicator_of_notMem (mt Planar.tip_mem_oneIn.1 hy), indicator_of_notMem hy]; ring
  · simp only [bdsPresent, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (Planar.measurableSet_oneIn hA),
      indicator_of_notMem (Planar.empty_notMem_oneIn A), mul_zero, add_zero]
    by_cases h0 : (0 : ℝ) ∈ A
    · rw [indicator_of_mem (Planar.tip_mem_oneIn.2 h0), indicator_of_mem h0]; rfl
    · rw [indicator_of_notMem (mt Planar.tip_mem_oneIn.1 h0), indicator_of_notMem h0]

/-- **The probability that a lineage at height `h` leaves one sampled tip, at a height in
`A`.** -/
noncomputable def bdsOne (A : Set ℝ) (h : ℝ) : ℝ := (bdsOneE hp A h).toReal

theorem bdsOneE_le_one (A : Set ℝ) (h : ℝ) : bdsOneE hp A h ≤ 1 := prob_le_one

theorem ofReal_bdsOne (A : Set ℝ) (h : ℝ) : ENNReal.ofReal (bdsOne hp A h) = bdsOneE hp A h :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsOneE_le_one hp A h))

theorem bdsOne_nonneg (A : Set ℝ) (h : ℝ) : 0 ≤ bdsOne hp A h := ENNReal.toReal_nonneg

theorem bdsOne_le_one (A : Set ℝ) (h : ℝ) : bdsOne hp A h ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact bdsOneE_le_one hp A h)

theorem measurable_bdsOne {A : Set ℝ} (hA : MeasurableSet A) : Measurable (bdsOne hp A) :=
  ((bdsLaw hp).measurable_coe (Planar.measurableSet_oneIn hA)).ennreal_toReal

omit hp in
theorem ofReal_indicator_one (A : Set ℝ) (y : ℝ) :
    ENNReal.ofReal (A.indicator 1 y) = A.indicator 1 y := by
  by_cases hy : y ∈ A <;> simp [hy]

/-- The integrand of the equation: `2 λ/r p q + ψ/r 1_A`. -/
noncomputable def oneRhs (lam mu psi : ℝ) (A : Set ℝ) (p q : ℝ) (y : ℝ) : ℝ :=
  lam / bdsRate lam mu psi * (2 * p * q) + psi / bdsRate lam mu psi * A.indicator 1 y

omit hp in
theorem indicator_one_nonneg (A : Set ℝ) (y : ℝ) : 0 ≤ A.indicator (1 : ℝ → ℝ) y := by
  by_cases hy : y ∈ A <;> simp [hy]

omit hp in
theorem indicator_one_le (A : Set ℝ) (y : ℝ) : A.indicator (1 : ℝ → ℝ) y ≤ 1 := by
  by_cases hy : y ∈ A <;> simp [hy]

include hp in
theorem oneRhs_nonneg (A : Set ℝ) {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (y : ℝ) :
    0 ≤ oneRhs lam mu psi A p q y := by
  have := hp.rate_pos; have := hp.lam_nonneg; have := hp.psi_nonneg
  have := indicator_one_nonneg A y
  unfold oneRhs; positivity

/-- **The first-step equation for one sampled tip.** -/
theorem bdsOne_eq {A : Set ℝ} (hA : MeasurableSet A) {h : ℝ} (hh : 0 ≤ h) :
    bdsOne hp A h = rho * A.indicator 1 0 * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        oneRhs lam mu psi A (bdsExt hp y) (bdsOne hp A y) y := by
  have hr := hp.rate_pos
  have hC : 0 ≤ rho * A.indicator 1 0 := mul_nonneg hp.rho_nonneg (indicator_one_nonneg A 0)
  have e := bdsOneE_eq hp hA h
  have hpt : ∀ u, (if u < h then
        ENNReal.ofReal (lam / bdsRate lam mu psi) * (2 * (bdsExtE hp (h - u) * bdsOneE hp A (h - u)))
          + ENNReal.ofReal (psi / bdsRate lam mu psi) * A.indicator 1 (h - u)
      else ENNReal.ofReal rho * A.indicator 1 0)
      = (if u < h then ENNReal.ofReal
          (oneRhs lam mu psi A (bdsExt hp (h - u)) (bdsOne hp A (h - u)) (h - u))
          else ENNReal.ofReal (rho * A.indicator 1 0)) := by
    intro u
    split_ifs
    · have h1 := div_nonneg hp.lam_nonneg hr.le
      have h2 := div_nonneg hp.psi_nonneg hr.le
      have h3 := bdsExt_nonneg hp (h - u)
      have h4 := bdsOne_nonneg hp A (h - u)
      rw [oneRhs, ENNReal.ofReal_add (by positivity)
          (mul_nonneg h2 (indicator_one_nonneg A _)), ENNReal.ofReal_mul h1,
        ENNReal.ofReal_mul h2, ofReal_indicator_one, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by norm_num), ofReal_bdsExt, ofReal_bdsOne, ENNReal.ofReal_ofNat,
        mul_assoc 2]
    · rw [ENNReal.ofReal_mul hp.rho_nonneg, ofReal_indicator_one]
  simp_rw [hpt] at e
  have hbound : ∀ y ∈ Icc 0 h, oneRhs lam mu psi A (bdsExt hp y) (bdsOne hp A y) y
      ≤ lam / bdsRate lam mu psi * 2 + psi / bdsRate lam mu psi := by
    intro y _
    unfold oneRhs
    have h1 := div_nonneg hp.lam_nonneg hr.le
    have h2 := div_nonneg hp.psi_nonneg hr.le
    have := bdsExt_le_one hp y; have := bdsExt_nonneg hp y
    have := bdsOne_le_one hp A y; have := bdsOne_nonneg hp A y
    have := indicator_one_le A y
    have : 2 * bdsExt hp y * bdsOne hp A y ≤ 2 := by nlinarith
    have h5 : psi / bdsRate lam mu psi * A.indicator 1 y ≤ psi / bdsRate lam mu psi :=
      mul_le_of_le_one_right h2 (indicator_one_le A y)
    gcongr
  rw [lintegral_firstStep hr hh
    (by unfold oneRhs
        exact (measurable_const.mul ((measurable_const.mul (measurable_bdsExt hp)).mul
          (measurable_bdsOne hp hA))).add (measurable_const.mul (measurable_one.indicator hA)))
    (fun y => oneRhs_nonneg hp A (bdsExt_nonneg hp y) (bdsOne_nonneg hp A y) y) hbound hC] at e
  rw [bdsOne, e, ENNReal.toReal_ofReal (add_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hh fun y _ => by
      have := oneRhs_nonneg hp A (bdsExt_nonneg hp y) (bdsOne_nonneg hp A y) y; positivity))]

/-! ### The closed form -/

/-- `g h · (4 ρ 1_A(0) + ∫₀ʰ 1_A(s) ψ / g s ds)`. -/
noncomputable def edgeOne (psi rho : ℝ) (g : ℝ → ℝ) (A : Set ℝ) (h : ℝ) : ℝ :=
  g h * (4 * rho * A.indicator 1 0 + ∫ s in (0 : ℝ)..h, A.indicator 1 s * (psi / g s))

/-- **The probability that a lineage at height `h` leaves exactly one sampled tip, at a height in
`A`, is `g h · (4 ρ 1_A(0) + ∫₀ʰ 1_A(s) ψ / g s ds)`**: the tip is at the present with weight
`4 ρ g h` and sampled at `s ∈ (0, h)` with density `ψ g h / g s`, for any
solution `g` of its equation. -/
theorem EdgeSolution.bdsOne_eq {p₀ g : ℝ → ℝ}
    (sol : EdgeSolution lam mu psi rho p₀ g) (hl : 0 < lam)
    {A : Set ℝ} (hA : MeasurableSet A) {H : ℝ} (hH : 0 ≤ H) :
    bdsOne hp A H = edgeOne psi rho g A H := by
  have hr0 : bdsRate lam mu psi ≠ 0 := hp.rate_pos.ne'
  have hσm : Measurable fun s => psi * A.indicator (1 : ℝ → ℝ) s :=
    measurable_const.mul (measurable_one.indicator hA)
  have hσC : ∀ s, |psi * A.indicator (1 : ℝ → ℝ) s| ≤ |psi| := fun s => by
    rw [abs_mul, abs_of_nonneg (indicator_one_nonneg A s)]
    exact mul_le_of_le_one_right (abs_nonneg _) (indicator_one_le A s)
  have := sol.eq_edgeLin hp hl hσm hσC (4 * rho * A.indicator 1 0) (measurable_bdsOne hp hA)
    (fun y => by rw [abs_of_nonneg (bdsOne_nonneg hp A y)]; exact bdsOne_le_one hp A y)
    (fun h hh => by
      rw [PhyloLean.bdsOne_eq hp hA hh]
      congr 1
      · ring
      · refine intervalIntegral.integral_congr fun y _ => ?_
        simp only [oneRhs]
        field_simp) hH
  rw [this, edgeLin, edgeOne]
  congr 2
  refine intervalIntegral.integral_congr fun s _ => ?_
  show psi * A.indicator 1 s / g s = A.indicator 1 s * (psi / g s)
  ring

variable (lam mu psi rho) in
/-- The same with Stadler's `g`: `g h · (4 ρ 1_A(0) + ∫₀ʰ 1_A(s) ψ / g s ds)`. -/
noncomputable def bdsOneG (A : Set ℝ) (h : ℝ) : ℝ :=
  bdsG lam mu psi rho h * (4 * rho * A.indicator 1 0 +
    ∫ s in (0 : ℝ)..h, A.indicator 1 s * (psi / bdsG lam mu psi rho s))

/-- **The probability that a lineage at height `h` leaves exactly one sampled tip, at a height in
`A`, is `g h · (4 ρ 1_A(0) + ∫₀ʰ 1_A(s) ψ / g s ds)`**: the tip is at the present with weight
`4 ρ g h` and sampled at `s ∈ (0, h)` with density `ψ g h / g s`. Here `g` is Stadler's. -/
theorem bdsOne_eq_bdsOneG (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {A : Set ℝ} (hA : MeasurableSet A) {H : ℝ} (hH : 0 ≤ H) :
    bdsOne hp A H = bdsOneG lam mu psi rho A H :=
  (edgeSolution_bds hp hl hc1 hc2).bdsOne_eq hp hl hA hH

end PhyloLean
