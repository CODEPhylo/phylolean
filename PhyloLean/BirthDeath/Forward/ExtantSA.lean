import PhyloLean.BirthDeath.Forward.SampleCountSA

/-!
# No sample at the present, with removal probability `r`: `p̂₀` in closed form

Let `p̂₀(h)` be the probability that a lineage at height `h` of the birth-death-sampling process
with removal probability `r` (`ProcessSA`) leaves no sample at the present, that is no tip at
height `0` (`Planar.noExtant`); it may leave any number of samples through time. By the first step
(`bdsrStep_bdsrLaw`),

  `p̂₀(h) = (1 - ρ) e^{-R h} + ∫₀ʰ e^{-R (h - y)} (λ p̂₀² + ψ (1 - r) p̂₀ + μ + r ψ) dy`,

`R = λ + μ + ψ`: a birth needs both daughters to leave no extant sample, a death and a sampling
with removal leave none, and a sampling without removal leaves none when the continuing lineage
leaves none. This is the integral form of

  `p̂₀' = λ p̂₀² - (λ + μ + r ψ) p̂₀ + (μ + r ψ)`, `p̂₀(0) = 1 - ρ`:

the extinction equation of the birth-death process with death rate `μ' = μ + r ψ` and sampling
probability `ρ` at the present. Sampling through time enters only by the removal it causes, at
rate `r ψ`. So, by the uniqueness of bounded solutions (`eq_of_eq_integral_riccati`),

  **`p̂₀(t) = 1 - ρ (λ - μ') / (λ ρ + (λ (1 - ρ) - μ') e^{-(λ - μ') t})`** for `λ ≠ μ'`,
  **`p̂₀(t) = 1 - ρ / (1 + λ ρ t)`** for `λ = μ'`

(`bdsrExtantNone_eq_bdsrPHat0`). At `r = 0` (the fossilized birth-death process) `ψ` drops out
(`bdsrPHat0_zero`); for `r > 0` it does not. Two independent lineages at a root at `R` both leave
a sample at the present with probability `(1 - p̂₀(R))²` (`bdsrLaw_prod_extant`): the normaliser of
the law conditioned on an extant sample on each side of the root (CODEPhylo/phylolean#20).

| Object | Meaning |
|---|---|
| `Planar.noExtant` | the outcomes with no tip at height `0` |
| `bdsrExtantNoneE hp h`, `bdsrExtantNone hp h` | **the probability of no sample at the present, from a lineage at height `h`** |
| `bdsrPHat0 lam mu psi rho r t` | **the closed form `p̂₀(t)`** |

| Theorem | Statement |
|---|---|
| `Planar.measurableSet_noExtant` | `noExtant` is measurable |
| `Planar.empty_mem_noExtant`, `Planar.tip_mem_noExtant`, `Planar.join_mem_noExtant`, `Planar.sa_mem_noExtant` | `noExtant` at nothing, a tip, a birth and a sampled ancestor |
| `bdsrExtantNoneE_eq`, `bdsrExtantNone_eq` | the first-step equation |
| `hasDerivAt_bdsrPHat0`, `bdsrPHat0_at_zero` | **`p̂₀' = λ p̂₀² - (λ + μ + r ψ) p̂₀ + μ + r ψ`, `p̂₀(0) = 1 - ρ`** |
| `bdsrExtantNone_eq_bdsrPHat0` | **the probability of no sample at the present is `bdsrPHat0`** |
| `bdsrPHat0_lt_one`, `bdsrPHat0_nonneg`, `bdsrPHat0_le_one` | `p̂₀ < 1` for `ρ > 0`; `0 ≤ p̂₀ ≤ 1` |
| `bdsrPHat0_zero` | at `r = 0` the closed form does not involve `ψ` |
| `measurable_bdsrPHat0_comp` | `p̂₀` is measurable in the parameters and the height |
| `bdsrLaw_prod_extant` | **two lineages at the root both leave an extant sample with probability `(1 - p̂₀(R))²`** |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### No tip at the present -/

namespace Planar

/-- The outcomes with no tip at height `0`: no sample at the present. -/
def noExtant : Set Planar := {a | ∀ i, i < a.count → a.2.1 i ≠ 0}

theorem measurableSet_noExtant : MeasurableSet noExtant := by
  have e : noExtant = ⋂ i : ℕ, ({a : Planar | i < a.1}ᶜ ∪ {a : Planar | a.2.1 i = 0}ᶜ) := by
    ext a
    simp only [noExtant, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    exact forall_congr' fun i => by tauto
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.union ?_ ?_
  · exact (measurable_fst (Set.to_countable {k : ℕ | i < k}).measurableSet).compl
  · exact (measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
      measurable_const).compl

theorem empty_mem_noExtant : empty ∈ noExtant := fun i hi => absurd hi (Nat.not_lt_zero i)

/-- A tip is not at the present exactly when its height is not `0`. -/
theorem tip_mem_noExtant {y : ℝ} : tip y ∈ noExtant ↔ y ≠ 0 := by
  constructor
  · intro h; simpa [tip] using h 0 (by simp [tip])
  · intro hy i hi
    have : i = 0 := by simp only [count_tip] at hi; omega
    simp [tip, this, hy]

/-- **A birth leaves no sample at the present exactly when neither daughter does.** -/
theorem join_mem_noExtant (y : ℝ) (a b : Planar) :
    join y a b ∈ noExtant ↔ a ∈ noExtant ∧ b ∈ noExtant := by
  unfold join
  by_cases ha : a.1 = 0
  · rw [ite_eq_left ha]
    exact ⟨fun h => ⟨fun i hi => absurd hi (by simp [count, ha]), h⟩, fun h => h.2⟩
  · rw [ite_eq_right ha]
    by_cases hb : b.1 = 0
    · rw [ite_eq_left hb]
      exact ⟨fun h => ⟨h, fun i hi => absurd hi (by simp [count, hb])⟩, fun h => h.1⟩
    · rw [ite_eq_right hb]
      simp only [noExtant, mem_ofPred_eq, count]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have := h i (by omega); rwa [ite_eq_left hi] at this
        · have := h (i + a.1) (by omega)
          rwa [ite_eq_right (by omega), Nat.add_sub_cancel] at this
      · rintro ⟨h1, h2⟩ i hi
        by_cases hia : i < a.1
        · rw [ite_eq_left hia]; exact h1 i hia
        · rw [ite_eq_right hia]; exact h2 _ (by omega)

/-- A sampled ancestor before the present leaves no sample at the present exactly when its
continuing lineage leaves none. -/
theorem sa_mem_noExtant {y : ℝ} (hy : y ≠ 0) (a : Planar) : sa y a ∈ noExtant ↔ a ∈ noExtant := by
  rw [sa, join_mem_noExtant, tip_mem_noExtant]
  exact and_iff_right hy

theorem join_preimage_noExtant (y : ℝ) :
    (fun z : Planar × Planar => join y z.1 z.2) ⁻¹' noExtant = noExtant ×ˢ noExtant := by
  ext z; simp [join_mem_noExtant]

theorem sa_preimage_noExtant {y : ℝ} (hy : y ≠ 0) : sa y ⁻¹' noExtant = noExtant := by
  ext a; simp [sa_mem_noExtant hy]

end Planar

/-! ### The first-step equation -/

section Process

variable {lam mu psi rho r : ℝ} (hp : BdsrParams lam mu psi rho r)

/-- **The probability that a lineage at height `h` leaves no sample at the present**, in
`ℝ≥0∞`. -/
noncomputable def bdsrExtantNoneE (h : ℝ) : ℝ≥0∞ := bdsrLaw hp h Planar.noExtant

/-- **The probability that a lineage at height `h` leaves no sample at the present**, as a real
number. -/
noncomputable def bdsrExtantNone (h : ℝ) : ℝ := (bdsrExtantNoneE hp h).toReal

theorem bdsrExtantNoneE_le_one (h : ℝ) : bdsrExtantNoneE hp h ≤ 1 := prob_le_one

theorem ofReal_bdsrExtantNone (h : ℝ) :
    ENNReal.ofReal (bdsrExtantNone hp h) = bdsrExtantNoneE hp h :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsrExtantNoneE_le_one hp h))

theorem bdsrExtantNone_nonneg (h : ℝ) : 0 ≤ bdsrExtantNone hp h := ENNReal.toReal_nonneg

theorem bdsrExtantNone_le_one (h : ℝ) : bdsrExtantNone hp h ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact bdsrExtantNoneE_le_one hp h)

theorem measurable_bdsrExtantNone : Measurable (bdsrExtantNone hp) :=
  ((bdsrLaw hp).measurable_coe Planar.measurableSet_noExtant).ennreal_toReal

/-- The first step for no sample at the present: a birth with neither daughter leaving one, a
death, a sampling with removal, a sampling without removal whose continuing lineage leaves none,
or the present reached and not sampled. -/
theorem bdsrExtantNoneE_eq (h : ℝ) :
    bdsrExtantNoneE hp h = ∫⁻ u, (if u < h then
        ENNReal.ofReal (lam / bdsRate lam mu psi) * bdsrExtantNoneE hp (h - u) ^ 2 +
          ENNReal.ofReal (mu / bdsRate lam mu psi) +
          ENNReal.ofReal (psi * r / bdsRate lam mu psi) +
          ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) * bdsrExtantNoneE hp (h - u)
      else ENNReal.ofReal (1 - rho)) ∂expMeasure (bdsRate lam mu psi) := by
  have hN := Planar.measurableSet_noExtant
  unfold bdsrExtantNoneE
  conv_lhs => rw [← bdsrStep_bdsrLaw hp]
  rw [bdsrStep_apply _ h hN]
  refine lintegral_congr fun u => ?_
  split_ifs with hu
  · have hy : h - u ≠ 0 := (sub_pos.2 hu).ne'
    rw [bdsrEvent_apply, bdsBirth_apply _ _ hN, Planar.join_preimage_noExtant, Measure.prod_prod,
      Measure.dirac_apply_of_mem Planar.empty_mem_noExtant,
      Measure.dirac_apply_of_mem (Planar.tip_mem_noExtant.2 hy), bdsrSample_apply _ _ hN,
      Planar.sa_preimage_noExtant hy]
    ring
  · have h0 : Planar.tip 0 ∉ Planar.noExtant := fun h' => Planar.tip_mem_noExtant.1 h' rfl
    simp [bdsPresent, Measure.dirac_apply' _ hN, h0, Planar.empty_mem_noExtant]

/-- **The first-step equation of the probability of no sample at the present**, with total rate
`R = λ + μ + ψ`:
`p̂₀(h) = (1 - ρ) e^{-R h} + ∫₀ʰ e^{-R (h - y)} (λ p̂₀² + ψ (1 - r) p̂₀ + μ + r ψ) dy`. -/
theorem bdsrExtantNone_eq {h : ℝ} (hh : 0 ≤ h) :
    bdsrExtantNone hp h = (1 - rho) * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, exp (-(bdsRate lam mu psi * (h - y))) *
        (lam * bdsrExtantNone hp y ^ 2 + psi * (1 - r) * bdsrExtantNone hp y + (mu + r * psi)) := by
  have hR := hp.rate_pos
  have e := bdsrExtantNoneE_eq hp h
  set R := bdsRate lam mu psi with hR_def
  have hr0 := hp.r_nonneg
  have hr1 : 0 ≤ 1 - r := sub_nonneg.2 hp.r_le_one
  have hl := div_nonneg hp.lam_nonneg hR.le
  have hm := div_nonneg hp.mu_nonneg hR.le
  have hs := div_nonneg (mul_nonneg hp.psi_nonneg hr0) hR.le
  have hs' := div_nonneg (mul_nonneg hp.psi_nonneg hr1) hR.le
  set f : ℝ → ℝ := fun x => lam / R * x ^ 2 + mu / R + psi * r / R + psi * (1 - r) / R * x
    with hf
  have h1 : 0 ≤ 1 - rho := sub_nonneg.2 hp.rho_le_one
  have hpt : ∀ u, (if u < h then
        ENNReal.ofReal (lam / R) * bdsrExtantNoneE hp (h - u) ^ 2 + ENNReal.ofReal (mu / R) +
          ENNReal.ofReal (psi * r / R) +
          ENNReal.ofReal (psi * (1 - r) / R) * bdsrExtantNoneE hp (h - u)
      else ENNReal.ofReal (1 - rho))
      = (if u < h then ENNReal.ofReal (f (bdsrExtantNone hp (h - u)))
          else ENNReal.ofReal (1 - rho)) := by
    intro u
    have hG := bdsrExtantNone_nonneg hp (h - u)
    split_ifs
    · rw [← ofReal_bdsrExtantNone hp, ← ENNReal.ofReal_pow hG, ← ENNReal.ofReal_mul hl,
        ← ENNReal.ofReal_mul hs', ← ENNReal.ofReal_add (by positivity) hm,
        ← ENNReal.ofReal_add (by positivity) hs,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    · rfl
  simp_rw [hpt] at e
  have hf0 : ∀ y, 0 ≤ f (bdsrExtantNone hp y) := fun y => by
    have := bdsrExtantNone_nonneg hp y; simp only [hf]; positivity
  rw [lintegral_firstStep (M := lam / R + mu / R + psi * r / R + psi * (1 - r) / R)
    hR hh (by
      simp only [hf]
      exact ((((measurable_bdsrExtantNone hp).pow_const 2).const_mul _).add_const _).add_const _
        |>.add ((measurable_bdsrExtantNone hp).const_mul _)) hf0
    (fun y _ => by
      simp only [hf]
      have h0 := bdsrExtantNone_nonneg hp y
      have h1' := bdsrExtantNone_le_one hp y
      have hsq : bdsrExtantNone hp y ^ 2 ≤ 1 := pow_le_one₀ h0 h1'
      have e1 : lam / R * bdsrExtantNone hp y ^ 2 ≤ lam / R :=
        mul_le_of_le_one_right hl hsq
      have e2 : psi * (1 - r) / R * bdsrExtantNone hp y ≤ psi * (1 - r) / R :=
        mul_le_of_le_one_right hs' h1'
      linarith) h1] at e
  rw [bdsrExtantNone, e, ENNReal.toReal_ofReal (add_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hh fun y _ => by have := hf0 y; positivity))]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [hf]
  field_simp
  ring

end Process

/-! ### The closed form -/

/-- **The probability `p̂₀(t)` that a lineage at height `t` leaves no sample at the present, in
closed form**: the extinction probability of the birth-death process with death rate
`μ' = μ + r ψ` and sampling probability `ρ`,
`1 - ρ (λ - μ') / (λ ρ + (λ (1 - ρ) - μ') e^{-(λ - μ') t})`, and `1 - ρ / (1 + λ ρ t)` when
`λ = μ'`. -/
noncomputable def bdsrPHat0 (lam mu psi rho r t : ℝ) : ℝ :=
  if lam - (mu + r * psi) = 0 then 1 - rho / (1 + lam * rho * t)
  else 1 - rho * (lam - (mu + r * psi)) /
    (lam * rho + (lam * (1 - rho) - (mu + r * psi)) * exp (-((lam - (mu + r * psi)) * t)))

section Closed

variable {lam mu psi rho r : ℝ}

/-- The denominator of the closed form has the sign of `λ - μ'`: divided by it, it is positive. -/
theorem bdsrPHat0_denom_pos (hl : 0 ≤ lam) (hrho : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t)
    (hd : lam - (mu + r * psi) ≠ 0) :
    0 < (lam * rho + (lam * (1 - rho) - (mu + r * psi)) * exp (-((lam - (mu + r * psi)) * t))) /
      (lam - (mu + r * psi)) := by
  set δ := lam - (mu + r * psi) with hδ
  have hE := exp_pos (-(δ * t))
  have hlr : 0 ≤ lam * rho := mul_nonneg hl hrho
  have e : lam * rho + (lam * (1 - rho) - (mu + r * psi)) * exp (-(δ * t))
      = lam * rho * (1 - exp (-(δ * t))) + δ * exp (-(δ * t)) := by rw [hδ]; ring
  rw [e]
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have h1 : 1 ≤ exp (-(δ * t)) := one_le_exp (by nlinarith)
    refine div_pos_of_neg_of_neg ?_ hneg
    nlinarith [mul_nonneg hlr (sub_nonneg.2 h1)]
  · have h1 : exp (-(δ * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    refine div_pos ?_ hpos
    nlinarith [mul_nonneg hlr (sub_nonneg.2 h1), mul_pos hpos hE]

theorem bdsrPHat0_at_zero : bdsrPHat0 lam mu psi rho r 0 = 1 - rho := by
  unfold bdsrPHat0
  split_ifs with hd
  · simp
  · have : lam * rho + (lam * (1 - rho) - (mu + r * psi)) = lam - (mu + r * psi) := by ring
    simp only [mul_zero, neg_zero, exp_zero, mul_one, this]
    rw [mul_div_assoc, div_self hd, mul_one]

/-- **The equation of `p̂₀`**: `p̂₀' = λ p̂₀² - (λ + μ + r ψ) p̂₀ + μ + r ψ` on `[0, ∞)`, the
extinction equation of the birth-death process with death rate `μ + r ψ`. -/
theorem hasDerivAt_bdsrPHat0 (hl : 0 ≤ lam) (hrho : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (bdsrPHat0 lam mu psi rho r)
      (lam * bdsrPHat0 lam mu psi rho r t ^ 2 - (lam + (mu + r * psi)) * bdsrPHat0 lam mu psi rho r t
        + (mu + r * psi)) t := by
  by_cases hd : lam - (mu + r * psi) = 0
  · have e : bdsrPHat0 lam mu psi rho r = fun t => 1 - rho / (1 + lam * rho * t) := by
      funext s; simp [bdsrPHat0, hd]
    have hD : (1 + lam * rho * t) ≠ 0 := by
      have := mul_nonneg (mul_nonneg hl hrho) ht; linarith
    have hder : HasDerivAt (fun t => 1 + lam * rho * t) (lam * rho) t := by
      simpa using ((hasDerivAt_id t).const_mul (lam * rho)).const_add 1
    have h := ((hasDerivAt_const t rho).div hder hD).const_sub 1
    rw [e]
    refine h.congr_deriv ?_
    have hmu : mu + r * psi = lam := by linarith
    rw [hmu]
    field_simp
    ring
  · set δ := lam - (mu + r * psi) with hδ
    have e : bdsrPHat0 lam mu psi rho r = fun t => 1 - rho * δ /
        (lam * rho + (lam * (1 - rho) - (mu + r * psi)) * exp (-(δ * t))) := by
      funext s; unfold bdsrPHat0; rw [ite_eq_right hd]
    have hpos := bdsrPHat0_denom_pos (mu := mu) (psi := psi) (r := r) hl hrho ht hd
    have hD : lam * rho + (lam * (1 - rho) - (mu + r * psi)) * exp (-(δ * t)) ≠ 0 := by
      intro h0; rw [← hδ, h0, zero_div] at hpos; exact lt_irrefl _ hpos
    have hexp : HasDerivAt (fun t => exp (-(δ * t))) (exp (-(δ * t)) * (-δ)) t := by
      have := (((hasDerivAt_id t).const_mul δ).neg).exp
      simpa using this
    have hder : HasDerivAt (fun t => lam * rho +
        (lam * (1 - rho) - (mu + r * psi)) * exp (-(δ * t)))
        ((lam * (1 - rho) - (mu + r * psi)) * (exp (-(δ * t)) * (-δ))) t := by
      simpa using (hexp.const_mul (lam * (1 - rho) - (mu + r * psi))).const_add (lam * rho)
    have h := ((hasDerivAt_const t (rho * δ)).div hder hD).const_sub 1
    rw [e]
    refine h.congr_deriv ?_
    have hmu : mu + r * psi = lam - δ := by rw [hδ]; ring
    rw [hmu] at hD ⊢
    field_simp
    ring

/-- **`p̂₀ < 1` when `ρ > 0`**: a lineage leaves a sample at the present with positive
probability. -/
theorem bdsrPHat0_lt_one (hl : 0 ≤ lam) (hrho : 0 < rho) {t : ℝ} (ht : 0 ≤ t) :
    bdsrPHat0 lam mu psi rho r t < 1 := by
  unfold bdsrPHat0
  split_ifs with hd
  · have : 0 < 1 + lam * rho * t := by
      have := mul_nonneg (mul_nonneg hl hrho.le) ht; linarith
    have := div_pos hrho this
    linarith
  · have hpos := bdsrPHat0_denom_pos (mu := mu) (psi := psi) (r := r) hl hrho.le ht hd
    have e : rho * (lam - (mu + r * psi)) /
        (lam * rho + (lam * (1 - rho) - (mu + r * psi)) * exp (-((lam - (mu + r * psi)) * t)))
        = rho / ((lam * rho + (lam * (1 - rho) - (mu + r * psi)) *
            exp (-((lam - (mu + r * psi)) * t))) / (lam - (mu + r * psi))) := by
      rw [div_div_eq_mul_div]
    rw [e]
    have := div_pos hrho hpos
    linarith

/-- **At `r = 0` the closed form does not involve `ψ`**: for the fossilized birth-death process
`p̂₀` is the extinction probability of the birth-death process with rates `λ`, `μ`. -/
theorem bdsrPHat0_zero (lam mu psi psi' rho t : ℝ) :
    bdsrPHat0 lam mu psi rho 0 t = bdsrPHat0 lam mu psi' rho 0 t := by
  simp [bdsrPHat0]

/-- At `r = 0`, for `λ ≠ μ`: `p̂₀(t) = 1 - ρ (λ - μ) / (λ ρ + (λ (1 - ρ) - μ) e^{-(λ - μ) t})`. -/
theorem bdsrPHat0_zero_eq (psi : ℝ) {lam mu : ℝ} (hd : lam ≠ mu) (rho t : ℝ) :
    bdsrPHat0 lam mu psi rho 0 t
      = 1 - rho * (lam - mu) / (lam * rho + (lam * (1 - rho) - mu) * exp (-((lam - mu) * t))) := by
  simp [bdsrPHat0, sub_ne_zero.2 hd]

theorem measurable_bdsrPHat0_comp {α : Type*} [MeasurableSpace α] {L M P Q Rr f : α → ℝ}
    (hL : Measurable L) (hM : Measurable M) (hP : Measurable P) (hQ : Measurable Q)
    (hR : Measurable Rr) (hf : Measurable f) :
    Measurable fun a => bdsrPHat0 (L a) (M a) (P a) (Q a) (Rr a) (f a) := by
  unfold bdsrPHat0
  refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
  exact measurableSet_eq_fun (hL.sub (hM.add (hR.mul hP))) measurable_const

theorem measurable_bdsrPHat0 (lam mu psi rho r : ℝ) : Measurable (bdsrPHat0 lam mu psi rho r) :=
  measurable_bdsrPHat0_comp measurable_const measurable_const measurable_const measurable_const
    measurable_const measurable_id

end Closed

/-! ### The process has the closed form -/

section Main

variable {lam mu psi rho r : ℝ} (hp : BdsrParams lam mu psi rho r)
include hp

/-- **The probability of no sample at the present, in closed form.** A lineage at height `h ≥ 0`
of the process with removal probability `r` leaves no sample at the present with probability
`p̂₀(h) = bdsrPHat0 λ μ ψ ρ r h`: the extinction probability of the birth-death process with death
rate `μ + r ψ` and sampling probability `ρ`. For `r > 0` it depends on `ψ`. -/
theorem bdsrExtantNone_eq_bdsrPHat0 {h : ℝ} (hh : 0 ≤ h) :
    bdsrExtantNone hp h = bdsrPHat0 lam mu psi rho r h := by
  refine eq_of_eq_integral_riccati (P := bdsrPHat0 lam mu psi rho r)
    (R := bdsRate lam mu psi) (a := lam) (b := psi * (1 - r)) (c := mu + r * psi) (B := 1)
    hp.rate_pos.le (measurable_bdsrPHat0 lam mu psi rho r) (fun y hy => ?_)
    (measurable_bdsrExtantNone hp)
    (fun y => by
      rw [abs_of_nonneg (bdsrExtantNone_nonneg hp y)]; exact bdsrExtantNone_le_one hp y)
    (fun h hh => ?_) hh
  · refine (hasDerivAt_bdsrPHat0 hp.lam_nonneg hp.rho_nonneg hy).congr_deriv ?_
    unfold bdsRate
    ring
  · rw [bdsrPHat0_at_zero]
    exact bdsrExtantNone_eq hp hh

theorem bdsrExtantNoneE_eq_bdsrPHat0 {h : ℝ} (hh : 0 ≤ h) :
    bdsrExtantNoneE hp h = ENNReal.ofReal (bdsrPHat0 lam mu psi rho r h) := by
  rw [← bdsrExtantNone_eq_bdsrPHat0 hp hh, ofReal_bdsrExtantNone]

theorem bdsrPHat0_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ bdsrPHat0 lam mu psi rho r h := by
  rw [← bdsrExtantNone_eq_bdsrPHat0 hp hh]; exact bdsrExtantNone_nonneg hp h

theorem bdsrPHat0_le_one {h : ℝ} (hh : 0 ≤ h) : bdsrPHat0 lam mu psi rho r h ≤ 1 := by
  rw [← bdsrExtantNone_eq_bdsrPHat0 hp hh]; exact bdsrExtantNone_le_one hp h

/-- A lineage at height `h` leaves a sample at the present with probability `1 - p̂₀(h)`. -/
theorem bdsrLaw_extant {h : ℝ} (hh : 0 ≤ h) :
    bdsrLaw hp h Planar.noExtantᶜ = ENNReal.ofReal (1 - bdsrPHat0 lam mu psi rho r h) := by
  rw [prob_compl_eq_one_sub Planar.measurableSet_noExtant,
    show bdsrLaw hp h Planar.noExtant = bdsrExtantNoneE hp h from rfl,
    bdsrExtantNoneE_eq_bdsrPHat0 hp hh, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (bdsrPHat0_nonneg hp hh)]

/-- **Two lineages at the root both leave a sample at the present with probability
`(1 - p̂₀(R))²`**: the normaliser of the law conditioned on an extant sample on each side of the
root. -/
theorem bdsrLaw_prod_extant {R : ℝ} (hR : 0 ≤ R) :
    ((bdsrLaw hp R).prod (bdsrLaw hp R)) (Planar.noExtantᶜ ×ˢ Planar.noExtantᶜ)
      = ENNReal.ofReal ((1 - bdsrPHat0 lam mu psi rho r R) ^ 2) := by
  rw [Measure.prod_prod, bdsrLaw_extant hp hR, sq,
    ENNReal.ofReal_mul (sub_nonneg.2 (bdsrPHat0_le_one hp hR))]

end Main

end PhyloLean
