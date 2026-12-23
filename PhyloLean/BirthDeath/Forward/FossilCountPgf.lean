import PhyloLean.Cites
import PhyloLean.BirthDeath.Forward.ExtantCountSA

/-!
# The joint generating function of the numbers of fossils and of extant samples

Let `K` be the number of samples through time (fossils, sampled ancestors included) and `M` the
number of samples at the present left by a lineage at height `h` of the birth-death-sampling
process with removal probability `r` (`ProcessSA`), and `F(z, y, h) = E[z^K y^M]`. The weight
`z^K y^M` is multiplicative at a birth, `1` at a death, `z` at a sampling with removal, `z` times the
weight of the continuing lineage at a sampling without removal, and `y` for a sample at the present.
So `F` has the first-step equation

  `F(h) = (1 - ρ + ρ y) e^{-R h} + ∫₀ʰ e^{-R (h - s)} (λ F² + ψ (1 - r) z F + μ + r ψ z) ds`,

`R = λ + μ + ψ`: that of `E[z^N]` (`bdsrPgf_eq`) with the initial value `1 - ρ + ρ y` in place of
`1 - ρ + ρ z`. Its solution (`eq_of_eq_integral_riccati`) is `p₀` at the substituted parameters

  **`F(z, y, h) = p₀(h; λ, μ + r ψ z, ψ (1 - z), ρ (1 - y))`** (`bdsrFossPgf_eq_fossilPgf`),

for `λ, ψ > 0`, `z ∈ [0, 1)`, `y ∈ [0, 1]`: the probability of no marked sample when each fossil is
marked with probability `1 - z` and each extant sample with probability `1 - y`. At `y = z` it is
`E[z^N]` (`sampleCountPgf`); at `z = 1` (excluded here, where `ψ' = 0`) it is `E[y^M]`
(`bdsrExtPgf_eq_extantPgf`).

| Object | Meaning |
|---|---|
| `Planar.fossilCount a` | `count a - extantCount a`: the samples through time |
| `bdsrFossPgfE hp z y h`, `bdsrFossPgf hp z y h` | **`E[z^K y^M]`** |
| `fossilPgf lam mu psi rho r z y h` | `p₀(h; λ, μ + r ψ z, ψ (1 - z), ρ (1 - y))` |

| Theorem | Statement |
|---|---|
| `Planar.extantCount_le_count` | `M ≤ N` |
| `Planar.fossilCount_join`, `Planar.fossilCount_sa` | additive at a birth; one more at a sampled ancestor |
| `bdsrFossPgfE_eq`, `bdsrFossPgf_eq` | the first-step equation |
| `hasDerivAt_fossilPgf`, `fossilPgf_zero` | the backward equation and the initial value `1 - ρ + ρ y` |
| `bdsrFossPgf_eq_fossilPgf` | **the closed form** |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace Planar

/-- The number of extant samples is at most the number of samples. -/
theorem extantCount_le_count (a : Planar) : extantCount a ≤ a.count := by
  unfold extantCount
  calc ∑ i ∈ Finset.range a.count, (if a.2.1 i = 0 then 1 else 0)
      ≤ ∑ _i ∈ Finset.range a.count, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = a.count := by simp

/-- The number of samples through time (fossils, sampled ancestors included). -/
noncomputable def fossilCount (a : Planar) : ℕ := a.count - extantCount a

theorem measurable_fossilCount : Measurable fossilCount :=
  (measurable_of_countable (fun p : ℕ × ℕ => p.1 - p.2)).comp
    (measurable_fst.prodMk measurable_extantCount)

theorem fossilCount_add_extantCount (a : Planar) : fossilCount a + extantCount a = a.count :=
  Nat.sub_add_cancel (extantCount_le_count a)

@[simp] theorem fossilCount_empty : fossilCount empty = 0 := by simp [fossilCount]

theorem fossilCount_tip (y : ℝ) : fossilCount (tip y) = if y = 0 then 0 else 1 := by
  rw [fossilCount, extantCount_tip, count_tip]; split_ifs <;> rfl

/-- **The number of fossils is additive at a birth.** -/
theorem fossilCount_join (y : ℝ) (a b : Planar) :
    fossilCount (join y a b) = fossilCount a + fossilCount b := by
  have ha := fossilCount_add_extantCount a
  have hb := fossilCount_add_extantCount b
  have hj := fossilCount_add_extantCount (join y a b)
  rw [count_join, extantCount_join] at hj
  omega

theorem fossilCount_sa {y : ℝ} (hy : y ≠ 0) (a : Planar) :
    fossilCount (sa y a) = fossilCount a + 1 := by
  rw [sa, fossilCount_join, fossilCount_tip]; simp [hy, add_comm]

/-- The weight `z^K y^M`. -/
theorem measurable_fossWeight (c d : ℝ≥0∞) :
    Measurable fun a : Planar => c ^ fossilCount a * d ^ extantCount a :=
  ((measurable_from_nat (f := fun n : ℕ => c ^ n)).comp measurable_fossilCount).mul
    ((measurable_from_nat (f := fun n : ℕ => d ^ n)).comp measurable_extantCount)

end Planar

variable {lam mu psi rho r : ℝ}

theorem lintegral_fossWeight_birth (K : Kernel ℝ Planar) [IsFiniteKernel K] (c d : ℝ≥0∞) (y : ℝ) :
    ∫⁻ a, c ^ Planar.fossilCount a * d ^ Planar.extantCount a ∂bdsBirth K y
      = (∫⁻ a, c ^ Planar.fossilCount a * d ^ Planar.extantCount a ∂K y) ^ 2 := by
  rw [bdsBirth_eq_map, lintegral_map (Planar.measurable_fossWeight c d)
    (Planar.measurable_join_right y)]
  have e : ∀ p : Planar × Planar,
      c ^ Planar.fossilCount (Planar.join y p.1 p.2) * d ^ Planar.extantCount (Planar.join y p.1 p.2)
        = (c ^ Planar.fossilCount p.1 * d ^ Planar.extantCount p.1)
          * (c ^ Planar.fossilCount p.2 * d ^ Planar.extantCount p.2) := fun p => by
    rw [Planar.fossilCount_join, Planar.extantCount_join, pow_add, pow_add]; ring
  simp_rw [e]
  rw [lintegral_prod_mul (Planar.measurable_fossWeight c d).aemeasurable
    (Planar.measurable_fossWeight c d).aemeasurable, sq]

theorem lintegral_fossWeight_sample (K : Kernel ℝ Planar) [IsFiniteKernel K] (c d : ℝ≥0∞)
    {y : ℝ} (hy : y ≠ 0) :
    ∫⁻ a, c ^ Planar.fossilCount a * d ^ Planar.extantCount a ∂bdsrSample K y
      = c * ∫⁻ a, c ^ Planar.fossilCount a * d ^ Planar.extantCount a ∂K y := by
  rw [bdsrSample_eq_map, lintegral_map (Planar.measurable_fossWeight c d)
    (Planar.measurable_sa_right y)]
  simp_rw [Planar.fossilCount_sa hy, Planar.extantCount_sa hy, pow_succ, mul_assoc]
  rw [← lintegral_const_mul _ (Planar.measurable_fossWeight c d)]
  refine lintegral_congr fun a => ?_
  ring

variable (hp : BdsrParams lam mu psi rho r)

/-- **`E[z^K y^M]`**, `K` the number of fossils and `M` the number of extant samples left by a
lineage at height `h`, in `ℝ≥0∞`. -/
noncomputable def bdsrFossPgfE (z y h : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal z ^ Planar.fossilCount a * ENNReal.ofReal y ^ Planar.extantCount a
    ∂bdsrLaw hp h

/-- The first step for `E[z^K y^M]`. -/
theorem bdsrFossPgfE_eq (z y h : ℝ) :
    bdsrFossPgfE hp z y h = ∫⁻ u, (if u < h then
        ENNReal.ofReal (lam / bdsRate lam mu psi) * bdsrFossPgfE hp z y (h - u) ^ 2 +
          ENNReal.ofReal (mu / bdsRate lam mu psi) +
          ENNReal.ofReal (psi * r / bdsRate lam mu psi) * ENNReal.ofReal z +
          ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) *
            (ENNReal.ofReal z * bdsrFossPgfE hp z y (h - u))
      else ENNReal.ofReal rho * ENNReal.ofReal y + ENNReal.ofReal (1 - rho))
      ∂expMeasure (bdsRate lam mu psi) := by
  unfold bdsrFossPgfE
  conv_lhs => rw [← bdsrStep_bdsrLaw hp]
  rw [lintegral_bdsrStep _ h (Planar.measurable_fossWeight _ _)]
  refine lintegral_congr fun u => ?_
  split_ifs with hu
  · have hy : h - u ≠ 0 := (sub_pos.2 hu).ne'
    rw [lintegral_bdsrEvent, lintegral_fossWeight_birth, lintegral_fossWeight_sample _ _ _ hy]
    simp only [Planar.fossilCount_empty, Planar.extantCount_empty, Planar.fossilCount_tip,
      Planar.extantCount_tip, hy, ite_false, pow_zero, pow_one, mul_one]
  · simp [bdsPresent, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      Planar.fossilCount_tip, Planar.extantCount_tip]

/-- **`E[z^K y^M]`**, as a real number. -/
noncomputable def bdsrFossPgf (z y h : ℝ) : ℝ := (bdsrFossPgfE hp z y h).toReal

theorem bdsrFossPgfE_le_one {z y : ℝ} (hz1 : z ≤ 1) (hy1 : y ≤ 1) (h : ℝ) :
    bdsrFossPgfE hp z y h ≤ 1 := by
  calc bdsrFossPgfE hp z y h ≤ ∫⁻ _, 1 ∂bdsrLaw hp h :=
        lintegral_mono fun a => mul_le_one' (pow_le_one₀ bot_le (ENNReal.ofReal_le_one.2 hz1))
          (pow_le_one₀ bot_le (ENNReal.ofReal_le_one.2 hy1))
    _ = 1 := by simp

theorem ofReal_bdsrFossPgf {z y : ℝ} (hz1 : z ≤ 1) (hy1 : y ≤ 1) (h : ℝ) :
    ENNReal.ofReal (bdsrFossPgf hp z y h) = bdsrFossPgfE hp z y h :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsrFossPgfE_le_one hp hz1 hy1 h))

theorem bdsrFossPgf_nonneg (z y h : ℝ) : 0 ≤ bdsrFossPgf hp z y h := ENNReal.toReal_nonneg

theorem bdsrFossPgf_le_one {z y : ℝ} (hz1 : z ≤ 1) (hy1 : y ≤ 1) (h : ℝ) :
    bdsrFossPgf hp z y h ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact bdsrFossPgfE_le_one hp hz1 hy1 h)

theorem measurable_bdsrFossPgf (z y : ℝ) : Measurable (bdsrFossPgf hp z y) :=
  (Measurable.lintegral_kernel (κ := bdsrLaw hp)
    (Planar.measurable_fossWeight _ _)).ennreal_toReal

/-- **The first-step equation of `E[z^K y^M]`**, with total rate `R = λ + μ + ψ`:
`F(h) = (1 - ρ + ρ y) e^{-R h} + ∫₀ʰ e^{-R (h - s)} (λ F² + ψ (1 - r) z F + μ + r ψ z) ds`. -/
theorem bdsrFossPgf_eq {z y : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {h : ℝ}
    (hh : 0 ≤ h) :
    bdsrFossPgf hp z y h = (1 - rho + rho * y) * exp (-(bdsRate lam mu psi * h)) +
      ∫ s in (0 : ℝ)..h, exp (-(bdsRate lam mu psi * (h - s))) *
        (lam * bdsrFossPgf hp z y s ^ 2 + psi * (1 - r) * z * bdsrFossPgf hp z y s
          + (mu + r * psi * z)) := by
  have hR := hp.rate_pos
  have e := bdsrFossPgfE_eq hp z y h
  set R := bdsRate lam mu psi with hR_def
  have hr0 := hp.r_nonneg
  have hr1 : 0 ≤ 1 - r := sub_nonneg.2 hp.r_le_one
  have hl := div_nonneg hp.lam_nonneg hR.le
  have hm := div_nonneg hp.mu_nonneg hR.le
  have hs := div_nonneg (mul_nonneg hp.psi_nonneg hr0) hR.le
  have hs' := div_nonneg (mul_nonneg hp.psi_nonneg hr1) hR.le
  set f : ℝ → ℝ := fun x => lam / R * x ^ 2 + mu / R + psi * r / R * z + psi * (1 - r) / R * (z * x)
    with hf
  have h1 : 0 ≤ 1 - rho + rho * y := by
    have := hp.rho_le_one; have := hp.rho_nonneg; nlinarith
  have hpt : ∀ u, (if u < h then
        ENNReal.ofReal (lam / R) * bdsrFossPgfE hp z y (h - u) ^ 2 + ENNReal.ofReal (mu / R) +
          ENNReal.ofReal (psi * r / R) * ENNReal.ofReal z +
          ENNReal.ofReal (psi * (1 - r) / R) * (ENNReal.ofReal z * bdsrFossPgfE hp z y (h - u))
      else ENNReal.ofReal rho * ENNReal.ofReal y + ENNReal.ofReal (1 - rho))
      = (if u < h then ENNReal.ofReal (f (bdsrFossPgf hp z y (h - u)))
          else ENNReal.ofReal (1 - rho + rho * y)) := by
    intro u
    have hG := bdsrFossPgf_nonneg hp z y (h - u)
    split_ifs
    · rw [← ofReal_bdsrFossPgf hp hz1 hy1, ← ENNReal.ofReal_pow hG, ← ENNReal.ofReal_mul hl,
        ← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_mul hz0, ← ENNReal.ofReal_mul hs',
        ← ENNReal.ofReal_add (by positivity) hm, ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    · rw [← ENNReal.ofReal_mul hp.rho_nonneg, ← ENNReal.ofReal_add (mul_nonneg hp.rho_nonneg hy0)
        (by linarith [hp.rho_le_one])]
      congr 1
      ring
  simp_rw [hpt] at e
  have hf0 : ∀ s, 0 ≤ f (bdsrFossPgf hp z y s) := fun s => by
    have := bdsrFossPgf_nonneg hp z y s; simp only [hf]; positivity
  rw [lintegral_firstStep (M := lam / R + mu / R + psi * r / R * z + psi * (1 - r) / R * z)
    hR hh (by
      simp only [hf]
      exact ((((measurable_bdsrFossPgf hp z y).pow_const 2).const_mul _).add_const _).add_const _
        |>.add ((measurable_bdsrFossPgf hp z y).const_mul _ |>.const_mul _)) hf0
    (fun s _ => by
      simp only [hf]
      have := bdsrFossPgf_nonneg hp z y s; have := bdsrFossPgf_le_one hp hz1 hy1 s
      have hsq : bdsrFossPgf hp z y s ^ 2 ≤ 1 := pow_le_one₀ (by assumption) (by assumption)
      have hzx : z * bdsrFossPgf hp z y s ≤ z := mul_le_of_le_one_right hz0 (by assumption)
      gcongr
      · calc lam / R * bdsrFossPgf hp z y s ^ 2 ≤ lam / R * 1 := by gcongr
          _ = lam / R := mul_one _) h1] at e
  rw [bdsrFossPgf, e, ENNReal.toReal_ofReal (add_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hh fun s _ => by have := hf0 s; positivity))]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [hf]
  field_simp
  ring

/-! ### The closed form -/

/-- **The joint generating function of the numbers of fossils and of extant samples**, closed form:
`p₀(h; λ, μ + r ψ z, ψ (1 - z), ρ (1 - y))`. -/
noncomputable def fossilPgf (lam mu psi rho r z y h : ℝ) : ℝ :=
  bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) (rho * (1 - y)) h

/-- At `y = z` the joint generating function is that of the number of samples. -/
theorem fossilPgf_self (lam mu psi rho r z : ℝ) :
    fossilPgf lam mu psi rho r z z = sampleCountPgf lam mu psi rho r z := rfl

/-- The closed form is defined at every height `t ≥ 0` for `λ > 0`, `ψ > 0`, `z < 1`, `ρ (1 - y) ≥ 0`. -/
theorem fossilPgf_B_pos (hl : 0 < lam) (hpsi : 0 < psi) {z y : ℝ} (hz1 : z < 1)
    (hry : 0 ≤ rho * (1 - y)) {t : ℝ} (ht : 0 ≤ t) :
    0 < bdsB lam (mu + r * psi * z) (psi * (1 - z)) (rho * (1 - y)) t := by
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  exact bdsB_pos (bdsC1_pos hl hpsi') (bdsC2_gt hl hpsi' hry) ht

/-- **The backward equation**: `F' = λ F² - (λ + μ + ψ) F + μ + ψ z (r + (1 - r) F)`. -/
theorem hasDerivAt_fossilPgf (hl : 0 < lam) (hpsi : 0 < psi) {z y : ℝ} (hz1 : z < 1)
    (hry : 0 ≤ rho * (1 - y)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fossilPgf lam mu psi rho r z y)
      (lam * fossilPgf lam mu psi rho r z y t ^ 2
        - (lam + mu + psi) * fossilPgf lam mu psi rho r z y t
        + mu + psi * z * (r + (1 - r) * fossilPgf lam mu psi rho r z y t)) t := by
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  have := hasDerivAt_bdsP0 (mu := mu + r * psi * z) (mul_nonneg hl.le hpsi'.le) hl.ne'
    (fossilPgf_B_pos (mu := mu) (r := r) hl hpsi hz1 hry ht).ne'
  unfold fossilPgf
  refine this.congr_deriv ?_
  ring

/-- **The initial value**: `F(z, y, 0) = 1 - ρ + ρ y`. -/
theorem fossilPgf_zero (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz1 : z < 1) (y : ℝ) :
    fossilPgf lam mu psi rho r z y 0 = 1 - rho + rho * y := by
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  unfold fossilPgf
  rw [bdsP0_zero hl.ne' (bdsC1_pos hl hpsi').ne']
  ring

theorem measurable_fossilPgf (lam mu psi rho r z y : ℝ) :
    Measurable (fossilPgf lam mu psi rho r z y) :=
  measurable_bdsP0

/-- **`E[z^K y^M]` in closed form**: `p₀(h; λ, μ + r ψ z, ψ (1 - z), ρ (1 - y))`, for `λ > 0`,
`ψ > 0`, `z ∈ [0, 1)`, `y ∈ [0, 1]` and `h ≥ 0`. -/
@[cites stadler2010
  "the joint generating function of the numbers of fossils `K` and extant samples `M` of one \
  lineage: `E[z^K y^M] = p₀` at the rates `(λ, μ + r ψ z, ψ (1 - z))` and present sampling `ρ (1 \
  - y)`"
  "Sources: Stadler 2010, for `p₀`. derived here from the forward process (first-step equation \
  and Riccati uniqueness), as `SampleCountPgf` for the total count"
  with PhyloLean.fossilPgf]
theorem bdsrFossPgf_eq_fossilPgf (hl : 0 < lam) (hpsi : 0 < psi) {z y : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {h : ℝ} (hh : 0 ≤ h) :
    bdsrFossPgf hp z y h = fossilPgf lam mu psi rho r z y h := by
  have hry : 0 ≤ rho * (1 - y) := mul_nonneg hp.rho_nonneg (by linarith)
  refine eq_of_eq_integral_riccati (P := fossilPgf lam mu psi rho r z y)
    (R := bdsRate lam mu psi) (a := lam)
    (b := psi * (1 - r) * z) (c := mu + r * psi * z) (B := 1) hp.rate_pos.le
    (measurable_fossilPgf _ _ _ _ _ _ _) (fun s hs => ?_) (measurable_bdsrFossPgf hp z y)
    (fun s => by
      rw [abs_of_nonneg (bdsrFossPgf_nonneg hp z y s)]; exact bdsrFossPgf_le_one hp hz1.le hy1 s)
    (fun h hh => ?_) hh
  · refine (hasDerivAt_fossilPgf hl hpsi hz1 hry hs).congr_deriv ?_
    unfold bdsRate
    ring
  · rw [fossilPgf_zero hl hpsi hz1]
    exact bdsrFossPgf_eq hp hz0 hz1.le hy0 hy1 hh

end PhyloLean
