import PhyloLean.BirthDeath.Forward.ProcessSA
import PhyloLean.BirthDeath.Forward.SampleCount

/-!
# The number of samples with removal probability `r`: its generating function

Let `N` be the number of samples, sampled ancestors included, left by the birth-death-sampling
process with removal probability `r` (`ProcessSA`) started from one lineage at height `h`, and
`G(z, h) = E[z^N]`. By the first step (`bdsrStep_bdsrLaw`), for `z ∈ [0, 1]`,

  `G(z, h) = (1 - ρ + ρ z) e^{-R h} + ∫₀ʰ e^{-R (h - y)} (λ G² + ψ (1 - r) z G + μ + r ψ z) dy`,

`R = λ + μ + ψ`: a birth gives the product of its daughters, a death nothing, a sampling with
removal one sample and a sampling without removal one sample and the continuing lineage. The
linear term `ψ (1 - r) z G` is new: for `r < 1` this is not the equation of `p₀` at any parameters
with total rate `R`. It is the integral form of the backward equation
`G' = λ G² + (ψ (1 - r) z - R) G + μ + r ψ z`, whose solution with `G(z, 0) = 1 - ρ + ρ z` is
`sampleCountPgf` (`hasDerivAt_sampleCountPgf`): `p₀` at the substituted parameters
`(λ, μ + r ψ z, ψ (1 - z), ρ (1 - z))`, of total rate `R - (1 - r) ψ z`. So the uniqueness lemma
is generalised to an integrand with a linear term (`eq_of_eq_integral_riccati`: a bounded
measurable solution of the integral form of a Riccati equation is the differentiable solution),
and

  **`E[z^N] = p₀(h; λ, μ + r ψ z, ψ (1 - z), ρ (1 - z))`** (`bdsrPgf_eq_sampleCountPgf`).

At `z = 0` this is `p₀(h; λ, μ, ψ, ρ)` whatever `r` (`bdsrExt_eq_bdsP0`): the probability of no
sample does not depend on `r`, since a lineage that is sampled has a sample either way.

As in `SampleCount`, `P(N = n)` are the only bounded coefficients of a power series with this sum
on `(0, 1)` (`bdsrProb_count_eq_of_hasSum`), and two independent lineages at a root at `R` both
leave samples, `n` in all, with probability the coefficient of `zⁿ` in `(G(z, R) - p₀(R))²`
(`hasSum_bdsrRoot_count_closed`): **the normaliser of the law given the root age and the number of samples for the fossilized birth-death
process** (`r = 0`) and for every `r`.

| Object | Meaning |
|---|---|
| `bdsrPgfE hp z h`, `bdsrPgf hp z h` | **`E[z^N]`, `N` the number of samples from a lineage at height `h`** |
| `bdsrExtE hp h`, `bdsrExt hp h` | the probability of no sample |
| `bdsrProb hp S h` | the probability of `S`, as a real number |
| `bdsrRootE hp S y`, `bdsrRoot hp S y` | `(P_y ⊗ P_y)(join_y⁻¹ S ∩ both)` |

| Theorem | Statement |
|---|---|
| `lintegral_bdsrStep`, `lintegral_bdsrEvent` | integrals against the first-step operator |
| `bdsrPgfE_eq`, `bdsrPgf_eq` | the first-step equation of the generating function, with its linear term |
| `integral_riccati` | a solution of `P' = a P² + (b - R) P + c` satisfies the integral form |
| `eq_of_eq_integral_riccati` | **a bounded measurable solution of the integral form is that solution** |
| `bdsrPgf_eq_sampleCountPgf` | **`E[z^N] = p₀(h; λ, μ + r ψ z, ψ (1 - z), ρ (1 - z))`** for `λ, ψ > 0`, `z ∈ [0, 1)` |
| `bdsrExt_eq_bdsP0` | the probability of no sample is `p₀(h)`, for every `r` |
| `bdsrPgf_one_eq` | at `r = 1` the generating function is `bdsPgf` |
| `hasSum_bdsrPgf` | **`G(z, h) = ∑ₙ P(N = n) zⁿ`** |
| `bdsrProb_count_eq_of_hasSum` | **`P(N = n)` are the Taylor coefficients of the closed form** |
| `hasSum_bdsrRoot_count` | `∑ₙ P(n samples, both sampled; root at R) zⁿ = (G(z, R) - p₀(R))²` |
| `hasSum_bdsrRoot_count_closed` | **the same in closed form: `[zⁿ] (sampleCountPgf r z R - p₀(R))²`** |
| `hasSum_bdsrRoot_count_one` | `∑ₙ P(n samples, both sampled; root at R) = (1 - p₀(R))²` |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-! ### Integrals against the first step -/

/-- Integrals against an event: birth, death, sampling with or without removal. -/
theorem lintegral_bdsrEvent (K : Kernel ℝ Planar) [IsFiniteKernel K] (y : ℝ) (f : Planar → ℝ≥0∞) :
    ∫⁻ a, f a ∂bdsrEvent lam mu psi r K y =
      ENNReal.ofReal (lam / bdsRate lam mu psi) * ∫⁻ a, f a ∂bdsBirth K y +
        ENNReal.ofReal (mu / bdsRate lam mu psi) * f Planar.empty +
        ENNReal.ofReal (psi * r / bdsRate lam mu psi) * f (Planar.tip y) +
        ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) * ∫⁻ a, f a ∂bdsrSample K y := by
  simp only [bdsrEvent, FunLike.coe_add, Pi.add_apply, Kernel.scale_apply, Kernel.const_apply,
    Kernel.deterministic_apply, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul]

/-- **Integrals against the first-step operator.** -/
theorem lintegral_bdsrStep (K : Kernel ℝ Planar) [IsFiniteKernel K] (h : ℝ) {f : Planar → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ a, f a ∂bdsrStep lam mu psi rho r K h = ∫⁻ u, (if u < h then
        ∫⁻ a, f a ∂bdsrEvent lam mu psi r K (h - u) else ∫⁻ a, f a ∂bdsPresent rho)
      ∂expMeasure (bdsRate lam mu psi) := by
  rw [bdsrStep, Kernel.lintegral_map _ measurable_snd _ hf,
    Kernel.lintegral_compProd _ _ _ (f := fun p => f p.2) (hf.comp measurable_snd),
    Kernel.const_apply]
  refine lintegral_congr fun u => ?_
  simp only [bdsrAfter, Kernel.piecewise_apply, mem_ofPred_eq, Kernel.comap_apply,
    Kernel.const_apply]
  split_ifs <;> rfl

theorem lintegral_pow_count_sample (K : Kernel ℝ Planar) [IsFiniteKernel K] (c : ℝ≥0∞) (y : ℝ) :
    ∫⁻ a, c ^ a.count ∂bdsrSample K y = c * ∫⁻ a, c ^ a.count ∂K y := by
  rw [bdsrSample_eq_map, lintegral_map (measurable_pow_count c) (Planar.measurable_sa_right y)]
  simp_rw [Planar.count_sa, pow_succ]
  rw [lintegral_mul_const _ (measurable_pow_count c), mul_comm]

/-! ### The generating function and its first-step equation -/

variable (hp : BdsrParams lam mu psi rho r)

/-- **The probability generating function `E[z^N]`** of the number `N` of samples, sampled ancestors
included, left by a lineage at height `h`, in `ℝ≥0∞`. -/
noncomputable def bdsrPgfE (z h : ℝ) : ℝ≥0∞ := ∫⁻ a, ENNReal.ofReal z ^ a.count ∂bdsrLaw hp h

/-- The first step for the generating function. -/
theorem bdsrPgfE_eq (z h : ℝ) :
    bdsrPgfE hp z h = ∫⁻ u, (if u < h then
        ENNReal.ofReal (lam / bdsRate lam mu psi) * bdsrPgfE hp z (h - u) ^ 2 +
          ENNReal.ofReal (mu / bdsRate lam mu psi) +
          ENNReal.ofReal (psi * r / bdsRate lam mu psi) * ENNReal.ofReal z +
          ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) *
            (ENNReal.ofReal z * bdsrPgfE hp z (h - u))
      else ENNReal.ofReal rho * ENNReal.ofReal z + ENNReal.ofReal (1 - rho))
      ∂expMeasure (bdsRate lam mu psi) := by
  unfold bdsrPgfE
  conv_lhs => rw [← bdsrStep_bdsrLaw hp]
  rw [lintegral_bdsrStep _ h (measurable_pow_count _)]
  refine lintegral_congr fun u => ?_
  split_ifs
  · rw [lintegral_bdsrEvent, lintegral_pow_count_birth, lintegral_pow_count_sample]
    simp only [Planar.count_empty, Planar.count_tip, pow_zero, pow_one, mul_one]
  · simp only [bdsPresent, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      Planar.count_empty, Planar.count_tip, pow_zero, pow_one, mul_one, smul_eq_mul]

/-- **The probability generating function `E[z^N]`**, as a real number. -/
noncomputable def bdsrPgf (z h : ℝ) : ℝ := (bdsrPgfE hp z h).toReal

theorem bdsrPgfE_le_one {z : ℝ} (hz1 : z ≤ 1) (h : ℝ) : bdsrPgfE hp z h ≤ 1 := by
  calc bdsrPgfE hp z h ≤ ∫⁻ _, 1 ∂bdsrLaw hp h :=
        lintegral_mono fun a => pow_le_one₀ bot_le (ENNReal.ofReal_le_one.2 hz1)
    _ = 1 := by simp

theorem ofReal_bdsrPgf {z : ℝ} (hz1 : z ≤ 1) (h : ℝ) :
    ENNReal.ofReal (bdsrPgf hp z h) = bdsrPgfE hp z h :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsrPgfE_le_one hp hz1 h))

theorem bdsrPgf_nonneg (z h : ℝ) : 0 ≤ bdsrPgf hp z h := ENNReal.toReal_nonneg

theorem bdsrPgf_le_one {z : ℝ} (hz1 : z ≤ 1) (h : ℝ) : bdsrPgf hp z h ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact bdsrPgfE_le_one hp hz1 h)

theorem measurable_bdsrPgf (z : ℝ) : Measurable (bdsrPgf hp z) :=
  (Measurable.lintegral_kernel (κ := bdsrLaw hp) (measurable_pow_count _)).ennreal_toReal

/-- **The first-step equation of the generating function**, with total rate `R = λ + μ + ψ`:
`G(h) = (1 - ρ + ρ z) e^{-R h} + ∫₀ʰ e^{-R (h - y)} (λ G² + ψ (1 - r) z G + μ + r ψ z) dy`. -/
theorem bdsrPgf_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {h : ℝ} (hh : 0 ≤ h) :
    bdsrPgf hp z h = (1 - rho + rho * z) * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, exp (-(bdsRate lam mu psi * (h - y))) *
        (lam * bdsrPgf hp z y ^ 2 + psi * (1 - r) * z * bdsrPgf hp z y + (mu + r * psi * z)) := by
  have hR := hp.rate_pos
  have e := bdsrPgfE_eq hp z h
  set R := bdsRate lam mu psi with hR_def
  have hr0 := hp.r_nonneg
  have hr1 : 0 ≤ 1 - r := sub_nonneg.2 hp.r_le_one
  have hl := div_nonneg hp.lam_nonneg hR.le
  have hm := div_nonneg hp.mu_nonneg hR.le
  have hs := div_nonneg (mul_nonneg hp.psi_nonneg hr0) hR.le
  have hs' := div_nonneg (mul_nonneg hp.psi_nonneg hr1) hR.le
  set f : ℝ → ℝ := fun x => lam / R * x ^ 2 + mu / R + psi * r / R * z + psi * (1 - r) / R * (z * x)
    with hf
  have h1 : 0 ≤ 1 - rho + rho * z := by
    have := hp.rho_le_one; have := hp.rho_nonneg; nlinarith
  have hpt : ∀ u, (if u < h then
        ENNReal.ofReal (lam / R) * bdsrPgfE hp z (h - u) ^ 2 + ENNReal.ofReal (mu / R) +
          ENNReal.ofReal (psi * r / R) * ENNReal.ofReal z +
          ENNReal.ofReal (psi * (1 - r) / R) * (ENNReal.ofReal z * bdsrPgfE hp z (h - u))
      else ENNReal.ofReal rho * ENNReal.ofReal z + ENNReal.ofReal (1 - rho))
      = (if u < h then ENNReal.ofReal (f (bdsrPgf hp z (h - u)))
          else ENNReal.ofReal (1 - rho + rho * z)) := by
    intro u
    have hG := bdsrPgf_nonneg hp z (h - u)
    split_ifs
    · rw [← ofReal_bdsrPgf hp hz1, ← ENNReal.ofReal_pow hG, ← ENNReal.ofReal_mul hl,
        ← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_mul hz0, ← ENNReal.ofReal_mul hs',
        ← ENNReal.ofReal_add (by positivity) hm, ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    · rw [← ENNReal.ofReal_mul hp.rho_nonneg, ← ENNReal.ofReal_add (mul_nonneg hp.rho_nonneg hz0)
        (by linarith [hp.rho_le_one])]
      congr 1
      ring
  simp_rw [hpt] at e
  have hf0 : ∀ y, 0 ≤ f (bdsrPgf hp z y) := fun y => by
    have := bdsrPgf_nonneg hp z y; simp only [hf]; positivity
  rw [lintegral_firstStep (M := lam / R + mu / R + psi * r / R * z + psi * (1 - r) / R * z)
    hR hh (by
      simp only [hf]
      exact ((((measurable_bdsrPgf hp z).pow_const 2).const_mul _).add_const _).add_const _
        |>.add ((measurable_bdsrPgf hp z).const_mul _ |>.const_mul _)) hf0
    (fun y _ => by
      simp only [hf]
      have := bdsrPgf_nonneg hp z y; have := bdsrPgf_le_one hp hz1 y
      have hsq : bdsrPgf hp z y ^ 2 ≤ 1 := pow_le_one₀ (by assumption) (by assumption)
      have hzx : z * bdsrPgf hp z y ≤ z := mul_le_of_le_one_right hz0 (by assumption)
      gcongr
      · calc lam / R * bdsrPgf hp z y ^ 2 ≤ lam / R * 1 := by gcongr
          _ = lam / R := mul_one _) h1] at e
  rw [bdsrPgf, e, ENNReal.toReal_ofReal (add_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hh fun y _ => by have := hf0 y; positivity))]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [hf]
  field_simp
  ring

/-! ### A Riccati equation in integral form has one bounded solution -/

/-- **A solution of a Riccati equation satisfies its integral form**: if `P' = a P² + (b - R) P + c`
on `[0, ∞)`, then `P h = P 0 e^{-R h} + ∫₀ʰ e^{-R (h - y)} (a P² + b P + c) dy`. -/
theorem integral_riccati {R a b c : ℝ} {P : ℝ → ℝ}
    (hP : ∀ y, 0 ≤ y → HasDerivAt P (a * P y ^ 2 + (b - R) * P y + c) y) {h : ℝ} (hh : 0 ≤ h) :
    P h = P 0 * exp (-(R * h)) +
      ∫ y in (0 : ℝ)..h, exp (-(R * (h - y))) * (a * P y ^ 2 + b * P y + c) := by
  have hmem : ∀ y ∈ uIcc 0 h, 0 ≤ y := fun y hy => by rw [uIcc_of_le hh] at hy; exact hy.1
  have hF : ∀ y ∈ uIcc 0 h, HasDerivAt (fun y => exp (-(R * (h - y))) * P y)
      (exp (-(R * (h - y))) * (a * P y ^ 2 + b * P y + c)) y := by
    intro y hy
    have he : HasDerivAt (fun y => exp (-(R * (h - y)))) (exp (-(R * (h - y))) * R) y := by
      have := ((((hasDerivAt_id y).const_sub h).const_mul R).neg).exp
      simpa using this
    convert he.mul (hP y (hmem y hy)) using 1
    ring
  have hcont : ContinuousOn P (uIcc 0 h) := fun y hy =>
    (hP y (hmem y hy)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun y => exp (-(R * (h - y))) * (a * P y ^ 2 + b * P y + c))
      volume 0 h := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (by fun_prop : Continuous fun y => exp (-(R * (h - y)))).continuousOn.mul
      (((continuousOn_const.mul (hcont.pow 2)).add (continuousOn_const.mul hcont)).add
        continuousOn_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [sub_self, mul_zero, neg_zero, exp_zero, one_mul, sub_zero]
  ring

/-- **Uniqueness for the integral form of a Riccati equation**: let `P` be measurable with
`P' = a P² + (b - R) P + c` on `[0, ∞)`, `R ≥ 0`. A bounded measurable `p` with
`p h = P 0 e^{-R h} + ∫₀ʰ e^{-R (h - y)} (a p² + b p + c) dy` for `h ≥ 0` is `P` on `[0, ∞)`. This
generalises `eq_bdsP0_of_eq_integral`, whose integrand has no linear term. -/
theorem eq_of_eq_integral_riccati {R a b c B : ℝ} (hR : 0 ≤ R) {P p : ℝ → ℝ}
    (hPm : Measurable P) (hP : ∀ y, 0 ≤ y → HasDerivAt P (a * P y ^ 2 + (b - R) * P y + c) y)
    (hpm : Measurable p) (hpB : ∀ y, |p y| ≤ B)
    (hpeq : ∀ h, 0 ≤ h → p h = P 0 * exp (-(R * h)) +
      ∫ y in (0 : ℝ)..h, exp (-(R * (h - y))) * (a * p y ^ 2 + b * p y + c))
    {H : ℝ} (hH : 0 ≤ H) : p H = P H := by
  have hPc : ContinuousOn P (Icc 0 H) := fun y hy =>
    (hP y hy.1).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hPc
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hpB 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hH⟩)
  set d := fun y => p y - P y
  have hdm : Measurable d := hpm.sub hPm
  have hPM : ∀ y ∈ Icc 0 H, |P y| ≤ M := fun y hy => by
    have := hM y hy; rwa [Real.norm_eq_abs] at this
  have hdC : ∀ y ∈ Icc 0 H, |d y| ≤ B + M := fun y hy =>
    (abs_sub _ _).trans (add_le_add (hpB y) (hPM y hy))
  set K := |a| * (B + M) + |b|
  have hK : 0 ≤ K := by positivity
  have he1 : ∀ {h y : ℝ}, y ≤ h → exp (-(R * (h - y))) ≤ 1 := fun hy =>
    exp_le_one_iff.2 (by nlinarith [sub_nonneg.2 hy])
  have key : ∀ h ∈ Icc 0 H, |d h| ≤ K * ∫ y in (0 : ℝ)..h, |d y| := by
    intro h hh
    have hsub : ∀ y ∈ Icc 0 h, y ∈ Icc 0 H := fun y hy => ⟨hy.1, hy.2.trans hh.2⟩
    have hm : ∀ {q : ℝ → ℝ}, Measurable q →
        Measurable fun y => exp (-(R * (h - y))) * (a * q y ^ 2 + b * q y + c) := fun hq =>
      (by fun_prop : Measurable fun y => exp (-(R * (h - y)))).mul
        (((hq.pow_const 2).const_mul a).add (hq.const_mul b) |>.add_const c)
    have hbd : ∀ {q : ℝ → ℝ} {D : ℝ}, (∀ y ∈ Icc 0 h, |q y| ≤ D) → ∀ y ∈ Icc 0 h,
        |exp (-(R * (h - y))) * (a * q y ^ 2 + b * q y + c)| ≤ |a| * D ^ 2 + |b| * D + |c| := by
      intro q D hq y hy
      have hD := (abs_nonneg _).trans (hq y hy)
      rw [abs_mul, abs_of_pos (exp_pos _)]
      calc exp (-(R * (h - y))) * |a * q y ^ 2 + b * q y + c|
          ≤ 1 * (|a| * D ^ 2 + |b| * D + |c|) := by
            gcongr
            · exact he1 hy.2
            · calc |a * q y ^ 2 + b * q y + c| ≤ |a * q y ^ 2| + |b * q y| + |c| :=
                    abs_add_three _ _ _
                _ = |a| * |q y| ^ 2 + |b| * |q y| + |c| := by
                    rw [abs_mul, abs_mul, abs_pow]
                _ ≤ |a| * D ^ 2 + |b| * D + |c| := by
                    gcongr <;> exact hq y hy
        _ = _ := one_mul _
    have hi1 := intervalIntegrable_of_bound (hm hpm) hh.1 (hbd (fun y _ => hpB y))
    have hi2 := intervalIntegrable_of_bound (hm hPm) hh.1 (hbd (fun y hy => hPM y (hsub y hy)))
    have hdh : d h = ∫ y in (0 : ℝ)..h, exp (-(R * (h - y))) * (a * (p y + P y) + b) * d y := by
      show p h - P h = _
      rw [hpeq h hh.1, integral_riccati hP hh.1, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [d]
      ring
    have hpt : ∀ y ∈ Icc 0 h, |exp (-(R * (h - y))) * (a * (p y + P y) + b) * d y| ≤ K * |d y| := by
      intro y hy
      rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
      have hab : |a * (p y + P y) + b| ≤ K :=
        calc |a * (p y + P y) + b| ≤ |a| * (|p y| + |P y|) + |b| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul]
              gcongr
              exact abs_add_le _ _
          _ ≤ K := by
              have := hpB y; have := hPM y (hsub y hy)
              show _ ≤ |a| * (B + M) + |b|
              gcongr
      calc exp (-(R * (h - y))) * |a * (p y + P y) + b| * |d y| ≤ 1 * K * |d y| := by
            gcongr
            exact he1 hy.2
        _ = _ := by ring
    rw [hdh]
    refine (intervalIntegral.abs_integral_le_integral_abs hh.1).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hh.1 ?_ ?_ hpt
    · refine (intervalIntegrable_of_bound (C := K * (B + M))
        (((by fun_prop : Measurable fun y => exp (-(R * (h - y)))).mul
          (((hpm.add hPm).const_mul a).add_const b)).mul hdm) hh.1 fun y hy => ?_).abs
      exact (hpt y hy).trans (mul_le_mul_of_nonneg_left (hdC y (hsub y hy)) hK)
    · exact (intervalIntegrable_of_bound hdm.abs hh.1 fun y hy => by
        rw [abs_abs]; exact hdC y (hsub y hy)).const_mul _
  have := eq_zero_of_abs_le_integral (fun h hh => intervalIntegrable_of_bound hdm hh.1
    fun y hy => hdC y ⟨hy.1, hy.2.trans hh.2⟩) hK hdC key H ⟨hH, le_rfl⟩
  exact sub_eq_zero.1 this

/-! ### The closed form -/

/-- **The generating function of the number of samples, with removal probability `r`, is `p₀` at
the substituted parameters**: `E[z^N] = p₀(h; λ, μ + r ψ z, ψ (1 - z), ρ (1 - z))`
(`sampleCountPgf`), for `λ > 0`, `ψ > 0`, `z ∈ [0, 1)` and `h ≥ 0`. At `r = 0` this is the
fossilized birth-death process. -/
theorem bdsrPgf_eq_sampleCountPgf (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) {h : ℝ} (hh : 0 ≤ h) :
    bdsrPgf hp z h = sampleCountPgf lam mu psi rho r z h := by
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  have hc1 : bdsC1 lam (mu + r * psi * z) (psi * (1 - z)) ≠ 0 := (bdsC1_pos hl hpsi').ne'
  have h0 := sampleCountPgf_zero (rho := rho) (r := r) hl.ne' hc1
  refine eq_of_eq_integral_riccati (P := sampleCountPgf lam mu psi rho r z)
    (R := bdsRate lam mu psi) (a := lam)
    (b := psi * (1 - r) * z) (c := mu + r * psi * z) (B := 1) hp.rate_pos.le
    measurable_bdsP0 (fun y hy => ?_) (measurable_bdsrPgf hp z)
    (fun y => by rw [abs_of_nonneg (bdsrPgf_nonneg hp z y)]; exact bdsrPgf_le_one hp hz1.le y)
    (fun h hh => ?_) hh
  · refine (hasDerivAt_sampleCountPgf (mul_nonneg hl.le hpsi'.le) hl.ne'
      (sampleCountPgf_B_pos hl hpsi hz1 hp.rho_nonneg hy).ne').congr_deriv ?_
    unfold bdsRate sampleCountPgf
    ring
  · rw [show sampleCountPgf lam mu psi rho r z 0 = 1 - rho + rho * z from h0]
    exact bdsrPgf_eq hp hz0 hz1.le hh

/-! ### No sample -/

/-- The probability that a lineage at height `h` has no sampled descendant, in `ℝ≥0∞`. -/
noncomputable def bdsrExtE (h : ℝ) : ℝ≥0∞ := bdsrLaw hp h Planar.noSample

/-- The probability that a lineage at height `h` has no sampled descendant. -/
noncomputable def bdsrExt (h : ℝ) : ℝ := (bdsrExtE hp h).toReal

theorem bdsrExtE_le_one (h : ℝ) : bdsrExtE hp h ≤ 1 := prob_le_one

/-- At `z = 0` the generating function is the probability of no sample. -/
theorem bdsrPgf_zero (h : ℝ) : bdsrPgf hp 0 h = bdsrExt hp h := by
  have : (fun a : Planar => ENNReal.ofReal 0 ^ a.count) = Planar.noSample.indicator 1 := by
    funext a
    by_cases ha : a.count = 0
    · simp [ha, Planar.noSample]
    · simp [ha, Planar.noSample, zero_pow ha]
  rw [bdsrPgf, bdsrPgfE, this, lintegral_indicator_one Planar.measurableSet_noSample]
  rfl

/-- At `z = 1` the generating function is `1`. -/
theorem bdsrPgf_one (h : ℝ) : bdsrPgf hp 1 h = 1 := by
  simp [bdsrPgf, bdsrPgfE]

/-- **The probability of no sample is Stadler's `p₀(h)`, whatever the removal probability `r`.** -/
theorem bdsrExt_eq_bdsP0 (hl : 0 < lam) (hpsi : 0 < psi) {h : ℝ} (hh : 0 ≤ h) :
    bdsrExt hp h = bdsP0 lam mu psi rho h := by
  rw [← bdsrPgf_zero, bdsrPgf_eq_sampleCountPgf hp hl hpsi le_rfl zero_lt_one hh, sampleCountPgf]
  simp

/-- At `r = 1` the generating function is that of the process with removal, `bdsPgf`. -/
theorem bdsrPgf_one_eq (hp : BdsrParams lam mu psi rho 1) (z h : ℝ) :
    bdsrPgf hp z h = bdsPgf hp.toBdsParams z h := by
  rw [bdsrPgf, bdsrPgfE, bdsrLaw_one]
  rfl

/-! ### The distribution of the number of samples -/

/-- The probability of `S`, as a real number. -/
noncomputable def bdsrProb (S : Set Planar) (h : ℝ) : ℝ := (bdsrLaw hp h S).toReal

theorem bdsrProb_nonneg (S : Set Planar) (h : ℝ) : 0 ≤ bdsrProb hp S h := ENNReal.toReal_nonneg

theorem bdsrProb_le_one (S : Set Planar) (h : ℝ) : bdsrProb hp S h ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

theorem bdsrPgfE_eq_tsum (z h : ℝ) :
    bdsrPgfE hp z h = ∑' n, ENNReal.ofReal z ^ n * bdsrLaw hp h {a : Planar | a.count = n} :=
  lintegral_comp_nat _ measurable_fst (fun n => ENNReal.ofReal z ^ n)

/-- **The generating function is the power series of the distribution of the number of samples**:
`E[z^N] = ∑ₙ P(N = n) zⁿ` for `z ∈ [0, 1]`. -/
theorem hasSum_bdsrPgf {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h : ℝ) :
    HasSum (fun n => bdsrProb hp {a : Planar | a.count = n} h * z ^ n) (bdsrPgf hp z h) := by
  have e := bdsrPgfE_eq_tsum hp z h
  have hfin : ∑' n, ENNReal.ofReal z ^ n * bdsrLaw hp h {a : Planar | a.count = n} ≠ ∞ :=
    e ▸ ne_top_of_le_ne_top ENNReal.one_ne_top (bdsrPgfE_le_one hp hz1 h)
  rw [bdsrPgf, e]
  exact hasSum_toReal_pow hz0 hfin

/-- **The distribution of the number of samples is determined by the closed form**: the
probabilities `P(N = n)` are the unique bounded coefficients of a power series whose sum on `(0, 1)`
is `p₀(h; λ, μ + r ψ z, ψ (1 - z), ρ (1 - z))`, the Taylor coefficients of the closed form in `z`
at `0`. -/
theorem bdsrProb_count_eq_of_hasSum (hl : 0 < lam) (hpsi : 0 < psi) {h : ℝ} (hh : 0 ≤ h)
    {q : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |q n| ≤ C)
    (hq : ∀ z ∈ Ioo (0 : ℝ) 1, HasSum (fun n => q n * z ^ n)
      (sampleCountPgf lam mu psi rho r z h)) (n : ℕ) :
    q n = bdsrProb hp {a : Planar | a.count = n} h := by
  have hd := eq_zero_of_hasSum_pow (d := fun n => q n - bdsrProb hp {a : Planar | a.count = n} h)
    (C := C + 1) (fun n => by
      have h0 := bdsrProb_nonneg hp {a : Planar | a.count = n} h
      have h1 := bdsrProb_le_one hp {a : Planar | a.count = n} h
      calc |q n - _| ≤ |q n| + |bdsrProb hp {a : Planar | a.count = n} h| := abs_sub _ _
        _ ≤ C + 1 := by rw [abs_of_nonneg h0]; linarith [hC n])
    (fun z hz => by
      have h1 := hq z hz
      rw [← bdsrPgf_eq_sampleCountPgf hp hl hpsi hz.1.le hz.2 hh] at h1
      simpa [sub_mul] using h1.sub (hasSum_bdsrPgf hp hz.1.le hz.2.le h))
  exact sub_eq_zero.1 (congrFun hd n)

/-! ### Two lineages at the root -/

/-- `(P_y ⊗ P_y)(join_y⁻¹ S ∩ both)`: the two daughters of a birth at `y` both leave samples, and
the joined outcome is in `S`. -/
noncomputable def bdsrRootE (S : Set Planar) (y : ℝ) : ℝ≥0∞ :=
  ((bdsrLaw hp y).prod (bdsrLaw hp y)) ((fun z : Planar × Planar => Planar.join y z.1 z.2) ⁻¹' S ∩
    Planar.both)

/-- `(P_y ⊗ P_y)(join_y⁻¹ S ∩ both)`, as a real number. -/
noncomputable def bdsrRoot (S : Set Planar) (y : ℝ) : ℝ := (bdsrRootE hp S y).toReal

/-- `E[z^N; N ≥ 1]`: the generating function restricted to outcomes with a sample. -/
noncomputable def bdsrPgfSampledE (z h : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, Planar.noSampleᶜ.indicator (fun a : Planar => ENNReal.ofReal z ^ a.count) a ∂bdsrLaw hp h

theorem bdsrPgfE_eq_add (z h : ℝ) :
    bdsrPgfE hp z h = bdsrPgfSampledE hp z h + bdsrExtE hp h := by
  have hs := Planar.measurableSet_noSample
  rw [bdsrPgfE, bdsrPgfSampledE, lintegral_indicator hs.compl, bdsrExtE,
    ← lintegral_add_compl _ hs, add_comm]
  congr 1
  rw [← lintegral_indicator_one hs, lintegral_indicator hs]
  refine setLIntegral_congr_fun hs fun a ha => ?_
  simp only [Set.mem_ofPred_eq, Planar.noSample] at ha
  simp [ha]

theorem bdsrPgf_sub_bdsrExt {z : ℝ} (hz1 : z ≤ 1) (h : ℝ) :
    bdsrPgf hp z h - bdsrExt hp h = (bdsrPgfSampledE hp z h).toReal := by
  have hle : bdsrPgfSampledE hp z h ≤ 1 :=
    (le_self_add.trans (bdsrPgfE_eq_add hp z h).symm.le).trans (bdsrPgfE_le_one hp hz1 h)
  rw [bdsrPgf, bdsrExt, bdsrPgfE_eq_add, ENNReal.toReal_add
    (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsrExtE_le_one hp h)), add_sub_cancel_right]

/-- **Two lineages at the root, as a generating function**: the probability that two independent
lineages at height `R` both leave samples, `n` in all, has generating function `(E[z^N] - p₀)²`. -/
theorem tsum_bdsrRootE_count (z R : ℝ) :
    ∑' n, ENNReal.ofReal z ^ n * bdsrRootE hp {a : Planar | a.count = n} R
      = bdsrPgfSampledE hp z R ^ 2 := by
  set ν := (bdsrLaw hp R).prod (bdsrLaw hp R)
  have hf : Measurable fun x : Planar × Planar => x.1.count + x.2.count :=
    (measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)
  have e1 := lintegral_comp_nat (ν.restrict Planar.both) hf (fun n => ENNReal.ofReal z ^ n)
  simp_rw [Measure.restrict_apply' Planar.measurableSet_both] at e1
  have e2 : ∀ n, bdsrRootE hp {a : Planar | a.count = n} R
      = ν ((fun x : Planar × Planar => x.1.count + x.2.count) ⁻¹' {n} ∩ Planar.both) := by
    intro n
    rw [bdsrRootE, join_preimage_count_inter_both, inter_comm]
  simp_rw [e2, ← e1]
  set g := fun a : Planar =>
    Planar.noSampleᶜ.indicator (fun a : Planar => ENNReal.ofReal z ^ a.count) a
  have hg : Measurable g :=
    (measurable_pow_count _).indicator Planar.measurableSet_noSample.compl
  have hpt : ∀ x : Planar × Planar, Planar.both.indicator
      (fun x : Planar × Planar => ENNReal.ofReal z ^ (x.1.count + x.2.count)) x
        = g x.1 * g x.2 := by
    rintro ⟨a, b⟩
    by_cases ha : a.count = 0 <;> by_cases hb : b.count = 0 <;>
      simp [g, Planar.both, Planar.noSample, ha, hb, pow_add]
  rw [← lintegral_indicator Planar.measurableSet_both]
  simp_rw [hpt]
  rw [lintegral_prod_mul hg.aemeasurable hg.aemeasurable, sq]
  rfl

/-- **The normaliser at the root**: the probability that two independent lineages at height `R`
both leave samples, `n` in all, is the coefficient of `zⁿ` in `(E[z^N] - p₀(R))²`. -/
theorem hasSum_bdsrRoot_count {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (R : ℝ) :
    HasSum (fun n => bdsrRoot hp {a : Planar | a.count = n} R * z ^ n)
      ((bdsrPgf hp z R - bdsrExt hp R) ^ 2) := by
  have hle : bdsrPgfSampledE hp z R ≤ 1 :=
    (le_self_add.trans (bdsrPgfE_eq_add hp z R).symm.le).trans (bdsrPgfE_le_one hp hz1 R)
  have hfin : ∑' n, ENNReal.ofReal z ^ n * bdsrRootE hp {a : Planar | a.count = n} R ≠ ∞ := by
    rw [tsum_bdsrRootE_count]
    exact ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
  have := hasSum_toReal_pow hz0 hfin
  rwa [tsum_bdsrRootE_count, ENNReal.toReal_pow, ← bdsrPgf_sub_bdsrExt hp hz1] at this

/-- **The normaliser at the root, in closed form, for removal probability `r`** (`r = 0`: the
fossilized birth-death process): for `λ > 0`, `ψ > 0`, `z ∈ [0, 1)`,
`∑ₙ P(n samples, both sampled | root at R) zⁿ
  = (p₀(R; λ, μ + r ψ z, ψ (1 - z), ρ (1 - z)) - p₀(R; λ, μ, ψ, ρ))²`. -/
theorem hasSum_bdsrRoot_count_closed (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) {R : ℝ} (hR : 0 ≤ R) :
    HasSum (fun n => bdsrRoot hp {a : Planar | a.count = n} R * z ^ n)
      ((sampleCountPgf lam mu psi rho r z R - bdsP0 lam mu psi rho R) ^ 2) := by
  have h := hasSum_bdsrRoot_count hp hz0 hz1.le R
  rwa [bdsrPgf_eq_sampleCountPgf hp hl hpsi hz0 hz1 hR, bdsrExt_eq_bdsP0 hp hl hpsi hR] at h

/-- Summed over `n`: the probability that both lineages at the root leave samples is
`(1 - p₀(R))²`. -/
theorem hasSum_bdsrRoot_count_one (R : ℝ) :
    HasSum (fun n => bdsrRoot hp {a : Planar | a.count = n} R) ((1 - bdsrExt hp R) ^ 2) := by
  simpa [bdsrPgf_one] using hasSum_bdsrRoot_count hp zero_le_one le_rfl R

end PhyloLean
