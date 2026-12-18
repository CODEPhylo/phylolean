import PhyloLean.BirthDeath.Forward.Root
import PhyloLean.BirthDeath.SampleCountPgf
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The number of samples: its generating function

Let `N` be the number of sampled tips left by the birth-death-sampling process started from one
lineage at height `h` (with removal, `r = 1`), and `G(z, h) = E[z^N]` its probability generating
function. By the first step (`bdsStep_bdsLaw`), for `z ∈ [0, 1]`,

  `G(z, h) = (1 - ρ + ρ z) e^{-r h} + ∫₀ʰ e^{-r (h - y)} (λ G(z, y)² + μ + ψ z) dy`,

since the tips of a birth are those of its two independent daughters (`z^{a + b} = z^a z^b`), a
death leaves none and a sampling leaves one. This is the first-step equation of the probability of
no sampled descendant (`bdsExt_eq`) for the **substituted parameters**

  `(λ, μ + ψ z, ψ (1 - z), ρ (1 - z))`,

which have the same total rate `λ + μ + ψ`. So the uniqueness of its bounded solution
(`eq_bdsP0_of_eq_integral`) gives the closed form

  **`G(z, h) = p₀(h; λ, μ + ψ z, ψ (1 - z), ρ (1 - z))`**.

The probabilistic reading is thinning: mark each sample independently with probability `1 - z`;
then `E[z^N]` is the probability of no marked sample, the marked samples are a sampling process
with rates `ψ (1 - z)` and `ρ (1 - z)`, and an unmarked sampling through time removes the lineage,
like a death. The identity was also checked numerically, against a solution of the differential
equation at complex `z` and against the counts of 200 000 forward simulations.

The distribution of `N` is the sequence of coefficients of `G` as a power series in `z`:
`G(z, h) = ∑ₙ P(N = n) zⁿ` (`hasSum_bdsPgf`), and these are the only bounded coefficients of a
power series whose sum on `(0, 1)` is the closed form (`bdsProb_count_eq_of_hasSum`, by the isolated
zeros of analytic functions). So `P(N = n)` is the `n`-th Taylor coefficient of the closed form in
`z` at `0`. An engine can compute it by evaluating the closed form at `M > n` points on a circle
(the closed form extends to complex `z`) and taking a discrete Fourier transform, with the radius at
the saddle point of `G(ϱ)/ϱⁿ` so that rounding stays small relative to a small coefficient (see
`fossilizedBirthDeath` in `Spec/Bindings.lean`); or by
the triangular system for the coefficients `gₖ(t)` of `G`, from the backward equation,
`gₖ' = λ ∑ⱼ gⱼ gₖ₋ⱼ - (λ + μ + ψ) gₖ + ψ (r δₖ₁ + (1 - r) gₖ₋₁)`, `g₀(0) = 1 - ρ`, `g₁(0) = ρ`,
`gₖ(0) = 0` for `k ≥ 2` (documented here, not proved).

**The root.** Conditioned on the root at height `R`, the two subtrees are independent copies of the
process from `R`, both with a sampled tip (`BirthDeath/Forward/Root`). The probability that they
leave `n` samples in all, `(P_R ⊗ P_R)(join_R⁻¹ {n tips} ∩ both)` (`bdsRoot`), the normaliser of
the law of the tree given the root age and `n`, is the coefficient of `zⁿ` in
`(G(z, R) - p₀(R))²` (`hasSum_bdsRoot_count`, `hasSum_bdsRoot_count_closed`), and summed over `n`
it is `(1 - p₀(R))²` (`hasSum_bdsRoot_count_one`).

| Object | Meaning |
|---|---|
| `bdsPgfE hp z h`, `bdsPgf hp z h` | **`E[z^N]`, `N` the number of sampled tips from a lineage at height `h`** |
| `bdsPgfSampledE hp z h` | `E[z^N; N ≥ 1]` |
| `BdsParams.thin` | the substituted parameters `(λ, μ + ψ z, ψ (1 - z), ρ (1 - z))` are valid for `z ∈ [0, 1]` |

| Theorem | Statement |
|---|---|
| `lintegral_bdsStep`, `lintegral_bdsEvent` | integrals against the first-step operator |
| `bdsPgfE_eq`, `bdsPgf_eq` | the first-step equation of the generating function |
| `bdsPgf_eq_bdsP0` | **`E[z^N] = p₀(h; λ, μ + ψ z, ψ (1 - z), ρ (1 - z))`**, given `c₁ > 0`, `c₂ > -1` there |
| `bdsPgf_eq_bdsP0_of_psi_pos` | the same for `λ > 0`, `ψ > 0` and `z ∈ [0, 1)` |
| `bdsPgf_zero`, `bdsPgf_one` | `G(0, h) = p₀(h)`, `G(1, h) = 1` |
| `bdsPgf_eq_sampleCountPgf` | the same closed form is `sampleCountPgf` at `r = 1` |
| `hasSum_bdsPgf` | **`G(z, h) = ∑ₙ P(N = n) zⁿ`** |
| `eq_zero_of_hasSum_pow` | a power series with bounded coefficients vanishing on `(0, 1)` is zero |
| `bdsProb_count_eq_of_hasSum` | **`P(N = n)` are the coefficients of the closed form** |
| `tsum_bdsRootE_count`, `hasSum_bdsRoot_count` | **`∑ₙ P(n samples, both sampled; root at R) zⁿ = (G(z, R) - p₀(R))²`** |
| `hasSum_bdsRoot_count_closed` | the same with both sides in closed form |
| `hasSum_bdsRoot_count_one` | `∑ₙ P(n samples, both sampled; root at R) = (1 - p₀(R))²` |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho : ℝ}

/-! ### Integrals against the first step -/

theorem measurable_pow_count (c : ℝ≥0∞) : Measurable fun a : Planar => c ^ a.count :=
  (measurable_from_nat (f := fun n : ℕ => c ^ n)).comp measurable_fst

theorem bdsBirth_eq_map (K : Kernel ℝ Planar) [IsFiniteKernel K] (y : ℝ) :
    bdsBirth K y = ((K y).prod (K y)).map fun z : Planar × Planar => Planar.join y z.1 z.2 := by
  ext s hs
  rw [bdsBirth_apply K y hs, Measure.map_apply (Planar.measurable_join_right y) hs]

/-- Integrals against an event: birth, death or sampling. -/
theorem lintegral_bdsEvent (K : Kernel ℝ Planar) [IsFiniteKernel K] (y : ℝ) (f : Planar → ℝ≥0∞) :
    ∫⁻ a, f a ∂bdsEvent lam mu psi K y =
      ENNReal.ofReal (lam / bdsRate lam mu psi) * ∫⁻ a, f a ∂bdsBirth K y +
        ENNReal.ofReal (mu / bdsRate lam mu psi) * f Planar.empty +
        ENNReal.ofReal (psi / bdsRate lam mu psi) * f (Planar.tip y) := by
  simp only [bdsEvent, FunLike.coe_add, Pi.add_apply, Kernel.scale_apply, Kernel.const_apply,
    Kernel.deterministic_apply, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul]

/-- **Integrals against the first-step operator.** -/
theorem lintegral_bdsStep (K : Kernel ℝ Planar) [IsFiniteKernel K] (h : ℝ) {f : Planar → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ a, f a ∂bdsStep lam mu psi rho K h = ∫⁻ u, (if u < h then
        ∫⁻ a, f a ∂bdsEvent lam mu psi K (h - u) else ∫⁻ a, f a ∂bdsPresent rho)
      ∂expMeasure (bdsRate lam mu psi) := by
  rw [bdsStep, Kernel.lintegral_map _ measurable_snd _ hf,
    Kernel.lintegral_compProd _ _ _ (f := fun p => f p.2) (hf.comp measurable_snd), Kernel.const_apply]
  refine lintegral_congr fun u => ?_
  simp only [bdsAfter, Kernel.piecewise_apply, mem_ofPred_eq, Kernel.comap_apply,
    Kernel.const_apply]
  split_ifs <;> rfl

/-! ### The generating function and its first-step equation -/

variable (hp : BdsParams lam mu psi rho)

/-- **The probability generating function `E[z^N]`** of the number `N` of sampled tips left by a
lineage at height `h`, in `ℝ≥0∞`. -/
noncomputable def bdsPgfE (z h : ℝ) : ℝ≥0∞ := ∫⁻ a, ENNReal.ofReal z ^ a.count ∂bdsLaw hp h

theorem lintegral_pow_count_birth (K : Kernel ℝ Planar) [IsFiniteKernel K] (c : ℝ≥0∞) (y : ℝ) :
    ∫⁻ a, c ^ a.count ∂bdsBirth K y = (∫⁻ a, c ^ a.count ∂K y) ^ 2 := by
  rw [bdsBirth_eq_map, lintegral_map (measurable_pow_count c) (Planar.measurable_join_right y)]
  simp_rw [Planar.count_join, pow_add]
  rw [lintegral_prod_mul (measurable_pow_count c).aemeasurable
    (measurable_pow_count c).aemeasurable, sq]

/-- The first step for the generating function. -/
theorem bdsPgfE_eq (z h : ℝ) :
    bdsPgfE hp z h = ∫⁻ u, (if u < h then
        ENNReal.ofReal (lam / bdsRate lam mu psi) * bdsPgfE hp z (h - u) ^ 2 +
          ENNReal.ofReal (mu / bdsRate lam mu psi) +
          ENNReal.ofReal (psi / bdsRate lam mu psi) * ENNReal.ofReal z
      else ENNReal.ofReal rho * ENNReal.ofReal z + ENNReal.ofReal (1 - rho))
      ∂expMeasure (bdsRate lam mu psi) := by
  unfold bdsPgfE
  conv_lhs => rw [← bdsStep_bdsLaw hp]
  rw [lintegral_bdsStep _ h (measurable_pow_count _)]
  refine lintegral_congr fun u => ?_
  split_ifs
  · rw [lintegral_bdsEvent, lintegral_pow_count_birth]
    simp only [Planar.count_empty, Planar.count_tip, pow_zero, pow_one, mul_one]
  · simp only [bdsPresent, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      Planar.count_empty, Planar.count_tip, pow_zero, pow_one, mul_one, smul_eq_mul]

/-- **The probability generating function `E[z^N]`**, as a real number. -/
noncomputable def bdsPgf (z h : ℝ) : ℝ := (bdsPgfE hp z h).toReal

theorem bdsPgfE_le_one {z : ℝ} (hz1 : z ≤ 1) (h : ℝ) : bdsPgfE hp z h ≤ 1 := by
  calc bdsPgfE hp z h ≤ ∫⁻ _, 1 ∂bdsLaw hp h :=
        lintegral_mono fun a => pow_le_one₀ bot_le (ENNReal.ofReal_le_one.2 hz1)
    _ = 1 := by simp

theorem ofReal_bdsPgf {z : ℝ} (hz1 : z ≤ 1) (h : ℝ) :
    ENNReal.ofReal (bdsPgf hp z h) = bdsPgfE hp z h :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsPgfE_le_one hp hz1 h))

theorem bdsPgf_nonneg (z h : ℝ) : 0 ≤ bdsPgf hp z h := ENNReal.toReal_nonneg

theorem bdsPgf_le_one {z : ℝ} (hz1 : z ≤ 1) (h : ℝ) : bdsPgf hp z h ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact bdsPgfE_le_one hp hz1 h)

theorem measurable_bdsPgf (z : ℝ) : Measurable (bdsPgf hp z) :=
  (Measurable.lintegral_kernel (κ := bdsLaw hp) (measurable_pow_count _)).ennreal_toReal

/-! ### The substituted parameters -/

omit hp in
theorem bdsRate_thin (z : ℝ) :
    bdsRate lam (mu + psi * z) (psi * (1 - z)) = bdsRate lam mu psi := by
  unfold bdsRate; ring

include hp in
/-- The substituted parameters `(λ, μ + ψ z, ψ (1 - z), ρ (1 - z))` are valid for `z ∈ [0, 1]`. -/
theorem BdsParams.thin {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    BdsParams lam (mu + psi * z) (psi * (1 - z)) (rho * (1 - z)) where
  lam_nonneg := hp.lam_nonneg
  mu_nonneg := add_nonneg hp.mu_nonneg (mul_nonneg hp.psi_nonneg hz0)
  psi_nonneg := mul_nonneg hp.psi_nonneg (by linarith)
  rate_pos := by rw [bdsRate_thin]; exact hp.rate_pos
  rho_nonneg := mul_nonneg hp.rho_nonneg (by linarith)
  rho_le_one := by nlinarith [hp.rho_nonneg, hp.rho_le_one]

/-- **The first-step equation of the generating function** is that of `p₀` for the substituted
parameters. -/
theorem bdsPgf_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {h : ℝ} (hh : 0 ≤ h) :
    bdsPgf hp z h = (1 - rho * (1 - z)) *
        exp (-(bdsRate lam (mu + psi * z) (psi * (1 - z)) * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam (mu + psi * z) (psi * (1 - z)) *
        exp (-(bdsRate lam (mu + psi * z) (psi * (1 - z)) * (h - y))) *
        extRhs lam (mu + psi * z) (psi * (1 - z)) (bdsPgf hp z y) := by
  have hr := hp.rate_pos
  have hp' := hp.thin hz0 hz1
  simp only [extRhs, bdsRate_thin] at *
  have h1 : 0 ≤ 1 - rho * (1 - z) := by linarith [hp'.rho_le_one]
  have e := bdsPgfE_eq hp z h
  have hpt : ∀ u, (if u < h then
        ENNReal.ofReal (lam / bdsRate lam mu psi) * bdsPgfE hp z (h - u) ^ 2 +
          ENNReal.ofReal (mu / bdsRate lam mu psi) +
          ENNReal.ofReal (psi / bdsRate lam mu psi) * ENNReal.ofReal z
      else ENNReal.ofReal rho * ENNReal.ofReal z + ENNReal.ofReal (1 - rho))
      = (if u < h then ENNReal.ofReal (lam / bdsRate lam mu psi * bdsPgf hp z (h - u) ^ 2 +
            (mu + psi * z) / bdsRate lam mu psi)
          else ENNReal.ofReal (1 - rho * (1 - z))) := by
    intro u
    have hl := div_nonneg hp.lam_nonneg hr.le
    have hm := div_nonneg hp.mu_nonneg hr.le
    have hs := div_nonneg hp.psi_nonneg hr.le
    split_ifs
    · rw [← ofReal_bdsPgf hp hz1, ← ENNReal.ofReal_pow (bdsPgf_nonneg hp z _),
        ← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_add (by positivity) hm,
        ← ENNReal.ofReal_add (by have := bdsPgf_nonneg hp z (h - u); positivity) (by positivity)]
      congr 1
      ring
    · rw [← ENNReal.ofReal_mul hp.rho_nonneg, ← ENNReal.ofReal_add (mul_nonneg hp.rho_nonneg hz0)
        (by linarith [hp.rho_le_one])]
      congr 1
      ring
  simp_rw [hpt] at e
  have hf0 : ∀ y, 0 ≤ lam / bdsRate lam mu psi * bdsPgf hp z y ^ 2 +
      (mu + psi * z) / bdsRate lam mu psi := fun y => by
    have := hp.lam_nonneg; have := hp.mu_nonneg; have := hp.psi_nonneg
    have := bdsPgf_nonneg hp z y; positivity
  rw [lintegral_firstStep (M := lam / bdsRate lam mu psi * 1 + (mu + psi * z) / bdsRate lam mu psi)
    hr hh (((measurable_bdsPgf hp z).pow_const 2).const_mul _ |>.add_const _) hf0
    (fun y _ => by
      have := div_nonneg hp.lam_nonneg hr.le
      have := bdsPgf_nonneg hp z y; have := bdsPgf_le_one hp hz1 y
      gcongr
      nlinarith) h1] at e
  rw [bdsPgf, e, ENNReal.toReal_ofReal (add_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hh fun y _ => by have := hf0 y; positivity))]

/-! ### The closed form -/

/-- **The generating function of the number of samples is `p₀` at the substituted parameters**:
`E[z^N] = p₀(h; λ, μ + ψ z, ψ (1 - z), ρ (1 - z))`, for `z ∈ [0, 1]`, `λ > 0` and `c₁ > 0`,
`c₂ > -1` at the substituted parameters. -/
theorem bdsPgf_eq_bdsP0 (hl : 0 < lam) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hc1 : 0 < bdsC1 lam (mu + psi * z) (psi * (1 - z)))
    (hc2 : -1 < bdsC2 lam (mu + psi * z) (psi * (1 - z)) (rho * (1 - z))) {h : ℝ} (hh : 0 ≤ h) :
    bdsPgf hp z h = bdsP0 lam (mu + psi * z) (psi * (1 - z)) (rho * (1 - z)) h :=
  eq_bdsP0_of_eq_integral (hp.thin hz0 hz1) hl hc1 hc2 (measurable_bdsPgf hp z)
    (bdsPgf_nonneg hp z) (bdsPgf_le_one hp hz1) (fun _ hy => bdsPgf_eq hp hz0 hz1 hy) hh

/-- **`E[z^N] = p₀(h; λ, μ + ψ z, ψ (1 - z), ρ (1 - z))`** for `λ > 0`, `ψ > 0` and `z ∈ [0, 1)`. -/
theorem bdsPgf_eq_bdsP0_of_psi_pos (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) {h : ℝ} (hh : 0 ≤ h) :
    bdsPgf hp z h = bdsP0 lam (mu + psi * z) (psi * (1 - z)) (rho * (1 - z)) h := by
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  exact bdsPgf_eq_bdsP0 hp hl hz0 hz1.le (bdsC1_pos hl hpsi')
    (bdsC2_gt hl hpsi' (mul_nonneg hp.rho_nonneg (by linarith))) hh

/-- The closed form is `sampleCountPgf` with removal probability `r = 1`. -/
theorem bdsPgf_eq_sampleCountPgf (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) {h : ℝ} (hh : 0 ≤ h) :
    bdsPgf hp z h = sampleCountPgf lam mu psi rho 1 z h := by
  rw [sampleCountPgf_one, bdsPgf_eq_bdsP0_of_psi_pos hp hl hpsi hz0 hz1 hh]

/-- At `z = 0` the generating function is the probability of no sampled tip. -/
theorem bdsPgf_zero (h : ℝ) : bdsPgf hp 0 h = bdsExt hp h := by
  have : (fun a : Planar => ENNReal.ofReal 0 ^ a.count) = Planar.noSample.indicator 1 := by
    funext a
    by_cases ha : a.count = 0
    · simp [ha, Planar.noSample]
    · simp [ha, Planar.noSample, zero_pow ha]
  rw [bdsPgf, bdsPgfE, this, lintegral_indicator_one Planar.measurableSet_noSample]
  rfl

/-- At `z = 1` the generating function is `1`. -/
theorem bdsPgf_one (h : ℝ) : bdsPgf hp 1 h = 1 := by
  simp [bdsPgf, bdsPgfE]

/-! ### The distribution of the number of samples -/

omit hp in
/-- Integrals of a function of a count are sums over the values of the count. -/
theorem lintegral_comp_nat {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℕ}
    (hf : Measurable f) (g : ℕ → ℝ≥0∞) :
    ∫⁻ x, g (f x) ∂μ = ∑' n, g n * μ (f ⁻¹' {n}) := by
  rw [← lintegral_map measurable_from_nat hf, lintegral_countable']
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply hf (measurableSet_singleton n)]

theorem bdsPgfE_eq_tsum (z h : ℝ) :
    bdsPgfE hp z h = ∑' n, ENNReal.ofReal z ^ n * bdsLaw hp h {a : Planar | a.count = n} :=
  lintegral_comp_nat _ measurable_fst (fun n => ENNReal.ofReal z ^ n)

omit hp in
/-- A sum `∑ cₙ zⁿ` of non-negative terms, finite, as a real sum. -/
theorem hasSum_toReal_pow {c : ℕ → ℝ≥0∞} {z : ℝ} (hz0 : 0 ≤ z)
    (hfin : ∑' n, ENNReal.ofReal z ^ n * c n ≠ ∞) :
    HasSum (fun n => (c n).toReal * z ^ n) (∑' n, ENNReal.ofReal z ^ n * c n).toReal := by
  have hne : ∀ n, ENNReal.ofReal z ^ n * c n ≠ ∞ := fun n => ne_top_of_le_ne_top hfin
    (le_tsum (fun n => ENNReal.ofReal z ^ n * c n) n)
  rw [ENNReal.tsum_toReal_eq hne]
  convert ENNReal.hasSum_toReal hfin using 2 with n
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hz0, mul_comm]

/-- **The generating function is the power series of the distribution of the number of samples**:
`E[z^N] = ∑ₙ P(N = n) zⁿ` for `z ∈ [0, 1]`. -/
theorem hasSum_bdsPgf {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h : ℝ) :
    HasSum (fun n => bdsProb hp {a : Planar | a.count = n} h * z ^ n) (bdsPgf hp z h) := by
  have e := bdsPgfE_eq_tsum hp z h
  have hfin : ∑' n, ENNReal.ofReal z ^ n * bdsLaw hp h {a : Planar | a.count = n} ≠ ∞ :=
    e ▸ ne_top_of_le_ne_top ENNReal.one_ne_top (bdsPgfE_le_one hp hz1 h)
  rw [bdsPgf, e]
  exact hasSum_toReal_pow hz0 hfin

omit hp in
/-- **A power series with bounded coefficients that vanishes on `(0, 1)` is zero**, by the isolated
zeros of analytic functions. -/
theorem eq_zero_of_hasSum_pow {d : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |d n| ≤ C)
    (hd : ∀ z ∈ Ioo (0 : ℝ) 1, HasSum (fun n => d n * z ^ n) 0) : d = 0 := by
  set p := FormalMultilinearSeries.ofScalars ℝ d
  have hrad : ((1 : NNReal) : ℝ≥0∞) ≤ p.radius :=
    p.le_radius_of_bound C fun n => by
      rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one,
        Real.norm_eq_abs]
      exact hC n
  have hps := p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by simp) hrad)
  have hsum : ∀ z ∈ Ioo (0 : ℝ) 1, p.sum z = 0 := fun z hz => by
    rw [FormalMultilinearSeries.sum]
    simp_rw [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    exact (hd z hz).tsum_eq
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℝ) {0}ᶜ, p.sum z = 0 := by
    have hev : ∀ᶠ z in nhdsWithin (0 : ℝ) (Ioi 0), p.sum z = 0 := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with z hz using hsum z hz
    exact (hev.frequently).filter_mono (nhdsWithin_mono _ fun z hz => ne_of_gt hz)
  have hzero := hps.analyticAt.frequently_zero_iff_eventually_zero.1 hfreq
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero ℝ).1
    (hps.hasFPowerSeriesAt.eq_zero_of_eventually hzero)

/-- **The distribution of the number of samples is determined by the closed form**: the
probabilities `P(N = n)` are the unique bounded coefficients of a power series whose sum on `(0, 1)`
is `p₀(h; λ, μ + ψ z, ψ (1 - z), ρ (1 - z))`, the Taylor coefficients of the closed form in `z`
at `0`. -/
theorem bdsProb_count_eq_of_hasSum (hl : 0 < lam) (hpsi : 0 < psi) {h : ℝ} (hh : 0 ≤ h)
    {q : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |q n| ≤ C)
    (hq : ∀ z ∈ Ioo (0 : ℝ) 1, HasSum (fun n => q n * z ^ n)
      (bdsP0 lam (mu + psi * z) (psi * (1 - z)) (rho * (1 - z)) h)) (n : ℕ) :
    q n = bdsProb hp {a : Planar | a.count = n} h := by
  have hd := eq_zero_of_hasSum_pow (d := fun n => q n - bdsProb hp {a : Planar | a.count = n} h)
    (C := C + 1) (fun n => by
      have h0 := bdsProb_nonneg hp {a : Planar | a.count = n} h
      have h1 := bdsProb_le_one hp {a : Planar | a.count = n} h
      calc |q n - _| ≤ |q n| + |bdsProb hp {a : Planar | a.count = n} h| := abs_sub _ _
        _ ≤ C + 1 := by rw [abs_of_nonneg h0]; linarith [hC n])
    (fun z hz => by
      have h1 := hq z hz
      rw [← bdsPgf_eq_bdsP0_of_psi_pos hp hl hpsi hz.1.le hz.2 hh] at h1
      simpa [sub_mul] using h1.sub (hasSum_bdsPgf hp hz.1.le hz.2.le h))
  exact sub_eq_zero.1 (congrFun hd n)

/-! ### Two lineages at the root -/

/-- `E[z^N; N ≥ 1]`: the generating function restricted to outcomes with a sampled tip. -/
noncomputable def bdsPgfSampledE (z h : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, Planar.noSampleᶜ.indicator (fun a : Planar => ENNReal.ofReal z ^ a.count) a ∂bdsLaw hp h

theorem bdsPgfE_eq_add (z h : ℝ) : bdsPgfE hp z h = bdsPgfSampledE hp z h + bdsExtE hp h := by
  have hs := Planar.measurableSet_noSample
  rw [bdsPgfE, bdsPgfSampledE, lintegral_indicator hs.compl, bdsExtE,
    ← lintegral_add_compl _ hs, add_comm]
  congr 1
  rw [← lintegral_indicator_one hs, lintegral_indicator hs]
  refine setLIntegral_congr_fun hs fun a ha => ?_
  simp only [Set.mem_ofPred_eq, Planar.noSample] at ha
  simp [ha]

theorem bdsPgf_sub_bdsExt {z : ℝ} (hz1 : z ≤ 1) (h : ℝ) :
    bdsPgf hp z h - bdsExt hp h = (bdsPgfSampledE hp z h).toReal := by
  have hle : bdsPgfSampledE hp z h ≤ 1 :=
    (le_self_add.trans (bdsPgfE_eq_add hp z h).symm.le).trans (bdsPgfE_le_one hp hz1 h)
  rw [bdsPgf, bdsExt, bdsPgfE_eq_add, ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsExtE_le_one hp h)), add_sub_cancel_right]

theorem join_preimage_count_inter_both (y : ℝ) (n : ℕ) :
    (fun z : Planar × Planar => Planar.join y z.1 z.2) ⁻¹' {a : Planar | a.count = n} ∩ Planar.both
      = Planar.both ∩ (fun z : Planar × Planar => z.1.count + z.2.count) ⁻¹' {n} := by
  ext z
  simp [Planar.count_join, and_comm]

/-- **Two lineages at the root, as a generating function**: the probability that two independent
lineages at height `R` both leave sampled tips, `n` in all, has generating function
`(E[z^N] - p₀)²`. -/
theorem tsum_bdsRootE_count (z R : ℝ) :
    ∑' n, ENNReal.ofReal z ^ n * bdsRootE hp {a : Planar | a.count = n} R
      = bdsPgfSampledE hp z R ^ 2 := by
  set ν := (bdsLaw hp R).prod (bdsLaw hp R)
  have hf : Measurable fun x : Planar × Planar => x.1.count + x.2.count :=
    (measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)
  have e1 := lintegral_comp_nat (ν.restrict Planar.both) hf (fun n => ENNReal.ofReal z ^ n)
  simp_rw [Measure.restrict_apply' Planar.measurableSet_both] at e1
  have e2 : ∀ n, bdsRootE hp {a : Planar | a.count = n} R
      = ν ((fun x : Planar × Planar => x.1.count + x.2.count) ⁻¹' {n} ∩ Planar.both) := by
    intro n
    rw [bdsRootE, join_preimage_count_inter_both, inter_comm]
  simp_rw [e2, ← e1]
  set g := fun a : Planar => Planar.noSampleᶜ.indicator (fun a : Planar => ENNReal.ofReal z ^ a.count) a
  have hg : Measurable g :=
    (measurable_pow_count _).indicator Planar.measurableSet_noSample.compl
  have hpt : ∀ x : Planar × Planar, Planar.both.indicator
      (fun x : Planar × Planar => ENNReal.ofReal z ^ (x.1.count + x.2.count)) x = g x.1 * g x.2 := by
    rintro ⟨a, b⟩
    by_cases ha : a.count = 0 <;> by_cases hb : b.count = 0 <;>
      simp [g, Planar.both, Planar.noSample, ha, hb, pow_add]
  rw [← lintegral_indicator Planar.measurableSet_both]
  simp_rw [hpt]
  rw [lintegral_prod_mul hg.aemeasurable hg.aemeasurable, sq]
  rfl

/-- **The normaliser at the root**: the probability that two independent lineages at height `R`
both leave sampled tips, `n` in all, is the coefficient of `zⁿ` in `(E[z^N] - p₀(R))²`:
`∑ₙ P(n samples, both sampled | root at R) zⁿ = (G(z, R) - p₀(R))²` for `z ∈ [0, 1]`. -/
theorem hasSum_bdsRoot_count {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (R : ℝ) :
    HasSum (fun n => bdsRoot hp {a : Planar | a.count = n} R * z ^ n)
      ((bdsPgf hp z R - bdsExt hp R) ^ 2) := by
  have hle : bdsPgfSampledE hp z R ≤ 1 :=
    (le_self_add.trans (bdsPgfE_eq_add hp z R).symm.le).trans (bdsPgfE_le_one hp hz1 R)
  have hfin : ∑' n, ENNReal.ofReal z ^ n * bdsRootE hp {a : Planar | a.count = n} R ≠ ∞ := by
    rw [tsum_bdsRootE_count]
    exact ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
  have := hasSum_toReal_pow hz0 hfin
  rwa [tsum_bdsRootE_count, ENNReal.toReal_pow, ← bdsPgf_sub_bdsExt hp hz1] at this

/-- **The normaliser at the root, in closed form**: for `λ > 0`, `ψ > 0`, `z ∈ [0, 1)`,
`∑ₙ P(n samples, both sampled | root at R) zⁿ
  = (p₀(R; λ, μ + ψ z, ψ (1 - z), ρ (1 - z)) - p₀(R; λ, μ, ψ, ρ))²`. -/
theorem hasSum_bdsRoot_count_closed (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) {R : ℝ} (hR : 0 ≤ R) :
    HasSum (fun n => bdsRoot hp {a : Planar | a.count = n} R * z ^ n)
      ((bdsP0 lam (mu + psi * z) (psi * (1 - z)) (rho * (1 - z)) R
        - bdsP0 lam mu psi rho R) ^ 2) := by
  have h := hasSum_bdsRoot_count hp hz0 hz1.le R
  rwa [bdsPgf_eq_bdsP0_of_psi_pos hp hl hpsi hz0 hz1 hR,
    bdsExt_eq_bdsP0 hp hl (bdsC1_pos hl hpsi) (bdsC2_gt hl hpsi hp.rho_nonneg) hR] at h

/-- Summed over `n`: the probability that both lineages at the root leave sampled tips is
`(1 - p₀(R))²`. -/
theorem hasSum_bdsRoot_count_one (R : ℝ) :
    HasSum (fun n => bdsRoot hp {a : Planar | a.count = n} R) ((1 - bdsExt hp R) ^ 2) := by
  simpa [bdsPgf_one] using hasSum_bdsRoot_count hp zero_le_one le_rfl R

end PhyloLean
