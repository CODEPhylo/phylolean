import PhyloLean.BirthDeath.Forward.SampleCountExtantSA
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The origin integrated out: the normaliser of the fossilized birth-death law on the taxa

The law conditioned on the number of taxa, the ages random (#39): one lineage starts at an origin `T`, the
origin has the improper uniform prior on `(0, ∞)` (Gernhard 2008, as `birthDeathTaxa`), and the
process with removal probability `r` (`ProcessSA`) is conditioned on `n` samples, **at least one of
them at the present**. Its normaliser is

  `Zₙ = ∫₀^∞ P_T(N = n, some sample at the present) dT`.

Conditioned on `n` samples alone the law would be improper for every rate: a lineage started
arbitrarily long ago can die out and still leave `n` fossils, so `P_T(N = n)` does not vanish as
`T → ∞`. The extant sample anchors the tree in time.

**The generating function, integrated.** `E_T[z^N; some sample at the present] = G - G₀`, with
`G = p₀(T; λ, μ', ψ', ρ (1 - z))` (`bdsrPgf_eq_sampleCountPgf`) and `G₀ = p₀(T; λ, μ', ψ', ρ)`
(`bdsrPgfNoExt_eq_bdsP0`), `μ' = μ + r ψ z`, `ψ' = ψ (1 - z)`. Since `p₀ = (λ + μ' + ψ' - 2 B'/B)
/ (2 λ)` and the two share `c₁`, `G - G₀ = (B₀'/B₀ - B'/B) / λ`, the derivative of
`(log B₀ - log B) / λ`, which is `0` at `T = 0` (`B(0) = 2`) and tends to
`log ((1 + c₂⁰) / (1 + c₂)) / λ` (`B(T) e^{-c₁ T / 2} → 1 + c₂`). So

  **`∫₀^∞ E_T[z^N; some sample at the present] dT = log ((1 + c₂⁰(z)) / (1 + c₂(z))) / λ`**

(`lintegral_extantPgf`), `c₂(z) = c₂(λ, μ', ψ', ρ (1 - z))`, `c₂⁰(z) = c₂(λ, μ', ψ', ρ)`.

**Finiteness.** By Tonelli, `∑ₙ zⁿ Zₙ` is that integral (`tsum_fbdTaxaNorm`), finite for every
`z ∈ [0, 1)`; at `z = 1/2`, `Zₙ ≤ 2ⁿ log (…) / λ < ∞` (`fbdTaxaNorm_ne_top`).

**Positivity.** For `λ > 0`, `ρ > 0`, a lineage at any height `T > 0` leaves `n ≥ 1` samples with
one at the present with positive probability (`bdsrLaw_extCount_pos`, by induction on `n`: no event
and a sample at the present for `n = 1`; a birth, one daughter with one extant sample and the other
with `n - 1`, for `n ≥ 2`), so `Zₙ > 0` (`fbdTaxaNorm_pos`). So **`0 < Zₙ < ∞` for `λ, ψ, ρ > 0`
and any `μ ≥ 0`, `r ∈ [0, 1]`**: the law is proper.

| Object | Meaning |
|---|---|
| `extantPgfInt lam mu psi rho r z` | `log ((1 + c₂⁰(z)) / (1 + c₂(z))) / λ` |
| `fbdTaxaNorm hp n` | **`Zₙ = ∫₀^∞ P_T(N = n, some sample at the present) dT`** |
| `Planar.extCount n` | `n` samples, at least one at the present |

| Theorem | Statement |
|---|---|
| `bdsP0_sub_bdsP0` | `p₀(ρ₁) - p₀(ρ₀) = (B₀'/B₀ - B₁'/B₁) / λ` at the same `λ, μ, ψ` |
| `tendsto_log_bdsB_sub` | `log B₀ - log B₁ → log ((1 + c₂⁰) / (1 + c₂))` |
| `integral_bdsP0_sub` | `∫₀^∞ (p₀(ρ₁) - p₀(ρ₀)) = log ((1 + c₂(ρ₀)) / (1 + c₂(ρ₁))) / λ` when it is non-negative |
| `lintegral_extantPgf` | **the generating function of the extant-conditioned counts, integrated over the origin** |
| `tsum_fbdTaxaNorm` | **`∑ₙ zⁿ Zₙ = ofReal (extantPgfInt z)`** |
| `fbdTaxaNorm_ne_top` | **`Zₙ < ∞`** |
| `bdsrLaw_extCount_pos` | `P_T(N = n, some sample at the present) > 0` for `T > 0`, `n ≥ 1` |
| `fbdTaxaNorm_pos` | **`Zₙ > 0`** |
-/

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-! ### Two values of `ρ` at the same `λ, μ, ψ` -/

section TwoRho

variable {rho₀ rho₁ : ℝ}

/-- `p₀(ρ₁) - p₀(ρ₀) = (B₀'/B₀ - B₁'/B₁) / λ`. -/
theorem bdsP0_sub_bdsP0 (hl : lam ≠ 0) {t : ℝ} (h1 : bdsB lam mu psi rho₁ t ≠ 0)
    (h0 : bdsB lam mu psi rho₀ t ≠ 0) :
    bdsP0 lam mu psi rho₁ t - bdsP0 lam mu psi rho₀ t
      = (bdsB' lam mu psi rho₀ t / bdsB lam mu psi rho₀ t
          - bdsB' lam mu psi rho₁ t / bdsB lam mu psi rho₁ t) / lam := by
  unfold bdsP0
  field_simp
  ring

/-- `B₀ / B₁` with the factor `e^{c₁ t / 2}` cancelled. -/
theorem bdsB_div_bdsB (t : ℝ) :
    bdsB lam mu psi rho₀ t / bdsB lam mu psi rho₁ t
      = ((1 - bdsC2 lam mu psi rho₀) * exp (-(bdsC1 lam mu psi * t)) + (1 + bdsC2 lam mu psi rho₀))
        / ((1 - bdsC2 lam mu psi rho₁) * exp (-(bdsC1 lam mu psi * t))
          + (1 + bdsC2 lam mu psi rho₁)) := by
  have he : exp (bdsC1 lam mu psi * t / 2) ≠ 0 := (exp_pos _).ne'
  have key : ∀ d : ℝ, exp (-(bdsC1 lam mu psi * t / 2)) * (1 - d)
      + exp (bdsC1 lam mu psi * t / 2) * (1 + d)
      = exp (bdsC1 lam mu psi * t / 2) * ((1 - d) * exp (-(bdsC1 lam mu psi * t)) + (1 + d)) := by
    intro d
    have : exp (bdsC1 lam mu psi * t / 2) * exp (-(bdsC1 lam mu psi * t))
        = exp (-(bdsC1 lam mu psi * t / 2)) := by rw [← exp_add]; ring_nf
    linear_combination (d - 1) * this
  unfold bdsB
  rw [key, key, mul_div_mul_left _ _ he]

/-- **`log B₀ - log B₁ → log ((1 + c₂(ρ₀)) / (1 + c₂(ρ₁)))`**. -/
theorem tendsto_log_bdsB_sub (hc1 : 0 < bdsC1 lam mu psi) (hc0 : -1 < bdsC2 lam mu psi rho₀)
    (hc1' : -1 < bdsC2 lam mu psi rho₁) :
    Tendsto (fun t => log (bdsB lam mu psi rho₀ t) - log (bdsB lam mu psi rho₁ t)) atTop
      (𝓝 (log ((1 + bdsC2 lam mu psi rho₀) / (1 + bdsC2 lam mu psi rho₁)))) := by
  set c := bdsC1 lam mu psi
  set d₀ := bdsC2 lam mu psi rho₀
  set d₁ := bdsC2 lam mu psi rho₁
  have hE : Tendsto (fun t => exp (-(c * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc1)
  have hq : Tendsto (fun t => ((1 - d₀) * exp (-(c * t)) + (1 + d₀))
      / ((1 - d₁) * exp (-(c * t)) + (1 + d₁))) atTop (𝓝 ((1 + d₀) / (1 + d₁))) := by
    have := ((hE.const_mul (1 - d₀)).add_const (1 + d₀)).div
      ((hE.const_mul (1 - d₁)).add_const (1 + d₁)) (by linarith)
    simp only [mul_zero, zero_add] at this
    exact this
  have hd0 : 0 < 1 + d₀ := by linarith
  have hd1 : 0 < 1 + d₁ := by linarith
  have hl := ((continuousAt_log (div_pos hd0 hd1).ne').tendsto).comp hq
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hB0 := bdsB_pos hc1 hc0 ht
  have hB1 := bdsB_pos hc1 hc1' ht
  rw [Function.comp_apply, ← log_div hB0.ne' hB1.ne', bdsB_div_bdsB]

/-- **The integral of `p₀(ρ₁) - p₀(ρ₀)` over the heights**, when it is non-negative:
`log ((1 + c₂(ρ₀)) / (1 + c₂(ρ₁))) / λ`. -/
theorem integral_bdsP0_sub (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc0 : -1 < bdsC2 lam mu psi rho₀) (hc1' : -1 < bdsC2 lam mu psi rho₁)
    (hnn : ∀ t, 0 < t → 0 ≤ bdsP0 lam mu psi rho₁ t - bdsP0 lam mu psi rho₀ t) :
    IntegrableOn (fun t => bdsP0 lam mu psi rho₁ t - bdsP0 lam mu psi rho₀ t) (Ioi 0) ∧
    ∫ t in Ioi 0, (bdsP0 lam mu psi rho₁ t - bdsP0 lam mu psi rho₀ t)
      = log ((1 + bdsC2 lam mu psi rho₀) / (1 + bdsC2 lam mu psi rho₁)) / lam := by
  set F : ℝ → ℝ := fun t => (log (bdsB lam mu psi rho₀ t) - log (bdsB lam mu psi rho₁ t)) / lam
  have hF : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F (bdsP0 lam mu psi rho₁ t - bdsP0 lam mu psi rho₀ t) t := by
    intro t ht
    have hB0 := bdsB_pos hc1 hc0 (mem_Ici.1 ht)
    have hB1 := bdsB_pos hc1 hc1' (mem_Ici.1 ht)
    rw [bdsP0_sub_bdsP0 hl.ne' hB1.ne' hB0.ne']
    exact (((hasDerivAt_bdsB t).log hB0.ne').sub ((hasDerivAt_bdsB t).log hB1.ne')).div_const lam
  have hT : Tendsto F atTop
      (𝓝 (log ((1 + bdsC2 lam mu psi rho₀) / (1 + bdsC2 lam mu psi rho₁)) / lam)) :=
    (tendsto_log_bdsB_sub hc1 hc0 hc1').div_const lam
  have hF0 : F 0 = 0 := by simp [F, bdsB_zero]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hF (fun t ht => hnn t ht) hT, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hF (fun t ht => hnn t ht) hT, hF0, sub_zero]

end TwoRho

/-! ### The extant-conditioned counts, integrated over the origin -/

/-- **`log ((1 + c₂⁰(z)) / (1 + c₂(z))) / λ`**, the integral over the origin of the generating
function of the numbers of samples with an extant sample. -/
noncomputable def extantPgfInt (lam mu psi rho r z : ℝ) : ℝ :=
  log ((1 + bdsC2 lam (mu + r * psi * z) (psi * (1 - z)) rho)
    / (1 + bdsC2 lam (mu + r * psi * z) (psi * (1 - z)) (rho * (1 - z)))) / lam

variable (hp : BdsrParams lam mu psi rho r)

/-- `E_T[z^N; some sample at the present] = G - G₀` as a real number. -/
theorem setLIntegral_extant_eq (z T : ℝ) (hz1 : z ≤ 1) :
    ∫⁻ a in Planar.noExtantᶜ, ENNReal.ofReal z ^ a.count ∂bdsrLaw hp T
      = ENNReal.ofReal (bdsrPgf hp z T - bdsrPgfNoExt hp z T) := by
  have e := bdsrPgfE_eq_add_noExt hp z T
  rw [← ofReal_bdsrPgf hp hz1, ← ofReal_bdsrPgfNoExt hp hz1] at e
  rw [ENNReal.ofReal_sub _ (bdsrPgfNoExt_nonneg hp z T), e,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

/-- **The generating function of the numbers of samples with an extant sample, integrated over
the origin**: `∫₀^∞ E_T[z^N; some sample at the present] dT = log ((1 + c₂⁰) / (1 + c₂)) / λ`,
for `λ > 0`, `ψ > 0`, `z ∈ [0, 1)`. -/
theorem lintegral_extantPgf (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∫⁻ T in Ioi 0, ∫⁻ a in Planar.noExtantᶜ, ENNReal.ofReal z ^ a.count ∂bdsrLaw hp T
      = ENNReal.ofReal (extantPgfInt lam mu psi rho r z) := by
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  have hc1 := bdsC1_pos (mu := mu + r * psi * z) hl hpsi'
  have hc0 := bdsC2_gt (mu := mu + r * psi * z) hl hpsi' hp.rho_nonneg
  have hc1' := bdsC2_gt (mu := mu + r * psi * z) hl hpsi'
    (mul_nonneg hp.rho_nonneg (sub_nonneg.2 hz1.le))
  -- on `T > 0` the integrand is `ofReal (p₀(ρ (1 - z)) - p₀(ρ))`
  have hpt : ∀ T ∈ Ioi (0 : ℝ),
      ∫⁻ a in Planar.noExtantᶜ, ENNReal.ofReal z ^ a.count ∂bdsrLaw hp T
        = ENNReal.ofReal (bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) (rho * (1 - z)) T
            - bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) rho T) := by
    intro T hT
    rw [setLIntegral_extant_eq hp z T hz1.le,
      bdsrPgf_eq_sampleCountPgf hp hl hpsi hz0 hz1 (mem_Ioi.1 hT).le,
      bdsrPgfNoExt_eq_bdsP0 hp hl hpsi hz0 hz1 (mem_Ioi.1 hT).le]
    rfl
  have hnn : ∀ T, 0 < T → 0 ≤ bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) (rho * (1 - z)) T
      - bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) rho T := by
    intro T hT
    rw [show bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) (rho * (1 - z)) T
        = sampleCountPgf lam mu psi rho r z T from rfl,
      ← bdsrPgf_eq_sampleCountPgf hp hl hpsi hz0 hz1 hT.le,
      ← bdsrPgfNoExt_eq_bdsP0 hp hl hpsi hz0 hz1 hT.le, sub_nonneg]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (bdsrPgfE_le_one hp hz1.le T)) (bdsrPgfNoExtE_le_pgfE hp z T)
  obtain ⟨hint, heq⟩ := integral_bdsP0_sub hl hc1 hc0 hc1' hnn
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn)), heq]
  rfl

/-- **The normaliser of the fossilized birth-death law on the number of taxa**, the origin integrated
out:
`Zₙ = ∫₀^∞ P_T(N = n, some sample at the present) dT`. -/
noncomputable def fbdTaxaNorm (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ T in Ioi 0, bdsrLaw hp T ({a : Planar | a.count = n} ∩ Planar.noExtantᶜ)

/-- **`∑ₙ zⁿ Zₙ` is the integrated generating function**, for `λ > 0`, `ψ > 0`, `z ∈ [0, 1)`. -/
theorem tsum_fbdTaxaNorm (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∑' n, ENNReal.ofReal z ^ n * fbdTaxaNorm hp n
      = ENNReal.ofReal (extantPgfInt lam mu psi rho r z) := by
  have hS : ∀ n : ℕ, MeasurableSet ({a : Planar | a.count = n} ∩ Planar.noExtantᶜ) := fun n =>
    (measurable_fst (measurableSet_singleton n)).inter Planar.measurableSet_noExtant.compl
  rw [← lintegral_extantPgf hp hl hpsi hz0 hz1]
  unfold fbdTaxaNorm
  simp_rw [← lintegral_const_mul _ ((bdsrLaw hp).measurable_coe (hS _))]
  rw [← lintegral_tsum fun n => (((bdsrLaw hp).measurable_coe (hS n)).const_mul _).aemeasurable]
  refine lintegral_congr fun T => ?_
  rw [lintegral_comp_nat _ measurable_fst (fun n => ENNReal.ofReal z ^ n)]
  refine tsum_congr fun n => ?_
  rw [Measure.restrict_apply (measurable_fst (measurableSet_singleton n))]
  rfl

/-- **The normaliser is finite**, for `λ > 0`, `ψ > 0`. -/
theorem fbdTaxaNorm_ne_top (hl : 0 < lam) (hpsi : 0 < psi) (n : ℕ) : fbdTaxaNorm hp n ≠ ⊤ := by
  have h := tsum_fbdTaxaNorm hp hl hpsi (z := 1 / 2) (by norm_num) (by norm_num)
  have hle : ENNReal.ofReal (1 / 2) ^ n * fbdTaxaNorm hp n ≠ ⊤ :=
    ne_top_of_le_ne_top (h ▸ ENNReal.ofReal_ne_top)
      (le_tsum (fun n => ENNReal.ofReal (1 / 2) ^ n * fbdTaxaNorm hp n) n)
  intro htop
  rw [htop, ENNReal.mul_top (pow_ne_zero _ (ENNReal.ofReal_pos.2 (by norm_num)).ne')] at hle
  exact hle rfl

/-! ### Positivity -/

/-- `n` samples, at least one of them at the present. -/
def Planar.extCount (n : ℕ) : Set Planar := {a | a.count = n} ∩ Planar.noExtantᶜ

theorem Planar.measurableSet_extCount (n : ℕ) : MeasurableSet (Planar.extCount n) :=
  (measurable_fst (measurableSet_singleton n)).inter Planar.measurableSet_noExtant.compl

/-- A birth whose one daughter leaves a sample at the present, `1 + m` samples in all. -/
theorem Planar.join_mem_extCount {y : ℝ} {a b : Planar} {m : ℕ} (ha : a ∈ Planar.extCount 1)
    (hb : b.count = m) : Planar.join y a b ∈ Planar.extCount (1 + m) := by
  refine ⟨by rw [mem_ofPred_eq, Planar.count_join, hb, show a.count = 1 from ha.1], fun h => ha.2 ?_⟩
  exact ((Planar.join_mem_noExtant y a b).1 h).1

theorem expMeasure_Iio_pos {R T : ℝ} (hR : 0 < R) (hT : 0 < T) : 0 < expMeasure R (Iio T) := by
  have := isProbabilityMeasure_expMeasure hR
  rw [← compl_Ici, prob_compl_eq_one_sub measurableSet_Ici, expMeasure_Ici hR hT.le,
    tsub_pos_iff_lt, ENNReal.ofReal_lt_one]
  exact exp_lt_one_iff.2 (by nlinarith)

/-- **A lineage at any height `T > 0` leaves `n ≥ 1` samples, one of them at the present, with
positive probability**, for `λ > 0`, `ρ > 0`: no event and a sample at the present for `n = 1`;
a birth, one daughter with one extant sample and the other with `n - 1` such samples, for `n ≥ 2`. -/
theorem bdsrLaw_extCount_pos (hl : 0 < lam) (hrho : 0 < rho) :
    ∀ n : ℕ, 1 ≤ n → ∀ T : ℝ, 0 < T → 0 < bdsrLaw hp T (Planar.extCount n) := by
  have hR := hp.rate_pos
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn T hT
  rw [← bdsrStep_bdsrLaw hp, bdsrStep_apply _ T (Planar.measurableSet_extCount n)]
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- `n = 1`: no event before the present, then a sample at the present
    obtain rfl : n = 1 := by omega
    have htip : Planar.tip 0 ∈ Planar.extCount 1 :=
      ⟨rfl, fun h => Planar.tip_mem_noExtant.1 h rfl⟩
    calc (0 : ℝ≥0∞) < ENNReal.ofReal rho * expMeasure (bdsRate lam mu psi) (Ici T) := by
          rw [expMeasure_Ici hR hT.le]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hrho).ne'
            (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
      _ = ∫⁻ u, (Ici T).indicator (fun _ => ENNReal.ofReal rho) u
            ∂expMeasure (bdsRate lam mu psi) := by
          rw [lintegral_indicator_const measurableSet_Ici]
      _ ≤ _ := by
          refine lintegral_mono fun u => ?_
          by_cases hu : u ∈ Ici T
          · rw [indicator_of_mem hu, ite_eq_right (not_lt.2 (mem_Ici.1 hu))]
            simp only [bdsPresent, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem htip, mul_one]
            exact le_self_add
          · rw [indicator_of_notMem hu]; exact bot_le
  · -- `n ≥ 2`: a birth, then `1` and `n - 1` samples
    have hA1 := ih 1 (by omega) le_rfl
    have hAm := ih (n - 1) (by omega) (by omega)
    have hm : ∀ y, Measurable fun u => bdsrLaw hp (T - u) (Planar.extCount y) := fun y =>
      ((bdsrLaw hp).measurable_coe (Planar.measurableSet_extCount y)).comp
        (measurable_const.sub measurable_id)
    set g : ℝ → ℝ≥0∞ := (Iio T).indicator fun u => ENNReal.ofReal (lam / bdsRate lam mu psi) *
      (bdsrLaw hp (T - u) (Planar.extCount 1) * bdsrLaw hp (T - u) (Planar.extCount (n - 1)))
    have hg : Measurable g := (((hm 1).mul (hm (n - 1))).const_mul _).indicator measurableSet_Iio
    calc (0 : ℝ≥0∞) < ∫⁻ u, g u ∂expMeasure (bdsRate lam mu psi) := by
          rw [lintegral_pos_iff_support hg]
          refine (expMeasure_Iio_pos hR hT).trans_le (measure_mono fun u hu => ?_)
          have hTu : 0 < T - u := sub_pos.2 hu
          rw [Function.mem_support, show g u = _ from indicator_of_mem hu _]
          exact (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (div_pos hl hR)).ne'
            (ENNReal.mul_pos (hA1 _ hTu).ne' (hAm _ hTu).ne').ne').ne'
      _ ≤ _ := by
          refine lintegral_mono fun u => ?_
          by_cases hu : u ∈ Iio T
          · rw [show g u = _ from indicator_of_mem hu _, ite_eq_left (mem_Iio.1 hu), bdsrEvent_apply,
              bdsBirth_apply _ _ (Planar.measurableSet_extCount n), ← Measure.prod_prod]
            refine le_trans ?_ (le_add_right (le_add_right (le_add_right le_rfl)))
            gcongr
            rintro ⟨a, b⟩ ⟨ha, hb⟩
            have := Planar.join_mem_extCount (y := T - u) ha hb.1
            rwa [show 1 + (n - 1) = n by omega] at this
          · rw [show g u = 0 from indicator_of_notMem hu _]; exact bot_le

/-- **The normaliser is positive**, for `λ > 0`, `ρ > 0` and `n ≥ 1`. -/
theorem fbdTaxaNorm_pos (hl : 0 < lam) (hrho : 0 < rho) {n : ℕ} (hn : 1 ≤ n) :
    0 < fbdTaxaNorm hp n := by
  show 0 < ∫⁻ T in Ioi 0, bdsrLaw hp T (Planar.extCount n)
  rw [setLIntegral_pos_iff ((bdsrLaw hp).measurable_coe (Planar.measurableSet_extCount n))]
  refine lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top)
    (measure_mono fun T (hT : T ∈ Ioi 0) => ?_)
  exact ⟨(bdsrLaw_extCount_pos hp hl hrho n hn T hT).ne', hT⟩

end PhyloLean
