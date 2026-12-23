import PhyloLean.BirthDeath.Forward.ExtantCountSA

/-!
# The law of the number of extant samples, and its integral over the origin

The generating function of the number `M` of extant samples (`bdsrExtPgf_eq_extantPgf`) is
fractional linear in `y`: with `D = 1 + λ ρ φ(h)`, `K = ρ e^{δ h}/D` and `u = λ ρ φ(h)/D`,

  `E[y^M] = 1 - K (1 - y)/(1 - u y) = (1 - K) + ∑_{m ≥ 1} K (1 - u) u^{m - 1} y^m`.

So **`P_h(M = m) = K (1 - u) u^{m - 1}`** for `m ≥ 1` (`bdsrLaw_extantCount`), by the uniqueness
of the coefficients of a power series that vanishes on an interval `(0, ε)`
(`eq_zero_of_tsum_mul_pow_eq_zero`: the series need not be defined at negative `y`).

Since `1 - u = 1/D` and `u' = λ ρ e^{δ h}/D²`, the probability of `m ≥ 1` extant samples is an exact
derivative, `K (1 - u) u^{m - 1} = u' u^{m - 1}/λ`, so with the origin integrated out under the
uniform prior

  **`Zₘ = ∫₀^∞ P_T(M = m) dT = u(∞)^m/(λ m)`** (`fbdExtNorm_eq`),

`u(∞) = 1` for `λ ≥ μ' = μ + r ψ` (`Zₘ = 1/(λ m)`, `fbdExtNorm_eq_of_le`) and `λ ρ/(λ ρ + μ' - λ)`
otherwise. So the fossilized birth-death law conditioned on the number of extant samples, with the
fossils random and the origin integrated out, is proper for all rates (`fbdExtNorm_pos`,
`fbdExtNorm_ne_top`): an alternative to the law PhyloSpec's `FossilizedBirthDeath` is bound to
(`Spec/Bindings`), which is conditioned on the taxa and their ages (#40).

| Object | Meaning |
|---|---|
| `extD`, `extK`, `extU` | `D = 1 + λ ρ φ(h)`, `K = ρ e^{δ h}/D`, `u = λ ρ φ(h)/D` |
| `extantPmf lam mu' rho h m` | `1 - K` at `0`, `K (1 - u) u^{m - 1}` at `m ≥ 1` |
| `bdsrExtProb hp h m` | `P_h(M = m)` |
| `extUInf lam mu' rho` | `u(∞)` |
| `fbdExtNorm hp m` | **`Zₘ = ∫₀^∞ P_T(M = m) dT`** |

| Theorem | Statement |
|---|---|
| `eq_zero_of_tsum_mul_pow_eq_zero` | a power series with bounded coefficients vanishing on `(0, 1/2)` is zero |
| `extantPgf_eq_tsum` | `E[y^M] = (1 - K) + ∑_{m ≥ 1} K (1 - u) u^{m - 1} y^m` |
| `bdsrExtProb_eq` | **`P_h(M = m)` in closed form** |
| `tendsto_extU` | `u(T) → u(∞)` |
| `fbdExtNorm_eq`, `fbdExtNorm_eq_of_le` | **`Zₘ = u(∞)^m/(λ m)`**; `1/(λ m)` for `λ ≥ μ + r ψ` |
| `fbdExtNorm_pos`, `fbdExtNorm_ne_top` | `0 < Zₘ < ∞` |
-/

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### Coefficients of a power series vanishing on `(0, 1/2)` -/

theorem summable_mul_pow_of_abs_le {c : ℕ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y < 1) : Summable fun n => c n * y ^ n := by
  refine Summable.of_norm_bounded (g := fun n => C * y ^ n)
    ((summable_geometric_of_lt_one hy0 hy1).mul_left C) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hy0]
  exact mul_le_mul_of_nonneg_right (hc n) (pow_nonneg hy0 n)

theorem abs_tsum_mul_pow_le {c : ℕ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y < 1) : |∑' n, c n * y ^ n| ≤ C / (1 - y) := by
  have hs := summable_mul_pow_of_abs_le hc hy0 hy1
  have hg := (summable_geometric_of_lt_one hy0 hy1).mul_left C
  calc |∑' n, c n * y ^ n| ≤ ∑' n, |c n * y ^ n| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n, C * y ^ n := by
        refine hs.abs.tsum_le_tsum (fun n => ?_) hg
        rw [abs_mul, abs_pow, abs_of_nonneg hy0]
        exact mul_le_mul_of_nonneg_right (hc n) (pow_nonneg hy0 n)
    _ = C / (1 - y) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hy0 hy1, div_eq_mul_inv]

/-- **A power series with bounded coefficients that vanishes on `(0, 1/2)` is zero.** One-sided:
nothing is assumed at negative arguments. -/
theorem eq_zero_of_tsum_mul_pow_eq_zero {c : ℕ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C)
    (h : ∀ y, 0 < y → y < 1 / 2 → ∑' n, c n * y ^ n = 0) (n : ℕ) : c n = 0 := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  -- `|c n| ≤ 2 C y` for every `y ∈ (0, 1/2)`
  have key : ∀ y, 0 < y → y < 1 / 2 → |c n| ≤ 2 * C * y := by
    intro y hy0 hy1
    have hy1' : y < 1 := by linarith
    have hs := summable_mul_pow_of_abs_le hc hy0.le hy1'
    have e1 := hs.sum_add_tsum_nat_add n
    have hz : ∑ i ∈ Finset.range n, c i * y ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.1 hi), zero_mul]
    rw [hz, zero_add, h y hy0 hy1] at e1
    have hs' : Summable fun k => c (k + n) * y ^ (k + n) := (summable_nat_add_iff n).2 hs
    rw [hs'.tsum_eq_zero_add] at e1
    have hc' : ∀ k, |c (k + 1 + n)| ≤ C := fun k => hc _
    have ht : ∑' k, c (k + 1 + n) * y ^ (k + 1 + n) =
        y ^ (n + 1) * ∑' k, c (k + 1 + n) * y ^ k := by
      rw [← tsum_mul_left]; congr 1; ext k; ring
    rw [ht, zero_add] at e1
    have hb := abs_tsum_mul_pow_le hc' hy0.le hy1'
    have hyn : 0 < y ^ n := pow_pos hy0 n
    have e2 : c n = -(y * ∑' k, c (k + 1 + n) * y ^ k) := by
      have : y ^ n * (c n + y * ∑' k, c (k + 1 + n) * y ^ k) = 0 := by
        rw [← e1]; ring
      have := (mul_eq_zero.1 this).resolve_left hyn.ne'
      linarith
    rw [e2, abs_neg, abs_mul, abs_of_pos hy0]
    calc y * |∑' k, c (k + 1 + n) * y ^ k| ≤ y * (C / (1 - y)) := by gcongr
      _ ≤ y * (2 * C) := by
          gcongr
          rw [div_le_iff₀ (by linarith)]
          nlinarith
      _ = 2 * C * y := by ring
  by_contra hne
  have hpos : 0 < |c n| := abs_pos.2 hne
  set y := min (1 / 4) (|c n| / (4 * (C + 1)))
  have hy0 : 0 < y := lt_min (by norm_num) (by positivity)
  have hy1 : y < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have h1 := key y hy0 hy1
  have h2 : y ≤ |c n| / (4 * (C + 1)) := min_le_right _ _
  have h3 : 2 * C * y ≤ 2 * (C + 1) * y := by nlinarith
  have h4 : 2 * (C + 1) * y ≤ |c n| / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  linarith

/-! ### The law of the number of extant samples -/

/-- `D = 1 + λ ρ φ(h)`, the denominator of the closed form. -/
noncomputable def extD (lam mu' rho h : ℝ) : ℝ := 1 + lam * rho * extPhi (lam - mu') h

/-- `K = ρ e^{δ h}/D`: the probability of at least one extant sample. -/
noncomputable def extK (lam mu' rho h : ℝ) : ℝ := rho * exp ((lam - mu') * h) / extD lam mu' rho h

/-- `u = λ ρ φ(h)/D`: the ratio of the geometric law of `M` given `M ≥ 1`. -/
noncomputable def extU (lam mu' rho h : ℝ) : ℝ := lam * rho * extPhi (lam - mu') h / extD lam mu' rho h

/-- **The law of the number of extant samples**: `1 - K` at `0`, `K (1 - u) u^{m - 1}` at `m ≥ 1`. -/
noncomputable def extantPmf (lam mu' rho h : ℝ) : ℕ → ℝ
  | 0 => 1 - extK lam mu' rho h
  | m + 1 => extK lam mu' rho h * (1 - extU lam mu' rho h) * extU lam mu' rho h ^ m

theorem extD_pos {lam mu' rho h : ℝ} (hl : 0 ≤ lam) (hr : 0 ≤ rho) (hh : 0 ≤ h) :
    0 < extD lam mu' rho h := by
  have := extPhi_nonneg (lam - mu') hh
  unfold extD; positivity

theorem extU_nonneg {lam mu' rho h : ℝ} (hl : 0 ≤ lam) (hr : 0 ≤ rho) (hh : 0 ≤ h) :
    0 ≤ extU lam mu' rho h := by
  have := extPhi_nonneg (lam - mu') hh
  have := extD_pos (mu' := mu') hl hr hh
  unfold extU; positivity

theorem extU_lt_one {lam mu' rho h : ℝ} (hl : 0 ≤ lam) (hr : 0 ≤ rho) (hh : 0 ≤ h) :
    extU lam mu' rho h < 1 := by
  have hD := extD_pos (mu' := mu') hl hr hh
  unfold extU
  rw [div_lt_one hD]; unfold extD; linarith

theorem extK_nonneg {lam mu' rho h : ℝ} (hl : 0 ≤ lam) (hr : 0 ≤ rho) (hh : 0 ≤ h) :
    0 ≤ extK lam mu' rho h := by
  have := extD_pos (mu' := mu') hl hr hh
  unfold extK; positivity

/-- The closed form of `E[y^M]` in terms of `K` and `u`. -/
theorem extantPgf_eq_extK {lam mu' rho y h : ℝ} (hl : 0 ≤ lam) (hr : 0 ≤ rho) (hh : 0 ≤ h)
    (hy1 : y ≤ 1) :
    extantPgf lam mu' rho y h =
      1 - extK lam mu' rho h * (1 - y) / (1 - extU lam mu' rho h * y) := by
  have hD := extD_pos (mu' := mu') hl hr hh
  have hu0 := extU_nonneg (mu' := mu') hl hr hh
  have hu1 := extU_lt_one (mu' := mu') hl hr hh
  have hφ := extPhi_nonneg (lam - mu') hh
  have h1 : 0 < 1 + lam * rho * (1 - y) * extPhi (lam - mu') h := by
    have : 0 ≤ lam * rho * (1 - y) * extPhi (lam - mu') h := by
      have : 0 ≤ 1 - y := by linarith
      positivity
    linarith
  have h3 : 1 + lam * rho * extPhi (lam - mu') h - lam * rho * extPhi (lam - mu') h * y ≠ 0 := by
    have : 1 + lam * rho * (1 - y) * extPhi (lam - mu') h =
        1 + lam * rho * extPhi (lam - mu') h - lam * rho * extPhi (lam - mu') h * y := by ring
    rw [← this]; exact h1.ne'
  unfold extD at hD
  unfold extantPgf extK extU extD
  rw [sub_right_inj]
  generalize extPhi (lam - mu') h = P at *
  generalize exp ((lam - mu') * h) = E
  have e : 1 - lam * rho * P / (1 + lam * rho * P) * y =
      (1 + lam * rho * (1 - y) * P) / (1 + lam * rho * P) := by
    field_simp; ring
  rw [e]
  field_simp

/-- `E[y^M] = (1 - K) + ∑_{m ≥ 1} K (1 - u) u^{m - 1} y^m`. -/
theorem extantPgf_eq_tsum {lam mu' rho y h : ℝ} (hl : 0 ≤ lam) (hr : 0 ≤ rho) (hh : 0 ≤ h)
    (hy0 : 0 ≤ y) (hy1 : y < 1) :
    extantPgf lam mu' rho y h = ∑' n, extantPmf lam mu' rho h n * y ^ n := by
  have hu0 := extU_nonneg (mu' := mu') hl hr hh
  have hu1 := extU_lt_one (mu' := mu') hl hr hh
  have huy0 : 0 ≤ extU lam mu' rho h * y := mul_nonneg hu0 hy0
  have huy1 : extU lam mu' rho h * y < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right hu0 hy1.le) hu1
  have hpmf : ∀ n, extantPmf lam mu' rho h (n + 1) * y ^ (n + 1) =
      extK lam mu' rho h * (1 - extU lam mu' rho h) * y * (extU lam mu' rho h * y) ^ n := by
    intro n; rw [extantPmf]; ring
  have h0 : extantPmf lam mu' rho h 0 = 1 - extK lam mu' rho h := by rw [extantPmf]
  have hs : Summable fun n => extantPmf lam mu' rho h (n + 1) * y ^ (n + 1) := by
    simp_rw [hpmf]; exact (summable_geometric_of_lt_one huy0 huy1).mul_left _
  have hs0 : Summable fun n => extantPmf lam mu' rho h n * y ^ n :=
    (summable_nat_add_iff (f := fun n => extantPmf lam mu' rho h n * y ^ n) 1).1 hs
  rw [hs0.tsum_eq_zero_add, h0]
  simp_rw [hpmf]
  rw [tsum_mul_left, tsum_geometric_of_lt_one huy0 huy1, extantPgf_eq_extK hl hr hh hy1.le]
  have hne : 1 - extU lam mu' rho h * y ≠ 0 := by linarith
  generalize extK lam mu' rho h = K at *
  generalize extU lam mu' rho h = u at *
  have hne' : 1 - y * u ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

variable {lam mu psi rho r : ℝ} (hp : BdsrParams lam mu psi rho r)

theorem lintegral_pow_extantCount (μ : Measure Planar) (c : ℝ≥0∞) :
    ∫⁻ a, c ^ Planar.extantCount a ∂μ =
      ∑' n, c ^ n * μ (Planar.extantCount ⁻¹' {n}) := by
  rw [← lintegral_map (f := fun n : ℕ => c ^ n) (measurable_from_nat)
    Planar.measurable_extantCount, lintegral_countable']
  congr 1; ext n
  rw [Measure.map_apply Planar.measurable_extantCount (measurableSet_singleton n)]

/-- `P_h(M = m)`, as a real number. -/
noncomputable def bdsrExtProb (h : ℝ) (m : ℕ) : ℝ :=
  (bdsrLaw hp h (Planar.extantCount ⁻¹' {m})).toReal

theorem bdsrExtProb_nonneg (h : ℝ) (m : ℕ) : 0 ≤ bdsrExtProb hp h m := ENNReal.toReal_nonneg

theorem bdsrExtProb_le_one (h : ℝ) (m : ℕ) : bdsrExtProb hp h m ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

theorem bdsrExtPgf_eq_tsum {y : ℝ} (hy0 : 0 ≤ y) (h : ℝ) :
    bdsrExtPgf hp y h = ∑' n, bdsrExtProb hp h n * y ^ n := by
  rw [bdsrExtPgf, bdsrExtPgfE, lintegral_pow_extantCount, ENNReal.tsum_toReal_eq
    (fun n => ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _))]
  congr 1; ext n
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hy0, bdsrExtProb, mul_comm]

/-- **The law of the number of extant samples**: `P_h(M = m) = K (1 - u) u^{m - 1}` for `m ≥ 1`,
and `1 - K` at `m = 0`, with `μ' = μ + r ψ`; for every admissible rate and `h ≥ 0`. -/
theorem bdsrExtProb_eq {h : ℝ} (hh : 0 ≤ h) (m : ℕ) :
    bdsrExtProb hp h m = extantPmf lam (mu + r * psi) rho h m := by
  have hl := hp.lam_nonneg
  have hr := hp.rho_nonneg
  set K := extK lam (mu + r * psi) rho h
  have hK := extK_nonneg (mu' := mu + r * psi) hl hr hh
  have hu0 := extU_nonneg (mu' := mu + r * psi) hl hr hh
  have hu1 := extU_lt_one (mu' := mu + r * psi) hl hr hh
  have hq : ∀ n, |extantPmf lam (mu + r * psi) rho h n| ≤ 1 + K := by
    intro n
    cases n with
    | zero => simp only [extantPmf]; rw [abs_le]; constructor <;> linarith
    | succ n =>
      simp only [extantPmf]
      have h1u : 0 ≤ 1 - extU lam (mu + r * psi) rho h := by linarith
      have h0 : 0 ≤ extK lam (mu + r * psi) rho h * (1 - extU lam (mu + r * psi) rho h) *
          extU lam (mu + r * psi) rho h ^ n := by positivity
      rw [abs_of_nonneg h0]
      calc K * (1 - extU lam (mu + r * psi) rho h) * extU lam (mu + r * psi) rho h ^ n
          ≤ K * 1 * 1 := by
            gcongr
            · linarith
            · exact pow_le_one₀ hu0 hu1.le
        _ ≤ 1 + K := by linarith
  have hc : ∀ n, |bdsrExtProb hp h n - extantPmf lam (mu + r * psi) rho h n| ≤ 1 + (1 + K) :=
    fun n => (abs_sub _ _).trans (add_le_add (by
      rw [abs_of_nonneg (bdsrExtProb_nonneg hp h n)]; exact bdsrExtProb_le_one hp h n) (hq n))
  refine sub_eq_zero.1 (eq_zero_of_tsum_mul_pow_eq_zero hc (fun y hy0 hy1 => ?_) m)
  have hy1' : y < 1 := by linarith
  have hP : ∀ n, |bdsrExtProb hp h n| ≤ 1 := fun n => by
    rw [abs_of_nonneg (bdsrExtProb_nonneg hp h n)]; exact bdsrExtProb_le_one hp h n
  simp_rw [sub_mul]
  rw [(summable_mul_pow_of_abs_le hP hy0.le hy1').tsum_sub
    (summable_mul_pow_of_abs_le hq hy0.le hy1'), ← bdsrExtPgf_eq_tsum hp hy0.le,
    ← extantPgf_eq_tsum hl hr hh hy0.le hy1', bdsrExtPgf_eq_extantPgf hp hy0.le hy1'.le hh, sub_self]

/-! ### The integral over the origin -/

theorem extPhi_eq {δ : ℝ} (hδ : δ ≠ 0) (h : ℝ) : extPhi δ h = (exp (δ * h) - 1) / δ := by
  unfold extPhi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => exp (δ * s) / δ)
    (fun x _ => ?_) ((by fun_prop : Continuous fun s => exp (δ * s)).intervalIntegrable _ _)]
  · simp only [mul_zero, exp_zero]; ring
  · have := (((hasDerivAt_id x).const_mul δ).exp).div_const δ
    simp only [id, mul_one] at this
    convert this using 1
    field_simp

theorem le_extPhi {δ : ℝ} (hδ : 0 ≤ δ) {h : ℝ} (hh : 0 ≤ h) : h ≤ extPhi δ h := by
  have : ∫ s in (0 : ℝ)..h, (1 : ℝ) ≤ extPhi δ h :=
    intervalIntegral.integral_mono_on hh (by simp)
      ((by fun_prop : Continuous fun s => exp (δ * s)).intervalIntegrable _ _)
      fun s hs => one_le_exp (mul_nonneg hδ hs.1)
  simpa using this

/-- `u(∞)`: `1` for `λ ≥ μ'`, and `λ ρ/(λ ρ + μ' - λ)` otherwise. -/
noncomputable def extUInf (lam mu' rho : ℝ) : ℝ :=
  if mu' ≤ lam then 1 else lam * rho / (lam * rho + mu' - lam)

theorem extU_eq_one_sub {lam mu' rho h : ℝ} (hl : 0 ≤ lam) (hr : 0 ≤ rho) (hh : 0 ≤ h) :
    extU lam mu' rho h = 1 - (extD lam mu' rho h)⁻¹ := by
  have hD := extD_pos (mu' := mu') hl hr hh
  unfold extU
  field_simp
  unfold extD; ring

theorem tendsto_extU {lam mu' rho : ℝ} (hl : 0 < lam) (hr : 0 < rho) :
    Tendsto (extU lam mu' rho) atTop (𝓝 (extUInf lam mu' rho)) := by
  have ev : (fun h => 1 - (extD lam mu' rho h)⁻¹) =ᶠ[atTop] extU lam mu' rho :=
    (eventually_ge_atTop 0).mono fun h hh => (extU_eq_one_sub hl.le hr.le hh).symm
  refine Tendsto.congr' ev ?_
  unfold extUInf
  split_ifs with hm
  · have hD : Tendsto (extD lam mu' rho) atTop atTop := by
      refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun h hh => ?_)
        (tendsto_atTop_add_const_left atTop 1
          (tendsto_id.const_mul_atTop (mul_pos hl hr)))
      have := le_extPhi (sub_nonneg.2 hm) hh
      unfold extD
      have := mul_le_mul_of_nonneg_left this (mul_pos hl hr).le
      simp only [id]; linarith
    simpa using (tendsto_inv_atTop_zero.comp hD).const_sub 1
  · push Not at hm
    have hδ : lam - mu' < 0 := by linarith
    have hE : Tendsto (fun h => exp ((lam - mu') * h)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hδ)
    have hD : Tendsto (extD lam mu' rho) atTop
        (𝓝 (1 + lam * rho * ((0 - 1) / (lam - mu')))) := by
      have : extD lam mu' rho = fun h => 1 + lam * rho * ((exp ((lam - mu') * h) - 1) / (lam - mu')) := by
        ext h; unfold extD; rw [extPhi_eq hδ.ne]
      rw [this]
      exact ((hE.sub_const 1).div_const _).const_mul _ |>.const_add 1
    have hD0 : 1 + lam * rho * ((0 - 1) / (lam - mu')) ≠ 0 := by
      have : 0 < lam * rho * ((0 - 1) / (lam - mu')) :=
        mul_pos (mul_pos hl hr) (div_pos_of_neg_of_neg (by norm_num) hδ)
      linarith
    convert (hD.inv₀ hD0).const_sub 1 using 2
    have h1 : lam * rho + mu' - lam ≠ 0 := by nlinarith [mul_pos hl hr]
    have h2 : mu' - lam ≠ 0 := by linarith
    have e : 1 + lam * rho * ((0 - 1) / (lam - mu')) = (lam * rho + mu' - lam) / (mu' - lam) := by
      have : lam - mu' ≠ 0 := by linarith
      field_simp; ring
    rw [e, inv_div]
    field_simp
    ring

theorem extUInf_pos {lam mu' rho : ℝ} (hl : 0 < lam) (hr : 0 < rho) : 0 < extUInf lam mu' rho := by
  unfold extUInf; split_ifs with hm
  · norm_num
  · push Not at hm; exact div_pos (mul_pos hl hr) (by nlinarith [mul_pos hl hr])

theorem hasDerivAt_extU {lam mu' rho h : ℝ} (hl : 0 ≤ lam) (hr : 0 ≤ rho) (hh : 0 ≤ h) :
    HasDerivAt (extU lam mu' rho)
      (lam * rho * exp ((lam - mu') * h) / extD lam mu' rho h ^ 2) h := by
  have hD := extD_pos (mu' := mu') hl hr hh
  have hN := (hasDerivAt_extPhi (lam - mu') h).const_mul (lam * rho)
  have hDd : HasDerivAt (extD lam mu' rho) (lam * rho * exp ((lam - mu') * h)) h := by
    show HasDerivAt (fun x => 1 + lam * rho * extPhi (lam - mu') x) _ h
    exact hN.const_add 1
  have := hN.div hDd hD.ne'
  unfold extU
  convert this using 1
  unfold extD at hD ⊢
  field_simp
  ring

/-- **The normaliser of the fossilized birth-death law conditioned on `m` extant samples, with the
origin integrated out**: `Zₘ = ∫₀^∞ P_T(M = m) dT`. -/
noncomputable def fbdExtNorm (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ T in Ioi 0, bdsrLaw hp T (Planar.extantCount ⁻¹' {m})

/-- **`Zₘ = u(∞)^m/(λ m)`**: `1/(λ m)` for `λ ≥ μ + r ψ`, and `(λ ρ/(λ ρ + μ + r ψ - λ))^m/(λ m)`
otherwise. The integrand is the derivative of `u^m/(λ m)`: `K (1 - u) u^{m-1} = u' u^{m-1}/λ`. -/
theorem fbdExtNorm_eq (hl : 0 < lam) (hr : 0 < rho) (m : ℕ) :
    fbdExtNorm hp (m + 1) =
      ENNReal.ofReal (extUInf lam (mu + r * psi) rho ^ (m + 1) / (lam * (m + 1))) := by
  set mu' := mu + r * psi
  set g : ℝ → ℝ := fun T => extU lam mu' rho T ^ (m + 1) / (lam * (m + 1))
  set g' : ℝ → ℝ := fun T => extantPmf lam mu' rho T (m + 1)
  have hm : (0 : ℝ) < lam * (m + 1) := by positivity
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have hD := extD_pos (mu' := mu') hl.le hr.le hx
    have := ((hasDerivAt_extU (mu' := mu') hl.le hr.le hx).pow (m + 1)).div_const (lam * (m + 1))
    convert this using 1
    simp only [g', extantPmf, extK]
    rw [extU_eq_one_sub hl.le hr.le hx]
    field_simp
    push_cast
    ring
  have hg'0 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g' x := fun x hx => by
    have := extK_nonneg (mu' := mu') hl.le hr.le (le_of_lt hx)
    have := extU_nonneg (mu' := mu') hl.le hr.le (le_of_lt hx)
    have := extU_lt_one (mu' := mu') hl.le hr.le (le_of_lt hx)
    have : 0 ≤ 1 - extU lam mu' rho x := by linarith
    simp only [g', extantPmf]; positivity
  have hlim : Tendsto g atTop (𝓝 (extUInf lam mu' rho ^ (m + 1) / (lam * (m + 1)))) :=
    ((tendsto_extU hl hr).pow (m + 1)).div_const _
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hg'0 hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'0 hlim
  have hg0 : g 0 = 0 := by
    simp only [g, extU, extPhi_zero, mul_zero, zero_div]; simp
  rw [hg0, sub_zero] at hval
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hg'0))]
  unfold fbdExtNorm
  refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
  have hP := bdsrExtProb_eq hp (le_of_lt hT) (m + 1)
  simp only [g']
  rw [← hP, bdsrExtProb, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **`Zₘ = 1/(λ m)` for `λ ≥ μ + r ψ`**: free of `μ`, `ψ` and `ρ`; Gernhard's value at `ψ = 0`. -/
theorem fbdExtNorm_eq_of_le (hl : 0 < lam) (hr : 0 < rho) (hle : mu + r * psi ≤ lam) (m : ℕ) :
    fbdExtNorm hp (m + 1) = ENNReal.ofReal (1 / (lam * (m + 1))) := by
  rw [fbdExtNorm_eq hp hl hr, extUInf]; simp [hle]

/-- **`0 < Zₘ < ∞`** for `m ≥ 1`, `λ, ρ > 0`, every `μ, ψ ≥ 0` and `r ∈ [0, 1]`: the law
conditioned on `m` extant samples, with the origin integrated out, is proper for all rates. -/
theorem fbdExtNorm_pos (hl : 0 < lam) (hr : 0 < rho) (m : ℕ) : 0 < fbdExtNorm hp (m + 1) := by
  rw [fbdExtNorm_eq hp hl hr]
  exact ENNReal.ofReal_pos.2 (div_pos (pow_pos (extUInf_pos hl hr) _) (by positivity))

theorem fbdExtNorm_ne_top (hl : 0 < lam) (hr : 0 < rho) (m : ℕ) : fbdExtNorm hp (m + 1) ≠ ⊤ := by
  rw [fbdExtNorm_eq hp hl hr]; exact ENNReal.ofReal_ne_top

end PhyloLean
