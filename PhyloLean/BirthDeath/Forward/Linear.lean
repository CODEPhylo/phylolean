import PhyloLean.BirthDeath.Forward.Extinction

/-!
# The linear first-step equation

Many quantities of the birth-death-sampling process from one lineage at height `h` satisfy, by the
first step, a linear equation

  `q h = (c/4) e^{-r h} + ∫₀ʰ e^{-r (h - y)} (2 λ p₀(y) q(y) + σ(y)) dy`:

the lineage reaches the present (weight `c/4 = ρ` or `0`), or at its first event the quantity is
carried by one daughter while the other leaves no sampled descendant (`2 λ p₀ q`), or comes from a
source `σ` (a sampling, or a birth with both daughters sampled). Its unique bounded solution is

  `q h = g h · (c + ∫₀ʰ σ(s) / g(s) ds)`,

with `g` the solution of its equation (`EdgeSolution`; `1/B²` in Stadler's closed form): the source
at `s` is carried to `h` along an edge with no other sampled descendant, of weight `g h / g s`.

| Object | Meaning |
|---|---|
| `edgeLin g c σ h` | `g h · (c + ∫₀ʰ σ / g)` |
| `linG c σ h` | the same with Stadler's `g` |

| Theorem | Statement |
|---|---|
| `integral_mul_primitive_swap` | Fubini on the triangle `0 ≤ s ≤ y ≤ h` |
| `EdgeSolution.g_eq_integral` | `g h = e^{-r (h - s)} g s + ∫ₛʰ e^{-r (h - y)} 2 λ p₀ g`, from `g`'s equation |
| `EdgeSolution.edgeLin_eq` | `edgeLin g c σ` solves the equation |
| `EdgeSolution.eq_edgeLin` | **a bounded measurable solution with `p` the probability of no sampled descendant is `edgeLin g c σ`** |
| `bdsG_eq_integral`, `linG_eq`, `eq_linG` | the three with Stadler's closed forms, for `c₁ > 0`, `c₂ > -1` |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho : ℝ} (hp : BdsParams lam mu psi rho)

/-! ### Fubini on a triangle -/

omit hp in
theorem setIntegral_Ioc_le {φ : ℝ → ℝ} {h y : ℝ} (hy : y ∈ Ioc 0 h) :
    ∫ s in (0 : ℝ)..y, φ s = ∫ s in Ioc 0 h, if s ≤ y then φ s else 0 := by
  have e : (fun s => if s ≤ y then φ s else 0) = (Iic y).indicator φ := by
    funext s; simp [indicator_apply]
  rw [intervalIntegral.integral_of_le hy.1.le, e, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, min_eq_right hy.2]

omit hp in
theorem setIntegral_Ioc_ge {F : ℝ → ℝ} {h s : ℝ} (hs : s ∈ Ioc 0 h) :
    ∫ y in s..h, F y = ∫ y in Ioc 0 h, if s ≤ y then F y else 0 := by
  have e : (fun y => if s ≤ y then F y else 0) = (Ici s).indicator F := by
    funext y; simp [indicator_apply]
  have hset : Ioc 0 h ∩ Ici s = Icc s h := by
    ext y; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hs.1.trans_le h1, h2⟩, h1⟩
  rw [intervalIntegral.integral_of_le hs.2, e, setIntegral_indicator measurableSet_Ici, hset,
    integral_Icc_eq_integral_Ioc]

omit hp in
/-- **Fubini on the triangle `0 ≤ s ≤ y ≤ h`.** -/
theorem integral_mul_primitive_swap {F φ : ℝ → ℝ} {h CF Cφ : ℝ} (hh : 0 ≤ h)
    (hF : Measurable F) (hφ : Measurable φ) (hFC : ∀ y ∈ Icc 0 h, |F y| ≤ CF)
    (hφC : ∀ y ∈ Icc 0 h, |φ y| ≤ Cφ) :
    ∫ y in (0 : ℝ)..h, F y * ∫ s in (0 : ℝ)..y, φ s
      = ∫ s in (0 : ℝ)..h, φ s * ∫ y in s..h, F y := by
  set I := Ioc (0 : ℝ) h
  have hfin : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  set f : ℝ → ℝ → ℝ := fun y s => if s ≤ y then F y * φ s else 0
  have hfm : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((hF.comp measurable_fst).mul (hφ.comp measurable_snd)) measurable_const
  have hint : Integrable (Function.uncurry f) ((volume.restrict I).prod (volume.restrict I)) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (CF * Cφ) ?_
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun z hz => ?_
    have h1 := hFC z.1 (Ioc_subset_Icc_self hz.1)
    have h2 := hφC z.2 (Ioc_subset_Icc_self hz.2)
    simp only [Function.uncurry, f]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    · simp only [norm_zero]
      exact mul_nonneg ((abs_nonneg _).trans h1) ((abs_nonneg _).trans h2)
  rw [intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hh]
  calc ∫ y in I, F y * ∫ s in (0 : ℝ)..y, φ s = ∫ y in I, ∫ s in I, f y s := by
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
        rw [setIntegral_Ioc_le hy, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        simp only [f]; split_ifs <;> simp
    _ = ∫ s in I, ∫ y in I, f y s := integral_integral_swap hint
    _ = ∫ s in I, φ s * ∫ y in s..h, F y := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [setIntegral_Ioc_ge hs, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [f]; split_ifs <;> simp [mul_comm]

/-! ### The solution, from the equations of `p₀` and `g` -/

/-- `g h · (c + ∫₀ʰ σ / g)`. -/
noncomputable def edgeLin (g : ℝ → ℝ) (c : ℝ) (σ : ℝ → ℝ) (h : ℝ) : ℝ :=
  g h * (c + ∫ s in (0 : ℝ)..h, σ s / g s)

namespace EdgeSolution

variable {p₀ g : ℝ → ℝ} (sol : EdgeSolution lam mu psi rho p₀ g)
include sol

include hp in
/-- **`g h = e^{-r (h - s)} g s + ∫ₛʰ r e^{-r (h - y)} (λ/r · 2 p₀ g)`**, from `g`'s equation: an edge
from `h` down to `s` with no other sampled descendant. -/
theorem g_eq_integral {s h : ℝ} (hs : 0 ≤ s) (hsh : s ≤ h) :
    g h = exp (-(bdsRate lam mu psi * (h - s))) * g s +
      ∫ y in s..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        (lam / bdsRate lam mu psi * (2 * p₀ y * g y)) := by
  set r := bdsRate lam mu psi with hr_def
  have hr0 : r ≠ 0 := hp.rate_pos.ne'
  have hmem : ∀ y ∈ uIcc s h, 0 ≤ y := fun y hy => by
    rw [uIcc_of_le hsh] at hy; exact hs.trans hy.1
  have hF : ∀ y ∈ uIcc s h, HasDerivAt (fun y => exp (-(r * (h - y))) * g y)
      (r * exp (-(r * (h - y))) * (lam / r * (2 * p₀ y * g y))) y := by
    intro y hy
    have he : HasDerivAt (fun y => exp (-(r * (h - y)))) (exp (-(r * (h - y))) * r) y := by
      have := ((((hasDerivAt_id y).const_sub h).const_mul r).neg).exp
      simpa using this
    convert he.mul (sol.hasDerivAt_g y (hmem y hy)) using 1
    have : lam + mu + psi = r := rfl
    rw [this]
    field_simp
    ring
  have hint : IntervalIntegrable (fun y => r * exp (-(r * (h - y))) * (lam / r * (2 * p₀ y * g y)))
      volume s h := by
    refine ContinuousOn.intervalIntegrable ?_
    have hP := sol.continuousOn_p₀.mono fun y hy => hmem y hy
    have hg := sol.continuousOn_g.mono fun y hy => hmem y hy
    exact (continuousOn_const.mul (by fun_prop)).mul
      (continuousOn_const.mul ((continuousOn_const.mul hP).mul hg))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp


include hp in
theorem exists_bound_div_g {σ : ℝ → ℝ} {Cσ : ℝ} (hσC : ∀ s, |σ s| ≤ Cσ) (h : ℝ) :
    ∃ C, ∀ s ∈ Icc 0 h, |σ s / g s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := h)).exists_bound_of_continuousOn
    (f := fun s => 1 / g s)
    (continuousOn_const.div (sol.continuousOn_g.mono fun s hs => hs.1)
      fun s hs => (sol.g_pos _ hs.1).ne')
  refine ⟨Cσ * C, fun s hs => ?_⟩
  have h1 := hC s hs
  rw [Real.norm_eq_abs] at h1
  rw [div_eq_mul_one_div, abs_mul]
  exact mul_le_mul (hσC s) h1 (abs_nonneg _) ((abs_nonneg _).trans (hσC s))

include hp in
theorem continuousOn_edgeLin {σ : ℝ → ℝ} (hσm : Measurable σ) {Cσ : ℝ}
    (hσC : ∀ s, |σ s| ≤ Cσ) (c : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ContinuousOn (edgeLin g c σ) (Icc 0 h) := by
  obtain ⟨C, hC⟩ := sol.exists_bound_div_g hp hσC h
  have hprim : ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, σ s / g s) (Icc 0 h) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := h)
      (μ := volume) (f := fun s => σ s / g s)
      (by rw [uIcc_of_le hh]
          exact IntegrableOn.of_bound measure_Icc_lt_top
            (hσm.div sol.measurable_g).aestronglyMeasurable C
            (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => by
              rw [Real.norm_eq_abs]; exact hC s hs))
    rwa [uIcc_of_le hh] at this
  exact (sol.continuousOn_g.mono fun s (hs : s ∈ Icc 0 h) => hs.1).mul
    (continuousOn_const.add hprim)

include hp in
/-- **`edgeLin g c σ` solves the linear first-step equation.** -/
theorem edgeLin_eq {σ : ℝ → ℝ} (hσm : Measurable σ) {Cσ : ℝ} (hσC : ∀ s, |σ s| ≤ Cσ) (c : ℝ) {h : ℝ}
    (hh : 0 ≤ h) :
    edgeLin g c σ h = c / 4 * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        (lam / bdsRate lam mu psi * (2 * p₀ y * edgeLin g c σ y) +
          σ y / bdsRate lam mu psi) := by
  have hr0 : bdsRate lam mu psi ≠ 0 := hp.rate_pos.ne'
  set φ := fun s => σ s / g s with hφ_def
  set Φ := fun x => ∫ s in (0 : ℝ)..x, φ s with hΦ_def
  set k := fun y => bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
    (lam / bdsRate lam mu psi * (2 * p₀ y * g y)) with hk_def
  set e := fun s => exp (-(bdsRate lam mu psi * (h - s))) * σ s with he_def
  have hPc : ContinuousOn (p₀) (Icc 0 h) :=
    sol.continuousOn_p₀.mono fun y hy => hy.1
  have hgc : ContinuousOn (g) (Icc 0 h) :=
    sol.continuousOn_g.mono fun y hy => hy.1
  have hkc : ContinuousOn k (Icc 0 h) :=
    (continuousOn_const.mul (by fun_prop)).mul
      (continuousOn_const.mul ((continuousOn_const.mul hPc).mul hgc))
  have hkm : Measurable k :=
    (measurable_const.mul (by fun_prop)).mul
      (measurable_const.mul ((measurable_const.mul sol.measurable_p₀).mul sol.measurable_g))
  obtain ⟨Cφ, hCφ⟩ := sol.exists_bound_div_g hp hσC h
  have hφm : Measurable φ := hσm.div sol.measurable_g
  have hφi : IntervalIntegrable φ volume 0 h := intervalIntegrable_of_bound hφm hh hCφ
  have hΦc : ContinuousOn Φ (Icc 0 h) := by
    have h2 := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := h)
      (μ := volume) (f := φ)
      (by rw [uIcc_of_le hh]
          exact IntegrableOn.of_bound measure_Icc_lt_top hφm.aestronglyMeasurable Cφ
            (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => by
              rw [Real.norm_eq_abs]; exact hCφ s hs))
    rwa [uIcc_of_le hh] at h2
  obtain ⟨Ck, hCk⟩ := isCompact_Icc.exists_bound_of_continuousOn hkc
  have hii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 h) → IntervalIntegrable f volume 0 h :=
    fun hf => ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hh])
  have hei : IntervalIntegrable e volume 0 h :=
    intervalIntegrable_of_bound (C := 1 * Cσ)
      ((by fun_prop : Measurable fun s => exp (-(bdsRate lam mu psi * (h - s)))).mul hσm) hh
      fun s (hs : s ∈ Icc 0 h) => by
        show |exp (-(bdsRate lam mu psi * (h - s))) * σ s| ≤ _
        rw [abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul (exp_le_one_iff.2 (by nlinarith [hp.rate_pos, hs.2])) (hσC s)
          (abs_nonneg _) zero_le_one
  have hsplit : ∀ y ∈ uIcc 0 h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
      (lam / bdsRate lam mu psi * (2 * p₀ y * edgeLin g c σ y) +
        σ y / bdsRate lam mu psi) = c * k y + k y * Φ y + e y := by
    intro y _
    have hy : edgeLin g c σ y = g y * (c + Φ y) := rfl
    rw [hy]
    simp only [k, e]
    field_simp
  have i1 : IntervalIntegrable (fun y => c * k y) volume 0 h := (hii hkc).const_mul c
  have i2 : IntervalIntegrable (fun y => k y * Φ y) volume 0 h := hii (hkc.mul hΦc)
  have i12 : IntervalIntegrable (fun y => c * k y + k y * Φ y) volume 0 h := i1.add i2
  rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_add i12 hei,
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul]
  have hk0 : ∫ y in (0 : ℝ)..h, k y
      = g h - exp (-(bdsRate lam mu psi * h)) * (1 / 4) := by
    have := sol.g_eq_integral hp le_rfl hh
    rw [sol.g_zero, sub_zero] at this
    simp only [k]
    linarith
  have hkΦ : ∫ y in (0 : ℝ)..h, k y * Φ y
      = g h * Φ h - ∫ s in (0 : ℝ)..h, e s := by
    have hsw := integral_mul_primitive_swap (F := k) (φ := φ) hh hkm hφm
      (fun y hy => by rw [← Real.norm_eq_abs]; exact hCk y hy) hCφ
    refine hsw.trans ?_
    have hin : ∀ s ∈ uIcc 0 h, φ s * ∫ y in s..h, k y
        = g h * φ s - e s := by
      intro s hs
      rw [uIcc_of_le hh] at hs
      have := sol.g_eq_integral hp hs.1 hs.2
      have hg0 : g s ≠ 0 := (sol.g_pos _ hs.1).ne'
      have hks : ∫ y in s..h, k y
          = g h - exp (-(bdsRate lam mu psi * (h - s))) * g s := by
        simp only [k]; linarith
      rw [hks]
      simp only [φ, e]
      field_simp
    rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_sub (hφi.const_mul _) hei,
      intervalIntegral.integral_const_mul]
  rw [hk0, hkΦ]
  show g h * (c + Φ h) = _
  ring

/-- **Uniqueness**: a bounded measurable solution of the linear first-step equation, with `p` the
probability of no sampled descendant, is `edgeLin g c σ`. -/
theorem eq_edgeLin (hl : 0 < lam) 
    {σ : ℝ → ℝ} (hσm : Measurable σ) {Cσ : ℝ} (hσC : ∀ s, |σ s| ≤ Cσ) (c : ℝ)
    {q : ℝ → ℝ} (hqm : Measurable q) (hq1 : ∀ y, |q y| ≤ 1)
    (heq : ∀ h, 0 ≤ h → q h = c / 4 * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        (lam / bdsRate lam mu psi * (2 * bdsExt hp y * q y) + σ y / bdsRate lam mu psi))
    {H : ℝ} (hH : 0 ≤ H) : q H = edgeLin g c σ H := by
  have hr := hp.rate_pos
  have hr0 : bdsRate lam mu psi ≠ 0 := hr.ne'
  have hGc := sol.continuousOn_edgeLin hp hσm hσC c hH
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hGc
  set G := edgeLin g c σ
  set d := fun y => q y - G y with hd_def
  have hCσ : 0 ≤ Cσ := (abs_nonneg _).trans (hσC 0)
  have hdC : ∀ y ∈ Icc 0 H, |d y| ≤ 1 + M := fun y hy => by
    have h3 := hM y hy; rw [Real.norm_eq_abs] at h3
    calc |d y| ≤ |q y| + |G y| := abs_sub _ _
      _ ≤ 1 + M := by linarith [hq1 y]
  have hdi : ∀ h ∈ Icc 0 H, IntervalIntegrable d volume 0 h := fun h hh =>
    (intervalIntegrable_of_bound hqm hh.1 (C := 1) fun y _ => hq1 y).sub
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hh.1]; exact hGc.mono (Icc_subset_Icc_right hh.2)))
  have key : ∀ h ∈ Icc 0 H, |d h| ≤ 2 * lam * ∫ y in (0 : ℝ)..h, |d y| := by
    intro h hh
    have hsub : ∀ y ∈ Icc 0 h, y ∈ Icc 0 H := fun y hy => ⟨hy.1, hy.2.trans hh.2⟩
    have hGc' : ContinuousOn G (Icc 0 h) := hGc.mono fun y hy => hsub y hy
    have hPc : ContinuousOn (p₀) (Icc 0 h) :=
      sol.continuousOn_p₀.mono fun y hy => hy.1
    have he : ∀ y ∈ Icc 0 h, exp (-(bdsRate lam mu psi * (h - y))) ≤ 1 := fun y hy =>
      exp_le_one_iff.2 (by nlinarith [hy.2])
    have hsrc : IntervalIntegrable (fun y => bdsRate lam mu psi *
        exp (-(bdsRate lam mu psi * (h - y))) * (σ y / bdsRate lam mu psi)) volume 0 h :=
      intervalIntegrable_of_bound (C := Cσ)
        ((measurable_const.mul (by fun_prop)).mul (hσm.div_const _)) hh.1
        fun y (hy : y ∈ Icc 0 h) => by
          show |bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
            (σ y / bdsRate lam mu psi)| ≤ Cσ
          rw [show bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
            (σ y / bdsRate lam mu psi) = exp (-(bdsRate lam mu psi * (h - y))) * σ y by
              field_simp, abs_mul, abs_of_pos (exp_pos _)]
          calc exp (-(bdsRate lam mu psi * (h - y))) * |σ y| ≤ 1 * Cσ :=
                mul_le_mul (he y hy) (hσC y) (abs_nonneg _) zero_le_one
            _ = Cσ := one_mul _
    have hi1 : IntervalIntegrable (fun y => bdsRate lam mu psi *
        exp (-(bdsRate lam mu psi * (h - y))) *
        (lam / bdsRate lam mu psi * (2 * bdsExt hp y * q y) + σ y / bdsRate lam mu psi))
        volume 0 h := by
      have e : (fun y => bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
          (lam / bdsRate lam mu psi * (2 * bdsExt hp y * q y) + σ y / bdsRate lam mu psi))
          = (fun y => 2 * lam * exp (-(bdsRate lam mu psi * (h - y))) * bdsExt hp y * q y) +
            (fun y => bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
              (σ y / bdsRate lam mu psi)) := by
        funext y; simp only [Pi.add_apply]; field_simp
      rw [e]
      refine IntervalIntegrable.add ?_ hsrc
      refine intervalIntegrable_of_bound (C := 2 * lam * 1 * 1 * 1)
        ((((measurable_const.mul (by fun_prop : Measurable fun y =>
          exp (-(bdsRate lam mu psi * (h - y))))).mul (measurable_bdsExt hp)).mul hqm)) hh.1
        fun y (hy : y ∈ Icc 0 h) => ?_
      show |2 * lam * exp (-(bdsRate lam mu psi * (h - y))) * bdsExt hp y * q y| ≤ _
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * lam),
        abs_of_pos (exp_pos _), abs_of_nonneg (bdsExt_nonneg hp y)]
      have := he y hy; have := bdsExt_le_one hp y; have := bdsExt_nonneg hp y
      have := hq1 y
      gcongr
    have hi2 : IntervalIntegrable (fun y => bdsRate lam mu psi *
        exp (-(bdsRate lam mu psi * (h - y))) *
        (lam / bdsRate lam mu psi * (2 * p₀ y * G y) +
          σ y / bdsRate lam mu psi)) volume 0 h := by
      have e : (fun y => bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
          (lam / bdsRate lam mu psi * (2 * p₀ y * G y) +
            σ y / bdsRate lam mu psi))
          = (fun y => bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
            (lam / bdsRate lam mu psi * (2 * p₀ y * G y))) +
            (fun y => bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
              (σ y / bdsRate lam mu psi)) := by
        funext y; simp only [Pi.add_apply]; ring
      rw [e]
      refine IntervalIntegrable.add (ContinuousOn.intervalIntegrable ?_) hsrc
      rw [uIcc_of_le hh.1]
      exact (continuousOn_const.mul (by fun_prop)).mul
        (continuousOn_const.mul ((continuousOn_const.mul hPc).mul hGc'))
    have hdh : d h = ∫ y in (0 : ℝ)..h, 2 * lam * exp (-(bdsRate lam mu psi * (h - y))) *
        p₀ y * d y := by
      show q h - G h = _
      rw [heq h hh.1, show G h = _ from sol.edgeLin_eq hp hσm hσC c hh.1, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hh.1] at hy
      simp only [d, sol.bdsExt_eq hp hy.1]
      field_simp
      ring
    rw [hdh]
    refine (intervalIntegral.abs_integral_le_integral_abs hh.1).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hh.1 ?_ ((hdi h hh).abs.const_mul _) fun y hy => ?_
    · have e : (fun y => 2 * lam * exp (-(bdsRate lam mu psi * (h - y))) *
            p₀ y * d y)
          = (fun y => 2 * lam * exp (-(bdsRate lam mu psi * (h - y))) * p₀ y * q y) -
            (fun y => 2 * lam * exp (-(bdsRate lam mu psi * (h - y))) * p₀ y * G y) := by
        funext y; simp only [d, Pi.sub_apply]; ring
      refine IntervalIntegrable.abs ?_
      rw [e]
      refine IntervalIntegrable.sub ?_ (ContinuousOn.intervalIntegrable ?_)
      · refine intervalIntegrable_of_bound (C := 2 * lam * 1 * 1 * 1)
          ((((measurable_const.mul (by fun_prop : Measurable fun y =>
            exp (-(bdsRate lam mu psi * (h - y))))).mul sol.measurable_p₀).mul hqm)) hh.1
          fun y (hy : y ∈ Icc 0 h) => ?_
        have hP1 : |p₀ y| ≤ 1 := by
          rw [← sol.bdsExt_eq hp hy.1, abs_of_nonneg (bdsExt_nonneg hp y)]
          exact bdsExt_le_one hp y
        show |2 * lam * exp (-(bdsRate lam mu psi * (h - y))) * p₀ y * q y| ≤ _
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * lam),
          abs_of_pos (exp_pos _)]
        have := he y hy; have := hq1 y
        gcongr
      · rw [uIcc_of_le hh.1]
        exact ((continuousOn_const.mul (by fun_prop)).mul hPc).mul hGc'
    · have hP1 : |p₀ y| ≤ 1 := by
        rw [← sol.bdsExt_eq hp hy.1, abs_of_nonneg (bdsExt_nonneg hp y)]
        exact bdsExt_le_one hp y
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * lam),
        abs_of_pos (exp_pos _)]
      have := he y hy
      calc 2 * lam * exp (-(bdsRate lam mu psi * (h - y))) * |p₀ y| * |d y|
          ≤ 2 * lam * 1 * 1 * |d y| := by gcongr
        _ = _ := by ring
  have := eq_zero_of_abs_le_integral hdi (by have := hl.le; positivity) hdC key H ⟨hH, le_rfl⟩
  exact sub_eq_zero.1 this

end EdgeSolution

/-! ### With Stadler's closed forms -/

include hp in
theorem continuousOn_bdsG (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) : ContinuousOn (bdsG lam mu psi rho) (Ici 0) :=
  (edgeSolution_bds hp hl hc1 hc2).continuousOn_g

variable (lam mu psi rho) in
/-- `g h · (c + ∫₀ʰ σ / g)`. -/
noncomputable def linG (c : ℝ) (σ : ℝ → ℝ) (h : ℝ) : ℝ :=
  bdsG lam mu psi rho h * (c + ∫ s in (0 : ℝ)..h, σ s / bdsG lam mu psi rho s)

include hp in
/-- **`g h = e^{-r (h - s)} g s + ∫ₛʰ r e^{-r (h - y)} (λ/r · 2 p₀ g)`**, from `g`'s equation: an edge
from `h` down to `s` with no other sampled descendant. -/
theorem bdsG_eq_integral (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {s h : ℝ} (hs : 0 ≤ s) (hsh : s ≤ h) :
    bdsG lam mu psi rho h = exp (-(bdsRate lam mu psi * (h - s))) * bdsG lam mu psi rho s +
      ∫ y in s..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        (lam / bdsRate lam mu psi * (2 * bdsP0 lam mu psi rho y * bdsG lam mu psi rho y)) :=
  (edgeSolution_bds hp hl hc1 hc2).g_eq_integral hp hs hsh

include hp in
theorem exists_bound_div_bdsG (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {σ : ℝ → ℝ} {Cσ : ℝ} (hσC : ∀ s, |σ s| ≤ Cσ) (h : ℝ) :
    ∃ C, ∀ s ∈ Icc 0 h, |σ s / bdsG lam mu psi rho s| ≤ C :=
  (edgeSolution_bds hp hl hc1 hc2).exists_bound_div_g hp hσC h

include hp in
theorem continuousOn_linG (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {σ : ℝ → ℝ} (hσm : Measurable σ) {Cσ : ℝ}
    (hσC : ∀ s, |σ s| ≤ Cσ) (c : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ContinuousOn (linG lam mu psi rho c σ) (Icc 0 h) :=
  (edgeSolution_bds hp hl hc1 hc2).continuousOn_edgeLin hp hσm hσC c hh

include hp in
/-- **`linG c σ` solves the linear first-step equation.** -/
theorem linG_eq (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho)
    {σ : ℝ → ℝ} (hσm : Measurable σ) {Cσ : ℝ} (hσC : ∀ s, |σ s| ≤ Cσ) (c : ℝ) {h : ℝ}
    (hh : 0 ≤ h) :
    linG lam mu psi rho c σ h = c / 4 * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        (lam / bdsRate lam mu psi * (2 * bdsP0 lam mu psi rho y * linG lam mu psi rho c σ y) +
          σ y / bdsRate lam mu psi) :=
  (edgeSolution_bds hp hl hc1 hc2).edgeLin_eq hp hσm hσC c hh

/-- **Uniqueness**: a bounded measurable solution of the linear first-step equation, with `p` the
probability of no sampled descendant, is `linG c σ`. -/
theorem eq_linG (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho)
    {σ : ℝ → ℝ} (hσm : Measurable σ) {Cσ : ℝ} (hσC : ∀ s, |σ s| ≤ Cσ) (c : ℝ)
    {q : ℝ → ℝ} (hqm : Measurable q) (hq1 : ∀ y, |q y| ≤ 1)
    (heq : ∀ h, 0 ≤ h → q h = c / 4 * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        (lam / bdsRate lam mu psi * (2 * bdsExt hp y * q y) + σ y / bdsRate lam mu psi))
    {H : ℝ} (hH : 0 ≤ H) : q H = linG lam mu psi rho c σ H :=
  (edgeSolution_bds hp hl hc1 hc2).eq_edgeLin hp hl hσm hσC c hqm hq1 heq hH

end PhyloLean
