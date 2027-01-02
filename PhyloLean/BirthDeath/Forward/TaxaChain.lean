import PhyloLean.BirthDeath.Forward.EpochAgesCPP

/-!
# The samples of a birth-death-sampling process as a chain

With rates that vary with age there is no forward process in this library, and the total mass of the
fossilized birth-death density, over the number of samples and their ages, is computed here from the
equations of `p₀` and `g` alone. Written for functions of age (#112): the birth rate `λ`, the
sampling rate `ψ`, `p₀`, `g` and `u = ∫ λ g`, with `p₀` and `g` solutions of the equations of the
process off a countable set of ages (`SAProcess`).

**The chain.** The samples of a planar tree, left to right, are a chain in their ages. A sample of
age `x` whose right neighbour has the age `y` is a tip, with the factor `tip(x)`, and the gap to
the neighbour is above both, with the mass `u(T) - u(max x y)`; or it is a sampled ancestor, older
than the neighbour, with the factor `ψ(x) (1 - r)`. The sum is the kernel `taxaKer`, and the last
sample is a tip. The ages are against `δ₀ + Leb` on `[0, T]` (`taxaRef`).

**The sum over the lengths.** The sum `F` over the lengths of the chains that start at `x` solves
`F = tip + ∫ k(·, y) F(y)`. With `K(x) = exp ∫ₓᵀ λ (1 - p₀)` and `H = K (1 - p₀) / g` a solution is
`F = tip · K + ψ (1 - r) H` (`taxaF_eq`), by `H' = -K ψ (r + (1 - r) p₀) / g - ψ (1 - r) H`, and for
`ρ > 0` it is at most a multiple of its first two terms, so it is the sum (`tsum_chainIter_eq`). Its
integral is `(1 - p₀(T)) / g(T)` (`tsum_lintegral_taxaChain`).

**A gap marked.** Given the root age one of the free gaps is at the root. A chain with a free gap
marked is two chains (`chainMark_succ`), and the sum is the square (`tsum_lintegral_chainMark`).

| Object | Meaning |
|---|---|
| `SAProcess` | `p₀` and `g` solve the equations of the process |
| `taxaF` | the density of the age of the leftmost sample, over every number of samples |
| `chainIter k ν f n`, `chainMark k ν f n` | the weight of a chain of `n + 1` states by its first one, the others integrated out; the same with a marked gap |
| `chainWeight k f n`, `chainWeightMark k f n` | the same weights as functions of all the states |
| `taxaKer`, `taxaRef T` | the kernel of the samples; `δ₀ + Leb` on `[0, T]` |

| Theorem | Statement |
|---|---|
| `tsum_chainIter_eq` | a solution of the equation at most a multiple of the first two terms is the sum over the lengths |
| `lintegral_chainWeight`, `lintegral_chainWeightMark` | the integrals over all the states |
| `tsum_lintegral_chainMark` | **with a gap marked the sum is the square** |
| `taxaF_eq`, `lintegral_Icc_taxaF` | **`taxaF` solves the equation of the chain, and its integral is `(1 - p₀(T)) / g(T)`** |
| `tsum_lintegral_taxaChain` | **the chains of every length sum to `(1 - p₀(T)) / g(T)`**, for `ρ, T > 0` |
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lamF muF psiF p0 g u : ℝ → ℝ} {rho rem T : ℝ}

/-! ### The equations of the process -/

/-- The probability `p₀` of no sample and the function `g` solve the equations of the
birth-death-sampling process with the rates `λ, μ, ψ`, off a countable set of ages, from the values
at the present for the sampling probability `ρ`. -/
structure SAProcess (lamF muF psiF p0 g : ℝ → ℝ) (rho : ℝ) : Prop where
  p0_zero : p0 0 = 1 - rho
  g_zero : g 0 = 1 / 4
  p0_mem : ∀ t, 0 ≤ t → p0 t ∈ Icc (0 : ℝ) 1
  continuousOn_p0 : ContinuousOn p0 (Ici 0)
  measurable_p0 : Measurable p0
  measurable_psi : Measurable psiF
  psi_nonneg : ∀ t, 0 ≤ t → 0 ≤ psiF t
  psi_le : ∃ L, ∀ t, 0 ≤ t → psiF t ≤ L
  deriv : ∃ S : Set ℝ, S.Countable ∧ ∀ t, 0 < t → t ∉ S → ContinuousAt lamF t ∧
    HasDerivAt p0 (muF t - (lamF t + muF t + psiF t) * p0 t + lamF t * p0 t ^ 2) t ∧
    HasDerivAt g (-(lamF t + muF t + psiF t) * g t + 2 * lamF t * p0 t * g t) t

/-! ### The solution -/

/-- `∫₀ˣ λ (1 - p₀)`. -/
noncomputable def taxaL (lamF p0 : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, lamF t * (1 - p0 t)

/-- `K(x) = exp ∫ₓᵀ λ (1 - p₀)`. -/
noncomputable def taxaK (lamF p0 : ℝ → ℝ) (T x : ℝ) : ℝ :=
  Real.exp (taxaL lamF p0 T - taxaL lamF p0 x)

/-- `H(x) = K(x) (1 - p₀(x)) / g(x)`. -/
noncomputable def taxaH (lamF p0 g : ℝ → ℝ) (T x : ℝ) : ℝ :=
  taxaK lamF p0 T x * ((1 - p0 x) / g x)

/-- The density of the age of the leftmost sample, the number of samples summed over. -/
noncomputable def taxaF (lamF psiF p0 g : ℝ → ℝ) (rho rem T x : ℝ) : ℝ :=
  saTipOf psiF p0 g rho rem x * taxaK lamF p0 T x +
    (if x = 0 then 0 else psiF x * (1 - rem) * taxaH lamF p0 g T x)

theorem taxaK_self : taxaK lamF p0 T T = 1 := by simp [taxaK]

theorem taxaK_pos (x : ℝ) : 0 < taxaK lamF p0 T x := Real.exp_pos _

section Analysis

variable (h : SARateFns lamF g) (hp : SAProcess lamF muF psiF p0 g rho)
include h hp

theorem intervalIntegrable_taxaL {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun t => lamF t * (1 - p0 t)) volume a b := by
  obtain ⟨L, hL⟩ := h.lam_le
  refine (intervalIntegrable_const (c := L)).mono_fun
    (h.measurable_lam.mul (measurable_const.sub hp.measurable_p0)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_)
  have h0 : 0 ≤ t := (le_min ha hb).trans ht.1.le
  have h1 := h.lam_pos t h0
  have h2 := hp.p0_mem t h0
  have h3 : (0 : ℝ) ≤ 1 - p0 t := sub_nonneg.2 h2.2
  beta_reduce
  rw [Real.norm_of_nonneg (mul_nonneg h1.le h3), Real.norm_of_nonneg (h1.le.trans (hL t h0))]
  calc lamF t * (1 - p0 t) ≤ lamF t * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ h1.le
        linarith [h2.1]
    _ ≤ L := by rw [mul_one]; exact hL t h0

theorem continuousOn_taxaL (T : ℝ) : ContinuousOn (taxaL lamF p0) (Icc 0 T) := by
  rcases le_or_gt 0 T with hT | hT
  · have := intervalIntegral.continuousOn_primitive_interval
      (f := fun t => lamF t * (1 - p0 t)) (μ := volume) (a := 0) (b := T)
      (by rw [uIcc_of_le hT]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1
            (intervalIntegrable_taxaL h hp le_rfl hT))
    rwa [uIcc_of_le hT] at this
  · rw [Icc_eq_empty (not_le.2 hT)]; exact continuousOn_empty _

theorem continuousOn_taxaK (T : ℝ) : ContinuousOn (taxaK lamF p0 T) (Icc 0 T) :=
  (continuousOn_const.sub (continuousOn_taxaL h hp T)).rexp

theorem continuousOn_taxaH (T : ℝ) : ContinuousOn (taxaH lamF p0 g T) (Icc 0 T) := by
  have hs : Icc 0 T ⊆ Ici 0 := fun x hx => hx.1
  exact (continuousOn_taxaK h hp T).mul ((continuousOn_const.sub (hp.continuousOn_p0.mono hs)).div
    (h.continuousOn_g.mono hs) fun x hx => (h.g_pos x hx.1).ne')

theorem hasDerivAt_taxaL {x : ℝ} (hx : 0 < x) (hc : ContinuousAt lamF x) :
    HasDerivAt (taxaL lamF p0) (lamF x * (1 - p0 x)) x :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_taxaL h hp le_rfl hx.le)
    (h.measurable_lam.mul (measurable_const.sub hp.measurable_p0)).stronglyMeasurable.stronglyMeasurableAtFilter
    (hc.mul (continuousAt_const.sub (hp.continuousOn_p0.continuousAt (Ici_mem_nhds hx))))

theorem hasDerivAt_taxaK {x : ℝ} (hx : 0 < x) (hc : ContinuousAt lamF x) :
    HasDerivAt (taxaK lamF p0 T) (-(lamF x * g x * taxaH lamF p0 g T x)) x := by
  have hg := (h.g_pos x hx.le).ne'
  refine ((hasDerivAt_taxaL h hp hx hc).const_sub _).exp.congr_deriv ?_
  unfold taxaH taxaK
  field_simp

/-- `H' = ψ ((r + (1 - r) p₀) / g · K + (1 - r) H)`: the equation of `p₀` in the form of the chain of
the samples. -/
theorem hasDerivAt_taxaH {x : ℝ} (hx : 0 < x) (hc : ContinuousAt lamF x)
    (h1 : HasDerivAt p0 (muF x - (lamF x + muF x + psiF x) * p0 x + lamF x * p0 x ^ 2) x)
    (h2 : HasDerivAt g (-(lamF x + muF x + psiF x) * g x + 2 * lamF x * p0 x * g x) x) :
    HasDerivAt (taxaH lamF p0 g T) (psiF x * ((rem + (1 - rem) * p0 x) / g x * taxaK lamF p0 T x
      + (1 - rem) * taxaH lamF p0 g T x)) x := by
  have hg := (h.g_pos x hx.le).ne'
  refine ((hasDerivAt_taxaK (T := T) h hp hx hc).mul ((h1.const_sub 1).div h2 hg)).congr_deriv ?_
  unfold taxaH
  simp only [Pi.div_apply]
  field_simp
  ring

theorem continuousOn_taxaF_factor : ContinuousOn (fun x => (rem + (1 - rem) * p0 x) / g x *
    taxaK lamF p0 T x + (1 - rem) * taxaH lamF p0 g T x) (Icc 0 T) := by
  have hs : Icc 0 T ⊆ Ici 0 := fun x hx => hx.1
  exact (((continuousOn_const.add (continuousOn_const.mul (hp.continuousOn_p0.mono hs))).div
    (h.continuousOn_g.mono hs) fun x hx => (h.g_pos x hx.1).ne').mul (continuousOn_taxaK h hp T)).add
      (continuousOn_const.mul (continuousOn_taxaH h hp T))

theorem intervalIntegrable_taxaF {x : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T) :
    IntervalIntegrable (fun y => psiF y * ((rem + (1 - rem) * p0 y) / g y * taxaK lamF p0 T y
      + (1 - rem) * taxaH lamF p0 g T y)) volume 0 x := by
  obtain ⟨L, hL⟩ := hp.psi_le
  have h1 : IntervalIntegrable psiF volume 0 x := by
    refine (intervalIntegrable_const (c := L)).mono_fun hp.measurable_psi.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_)
    rw [uIoc_of_le hx] at ht
    have h2 := hp.psi_nonneg t ht.1.le
    beta_reduce
    rw [Real.norm_of_nonneg h2, Real.norm_of_nonneg (h2.trans (hL t ht.1.le))]
    exact hL t ht.1.le
  refine h1.mul_continuousOn ((continuousOn_taxaF_factor (T := T) (rem := rem) h hp).mono ?_)
  rw [uIcc_of_le hx]; exact Icc_subset_Icc_right hxT

/-- `∫₀ˣ F = H(x) - H(0)`. -/
theorem integral_taxaF {x : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T) :
    ∫ y in (0 : ℝ)..x, psiF y * ((rem + (1 - rem) * p0 y) / g y * taxaK lamF p0 T y
      + (1 - rem) * taxaH lamF p0 g T y) = taxaH lamF p0 g T x - taxaH lamF p0 g T 0 := by
  obtain ⟨S, hS, hd⟩ := hp.deriv
  exact integral_eq_of_hasDerivAt_off_countable_of_le _ _ hx hS
    ((continuousOn_taxaH h hp T).mono (Icc_subset_Icc_right hxT))
    (fun y hy => by
      obtain ⟨h1, h2, h3⟩ := hd y hy.1.1 hy.2
      exact hasDerivAt_taxaH h hp hy.1.1 h1 h2 h3)
    (intervalIntegrable_taxaF h hp hx hxT)

/-- `∫ₓᵀ λ g H = K(x) - 1`. -/
theorem integral_lam_g_taxaH {x : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T) :
    ∫ t in x..T, lamF t * g t * taxaH lamF p0 g T t = taxaK lamF p0 T x - 1 := by
  obtain ⟨S, hS, hd⟩ := hp.deriv
  have hsub : Icc x T ⊆ Icc 0 T := Icc_subset_Icc_left hx
  have hi : IntervalIntegrable (fun t => -(lamF t * g t * taxaH lamF p0 g T t)) volume x T := by
    obtain ⟨L, hL⟩ := h.lam_le
    have h1 : IntervalIntegrable lamF volume x T := by
      refine (intervalIntegrable_const (c := L)).mono_fun h.measurable_lam.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_)
      rw [uIoc_of_le hxT] at ht
      have h0 := hx.trans ht.1.le
      have h2 := (h.lam_pos t h0).le
      beta_reduce
      rw [Real.norm_of_nonneg h2, Real.norm_of_nonneg (h2.trans (hL t h0))]
      exact hL t h0
    have h2 := h1.mul_continuousOn (g := fun t => g t * taxaH lamF p0 g T t) (by
      rw [uIcc_of_le hxT]
      exact (h.continuousOn_g.mono fun y hy => (hsub hy).1).mul
        ((continuousOn_taxaH h hp T).mono hsub))
    have e : (fun t => -(lamF t * g t * taxaH lamF p0 g T t))
        = -fun t => lamF t * (g t * taxaH lamF p0 g T t) := by
      funext t; simp only [Pi.neg_apply, mul_assoc]
    rw [e]; exact h2.neg
  have := integral_eq_of_hasDerivAt_off_countable_of_le (taxaK lamF p0 T) _ hxT hS
    ((continuousOn_taxaK h hp T).mono hsub)
    (fun y hy => hasDerivAt_taxaK h hp (hx.trans_lt hy.1.1) (hd y (hx.trans_lt hy.1.1) hy.2).1) hi
  rw [intervalIntegral.integral_neg, taxaK_self] at this
  linarith

theorem taxaH_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ taxaH lamF p0 g T x :=
  mul_nonneg (taxaK_pos x).le (div_nonneg (sub_nonneg.2 (hp.p0_mem x hx).2) (h.g_pos x hx).le)

theorem taxaH_zero : taxaH lamF p0 g T 0 = 4 * rho * taxaK lamF p0 T 0 := by
  rw [taxaH, hp.p0_zero, hp.g_zero]; ring

end Analysis

/-! ### The equation of the chain -/

/-- Integrals against `δ₀ + Leb` on `[0, x)`. -/
theorem lintegral_Ico_bdsTipRef {x : ℝ} (hx : 0 < x) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ico 0 x, f y ∂bdsTipRef = f 0 + ∫⁻ y in Ioc 0 x, f y := by
  have e : bdsTipRef.restrict (Ico 0 x) = Measure.dirac 0 + volume.restrict (Ioo 0 x) := by
    rw [bdsTipRef, Measure.restrict_add, Measure.restrict_restrict measurableSet_Ico,
      restrict_dirac' measurableSet_Ico]
    congr 1
    · simp [hx]
    · congr 1; ext y; simp only [mem_inter_iff, mem_Ico, mem_Ioi, mem_Ioo]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
  rw [e, lintegral_add_measure, lintegral_dirac, setLIntegral_congr Ioo_ae_eq_Ioc]

/-- Integrals against `δ₀ + Leb` on `[0, x]`. -/
theorem lintegral_Icc_bdsTipRef {x : ℝ} (hx : 0 < x) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in Icc 0 x, f y ∂bdsTipRef = f 0 + ∫⁻ y in Ioc 0 x, f y := by
  have e : bdsTipRef.restrict (Icc 0 x) = Measure.dirac 0 + volume.restrict (Ioc 0 x) := by
    rw [bdsTipRef, Measure.restrict_add, Measure.restrict_restrict measurableSet_Icc,
      restrict_dirac' measurableSet_Icc]
    congr 1
    · simp [hx.le]
    · congr 1; ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
  rw [e, lintegral_add_measure, lintegral_dirac]

theorem taxaF_zero : taxaF lamF psiF p0 g rho rem T 0 = 4 * rho * taxaK lamF p0 T 0 := by
  simp [taxaF, saTipOf]

theorem taxaF_of_ne {x : ℝ} (hx : x ≠ 0) : taxaF lamF psiF p0 g rho rem T x
    = psiF x * ((rem + (1 - rem) * p0 x) / g x * taxaK lamF p0 T x
      + (1 - rem) * taxaH lamF p0 g T x) := by
  simp only [taxaF, saTipOf, hx, ↓reduceIte]; ring

section Chain

variable (h : SARateFns lamF g) (hp : SAProcess lamF muF psiF p0 g rho)
include h hp

theorem SAProcess.rho_mem : rho ∈ Icc (0 : ℝ) 1 := by
  have := hp.p0_mem 0 le_rfl
  rw [hp.p0_zero] at this
  constructor <;> linarith [this.1, this.2]

theorem SAProcess.tip_nonneg (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ saTipOf psiF p0 g rho rem x := by
  have h1 := (SAProcess.rho_mem h hp).1
  have h2 := (hp.p0_mem x hx).1
  have h3 := hp.psi_nonneg x hx
  have h4 := h.g_pos x hx
  have h5 := sub_nonneg.2 hr1
  unfold saTipOf
  split_ifs <;> positivity

theorem taxaF_nonneg (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ taxaF lamF psiF p0 g rho rem T x := by
  refine add_nonneg (mul_nonneg (SAProcess.tip_nonneg h hp hr0 hr1 hx) (taxaK_pos x).le) ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (hp.psi_nonneg x hx) (sub_nonneg.2 hr1)) (taxaH_nonneg h hp hx)

/-- `F(0) + ∫₀ˣ F = H(x)`. -/
theorem taxaF_zero_add_lintegral (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) {x : ℝ} (hx : 0 < x)
    (hxT : x ≤ T) :
    ENNReal.ofReal (taxaF lamF psiF p0 g rho rem T 0)
      + ∫⁻ y in Ioc 0 x, ENNReal.ofReal (taxaF lamF psiF p0 g rho rem T y)
      = ENNReal.ofReal (taxaH lamF p0 g T x) := by
  have e : ∫⁻ y in Ioc 0 x, ENNReal.ofReal (taxaF lamF psiF p0 g rho rem T y)
      = ENNReal.ofReal (taxaH lamF p0 g T x - taxaH lamF p0 g T 0) := by
    rw [← integral_taxaF (rem := rem) h hp hx.le hxT, intervalIntegral.integral_of_le hx.le,
      ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1
          (intervalIntegrable_taxaF h hp hx.le hxT))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => by
          have := taxaF_nonneg (T := T) h hp hr0 hr1 hy.1.le
          rwa [taxaF_of_ne hy.1.ne'] at this)]
    exact setLIntegral_congr_fun measurableSet_Ioc fun y hy => by rw [taxaF_of_ne hy.1.ne']
  have h0 := taxaF_nonneg (T := T) h hp hr0 hr1 le_rfl
  have e0 : taxaF lamF psiF p0 g rho rem T 0 = taxaH lamF p0 g T 0 := by
    rw [taxaF_zero, taxaH_zero h hp]
  have h1 : 0 ≤ taxaH lamF p0 g T x - taxaH lamF p0 g T 0 := by
    rw [← integral_taxaF (rem := rem) h hp hx.le hxT]
    rw [intervalIntegral.integral_of_le hx.le]
    exact setIntegral_nonneg measurableSet_Ioc fun y hy => by
      have := taxaF_nonneg (T := T) h hp hr0 hr1 hy.1.le
      rwa [taxaF_of_ne hy.1.ne'] at this
  rw [e, ← ENNReal.ofReal_add h0 h1, e0]
  congr 1; ring

theorem lintegral_Ico_taxaF (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) {x : ℝ} (hx : 0 < x) (hxT : x ≤ T) :
    ∫⁻ y in Ico 0 x, ENNReal.ofReal (taxaF lamF psiF p0 g rho rem T y) ∂bdsTipRef
      = ENNReal.ofReal (taxaH lamF p0 g T x) := by
  rw [lintegral_Ico_bdsTipRef hx]; exact taxaF_zero_add_lintegral h hp hr0 hr1 hx hxT

theorem lintegral_Icc_taxaF (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) (hT : 0 < T) :
    ∫⁻ y in Icc 0 T, ENNReal.ofReal (taxaF lamF psiF p0 g rho rem T y) ∂bdsTipRef
      = ENNReal.ofReal ((1 - p0 T) / g T) := by
  rw [lintegral_Icc_bdsTipRef hT, taxaF_zero_add_lintegral h hp hr0 hr1 hT le_rfl, taxaH,
    taxaK_self, one_mul]

theorem SAProcess.measurable_tip : Measurable (saTipOf psiF p0 g rho rem) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    ((hp.measurable_psi.mul (measurable_const.add (measurable_const.mul hp.measurable_p0))).div
      h.measurable_g)

theorem aemeasurable_taxaF (ν : Measure ℝ) :
    AEMeasurable (taxaF lamF psiF p0 g rho rem T) (ν.restrict (Icc 0 T)) := by
  have h1 := (continuousOn_taxaK h hp T).aemeasurable (μ := ν) measurableSet_Icc
  have h2 := (continuousOn_taxaH h hp T).aemeasurable (μ := ν) measurableSet_Icc
  have h3 : Measurable fun x : ℝ => if x = 0 then (0 : ℝ) else 1 :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have e : taxaF lamF psiF p0 g rho rem T = fun x => saTipOf psiF p0 g rho rem x * taxaK lamF p0 T x
      + (if x = 0 then (0 : ℝ) else 1) * (psiF x * (1 - rem) * taxaH lamF p0 g T x) := by
    funext x; unfold taxaF; split_ifs <;> simp
  rw [e]
  exact ((SAProcess.measurable_tip h hp).aemeasurable.mul h1).add
    (h3.aemeasurable.mul ((hp.measurable_psi.mul_const _).aemeasurable.mul h2))

/-- **The free gaps on the right of a sample of age `x`**: `∫ (u(T) - u(max x y)) F(y) = K(x) - 1`. -/
theorem lintegral_gap_taxaF (hu : SAClock lamF g u) (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) {x : ℝ}
    (hx : x ∈ Icc 0 T) :
    ∫⁻ y in Icc 0 T, ENNReal.ofReal (u T - u (max x y)) *
        ENNReal.ofReal (taxaF lamF psiF p0 g rho rem T y) ∂bdsTipRef
      = ENNReal.ofReal (taxaK lamF p0 T x - 1) := by
  set F := fun y => ENNReal.ofReal (taxaF lamF psiF p0 g rho rem T y)
  set w := fun t => ENNReal.ofReal (lamF t * g t) with hw
  have hwm : Measurable w := (h.measurable_lam.mul h.measurable_g).ennreal_ofReal
  have hFm : AEMeasurable F (bdsTipRef.restrict (Icc 0 T)) :=
    (aemeasurable_taxaF h hp bdsTipRef).ennreal_ofReal
  have hI : Measurable fun z : ℝ × ℝ => if z.1 < z.2 then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
      measurable_const
  have e1 : ∀ y ∈ Icc 0 T, ENNReal.ofReal (u T - u (max x y)) * F y
      = ∫⁻ t in Ioo x T, (if y < t then 1 else 0) * w t * F y := by
    intro y hy
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← hu.lintegral_Ioo h (hx.1.trans (le_max_left _ _)) (max_le hx.2 hy.2),
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    congr 1
    refine lintegral_congr fun t => ?_
    simp only [indicator, mem_Ioo, max_lt_iff]
    by_cases h1 : x < t <;> by_cases h2 : y < t <;> by_cases h3 : t < T <;> simp [h1, h2, h3, hw]
  rw [setLIntegral_congr_fun measurableSet_Icc e1, lintegral_lintegral_swap
    (((hI.mul (hwm.comp measurable_snd)).aemeasurable).mul hFm.comp_fst)]
  have e2 : ∀ t ∈ Ioo x T, ∫⁻ y in Icc 0 T, (if y < t then 1 else 0) * w t * F y ∂bdsTipRef
      = ENNReal.ofReal (lamF t * g t * taxaH lamF p0 g T t) := by
    intro t ht
    have h0 := hx.1.trans_lt ht.1
    rw [ENNReal.ofReal_mul (mul_pos (h.lam_pos t h0.le) (h.g_pos t h0.le)).le,
      ← lintegral_Ico_taxaF (psiF := psiF) (rho := rho) (rem := rem) h hp hr0 hr1 h0 ht.2.le,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_indicator measurableSet_Ico]
    refine lintegral_congr fun y => ?_
    simp only [indicator, mem_Icc, mem_Ico]
    by_cases h1 : 0 ≤ y <;> by_cases h2 : y < t
    · simp [h1, h2, (h2.trans ht.2).le, hw, F]
    · simp [h1, h2]
    · simp [h1]
    · simp [h1]
  rw [setLIntegral_congr_fun measurableSet_Ioo e2, setLIntegral_congr Ioo_ae_eq_Ioc,
    ← integral_lam_g_taxaH h hp hx.1 hx.2, intervalIntegral.integral_of_le hx.2]
  have hnn : ∀ t ∈ Ioc x T, 0 ≤ lamF t * g t * taxaH lamF p0 g T t := fun t ht => by
    have h0 := hx.1.trans ht.1.le
    exact mul_nonneg (mul_pos (h.lam_pos t h0) (h.g_pos t h0)).le (taxaH_nonneg h hp h0)
  refine (ofReal_integral_eq_lintegral_ofReal ?_
    (ae_restrict_of_forall_mem measurableSet_Ioc hnn)).symm
  obtain ⟨M, hM⟩ := h.exists_bound T
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuousOn_taxaH h hp T)
  have hsub : Ioc x T ⊆ Icc 0 T := fun t ht => ⟨hx.1.trans ht.1.le, ht.2⟩
  have : IsFiniteMeasure (volume.restrict (Ioc x T)) := ⟨by simp⟩
  refine Integrable.of_bound
    (((h.measurable_lam.mul h.measurable_g).aemeasurable.mul
      (((continuousOn_taxaH h hp T).mono hsub).aemeasurable
        measurableSet_Ioc)).aestronglyMeasurable) (M * N)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  have h0 := (hsub ht).1
  have h1 := mul_pos (h.lam_pos t h0) (h.g_pos t h0)
  rw [norm_mul, Real.norm_of_nonneg h1.le]
  exact mul_le_mul (hM t (hsub ht)) (hN t (hsub ht)) (norm_nonneg _) (h1.le.trans (hM t (hsub ht)))

end Chain

/-! ### Iteration of a kernel -/

section Iter

variable {α : Type*} [MeasurableSpace α]

/-- `f`, and the iterates of the kernel `k` on it. -/
noncomputable def chainIter (k : α → α → ℝ≥0∞) (ν : Measure α) (f : α → ℝ≥0∞) : ℕ → α → ℝ≥0∞
  | 0 => f
  | n + 1 => fun x => ∫⁻ y, k x y * chainIter k ν f n y ∂ν

variable {k : α → α → ℝ≥0∞} {ν : Measure α} [SFinite ν] {f F : α → ℝ≥0∞}

theorem measurable_chainIter (hk : Measurable (Function.uncurry k)) (hf : Measurable f) :
    ∀ n, Measurable (chainIter k ν f n)
  | 0 => hf
  | n + 1 => Measurable.lintegral_prod_right'
      (f := fun z : α × α => k z.1 z.2 * chainIter k ν f n z.2)
      (hk.mul ((measurable_chainIter hk hf n).comp measurable_snd))

/-- **The sum of the iterates is the solution** `F` of `F = f + k F`, when `F` is finite and bounded
by a multiple of the first two terms. -/
theorem tsum_chainIter_eq (hk : Measurable (Function.uncurry k)) (hf : Measurable f) {S : Set α}
    (hS : ∀ᵐ y ∂ν, y ∈ S) (hfix : ∀ x ∈ S, F x = f x + ∫⁻ y, k x y * F y ∂ν)
    (hfin : ∀ x ∈ S, F x ≠ ∞) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hle : ∀ x ∈ S, F x ≤ C * (chainIter k ν f 0 x + chainIter k ν f 1 x)) {x : α} (hx : x ∈ S) :
    ∑' n, chainIter k ν f n x = F x := by
  have hm := measurable_chainIter (ν := ν) hk hf
  have hkm : ∀ x n, Measurable fun y => k x y * chainIter k ν f n y := fun x n =>
    (hk.comp measurable_prodMk_left).mul (hm n)
  have h1 : ∀ n, ∀ x ∈ S, chainIter k ν F n x
      = chainIter k ν f n x + chainIter k ν F (n + 1) x := by
    intro n
    induction n with
    | zero => exact hfix
    | succ n ih =>
      intro x _
      show ∫⁻ y, k x y * chainIter k ν F n y ∂ν = ∫⁻ y, k x y * chainIter k ν f n y ∂ν
        + ∫⁻ y, k x y * chainIter k ν F (n + 1) y ∂ν
      rw [← lintegral_add_left (hkm x n)]
      refine lintegral_congr_ae (hS.mono fun y hy => ?_)
      simp only
      rw [ih y hy, mul_add]
  have h2 : ∀ n, ∀ x ∈ S, chainIter k ν F n x
      ≤ C * (chainIter k ν f n x + chainIter k ν f (n + 1) x) := by
    intro n
    induction n with
    | zero => exact hle
    | succ n ih =>
      intro x _
      show ∫⁻ y, k x y * chainIter k ν F n y ∂ν ≤ C * (∫⁻ y, k x y * chainIter k ν f n y ∂ν
        + ∫⁻ y, k x y * chainIter k ν f (n + 1) y ∂ν)
      rw [← lintegral_add_left (hkm x n), ← lintegral_const_mul' _ _ hC]
      refine lintegral_mono_ae (hS.mono fun y hy => ?_)
      calc k x y * chainIter k ν F n y ≤ k x y * (C * _) := mul_le_mul_right (ih y hy) _
        _ = _ := by ring
  have h3 : ∀ n, ∑ j ∈ Finset.range n, chainIter k ν f j x + chainIter k ν F n x = F x := by
    intro n
    induction n with
    | zero => simp [chainIter]
    | succ n ih => rw [Finset.sum_range_succ, add_assoc, ← h1 n x hx, ih]
  have h4 : ∑' n, chainIter k ν f n x ≤ F x :=
    ENNReal.tsum_le_of_sum_range_le fun n => (h3 n).symm ▸ le_self_add
  have h5 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_le_ne_top (hfin x hx) h4)
  have h6 : Tendsto (fun n => C * (chainIter k ν f n x + chainIter k ν f (n + 1) x)) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := C) (h5.add ((tendsto_add_atTop_iff_nat 1).2 h5))
      (Or.inr hC)
    simpa using this
  refine le_antisymm h4 ?_
  have h7 : Tendsto (fun n => ∑' n, chainIter k ν f n x
      + C * (chainIter k ν f n x + chainIter k ν f (n + 1) x)) atTop
      (𝓝 (∑' n, chainIter k ν f n x + 0)) := tendsto_const_nhds.add h6
  rw [add_zero] at h7
  exact ge_of_tendsto' h7 fun n => by
    rw [← h3 n]; exact add_le_add (sum_le_tsum _) (h2 n x hx)

/-- The chain with one of its steps marked: the iterates in which the marked step has the weight `f`
and no dependence on the next state. -/
noncomputable def chainMark (k : α → α → ℝ≥0∞) (ν : Measure α) (f : α → ℝ≥0∞) : ℕ → α → ℝ≥0∞
  | 0 => fun _ => 0
  | n + 1 => fun x => f x * ∫⁻ y, chainIter k ν f n y ∂ν + ∫⁻ y, k x y * chainMark k ν f n y ∂ν

/-- The marked step divides the chain in two. -/
theorem chainMark_succ (hk : Measurable (Function.uncurry k)) (hf : Measurable f) (n : ℕ) :
    ∀ x, chainMark k ν f (n + 1) x = ∑ p ∈ Finset.antidiagonal n,
      (∫⁻ y, chainIter k ν f p.1 y ∂ν) * chainIter k ν f p.2 x := by
  have hm := measurable_chainIter (ν := ν) hk hf
  have hkm : ∀ x n, Measurable fun y => k x y * chainIter k ν f n y := fun x n =>
    (hk.comp measurable_prodMk_left).mul (hm n)
  induction n with
  | zero => intro x; simp [chainMark, chainIter, mul_comm]
  | succ n ih =>
    intro x
    rw [Finset.Nat.antidiagonal_succ', Finset.sum_cons, Finset.sum_map]
    show f x * ∫⁻ y, chainIter k ν f (n + 1) y ∂ν + ∫⁻ y, k x y * chainMark k ν f (n + 1) y ∂ν = _
    refine congrArg₂ (· + ·) (mul_comm _ _) ?_
    have e : ∀ y, k x y * chainMark k ν f (n + 1) y = ∑ p ∈ Finset.antidiagonal n,
        (∫⁻ y, chainIter k ν f p.1 y ∂ν) * (k x y * chainIter k ν f p.2 y) := fun y => by
      rw [ih y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [lintegral_congr e, lintegral_finsetSum _ fun p _ => (hkm x p.2).const_mul _]
    exact Finset.sum_congr rfl fun p _ => lintegral_const_mul _ (hkm x p.2)

/-- **The marked chains sum to the square.** -/
theorem tsum_lintegral_chainMark (hk : Measurable (Function.uncurry k)) (hf : Measurable f) :
    ∑' n, ∫⁻ x, chainMark k ν f (n + 1) x ∂ν
      = (∑' n, ∫⁻ x, chainIter k ν f n x ∂ν) ^ 2 := by
  have hm := measurable_chainIter (ν := ν) hk hf
  set a := fun n => ∫⁻ x, chainIter k ν f n x ∂ν with ha
  have e : ∀ n, ∫⁻ x, chainMark k ν f (n + 1) x ∂ν
      = ∑ p ∈ Finset.antidiagonal n, a p.1 * a p.2 := by
    intro n
    rw [lintegral_congr (chainMark_succ hk hf n), lintegral_finsetSum _ fun p _ =>
      (hm p.2).const_mul _]
    exact Finset.sum_congr rfl fun p _ => lintegral_const_mul _ (hm p.2)
  have e2 : ∑' p : ℕ × ℕ, a p.1 * a p.2 = (∑' n, a n) ^ 2 := by
    rw [_root_.tsum_prod (f := fun i j => a i * a j), sq, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun i => ENNReal.tsum_mul_left
  rw [tsum_congr e, ← e2, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq fun p : ℕ × ℕ => a p.1 * a p.2,
    _root_.tsum_sigma']
  exact tsum_congr fun n => (Finset.tsum_subtype (Finset.antidiagonal n)
    fun p : ℕ × ℕ => a p.1 * a p.2).symm

/-! ### Chains of states -/

/-- The weight of the states `z₀, …, z_n`: `k(z₀, z₁) ⋯ k(z_{n-1}, z_n) f(z_n)`. -/
noncomputable def chainWeight (k : α → α → ℝ≥0∞) (f : α → ℝ≥0∞) :
    (n : ℕ) → (Fin (n + 1) → α) → ℝ≥0∞
  | 0 => fun z => f (z 0)
  | n + 1 => fun z => k (z 0) (z 1) * chainWeight k f n (Fin.tail z)

/-- The same with one of the steps marked, summed over the steps. -/
noncomputable def chainWeightMark (k : α → α → ℝ≥0∞) (f : α → ℝ≥0∞) :
    (n : ℕ) → (Fin (n + 1) → α) → ℝ≥0∞
  | 0 => fun _ => 0
  | n + 1 => fun z => f (z 0) * chainWeight k f n (Fin.tail z)
      + k (z 0) (z 1) * chainWeightMark k f n (Fin.tail z)

theorem chainWeight_succ (n : ℕ) (z : Fin (n + 2) → α) :
    chainWeight k f (n + 1) z = k (z 0) (z 1) * chainWeight k f n (Fin.tail z) := rfl

theorem chainWeightMark_succ (n : ℕ) (z : Fin (n + 2) → α) :
    chainWeightMark k f (n + 1) z = f (z 0) * chainWeight k f n (Fin.tail z)
      + k (z 0) (z 1) * chainWeightMark k f n (Fin.tail z) := rfl

theorem measurable_finTail (n : ℕ) : Measurable (Fin.tail : (Fin (n + 2) → α) → Fin (n + 1) → α) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply i.succ

theorem measurable_chainStep (hk : Measurable (Function.uncurry k)) (n : ℕ) :
    Measurable fun z : Fin (n + 2) → α => k (z 0) (z 1) := by
  have h1 : Measurable fun z : Fin (n + 2) → α => (z 0, z 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  exact hk.comp h1

theorem measurable_chainWeight (hk : Measurable (Function.uncurry k)) (hf : Measurable f) :
    ∀ n, Measurable (chainWeight k f n)
  | 0 => hf.comp (measurable_pi_apply 0)
  | n + 1 => by
    have h1 := (measurable_chainWeight hk hf n).comp (measurable_finTail (α := α) n)
    exact (measurable_chainStep hk n).mul h1

theorem measurable_chainWeightMark (hk : Measurable (Function.uncurry k)) (hf : Measurable f) :
    ∀ n, Measurable (chainWeightMark k f n)
  | 0 => measurable_const
  | n + 1 => by
    have h1 := (measurable_chainWeight hk hf n).comp (measurable_finTail (α := α) n)
    have h2 := (measurable_chainWeightMark hk hf n).comp (measurable_finTail (α := α) n)
    have h3 : Measurable fun z : Fin (n + 2) → α => f (z 0) := hf.comp (measurable_pi_apply 0)
    exact (h3.mul h1).add ((measurable_chainStep hk n).mul h2)

variable [SigmaFinite ν]

theorem lintegral_pi_fin_one {G : (Fin 1 → α) → ℝ≥0∞} :
    ∫⁻ z, G z ∂Measure.pi (fun _ : Fin 1 => ν) = ∫⁻ x, G (fun _ => x) ∂ν := by
  exact ((measurePreserving_funUnique ν (Fin 1)).symm.lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) G).symm

/-- The first state apart. -/
theorem lintegral_pi_fin_succ {n : ℕ} {G : (Fin (n + 2) → α) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G z ∂Measure.pi (fun _ : Fin (n + 2) => ν)
      = ∫⁻ x, ∫⁻ z, G (Fin.cons x z) ∂Measure.pi (fun _ : Fin (n + 1) => ν) ∂ν := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => ν) 0).symm
  have hm : Measurable fun z => G ((MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm z) :=
    hG.comp hmp.measurable
  rw [← hmp.lintegral_comp hG, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x => lintegral_congr fun z => congrArg G ?_
  exact Fin.insertNth_zero' x z

/-- **The integral of the weights of the chains** is that of the iterate of the kernel. -/
theorem lintegral_chainWeight (hk : Measurable (Function.uncurry k)) (hf : Measurable f) (n : ℕ) :
    ∀ {φ : α → ℝ≥0∞}, Measurable φ →
    ∫⁻ z, φ (z 0) * chainWeight k f n z ∂Measure.pi (fun _ : Fin (n + 1) => ν)
      = ∫⁻ x, φ x * chainIter k ν f n x ∂ν := by
  induction n with
  | zero => intro φ _; rw [lintegral_pi_fin_one]; rfl
  | succ n ih =>
    intro φ hφ
    have hkx : ∀ x, Measurable (k x) := fun x => hk.comp measurable_prodMk_left
    have hG : Measurable fun z : Fin (n + 2) → α => φ (z 0) * chainWeight k f (n + 1) z :=
      Measurable.mul (hφ.comp (measurable_pi_apply 0)) (measurable_chainWeight hk hf (n + 1))
    rw [lintegral_pi_fin_succ hG]
    refine lintegral_congr fun x => ?_
    show ∫⁻ z : Fin (n + 1) → α, φ x * (k x (z 0) * chainWeight k f n z) ∂_ = _
    have hm : Measurable fun z : Fin (n + 1) → α => k x (z 0) * chainWeight k f n z :=
      Measurable.mul ((hkx x).comp (measurable_pi_apply 0)) (measurable_chainWeight hk hf n)
    rw [lintegral_const_mul _ hm, ih (hkx x)]
    rfl

/-- **The integral of the weights of the marked chains.** -/
theorem lintegral_chainWeightMark (hk : Measurable (Function.uncurry k)) (hf : Measurable f)
    (n : ℕ) : ∀ {φ : α → ℝ≥0∞}, Measurable φ →
    ∫⁻ z, φ (z 0) * chainWeightMark k f n z ∂Measure.pi (fun _ : Fin (n + 1) => ν)
      = ∫⁻ x, φ x * chainMark k ν f n x ∂ν := by
  induction n with
  | zero => intro φ _; simp [chainWeightMark, chainMark]
  | succ n ih =>
    intro φ hφ
    have hkx : ∀ x, Measurable (k x) := fun x => hk.comp measurable_prodMk_left
    have h1 := lintegral_chainWeight (ν := ν) hk hf n (φ := fun _ => 1) measurable_const
    simp only [one_mul] at h1
    have hG : Measurable fun z : Fin (n + 2) → α => φ (z 0) * chainWeightMark k f (n + 1) z :=
      Measurable.mul (hφ.comp (measurable_pi_apply 0)) (measurable_chainWeightMark hk hf (n + 1))
    rw [lintegral_pi_fin_succ hG]
    refine lintegral_congr fun x => ?_
    show ∫⁻ z : Fin (n + 1) → α, φ x * (f x * chainWeight k f n z
      + k x (z 0) * chainWeightMark k f n z) ∂_ = _
    have hm1 := (measurable_chainWeight hk hf n).const_mul (f x)
    have hm2 : Measurable fun z : Fin (n + 1) → α => k x (z 0) * chainWeightMark k f n z :=
      ((hkx x).comp (measurable_pi_apply 0)).mul (measurable_chainWeightMark hk hf n)
    have hm3 : Measurable fun z : Fin (n + 1) → α => f x * chainWeight k f n z
        + k x (z 0) * chainWeightMark k f n z := hm1.add hm2
    rw [lintegral_const_mul _ hm3, lintegral_add_left hm1, ih (hkx x),
      lintegral_const_mul _ (measurable_chainWeight hk hf n), h1]
    rfl

end Iter

/-! ### The kernel of the samples -/

/-- The weight of a sample of age `x` with the neighbour of age `y` on its right, over the two kinds
of the sample: a tip, and a gap free above both; a sampled ancestor, older than its neighbour. -/
noncomputable def taxaKer (psiF p0 g u : ℝ → ℝ) (rho rem T x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (saTipOf psiF p0 g rho rem x) * ENNReal.ofReal (u T - u (max x y))
    + ENNReal.ofReal (psiF x * (1 - rem)) * (if y < x then 1 else 0)

/-- The ages of a sample, `δ₀ + Leb` on `[0, T]`. -/
noncomputable def taxaRef (T : ℝ) : Measure ℝ := bdsTipRef.restrict (Icc 0 T)

instance : SigmaFinite (taxaRef T) := by unfold taxaRef; infer_instance

theorem ae_taxaRef (T : ℝ) : ∀ᵐ x ∂taxaRef T, x ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc

section Sum

variable (h : SARateFns lamF g) (hp : SAProcess lamF muF psiF p0 g rho)
include h hp

theorem measurable_taxaKer (hum : Measurable u) :
    Measurable (Function.uncurry (taxaKer psiF p0 g u rho rem T)) := by
  have h1 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (saTipOf psiF p0 g rho rem z.1) :=
    ((SAProcess.measurable_tip (rem := rem) h hp).comp measurable_fst).ennreal_ofReal
  have h2 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (u T - u (max z.1 z.2)) :=
    (measurable_const.sub (hum.comp (measurable_fst.max measurable_snd))).ennreal_ofReal
  have h3 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (psiF z.1 * (1 - rem)) :=
    ((hp.measurable_psi.comp measurable_fst).mul_const _).ennreal_ofReal
  have h4 : Measurable fun z : ℝ × ℝ => if z.2 < z.1 then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
      measurable_const
  exact (h1.mul h2).add (h3.mul h4)

/-- **`F` solves the equation of the chain.** -/
theorem taxaF_eq (hu : SAClock lamF g u) (hum : Measurable u) (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1)
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    ENNReal.ofReal (taxaF lamF psiF p0 g rho rem T x)
      = ENNReal.ofReal (saTipOf psiF p0 g rho rem x) + ∫⁻ y, taxaKer psiF p0 g u rho rem T x y *
          ENNReal.ofReal (taxaF lamF psiF p0 g rho rem T y) ∂taxaRef T := by
  set F := fun y => ENNReal.ofReal (taxaF lamF psiF p0 g rho rem T y)
  have hFm : AEMeasurable F (taxaRef T) := (aemeasurable_taxaF h hp bdsTipRef).ennreal_ofReal
  have htip := SAProcess.tip_nonneg h hp hr0 hr1 hx.1
  have hI : Measurable fun y : ℝ => if y < x then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hg : Measurable fun y : ℝ => ENNReal.ofReal (u T - u (max x y)) :=
    (measurable_const.sub (hum.comp (measurable_const.max measurable_id))).ennreal_ofReal
  have e : ∀ y, taxaKer psiF p0 g u rho rem T x y * F y
      = ENNReal.ofReal (saTipOf psiF p0 g rho rem x) * (ENNReal.ofReal (u T - u (max x y)) * F y)
        + ENNReal.ofReal (psiF x * (1 - rem)) * ((if y < x then 1 else 0) * F y) := fun y => by
    unfold taxaKer; ring
  have hK1 : 0 ≤ taxaK lamF p0 T x - 1 := by
    have := lintegral_gap_taxaF h hp hu hr0 hr1 hx
    rw [← integral_lam_g_taxaH h hp hx.1 hx.2]
    exact intervalIntegral.integral_nonneg hx.2 fun t ht => by
      have h0 := hx.1.trans ht.1
      exact mul_nonneg (mul_pos (h.lam_pos t h0) (h.g_pos t h0)).le (taxaH_nonneg h hp h0)
  have hanc : ENNReal.ofReal (psiF x * (1 - rem)) * ∫⁻ y, (if y < x then 1 else 0) * F y ∂taxaRef T
      = ENNReal.ofReal (if x = 0 then 0 else psiF x * (1 - rem) * taxaH lamF p0 g T x) := by
    have e1 : ∫⁻ y, (if y < x then 1 else 0) * F y ∂taxaRef T = ∫⁻ y in Ico 0 x, F y ∂bdsTipRef := by
      rw [taxaRef, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun y => ?_
      simp only [indicator, mem_Icc, mem_Ico]
      by_cases h1 : 0 ≤ y <;> by_cases h2 : y < x
      · simp [h1, h2, (h2.trans_le hx.2).le]
      · simp [h1, h2]
      · simp [h1]
      · simp [h1]
    rw [e1]
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [lintegral_Ico_taxaF h hp hr0 hr1 h0 hx.2, ite_eq_right h0.ne',
        ENNReal.ofReal_mul (mul_nonneg (hp.psi_nonneg x hx.1) (sub_nonneg.2 hr1))]
  have hm : AEMeasurable (fun y => ENNReal.ofReal (saTipOf psiF p0 g rho rem x) *
      (ENNReal.ofReal (u T - u (max x y)) * F y)) (taxaRef T) :=
    (hg.aemeasurable.mul hFm).const_mul _
  rw [lintegral_congr e, lintegral_add_left' hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    hanc, show ∫⁻ y, ENNReal.ofReal (u T - u (max x y)) * F y ∂taxaRef T
      = ENNReal.ofReal (taxaK lamF p0 T x - 1) from lintegral_gap_taxaF h hp hu hr0 hr1 hx,
    ← ENNReal.ofReal_mul htip, ← add_assoc, ← ENNReal.ofReal_add htip (mul_nonneg htip hK1),
    ← ENNReal.ofReal_add (add_nonneg htip (mul_nonneg htip hK1)) ?_]
  · congr 1; unfold taxaF; ring
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (hp.psi_nonneg x hx.1) (sub_nonneg.2 hr1))
        (taxaH_nonneg h hp hx.1)

/-- `F` is at most a multiple of its first two terms, for `ρ > 0`. -/
theorem exists_taxaF_le (hrho : 0 < rho) (hT : 0 < T) (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x ∈ Icc 0 T, ENNReal.ofReal (taxaF lamF psiF p0 g rho rem T x)
      ≤ C * (chainIter (taxaKer psiF p0 g u rho rem T) (taxaRef T)
          (fun x => ENNReal.ofReal (saTipOf psiF p0 g rho rem x)) 0 x
        + chainIter (taxaKer psiF p0 g u rho rem T) (taxaRef T)
          (fun x => ENNReal.ofReal (saTipOf psiF p0 g rho rem x)) 1 x) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuousOn_taxaK h hp T)
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuousOn_taxaH h hp T)
  set B := max M (N / (4 * rho)) with hB
  have hKB : ∀ x ∈ Icc 0 T, taxaK lamF p0 T x ≤ B := fun x hx =>
    (le_abs_self _).trans ((hM x hx).trans (le_max_left _ _))
  have hHB : ∀ x ∈ Icc 0 T, taxaH lamF p0 g T x ≤ B * (4 * rho) := fun x hx =>
    (le_abs_self _).trans ((hN x hx).trans ((div_le_iff₀ (by positivity)).1 (le_max_right _ _)))
  have hB0 : 0 ≤ B := (taxaK_pos 0).le.trans (hKB 0 ⟨le_rfl, hT.le⟩)
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, fun x hx => ?_⟩
  have htip := SAProcess.tip_nonneg h hp hr0 hr1 hx.1
  have h1 : ENNReal.ofReal (saTipOf psiF p0 g rho rem x * taxaK lamF p0 T x)
      ≤ ENNReal.ofReal B * ENNReal.ofReal (saTipOf psiF p0 g rho rem x) := by
    rw [← ENNReal.ofReal_mul hB0, mul_comm B]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hKB x hx) htip)
  rcases hx.1.eq_or_lt with h0 | h0
  · subst h0
    have : taxaF lamF psiF p0 g rho rem T 0
        = saTipOf psiF p0 g rho rem 0 * taxaK lamF p0 T 0 := by simp [taxaF]
    rw [this, mul_add]
    exact h1.trans le_self_add
  · have hw : 0 ≤ psiF x * (1 - rem) := mul_nonneg (hp.psi_nonneg x hx.1) (sub_nonneg.2 hr1)
    have h2 : ENNReal.ofReal (psiF x * (1 - rem)) * ENNReal.ofReal (4 * rho)
        ≤ chainIter (taxaKer psiF p0 g u rho rem T) (taxaRef T)
          (fun x => ENNReal.ofReal (saTipOf psiF p0 g rho rem x)) 1 x := by
      show _ ≤ ∫⁻ y in Icc 0 T, taxaKer psiF p0 g u rho rem T x y *
        ENNReal.ofReal (saTipOf psiF p0 g rho rem y) ∂bdsTipRef
      rw [lintegral_Icc_bdsTipRef hT]
      refine le_trans ?_ le_self_add
      rw [saTipOf_zero]
      refine mul_le_mul_left ?_ _
      unfold taxaKer
      rw [ite_eq_left h0, mul_one]
      exact le_add_self
    have h3 : ENNReal.ofReal (psiF x * (1 - rem) * taxaH lamF p0 g T x)
        ≤ ENNReal.ofReal B * (ENNReal.ofReal (psiF x * (1 - rem)) * ENNReal.ofReal (4 * rho)) := by
      rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul hB0]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ psiF x * (1 - rem) * (B * (4 * rho)) := mul_le_mul_of_nonneg_left (hHB x hx) hw
        _ = _ := by ring
    rw [taxaF, ite_eq_right h0.ne', mul_add, ENNReal.ofReal_add (mul_nonneg htip (taxaK_pos x).le)
      (mul_nonneg hw (taxaH_nonneg h hp hx.1))]
    exact add_le_add h1 (h3.trans (mul_le_mul_right h2 _))

/-- **The chains of every length sum to `(1 - p₀(T)) / g(T)`**, for `ρ, T > 0`. -/
theorem tsum_lintegral_taxaChain (hu : SAClock lamF g u) (hum : Measurable u) (hrho : 0 < rho)
    (hT : 0 < T) (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) :
    ∑' n, ∫⁻ x, chainIter (taxaKer psiF p0 g u rho rem T) (taxaRef T)
        (fun x => ENNReal.ofReal (saTipOf psiF p0 g rho rem x)) n x ∂taxaRef T
      = ENNReal.ofReal ((1 - p0 T) / g T) := by
  have hk := measurable_taxaKer (rem := rem) (T := T) h hp hum
  have hf := (SAProcess.measurable_tip (rem := rem) h hp).ennreal_ofReal
  obtain ⟨C, hC, hle⟩ := exists_taxaF_le (u := u) h hp hrho hT hr0 hr1
  rw [← lintegral_tsum fun n => (measurable_chainIter hk hf n).aemeasurable,
    ← lintegral_Icc_taxaF (psiF := psiF) (rho := rho) h hp hr0 hr1 hT]
  exact lintegral_congr_ae ((ae_taxaRef T).mono fun x hx =>
    tsum_chainIter_eq hk hf (ae_taxaRef T) (fun x hx => taxaF_eq h hp hu hum hr0 hr1 hx)
      (fun _ _ => ENNReal.ofReal_ne_top) hC hle hx)

end Sum

end PhyloLean
