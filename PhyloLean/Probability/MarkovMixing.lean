import PhyloLean.Cites
import PhyloLean.Probability.MarkovChain
import Mathlib.Probability.Moments.Variance

/-!
# From a Poincaré inequality to a mixing time, for a reversible kernel

Let `P` be a Markov kernel reversible with respect to a probability measure `π`, and positive
semidefinite: `∫ f (P f) dπ ≥ 0`. Its Dirichlet form is half the mean square change of `f` in one
step, `E(f) = ½ ∫ (f y - f x)² d(π ⊗ₘ P)(x, y)`, which is `∫ f² dπ - ∫ f (P f) dπ`. A Poincaré
inequality `Var f ≤ c E(f)` makes every step contract the `L²(π)` norm of functions of mean zero by
`1 - 1/c`, and then a chain started from a law with density at most `M` against `π` is within
`½ √(M - 1) (1 - 1/c)^k` of `π` in total variation after `k` steps; that is at most `ε` once
`k ≥ c log (√M / ε)`.

| Object | Meaning |
|---|---|
| `dirichletForm P π f` | `½ ∫ (f y - f x)² d(π ⊗ₘ P)(x, y)` |
| `PoincareIneq P π c` | `Var_π f ≤ c E(f)` for every bounded measurable `f` |

| Theorem | Statement |
|---|---|
| `dirichletForm_eq` | **`E(f) = ∫ f² dπ - ∫ f (P f) dπ`** for an invariant `π` |
| `l2_contraction` | **`∫ (P^k f)² dπ ≤ (1 - 1/c)^(2k) ∫ f² dπ` for `f` of mean zero** |
| `tv_bound` | `½ ∫ |P^k ρ - 1| dπ ≤ ½ √(M - 1) (1 - 1/c)^k` for a density `0 ≤ ρ ≤ M` |
| `tv_law` | **every event `A` has `|law_k(A) - π(A)| ≤ ½ √(M - 1) (1 - 1/c)^k`** |
| `mixing_time_bound_of_le` | `½ √(M - 1) (1 - 1/c)^k ≤ ε` once `k ≥ c log (√M / ε)` |
| `mixing_time_law` | **`|law_k(A) - π(A)| ≤ ε` once `k ≥ c log (√M / ε)`** |
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} {π : Measure X}

/-! ### The Dirichlet form -/

/-- The Dirichlet form: half the mean square change of `f` in one step from `π`. -/
noncomputable def dirichletForm (P : Kernel X X) (π : Measure X) (f : X → ℝ) : ℝ :=
  1 / 2 * ∫ z, (f z.2 - f z.1) ^ 2 ∂(π ⊗ₘ P)

/-- **The Dirichlet form is `⟨f, f⟩ - ⟨f, P f⟩`** for an invariant law. -/
theorem dirichletForm_eq [IsMarkovKernel P] [IsFiniteMeasure π] (h : P.Invariant π)
    {f : X → ℝ} (hf : BddMeas f) :
    dirichletForm P π f = ∫ x, f x * f x ∂π - ∫ x, f x * kernelOp P f x ∂π := by
  have h2 : BddMeas fun x => f x * f x := hf.mul hf
  have i1 : Integrable (fun z : X × X => f z.2 * f z.2) (π ⊗ₘ P) := h2.comp_snd.integrable _
  have i2 : Integrable (fun z : X × X => f z.1 * f z.2) (π ⊗ₘ P) :=
    (hf.comp_fst.mul hf.comp_snd).integrable _
  have i3 : Integrable (fun z : X × X => f z.1 * f z.1) (π ⊗ₘ P) := h2.comp_fst.integrable _
  have e : ∀ z : X × X, (f z.2 - f z.1) ^ 2 = f z.2 * f z.2 - 2 * (f z.1 * f z.2) + f z.1 * f z.1 :=
    fun z => by ring
  -- the three terms
  have t1 : ∫ z, f z.2 * f z.2 ∂(π ⊗ₘ P) = ∫ x, f x * f x ∂π := by
    rw [← integral_kernelOp_of_invariant h h2, Measure.integral_compProd i1]
    rfl
  have t2 : ∫ z, f z.1 * f z.2 ∂(π ⊗ₘ P) = ∫ x, f x * kernelOp P f x ∂π :=
    (integral_mul_kernelOp_eq hf hf).symm
  have t3 : ∫ z, f z.1 * f z.1 ∂(π ⊗ₘ P) = ∫ x, f x * f x ∂π := by
    rw [Measure.integral_compProd i3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
  unfold dirichletForm
  simp_rw [e]
  rw [integral_add (f := fun z : X × X => f z.2 * f z.2 - 2 * (f z.1 * f z.2))
      (g := fun z : X × X => f z.1 * f z.1) (i1.sub (i2.const_mul 2)) i3,
    integral_sub (f := fun z : X × X => f z.2 * f z.2)
      (g := fun z : X × X => 2 * (f z.1 * f z.2)) i1 (i2.const_mul 2),
    integral_const_mul, t1, t2, t3]
  ring

/-- **A Poincaré inequality with constant `c`**: `Var f ≤ c E(f)` for every bounded measurable
`f`. -/
def PoincareIneq (P : Kernel X X) (π : Measure X) (c : ℝ) : Prop :=
  ∀ f : X → ℝ, BddMeas f → variance f π ≤ c * dirichletForm P π f

/-! ### The operator on bounded measurable functions, bundled -/

/-- The bounded measurable functions, as a real vector space. -/
def bddSub (X : Type*) [MeasurableSpace X] : Submodule ℝ (X → ℝ) where
  carrier := {f | BddMeas f}
  add_mem' := fun hf hg => hf.add hg
  zero_mem' := BddMeas.const 0
  smul_mem' := fun c _ hf => hf.const_mul c

/-- The operator of a Markov kernel as a linear map. -/
noncomputable def opLin (P : Kernel X X) [IsMarkovKernel P] : bddSub X →ₗ[ℝ] bddSub X where
  toFun f := ⟨kernelOp P f.1, BddMeas.op f.2⟩
  map_add' f g := Subtype.ext (kernelOp_add f.2 g.2)
  map_smul' c f := Subtype.ext (kernelOp_smul c f.1)

theorem opLin_pow_coe [IsMarkovKernel P] (k : ℕ) (f : bddSub X) :
    ((opLin P ^ k) f : X → ℝ) = (kernelOp P)^[k] f.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change kernelOp P ((opLin P ^ k) f : X → ℝ) = _
    rw [ih]

/-- The inner product of `L²(π)`, on bounded measurable functions. -/
noncomputable def innerLin (π : Measure X) [IsFiniteMeasure π] :
    bddSub X →ₗ[ℝ] bddSub X →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => ∫ x, f.1 x * g.1 x ∂π)
    (fun f f' g => by
      have e : ∀ x, (f + f').1 x * g.1 x = f.1 x * g.1 x + f'.1 x * g.1 x := fun x => by
        change (f.1 x + f'.1 x) * g.1 x = _; ring
      simp_rw [e]
      exact integral_add ((BddMeas.mul f.2 g.2).integrable _) ((BddMeas.mul f'.2 g.2).integrable _))
    (fun c f g => by
      have e : ∀ x, (c • f).1 x * g.1 x = c * (f.1 x * g.1 x) := fun x => by
        change (c * f.1 x) * g.1 x = _; ring
      simp_rw [e]
      exact integral_const_mul c _)
    (fun f g g' => by
      have e : ∀ x, f.1 x * (g + g').1 x = f.1 x * g.1 x + f.1 x * g'.1 x := fun x => by
        change f.1 x * (g.1 x + g'.1 x) = _; ring
      simp_rw [e]
      exact integral_add ((BddMeas.mul f.2 g.2).integrable _) ((BddMeas.mul f.2 g'.2).integrable _))
    (fun c f g => by
      have e : ∀ x, f.1 x * (c • g).1 x = c * (f.1 x * g.1 x) := fun x => by
        change f.1 x * (c * g.1 x) = _; ring
      simp_rw [e]
      exact integral_const_mul c _)

theorem innerLin_apply [IsFiniteMeasure π] (f g : bddSub X) :
    innerLin π f g = ∫ x, f.1 x * g.1 x ∂π := rfl

/-- The bounded measurable functions of mean zero. -/
noncomputable def meanZero (π : Measure X) [IsFiniteMeasure π] : Submodule ℝ (bddSub X) where
  carrier := {f | ∫ x, f.1 x ∂π = 0}
  add_mem' := fun {f g} hf hg => by
    change ∫ x, (f.1 x + g.1 x) ∂π = 0
    rw [integral_add (f.2.integrable _) (g.2.integrable _)]
    rw [Set.mem_ofPred_eq] at hf hg
    rw [hf, hg, add_zero]
  zero_mem' := by
    change ∫ x, (0 : ℝ) ∂π = 0
    simp
  smul_mem' := fun c f hf => by
    change ∫ x, c * f.1 x ∂π = 0
    rw [Set.mem_ofPred_eq] at hf
    rw [integral_const_mul, hf, mul_zero]

/-! ### Contraction and mixing -/

section Main

variable [IsMarkovKernel P] [IsProbabilityMeasure π]

/-- The Poincaré inequality for a function of mean zero, in the form of `contraction_pow`. -/
theorem poincare_meanZero (h : P.IsReversible π) {c : ℝ} (hp : PoincareIneq P π c)
    {f : X → ℝ} (hf : BddMeas f) (h0 : ∫ x, f x ∂π = 0) :
    ∫ x, f x * f x ∂π ≤ c * (∫ x, f x * f x ∂π - ∫ x, f x * kernelOp P f x ∂π) := by
  have hv := hp f hf
  rw [variance_eq_sub (hf.memLp _), dirichletForm_eq h.invariant hf] at hv
  simp only [Pi.pow_apply] at hv
  rw [h0] at hv
  have e : ∀ x, f x * f x = f x ^ 2 := fun x => by ring
  simp_rw [e] at hv ⊢
  linarith

/-- **`L²` contraction.** For a reversible, positive semidefinite kernel with a Poincaré inequality
of constant `c ≥ 1`, `k` steps shrink `∫ f²` of a bounded measurable `f` of mean zero by
`(1 - 1/c)^(2k)`. -/
theorem l2_contraction (h : P.IsReversible π)
    (hpsd : ∀ f : X → ℝ, BddMeas f → 0 ≤ ∫ x, f x * kernelOp P f x ∂π) {c : ℝ} (hc : 1 ≤ c)
    (hp : PoincareIneq P π c) {f : X → ℝ} (hf : BddMeas f) (h0 : ∫ x, f x ∂π = 0) (k : ℕ) :
    ∫ x, ((kernelOp P)^[k] f x) ^ 2 ∂π ≤ ((1 - 1 / c) ^ 2) ^ k * ∫ x, f x ^ 2 ∂π := by
  have key := contraction_pow (innerLin π) (opLin P)
    (fun f g => by
      rw [innerLin_apply, innerLin_apply]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _))
    (fun f => by
      rw [innerLin_apply]
      exact integral_nonneg fun x => mul_self_nonneg _)
    (fun f g => by
      rw [innerLin_apply, innerLin_apply]
      change ∫ x, kernelOp P f.1 x * g.1 x ∂π = ∫ x, f.1 x * kernelOp P g.1 x ∂π
      rw [← integral_mul_kernelOp_comm h f.2 g.2]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _))
    (fun f => by
      rw [innerLin_apply]
      exact hpsd f.1 f.2)
    (meanZero π)
    (fun f hf => by
      change ∫ x, kernelOp P f.1 x ∂π = 0
      rw [integral_kernelOp_of_invariant h.invariant f.2]
      exact hf)
    hc
    (fun f hf => by
      rw [innerLin_apply, innerLin_apply]
      exact poincare_meanZero h hp f.2 hf)
    ⟨f, hf⟩ h0 k
  rw [innerLin_apply, innerLin_apply, opLin_pow_coe] at key
  have e : ∀ g : X → ℝ, (fun x => g x ^ 2) = fun x => g x * g x :=
    fun g => funext fun x => by ring
  rw [e, e]
  exact key

/-- **Total variation, in densities.** From a density `0 ≤ ρ ≤ M` against `π`,
`½ ∫ |P^k ρ - 1| dπ ≤ ½ √(M - 1) (1 - 1/c)^k`. -/
theorem tv_bound (h : P.IsReversible π)
    (hpsd : ∀ f : X → ℝ, BddMeas f → 0 ≤ ∫ x, f x * kernelOp P f x ∂π) {c : ℝ} (hc : 1 ≤ c)
    (hp : PoincareIneq P π c) {ρ : X → ℝ} (hρm : Measurable ρ) {M : ℝ}
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρM : ∀ x, ρ x ≤ M) (hρ1 : ∫ x, ρ x ∂π = 1) (k : ℕ) :
    1 / 2 * ∫ x, |(kernelOp P)^[k] ρ x - 1| ∂π ≤ 1 / 2 * Real.sqrt (M - 1) * (1 - 1 / c) ^ k := by
  have hρ : BddMeas ρ := ⟨hρm, M, fun x => by rw [abs_of_nonneg (hρ0 x)]; exact hρM x⟩
  have hh : BddMeas fun x => ρ x - 1 := hρ.sub (BddMeas.const 1)
  have hr0 : 0 ≤ 1 - 1 / c := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hc
  have hmean : ∫ x, (ρ x - 1) ∂π = 0 := by
    rw [integral_sub (hρ.integrable _) (integrable_const _), hρ1]; simp
  have hcon := l2_contraction h hpsd hc hp hh hmean k
  rw [iterate_kernelOp_sub_const hρ 1 k] at hcon
  have hw := integral_sub_one_sq_le π (hρ.integrable _)
    (Eventually.of_forall hρ0) (Eventually.of_forall hρM) hρ1
  have hit : BddMeas fun x => (kernelOp P)^[k] ρ x - 1 := (hρ.iterate k).sub (BddMeas.const 1)
  have ha := integral_abs_le_sqrt π (hit.memLp _)
  have hsq : ∫ x, ((kernelOp P)^[k] ρ x - 1) ^ 2 ∂π ≤ ((1 - 1 / c) ^ k) ^ 2 * (M - 1) := by
    rw [← pow_mul, mul_comm k 2, pow_mul]
    exact hcon.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have hfin : ∫ x, |(kernelOp P)^[k] ρ x - 1| ∂π ≤ Real.sqrt (M - 1) * (1 - 1 / c) ^ k := by
    refine ha.trans ?_
    rw [mul_comm, ← Real.sqrt_sq (pow_nonneg hr0 k), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hfin (by norm_num)

/-- **Total variation.** Start the chain from a law with density `ρ ≤ M` against `π`. After `k`
steps every event `A` has probability within `½ √(M - 1) (1 - 1/c)^k` of `π(A)`. -/
theorem tv_law (h : P.IsReversible π)
    (hpsd : ∀ f : X → ℝ, BddMeas f → 0 ≤ ∫ x, f x * kernelOp P f x ∂π) {c : ℝ} (hc : 1 ≤ c)
    (hp : PoincareIneq P π c) {ρ : X → ℝ} (hρm : Measurable ρ) {M : ℝ}
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρM : ∀ x, ρ x ≤ M) (hρ1 : ∫ x, ρ x ∂π = 1) (k : ℕ)
    {A : Set X} (hA : MeasurableSet A) :
    |(law P (π.withDensity fun x => ENNReal.ofReal (ρ x)) k).real A - π.real A|
      ≤ 1 / 2 * Real.sqrt (M - 1) * (1 - 1 / c) ^ k := by
  have hρ : BddMeas ρ := ⟨hρm, M, fun x => by rw [abs_of_nonneg (hρ0 x)]; exact hρM x⟩
  rw [law_withDensity h hρ hρ0 k]
  exact (abs_withDensity_sub_le π (hρ.iterate k) (iterate_kernelOp_nonneg hρ0 k)
    (by rw [integral_iterate_kernelOp h.invariant hρ k, hρ1]) hA).trans
    (tv_bound h hpsd hc hp hρm hρ0 hρM hρ1 k)

end Main

/-- The number of steps: if `k ≥ c log (√M / ε)` then `½ √(M - 1) (1 - 1/c)^k ≤ ε`, for `c ≥ 1`. -/
theorem mixing_time_bound_of_le {c : ℝ} (hc : 1 ≤ c) {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) {k : ℕ}
    (hk : c * Real.log (Real.sqrt M / ε) ≤ k) :
    1 / 2 * Real.sqrt (M - 1) * (1 - 1 / c) ^ k ≤ ε := by
  have hc0 : 0 < c := by linarith
  have hr0 : 0 ≤ 1 - 1 / c := by rw [sub_nonneg, div_le_one hc0]; exact hc
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 (by linarith)
  have hpow : (1 - 1 / c) ^ k ≤ Real.exp (-(k / c)) := by
    have h1 : 1 - 1 / c ≤ Real.exp (-(1 / c)) := by
      have := Real.add_one_le_exp (-(1 / c)); linarith
    calc (1 - 1 / c) ^ k ≤ Real.exp (-(1 / c)) ^ k := pow_le_pow_left₀ hr0 h1 k
      _ = Real.exp (-(k / c)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp : Real.exp (-(k / c)) ≤ ε / Real.sqrt M := by
    have hlog : Real.log (Real.sqrt M / ε) ≤ k / c := by
      rw [le_div_iff₀ hc0]; linarith
    have : Real.exp (-(k / c)) ≤ Real.exp (-Real.log (Real.sqrt M / ε)) :=
      Real.exp_le_exp.2 (neg_le_neg hlog)
    rwa [← Real.log_inv, Real.exp_log (by positivity), inv_div] at this
  have hsqrt : Real.sqrt (M - 1) ≤ Real.sqrt M := Real.sqrt_le_sqrt (by linarith)
  calc 1 / 2 * Real.sqrt (M - 1) * (1 - 1 / c) ^ k
      ≤ 1 / 2 * Real.sqrt M * (ε / Real.sqrt M) := by
        apply mul_le_mul (by linarith [Real.sqrt_nonneg (M - 1)]) (hpow.trans hexp)
          (pow_nonneg hr0 k) (by positivity)
    _ = ε / 2 := by field_simp
    _ ≤ ε := by linarith

/-- **The mixing time.** For a reversible, positive semidefinite kernel with a Poincaré inequality
of constant `c ≥ 1`, started from a law with density at most `M` against `π`: after
`c log (√M / ε)` steps every event has probability within `ε` of its `π`-probability. -/
@[cites diaconis1991 lovasz1993 levin2017
  "Dirichlet form identity; a Poincaré inequality gives `L²` contraction and a mixing time from \
  a warm start"
  "Sources: Diaconis and Stroock 1991; Lovász and Simonovits 1993; Levin and Peres 2017. \
  textbook form; the warm start bound in terms of the density `M`"
  with PhyloLean.dirichletForm_eq PhyloLean.l2_contraction PhyloLean.tv_law]
theorem mixing_time_law [IsMarkovKernel P] [IsProbabilityMeasure π] (h : P.IsReversible π)
    (hpsd : ∀ f : X → ℝ, BddMeas f → 0 ≤ ∫ x, f x * kernelOp P f x ∂π) {c : ℝ} (hc : 1 ≤ c)
    (hp : PoincareIneq P π c) {ρ : X → ℝ} (hρm : Measurable ρ) {M ε : ℝ}
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρM : ∀ x, ρ x ≤ M) (hρ1 : ∫ x, ρ x ∂π = 1) (hε : 0 < ε) {k : ℕ}
    (hk : c * Real.log (Real.sqrt M / ε) ≤ k) {A : Set X} (hA : MeasurableSet A) :
    |(law P (π.withDensity fun x => ENNReal.ofReal (ρ x)) k).real A - π.real A| ≤ ε := by
  have hρ : BddMeas ρ := ⟨hρm, M, fun x => by rw [abs_of_nonneg (hρ0 x)]; exact hρM x⟩
  have hM : 1 ≤ M := by
    rw [← hρ1]
    have := integral_mono (hρ.integrable π) (integrable_const M) hρM
    simpa using this
  exact (tv_law h hpsd hc hp hρm hρ0 hρM hρ1 k hA).trans (mixing_time_bound_of_le hc hM hε hk)

end PhyloLean
