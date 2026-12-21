import PhyloLean.BirthDeath.Forward.FBDGivenAges
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The normaliser conditioned on the taxa and the ages: the polynomial recursion

The normalisers `Z_T(d)`, `Z_R(d)`, `Z_∞(d)` of `FBDGivenAges` (#40) have an `O(k²)` recursion over
the fossil ages, verified numerically and implemented in BEAST (`FossilAgesNormaliser`). Here it is
defined in the conventions of this library, and proved with no fossil (`k = 0`).

**The recursion.** Change time to `u(t) = λ ∫₀ᵗ g = λ (G(0) - G(t))`, `G = bdsGTail` (`agesU`), so
that each branching contributes `du`. Start from `Ψ₀(y) = (m - 1)! (4 ρ)^m y^m` and, for each
fossil age `s`, youngest first,

  `Ψ ↦ (y - u(s)) (ψ (1 - r) + w(s) (y - u(s))) Ψ'`, `w(s) = ψ (r + (1 - r) p₀(s)) / g(s)`

(`w(s) = saTip s` for `s > 0`; `agesStep`, `agesPoly`). `Ψ(y)` is, as a function of the `u`-time
`y`, the integrated weight of the labelled forests below `y`; `Ψ'` picks the lineage that receives
the fossil, which is a sampled ancestor (rate `ψ (1 - r)`) or a tip (`w`). Then, with
`n = m + k` samples,

  `Z_T(d) = g(T) Ψ'(u(T)) / 2^{n-1}`, `Z_R(d) = Ψ''(u(R)) / 2^{n-1}`,
  `Z_∞(d) = Ψ(λ G(0)) / (λ 2^{n-1})`

(`fbdOriginAgesRec`, `fbdRootAgesRec`, `fbdAgesRec`). The factor `2^{n-1}` is the orientation
constant of this library (`orientConst`, and the factor `ψ (1 - r) / 2` of a sampled ancestor in
`saTaxa`): the recursion is that of the agesforms check and of BEAST, which carry the orientations.

**Proved: no fossil.** With every sample at the present, `Z_T(0) = g(T) m! (4 ρ)^m u(T)^{m-1} / 2^{m-1}`
(`fbdOriginAgesNorm_eq_rec_zero`), `Z_R(0) = (m - 1) m! (4 ρ)^m u(R)^{m-2} / 2^{m-1}`
(`fbdRootAgesNorm_eq_rec_zero`), `Z_∞(0) = (m - 1)! (4 ρ)^m (λ G(0))^m / (λ 2^{m-1})`
(`fbdAgesNorm_eq_rec_zero`): from the factorisations of `FBDGivenAges` at `E = univ`, where the
ages are the point `0` of mass `1`, and the fossil-count generating functions at `z = 0`
(`tsum_fossil_countExt`, `tsum_fbdRootTaxaNorm`, `tsum_fbdFossNorm`), with
`b = 4 ρ g(T)`, `u = 4 ρ u(T)` (`pgfB_eq`, `pgfU_eq`) and `β(0) = 4 ρ λ G(0)` (`fossilBeta_zero_eq`).

**Consistency of the three forms.** Since the last step leaves the factor `y - u(s_max)`,
`Ψ(u(s_max)) = 0`, and `∫_{s_max}^∞ g(T) Ψ'(u(T)) dT = Ψ(λ G(0)) / λ`: the recursion for `Z_∞` is
the integral over the origin of that for `Z_T`, as `fbdAgesNorm_eq` is for the normalisers
(`integral_fbdOriginAgesRec`).

**Open: the general step (`k ≥ 1`).** The recursion for `Z_T(d)` with fossils is not proved here.
It needs the normaliser as a sum over ranked histories: `saMeasure T d univ` is a sum over the
ancestor sets and ranked trees of integrals over the heights, and the step adds the oldest fossil,
either as a tip on one of the `j` lineages alive at its age or as a sampled ancestor on one of them,
which needs the count of the ranked trees compatible with the order of the tip ages and of the
heights (a forest, `j` lineages, at each `u`-time) — not in the library. By
`integral_fbdOriginAgesRec` the recursion for `Z_∞` would follow from that for `Z_T`.

| Object | Meaning |
|---|---|
| `agesU lam mu psi rho t` | `u(t) = λ (G(0) - G(t)) = λ ∫₀ᵗ g` |
| `agesStep … s Ψ`, `agesPoly … m L` | one fossil at age `s`; `Ψ` after the fossil ages `L`, youngest first |
| `fossilAges d`, `extantNum d` | the fossil ages (the nonzero ages) in increasing order; the number of zero ages |
| `fbdOriginAgesRec`, `fbdRootAgesRec`, `fbdAgesRec` | the recursion's values of `Z_T(d)`, `Z_R(d)`, `Z_∞(d)` |

| Theorem | Statement |
|---|---|
| `pgfB_eq`, `pgfU_eq`, `fossilBeta_zero_eq` | `b = 4 ρ g(T)`, `u = 4 ρ u(T)`, `β(0) = 4 ρ λ G(0)` |
| `fbdOriginAgesNorm_eq_rec_zero` | **`Z_T(0)` is the recursion's value**, no fossil |
| `fbdRootAgesNorm_eq_rec_zero` | **`Z_R(0)` is the recursion's value**, no fossil, `n ≥ 2` |
| `fbdAgesNorm_eq_rec_zero` | **`Z_∞(0)` is the recursion's value**, no fossil |
| `agesPoly_eval_last` | `Ψ` vanishes at `u` of the last fossil age |
| `integral_bdsG_mul_eval_agesU` | `∫_a^∞ g(T) Ψ'(u(T)) dT = (Ψ(λ G(0)) - Ψ(u(a))) / λ` |
| `integral_fbdOriginAgesRec` | **the recursion for `Z_∞` is the origin integral of that for `Z_T`** |
-/

open MeasureTheory ProbabilityTheory Set Polynomial Real Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-! ### The recursion -/

variable (lam mu psi rho r) in
/-- `u(t) = λ (G(0) - G(t))`, `G = bdsGTail`: `λ ∫₀ᵗ g` for `t ≥ 0` (`integral_bdsG_Ioi`). -/
noncomputable def agesU (t : ℝ) : ℝ :=
  lam * (bdsGTail lam mu psi rho 0 - bdsGTail lam mu psi rho t)

variable (lam mu psi rho r) in
/-- One fossil at age `s`: `Ψ ↦ (y - u(s)) (ψ (1 - r) + w(s) (y - u(s))) Ψ'`, `w(s) = saTip s`. -/
noncomputable def agesStep (s : ℝ) (P : ℝ[X]) : ℝ[X] :=
  (X - C (agesU lam mu psi rho s)) *
    (C (psi * (1 - r)) + C (saTip lam mu psi rho r s) * (X - C (agesU lam mu psi rho s))) *
      derivative P

variable (lam mu psi rho r) in
/-- `Ψ` after the fossil ages `L`, youngest first, from `Ψ₀ = (m - 1)! (4 ρ)^m y^m`. -/
noncomputable def agesPoly (m : ℕ) (L : List ℝ) : ℝ[X] :=
  L.foldl (fun P s => agesStep lam mu psi rho r s P)
    (C ((m - 1).factorial * (4 * rho) ^ m) * X ^ m)

section Labelled

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The fossil ages (the nonzero ages) in increasing order. -/
noncomputable def fossilAges (d : ι → ℝ) : List ℝ :=
  ((Finset.univ.filter fun i => d i ≠ 0).val.map d).sort (· ≤ ·)

/-- The number of samples at the present. -/
noncomputable def extantNum (d : ι → ℝ) : ℕ := (Finset.univ.filter fun i => d i = 0).card

variable (lam mu psi rho r) in
/-- The recursion's value of `Z_T(d)`: `g(T) Ψ'(u(T)) / 2^{n-1}`. -/
noncomputable def fbdOriginAgesRec (T : ℝ) (d : ι → ℝ) : ℝ :=
  bdsG lam mu psi rho T *
    (derivative (agesPoly lam mu psi rho r (extantNum d) (fossilAges d))).eval
      (agesU lam mu psi rho T) / 2 ^ (Fintype.card ι - 1)

variable (lam mu psi rho r) in
/-- The recursion's value of `Z_R(d)`: `Ψ''(u(R)) / 2^{n-1}`. -/
noncomputable def fbdRootAgesRec (R : ℝ) (d : ι → ℝ) : ℝ :=
  (derivative (derivative (agesPoly lam mu psi rho r (extantNum d) (fossilAges d)))).eval
    (agesU lam mu psi rho R) / 2 ^ (Fintype.card ι - 1)

variable (lam mu psi rho r) in
/-- The recursion's value of `Z_∞(d)`: `Ψ(λ G(0)) / (λ 2^{n-1})`. -/
noncomputable def fbdAgesRec (d : ι → ℝ) : ℝ :=
  (agesPoly lam mu psi rho r (extantNum d) (fossilAges d)).eval
    (lam * bdsGTail lam mu psi rho 0) / (lam * 2 ^ (Fintype.card ι - 1))

theorem fossilAges_zero : fossilAges (fun _ : ι => (0 : ℝ)) = [] := by
  simp [fossilAges]

theorem extantNum_zero : extantNum (fun _ : ι => (0 : ℝ)) = Fintype.card ι := by
  simp [extantNum]

end Labelled

/-! ### `b`, `u` and `β` in the time `u` -/

/-- `B(t) = e^{c₁ t / 2} D₀(t)`. -/
theorem bdsB_eq_exp_mul_pgfD (t : ℝ) :
    bdsB lam mu psi rho t = exp (bdsC1 lam mu psi * t / 2) * pgfD lam mu psi rho t := by
  unfold bdsB pgfD pgfE
  have h1 : exp (bdsC1 lam mu psi * t / 2) * exp (-(bdsC1 lam mu psi * t))
      = exp (-(bdsC1 lam mu psi * t / 2)) := by rw [← Real.exp_add]; ring_nf
  linear_combination (-(1 - bdsC2 lam mu psi rho)) * h1

/-- **`b = 4 ρ g(T)`**. -/
theorem pgfB_eq (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t) :
    pgfB lam mu psi rho t = 4 * rho * bdsG lam mu psi rho t := by
  have hD := (pgfD_pos (mu := mu) hl hpsi hrho ht).ne'
  have he : exp (bdsC1 lam mu psi * t / 2) ^ 2 * pgfE lam mu psi t = 1 := by
    unfold pgfE; rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  have ha := (Real.exp_pos (bdsC1 lam mu psi * t / 2)).ne'
  have hE : pgfE lam mu psi t = 1 / exp (bdsC1 lam mu psi * t / 2) ^ 2 := by
    field_simp; linear_combination he
  unfold pgfB bdsG
  rw [bdsB_eq_exp_mul_pgfD, hE]
  field_simp

/-- **`u = 4 ρ u(T)`**. -/
theorem pgfU_eq (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t) :
    pgfU lam mu psi rho t = 4 * rho * agesU lam mu psi rho t := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hrho
  have hD := (pgfD_pos (mu := mu) hl hpsi hrho ht).ne'
  have hden := (bdsGTail_den_pos hc1 hc2 ht).ne'
  have hb : (1 + bdsC2 lam mu psi rho) ≠ 0 := by linarith
  have hF : exp (bdsC1 lam mu psi * t) * pgfE lam mu psi t = 1 := by
    unfold pgfE; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hD' : pgfD lam mu psi rho t * exp (bdsC1 lam mu psi * t)
      = (1 - bdsC2 lam mu psi rho) + (1 + bdsC2 lam mu psi rho) * exp (bdsC1 lam mu psi * t) := by
    unfold pgfD; linear_combination (1 - bdsC2 lam mu psi rho) * hF
  have hF0 := (Real.exp_pos (bdsC1 lam mu psi * t)).ne'
  have hE : pgfE lam mu psi t = 1 / exp (bdsC1 lam mu psi * t) := by
    field_simp; linear_combination hF
  have hDe : pgfD lam mu psi rho t = ((1 - bdsC2 lam mu psi rho) +
      (1 + bdsC2 lam mu psi rho) * exp (bdsC1 lam mu psi * t)) / exp (bdsC1 lam mu psi * t) := by
    field_simp; linear_combination hD'
  unfold pgfU agesU bdsGTail
  rw [mul_zero, Real.exp_zero, hE, hDe]
  have h2 : (1 - bdsC2 lam mu psi rho) + (1 + bdsC2 lam mu psi rho) * 1 = 2 := by ring
  rw [h2]
  have hden' : 1 + exp (bdsC1 lam mu psi * t) + exp (bdsC1 lam mu psi * t) * bdsC2 lam mu psi rho
      - bdsC2 lam mu psi rho ≠ 0 := fun h => hden (by linear_combination h)
  field_simp
  linear_combination (4 * rho) * mul_inv_cancel₀ hden'

/-- **`β(0) = 4 ρ λ G(0)`**. -/
theorem fossilBeta_zero_eq (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) :
    fossilBeta lam mu psi rho r 0 = 4 * rho * (lam * bdsGTail lam mu psi rho 0) := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hrho
  have hb : (1 + bdsC2 lam mu psi rho) ≠ 0 := by linarith
  have h := bdsC1_mul_one_add_bdsC2 (mu := mu) (rho := rho) (r := r) hl hpsi zero_lt_one rho
  simp only [mul_zero, add_zero, sub_zero, mul_one, sub_self] at h
  unfold fossilBeta bdsGTail
  rw [← h, mul_zero, Real.exp_zero]
  field_simp
  ring

/-! ### No fossil -/

section Zero

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem agesPattern_univ : agesPattern (Finset.univ : Finset ι) = {fun _ => (0 : ℝ)} := by
  ext d
  simp only [agesPattern, Finset.mem_univ, iff_true, mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun h => funext h, fun h i => by rw [h]⟩

theorem pi_bdsTipRef_zero : Measure.pi (fun _ : ι => bdsTipRef) {fun _ => (0 : ℝ)} = 1 := by
  have e : ({fun _ => (0 : ℝ)} : Set (ι → ℝ)) = univ.pi fun _ => {(0 : ℝ)} := by
    ext d; simp [funext_iff]
  rw [e, Measure.pi_pi]
  simp [bdsTipRef]

/-- At `E = univ` the integral over the ages is the value at the ages `0`. -/
theorem lintegral_agesPattern_univ {S : Set (ι → ℝ)} (hS : (fun _ => (0 : ℝ)) ∈ S)
    (f : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ d in S, (agesPattern Finset.univ).indicator f d ∂Measure.pi (fun _ : ι => bdsTipRef)
      = f fun _ => 0 := by
  rw [agesPattern_univ, lintegral_indicator (measurableSet_singleton _),
    Measure.restrict_restrict (measurableSet_singleton _), singleton_inter_of_mem hS,
    lintegral_singleton, pi_bdsTipRef_zero, mul_one]

theorem lintegral_agesPattern_univ' (f : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ d, (agesPattern Finset.univ).indicator f d ∂Measure.pi (fun _ : ι => bdsTipRef)
      = f fun _ => 0 := by
  rw [← setLIntegral_univ]
  exact lintegral_agesPattern_univ (mem_univ _) f

theorem orientConst_eq_ofReal :
    orientConst ι = ENNReal.ofReal (2 ^ (Fintype.card ι - 1) / (Fintype.card ι).factorial) := by
  rw [orientConst, ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos _),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]

/-- From `orientConst ι * Z = ofReal q` to `Z = ofReal (q n! / 2^{n-1})`. -/
theorem eq_ofReal_of_orientConst_mul {Z : ℝ≥0∞} {q : ℝ} (h : orientConst ι * Z = ENNReal.ofReal q) :
    Z = ENNReal.ofReal (q * (Fintype.card ι).factorial / 2 ^ (Fintype.card ι - 1)) := by
  have hc : (0 : ℝ) < 2 ^ (Fintype.card ι - 1) / (Fintype.card ι).factorial :=
    div_pos (by positivity) (by exact_mod_cast Nat.factorial_pos _)
  rw [orientConst_eq_ofReal] at h
  have h0 : ENNReal.ofReal (2 ^ (Fintype.card ι - 1) / (Fintype.card ι).factorial) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hc).ne'
  rw [← ENNReal.eq_div_iff h0 ENNReal.ofReal_ne_top] at h
  rw [h, ← ENNReal.ofReal_div_of_pos hc]
  congr 1
  field_simp

variable (hp : BdsrParams lam mu psi rho r)
include hp

/-- `P_T(N = n, M = n) = b u^{n-1}`: the fossil-count generating function at `z = 0`. -/
theorem bdsrLaw_countExt_self (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    bdsrLaw hp T (Planar.countExt (m + 1) (m + 1))
      = ENNReal.ofReal (pgfB lam mu psi rho T * pgfU lam mu psi rho T ^ m) := by
  have h := tsum_fossil_countExt hp hl hpsi le_rfl zero_lt_one hT m
  rw [tsum_eq_single 0 fun k hk => by simp [hk]] at h
  simpa [fossilB, fossilU] using h

/-- **No fossil, given the origin: `Z_T(0) = g(T) m! (4 ρ)^m u(T)^{m-1} / 2^{m-1}`**, the
recursion's value, for `λ, ψ > 0`, `T ≥ 0`. -/
theorem fbdOriginAgesNorm_eq_rec_zero (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ} (hT : 0 ≤ T) :
    fbdOriginAgesNorm lam mu psi rho r T (fun _ : ι => 0)
      = ENNReal.ofReal (fbdOriginAgesRec lam mu psi rho r T (fun _ : ι => 0)) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨Fintype.card ι - 1, by
    have := Fintype.card_pos (α := ι); omega⟩
  have h1 := fbdOriginTaxaPiece_univ hp T (Finset.univ : Finset ι)
  rw [fbdOriginTaxaPiece_univ_eq_lintegral hp hl hpsi hT, lintegral_agesPattern_univ
      (fun i _ => ⟨le_rfl, hT⟩),
    Finset.card_univ, Nat.choose_self, Nat.cast_one, mul_one, hm,
    bdsrLaw_countExt_self hp hl hpsi hT m] at h1
  rw [eq_ofReal_of_orientConst_mul h1, fbdOriginAgesRec, fossilAges_zero, extantNum_zero, hm,
    agesPoly, List.foldl_nil, derivative_C_mul_X_pow, pgfB_eq hl hpsi hp.rho_nonneg hT,
    pgfU_eq hl hpsi hp.rho_nonneg hT]
  congr 1
  simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  ring

/-- **No fossil, given the root age: `Z_R(0) = (m - 1) m! (4 ρ)^m u(R)^{m-2} / 2^{m-1}`**, the
recursion's value, for `n ≥ 2`, `λ, ψ, R > 0`. -/
theorem fbdRootAgesNorm_eq_rec_zero (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι)
    {R : ℝ} (hR : 0 < R) :
    fbdRootAgesNorm lam mu psi rho r R (fun _ : ι => 0)
      = ENNReal.ofReal (fbdRootAgesRec lam mu psi rho r R (fun _ : ι => 0)) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 2 := ⟨Fintype.card ι - 2, by omega⟩
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have hg := bdsG_pos hc1 hc2 hR.le (rho := rho)
  have h1 := fbdRootTaxaPiece_univ hp hl hpsi hn hR (Finset.univ : Finset ι)
  rw [fbdRootTaxaPiece_univ_eq_lintegral hn, lintegral_agesPattern_univ
      (fun i _ => ⟨le_rfl, hR.le⟩),
    Finset.card_univ, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, hm] at h1
  have h2 := tsum_fbdRootTaxaNorm hp hl hpsi le_rfl zero_lt_one hR.le m
  rw [tsum_eq_single 0 fun k hk => by simp [hk]] at h2
  simp only [pow_zero, one_mul, fossilA, fossilB, fossilU, mul_zero, add_zero, sub_zero,
    mul_one, sub_self, zero_mul] at h2
  rw [h2, pgfB_eq hl hpsi hp.rho_nonneg hR.le, pgfU_eq hl hpsi hp.rho_nonneg hR.le] at h1
  have h3 : orientConst ι * fbdRootAgesNorm lam mu psi rho r R (fun _ : ι => 0)
      = ENNReal.ofReal ((4 * rho) ^ 2 * (4 * rho * agesU lam mu psi rho R) ^ m * (m + 1)) := by
    have hg2 : ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
    refine (ENNReal.mul_right_inj hg2 ENNReal.ofReal_ne_top).1 ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← mul_assoc, h1]
    congr 1
    ring

  rw [eq_ofReal_of_orientConst_mul h3, fbdRootAgesRec, fossilAges_zero, extantNum_zero, hm,
    agesPoly, List.foldl_nil, derivative_C_mul_X_pow, derivative_C_mul_X_pow]
  congr 1
  simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel, Nat.factorial_succ,
    show m + 2 - 1 = m + 1 by omega]
  push_cast
  ring

/-- **No fossil, the origin integrated out: `Z_∞(0) = (m - 1)! (4 ρ)^m (λ G(0))^m / (λ 2^{m-1})`**,
the recursion's value, for `λ, ψ, ρ > 0`. -/
theorem fbdAgesNorm_eq_rec_zero (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) :
    fbdAgesNorm lam mu psi rho r (fun _ : ι => 0)
      = ENNReal.ofReal (fbdAgesRec lam mu psi rho r (fun _ : ι => 0)) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨Fintype.card ι - 1, by
    have := Fintype.card_pos (α := ι); omega⟩
  have hE : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  have h1 := fbdGivenTaxaPiece_univ_eq hp hE
  rw [fbdGivenTaxaPiece_univ_eq_lintegral hp hl hpsi hE, lintegral_agesPattern_univ',
    Finset.card_univ, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, hm] at h1
  have h2 := tsum_fbdFossNorm hp hl hpsi hrho le_rfl zero_lt_one m
  rw [tsum_eq_single 0 fun k hk => by simp [hk]] at h2
  simp only [pow_zero, one_mul] at h2
  rw [h2, fossilBeta_zero_eq hl hpsi hrho.le] at h1
  rw [eq_ofReal_of_orientConst_mul h1, fbdAgesRec, fossilAges_zero, extantNum_zero, hm,
    agesPoly, List.foldl_nil]
  congr 1
  simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel, Nat.factorial_succ]
  have hl' := hl.ne'
  field_simp
  push_cast
  ring

end Zero

/-! ### Consistency: the origin integrated out -/

theorem agesPoly_append (m : ℕ) (L : List ℝ) (s : ℝ) :
    agesPoly lam mu psi rho r m (L ++ [s])
      = agesStep lam mu psi rho r s (agesPoly lam mu psi rho r m L) := by
  simp [agesPoly, List.foldl_append]

theorem agesU_zero : agesU lam mu psi rho 0 = 0 := by simp [agesU]

/-- **`Ψ` vanishes at `u` of the last fossil age** (at `u(0) = 0` with no fossil, `m ≥ 1`). -/
theorem agesPoly_eval_last {m : ℕ} (hm : 1 ≤ m) (L : List ℝ) :
    (agesPoly lam mu psi rho r m L).eval (agesU lam mu psi rho (L.getLastD 0)) = 0 := by
  induction L using List.reverseRecOn with
  | nil =>
    simp only [List.getLastD_nil, agesU_zero, agesPoly, List.foldl_nil, eval_mul, eval_C,
      eval_pow, eval_X]
    rw [zero_pow (by omega), mul_zero]
  | append_singleton L s _ =>
    rw [List.getLastD_concat, agesPoly_append]
    simp [agesStep]

theorem bdsGTail_le_zero (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {t : ℝ}
    (ht : 0 ≤ t) : bdsGTail lam mu psi rho t ≤ bdsGTail lam mu psi rho 0 := by
  have hb : 0 < 1 + bdsC2 lam mu psi rho := by linarith
  have he : 1 ≤ exp (bdsC1 lam mu psi * t) := Real.one_le_exp (by positivity)
  unfold bdsGTail
  rw [mul_zero, Real.exp_zero]
  refine one_div_le_one_div_of_le (mul_pos (mul_pos hc1 hb) (by linarith)) ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos hc1 hb).le
  nlinarith

theorem agesU_mem (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho)
    {t : ℝ} (ht : 0 ≤ t) :
    agesU lam mu psi rho t ∈ Icc 0 (lam * bdsGTail lam mu psi rho 0) := by
  have h1 := bdsGTail_le_zero hc1 hc2 ht
  have h2 := bdsGTail_pos hc1 hc2 ht
  unfold agesU
  constructor <;> nlinarith

theorem measurable_agesU : Measurable (agesU lam mu psi rho) := by
  unfold agesU bdsGTail; fun_prop

/-- **`∫_a^∞ g(T) Ψ'(u(T)) dT = (Ψ(λ G(0)) - Ψ(u(a))) / λ`**, for every polynomial `Ψ`, `a ≥ 0`. -/
theorem integral_bdsG_mul_eval_agesU (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho)
    (P : ℝ[X]) {a : ℝ} (ha : 0 ≤ a) :
    ∫ T in Ioi a, bdsG lam mu psi rho T * (derivative P).eval (agesU lam mu psi rho T)
      = (P.eval (lam * bdsGTail lam mu psi rho 0) - P.eval (agesU lam mu psi rho a)) / lam := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hrho
  have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun T => P.eval (agesU lam mu psi rho T) / lam)
      (bdsG lam mu psi rho x * (derivative P).eval (agesU lam mu psi rho x)) x := by
    intro x hx
    have hu : HasDerivAt (agesU lam mu psi rho) (lam * bdsG lam mu psi rho x) x := by
      have := ((hasDerivAt_bdsGTail hc1 hc2 (ha.trans hx)).const_add
        (bdsGTail lam mu psi rho 0)).const_mul lam
      convert this using 1
      funext t; simp [agesU, sub_eq_add_neg]
    have := ((Polynomial.hasDerivAt P (agesU lam mu psi rho x)).comp x hu).div_const lam
    exact this.congr_deriv (by field_simp)
  have hint : IntegrableOn (fun x => bdsG lam mu psi rho x *
      (derivative P).eval (agesU lam mu psi rho x)) (Ioi a) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := lam * bdsGTail lam mu psi rho 0)).exists_bound_of_continuousOn
      (derivative P).continuous.continuousOn
    have := (integrableOn_bdsG_Ioi hc1 hc2 ha).bdd_mul
      (f := fun x => (derivative P).eval (agesU lam mu psi rho x)) (c := C)
      ((derivative P).continuous.measurable.comp measurable_agesU).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        hC _ (agesU_mem hl hc1 hc2 (ha.trans (le_of_lt hx))))
    rw [IntegrableOn]
    simpa only [mul_comm] using this
  have hlim : Tendsto (fun T => P.eval (agesU lam mu psi rho T) / lam) atTop
      (𝓝 (P.eval (lam * bdsGTail lam mu psi rho 0) / lam)) := by
    have hu : Tendsto (agesU lam mu psi rho) atTop (𝓝 (lam * bdsGTail lam mu psi rho 0)) := by
      have := ((tendsto_bdsGTail hc1 hc2).const_sub (bdsGTail lam mu psi rho 0)).const_mul lam
      have e : agesU lam mu psi rho
          = fun x => lam * (bdsGTail lam mu psi rho 0 - bdsGTail lam mu psi rho x) := rfl
      rw [e]
      simpa using this
    exact ((P.continuous.tendsto _).comp hu).div_const lam
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  ring

section Consistency

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fossilAges_nonneg {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) : ∀ x ∈ fossilAges d, 0 ≤ x := by
  intro x hx
  rw [fossilAges, Multiset.mem_sort, Multiset.mem_map] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact hd0 i

theorem getLastD_nonneg : ∀ L : List ℝ, (∀ x ∈ L, 0 ≤ x) → 0 ≤ L.getLastD 0 := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton L s _ =>
    intro h; rw [List.getLastD_concat]; exact h s (by simp)

/-- **The recursion for `Z_∞` is the origin integral of that for `Z_T`**: with `a` the oldest
fossil age (`0` with no fossil), `Z_∞^rec(d) = ∫_a^∞ Z_T^rec(d) dT`, for nonnegative ages and
`m ≥ 1` extant samples; as `Z_∞(d) = ∫ Z_T(d) dT` (`fbdAgesNorm_eq`). -/
theorem integral_fbdOriginAgesRec (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho)
    {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hm : 1 ≤ extantNum d) :
    ∫ T in Ioi ((fossilAges d).getLastD 0), fbdOriginAgesRec lam mu psi rho r T d
      = fbdAgesRec lam mu psi rho r d := by
  unfold fbdOriginAgesRec fbdAgesRec
  rw [integral_div, integral_bdsG_mul_eval_agesU hl hpsi hrho _
    (getLastD_nonneg _ (fossilAges_nonneg hd0)), agesPoly_eval_last hm, sub_zero]
  field_simp

end Consistency

end PhyloLean
