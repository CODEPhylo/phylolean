import PhyloLean.Cites
import PhyloLean.BirthDeath.Forward.FBDGivenTaxaRoot

/-!
# The fossil-count generating functions given the origin or the root age

The closed forms behind the two forms of the fossilized birth-death law conditioned on the taxa with the
age of the tree fixed (`FBDGivenTaxaRoot`, #40), as generating functions in the number of fossils,
`z ∈ [0, 1)`, which determine the coefficients.

**Fractional linear in `y`.** At fixed rates `(λ, μ, ψ)`, with `c₁`, `c₂ = c₂(ρ)`, `E = e^{-c₁ t}`,
`D₀ = (1 + c₂) + E (1 - c₂)`, the probability of no sample is a Möbius function of the sampling
probability at the present:

  `p₀(t; ρ (1 - y)) - p₀(t; ρ) = b y / (1 - u y)`, `b = 4 ρ E / D₀²`, `u = 2 λ ρ (1 - E) / (c₁ D₀)`

(`bdsP0_sub_eq_pgf`), with `b ≥ 0` and `0 ≤ u < 1`. At the rates `(λ, μ + r ψ z, ψ (1 - z))` of
`bdsrFossPgf_eq_fossilPgf` the joint generating function of one lineage is therefore
`E_t[z^K y^M] = a(z) + b(z) ∑_{j ≥ 1} u(z)^{j-1} y^j`, `a(z) = E_t[z^K; M = 0]`.

**Given the origin.** By one-sided uniqueness of power-series coefficients,

  **`∑_k z^k P_T(K = k, M = m) = b(z) u(z)^{m-1}`** for `m ≥ 1` (`tsum_fossil_countExt`).

**Given the root age.** `∑_k z^k F(k, 0) = a(z) - p₀(R)` (a sample, none extant) and
`∑_k z^k F(k, j) = b u^{j-1}` for `j ≥ 1` (`tsum_fbdRootTaxaF_zero`, `tsum_fbdRootTaxaF_succ`), so
by the Cauchy product the convolution `Z_{k,m}(R)` of `FBDGivenTaxaRoot` has

  **`∑_k z^k Z_{k,1}(R) = 2 (a - p₀(R)) b`**, **`∑_k z^k Z_{k,m}(R) = b u^{m-2} (2 (a - p₀(R)) u + (m - 1) b)`**
  for `m ≥ 2` (`tsum_fbdRootTaxaNorm_one`, `tsum_fbdRootTaxaNorm`).

| Object | Meaning |
|---|---|
| `pgfE`, `pgfD`, `pgfB`, `pgfU` | `E = e^{-c₁ t}`, `D₀`, `b`, `u` at rates `(λ, μ, ψ, ρ)` |
| `fossilA`, `fossilB`, `fossilU` | `a(z)`, `b(z)`, `u(z)`: at `(λ, μ + r ψ z, ψ (1 - z), ρ)` |
| `rootConv a₀ b u` | `f(0) = a₀`, `f(j + 1) = b u^j` |

| Theorem | Statement |
|---|---|
| `bdsP0_sub_eq_pgf` | **`p₀(ρ (1 - y)) - p₀(ρ) = b y / (1 - u y)`** |
| `pgfB_nonneg`, `pgfU_nonneg`, `pgfU_lt_one` | `b ≥ 0`, `0 ≤ u < 1` |
| `tsum_fossil_countExt` | **given the origin: `∑_k z^k P_T(K = k, M = m + 1) = b u^m`** |
| `tsum_fbdRootTaxaF_zero`, `tsum_fbdRootTaxaF_succ` | the generating functions of `F(·, j)` |
| `sum_rootConv` | `∑_{i + j = n + 1} f(i) f(j) = 2 a₀ b u^n + n b² u^{n-1}` |
| `tsum_fbdRootTaxaNorm_one`, `tsum_fbdRootTaxaNorm` | **given the root age: the generating functions of `Z_{k,m}(R)`** |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### Fractional linear in the sampling probability at the present -/

/-- `E = e^{-c₁ t}`. -/
noncomputable def pgfE (lam mu psi t : ℝ) : ℝ := exp (-(bdsC1 lam mu psi * t))

/-- `D₀ = (1 + c₂) + E (1 - c₂)`. -/
noncomputable def pgfD (lam mu psi rho t : ℝ) : ℝ :=
  1 + bdsC2 lam mu psi rho + pgfE lam mu psi t * (1 - bdsC2 lam mu psi rho)

/-- `b = 4 ρ E / D₀²`. -/
noncomputable def pgfB (lam mu psi rho t : ℝ) : ℝ :=
  4 * rho * pgfE lam mu psi t / pgfD lam mu psi rho t ^ 2

/-- `u = 2 λ ρ (1 - E) / (c₁ D₀)`. -/
noncomputable def pgfU (lam mu psi rho t : ℝ) : ℝ :=
  2 * lam * rho * (1 - pgfE lam mu psi t) / (bdsC1 lam mu psi * pgfD lam mu psi rho t)

variable {lam mu psi rho r : ℝ}

theorem pgfE_pos (lam mu psi t : ℝ) : 0 < pgfE lam mu psi t := exp_pos _

theorem pgfE_le_one (hl : 0 < lam) (hpsi : 0 < psi) {t : ℝ} (ht : 0 ≤ t) :
    pgfE lam mu psi t ≤ 1 :=
  exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (bdsC1_pos hl hpsi).le ht))

/-- `c₁ - (λ - μ - ψ) > 0`. -/
theorem bdsC1_sub_pos (hl : 0 < lam) (hpsi : 0 < psi) : 0 < bdsC1 lam mu psi - (lam - mu - psi) := by
  have hc := bdsC1_pos (mu := mu) hl hpsi
  have h := bdsC2_gt (mu := mu) (rho := 0) hl hpsi le_rfl
  unfold bdsC2 at h
  rw [lt_div_iff₀ hc] at h
  linarith

/-- `c₁ c₂ = -(λ - μ - 2 λ ρ - ψ)`. -/
theorem bdsC1_mul_bdsC2 (hl : 0 < lam) (hpsi : 0 < psi) :
    bdsC1 lam mu psi * bdsC2 lam mu psi rho = -(lam - mu - 2 * lam * rho - psi) := by
  have hc := (bdsC1_pos (mu := mu) hl hpsi).ne'
  unfold bdsC2; field_simp

/-- `c₁ D₀ - 2 λ ρ (1 - E) = (c₁ - (λ - μ - ψ)) (1 - E) + 2 c₁ E > 0`. -/
theorem pgfD_key (hl : 0 < lam) (hpsi : 0 < psi) {t : ℝ} (ht : 0 ≤ t) :
    0 < bdsC1 lam mu psi * pgfD lam mu psi rho t - 2 * lam * rho * (1 - pgfE lam mu psi t) := by
  have hc := bdsC1_pos (mu := mu) hl hpsi
  have h0 := bdsC1_sub_pos (mu := mu) hl hpsi
  have hcd := bdsC1_mul_bdsC2 (mu := mu) (rho := rho) hl hpsi
  have hE := pgfE_pos lam mu psi t
  have hE1 := pgfE_le_one (mu := mu) hl hpsi ht
  have e : bdsC1 lam mu psi * pgfD lam mu psi rho t - 2 * lam * rho * (1 - pgfE lam mu psi t)
      = (bdsC1 lam mu psi - (lam - mu - psi)) * (1 - pgfE lam mu psi t)
        + 2 * bdsC1 lam mu psi * pgfE lam mu psi t := by
    unfold pgfD; linear_combination (1 - pgfE lam mu psi t) * hcd
  rw [e]
  have : 0 ≤ (bdsC1 lam mu psi - (lam - mu - psi)) * (1 - pgfE lam mu psi t) :=
    mul_nonneg h0.le (by linarith)
  have : 0 < 2 * bdsC1 lam mu psi * pgfE lam mu psi t := by positivity
  linarith

theorem pgfD_pos (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t) :
    0 < pgfD lam mu psi rho t := by
  have hc := bdsC1_pos (mu := mu) hl hpsi
  have h := pgfD_key (mu := mu) (rho := rho) hl hpsi ht
  have hE1 := pgfE_le_one (mu := mu) hl hpsi ht
  have : 0 ≤ 2 * lam * rho * (1 - pgfE lam mu psi t) := mul_nonneg (by positivity) (by linarith)
  by_contra hn
  push Not at hn
  nlinarith

theorem pgfB_nonneg (hrho : 0 ≤ rho) (t : ℝ) :
    0 ≤ pgfB lam mu psi rho t := by
  have := pgfE_pos lam mu psi t
  unfold pgfB; positivity

theorem pgfU_nonneg (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ pgfU lam mu psi rho t := by
  have hc := bdsC1_pos (mu := mu) hl hpsi
  have hD := pgfD_pos (mu := mu) hl hpsi hrho ht
  have hE1 := pgfE_le_one (mu := mu) hl hpsi ht
  unfold pgfU
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

theorem pgfU_lt_one (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t) :
    pgfU lam mu psi rho t < 1 := by
  have hc := bdsC1_pos (mu := mu) hl hpsi
  have hD := pgfD_pos (mu := mu) hl hpsi hrho ht
  have h := pgfD_key (mu := mu) (rho := rho) hl hpsi ht
  unfold pgfU
  rw [div_lt_one (by positivity)]
  linarith

/-- **`p₀(t; ρ (1 - y)) - p₀(t; ρ) = b y / (1 - u y)`**, for `λ, ψ > 0`, `ρ ≥ 0`, `t ≥ 0`,
`y ≤ 1`: the probability of no sample is fractional linear in the sampling probability at the
present. -/
theorem bdsP0_sub_eq_pgf (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t)
    {y : ℝ} (hy1 : y ≤ 1) :
    bdsP0 lam mu psi (rho * (1 - y)) t - bdsP0 lam mu psi rho t
      = pgfB lam mu psi rho t * y / (1 - pgfU lam mu psi rho t * y) := by
  have hc := bdsC1_pos (mu := mu) hl hpsi
  have hD := pgfD_pos (mu := mu) hl hpsi hrho ht
  have hkey := pgfD_key (mu := mu) (rho := rho) hl hpsi ht
  have hE1 := pgfE_le_one (mu := mu) hl hpsi ht
  set c := bdsC1 lam mu psi with hcdef
  set d := bdsC2 lam mu psi rho with hddef
  set E := pgfE lam mu psi t with hEdef
  set D := pgfD lam mu psi rho t with hDdef
  have hd' : bdsC2 lam mu psi (rho * (1 - y)) = d - 2 * lam * rho / c * y := by
    simp only [hddef, bdsC2, ← hcdef]; field_simp; ring
  set Y := exp (c * t / 2) with hY
  have hYpos : 0 < Y := exp_pos _
  have hX : exp (-(c * t / 2)) = Y * E := by
    rw [hY, hEdef, pgfE, ← hcdef, ← exp_add]; congr 1; ring
  have hB : ∀ d' : ℝ, bdsC2 lam mu psi (rho * (1 - y)) = d' →
      bdsB lam mu psi (rho * (1 - y)) t = Y * (1 + d' + E * (1 - d')) ∧
      bdsB' lam mu psi (rho * (1 - y)) t = c / 2 * (Y * (1 + d' - E * (1 - d'))) := by
    intro d' h
    refine ⟨?_, ?_⟩
    · rw [bdsB, h, ← hcdef, hX]; ring
    · rw [bdsB', h, ← hcdef, hX]; ring
  have hB0 : bdsB lam mu psi rho t = Y * D ∧
      bdsB' lam mu psi rho t = c / 2 * (Y * (1 + d - E * (1 - d))) := by
    refine ⟨?_, ?_⟩
    · rw [bdsB, ← hddef, ← hcdef, hX, hDdef, pgfD, ← hddef, ← hEdef]; ring
    · rw [bdsB', ← hddef, ← hcdef, hX]; ring
  obtain ⟨h1, h2⟩ := hB _ hd'
  obtain ⟨h3, h4⟩ := hB0
  -- the denominator at `ρ (1 - y)`
  set δ := 2 * lam * rho / c with hδ
  have hu : pgfU lam mu psi rho t = (1 - E) * δ / D := by
    rw [pgfU, ← hcdef, ← hEdef, ← hDdef, hδ]; field_simp
  have hDexp : D = 1 + d + E * (1 - d) := by rw [hDdef, pgfD, ← hddef, ← hEdef]
  have hDy0 : D * (1 - (1 - E) * δ / D * y) = D - (1 - E) * δ * y := by field_simp
  have huy : 0 < 1 - pgfU lam mu psi rho t * y := by
    have := pgfU_lt_one (mu := mu) hl hpsi hrho ht
    have := pgfU_nonneg (mu := mu) hl hpsi hrho ht
    nlinarith
  have hD' : 0 < D - (1 - E) * δ * y := by
    rw [← hDy0, ← hu]; positivity
  have e1 : 1 + (d - δ * y) + E * (1 - (d - δ * y)) = D - (1 - E) * δ * y := by rw [hDexp]; ring
  rw [show d - 2 * lam * rho / c * y = d - δ * y from rfl, e1] at h1
  rw [show d - 2 * lam * rho / c * y = d - δ * y from rfl] at h2
  unfold bdsP0
  rw [h1, h2, h3, h4, pgfB, ← hEdef, ← hDdef, hu]
  have hY0 := hYpos.ne'
  have hD0 := hD.ne'
  have hD'0 := hD'.ne'
  have hc0 := hc.ne'
  have hl0 := hl.ne'
  have h4r : 4 * rho = 2 * c * δ / lam := by rw [hδ]; field_simp; ring
  rw [h4r, show 1 - (1 - E) * δ / D * y = (D - (1 - E) * δ * y) / D by field_simp]
  have hN : 1 + (d - δ * y) - E * (1 - (d - δ * y)) = (1 + d - E * (1 - d)) - (1 + E) * δ * y := by
    ring
  rw [hN]
  generalize hW : D - (1 - E) * δ * y = W at hD'0 ⊢
  field_simp
  rw [← hW, hDexp]
  ring

/-! ### At the rates of the fossil count -/

/-- `a(z) = p₀(t; λ, μ + r ψ z, ψ (1 - z), ρ) = E_t[z^K; M = 0]`. -/
noncomputable def fossilA (lam mu psi rho r z t : ℝ) : ℝ :=
  bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) rho t

/-- `b(z)`: `b` at the rates `(λ, μ + r ψ z, ψ (1 - z), ρ)`. -/
noncomputable def fossilB (lam mu psi rho r z t : ℝ) : ℝ :=
  pgfB lam (mu + r * psi * z) (psi * (1 - z)) rho t

/-- `u(z)`: `u` at the rates `(λ, μ + r ψ z, ψ (1 - z), ρ)`. -/
noncomputable def fossilU (lam mu psi rho r z t : ℝ) : ℝ :=
  pgfU lam (mu + r * psi * z) (psi * (1 - z)) rho t

variable (hp : BdsrParams lam mu psi rho r)

theorem fossilExtQ_le_one {z : ℝ} (hz1 : z ≤ 1) (m : ℕ) (T : ℝ) : fossilExtQ hp z m T ≤ 1 := by
  unfold fossilExtQ
  calc ∫⁻ a in Planar.extantCount ⁻¹' {m}, ENNReal.ofReal z ^ Planar.fossilCount a ∂bdsrLaw hp T
      ≤ ∫⁻ _ in Planar.extantCount ⁻¹' {m}, 1 ∂bdsrLaw hp T :=
        lintegral_mono fun a => pow_le_one₀ bot_le (ENNReal.ofReal_le_one.2 hz1)
    _ ≤ 1 := by rw [setLIntegral_const, one_mul]; exact prob_le_one

/-- `∑_{m ≥ 1} yᵐ E_T[z^K; M = m] = b y / (1 - u y)`. -/
theorem tsum_fossilExtQ_succ_eq (hl : 0 < lam) (hpsi : 0 < psi) {z y : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    ∑' m, ENNReal.ofReal y ^ (m + 1) * fossilExtQ hp z (m + 1) T
      = ENNReal.ofReal (fossilB lam mu psi rho r z T * y /
          (1 - fossilU lam mu psi rho r z T * y)) := by
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  rw [tsum_fossilExtQ_succ hp hl hpsi hz0 hz1 hy0 hy1 hT,
    bdsP0_sub_eq_pgf hl hpsi' hp.rho_nonneg hT hy1]
  rfl

/-- **Given the origin: `E_T[z^K; M = m + 1] = b(z) u(z)^m`**, for `λ, ψ > 0`, `z ∈ [0, 1)`,
`T ≥ 0`. -/
theorem fossilExtQ_succ_eq (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    {T : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    fossilExtQ hp z (m + 1) T
      = ENNReal.ofReal (fossilB lam mu psi rho r z T * fossilU lam mu psi rho r z T ^ m) := by
  set b := fossilB lam mu psi rho r z T with hbdef
  set u := fossilU lam mu psi rho r z T with hudef
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  have hb : 0 ≤ b := pgfB_nonneg hp.rho_nonneg T
  have hu0 : 0 ≤ u := pgfU_nonneg hl hpsi' hp.rho_nonneg hT
  have hu1 : u < 1 := pgfU_lt_one hl hpsi' hp.rho_nonneg hT
  set A : ℕ → ℝ≥0∞ := fun m => fossilExtQ hp z (m + 1) T with hA
  have hAle : ∀ m, A m ≤ 1 := fun m => fossilExtQ_le_one hp hz1.le _ _
  have hAtop : ∀ m, A m ≠ ⊤ := fun m => ne_top_of_le_ne_top ENNReal.one_ne_top (hAle m)
  set a : ℕ → ℝ := fun m => (A m).toReal with hadef
  set c : ℕ → ℝ := fun m => b * u ^ m with hcdef
  have ha : ∀ m, |a m| ≤ 1 := fun m => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hAle m)
  have hc : ∀ m, |c m| ≤ b := fun m => by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hb (pow_le_one₀ hu0 hu1.le)
  have hac : ∀ m, |a m - c m| ≤ 1 + b := fun m =>
    (abs_sub _ _).trans (add_le_add (ha m) (hc m))
  have key : ∀ y, 0 < y → y < 1 / 2 → ∑' n, (a n - c n) * y ^ n = 0 := by
    intro y hy0 hy1
    have hy1' : y ≤ 1 := by linarith
    have h2 := tsum_fossilExtQ_succ_eq hp hl hpsi hz0 hz1 hy0.le hy1' hT
    rw [← hbdef, ← hudef] at h2
    have huy : 0 ≤ u * y := mul_nonneg hu0 hy0.le
    have huy1 : u * y < 1 := by nlinarith
    set X := b * y / (1 - u * y) with hX
    have hX0 : 0 ≤ X := div_nonneg (mul_nonneg hb hy0.le) (by linarith)
    have hL : HasSum (fun n => (ENNReal.ofReal y * A n).toReal * y ^ n) X := by
      have e : ∑' n, ENNReal.ofReal y ^ n * (ENNReal.ofReal y * A n) = ENNReal.ofReal X := by
        rw [← h2]; refine tsum_congr fun n => ?_; simp only [hA]; ring
      have := hasSum_toReal_pow (c := fun n => ENNReal.ofReal y * A n) hy0.le
        (by rw [e]; exact ENNReal.ofReal_ne_top)
      rwa [e, ENNReal.toReal_ofReal hX0] at this
    have hR : HasSum (fun n => c n * y ^ (n + 1)) X := by
      have := (hasSum_geometric_of_lt_one huy huy1).mul_left (b * y)
      convert this using 1
      · ext n; simp only [hcdef]; ring
      · rw [hX, div_eq_mul_inv]
    have hS := hL.sub hR
    rw [sub_self] at hS
    have hS' : HasSum (fun n => (a n - c n) * y ^ n) 0 := by
      have := hS.div_const y
      rw [zero_div] at this
      convert this using 1
      ext n
      simp only [hadef, ENNReal.toReal_mul, ENNReal.toReal_ofReal hy0.le]
      field_simp
      ring
    exact hS'.tsum_eq
  have := eq_zero_of_tsum_mul_pow_eq_zero hac key m
  show A m = _
  rw [← ENNReal.ofReal_toReal (hAtop m)]
  exact congrArg ENNReal.ofReal (sub_eq_zero.1 this)

/-- **Given the origin: `∑_k z^k P_T(K = k, M = m + 1) = b(z) u(z)^m`**, for `λ, ψ > 0`,
`z ∈ [0, 1)`, `T ≥ 0`. -/
theorem tsum_fossil_countExt (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    {T : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    ∑' k, ENNReal.ofReal z ^ k * bdsrLaw hp T (Planar.countExt (k + (m + 1)) (m + 1))
      = ENNReal.ofReal (fossilB lam mu psi rho r z T * fossilU lam mu psi rho r z T ^ m) := by
  rw [← fossilExtQ_eq_tsum, fossilExtQ_succ_eq hp hl hpsi hz0 hz1 hT]

/-! ### Given the root age -/

/-- `∑_k z^k F(k, j + 1) = b u^j`. -/
theorem tsum_fbdRootTaxaF_succ (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) {R : ℝ} (hR : 0 ≤ R) (j : ℕ) :
    ∑' k, ENNReal.ofReal z ^ k * fbdRootTaxaF hp R k (j + 1)
      = ENNReal.ofReal (fossilB lam mu psi rho r z R * fossilU lam mu psi rho r z R ^ j) := by
  rw [← tsum_fossil_countExt hp hl hpsi hz0 hz1 hR j]
  exact tsum_congr fun k => by rw [fbdRootTaxaF_eq hp R (by omega)]

theorem Planar.countExt_zero_zero : Planar.countExt 0 0 = Planar.noSample := by
  ext a
  have := Planar.extantCount_le_count a
  simp only [Planar.countExt, Planar.noSample, mem_inter_iff, mem_ofPred_eq, mem_preimage,
    mem_singleton_iff]
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, by omega⟩

/-- `E_R[z^K; M = 0] = a(z)` and `P_R(no sample) = p₀(R)`, with `p₀(R) ≤ a(z)`. -/
theorem fossilExtQ_zero_eq (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    {R : ℝ} (hR : 0 ≤ R) :
    fossilExtQ hp z 0 R = ENNReal.ofReal (fossilA lam mu psi rho r z R) := by
  have e0 := bdsrFossPgfE_eq_tsum hp z 0 R
  rw [tsum_eq_single 0 fun m hm => by simp [hm], pow_zero, one_mul] at e0
  rw [← e0, ← ofReal_bdsrFossPgf hp hz1.le zero_le_one,
    bdsrFossPgf_eq_fossilPgf hp hl hpsi hz0 hz1 le_rfl zero_le_one hR, fossilPgf, sub_zero,
    mul_one]
  rfl

theorem bdsrLaw_noSample_eq (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 ≤ R) :
    bdsrLaw hp R Planar.noSample = ENNReal.ofReal (bdsP0 lam mu psi rho R) := by
  rw [← bdsrExt_eq_bdsP0 hp hl hpsi hR, bdsrExt, bdsrExtE,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- `∑_k z^k F(k, 0) + p₀(R) = a(z)`. -/
theorem tsum_fbdRootTaxaF_zero_add (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) {R : ℝ} (hR : 0 ≤ R) :
    ∑' k, ENNReal.ofReal z ^ k * fbdRootTaxaF hp R k 0
        + ENNReal.ofReal (bdsP0 lam mu psi rho R)
      = ENNReal.ofReal (fossilA lam mu psi rho r z R) := by
  have h0 : fbdRootTaxaF hp R 0 0 = 0 := by
    rw [fbdRootTaxaF]
    convert measure_empty (μ := bdsrLaw hp R)
    ext a
    simp only [Planar.countExt, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_empty_iff_false,
      iff_false, not_and]
    intro h1 h2; exact absurd h2 h1
  have hs : ∀ k, fbdRootTaxaF hp R (k + 1) 0 = bdsrLaw hp R (Planar.countExt (k + 1) 0) :=
    fun k => fbdRootTaxaF_eq hp R (by omega)
  have eL : ∑' k, ENNReal.ofReal z ^ k * fbdRootTaxaF hp R k 0
      = ∑' k, ENNReal.ofReal z ^ (k + 1) * bdsrLaw hp R (Planar.countExt (k + 1) 0) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable, h0, mul_zero, zero_add]
    exact tsum_congr fun k => by rw [hs]
  have eR : ∑' k, ENNReal.ofReal z ^ k * bdsrLaw hp R (Planar.countExt (k + 0) 0)
      = bdsrLaw hp R (Planar.countExt 0 0)
        + ∑' k, ENNReal.ofReal z ^ (k + 1) * bdsrLaw hp R (Planar.countExt (k + 1) 0) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable, pow_zero, one_mul]
  rw [← fossilExtQ_zero_eq hp hl hpsi hz0 hz1 hR, fossilExtQ_eq_tsum, eR, eL,
    ← bdsrLaw_noSample_eq hp hl hpsi hR, ← Planar.countExt_zero_zero, add_comm]

include hp in
theorem fossilA_sub_nonneg (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    {R : ℝ} (hR : 0 ≤ R) : 0 ≤ fossilA lam mu psi rho r z R - bdsP0 lam mu psi rho R := by
  have h := tsum_fbdRootTaxaF_zero_add hp hl hpsi hz0 hz1 hR
  have hle : ENNReal.ofReal (bdsP0 lam mu psi rho R)
      ≤ ENNReal.ofReal (fossilA lam mu psi rho r z R) := by
    rw [← h]; exact le_add_self
  have ha : 0 ≤ fossilA lam mu psi rho r z R := by
    have := bdsrFossPgf_nonneg hp z 0 R
    rwa [bdsrFossPgf_eq_fossilPgf hp hl hpsi hz0 hz1 le_rfl zero_le_one hR, fossilPgf, sub_zero,
      mul_one] at this
  rw [ENNReal.ofReal_le_ofReal_iff ha] at hle
  linarith

/-- **`∑_k z^k F(k, 0) = a(z) - p₀(R)`**: a sample, none extant. -/
theorem tsum_fbdRootTaxaF_zero (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) {R : ℝ} (hR : 0 ≤ R) :
    ∑' k, ENNReal.ofReal z ^ k * fbdRootTaxaF hp R k 0
      = ENNReal.ofReal (fossilA lam mu psi rho r z R - bdsP0 lam mu psi rho R) := by
  have hnn : 0 ≤ bdsP0 lam mu psi rho R := by
    rw [← bdsrExt_eq_bdsP0 hp hl hpsi hR]; exact ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ hnn]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (tsum_fbdRootTaxaF_zero_add hp hl hpsi hz0 hz1 hR)

omit hp in
/-- The Cauchy product in `ℝ≥0∞`. -/
theorem ENNReal.tsum_mul_tsum_eq_tsum_sum_antidiagonal' (f g : ℕ → ℝ≥0∞) :
    (∑' n, f n) * (∑' n, g n) = ∑' n, ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← tsum_prod (f := fun a b => f a * g b),
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).tsum_eq, tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (Finset.antidiagonal n) fun kl => f kl.1 * g kl.2

/-- The generating function of the convolution is the convolution of the generating functions. -/
theorem tsum_fbdRootTaxaNorm_eq (R z : ℝ) (m : ℕ) :
    ∑' k, ENNReal.ofReal z ^ k * fbdRootTaxaNorm hp R k m
      = ∑ q ∈ Finset.antidiagonal m,
          (∑' k, ENNReal.ofReal z ^ k * fbdRootTaxaF hp R k q.1) *
            (∑' k, ENNReal.ofReal z ^ k * fbdRootTaxaF hp R k q.2) := by
  have e : ∀ k, ENNReal.ofReal z ^ k * fbdRootTaxaNorm hp R k m
      = ∑ q ∈ Finset.antidiagonal m, ∑ p ∈ Finset.antidiagonal k,
          (ENNReal.ofReal z ^ p.1 * fbdRootTaxaF hp R p.1 q.1) *
            (ENNReal.ofReal z ^ p.2 * fbdRootTaxaF hp R p.2 q.2) := by
    intro k
    calc ENNReal.ofReal z ^ k * fbdRootTaxaNorm hp R k m
        = ∑ p ∈ Finset.antidiagonal k, ∑ q ∈ Finset.antidiagonal m,
            ENNReal.ofReal z ^ k * (fbdRootTaxaF hp R p.1 q.1 * fbdRootTaxaF hp R p.2 q.2) := by
          rw [fbdRootTaxaNorm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      _ = ∑ q ∈ Finset.antidiagonal m, ∑ p ∈ Finset.antidiagonal k,
            ENNReal.ofReal z ^ k * (fbdRootTaxaF hp R p.1 q.1 * fbdRootTaxaF hp R p.2 q.2) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p hpk => ?_
          have hk : k = p.1 + p.2 := (Finset.mem_antidiagonal.1 hpk).symm
          rw [hk, pow_add]
          ring
  rw [tsum_congr e, Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact (ENNReal.tsum_mul_tsum_eq_tsum_sum_antidiagonal'
    (fun k => ENNReal.ofReal z ^ k * fbdRootTaxaF hp R k q.1)
    (fun k => ENNReal.ofReal z ^ k * fbdRootTaxaF hp R k q.2)).symm

/-- `f(0) = a₀`, `f(j + 1) = b u^j`. -/
noncomputable def rootConv (a₀ b u : ℝ) : ℕ → ℝ
  | 0 => a₀
  | j + 1 => b * u ^ j

theorem rootConv_nonneg {a₀ b u : ℝ} (ha : 0 ≤ a₀) (hb : 0 ≤ b) (hu : 0 ≤ u) (j : ℕ) :
    0 ≤ rootConv a₀ b u j := by
  cases j with
  | zero => exact ha
  | succ j => simp only [rootConv]; positivity

/-- **`∑_{i + j = n + 1} f(i) f(j) = 2 a₀ b u^n + n b² u^{n-1}`.** -/
theorem sum_rootConv (a₀ b u : ℝ) (n : ℕ) :
    ∑ q ∈ Finset.antidiagonal (n + 1), rootConv a₀ b u q.1 * rootConv a₀ b u q.2
      = 2 * a₀ * (b * u ^ n) + n * b ^ 2 * u ^ (n - 1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => rootConv a₀ b u i *
    rootConv a₀ b u j), Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ i ∈ Finset.range n, rootConv a₀ b u (i + 1) * rootConv a₀ b u (n + 1 - (i + 1))
      = n * b ^ 2 * u ^ (n - 1) := by
    rw [Finset.sum_congr rfl fun i hi => (show rootConv a₀ b u (i + 1) *
        rootConv a₀ b u (n + 1 - (i + 1)) = b ^ 2 * u ^ (n - 1) by
      have hi' := Finset.mem_range.1 hi
      rw [show n + 1 - (i + 1) = (n - i - 1) + 1 by omega]
      simp only [rootConv]
      rw [show n - 1 = i + (n - i - 1) by omega, pow_add]
      ring)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hmid, Nat.sub_zero, Nat.sub_self]
  simp only [rootConv]
  ring

/-- **`∑_k z^k Z_{k,n+1}(R) = 2 (a - p₀(R)) b u^n + n b² u^{n-1}`**, at `a, b, u` of `(z, R)`, for
`λ, ψ > 0`, `z ∈ [0, 1)`, `R ≥ 0`. -/
theorem tsum_fbdRootTaxaNorm_succ (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    ∑' k, ENNReal.ofReal z ^ k * fbdRootTaxaNorm hp R k (n + 1)
      = ENNReal.ofReal (2 * (fossilA lam mu psi rho r z R - bdsP0 lam mu psi rho R) *
          (fossilB lam mu psi rho r z R * fossilU lam mu psi rho r z R ^ n)
          + n * fossilB lam mu psi rho r z R ^ 2 * fossilU lam mu psi rho r z R ^ (n - 1)) := by
  set a₀ := fossilA lam mu psi rho r z R - bdsP0 lam mu psi rho R
  set b := fossilB lam mu psi rho r z R
  set u := fossilU lam mu psi rho r z R
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  have ha : 0 ≤ a₀ := fossilA_sub_nonneg hp hl hpsi hz0 hz1 hR
  have hb : 0 ≤ b := pgfB_nonneg hp.rho_nonneg R
  have hu : 0 ≤ u := pgfU_nonneg hl hpsi' hp.rho_nonneg hR
  have hG : ∀ j, ∑' k, ENNReal.ofReal z ^ k * fbdRootTaxaF hp R k j
      = ENNReal.ofReal (rootConv a₀ b u j) := fun j => by
    cases j with
    | zero => exact tsum_fbdRootTaxaF_zero hp hl hpsi hz0 hz1 hR
    | succ j => exact tsum_fbdRootTaxaF_succ hp hl hpsi hz0 hz1 hR j
  rw [tsum_fbdRootTaxaNorm_eq, ← sum_rootConv, ENNReal.ofReal_sum_of_nonneg fun q _ =>
    mul_nonneg (rootConv_nonneg ha hb hu _) (rootConv_nonneg ha hb hu _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hG, hG, ENNReal.ofReal_mul (rootConv_nonneg ha hb hu _)]

/-- **Given the root age, one extant sample: `∑_k z^k Z_{k,1}(R) = 2 (a(z) - p₀(R)) b(z)`**, for
`λ, ψ > 0`, `z ∈ [0, 1)`, `R ≥ 0`. -/
theorem tsum_fbdRootTaxaNorm_one (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) {R : ℝ} (hR : 0 ≤ R) :
    ∑' k, ENNReal.ofReal z ^ k * fbdRootTaxaNorm hp R k 1
      = ENNReal.ofReal (2 * (fossilA lam mu psi rho r z R - bdsP0 lam mu psi rho R) *
          fossilB lam mu psi rho r z R) := by
  rw [tsum_fbdRootTaxaNorm_succ hp hl hpsi hz0 hz1 hR 0]
  congr 1
  simp

/-- **Given the root age, `m + 2` extant samples:
`∑_k z^k Z_{k,m+2}(R) = b u^m (2 (a - p₀(R)) u + (m + 1) b)`**, at `a, b, u` of `(z, R)`, for
`λ, ψ > 0`, `z ∈ [0, 1)`, `R ≥ 0`. -/
@[cites gavryushkina2014
  "the law conditioned on the taxa given the origin `T` (mass `P_T(K = k, M = m)/C(n, m)`) or \
  the root age `R` (the two-sided convolution), with closed forms `∑_k z^k P_T(K = k, M = m) = b \
  u^(m-1)` and `∑_k z^k Z_{k,m}(R) = b u^(m-2)(2(a - p₀(R))u + (m - 1)b)`"
  "Sources: Gavryushkina, Welch, Stadler and Drummond 2014, eq. (3), for the root-age density. \
  derived here: the generating function is fractional linear in the extant variable"
  with PhyloLean.fbdOriginTaxaLaw PhyloLean.fbdRootTaxaLaw PhyloLean.isProbabilityMeasure_fbdOriginTaxaLaw PhyloLean.isProbabilityMeasure_fbdRootTaxaLaw' PhyloLean.bdsP0_sub_eq_pgf PhyloLean.tsum_fossil_countExt]
theorem tsum_fbdRootTaxaNorm (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) {R : ℝ} (hR : 0 ≤ R) (m : ℕ) :
    ∑' k, ENNReal.ofReal z ^ k * fbdRootTaxaNorm hp R k (m + 2)
      = ENNReal.ofReal (fossilB lam mu psi rho r z R * fossilU lam mu psi rho r z R ^ m *
          (2 * (fossilA lam mu psi rho r z R - bdsP0 lam mu psi rho R) *
              fossilU lam mu psi rho r z R + (m + 1) * fossilB lam mu psi rho r z R)) := by
  rw [tsum_fbdRootTaxaNorm_succ hp hl hpsi hz0 hz1 hR (m + 1)]
  congr 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

end PhyloLean
