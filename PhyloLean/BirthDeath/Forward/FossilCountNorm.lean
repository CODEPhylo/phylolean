import PhyloLean.Cites
import PhyloLean.BirthDeath.Forward.FossilCountPgf
import PhyloLean.BirthDeath.Forward.FBDGivenTaxa
import PhyloLean.BirthDeath.Forward.OriginIntegral

/-!
# The normaliser of the fossilized birth-death law conditioned on the taxa

The fossilized birth-death law conditioned on the taxa (`FBDGivenTaxa`, #40) has mass
`Z_{k,m}/C(k + m, m)`, with `k` fossils, `m` extant samples, and

  `Z_{k,m} = ∫₀^∞ P_T(K = k, M = m) dT`

(`fbdFossNorm`, `fbdGivenTaxaPiece_univ_eq`). This file gives `Z_{k,m}` in closed form through its
generating function.

**The generating function, integrated.** By `bdsrFossPgf_eq_fossilPgf`,
`E_T[z^K y^M] = p₀(T; λ, μ', ψ', ρ (1 - y))`, `μ' = μ + r ψ z`, `ψ' = ψ (1 - z)`; at `y = 0` it is
`E_T[z^K; M = 0]`. The difference `E_T[z^K y^M; M ≥ 1]` is `p₀(ρ (1 - y)) - p₀(ρ)` at the same
`λ, μ', ψ'`, whose integral over the origin is `log ((1 + c₂(ρ)) / (1 + c₂(ρ (1 - y)))) / λ`
(`integral_bdsP0_sub`). With `D(z) = c₁ (1 + c₂(ρ)) = c₁ - (λ - μ' - ψ' - 2 λ ρ)`,
`c₁ (1 + c₂(ρ (1 - y))) = D - 2 λ ρ y`, so, by Tonelli,

  **`∑_{m ≥ 1} ∑_k Z_{k,m} z^k y^m = log (D(z) / (D(z) - 2 λ ρ y)) / λ`**
  (`tsum_tsum_fbdFossNorm`).

**The coefficients.** `log (D / (D - 2 λ ρ y)) = -log (1 - β y) = ∑_{m ≥ 1} (β y)^m / m`, with
`β(z) = 2 λ ρ / D(z) ∈ [0, 1)`, and `∑_k Z_{k,m} z^k ≤ Zₘ ≤ 1/λ` (`fbdExtNorm_eq`), so by
one-sided uniqueness of power-series coefficients (`eq_zero_of_tsum_mul_pow_eq_zero`)

  **`∑_k Z_{k,m} z^k = β(z)^m / (λ m)`** for `m ≥ 1` and `z ∈ [0, 1)` (`tsum_fbdFossNorm`),

which determines every `Z_{k,m}`. (As `z → 1`, `ψ' → 0` and `β → u(∞)`, consistent with
`Zₘ = u(∞)^m/(λ m)` (`fbdExtNorm_eq`); that limit is not formalised here.)

| Object | Meaning |
|---|---|
| `fossilExtQ hp z m T` | `E_T[z^K; M = m]` |
| `fbdFossNorm hp k m` | **`Z_{k,m} = ∫₀^∞ P_T(K = k, M = m) dT`** |
| `fossilD lam mu psi rho r z` | `D(z) = c₁(z) - (λ - μ' - ψ' - 2 λ ρ)` |
| `fossilBeta lam mu psi rho r z` | `β(z) = 2 λ ρ / D(z)` |

| Theorem | Statement |
|---|---|
| `lintegral_mul_comp_nat` | `∫ g(f) h = ∑ₙ g(n) ∫_{f = n} h` for `f` with values in `ℕ` |
| `bdsrFossPgfE_eq_tsum`, `fossilExtQ_eq_tsum` | `E[z^K y^M] = ∑ₘ yᵐ E[z^K; M = m]`, `E[z^K; M = m] = ∑ₖ zᵏ P(K = k, M = m)` |
| `lintegral_fossilExtQ` | `∫₀^∞ E_T[z^K; M = m] dT = ∑ₖ zᵏ Z_{k,m}` |
| `tsum_tsum_fbdFossNorm` | **`∑_{m ≥ 1} ∑_k Z_{k,m} z^k y^m = log (D / (D - 2 λ ρ y)) / λ`** |
| `fossilBeta_nonneg`, `fossilBeta_lt_one` | `0 ≤ β(z) < 1` |
| `tsum_fbdFossNorm` | **`∑_k Z_{k,m} z^k = β(z)^m / (λ m)`** |
| `fbdGivenTaxaPiece_univ_eq` | the mass of the law conditioned on the taxa, times `C(n, m)`, is `Z_{n - m, m}` |
-/

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-- **Integrals split over the values of a count**: `∫ g(f) h = ∑ₙ g(n) ∫_{f = n} h`. -/
theorem lintegral_mul_comp_nat {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℕ}
    (hf : Measurable f) (g : ℕ → ℝ≥0∞) {h : X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, g (f x) * h x ∂μ = ∑' n, g n * ∫⁻ x in f ⁻¹' {n}, h x ∂μ := by
  have hU : (⋃ n, f ⁻¹' {n}) = univ := by ext x; simp
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion (fun n => hf (measurableSet_singleton n))
    (fun i j hij => Set.disjoint_left.2 fun x hi hj => by
      simp only [mem_preimage, mem_singleton_iff] at hi hj
      exact hij (hi.symm.trans hj))]
  refine tsum_congr fun n => ?_
  rw [← lintegral_const_mul _ hh]
  refine setLIntegral_congr_fun (hf (measurableSet_singleton n)) fun x hx => ?_
  simp only [mem_preimage, mem_singleton_iff] at hx
  rw [hx]

theorem Planar.countExt_eq (k m : ℕ) :
    Planar.countExt (k + m) m = Planar.fossilCount ⁻¹' {k} ∩ Planar.extantCount ⁻¹' {m} := by
  ext a
  have := Planar.fossilCount_add_extantCount a
  simp only [Planar.countExt, mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simp only [mem_ofPred_eq] at h1; omega, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simp only [mem_ofPred_eq]; omega, h2⟩

/-! ### Splitting the generating function -/

variable {lam mu psi rho r : ℝ} (hp : BdsrParams lam mu psi rho r)

/-- `E_T[z^K; M = m]`. -/
noncomputable def fossilExtQ (z : ℝ) (m : ℕ) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ a in Planar.extantCount ⁻¹' {m}, ENNReal.ofReal z ^ Planar.fossilCount a ∂bdsrLaw hp T

theorem measurable_fossilExtQ (z : ℝ) (m : ℕ) : Measurable (fossilExtQ hp z m) :=
  Measurable.setLIntegral_kernel (κ := bdsrLaw hp)
    ((measurable_from_nat (f := fun n : ℕ => ENNReal.ofReal z ^ n)).comp
      Planar.measurable_fossilCount)
    (Planar.measurable_extantCount (measurableSet_singleton m))

/-- `E[z^K y^M] = ∑ₘ yᵐ E[z^K; M = m]`. -/
theorem bdsrFossPgfE_eq_tsum (z y T : ℝ) :
    bdsrFossPgfE hp z y T = ∑' m, ENNReal.ofReal y ^ m * fossilExtQ hp z m T := by
  unfold bdsrFossPgfE fossilExtQ
  simp_rw [mul_comm (ENNReal.ofReal z ^ _)]
  exact lintegral_mul_comp_nat _ Planar.measurable_extantCount (fun n => ENNReal.ofReal y ^ n)
    ((measurable_from_nat (f := fun n : ℕ => ENNReal.ofReal z ^ n)).comp
      Planar.measurable_fossilCount)

/-- `E[z^K; M = m] = ∑ₖ zᵏ P(K = k, M = m)`. -/
theorem fossilExtQ_eq_tsum (z : ℝ) (m : ℕ) (T : ℝ) :
    fossilExtQ hp z m T
      = ∑' k, ENNReal.ofReal z ^ k * bdsrLaw hp T (Planar.countExt (k + m) m) := by
  unfold fossilExtQ
  rw [lintegral_comp_nat _ Planar.measurable_fossilCount (fun n => ENNReal.ofReal z ^ n)]
  refine tsum_congr fun k => ?_
  rw [Measure.restrict_apply (Planar.measurable_fossilCount (measurableSet_singleton k)),
    Planar.countExt_eq]

/-- **`Z_{k,m} = ∫₀^∞ P_T(K = k, M = m) dT`**, `k` fossils and `m` extant samples, the origin
integrated out under the uniform prior. -/
noncomputable def fbdFossNorm (k m : ℕ) : ℝ≥0∞ :=
  ∫⁻ T in Ioi 0, bdsrLaw hp T (Planar.countExt (k + m) m)

/-- `∫₀^∞ E_T[z^K; M = m] dT = ∑ₖ zᵏ Z_{k,m}`. -/
theorem lintegral_fossilExtQ (z : ℝ) (m : ℕ) :
    ∫⁻ T in Ioi 0, fossilExtQ hp z m T = ∑' k, ENNReal.ofReal z ^ k * fbdFossNorm hp k m := by
  simp_rw [fossilExtQ_eq_tsum hp z m]
  rw [lintegral_tsum fun k => (((bdsrLaw hp).measurable_coe
    (Planar.measurableSet_countExt _ _)).const_mul _).aemeasurable]
  refine tsum_congr fun k => ?_
  rw [lintegral_const_mul _ ((bdsrLaw hp).measurable_coe (Planar.measurableSet_countExt _ _))]
  rfl

theorem lintegral_fossilExtQ_le {z : ℝ} (hz1 : z ≤ 1) (m : ℕ) :
    ∫⁻ T in Ioi 0, fossilExtQ hp z m T ≤ fbdExtNorm hp m := by
  unfold fbdExtNorm
  refine setLIntegral_mono' measurableSet_Ioi fun T _ => ?_
  unfold fossilExtQ
  calc ∫⁻ a in Planar.extantCount ⁻¹' {m}, ENNReal.ofReal z ^ Planar.fossilCount a ∂bdsrLaw hp T
      ≤ ∫⁻ _ in Planar.extantCount ⁻¹' {m}, 1 ∂bdsrLaw hp T :=
        lintegral_mono fun a => pow_le_one₀ bot_le (ENNReal.ofReal_le_one.2 hz1)
    _ = _ := by rw [setLIntegral_const, one_mul]

omit hp in
theorem extUInf_le_one {lam mu' rho : ℝ} (hl : 0 < lam) (hr : 0 < rho) :
    extUInf lam mu' rho ≤ 1 := by
  unfold extUInf; split_ifs with hm
  · exact le_rfl
  · push Not at hm
    rw [div_le_one (by nlinarith [mul_pos hl hr])]
    linarith

theorem fbdExtNorm_le (hl : 0 < lam) (hr : 0 < rho) (m : ℕ) :
    fbdExtNorm hp (m + 1) ≤ ENNReal.ofReal (1 / lam) := by
  rw [fbdExtNorm_eq hp hl hr]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 := (extUInf_pos (mu' := mu + r * psi) hl hr).le
  have h1 := extUInf_le_one (mu' := mu + r * psi) hl hr
  have hp1 : extUInf lam (mu + r * psi) rho ^ (m + 1) ≤ 1 := pow_le_one₀ h0 h1
  rw [div_le_div_iff₀ (by positivity) hl]
  have : lam ≤ lam * (m + 1) := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  nlinarith

/-! ### `D` and `β` -/

/-- `D(z) = c₁(z) - (λ - μ' - ψ' - 2 λ ρ)`, `μ' = μ + r ψ z`, `ψ' = ψ (1 - z)`: `c₁ (1 + c₂)`. -/
noncomputable def fossilD (lam mu psi rho r z : ℝ) : ℝ :=
  bdsC1 lam (mu + r * psi * z) (psi * (1 - z))
    - (lam - (mu + r * psi * z) - psi * (1 - z) - 2 * lam * rho)

/-- `β(z) = 2 λ ρ / D(z)`. -/
noncomputable def fossilBeta (lam mu psi rho r z : ℝ) : ℝ := 2 * lam * rho / fossilD lam mu psi rho r z

omit hp in
/-- `D(z) > 2 λ ρ`: `c₁ > |λ - μ' - ψ'|` when `λ ψ' > 0`. -/
theorem fossilD_gt (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz1 : z < 1) :
    2 * lam * rho < fossilD lam mu psi rho r z := by
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  have habs : |lam - (mu + r * psi * z) - psi * (1 - z)| < bdsC1 lam (mu + r * psi * z) (psi * (1 - z)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hl hpsi'])
  have := le_abs_self (lam - (mu + r * psi * z) - psi * (1 - z))
  unfold fossilD
  linarith

omit hp in
theorem fossilD_pos (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) {z : ℝ} (hz1 : z < 1) :
    0 < fossilD lam mu psi rho r z :=
  lt_of_le_of_lt (by positivity) (fossilD_gt (rho := rho) (mu := mu) (r := r) hl hpsi hz1)

omit hp in
theorem fossilBeta_nonneg (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) {z : ℝ} (hz1 : z < 1) :
    0 ≤ fossilBeta lam mu psi rho r z :=
  div_nonneg (by positivity) (fossilD_pos hl hpsi hrho hz1).le

omit hp in
theorem fossilBeta_lt_one (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) {z : ℝ} (hz1 : z < 1) :
    fossilBeta lam mu psi rho r z < 1 :=
  (div_lt_one (fossilD_pos hl hpsi hrho hz1)).2 (fossilD_gt hl hpsi hz1)

omit hp in
/-- `c₁ (1 + c₂(ρ')) = D - 2 λ (ρ - ρ')`. -/
theorem bdsC1_mul_one_add_bdsC2 (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz1 : z < 1)
    (rho' : ℝ) :
    bdsC1 lam (mu + r * psi * z) (psi * (1 - z))
        * (1 + bdsC2 lam (mu + r * psi * z) (psi * (1 - z)) rho')
      = fossilD lam mu psi rho r z - 2 * lam * (rho - rho') := by
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  have hc := (bdsC1_pos (mu := mu + r * psi * z) hl hpsi').ne'
  unfold bdsC2 fossilD
  field_simp
  ring

/-! ### The generating function, integrated over the origin -/

/-- `∑_{m ≥ 1} yᵐ E_T[z^K; M = m] = p₀(T; ρ (1 - y)) - p₀(T; ρ)` at `λ, μ', ψ'`. -/
theorem tsum_fossilExtQ_succ (hl : 0 < lam) (hpsi : 0 < psi) {z y : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    ∑' m, ENNReal.ofReal y ^ (m + 1) * fossilExtQ hp z (m + 1) T
      = ENNReal.ofReal (bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) (rho * (1 - y)) T
          - bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) rho T) := by
  have e1 := bdsrFossPgfE_eq_tsum hp z y T
  rw [tsum_eq_zero_add' CompleteLattice.summable, pow_zero, one_mul] at e1
  have e0 := bdsrFossPgfE_eq_tsum hp z 0 T
  rw [tsum_eq_single 0 fun m hm => by simp [hm], pow_zero, one_mul] at e0
  rw [← e0, ← ofReal_bdsrFossPgf hp hz1.le hy1, ← ofReal_bdsrFossPgf hp hz1.le zero_le_one] at e1
  have h1 := bdsrFossPgf_eq_fossilPgf hp hl hpsi hz0 hz1 hy0 hy1 hT
  have h0 : bdsrFossPgf hp z 0 T = bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) rho T := by
    rw [bdsrFossPgf_eq_fossilPgf hp hl hpsi hz0 hz1 le_rfl zero_le_one hT, fossilPgf, sub_zero,
      mul_one]
  have hnn := bdsrFossPgf_nonneg hp z 0 T
  rw [h1, h0] at e1
  rw [h0] at hnn
  unfold fossilPgf at e1
  rw [ENNReal.ofReal_sub _ hnn, e1, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

/-- **The two-variable generating function of `Z_{k,m}`, `m ≥ 1`**:
`∑_{m ≥ 1} ∑_k Z_{k,m} z^k y^m = log (D(z) / (D(z) - 2 λ ρ y)) / λ`, for `λ, ψ > 0`,
`z, y ∈ [0, 1)`. -/
theorem tsum_tsum_fbdFossNorm (hl : 0 < lam) (hpsi : 0 < psi) {z y : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∑' m, ENNReal.ofReal y ^ (m + 1) * ∑' k, ENNReal.ofReal z ^ k * fbdFossNorm hp k (m + 1)
      = ENNReal.ofReal (log (fossilD lam mu psi rho r z
          / (fossilD lam mu psi rho r z - 2 * lam * rho * y)) / lam) := by
  have hrho := hp.rho_nonneg
  have hpsi' : 0 < psi * (1 - z) := mul_pos hpsi (by linarith)
  have hc1 := bdsC1_pos (mu := mu + r * psi * z) hl hpsi'
  have hc0 := bdsC2_gt (mu := mu + r * psi * z) hl hpsi' hrho
  have hc1' := bdsC2_gt (mu := mu + r * psi * z) hl hpsi' (mul_nonneg hrho (sub_nonneg.2 hy1.le))
  have hnn : ∀ T, 0 < T → 0 ≤ bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) (rho * (1 - y)) T
      - bdsP0 lam (mu + r * psi * z) (psi * (1 - z)) rho T := by
    intro T hT
    have h1 := bdsrFossPgf_eq_fossilPgf hp hl hpsi hz0 hz1 hy0 hy1.le hT.le
    have h0 := bdsrFossPgf_eq_fossilPgf hp hl hpsi hz0 hz1 le_rfl zero_le_one hT.le
    unfold fossilPgf at h1 h0
    rw [sub_zero, mul_one] at h0
    rw [← h1, ← h0, sub_nonneg]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (bdsrFossPgfE_le_one hp hz1.le hy1.le T)) (lintegral_mono fun a => ?_)
    gcongr
  obtain ⟨hint, heq⟩ := integral_bdsP0_sub hl hc1 hc0 hc1' hnn
  simp_rw [← lintegral_fossilExtQ]
  simp_rw [← lintegral_const_mul _ (measurable_fossilExtQ hp z _)]
  rw [← lintegral_tsum fun m => ((measurable_fossilExtQ hp z _).const_mul _).aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi fun T hT =>
      tsum_fossilExtQ_succ hp hl hpsi hz0 hz1 hy0 hy1.le (le_of_lt hT),
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn)), heq]
  have hD := fossilD_pos (mu := mu) (r := r) hl hpsi hrho hz1
  have e0 := bdsC1_mul_one_add_bdsC2 (mu := mu) (rho := rho) (r := r) hl hpsi hz1 rho
  have e1 := bdsC1_mul_one_add_bdsC2 (mu := mu) (rho := rho) (r := r) hl hpsi hz1 (rho * (1 - y))
  congr 2
  congr 1
  rw [← mul_div_mul_left _ _ hc1.ne', e0, e1]
  congr 1 <;> ring

/-! ### The coefficients -/

/-- **`∑_k Z_{k,m} z^k = β(z)^m / (λ m)`** for `m ≥ 1`, `z ∈ [0, 1)`, `λ, ψ, ρ > 0`: the generating
function in the number of fossils of the normaliser of the fossilized birth-death law conditioned
on the taxa, `β(z) = 2 λ ρ / (c₁(z) - (λ - μ - r ψ z - ψ (1 - z) - 2 λ ρ))`. -/
theorem tsum_fbdFossNorm (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (m : ℕ) :
    ∑' k, ENNReal.ofReal z ^ k * fbdFossNorm hp k (m + 1)
      = ENNReal.ofReal (fossilBeta lam mu psi rho r z ^ (m + 1) / (lam * (m + 1))) := by
  set β := fossilBeta lam mu psi rho r z
  have hβ0 : 0 ≤ β := fossilBeta_nonneg hl hpsi hrho.le hz1
  have hβ1 : β < 1 := fossilBeta_lt_one hl hpsi hrho.le hz1
  have hD := fossilD_pos (mu := mu) (r := r) hl hpsi hrho.le hz1
  set A : ℕ → ℝ≥0∞ := fun m => ∑' k, ENNReal.ofReal z ^ k * fbdFossNorm hp k (m + 1) with hA
  have hAle : ∀ m, A m ≤ ENNReal.ofReal (1 / lam) := fun m => by
    simp only [hA]
    rw [← lintegral_fossilExtQ]
    exact (lintegral_fossilExtQ_le hp hz1.le _).trans (fbdExtNorm_le hp hl hrho m)
  have hAtop : ∀ m, A m ≠ ⊤ := fun m => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hAle m)
  set a : ℕ → ℝ := fun m => (A m).toReal
  set b : ℕ → ℝ := fun m => β ^ (m + 1) / (lam * (m + 1))
  have ha : ∀ m, |a m| ≤ 1 / lam := fun m => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hAle m)
  have hb : ∀ m, |b m| ≤ 1 / lam := fun m => by
    have hp1 : β ^ (m + 1) ≤ 1 := pow_le_one₀ hβ0 hβ1.le
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hl]
    have : lam ≤ lam * (m + 1) := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    nlinarith [pow_nonneg hβ0 (m + 1)]
  have hc : ∀ m, |a m - b m| ≤ 1 / lam + 1 / lam := fun m =>
    (abs_sub _ _).trans (add_le_add (ha m) (hb m))
  have key : ∀ y, 0 < y → y < 1 / 2 → ∑' n, (a n - b n) * y ^ n = 0 := by
    intro y hy0 hy1
    have hy1' : y < 1 := by linarith
    have h2 := tsum_tsum_fbdFossNorm hp hl hpsi hz0 hz1 hy0.le hy1'
    set X := log (fossilD lam mu psi rho r z / (fossilD lam mu psi rho r z - 2 * lam * rho * y))
      / lam
    have hβy : |β * y| < 1 := by
      rw [abs_of_nonneg (by positivity)]
      calc β * y ≤ 1 * y := by gcongr
        _ < 1 := by linarith
    have hX : X = -log (1 - β * y) / lam := by
      simp only [X]
      congr 1
      rw [← Real.log_inv]
      congr 1
      simp only [β, fossilBeta]
      have : fossilD lam mu psi rho r z - 2 * lam * rho * y ≠ 0 := by
        have := fossilD_gt (rho := rho) (mu := mu) (r := r) hl hpsi hz1
        nlinarith [mul_pos hl hrho]
      field_simp
    have hX0 : 0 ≤ X := by
      rw [hX]
      have : log (1 - β * y) ≤ 0 :=
        Real.log_nonpos (by nlinarith [mul_nonneg hβ0 hy0.le]) (by nlinarith [mul_nonneg hβ0 hy0.le])
      exact div_nonneg (by linarith) hl.le
    -- the real series on the left
    have hL : HasSum (fun n => (ENNReal.ofReal y * A n).toReal * y ^ n) X := by
      have e : ∑' n, ENNReal.ofReal y ^ n * (ENNReal.ofReal y * A n) = ENNReal.ofReal X := by
        rw [← h2]
        refine tsum_congr fun n => ?_
        simp only [hA]
        ring
      have := hasSum_toReal_pow (c := fun n => ENNReal.ofReal y * A n) hy0.le
        (by rw [e]; exact ENNReal.ofReal_ne_top)
      rwa [e, ENNReal.toReal_ofReal hX0] at this
    have hR : HasSum (fun n => b n * y ^ (n + 1)) X := by
      rw [hX]
      have := (Real.hasSum_pow_div_log_of_abs_lt_one hβy).div_const lam
      convert this using 1
      ext n
      simp only [b]
      rw [mul_pow]
      field_simp
    have hS := hL.sub hR
    rw [sub_self] at hS
    have hS' : HasSum (fun n => (a n - b n) * y ^ n) 0 := by
      have := hS.div_const y
      rw [zero_div] at this
      convert this using 1
      ext n
      simp only [a, ENNReal.toReal_mul, ENNReal.toReal_ofReal hy0.le]
      field_simp
      ring
    exact hS'.tsum_eq
  have := eq_zero_of_tsum_mul_pow_eq_zero hc key m
  have ham : a m = b m := sub_eq_zero.1 this
  show A m = _
  rw [← ENNReal.ofReal_toReal (hAtop m)]
  exact congrArg ENNReal.ofReal ham

/-! ### The mass of the law conditioned on the taxa -/

section Labelled

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The mass of the fossilized birth-death law conditioned on the taxa, times `C(n, m)`, is
`Z_{n - m, m}`**, `n = card ι`, `m = card E ≥ 1`. -/
@[cites gavryushkina2014 gernhard2008
  "the fossilized birth–death law conditioned on the taxa, the fossil ages \
  random (CODEPhylo/phylospec#207): the extant labels fixed, the fossil \
  ages and which fossils are sampled ancestors random, the origin integrated out; exchangeable \
  in the labels, mass `Z_{k,m}/C(n, m)`, finite and positive, a probability measure with its \
  density"
  "Sources: Gavryushkina, Welch, Stadler and Drummond 2014, for the density; Gernhard 2008, for \
  the origin integrated out under the improper uniform prior. derived here: the conditioning on \
  the extant and fossil taxa is not in the papers cited"
  with PhyloLean.fbdGivenTaxaLaw PhyloLean.fbdTaxaMass_taxaSet_map PhyloLean.bdsrLaw_countExt_pos PhyloLean.isProbabilityMeasure_fbdGivenTaxaLaw' PhyloLean.lintegral_fbdGivenTaxaLaw_tail]
theorem fbdGivenTaxaPiece_univ_eq {E : Finset ι} (hE : E.Nonempty) :
    fbdGivenTaxaPiece hp E univ * ((Fintype.card ι).choose E.card : ℝ≥0∞)
      = fbdFossNorm hp (Fintype.card ι - E.card) E.card := by
  rw [fbdGivenTaxaPiece_univ hp hE, fbdFossNorm, Nat.sub_add_cancel (Finset.card_le_univ E)]
  rfl

end Labelled

end PhyloLean
