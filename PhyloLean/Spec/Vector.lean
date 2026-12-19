import PhyloLean.Spec.Discrete
import Mathlib.Probability.Distributions.Beta
import PhyloLean.Substitution.SiteRateLaw
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The vector distributions: `MultivariateNormal` and `Dirichlet`

PhyloSpec's `MultivariateNormal(mean, covariance)` on `ℝⁿ`, against Lebesgue measure, with the
density
`p(x | μ, Σ) = exp(-½ (x - μ)ᵀ Σ⁻¹ (x - μ)) / √((2π)ⁿ det Σ)`,
the covariance `Σ` positive definite (`CovMatrix n`). Mathlib defines the law
(`multivariateGaussian`) but no density; the normalisation here (`lintegral_mvnPDF`) substitutes
`x = μ + A z` with `A = √Σ` (`CFC.sqrt`, so `A A = Σ`, `Aᵀ = A`, `det A = √(det Σ)`,
`Matrix.PosSemidef.det_sqrt`): the Jacobian is `det A`, the quadratic form becomes `zᵀ z`
(`quadForm_sqrt`), and the density becomes the product of `n` standard normal densities.

A positive semidefinite covariance that is not definite has no density (the law lives on an affine
subspace); PhyloSpec allows any real matrix.

| Theorem | Statement |
|---|---|
| `quadForm_sqrt` | `(A z)ᵀ Σ⁻¹ (A z) = zᵀ z` for `A = √Σ` |
| `lintegral_mvnPDF` | the density integrates to `1` |
| `multivariateNormal_density` | the display theorem |
| `lintegral_beta_scaled` | `∫₀^c t^{p-1} (c - t)^{q-1} dt = c^{p+q-1} B(p, q)` |
| `lintegral_dirKernel` | the Dirichlet integral, by induction on the dimension |
| `dirichlet_density` | the display theorem |

`Dirichlet(concentration)` with `K = k + 1` entries is on the simplex (`Simplex (k + 1)`), against
Lebesgue measure on the first `k` coordinates, the last being `1 - ∑` of them (`simplexRef`). Mathlib
has no Dirichlet distribution; the normalisation is the Dirichlet integral `lintegral_dirKernel`,
`∫_{y > 0, ∑ y < c} ∏ y_i^{a_i - 1} (c - ∑ y)^{b - 1} dy = c^{∑ a + b - 1} ∏ Γ(a_i) Γ(b) / Γ(∑ a + b)`,
proved by splitting off one coordinate at a time (`measurePreserving_piFinSuccAbove`) and using
Mathlib's Beta integral.
-/

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

variable {n : ℕ} {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- **The integral of a product of functions of the coordinates is the product of the integrals**,
for any finite index (`lintegral_pi_prod` for `Fin m`, transported along `Fintype.equivFin`). -/
theorem lintegral_pi_prod_fintype {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (f : τ → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : τ => μ) = ∏ i, ∫⁻ y, f i y ∂μ := by
  set e := Fintype.equivFin τ
  have hmp := measurePreserving_piCongrLeft (fun _ : τ => μ) e.symm
  have hF : Measurable fun x : τ → X => ∏ i, f i (x i) :=
    Finset.measurable_prod (f := fun i (x : τ → X) => f i (x i)) _
      fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [← hmp.lintegral_comp hF]
  have h : ∀ y : Fin (Fintype.card τ) → X,
      ∏ i, f i ((MeasurableEquiv.piCongrLeft (fun _ : τ => X) e.symm) y i)
        = ∏ j, f (e.symm j) (y j) := fun y => by
    refine Fintype.prod_equiv e _ _ fun i => ?_
    have := MeasurableEquiv.piCongrLeft_apply_apply (e := e.symm) (β := fun _ : τ => X) y (e i)
    simp only [Equiv.symm_apply_apply] at this
    rw [this, Equiv.symm_apply_apply]
  simp_rw [h]
  rw [lintegral_pi_prod μ _ (fun j => f (e.symm j)) fun j => hf _]
  exact Fintype.prod_equiv e.symm _ _ fun j => rfl


/-- The quadratic form `yᵀ M y`. -/
noncomputable def quadForm (M : Matrix τ τ ℝ) (y : τ → ℝ) : ℝ :=
  ∑ i, ∑ j, y i * M i j * y j

theorem quadForm_eq (M : Matrix τ τ ℝ) (y : τ → ℝ) :
    quadForm M y = y ⬝ᵥ (M *ᵥ y) := by
  simp only [quadForm, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The square root `A` of a positive definite `S`: `A * A = S`, `Aᵀ = A`, `det A = √(det S)`. -/
theorem sqrt_facts {S : Matrix τ τ ℝ} (hS : S.PosDef) :
    CFC.sqrt S * CFC.sqrt S = S ∧ (CFC.sqrt S)ᵀ = CFC.sqrt S ∧
      (CFC.sqrt S).det = Real.sqrt S.det := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq]; exact CFC.sq_sqrt S hS.posSemidef.nonneg
  · have h := (CFC.sqrt_nonneg S).posSemidef.isHermitian
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  · rw [hS.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hS.posSemidef.det_nonneg]; simp

theorem quadForm_sqrt {S : Matrix τ τ ℝ} (hS : S.PosDef) (z : τ → ℝ) :
    quadForm S⁻¹ (CFC.sqrt S *ᵥ z) = ∑ i, z i ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := sqrt_facts hS
  set A := CFC.sqrt S
  have hA : A.det ≠ 0 := by rw [h3]; exact (Real.sqrt_pos.2 hS.det_pos).ne'
  have hI : A * S⁻¹ * A = 1 := by
    have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
    rw [← h1, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hu,
      Matrix.mul_one, mul_nonsing_inv _ hu]
  rw [quadForm_eq, mulVec_mulVec, ← vecMul_transpose A z, h2, ← dotProduct_mulVec, mulVec_mulVec,
    ← Matrix.mul_assoc, hI, one_mulVec]
  simp [dotProduct, sq]

theorem continuous_quadForm (M : Matrix τ τ ℝ) : Continuous (quadForm M) := by
  unfold quadForm; fun_prop

/-- The density of the normal law of mean `μ` and covariance `S` on `ℝⁿ`. -/
noncomputable def mvnPDFReal (μ : τ → ℝ) (S : Matrix τ τ ℝ) (x : τ → ℝ) : ℝ :=
  Real.exp (-quadForm S⁻¹ (x - μ) / 2) / Real.sqrt ((2 * Real.pi) ^ Fintype.card τ * S.det)

theorem lintegral_mvnPDF (μ : τ → ℝ) {S : Matrix τ τ ℝ} (hS : S.PosDef) :
    ∫⁻ x, ENNReal.ofReal (mvnPDFReal μ S x) = 1 := by
  obtain ⟨h1, h2, h3⟩ := sqrt_facts hS
  set A := CFC.sqrt S
  have hdS := hS.det_pos
  have hdA : 0 < A.det := by rw [h3]; exact Real.sqrt_pos.2 hdS
  -- translate by μ
  rw [← lintegral_add_right_eq_self _ μ]
  simp only [mvnPDFReal, add_sub_cancel_right]
  set g : (τ → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.exp (-quadForm S⁻¹ y / 2) / Real.sqrt ((2 * Real.pi) ^ Fintype.card τ * S.det))
  have hg : Measurable g := (ENNReal.continuous_ofReal.comp ((((continuous_quadForm _).neg.div_const
    _).rexp).div_const _)).measurable
  show ∫⁻ y, g y = 1
  -- the linear change of variables y = A z
  set L := Matrix.toLin' A
  have hL : LinearMap.det L ≠ 0 := by rw [LinearMap.det_toLin']; exact hdA.ne'
  have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (τ → ℝ)) hL
  have hLm : Measurable L := (LinearMap.continuous_of_finiteDimensional L).measurable
  have hcv : ∫⁻ z, g (L z) = ENNReal.ofReal |(LinearMap.det L)⁻¹| * ∫⁻ y, g y := by
    rw [← lintegral_map hg hLm, hmap, lintegral_smul_measure, smul_eq_mul]
  rw [LinearMap.det_toLin', abs_inv, abs_of_pos hdA] at hcv
  have hy : ∫⁻ y, g y = ENNReal.ofReal A.det * ∫⁻ z, g (L z) := by
    rw [hcv, ← mul_assoc, ← ENNReal.ofReal_mul hdA.le, mul_inv_cancel₀ hdA.ne', ENNReal.ofReal_one,
      one_mul]
  rw [hy, ← lintegral_const_mul (ENNReal.ofReal A.det) (f := fun z => g (L z)) (hg.comp hLm)]
  -- the integrand is the product of standard normal densities
  have he : ∀ z : τ → ℝ, ENNReal.ofReal A.det * g (L z)
      = ∏ i, gaussianPDF 0 1 (z i) := fun z => by
    have hq : quadForm S⁻¹ (A *ᵥ z) = ∑ i, z i ^ 2 := quadForm_sqrt hS z
    have hsq : Real.sqrt ((2 * Real.pi) ^ Fintype.card τ) = Real.sqrt (2 * Real.pi) ^ Fintype.card τ := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← mul_pow,
        Real.mul_self_sqrt (by positivity)]
    simp only [g, L, Matrix.toLin'_apply, gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul hdA.le, ← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← Real.exp_sum, Real.sqrt_mul (by positivity), hsq, hq, ← h3]
    simp only [NNReal.coe_one, mul_one, sub_zero, inv_pow]
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    field_simp
  simp_rw [he]
  rw [show (volume : Measure (τ → ℝ)) = Measure.pi fun _ => volume from rfl,
    lintegral_pi_prod_fintype volume (fun _ => gaussianPDF 0 1) fun _ =>
      measurable_gaussianPDF 0 1]
  simp [lintegral_gaussianPDF_eq_one 0 one_ne_zero]

/-- A covariance matrix on `ℝⁿ`: positive definite. -/
abbrev CovMatrix (n : ℕ) : Type := {S : Matrix (Fin n) (Fin n) ℝ // S.PosDef}

/-- The entry `(i, j)` of the inverse of `M`. -/
noncomputable def invEntry (M : Matrix τ τ ℝ) (i j : τ) : ℝ := M⁻¹ i j

theorem continuous_inv_cov : Continuous fun S : {S : Matrix τ τ ℝ // S.PosDef} => (S.1 : Matrix τ τ ℝ)⁻¹ := by
  have h : (fun S : {S : Matrix τ τ ℝ // S.PosDef} => (S.1 : Matrix τ τ ℝ)⁻¹)
      = fun S => (S.1.det)⁻¹ • S.1.adjugate := by
    funext S
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact ((continuous_subtype_val.matrix_det).inv₀ fun S => S.2.det_pos.ne').smul
    continuous_subtype_val.matrix_adjugate

theorem continuous_mvnPDFReal :
    Continuous fun p : ((τ → ℝ) × {S : Matrix τ τ ℝ // S.PosDef}) × (τ → ℝ) =>
      mvnPDFReal p.1.1 p.1.2.1 p.2 := by
  have hM : Continuous fun p : ((τ → ℝ) × {S : Matrix τ τ ℝ // S.PosDef}) × (τ → ℝ) =>
      (p.1.2.1 : Matrix τ τ ℝ)⁻¹ := continuous_inv_cov.comp (continuous_snd.comp continuous_fst)
  have hy : Continuous fun p : ((τ → ℝ) × {S : Matrix τ τ ℝ // S.PosDef}) × (τ → ℝ) => p.2 - p.1.1 :=
    continuous_snd.sub (continuous_fst.comp continuous_fst)
  have hq : Continuous fun p : ((τ → ℝ) × {S : Matrix τ τ ℝ // S.PosDef}) × (τ → ℝ) =>
      quadForm (p.1.2.1 : Matrix τ τ ℝ)⁻¹ (p.2 - p.1.1) := by
    unfold quadForm
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (((continuous_apply i).comp hy).mul (hM.matrix_elem i j)).mul ((continuous_apply j).comp hy)
  have hd : Continuous fun p : ((τ → ℝ) × {S : Matrix τ τ ℝ // S.PosDef}) × (τ → ℝ) =>
      Real.sqrt ((2 * Real.pi) ^ Fintype.card τ * (p.1.2.1 : Matrix τ τ ℝ).det) :=
    (continuous_const.mul ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).matrix_det)).sqrt
  unfold mvnPDFReal
  exact ((hq.neg.div_const _).rexp).div hd fun p => (Real.sqrt_pos.2 (mul_pos (by positivity)
    p.1.2.2.det_pos)).ne'

/-- **PhyloSpec's `MultivariateNormal(mean, covariance)`** on `ℝⁿ`, the covariance positive
definite. -/
@[phylospec "phylospec.distributions.MultivariateNormal" "mean,covariance" ""]
noncomputable def multivariateNormal (n : ℕ) :
    PSDistribution ((Fin n → ℝ) × CovMatrix n) (Fin n → ℝ) where
  ref := volume
  dens a x := ENNReal.ofReal (mvnPDFReal a.1 a.2.1 x)
  measurable_dens := (ENNReal.continuous_ofReal.comp continuous_mvnPDFReal).measurable
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_mvnPDF a.1 a.2.2⟩

@[phylospec_law multivariateNormal
  r"The normal law on $\mathbb{R}^n$ of mean $\mu$ (`mean`) and covariance $\Sigma$
    (`covariance`), $\Sigma$ positive definite: the density
    $\exp(-\tfrac12 (x - \mu)^\top \Sigma^{-1} (x - \mu)) / \sqrt{(2\pi)^n \det \Sigma}$. $n$ is the
    length of the mean. Random: the vector; given: $\mu$ and $\Sigma$. PhyloSpec allows any real
    matrix; a covariance that is not positive definite has no density."
  r"Lebesgue measure on $\mathbb{R}^n$."
  r"None: the density integrates to $1$ (`lintegral_mvnPDF`: with $x = \mu + \sqrt{\Sigma} z$ it is
    the product of $n$ standard normal densities)."]
theorem multivariateNormal_law (a : (Fin n → ℝ) × CovMatrix n) :
    (multivariateNormal n).law a = volume.withDensity fun x => ENNReal.ofReal (mvnPDFReal a.1 a.2.1 x) :=
  rfl

/-- **The density of `MultivariateNormal(μ, Σ)`.** -/
@[phylospec_display multivariateNormal]
theorem multivariateNormal_density (μ : Fin n → ℝ) («Σ» : Matrix (Fin n) (Fin n) ℝ) (h : «Σ».PosDef)
    (x : Fin n → ℝ) :
    (multivariateNormal n).dens (μ, ⟨«Σ», h⟩) x
      = ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, (x i - μ i) * invEntry «Σ» i j * (x j - μ j)) / 2)
          / Real.sqrt ((2 * Real.pi) ^ n * «Σ».det)) := by
  show ENNReal.ofReal (mvnPDFReal μ «Σ» x) = _
  rw [mvnPDFReal, Fintype.card_fin]
  rfl


/-! ### Dirichlet -/

/-- **The Beta integral on `(0, c)`**: `∫₀^c t^{p-1} (c - t)^{q-1} dt = c^{p+q-1} B(p, q)`. -/
theorem lintegral_beta_scaled {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) :
    ∫⁻ t, (Ioo 0 c).indicator (fun t => ENNReal.ofReal (t ^ (p - 1) * (c - t) ^ (q - 1))) t
      = ENNReal.ofReal (c ^ (p + q - 1) * beta p q) := by
  set f : ℝ → ℝ≥0∞ := (Ioo 0 c).indicator fun t => ENNReal.ofReal (t ^ (p - 1) * (c - t) ^ (q - 1))
  have hf : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ioo
  have hm : Measurable fun u : ℝ => c * u := measurable_const_mul c
  have hsub : ∫⁻ u, f (c * u) = ENNReal.ofReal |c⁻¹| * ∫⁻ t, f t := by
    rw [← lintegral_map hf hm, Real.map_volume_mul_left hc.ne', lintegral_smul_measure, smul_eq_mul]
  have hB := beta_pos hp hq
  have hfu : ∀ u, f (c * u) = ENNReal.ofReal (c ^ (p + q - 2) * beta p q) * betaPDF p q u := by
    intro u
    simp only [f, betaPDF, betaPDFReal]
    by_cases hu : 0 < u ∧ u < 1
    · have hcu : c * u ∈ Ioo 0 c := ⟨mul_pos hc hu.1, by nlinarith [hu.2]⟩
      rw [indicator_of_mem hcu, ite_eq_left hu, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show c - c * u = c * (1 - u) by ring, Real.mul_rpow hc.le hu.1.le,
        Real.mul_rpow hc.le (by linarith [hu.2]), show p + q - 2 = (p - 1) + (q - 1) by ring,
        Real.rpow_add hc]
      field_simp
    · have hcu : c * u ∉ Ioo 0 c := fun h => hu ⟨pos_of_mul_pos_right h.1 hc.le,
        by by_contra h'; push Not at h'; nlinarith [h.2]⟩
      rw [indicator_of_notMem hcu, ite_eq_right hu, ENNReal.ofReal_zero, mul_zero]
  simp_rw [hfu] at hsub
  rw [lintegral_const_mul _ (f := betaPDF p q) (measurable_betaPDFReal p q).ennreal_ofReal, lintegral_betaPDF_eq_one hp hq,
    mul_one, abs_inv, abs_of_pos hc] at hsub
  have hci : ENNReal.ofReal c * ENNReal.ofReal c⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
  calc ∫⁻ t, f t = ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ∫⁻ t, f t) := by
        rw [← mul_assoc, hci, one_mul]
    _ = _ := by
      rw [← hsub, ← ENNReal.ofReal_mul hc.le]
      congr 1
      rw [← mul_assoc, show p + q - 1 = 1 + (p + q - 2) by ring, Real.rpow_add hc, Real.rpow_one]

/-- `{y : ℝᵏ | y_i > 0, ∑ y < c}`. -/
def dirRegion (k : ℕ) (c : ℝ) : Set (Fin k → ℝ) := {y | (∀ i, 0 < y i) ∧ ∑ i, y i < c}

/-- `∏ y_i^{a_i - 1} (c - ∑ y)^{b - 1}`. -/
noncomputable def dirKernel {k : ℕ} (c : ℝ) (a : Fin k → ℝ) (b : ℝ) (y : Fin k → ℝ) : ℝ :=
  (∏ i, y i ^ (a i - 1)) * (c - ∑ i, y i) ^ (b - 1)

theorem measurableSet_dirRegion (k : ℕ) (c : ℝ) : MeasurableSet (dirRegion k c) := by
  have : dirRegion k c = (⋂ i, {y : Fin k → ℝ | 0 < y i}) ∩ {y | ∑ i, y i < c} := by
    ext y; simp [dirRegion]
  rw [this]
  have hs : Measurable fun y : Fin k → ℝ => ∑ i, y i :=
    Finset.measurable_sum (f := fun i (y : Fin k → ℝ) => y i) _ fun i _ => measurable_pi_apply i
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (measurableSet_lt hs measurable_const)

theorem measurable_dirKernel {k : ℕ} (c : ℝ) (a : Fin k → ℝ) (b : ℝ) :
    Measurable (dirKernel c a b) := by
  have hs : Measurable fun y : Fin k → ℝ => ∑ i, y i :=
    Finset.measurable_sum (f := fun i (y : Fin k → ℝ) => y i) _ fun i _ => measurable_pi_apply i
  have hp : Measurable fun y : Fin k → ℝ => ∏ i, y i ^ (a i - 1) :=
    Finset.measurable_prod (f := fun i (y : Fin k → ℝ) => y i ^ (a i - 1)) _
      fun i _ => (measurable_pi_apply i).pow_const _
  exact hp.mul ((measurable_const.sub hs).pow_const _)

/-- **The Dirichlet integral, scaled**: `∫_{y > 0, ∑ y < c} ∏ y_i^{a_i - 1} (c - ∑ y)^{b - 1} dy
= c^{∑ a + b - 1} ∏ Γ(a_i) Γ(b) / Γ(∑ a + b)`. -/
theorem lintegral_dirKernel : ∀ (k : ℕ) (a : Fin k → ℝ), (∀ i, 0 < a i) → ∀ {b c : ℝ}, 0 < b → 0 < c →
    ∫⁻ y, (dirRegion k c).indicator (fun y => ENNReal.ofReal (dirKernel c a b y)) y
      = ENNReal.ofReal (c ^ (∑ i, a i + b - 1)
          * ((∏ i, Real.Gamma (a i)) * Real.Gamma b / Real.Gamma (∑ i, a i + b)))
  | 0, a, _, b, c, hb, hc => by
    have hr : dirRegion 0 c = univ := by ext y; simp [dirRegion, hc]
    simp only [hr, indicator_univ, dirKernel, Finset.univ_eq_empty, Finset.prod_empty,
      Finset.sum_empty, sub_zero, one_mul, zero_add]
    rw [lintegral_const, show (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ => volume from rfl,
      Measure.pi_univ]
    simp [div_self (Real.Gamma_pos_of_pos hb).ne']
  | k + 1, a, ha, b, c, hb, hc => by
    set g : (Fin (k + 1) → ℝ) → ℝ≥0∞ :=
      (dirRegion (k + 1) c).indicator fun y => ENNReal.ofReal (dirKernel c a b y)
    have hg : Measurable g := (ENNReal.measurable_ofReal.comp (measurable_dirKernel c a b)).indicator
      (measurableSet_dirRegion _ _)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure ℝ)) 0
    rw [show (volume : Measure (Fin (k + 1) → ℝ)) = Measure.pi fun _ => volume from rfl,
      ← (hmp.symm e).lintegral_comp hg,
      lintegral_prod (fun z => g (e.symm z)) (hg.comp e.symm.measurable).aemeasurable]
    set a' : Fin k → ℝ := fun i => a i.succ
    have ha' : ∀ i, 0 < a' i := fun i => ha _
    have hA' : 0 ≤ ∑ i, a' i := Finset.sum_nonneg fun i _ => (ha' i).le
    set G' := (∏ i, Real.Gamma (a' i)) * Real.Gamma b / Real.Gamma (∑ i, a' i + b)
    have hG' : 0 ≤ G' := div_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ =>
      (Real.Gamma_pos_of_pos (ha' i)).le) (Real.Gamma_pos_of_pos hb).le)
      (Real.Gamma_pos_of_pos (by positivity)).le
    set h : ℝ → (Fin k → ℝ) → ℝ≥0∞ := fun t =>
      (dirRegion k (c - t)).indicator fun y => ENNReal.ofReal (dirKernel (c - t) a' b y)
    have hpt : ∀ t (y' : Fin k → ℝ), g (e.symm (t, y'))
        = (Ioo 0 c).indicator (fun t => ENNReal.ofReal (t ^ (a 0 - 1))) t * h t y' := by
      intro t y'
      have hy : e.symm (t, y') = Fin.cons t y' := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hs : ∑ i, (Fin.cons t y' : Fin (k + 1) → ℝ) i = t + ∑ i, y' i := Fin.sum_univ_succ _
      have hmem : Fin.cons t y' ∈ dirRegion (k + 1) c ↔ t ∈ Ioo 0 c ∧ y' ∈ dirRegion k (c - t) := by
        simp only [dirRegion, mem_ofPred_eq, hs, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
          mem_Ioo]
        constructor
        · rintro ⟨⟨ht, hy'⟩, hsum⟩
          have : 0 ≤ ∑ i, y' i := Finset.sum_nonneg fun i _ => (hy' i).le
          exact ⟨⟨ht, by linarith⟩, hy', by linarith⟩
        · rintro ⟨⟨ht, _⟩, hy', hsum⟩
          exact ⟨⟨ht, hy'⟩, by linarith⟩
      rw [hy]
      by_cases hm : Fin.cons t y' ∈ dirRegion (k + 1) c
      · obtain ⟨ht, hy'⟩ := hmem.1 hm
        simp only [g, h, indicator_of_mem hm, indicator_of_mem ht, indicator_of_mem hy']
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
        congr 1
        simp only [dirKernel, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hs, a']
        rw [show c - (t + ∑ i, y' i) = c - t - ∑ i, y' i by ring]
        ring
      · simp only [g, indicator_of_notMem hm]
        by_cases ht : t ∈ Ioo 0 c
        · have hy' : y' ∉ dirRegion k (c - t) := fun hy' => hm (hmem.2 ⟨ht, hy'⟩)
          simp [h, indicator_of_notMem hy']
        · simp [indicator_of_notMem ht]
    have hhm : ∀ t, Measurable (h t) := fun t =>
      (ENNReal.measurable_ofReal.comp (measurable_dirKernel _ a' b)).indicator
        (measurableSet_dirRegion _ _)
    have hinner : ∀ t, ∫⁻ y', g (e.symm (t, y')) = ENNReal.ofReal G' *
        (Ioo 0 c).indicator (fun t => ENNReal.ofReal (t ^ (a 0 - 1)
          * (c - t) ^ ((∑ i, a' i + b) - 1))) t := by
      intro t
      simp_rw [hpt t]
      rw [lintegral_const_mul _ (hhm t)]
      by_cases ht : t ∈ Ioo 0 c
      · rw [indicator_of_mem ht, indicator_of_mem ht,
          lintegral_dirKernel k a' ha' hb (sub_pos.2 ht.2), ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
          ← ENNReal.ofReal_mul hG']
        congr 1
        ring
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul, mul_zero]
    rw [show (Measure.pi fun _ : Fin k => (volume : Measure ℝ)) = volume from rfl]
    simp_rw [hinner]
    have hm2 : Measurable ((Ioo 0 c).indicator (fun t : ℝ => ENNReal.ofReal (t ^ (a 0 - 1)
        * (c - t) ^ ((∑ i, a' i + b) - 1)))) := Measurable.indicator (by fun_prop) measurableSet_Ioo
    rw [lintegral_const_mul _ hm2, lintegral_beta_scaled (ha 0) (by positivity) hc,
      ← ENNReal.ofReal_mul hG']
    congr 1
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    simp only [a', G', beta]
    have h1 := Real.Gamma_pos_of_pos (show 0 < ∑ i, a' i + b by positivity)
    rw [show a 0 + (∑ i, a' i + b) - 1 = a 0 + ∑ i : Fin k, a i.succ + b - 1 by simp [a']; ring,
      show a 0 + (∑ i, a' i + b) = a 0 + ∑ i : Fin k, a i.succ + b by simp [a']; ring]
    simp only [a'] at h1
    field_simp


variable {k : ℕ}

/-- The point `(y, 1 - ∑ y)` of the simplex for `y` in the closed corner, a fixed vertex
elsewhere. -/
noncomputable def simplexLift (y : Fin k → ℝ) : Simplex (k + 1) :=
  if h : ((∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1) then
    ⟨Fin.snoc y (1 - ∑ i, y i), fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; linarith [h.2]
      · simp only [Fin.snoc_castSucc]; exact h.1 j, by
      rw [Fin.sum_univ_castSucc]; simp⟩
  else ⟨Fin.snoc 0 1, fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp, by rw [Fin.sum_univ_castSucc]; simp⟩

theorem measurable_simplexLift : Measurable (simplexLift (k := k)) := by
  have hs : Measurable fun y : Fin k → ℝ => ∑ i, y i :=
    Finset.measurable_sum (f := fun i (y : Fin k → ℝ) => y i) _ fun i _ => measurable_pi_apply i
  have hS : MeasurableSet {y : Fin k → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
    have : {y : Fin k → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}
        = (⋂ i, {y : Fin k → ℝ | 0 ≤ y i}) ∩ {y | ∑ i, y i ≤ 1} := by ext y; simp
    rw [this]
    exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le hs measurable_const)
  have hsnoc : Measurable fun y : Fin k → ℝ => (Fin.snoc y (1 - ∑ i, y i) : Fin (k + 1) → ℝ) := by
    refine measurable_pi_iff.2 fun i => Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact measurable_const.sub hs
    · simp only [Fin.snoc_castSucc]; exact measurable_pi_apply j
  have hv : (fun y : Fin k → ℝ => ((simplexLift y).1 : Fin (k + 1) → ℝ)) = fun y : Fin k → ℝ =>
      if (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 then (Fin.snoc y (1 - ∑ i, y i) : Fin (k + 1) → ℝ)
      else (Fin.snoc (0 : Fin k → ℝ) 1 : Fin (k + 1) → ℝ) := by
    funext y
    unfold simplexLift
    split_ifs <;> rfl
  have hf : Measurable fun y : Fin k → ℝ => ((simplexLift y).1 : Fin (k + 1) → ℝ) := by
    rw [hv]; exact Measurable.ite hS hsnoc measurable_const
  exact hf.subtype_mk

/-- The reference measure of `Dirichlet` on the simplex with `k + 1` entries: Lebesgue measure on
the first `k` coordinates, the last being `1 - ∑` of them. -/
noncomputable def simplexRef (k : ℕ) : Measure (Simplex (k + 1)) :=
  (volume.restrict (dirRegion k 1)).map simplexLift

instance : SFinite (simplexRef k) := by
  unfold simplexRef; infer_instance

/-- The Dirichlet density: `Γ(∑ α) / ∏ Γ(α_i) · ∏ q_i^{α_i - 1}` in the interior of the
simplex, `0` on its boundary. -/
noncomputable def dirichletPDFReal (α : Fin (k + 1) → ℝ) (q : Fin (k + 1) → ℝ) : ℝ :=
  if ∀ i, 0 < q i then
    Real.Gamma (∑ i, α i) / (∏ i, Real.Gamma (α i)) * ∏ i, q i ^ (α i - 1)
  else 0

theorem measurable_dirichletPDFReal :
    Measurable fun p : (Fin (k + 1) → PositiveReal) × Simplex (k + 1) =>
      dirichletPDFReal (fun i => (p.1 i : ℝ)) p.2.1 := by
  have hS : MeasurableSet {p : (Fin (k + 1) → PositiveReal) × Simplex (k + 1) | ∀ i, 0 < p.2.1 i} := by
    have : {p : (Fin (k + 1) → PositiveReal) × Simplex (k + 1) | ∀ i, 0 < p.2.1 i}
        = ⋂ i, {p | 0 < p.2.1 i} := by ext p; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd))
  have hα : ∀ i, Measurable fun p : (Fin (k + 1) → PositiveReal) × Simplex (k + 1) => p.1 i :=
    fun i => (measurable_pi_apply i).comp measurable_fst
  have hsum : Measurable fun p : (Fin (k + 1) → PositiveReal) × Simplex (k + 1) =>
      (⟨∑ i, (p.1 i : ℝ), Finset.sum_pos (fun i _ => (p.1 i).2) Finset.univ_nonempty⟩ : PositiveReal) :=
    (Finset.measurable_sum (f := fun i (p : (Fin (k + 1) → PositiveReal) × Simplex (k + 1)) =>
      (p.1 i : ℝ)) _ fun i _ => measurable_subtype_coe.comp (hα i)).subtype_mk
  have hG : Measurable fun p : (Fin (k + 1) → PositiveReal) × Simplex (k + 1) =>
      Real.Gamma (∑ i, (p.1 i : ℝ)) := measurable_Gamma_pos hsum
  have hP : Measurable fun p : (Fin (k + 1) → PositiveReal) × Simplex (k + 1) =>
      ∏ i, Real.Gamma (p.1 i : ℝ) :=
    Finset.measurable_prod (f := fun i (p : (Fin (k + 1) → PositiveReal) × Simplex (k + 1)) =>
      Real.Gamma (p.1 i : ℝ)) _ fun i _ => measurable_Gamma_pos (hα i)
  have hQ : Measurable fun p : (Fin (k + 1) → PositiveReal) × Simplex (k + 1) =>
      ∏ i, p.2.1 i ^ ((p.1 i : ℝ) - 1) :=
    Finset.measurable_prod (f := fun i (p : (Fin (k + 1) → PositiveReal) × Simplex (k + 1)) =>
      p.2.1 i ^ ((p.1 i : ℝ) - 1)) _ fun i _ =>
      ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd)).pow
        ((measurable_subtype_coe.comp (hα i)).sub_const 1)
  unfold dirichletPDFReal
  exact Measurable.ite hS ((hG.div hP).mul hQ) measurable_const

/-- **PhyloSpec's `Dirichlet(concentration)`** on the simplex with `k + 1` entries, the
concentrations positive. -/
@[phylospec "phylospec.distributions.Dirichlet" "concentration" ""]
noncomputable def dirichlet (k : ℕ) :
    PSDistribution (Fin (k + 1) → PositiveReal) (Simplex (k + 1)) where
  ref := simplexRef k
  dens α q := ENNReal.ofReal (dirichletPDFReal (fun i => (α i : ℝ)) q.1)
  measurable_dens := ENNReal.measurable_ofReal.comp measurable_dirichletPDFReal
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb α := ⟨by
    have hf : Measurable fun q : Simplex (k + 1) =>
        ENNReal.ofReal (dirichletPDFReal (fun i => (α i : ℝ)) q.1) :=
      (ENNReal.measurable_ofReal.comp measurable_dirichletPDFReal).comp
        (measurable_const.prodMk measurable_id)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, simplexRef,
      lintegral_map hf measurable_simplexLift,
      ← lintegral_indicator (measurableSet_dirRegion k 1)]
    set a : Fin k → ℝ := fun i => (α i.castSucc : ℝ)
    set b : ℝ := (α (Fin.last k) : ℝ)
    have hb : 0 < b := (α (Fin.last k)).2
    set C := Real.Gamma (∑ i, (α i : ℝ)) / ∏ i, Real.Gamma (α i : ℝ)
    have hC : 0 ≤ C := div_nonneg (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ => (α i).2)
      Finset.univ_nonempty)).le (Finset.prod_nonneg fun i _ => (Real.Gamma_pos_of_pos (α i).2).le)
    have e : ∀ y, (dirRegion k 1).indicator
        (fun y => ENNReal.ofReal (dirichletPDFReal (fun i => (α i : ℝ)) (simplexLift y).1)) y
        = ENNReal.ofReal C * (dirRegion k 1).indicator
          (fun y => ENNReal.ofReal (dirKernel 1 a b y)) y := by
      intro y
      by_cases hy : y ∈ dirRegion k 1
      · rw [indicator_of_mem hy, indicator_of_mem hy, ← ENNReal.ofReal_mul hC]
        have hc : (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 := ⟨fun i => (hy.1 i).le, hy.2.le⟩
        have hpos : ∀ i, 0 < (Fin.snoc y (1 - ∑ i, y i) : Fin (k + 1) → ℝ) i := fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]; linarith [hy.2]
          · simp only [Fin.snoc_castSucc]; exact hy.1 j
        simp only [simplexLift, dite_eq_left hc, dirichletPDFReal, ite_eq_left hpos, dirKernel,
          Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, a, b, C]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
    simp_rw [e]
    rw [lintegral_const_mul _ (f := (dirRegion k 1).indicator fun y => ENNReal.ofReal (dirKernel 1 a b y))
      ((ENNReal.measurable_ofReal.comp (measurable_dirKernel 1 a b)).indicator
      (measurableSet_dirRegion k 1)), lintegral_dirKernel k a (fun i => (α _).2) hb one_pos,
      ← ENNReal.ofReal_mul hC, Real.one_rpow, one_mul]
    rw [show C * ((∏ i, Real.Gamma (a i)) * Real.Gamma b / Real.Gamma (∑ i, a i + b)) = 1 by
      simp only [C, a, b]
      rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
      have h1 := Real.Gamma_pos_of_pos (show 0 < ∑ i : Fin k, (α i.castSucc : ℝ) + α (Fin.last k) by
        have := (α (Fin.last k)).2
        have : 0 ≤ ∑ i : Fin k, (α i.castSucc : ℝ) := Finset.sum_nonneg fun i _ => (α _).2.le
        linarith)
      have h2 : ∏ i : Fin k, Real.Gamma (α i.castSucc : ℝ) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => (Real.Gamma_pos_of_pos (α _).2).ne'
      have h3 := Real.Gamma_pos_of_pos (α (Fin.last k)).2
      field_simp]
    exact ENNReal.ofReal_one⟩

@[phylospec_law dirichlet
  r"Dirichlet on the simplex $\{q : q_i \ge 0, \sum_i q_i = 1\}$ with $K = k + 1$ entries (the
    length of `concentration`), concentrations $\alpha_i > 0$: the density
    $\Gamma(\sum_i \alpha_i) / \prod_i \Gamma(\alpha_i) \cdot \prod_i q_i^{\alpha_i - 1}$ in the
    interior. Random: the point of the simplex; given: $\alpha$. PhyloSpec types the
    concentrations `Real`; outside the positive reals there is no law."
  r"Lebesgue measure on the first $k$ coordinates $(q_0, \dots, q_{k-1})$, the last being
    $1 - \sum$ of them (`simplexRef`)."
  r"None: the Dirichlet integral (`lintegral_dirKernel`: by induction on $k$, splitting off one
    coordinate with the Beta integral)."]
theorem dirichlet_law (α : Fin (k + 1) → PositiveReal) :
    (dirichlet k).law α = (simplexRef k).withDensity fun q =>
      ENNReal.ofReal (dirichletPDFReal (fun i => (α i : ℝ)) q.1) := rfl

/-- **The density of `Dirichlet(α)`** in the interior of the simplex. -/
@[phylospec_display dirichlet]
theorem dirichlet_density (α : Fin (k + 1) → PositiveReal) (q : Fin (k + 1) → ℝ)
    (hq : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) (hpos : ∀ i, 0 < q i) :
    (dirichlet k).dens α ⟨q, hq⟩
      = ENNReal.ofReal (Real.Gamma (∑ i, (α i : ℝ)) / (∏ i, Real.Gamma (α i : ℝ))
          * ∏ i, q i ^ ((α i : ℝ) - 1)) := by
  show ENNReal.ofReal (dirichletPDFReal _ q) = _
  rw [dirichletPDFReal, ite_eq_left hpos]

end PhyloLean.Spec
