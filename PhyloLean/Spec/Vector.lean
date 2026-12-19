import PhyloLean.Spec.Continuous
import PhyloLean.Substitution.SiteRateLaw
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The vector distributions: `MultivariateNormal`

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
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace PhyloLean.Spec

variable {n : ℕ}


/-- The quadratic form `yᵀ M y`. -/
noncomputable def quadForm (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, y i * M i j * y j

theorem quadForm_eq (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    quadForm M y = y ⬝ᵥ (M *ᵥ y) := by
  simp only [quadForm, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The square root `A` of a positive definite `S`: `A * A = S`, `Aᵀ = A`, `det A = √(det S)`. -/
theorem sqrt_facts {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    CFC.sqrt S * CFC.sqrt S = S ∧ (CFC.sqrt S)ᵀ = CFC.sqrt S ∧
      (CFC.sqrt S).det = Real.sqrt S.det := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq]; exact CFC.sq_sqrt S hS.posSemidef.nonneg
  · have h := (CFC.sqrt_nonneg S).posSemidef.isHermitian
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  · rw [hS.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hS.posSemidef.det_nonneg]; simp

theorem quadForm_sqrt {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (z : Fin n → ℝ) :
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

theorem continuous_quadForm (M : Matrix (Fin n) (Fin n) ℝ) : Continuous (quadForm M) := by
  unfold quadForm; fun_prop

/-- The density of the normal law of mean `μ` and covariance `S` on `ℝⁿ`. -/
noncomputable def mvnPDFReal (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-quadForm S⁻¹ (x - μ) / 2) / Real.sqrt ((2 * Real.pi) ^ n * S.det)

theorem lintegral_mvnPDF (μ : Fin n → ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫⁻ x, ENNReal.ofReal (mvnPDFReal μ S x) = 1 := by
  obtain ⟨h1, h2, h3⟩ := sqrt_facts hS
  set A := CFC.sqrt S
  have hdS := hS.det_pos
  have hdA : 0 < A.det := by rw [h3]; exact Real.sqrt_pos.2 hdS
  -- translate by μ
  rw [← lintegral_add_right_eq_self _ μ]
  simp only [mvnPDFReal, add_sub_cancel_right]
  set g : (Fin n → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.exp (-quadForm S⁻¹ y / 2) / Real.sqrt ((2 * Real.pi) ^ n * S.det))
  have hg : Measurable g := (ENNReal.continuous_ofReal.comp ((((continuous_quadForm _).neg.div_const
    _).rexp).div_const _)).measurable
  show ∫⁻ y, g y = 1
  -- the linear change of variables y = A z
  set L := Matrix.toLin' A
  have hL : LinearMap.det L ≠ 0 := by rw [LinearMap.det_toLin']; exact hdA.ne'
  have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (Fin n → ℝ)) hL
  have hLm : Measurable L := (LinearMap.continuous_of_finiteDimensional L).measurable
  have hcv : ∫⁻ z, g (L z) = ENNReal.ofReal |(LinearMap.det L)⁻¹| * ∫⁻ y, g y := by
    rw [← lintegral_map hg hLm, hmap, lintegral_smul_measure, smul_eq_mul]
  rw [LinearMap.det_toLin', abs_inv, abs_of_pos hdA] at hcv
  have hy : ∫⁻ y, g y = ENNReal.ofReal A.det * ∫⁻ z, g (L z) := by
    rw [hcv, ← mul_assoc, ← ENNReal.ofReal_mul hdA.le, mul_inv_cancel₀ hdA.ne', ENNReal.ofReal_one,
      one_mul]
  rw [hy, ← lintegral_const_mul (ENNReal.ofReal A.det) (f := fun z => g (L z)) (hg.comp hLm)]
  -- the integrand is the product of standard normal densities
  have he : ∀ z : Fin n → ℝ, ENNReal.ofReal A.det * g (L z)
      = ∏ i, gaussianPDF 0 1 (z i) := fun z => by
    have hq : quadForm S⁻¹ (A *ᵥ z) = ∑ i, z i ^ 2 := quadForm_sqrt hS z
    have hsq : Real.sqrt ((2 * Real.pi) ^ n) = Real.sqrt (2 * Real.pi) ^ n := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← mul_pow,
        Real.mul_self_sqrt (by positivity)]
    simp only [g, L, Matrix.toLin'_apply, gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul hdA.le, ← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Real.sqrt_mul (by positivity), hsq, hq, ← h3]
    simp only [NNReal.coe_one, mul_one, sub_zero, inv_pow]
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    field_simp
  simp_rw [he]
  rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ => volume from rfl,
    lintegral_pi_prod volume n (fun _ => gaussianPDF 0 1) fun _ =>
      measurable_gaussianPDF 0 1]
  simp [lintegral_gaussianPDF_eq_one 0 one_ne_zero]

/-- A covariance matrix on `ℝⁿ`: positive definite. -/
abbrev CovMatrix (n : ℕ) : Type := {S : Matrix (Fin n) (Fin n) ℝ // S.PosDef}

/-- The entry `(i, j)` of the inverse of `M`. -/
noncomputable def invEntry (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ := M⁻¹ i j

theorem continuous_inv_cov : Continuous fun S : CovMatrix n => (S.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ := by
  have h : (fun S : CovMatrix n => (S.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹)
      = fun S => (S.1.det)⁻¹ • S.1.adjugate := by
    funext S
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact ((continuous_subtype_val.matrix_det).inv₀ fun S => S.2.det_pos.ne').smul
    continuous_subtype_val.matrix_adjugate

theorem continuous_mvnPDFReal :
    Continuous fun p : ((Fin n → ℝ) × CovMatrix n) × (Fin n → ℝ) =>
      mvnPDFReal p.1.1 p.1.2.1 p.2 := by
  have hM : Continuous fun p : ((Fin n → ℝ) × CovMatrix n) × (Fin n → ℝ) =>
      (p.1.2.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ := continuous_inv_cov.comp (continuous_snd.comp continuous_fst)
  have hy : Continuous fun p : ((Fin n → ℝ) × CovMatrix n) × (Fin n → ℝ) => p.2 - p.1.1 :=
    continuous_snd.sub (continuous_fst.comp continuous_fst)
  have hq : Continuous fun p : ((Fin n → ℝ) × CovMatrix n) × (Fin n → ℝ) =>
      quadForm (p.1.2.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ (p.2 - p.1.1) := by
    unfold quadForm
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (((continuous_apply i).comp hy).mul (hM.matrix_elem i j)).mul ((continuous_apply j).comp hy)
  have hd : Continuous fun p : ((Fin n → ℝ) × CovMatrix n) × (Fin n → ℝ) =>
      Real.sqrt ((2 * Real.pi) ^ n * (p.1.2.1 : Matrix (Fin n) (Fin n) ℝ).det) :=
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
  rfl

end PhyloLean.Spec
