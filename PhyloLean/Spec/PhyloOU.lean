import PhyloLean.Cites
import PhyloLean.Spec.TreeCov
import PhyloLean.Spec.Attr

/-!
# `PhyloOU`: the Ornstein-Uhlenbeck process on a tree

PhyloSpec's `PhyloOU(tree, siteVariances, selectionStrength, siteOptima, rootValues)`: at each site
`k` the trait starts at `rootValues[k]` at the root and follows an Ornstein-Uhlenbeck process of
selection strength `α`, optimum `θ_k = siteOptima[k]` and variance rate `v_k = siteVariances[k]`
down every branch: over a time `d` a value `y` becomes normal of mean `θ_k + (y - θ_k) e^{-αd}` and
variance `v_k (1 - e^{-2αd}) / (2α)`. The sites are independent.

The traits of the tips at the site `k` are then normal, of mean
`θ_k + (x₀_k - θ_k) e^{-α (H - h_i)}` at the tip `i` (`H` the height of the root, `h_i` that of the
tip) and covariance `v_k V`, where

    V i j = e^{α h_i} e^{α h_j} K i j,

`K` the clade covariance (`Spec/TreeCov.lean`) with the weight `(e^{-2α h(C)} - e^{-2α h(parent)}) /
(2α)` on the branch above the clade `C` (`ouWeight`): the increment of a branch reaches the tip `i`
damped by `e^{-α (h(C) - h_i)}`. `K` is positive definite (the weight is positive on every branch of
positive length) and so is `V` (`posDef_ouCovMat`), for a tree of at least two tips. The density at
each site is `MultivariateNormal`'s (`lintegral_mvnPDF`).

| Theorem | Statement |
|---|---|
| `ouWeight_pos` | the weight of a branch of positive length is positive |
| `posDef_ouCovMat` | `V` is positive definite for a tree with all of at least two taxa as tips |
| `phyloOU_law`, `phyloOU_density` | the law, and the density at an oriented tree |
| `posDef_ouStatCovMat` | the covariance with a stationary root is positive definite |
| `phyloOUStationary_law`, `phyloOUStationary_density` | the same without `rootValues`, the root drawn from the stationary law |

**Without `rootValues`** (`phyloOUStationary`) the root value at the site `k` is drawn from the
stationary law of the process, `N(θ_k, v_k / (2α))`. The traits are then normal of mean `θ_k` and
covariance `v_k V*`, with

    V* i j = e^{α h_i} e^{α h_j} (K i j + e^{-2α H} / (2α)),

the root's variance carried to the tips `i` and `j` damped by `e^{-α (H - h_i)}` and
`e^{-α (H - h_j)}`. For tips at the height `0` with their most recent common ancestor at the height
`a` this is the familiar `e^{-α d_{ij}} / (2α)`, `d_{ij} = 2a` the path length between them. `V*` is
positive definite since `K` is and the added all-ones term is positive semi-definite
(`posDef_add_const`).
-/

open MeasureTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

open TimeTree

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The Ornstein-Uhlenbeck weight of the branch from a parent at the height `hp` to a child at the
height `hc`: `(e^{-2α hc} - e^{-2α hp}) / (2α)`. -/
noncomputable def ouWeight (α : ℝ) (_C : Finset ι) (hp hc : ℝ) : ℝ :=
  (Real.exp (-(2 * α * hc)) - Real.exp (-(2 * α * hp))) / (2 * α)

theorem ouWeight_pos {α : ℝ} (hα : 0 < α) (C : Finset ι) {hp hc : ℝ} (h : hc < hp) :
    0 < ouWeight α C hp hc := by
  unfold ouWeight
  refine div_pos (sub_pos.2 (Real.exp_lt_exp.2 ?_)) (by positivity)
  have : 2 * α * hc < 2 * α * hp := mul_lt_mul_of_pos_left h (by positivity)
  linarith

/-- The clade covariance `K` with the Ornstein-Uhlenbeck weights. -/
noncomputable def ouBaseMat (t : FullTree ι) (α : ℝ) : Matrix ι ι ℝ :=
  TimeTree.cladeCov (ouWeight α) t.1

/-- **The Ornstein-Uhlenbeck covariance** (for the variance rate `1`): `V i j = e^{α h_i} e^{α h_j}
K i j`, `h_i` the height of the tip `i`. -/
noncomputable def ouCovMat (t : FullTree ι) (α : ℝ) : Matrix ι ι ℝ :=
  fun i j => Real.exp (α * toGen t.1 i i) * Real.exp (α * toGen t.1 j j) * ouBaseMat t α i j

/-- Scaling the rows and columns of a positive definite matrix by nonzero factors keeps it positive
definite. -/
theorem posDef_scale {K : Matrix ι ι ℝ} (hK : K.PosDef) {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    Matrix.PosDef (fun i j => d i * d j * K i j : Matrix ι ι ℝ) := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    have := hK.isHermitian.apply i j
    simp only [star_trivial] at this ⊢
    rw [this, mul_comm (d j)]
  have hy : (fun i => d i * x i) ≠ 0 := by
    intro h0
    apply hx
    funext i
    have := congrFun h0 i
    simp only [Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left (hd i)
  have hpos := (posDef_iff_dotProduct_mulVec.1 hK).2 hy
  have e : star x ⬝ᵥ (Matrix.mulVec (fun i j => d i * d j * K i j : Matrix ι ι ℝ) x)
      = star (fun i => d i * x i) ⬝ᵥ (K *ᵥ fun i => d i * x i) := by
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact hpos

/-- **The Ornstein-Uhlenbeck covariance is positive definite** for a tree with at least two tips,
all of the taxa, and a positive selection strength. -/
theorem posDef_ouCovMat [Fact (1 < Fintype.card ι)] (t : FullTree ι) {α : ℝ} (hα : 0 < α) :
    (ouCovMat t α).PosDef :=
  posDef_scale (TimeTree.posDef_cladeCov Fact.out (fun C _ _ h => ouWeight_pos hα C h) t.1 t.2)
    fun _ => (Real.exp_pos _).ne'

theorem measurable_ouCovMat_entry {Φ : Type*} [MeasurableSpace Φ] {t : Φ → FullTree ι}
    (ht : Measurable t) {α : Φ → ℝ} (hα : Measurable α) (i j : ι) :
    Measurable fun φ => ouCovMat (t φ) (α φ) i j := by
  have hw : ∀ (K : Finset (Finset ι)) (C : Finset ι), Measurable fun p : Φ × ℝ × ℝ =>
      ouWeight (α p.1) C p.2.1 p.2.2 := by
    intro K C
    have ha : Measurable fun p : Φ × ℝ × ℝ => α p.1 := hα.comp measurable_fst
    have h1 : Measurable fun p : Φ × ℝ × ℝ => Real.exp (-(2 * α p.1 * p.2.2)) :=
      Real.measurable_exp.comp ((measurable_const.mul ha).mul
        (measurable_snd.comp measurable_snd)).neg
    have h2 : Measurable fun p : Φ × ℝ × ℝ => Real.exp (-(2 * α p.1 * p.2.1)) :=
      Real.measurable_exp.comp ((measurable_const.mul ha).mul
        (measurable_fst.comp measurable_snd)).neg
    exact (h1.sub h2).div (measurable_const.mul ha)
  have hK := TimeTree.measurable_cladeCov_param (w := fun φ (_ : Finset (Finset ι)) => ouWeight (α φ))
    hw i j
  have hg : Measurable fun φ => (φ, (t φ).1) := measurable_id.prodMk (measurable_subtype_coe.comp ht)
  have hK' : Measurable fun φ => ouBaseMat (t φ) (α φ) i j := by
    have h3 := hK.comp hg
    exact h3
  have hT : Measurable fun φ => (t φ).1 := measurable_subtype_coe.comp ht
  have he : ∀ a, Measurable fun φ => Real.exp (α φ * toGen (t φ).1 a a) := fun a =>
    Real.measurable_exp.comp (hα.mul ((measurable_toGen_apply a a).comp hT))
  exact ((he i).mul (he j)).mul hK'

/-! ### `PhyloOU(tree, siteVariances, selectionStrength, siteOptima, rootValues)` -/

/-- The parameters: the tree, the site variances, the selection strength, the site optima and the
root values. -/
abbrev OUParams (ι : Type*) [Fintype ι] [LinearOrder ι] (m : ℕ) : Type _ :=
  FullTree ι × (Fin m → PositiveReal) × PositiveReal × (Fin m → ℝ) × (Fin m → ℝ)

variable {m : ℕ} [Fact (1 < Fintype.card ι)]

/-- The mean of the traits at the site `k`: `θ_k + (x₀_k - θ_k) e^{-α (H - h_i)}` at the tip `i`. -/
noncomputable def ouMean (a : OUParams ι m) (k : Fin m) : ι → ℝ := fun i =>
  a.2.2.2.1 k + (a.2.2.2.2 k - a.2.2.2.1 k) *
    Real.exp (-((a.2.2.1 : ℝ) * (height a.1.1 - toGen a.1.1 i i)))

/-- The covariance of the traits at the site `k`: `siteVariances[k]` times `V`. -/
noncomputable def ouSiteCov (a : OUParams ι m) (k : Fin m) : {S : Matrix ι ι ℝ // S.PosDef} :=
  ⟨(a.2.1 k : ℝ) • ouCovMat a.1 a.2.2.1, (posDef_ouCovMat a.1 a.2.2.1.2).smul (a.2.1 k).2⟩

theorem measurable_ouMean (k : Fin m) : Measurable fun a : OUParams ι m => ouMean a k := by
  refine measurable_pi_iff.2 fun i => ?_
  have hθ : Measurable fun a : OUParams ι m => a.2.2.2.1 k :=
    (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))
  have hx : Measurable fun a : OUParams ι m => a.2.2.2.2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))
  have hα : Measurable fun a : OUParams ι m => (a.2.2.1 : ℝ) :=
    measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hT : Measurable fun a : OUParams ι m => a.1.1 := measurable_subtype_coe.comp measurable_fst
  have hH : Measurable fun a : OUParams ι m => height a.1.1 := measurable_height.comp hT
  have hh : Measurable fun a : OUParams ι m => toGen a.1.1 i i := (measurable_toGen_apply i i).comp hT
  have h := hθ.add ((hx.sub hθ).mul (Real.measurable_exp.comp (hα.mul (hH.sub hh)).neg))
  exact h

theorem measurable_ouSiteCov (k : Fin m) : Measurable fun a : OUParams ι m => ouSiteCov a k := by
  refine Measurable.subtype_mk ?_
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have hv : Measurable fun a : OUParams ι m => (a.2.1 k : ℝ) :=
    measurable_subtype_coe.comp ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
  have hα : Measurable fun a : OUParams ι m => (a.2.2.1 : ℝ) :=
    measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hC := measurable_ouCovMat_entry (t := fun a : OUParams ι m => a.1) measurable_fst hα i j
  exact hv.mul hC

/-- The density of the traits at the site `k`. -/
noncomputable def ouSiteDens (a : OUParams ι m) (k : Fin m) (y : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (mvnPDFReal (ouMean a k) (ouSiteCov a k).1 y)

theorem measurable_ouSiteDens (k : Fin m) :
    Measurable fun p : OUParams ι m × (ι → ℝ) => ouSiteDens p.1 k p.2 := by
  have hg : Measurable fun p : OUParams ι m × (ι → ℝ) => ((ouMean p.1 k, ouSiteCov p.1 k), p.2) :=
    (((measurable_ouMean k).comp measurable_fst).prodMk
      ((measurable_ouSiteCov k).comp measurable_fst)).prodMk measurable_snd
  have hc : Measurable fun q : ((ι → ℝ) × {S : Matrix ι ι ℝ // S.PosDef}) × (ι → ℝ) =>
      mvnPDFReal q.1.1 q.1.2.1 q.2 := continuous_mvnPDFReal.measurable
  have h3 := ENNReal.measurable_ofReal.comp (hc.comp hg)
  exact h3

theorem measurable_ouSiteDens_right (a : OUParams ι m) (k : Fin m) :
    Measurable (ouSiteDens a k) := by
  have h : Measurable fun y : ι → ℝ => (a, y) := measurable_const.prodMk measurable_id
  have h2 := (measurable_ouSiteDens k).comp h
  exact h2

theorem lintegral_phyloOU (a : OUParams ι m) :
    ∫⁻ x : Fin m → ι → ℝ, ∏ k, ouSiteDens a k (x k) = 1 := by
  rw [show (volume : Measure (Fin m → ι → ℝ)) = Measure.pi fun _ => volume from rfl,
    lintegral_pi_prod_fintype volume (fun k => ouSiteDens a k) (measurable_ouSiteDens_right a)]
  exact Finset.prod_eq_one fun k _ => lintegral_mvnPDF _ (ouSiteCov a k).2

theorem measurable_phyloOUDens :
    Measurable (Function.uncurry fun (a : OUParams ι m) (x : Fin m → ι → ℝ) =>
      ∏ k, ouSiteDens a k (x k)) := by
  have hk : ∀ k : Fin m, Measurable fun p : OUParams ι m × (Fin m → ι → ℝ) =>
      ouSiteDens p.1 k (p.2 k) := fun k => by
    have h : Measurable fun p : OUParams ι m × (Fin m → ι → ℝ) => (p.1, p.2 k) :=
      measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
    have h2 := (measurable_ouSiteDens k).comp h
    exact h2
  have h3 := Finset.measurable_prod (s := Finset.univ)
    (f := fun k (p : OUParams ι m × (Fin m → ι → ℝ)) => ouSiteDens p.1 k (p.2 k)) fun k _ => hk k
  exact h3

/-- **PhyloSpec's `PhyloOU(tree, siteVariances, selectionStrength, siteOptima, rootValues)`** on
`m` sites: at each site the traits of the tips are normal, of mean `ouMean` and covariance the site
variance times `ouCovMat`, the sites independent. -/
@[phylospec "phylospec.distributions.continuous.PhyloOU"
  "tree,siteVariances,selectionStrength,siteOptima,rootValues" "",
  cites hansen1997 butler2004]
noncomputable def phyloOU (m : ℕ) : PSDistribution (OUParams ι m) (Fin m → ι → ℝ) where
  ref := volume
  dens a x := ∏ k, ouSiteDens a k (x k)
  measurable_dens := measurable_phyloOUDens
  dens_ne_top _ _ := ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_phyloOU a⟩

/-- **Under `PhyloOU(tree = t, siteVariances = v, selectionStrength = α, siteOptima = θ,
rootValues = x₀)` the traits have the density `∏_k N(x_k; μ_k, v_k V)`.** -/
@[phylospec_law phyloOU
  r"The Ornstein-Uhlenbeck process on the tree, independently at each of the $m$ sites: the trait
    at the site $k$ starts at $x_{0,k}$ (`rootValues`) at the root and, along a branch of duration
    $d$, a value $y$ becomes normal of mean $\theta_k + (y - \theta_k) e^{-\alpha d}$ and variance
    $v_k (1 - e^{-2 \alpha d}) / (2 \alpha)$, with the selection strength $\alpha$
    (`selectionStrength`), the optimum $\theta_k$ (`siteOptima`) and the variance rate $v_k$
    (`siteVariances`). The traits of the $n$ tips at the site $k$ are then normal, of mean
    $\theta_k + (x_{0,k} - \theta_k) e^{-\alpha (H - h_i)}$ at the tip $i$, $H$ the height of the
    root and $h_i$ that of the tip, and covariance $v_k V$ with
    $V_{i j} = e^{\alpha h_i} e^{\alpha h_j} K_{i j}$, where $K_{i j}$ is the sum over the branches
    above both $i$ and $j$ of $(e^{-2 \alpha h_c} - e^{-2 \alpha h_p}) / (2 \alpha)$, $h_p$ and $h_c$
    the heights of the two ends of the branch (`ouCovMat`). Random: the traits, $m$ vectors of $n$
    reals; given: the tree, $v$ and $\alpha$, which are positive, $\theta$ and $x_0$. The tree has
    at least two tips."
  r"Lebesgue measure on $\mathbb{R}^{m \times n}$."
  r"None: $K$ is positive definite (`TimeTree.posDef_cladeCov`: the weight of every branch of
    positive length is positive, `ouWeight_pos`), so is $V$ (`posDef_ouCovMat`), and the density at
    each site is that of `MultivariateNormal`, which integrates to $1$ (`lintegral_mvnPDF`), as does
    the product over the sites (`lintegral_pi_prod_fintype`). PhyloSpec leaves `rootValues`
    optional; without it the root is drawn from the stationary law (`phyloOUStationary`)."]
theorem phyloOU_law (a : OUParams ι m) :
    (phyloOU m).law a
      = volume.withDensity fun x => ∏ k, ENNReal.ofReal
          (mvnPDFReal (ouMean a k) ((a.2.1 k : ℝ) • ouCovMat a.1 a.2.2.1) (x k)) :=
  rfl

/-! ### Display -/

/-- `height(o, i)`: the height of the tip `i` of `o`. -/
noncomputable def tipHeightOf (o : OrientedTimeTree ι) (i : ι) : ℝ :=
  OrientedTimeTree.toGen o i i

/-- `K_o(i, j)`: the clade covariance of the tips `i` and `j` in `o` with the Ornstein-Uhlenbeck
weights of the selection strength `α`. -/
noncomputable def ouBaseOf (α : ℝ) (o : OrientedTimeTree ι) (i j : ι) : ℝ :=
  OrientedTimeTree.cladeCov (ouWeight α) o i j

/-- `V_o(i, j)`: the Ornstein-Uhlenbeck covariance of the tips `i` and `j` in `o`. -/
noncomputable def ouCovOf (α : ℝ) (o : OrientedTimeTree ι) (i j : ι) : ℝ :=
  Real.exp (α * tipHeightOf o i) * Real.exp (α * tipHeightOf o j) * ouBaseOf α o i j

/-- `V_o`: the matrix of `ouCovOf α o`. -/
noncomputable def ouMatOf (α : ℝ) (o : OrientedTimeTree ι) : Matrix ι ι ℝ :=
  fun i j => ouCovOf α o i j

/-- **The density of `PhyloOU(tree, siteVariances, selectionStrength, siteOptima, rootValues)`**,
the tree given by an oriented tree `o`. -/
@[phylospec_display phyloOU]
theorem phyloOU_density (o : OrientedTimeTree ι) (ho : o.WellFormed)
    (htips : (TimeTree.mk o ho).tips = Finset.univ) (v : Fin m → PositiveReal) (α : PositiveReal)
    (θ x₀ : Fin m → ℝ) (x : Fin m → ι → ℝ) :
    (phyloOU (ι := ι) m).dens (⟨TimeTree.mk o ho, htips⟩, v, α, θ, x₀) x
      = ∏ k, ENNReal.ofReal (Real.exp (-(∑ i, ∑ j,
            (x k i - (θ k + (x₀ k - θ k) * Real.exp (-(α * (o.height - tipHeightOf o i)))))
              * invEntry (ouMatOf α o) i j
              * (x k j - (θ k + (x₀ k - θ k) * Real.exp (-(α * (o.height - tipHeightOf o j))))))
            / (2 * v k))
          / Real.sqrt ((2 * Real.pi * v k) ^ Fintype.card ι * (ouMatOf α o).det)) := by
  show ∏ k, ouSiteDens _ k (x k) = _
  refine Finset.prod_congr rfl fun k _ => ?_
  have hC : ouCovMat ⟨TimeTree.mk o ho, htips⟩ (α : ℝ) = ouMatOf α o := rfl
  have hpd : (ouMatOf α o).PosDef := hC ▸ posDef_ouCovMat _ α.2
  have hs : (0 : ℝ) < v k := (v k).2
  show ENNReal.ofReal (mvnPDFReal (ouMean (⟨TimeTree.mk o ho, htips⟩, v, α, θ, x₀) k)
    ((v k : ℝ) • ouCovMat ⟨TimeTree.mk o ho, htips⟩ (α : ℝ)) (x k)) = _
  set M := ouMatOf α o
  set c : ℝ := (v k : ℝ) with hcdef
  set μ := ouMean (⟨TimeTree.mk o ho, htips⟩, v, α, θ, x₀) k with hμ
  have hμi : ∀ i, μ i = θ k + (x₀ k - θ k) * Real.exp (-(α * (o.height - tipHeightOf o i))) :=
    fun i => rfl
  have hinv : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
    have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hpd.det_pos.ne'
    refine Matrix.inv_eq_left_inv ?_
    simp [Matrix.nonsing_inv_mul _ hu, smul_smul, hs.ne']
  have hq : ∑ i, ∑ j, (x k - μ) i * (c⁻¹ • M⁻¹) i j * (x k - μ) j
      = (∑ i, ∑ j, (x k i - μ i) * invEntry M i j * (x k j - μ j)) / c := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, invEntry, Pi.sub_apply]
    rw [div_eq_mul_inv]
    ring
  have he : -((∑ i, ∑ j, (x k i - μ i) * invEntry M i j * (x k j - μ j)) / c) / 2
      = -(∑ i, ∑ j, (x k i - μ i) * invEntry M i j * (x k j - μ j)) / (2 * c) := by
    rw [neg_div, neg_div, div_div, mul_comm c 2]
  have hd : (2 * Real.pi) ^ Fintype.card ι * (c ^ Fintype.card ι * M.det)
      = (2 * Real.pi * c) ^ Fintype.card ι * M.det := by
    rw [mul_pow]; ring
  rw [hC, mvnPDFReal, quadForm, Matrix.det_smul, hinv, hq, he, hd]
  simp only [hμi]

/-- **The covariance of two tips**: their clade covariance rescaled by `e^{α h_i} e^{α h_j}`. -/
@[phylospec_display phyloOU]
theorem phyloOU_cov (α : ℝ) (o : OrientedTimeTree ι) (i j : ι) :
    ouCovOf α o i j
      = Real.exp (α * tipHeightOf o i) * Real.exp (α * tipHeightOf o j) * ouBaseOf α o i j :=
  rfl

/-- A tip carries no branch of its own below it. -/
@[phylospec_display phyloOU]
theorem phyloOU_leaf (α : ℝ) (i : ι) (a : ℝ) (i' j' : ι) :
    ouBaseOf α (OrientedTimeTree.leaf i a) i' j' = 0 :=
  rfl

/-- **The clade covariance at a node**: tips on the same side share the branch above that side, of
weight `(e^{-2α h(child)} - e^{-2α u}) / (2α)`, and what they share below it. -/
@[phylospec_display phyloOU]
theorem phyloOU_node (α : ℝ) (u : ℝ) (l r : OrientedTimeTree ι) (i j : ι) :
    ouBaseOf α (OrientedTimeTree.node u l r) i j
      = (if i ∈ l.tips ∧ j ∈ l.tips then
            (Real.exp (-(2 * α * l.height)) - Real.exp (-(2 * α * u))) / (2 * α)
              + ouBaseOf α l i j else 0)
        + (if i ∈ r.tips ∧ j ∈ r.tips then
            (Real.exp (-(2 * α * r.height)) - Real.exp (-(2 * α * u))) / (2 * α)
              + ouBaseOf α r i j else 0) :=
  rfl

/-- The height of a tip is its sampling time. -/
@[phylospec_display phyloOU]
theorem phyloOU_tipHeight_leaf (j : ι) (a : ℝ) (i : ι) :
    tipHeightOf (OrientedTimeTree.leaf j a) i = if i = j then a else 0 := by
  simp only [tipHeightOf, OrientedTimeTree.toGen, and_self]

/-- The height of a tip below a node is its height in the side that carries it. -/
@[phylospec_display phyloOU]
theorem phyloOU_tipHeight_node (u : ℝ) (l r : OrientedTimeTree ι) (i : ι) :
    tipHeightOf (OrientedTimeTree.node u l r) i
      = if i ∈ l.tips then tipHeightOf l i else if i ∈ r.tips then tipHeightOf r i else 0 := by
  simp only [tipHeightOf, OrientedTimeTree.toGen, and_self]
  by_cases hl : i ∈ l.tips <;> by_cases hr : i ∈ r.tips <;> simp [hl, hr]


/-! ### `PhyloOU(tree, siteVariances, selectionStrength, siteOptima)`: a stationary root -/

/-- Adding a nonnegative constant to every entry of a positive definite matrix keeps it positive
definite: the quadratic form gains `c (∑ x_i)^2 ≥ 0`. -/
theorem posDef_add_const {K : Matrix ι ι ℝ} (hK : K.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    Matrix.PosDef (fun i j => K i j + c : Matrix ι ι ℝ) := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    have := hK.isHermitian.apply i j
    simp only [star_trivial] at this ⊢
    rw [this]
  have hpos := (posDef_iff_dotProduct_mulVec.1 hK).2 hx
  have e : star x ⬝ᵥ (Matrix.mulVec (fun i j => K i j + c : Matrix ι ι ℝ) x)
      = star x ⬝ᵥ (K *ᵥ x) + c * (∑ i, x i) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, sq, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have : 0 ≤ c * (∑ i, x i) ^ 2 := mul_nonneg hc (sq_nonneg _)
  linarith

/-- **The Ornstein-Uhlenbeck covariance with a stationary root** (for the variance rate `1`):
`V* i j = e^{α h_i} e^{α h_j} (K i j + e^{-2α H} / (2α))`, `H` the height of the root. -/
noncomputable def ouStatCovMat (t : FullTree ι) (α : ℝ) : Matrix ι ι ℝ :=
  fun i j => Real.exp (α * toGen t.1 i i) * Real.exp (α * toGen t.1 j j) *
    (ouBaseMat t α i j + Real.exp (-(2 * α * height t.1)) / (2 * α))

/-- **The covariance with a stationary root is positive definite** for a tree with at least two
tips, all of the taxa, and a positive selection strength. -/
theorem posDef_ouStatCovMat (t : FullTree ι) {α : ℝ} (hα : 0 < α) :
    (ouStatCovMat t α).PosDef :=
  posDef_scale (posDef_add_const
    (TimeTree.posDef_cladeCov Fact.out (fun C _ _ h => ouWeight_pos hα C h) t.1 t.2)
    (by positivity)) fun _ => (Real.exp_pos _).ne'

theorem measurable_ouStatCovMat_entry {Φ : Type*} [MeasurableSpace Φ] {t : Φ → FullTree ι}
    (ht : Measurable t) {α : Φ → ℝ} (hα : Measurable α) (i j : ι) :
    Measurable fun φ => ouStatCovMat (t φ) (α φ) i j := by
  have hT : Measurable fun φ => (t φ).1 := measurable_subtype_coe.comp ht
  have he : ∀ a, Measurable fun φ => Real.exp (α φ * toGen (t φ).1 a a) := fun a =>
    Real.measurable_exp.comp (hα.mul ((measurable_toGen_apply a a).comp hT))
  have hV := measurable_ouCovMat_entry ht hα i j
  have hH : Measurable fun φ => Real.exp (-(2 * α φ * height (t φ).1)) / (2 * α φ) :=
    (Real.measurable_exp.comp ((measurable_const.mul hα).mul (measurable_height.comp hT)).neg).div
      (measurable_const.mul hα)
  -- `V*` is `V` plus the root's term
  have heq : (fun φ => ouStatCovMat (t φ) (α φ) i j) = fun φ => ouCovMat (t φ) (α φ) i j +
      Real.exp (α φ * toGen (t φ).1 i i) * Real.exp (α φ * toGen (t φ).1 j j) *
        (Real.exp (-(2 * α φ * height (t φ).1)) / (2 * α φ)) :=
    funext fun φ => by simp only [ouStatCovMat, ouCovMat]; ring
  rw [heq]
  exact hV.add (((he i).mul (he j)).mul hH)

/-- The parameters without `rootValues`: the tree, the site variances, the selection strength and
the site optima. -/
abbrev OUStatParams (ι : Type*) [Fintype ι] [LinearOrder ι] (m : ℕ) : Type _ :=
  FullTree ι × (Fin m → PositiveReal) × PositiveReal × (Fin m → ℝ)

/-- The covariance of the traits at the site `k` with a stationary root: `siteVariances[k]` times
`V*`. -/
noncomputable def ouStatSiteCov (a : OUStatParams ι m) (k : Fin m) :
    {S : Matrix ι ι ℝ // S.PosDef} :=
  ⟨(a.2.1 k : ℝ) • ouStatCovMat a.1 a.2.2.1, (posDef_ouStatCovMat a.1 a.2.2.1.2).smul (a.2.1 k).2⟩

theorem measurable_ouStatSiteCov (k : Fin m) :
    Measurable fun a : OUStatParams ι m => ouStatSiteCov a k := by
  refine Measurable.subtype_mk ?_
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have hv : Measurable fun a : OUStatParams ι m => (a.2.1 k : ℝ) :=
    measurable_subtype_coe.comp ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
  have hα : Measurable fun a : OUStatParams ι m => (a.2.2.1 : ℝ) :=
    measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hC := measurable_ouStatCovMat_entry (t := fun a : OUStatParams ι m => a.1) measurable_fst hα i j
  exact hv.mul hC

/-- The density of the traits at the site `k` with a stationary root: mean `θ_k` at every tip. -/
noncomputable def ouStatSiteDens (a : OUStatParams ι m) (k : Fin m) (y : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (mvnPDFReal (fun _ => a.2.2.2 k) (ouStatSiteCov a k).1 y)

theorem measurable_ouStatSiteDens (k : Fin m) :
    Measurable fun p : OUStatParams ι m × (ι → ℝ) => ouStatSiteDens p.1 k p.2 := by
  have hθ : Measurable fun a : OUStatParams ι m => fun _ : ι => a.2.2.2 k :=
    measurable_pi_iff.2 fun _ => (measurable_pi_apply k).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hg : Measurable fun p : OUStatParams ι m × (ι → ℝ) =>
      (((fun _ : ι => p.1.2.2.2 k), ouStatSiteCov p.1 k), p.2) :=
    ((hθ.comp measurable_fst).prodMk ((measurable_ouStatSiteCov k).comp measurable_fst)).prodMk
      measurable_snd
  have hc : Measurable fun q : ((ι → ℝ) × {S : Matrix ι ι ℝ // S.PosDef}) × (ι → ℝ) =>
      mvnPDFReal q.1.1 q.1.2.1 q.2 := continuous_mvnPDFReal.measurable
  have h3 := ENNReal.measurable_ofReal.comp (hc.comp hg)
  exact h3

theorem measurable_ouStatSiteDens_right (a : OUStatParams ι m) (k : Fin m) :
    Measurable (ouStatSiteDens a k) := by
  have h : Measurable fun y : ι → ℝ => (a, y) := measurable_const.prodMk measurable_id
  have h2 := (measurable_ouStatSiteDens k).comp h
  exact h2

theorem lintegral_phyloOUStationary (a : OUStatParams ι m) :
    ∫⁻ x : Fin m → ι → ℝ, ∏ k, ouStatSiteDens a k (x k) = 1 := by
  rw [show (volume : Measure (Fin m → ι → ℝ)) = Measure.pi fun _ => volume from rfl,
    lintegral_pi_prod_fintype volume (fun k => ouStatSiteDens a k)
      (measurable_ouStatSiteDens_right a)]
  exact Finset.prod_eq_one fun k _ => lintegral_mvnPDF _ (ouStatSiteCov a k).2

theorem measurable_phyloOUStationaryDens :
    Measurable (Function.uncurry fun (a : OUStatParams ι m) (x : Fin m → ι → ℝ) =>
      ∏ k, ouStatSiteDens a k (x k)) := by
  have hk : ∀ k : Fin m, Measurable fun p : OUStatParams ι m × (Fin m → ι → ℝ) =>
      ouStatSiteDens p.1 k (p.2 k) := fun k => by
    have h : Measurable fun p : OUStatParams ι m × (Fin m → ι → ℝ) => (p.1, p.2 k) :=
      measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
    have h2 := (measurable_ouStatSiteDens k).comp h
    exact h2
  have h3 := Finset.measurable_prod (s := Finset.univ)
    (f := fun k (p : OUStatParams ι m × (Fin m → ι → ℝ)) => ouStatSiteDens p.1 k (p.2 k))
    fun k _ => hk k
  exact h3

/-- **PhyloSpec's `PhyloOU(tree, siteVariances, selectionStrength, siteOptima)`**, `rootValues`
left out, on `m` sites: the root value at each site drawn from the stationary law
`N(θ_k, v_k / (2α))`, so the traits of the tips are normal, of mean `θ_k` and covariance the site
variance times `ouStatCovMat`, the sites independent. -/
@[phylospec "phylospec.distributions.continuous.PhyloOU"
  "tree,siteVariances,selectionStrength,siteOptima" "",
  cites hansen1997 butler2004
  "the Ornstein–Uhlenbeck process on a tree: selection towards an optimum"
  "one optimum, the root given or drawn from the stationary law"
  with PhyloLean.Spec.phyloOU PhyloLean.Spec.posDef_ouCovMat,
  cites hansen1997 butler2004]
noncomputable def phyloOUStationary (m : ℕ) :
    PSDistribution (OUStatParams ι m) (Fin m → ι → ℝ) where
  ref := volume
  dens a x := ∏ k, ouStatSiteDens a k (x k)
  measurable_dens := measurable_phyloOUStationaryDens
  dens_ne_top _ _ := ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_phyloOUStationary a⟩

/-- **Under `PhyloOU(tree = t, siteVariances = v, selectionStrength = α, siteOptima = θ)` the traits
have the density `∏_k N(x_k; θ_k 1, v_k V*)`.** -/
@[phylospec_law phyloOUStationary
  r"The Ornstein-Uhlenbeck process on the tree as for `PhyloOU` with `rootValues`, but the trait at
    the root at the site $k$ is drawn from the stationary law of the process,
    $N(\theta_k, v_k / (2 \alpha))$, independently of the rest. The traits of the $n$ tips at the
    site $k$ are then normal, of mean $\theta_k$ at every tip and covariance $v_k V^\star$ with
    $V^\star_{i j} = e^{\alpha h_i} e^{\alpha h_j} (K_{i j} + e^{-2 \alpha H} / (2 \alpha))$, $K$
    and $h$ as for `PhyloOU` and $H$ the height of the root (`ouStatCovMat`); for tips at the
    present this is $e^{-\alpha d_{i j}} / (2 \alpha)$, $d_{i j}$ the path length between $i$ and
    $j$. Random: the traits, $m$ vectors of $n$ reals; given: the tree, $v$ and $\alpha$, which are
    positive, and $\theta$. The tree has at least two tips."
  r"Lebesgue measure on $\mathbb{R}^{m \times n}$."
  r"None: $K$ is positive definite (`TimeTree.posDef_cladeCov`), adding the constant
    $e^{-2 \alpha H} / (2 \alpha) > 0$ to every entry keeps it so (`posDef_add_const`), so is
    $V^\star$ (`posDef_ouStatCovMat`), and the density at each site is that of
    `MultivariateNormal`, which integrates to $1$ (`lintegral_mvnPDF`), as does the product over the
    sites."]
theorem phyloOUStationary_law (a : OUStatParams ι m) :
    (phyloOUStationary m).law a
      = volume.withDensity fun x => ∏ k, ENNReal.ofReal
          (mvnPDFReal (fun _ => a.2.2.2 k) ((a.2.1 k : ℝ) • ouStatCovMat a.1 a.2.2.1) (x k)) :=
  rfl

/-- `V*_o(i, j)`: the Ornstein-Uhlenbeck covariance of the tips `i` and `j` in `o` with a
stationary root. -/
noncomputable def ouStatCovOf (α : ℝ) (o : OrientedTimeTree ι) (i j : ι) : ℝ :=
  Real.exp (α * tipHeightOf o i) * Real.exp (α * tipHeightOf o j) *
    (ouBaseOf α o i j + Real.exp (-(2 * α * o.height)) / (2 * α))

/-- `V*_o`: the matrix of `ouStatCovOf α o`. -/
noncomputable def ouStatMatOf (α : ℝ) (o : OrientedTimeTree ι) : Matrix ι ι ℝ :=
  fun i j => ouStatCovOf α o i j

/-- **The density of `PhyloOU(tree, siteVariances, selectionStrength, siteOptima)`** with a
stationary root, the tree given by an oriented tree `o`. -/
@[phylospec_display phyloOUStationary]
theorem phyloOUStationary_density (o : OrientedTimeTree ι) (ho : o.WellFormed)
    (htips : (TimeTree.mk o ho).tips = Finset.univ) (v : Fin m → PositiveReal) (α : PositiveReal)
    (θ : Fin m → ℝ) (x : Fin m → ι → ℝ) :
    (phyloOUStationary (ι := ι) m).dens (⟨TimeTree.mk o ho, htips⟩, v, α, θ) x
      = ∏ k, ENNReal.ofReal (Real.exp (-(∑ i, ∑ j,
            (x k i - θ k) * invEntry (ouStatMatOf α o) i j * (x k j - θ k)) / (2 * v k))
          / Real.sqrt ((2 * Real.pi * v k) ^ Fintype.card ι * (ouStatMatOf α o).det)) := by
  show ∏ k, ouStatSiteDens _ k (x k) = _
  refine Finset.prod_congr rfl fun k _ => ?_
  have hC : ouStatCovMat ⟨TimeTree.mk o ho, htips⟩ (α : ℝ) = ouStatMatOf α o := rfl
  have hpd : (ouStatMatOf α o).PosDef := hC ▸ posDef_ouStatCovMat _ α.2
  have hs : (0 : ℝ) < v k := (v k).2
  show ENNReal.ofReal (mvnPDFReal (fun _ => θ k)
    ((v k : ℝ) • ouStatCovMat ⟨TimeTree.mk o ho, htips⟩ (α : ℝ)) (x k)) = _
  set M := ouStatMatOf α o
  set c : ℝ := (v k : ℝ) with hcdef
  set μ : ι → ℝ := fun _ => θ k with hμ
  have hμi : ∀ i, μ i = θ k := fun _ => rfl
  have hinv : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
    have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hpd.det_pos.ne'
    refine Matrix.inv_eq_left_inv ?_
    simp [Matrix.nonsing_inv_mul _ hu, smul_smul, hs.ne']
  have hq : ∑ i, ∑ j, (x k - μ) i * (c⁻¹ • M⁻¹) i j * (x k - μ) j
      = (∑ i, ∑ j, (x k i - μ i) * invEntry M i j * (x k j - μ j)) / c := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, invEntry, Pi.sub_apply]
    rw [div_eq_mul_inv]
    ring
  have he : -((∑ i, ∑ j, (x k i - μ i) * invEntry M i j * (x k j - μ j)) / c) / 2
      = -(∑ i, ∑ j, (x k i - μ i) * invEntry M i j * (x k j - μ j)) / (2 * c) := by
    rw [neg_div, neg_div, div_div, mul_comm c 2]
  have hd : (2 * Real.pi) ^ Fintype.card ι * (c ^ Fintype.card ι * M.det)
      = (2 * Real.pi * c) ^ Fintype.card ι * M.det := by
    rw [mul_pow]; ring
  rw [hC, mvnPDFReal, quadForm, Matrix.det_smul, hinv, hq, he, hd]

/-- **The covariance of two tips with a stationary root**: their clade covariance plus the root's
variance `e^{-2α H} / (2α)`, rescaled by `e^{α h_i} e^{α h_j}`. -/
@[phylospec_display phyloOUStationary]
theorem phyloOUStationary_cov (α : ℝ) (o : OrientedTimeTree ι) (i j : ι) :
    ouStatCovOf α o i j
      = Real.exp (α * tipHeightOf o i) * Real.exp (α * tipHeightOf o j) *
          (ouBaseOf α o i j + Real.exp (-(2 * α * o.height)) / (2 * α)) :=
  rfl

end PhyloLean.Spec
