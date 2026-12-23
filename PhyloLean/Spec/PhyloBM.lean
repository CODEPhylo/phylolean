import PhyloLean.Cites
import PhyloLean.Spec.TreeCov
import PhyloLean.Spec.Attr

/-!
# `PhyloBM`: Brownian motion on a tree

PhyloSpec's `PhyloBM(tree, branchRates, siteRates, rootValues)`: at each site `k` the traits of the
tips are normal with mean `rootValues[k]` at every tip and covariance `siteRates[k] · C`, where
`C i j` is the length of the path from the root shared by the tips `i` and `j`, each branch's length
multiplied by its rate (`bmCovMat`). The sites are independent.

`C` is positive definite when the tree has at least two tips (`posDef_bmCovMat`): its quadratic
form is `∑` over the branches of rate × length × (the sum of `x` over the tips below)²
(`quad_cladeCov_node`), and every tip's own branch has positive length. With one tip the trait is the
root value and there is no density. The density at each site is then `MultivariateNormal`'s
(`lintegral_mvnPDF`).

`C` is the clade covariance (`Spec/TreeCov.lean`) with the weight rate × length (`bmWeight`).

| Theorem | Statement |
|---|---|
| `posDef_bmCovMat` | `C` is positive definite for a tree with all of at least two taxa as tips |
| `measurable_bmCovMat_entry` | it is measurable jointly in the parameters and the tree |
| `phyloBM_law`, `phyloBM_density` | the law, and the density at an oriented tree |
-/

open MeasureTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean


namespace Spec

open TimeTree

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The Brownian weight of the branch above the clade `C`: its rate times its length. -/
noncomputable def bmWeight (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι))
    (C : Finset ι) (hp hc : ℝ) : ℝ :=
  branchRatesOf v K C * (hp - hc)

/-- **The Brownian covariance of a tree with the branch rates `v`** (`branchRatesOf`): the entry
for the tips `i` and `j` is the length of the path from the root they share, each branch's length
multiplied by its rate. -/
noncomputable def bmCovMat (t : FullTree ι) (v : Fin (numBranches ι) → PositiveReal) :
    Matrix ι ι ℝ :=
  TimeTree.cladeCov (bmWeight v (clusters t.1)) t.1

/-- **The Brownian covariance is positive definite** for a tree with at least two tips, all of the
taxa: its quadratic form is `∑` over the branches of rate × length × (the sum of `x` over the tips
below)², and every tip's own branch has positive length. -/
theorem posDef_bmCovMat [Fact (1 < Fintype.card ι)] (t : FullTree ι)
    (v : Fin (numBranches ι) → PositiveReal) : (bmCovMat t v).PosDef := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by have := (Fact.out : 1 < Fintype.card ι); omega)
  exact TimeTree.posDef_cladeCov Fact.out
    (fun C hp hc h => mul_pos (branchRatesOf_pos v _ C) (by linarith)) t.1 t.2

theorem measurable_bmCovMat_entry {Φ : Type*} [MeasurableSpace Φ] {t : Φ → FullTree ι}
    (ht : Measurable t) {v : Φ → Fin (numBranches ι) → PositiveReal}
    (hv : ∀ i, Measurable fun φ => (v φ i : ℝ)) (i j : ι) :
    Measurable fun φ => bmCovMat (t φ) (v φ) i j := by
  have hw : ∀ K C, Measurable fun p : Φ × ℝ × ℝ => bmWeight (v p.1) K C p.2.1 p.2.2 := by
    intro K C
    have h1 : Measurable fun p : Φ × ℝ × ℝ => branchRatesOf (v p.1) K C :=
      (measurable_vecRates hv K C).comp measurable_fst
    have h2 : Measurable fun p : Φ × ℝ × ℝ => p.2.1 - p.2.2 :=
      (measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)
    exact h1.mul h2
  have h := TimeTree.measurable_cladeCov_param (w := fun φ K => bmWeight (v φ) K) hw i j
  have hg : Measurable fun φ => (φ, (t φ).1) := measurable_id.prodMk (measurable_subtype_coe.comp ht)
  have h3 := h.comp hg
  exact h3

/-! ### `PhyloBM(tree, branchRates, siteRates, rootValues)` -/

/-- The parameters: the tree, the branch rates, the site rates and the root values. -/
abbrev BMParams (ι : Type*) [Fintype ι] [LinearOrder ι] (m : ℕ) : Type _ :=
  FullTree ι × (Fin (numBranches ι) → PositiveReal) × (Fin m → PositiveReal) × (Fin m → ℝ)

variable {m : ℕ} [Fact (1 < Fintype.card ι)]

/-- The covariance of the traits at the site `k`: `siteRates[k]` times the tree covariance. -/
noncomputable def bmSiteCov (a : BMParams ι m) (k : Fin m) : {S : Matrix ι ι ℝ // S.PosDef} :=
  ⟨(a.2.2.1 k : ℝ) • bmCovMat a.1 a.2.1, (posDef_bmCovMat a.1 a.2.1).smul (a.2.2.1 k).2⟩

theorem measurable_bmSiteCov (k : Fin m) : Measurable fun a : BMParams ι m => bmSiteCov a k := by
  refine Measurable.subtype_mk ?_
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have hσ : Measurable fun a : BMParams ι m => (a.2.2.1 k : ℝ) :=
    measurable_subtype_coe.comp ((measurable_pi_apply k).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hC := measurable_bmCovMat_entry (t := fun a : BMParams ι m => a.1) measurable_fst
    (v := fun a => a.2.1) (fun b => measurable_subtype_coe.comp ((measurable_pi_apply b).comp
      (measurable_fst.comp measurable_snd))) i j
  exact hσ.mul hC

/-- The density of the traits at the site `k`. -/
noncomputable def bmSiteDens (a : BMParams ι m) (k : Fin m) (y : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (mvnPDFReal (fun _ => a.2.2.2 k) (bmSiteCov a k).1 y)

theorem measurable_bmSiteDens (k : Fin m) :
    Measurable fun p : BMParams ι m × (ι → ℝ) => bmSiteDens p.1 k p.2 := by
  have h0 : Measurable fun a : BMParams ι m => a.2.2.2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have h1 : Measurable fun a : BMParams ι m => (fun _ => a.2.2.2 k : ι → ℝ) :=
    measurable_pi_iff.2 fun _ => h0
  have hg : Measurable fun p : BMParams ι m × (ι → ℝ) =>
      (((fun _ => p.1.2.2.2 k : ι → ℝ), bmSiteCov p.1 k), p.2) :=
    ((h1.comp measurable_fst).prodMk ((measurable_bmSiteCov k).comp measurable_fst)).prodMk
      measurable_snd
  have hc : Measurable fun q : ((ι → ℝ) × {S : Matrix ι ι ℝ // S.PosDef}) × (ι → ℝ) =>
      mvnPDFReal q.1.1 q.1.2.1 q.2 := continuous_mvnPDFReal.measurable
  have h3 := ENNReal.measurable_ofReal.comp (hc.comp hg)
  exact h3

theorem measurable_bmSiteDens_right (a : BMParams ι m) (k : Fin m) :
    Measurable (bmSiteDens a k) := by
  have h : Measurable fun y : ι → ℝ => (a, y) := measurable_const.prodMk measurable_id
  have h2 := (measurable_bmSiteDens k).comp h
  exact h2

theorem lintegral_phyloBM (a : BMParams ι m) :
    ∫⁻ x : Fin m → ι → ℝ, ∏ k, bmSiteDens a k (x k) = 1 := by
  rw [show (volume : Measure (Fin m → ι → ℝ)) = Measure.pi fun _ => volume from rfl,
    lintegral_pi_prod_fintype volume (fun k => bmSiteDens a k) (measurable_bmSiteDens_right a)]
  exact Finset.prod_eq_one fun k _ => lintegral_mvnPDF _ (bmSiteCov a k).2

theorem measurable_phyloBMDens :
    Measurable (Function.uncurry fun (a : BMParams ι m) (x : Fin m → ι → ℝ) =>
      ∏ k, bmSiteDens a k (x k)) := by
  have hk : ∀ k : Fin m, Measurable fun p : BMParams ι m × (Fin m → ι → ℝ) =>
      bmSiteDens p.1 k (p.2 k) := fun k => by
    have h : Measurable fun p : BMParams ι m × (Fin m → ι → ℝ) => (p.1, p.2 k) :=
      measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
    have h2 := (measurable_bmSiteDens k).comp h
    exact h2
  have h3 := Finset.measurable_prod (s := Finset.univ)
    (f := fun k (p : BMParams ι m × (Fin m → ι → ℝ)) => bmSiteDens p.1 k (p.2 k)) fun k _ => hk k
  exact h3

/-- **PhyloSpec's `PhyloBM(tree, branchRates, siteRates, rootValues)`** on `m` sites: at each site
the traits of the tips are normal around the root value with covariance the site rate times the
Brownian covariance of the tree (`bmCovMat`), the sites independent. -/
@[phylospec "phylospec.distributions.continuous.PhyloBM" "tree,branchRates,siteRates,rootValues"
  "",
  cites felsenstein1973b felsenstein1985
  "Brownian motion on a tree: the tips are multivariate normal, with covariance the length of \
  the path from the root they share"
  "the covariance is shown positive definite for two or more tips, from its quadratic form as a \
  sum over the branches"
  with PhyloLean.Spec.posDef_bmCovMat,
  cites felsenstein1973b felsenstein1985]
noncomputable def phyloBM (m : ℕ) : PSDistribution (BMParams ι m) (Fin m → ι → ℝ) where
  ref := volume
  dens a x := ∏ k, bmSiteDens a k (x k)
  measurable_dens := measurable_phyloBMDens
  dens_ne_top _ _ := ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_phyloBM a⟩

/-- **Under `PhyloBM(tree = t, branchRates = v, siteRates = σ, rootValues = x₀)` the traits have
the density `∏_k N(x_k; x₀_k 𝟙, σ_k C)`**, `C` the Brownian covariance of `t` (`bmCovMat`). -/
@[phylospec_law phyloBM
  r"Brownian motion on the tree, independently at each of the $m$ sites: the trait at the site $k$
    starts at `rootValues`$_k$ at the root and, along the branch above the clade $C$ (the set of
    tips below the branch) of duration $d$, changes by a normal increment of mean $0$ and variance
    $\sigma_k r_C d$, $\sigma_k$ the site rate and $r_C$ the branch rate. The traits of the $n$
    tips at the site $k$ are then normal, of mean `rootValues`$_k$ at every tip and covariance
    $\sigma_k C$, where $C_{i j}$ is the sum of $r_C d$ over the branches above both $i$ and $j$,
    the length of the path from the root they share (`bmCovMat`). The branch rates are the vector
    `branchRates` of $2n - 2$ entries, read as for `PhyloCTMC(tree, qMatrix, branchRates)`
    (CODEPhylo/phylospec#211). Random: the traits, $m$ vectors of $n$ reals; given: the tree and the
    rates, which are positive, and the root values. The tree has at least two tips."
  r"Lebesgue measure on $\mathbb{R}^{m \times n}$."
  r"None: $C$ is positive definite (`posDef_bmCovMat`: $x^\top C x$ is the sum over the branches of
    $r_C d$ times the square of the sum of $x$ over the tips below, and the branch of every tip has
    positive length), so the density at each site is that of `MultivariateNormal`, which integrates
    to $1$ (`lintegral_mvnPDF`), and so does the product over the sites
    (`lintegral_pi_prod_fintype`). PhyloSpec leaves `rootValues` optional; this binding needs it."]
theorem phyloBM_law (a : BMParams ι m) :
    (phyloBM m).law a
      = volume.withDensity fun x => ∏ k, ENNReal.ofReal
          (mvnPDFReal (fun _ => a.2.2.2 k) ((a.2.2.1 k : ℝ) • bmCovMat a.1 a.2.1) (x k)) :=
  rfl

/-! ### Display -/

/-- `C_o(i, j)`: the Brownian covariance of the tips `i` and `j` in the oriented tree `o`, with the
branch rates `v` read on the clades `K` of the whole tree. -/
noncomputable def bmCovOf (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι))
    (o : OrientedTimeTree ι) (i j : ι) : ℝ :=
  OrientedTimeTree.cladeCov (bmWeight v K) o i j

/-- `C_o`: the matrix of `bmCovOf v K o`. -/
noncomputable def bmMatOf (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι))
    (o : OrientedTimeTree ι) : Matrix ι ι ℝ :=
  fun i j => bmCovOf v K o i j

/-- **The density of `PhyloBM(tree, branchRates, siteRates, rootValues)`**, the tree given by an
oriented tree `o`: at each site the normal density of covariance `σ_k C_o`. -/
@[phylospec_display phyloBM]
theorem phyloBM_density (o : OrientedTimeTree ι) (ho : o.WellFormed)
    (htips : (TimeTree.mk o ho).tips = Finset.univ) (v : Fin (numBranches ι) → PositiveReal)
    (σ : Fin m → PositiveReal) (x₀ : Fin m → ℝ) (x : Fin m → ι → ℝ) :
    (phyloBM (ι := ι) m).dens (⟨TimeTree.mk o ho, htips⟩, v, σ, x₀) x
      = ∏ k, ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, (x k i - x₀ k) * invEntry (bmMatOf v o.clusters o) i j
            * (x k j - x₀ k)) / (2 * σ k))
          / Real.sqrt ((2 * Real.pi * σ k) ^ Fintype.card ι * (bmMatOf v o.clusters o).det)) := by
  show ∏ k, bmSiteDens _ k (x k) = _
  refine Finset.prod_congr rfl fun k _ => ?_
  have hC : bmCovMat ⟨TimeTree.mk o ho, htips⟩ v = bmMatOf v o.clusters o := rfl
  have hpd : (bmMatOf v o.clusters o).PosDef := hC ▸ posDef_bmCovMat _ v
  have hs : (0 : ℝ) < σ k := (σ k).2
  show ENNReal.ofReal (mvnPDFReal (fun _ => x₀ k) ((σ k : ℝ) • bmCovMat ⟨TimeTree.mk o ho, htips⟩ v)
    (x k)) = _
  have hinv : ((σ k : ℝ) • bmMatOf v o.clusters o)⁻¹ = (σ k : ℝ)⁻¹ • (bmMatOf v o.clusters o)⁻¹ := by
    have hu : IsUnit (bmMatOf v o.clusters o).det := isUnit_iff_ne_zero.2 hpd.det_pos.ne'
    refine Matrix.inv_eq_left_inv ?_
    simp [Matrix.nonsing_inv_mul _ hu, smul_smul, hs.ne']
  set M := bmMatOf v o.clusters o
  set c : ℝ := (σ k : ℝ) with hcdef
  have hq : ∑ i, ∑ j, (x k - fun _ => x₀ k : ι → ℝ) i * (c⁻¹ • M⁻¹) i j
      * (x k - fun _ => x₀ k : ι → ℝ) j
      = (∑ i, ∑ j, (x k i - x₀ k) * invEntry M i j * (x k j - x₀ k)) / c := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, invEntry, Pi.sub_apply]
    rw [div_eq_mul_inv]
    ring
  have he : -((∑ i, ∑ j, (x k i - x₀ k) * invEntry M i j * (x k j - x₀ k)) / c) / 2
      = -(∑ i, ∑ j, (x k i - x₀ k) * invEntry M i j * (x k j - x₀ k)) / (2 * c) := by
    rw [neg_div, neg_div, div_div, mul_comm c 2]
  have hd : (2 * Real.pi) ^ Fintype.card ι * (c ^ Fintype.card ι * M.det)
      = (2 * Real.pi * c) ^ Fintype.card ι * M.det := by
    rw [mul_pow]; ring
  rw [hC, mvnPDFReal, quadForm, Matrix.det_smul, hinv, hq, he, hd]

/-- A tip carries no branch of its own below it: its covariances are `0`. -/
@[phylospec_display phyloBM]
theorem phyloBM_leaf (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι)) (i : ι)
    (a : ℝ) (i' j' : ι) : bmCovOf v K (OrientedTimeTree.leaf i a) i' j' = 0 :=
  rfl

/-- **The covariance at a node**: tips on the same side share the branch above that side, of length
`r_C d`, and what they share below it. -/
@[phylospec_display phyloBM]
theorem phyloBM_node (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι)) (u : ℝ)
    (l r : OrientedTimeTree ι) (i j : ι) :
    bmCovOf v K (OrientedTimeTree.node u l r) i j
      = (if i ∈ l.tips ∧ j ∈ l.tips then
            branchRatesOf v K l.tips * (u - l.height) + bmCovOf v K l i j else 0)
        + (if i ∈ r.tips ∧ j ∈ r.tips then
            branchRatesOf v K r.tips * (u - r.height) + bmCovOf v K r i j else 0) :=
  rfl

end Spec

end PhyloLean
