import PhyloLean.Substitution.SiteRates
import PhyloLean.Substitution.ParamLik
import PhyloLean.Substitution.DiscreteGamma

/-!
# Integrating out the site rates

PhyloSpec gives every site its own rate: `siteRates` is a random vector, one rate per site, drawn
for example from `DiscreteGammaInv(shape, numCategories, invariantProportion, numSites)`, and
`PhyloCTMC(tree, qMatrix, siteRates)` is the likelihood of the alignment given those rates, the
site `k` evolving under `ρ_k Q` (`ratesLik`). Engines compute instead the mixture likelihood, each
site summed over the rate categories (`mixSeqLik`, `SiteRates.lean`). This file proves that the two
agree: **when the site rates are independent, each drawn from the categories `c` with the
probabilities `w c` and the rates `r c`, integrating them out of the likelihood given the rates
gives the mixture likelihood** (`lintegral_ratesLik`). Independence makes the integral of the
product over the sites the product of the integrals (`lintegral_pi_prod`), and each is the finite
sum over the categories.

The law of one rate is `rateLaw w r`, the weights `w c` at the atoms `r c`; of the vector of `m`
rates, `Measure.pi`. For Yang's discretised gamma with a proportion `p` of invariant sites
(PhyloSpec's `DiscreteGammaInv`) it is `discreteGammaInvLaw α K p m`: equal weights `(1 - p) / K`
at the class means of the gamma law of mean one, scaled by `1 / (1 - p)`, and the weight `p` at
the rate `0` (`isRateMixture_gammaInv`; CODEPhylo/phylospec#192 on the zero rates, which
`Vector<PositiveReal>` excludes). Its atoms depend on the shape `α`, so it has no density with
respect to a reference measure that does not depend on the parameters, and it is not a
`PSDistribution`; it is a measure for each parameter, and the theorem above, with
`isRateMixture_gammaInv`, says what integrating it out of `PhyloCTMC` gives
(`lintegral_ratesLik_discreteGammaInv`).

| Object | Meaning |
|---|---|
| `rateLaw w r` | the law of one site rate: the weight `w c` at the rate `r c` |
| `ratesLik Q π ρ x t` | **the likelihood of the alignment `x` given the site rates `ρ`**: `∏_k L(ρ_k Q, π, x_k, t)` |
| `gammaInvWeights p K`, `gammaInvRates α K p` | the discretised gamma with invariant sites, on `Option (Fin K)` (`none` the invariant class) |
| `discreteGammaInvLaw α K p m` | the law of `m` independent site rates under it |

| Theorem | Statement |
|---|---|
| `lintegral_pi_prod` | under a product law, the integral of a product of functions of the coordinates is the product of the integrals |
| `lintegral_rateLaw`, `isProbabilityMeasure_rateLaw` | integrating against `rateLaw` is the weighted sum over the categories; it is a probability law |
| `sum_ratesLik` | given any nonnegative site rates, the likelihoods of all the alignments sum to `1` |
| `lintegral_ratesLik` | **integrating independent site rates out of `ratesLik` gives `mixSeqLik`** |
| `isRateMixture_gammaInv`, `lintegral_ratesLik_discreteGammaInv` | **the "+Γ+I" model: integrating out rates drawn from `DiscreteGammaInv` gives the mixture likelihood of the "+Γ+I" model** |
-/

open MeasureTheory Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### A product law and a product of functions -/

/-- **Under a product law, the integral of a product of functions of the coordinates is the product
of the integrals.** -/
theorem lintegral_pi_prod {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    ∀ (m : ℕ) (f : Fin m → X → ℝ≥0∞), (∀ k, Measurable (f k)) →
      ∫⁻ x, ∏ k, f k (x k) ∂Measure.pi (fun _ : Fin m => μ) = ∏ k, ∫⁻ y, f k y ∂μ
  | 0, f, _ => by
    simp only [Fin.prod_univ_zero, lintegral_const, one_mul]
    rw [Measure.pi_of_empty]
    simp
  | m + 1, f, hf => by
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
    have hF : Measurable fun p : X × (Fin m → X) => f 0 p.1 * ∏ k, f k.succ (p.2 k) :=
      ((hf 0).comp measurable_fst).mul (Finset.measurable_prod _ fun k _ =>
        (hf k.succ).comp ((measurable_pi_apply k).comp measurable_snd))
    have hrw : ∀ x : Fin (m + 1) → X, ∏ k, f k (x k)
        = (fun p : X × (Fin m → X) => f 0 p.1 * ∏ k, f k.succ (p.2 k))
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0 x) := fun x => by
      rw [Fin.prod_univ_succ]; rfl
    simp_rw [hrw]
    rw [mp.lintegral_comp hF]
    have hg : Measurable fun z : Fin m → X => ∏ k, f k.succ (z k) :=
      Finset.measurable_prod _ fun k _ => (hf k.succ).comp (measurable_pi_apply k)
    rw [lintegral_prod_mul (f := f 0) (g := fun z : Fin m → X => ∏ k, f k.succ (z k))
        (hf 0).aemeasurable hg.aemeasurable,
      lintegral_pi_prod μ m (fun k => f k.succ) fun k => hf k.succ, Fin.prod_univ_succ]

/-! ### The law of a site rate -/

variable {K : Type*} [Fintype K]

/-- The law of one site rate: the rate `r c` with the probability `w c`. -/
noncomputable def rateLaw (w r : K → ℝ) : Measure ℝ≥0 :=
  ∑ c, ENNReal.ofReal (w c) • Measure.dirac (Real.toNNReal (r c))

theorem lintegral_rateLaw (w r : K → ℝ) (f : ℝ≥0 → ℝ≥0∞) :
    ∫⁻ ρ, f ρ ∂rateLaw w r = ∑ c, ENNReal.ofReal (w c) * f (Real.toNNReal (r c)) := by
  rw [rateLaw, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

instance (w r : K → ℝ) : IsFiniteMeasure (rateLaw w r) := by
  constructor
  rw [← setLIntegral_one, Measure.restrict_univ, lintegral_rateLaw]
  exact ENNReal.sum_lt_top.2 fun c _ => by simp

theorem isProbabilityMeasure_rateLaw {w r : K → ℝ} (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1) :
    IsProbabilityMeasure (rateLaw w r) := by
  constructor
  rw [← setLIntegral_one, Measure.restrict_univ, lintegral_rateLaw]
  simp only [mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => hw c, hw1, ENNReal.ofReal_one]

/-! ### The likelihood given the site rates -/

variable {S : Type*} [Fintype S] [DecidableEq S] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The likelihood of an alignment given the site rates**: the site `k` evolves under `ρ_k Q`,
independently of the other sites. -/
noncomputable def ratesLik {m : ℕ} (Q : Matrix S S ℝ) (π : S → ℝ) (ρ : Fin m → ℝ≥0)
    (x : Fin m → ι → S) (t : TimeTree ι) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ k, TimeTree.likelihood ((ρ k : ℝ) • Q) π (tipIndicator (x k)) t)

/-- With every rate `1` it is Felsenstein's likelihood of the alignment. -/
theorem ratesLik_one {m : ℕ} (Q : Matrix S S ℝ) (π : S → ℝ) (x : Fin m → ι → S)
    (t : TimeTree ι) : ratesLik Q π (fun _ => 1) x t = seqLik Q π x t := by
  simp [ratesLik, seqLik, TimeTree.alignmentLik]

theorem ratesLik_eq_prod {m : ℕ} {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ0 : ∀ s, 0 ≤ π s) (ρ : Fin m → ℝ≥0) (x : Fin m → ι → S) (t : TimeTree ι) :
    ratesLik Q π ρ x t
      = ∏ k, ENNReal.ofReal (TimeTree.likelihood ((ρ k : ℝ) • Q) π (tipIndicator (x k)) t) :=
  ENNReal.ofReal_prod_of_nonneg fun k _ =>
    likelihood_tipIndicator_nonneg (hQ.smul (ρ k).2) hπ0 (x k) t

/-- **Given any nonnegative site rates, the likelihoods of all the alignments sum to `1`.** -/
theorem sum_ratesLik {m : ℕ} {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (ρ : Fin m → ℝ≥0) {t : TimeTree ι}
    (ht : t.tips = Finset.univ) : ∑ x : Fin m → ι → S, ratesLik Q π ρ x t = 1 := by
  unfold ratesLik
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.prod_nonneg fun k _ =>
    likelihood_tipIndicator_nonneg (hQ.smul (ρ k).2) hπ0 (x k) t]
  have e : ∑ x : Fin m → ι → S, ∏ k, TimeTree.likelihood ((ρ k : ℝ) • Q) π (tipIndicator (x k)) t
      = ∏ k : Fin m, ∑ y : ι → S, TimeTree.likelihood ((ρ k : ℝ) • Q) π (tipIndicator y) t := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h1 : ∀ k : Fin m,
      ∑ y : ι → S, TimeTree.likelihood ((ρ k : ℝ) • Q) π (tipIndicator y) t = 1 := fun k =>
    sum_likelihood_tipIndicator' (hQ.smul (ρ k).2) hπ1 ht
  rw [e]
  simp only [h1, Finset.prod_const_one, ENNReal.ofReal_one]

theorem measurable_likelihood_rate (Q : Matrix S S ℝ) (π : S → ℝ) (y : ι → S → ℝ)
    (t : TimeTree ι) : Measurable fun ρ : ℝ≥0 => TimeTree.likelihood ((ρ : ℝ) • Q) π y t := by
  have hQ : ∀ i j, Measurable fun ρ : ℝ≥0 => ((ρ : ℝ) • Q) i j := fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact measurable_coe_nnreal_real.mul_const (Q i j)
  have h : Measurable fun z : ℝ≥0 × TimeTree ι => TimeTree.likelihood ((z.1 : ℝ) • Q) π y z.2 :=
    TimeTree.measurable_likelihood_param (Q := fun ρ : ℝ≥0 => (ρ : ℝ) • Q) hQ
      (π := fun _ : ℝ≥0 => π) (fun _ => measurable_const) y
  have h2 := h.comp (measurable_id.prodMk measurable_const : Measurable fun ρ : ℝ≥0 => (ρ, t))
  simp only [Function.comp_def] at h2
  exact h2

/-- **Integrating out the site rates gives the mixture likelihood**: with the site rates
independent, each from `rateLaw w r`, a mixture of nonnegative rates, the integral of the
likelihood given the rates is the likelihood under the mixture, `mixSeqLik`. -/
theorem lintegral_ratesLik {m : ℕ} {w r : K → ℝ} (hw : ∀ c, 0 ≤ w c)
    (hr : ∀ c, 0 ≤ r c) {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ0 : ∀ s, 0 ≤ π s) (x : Fin m → ι → S) (t : TimeTree ι) :
    ∫⁻ ρ, ratesLik Q π ρ x t ∂Measure.pi (fun _ : Fin m => rateLaw w r)
      = mixSeqLik w r Q π x t := by
  simp_rw [ratesLik_eq_prod hQ hπ0]
  rw [lintegral_pi_prod (rateLaw w r) m
    (fun k ρ => ENNReal.ofReal (TimeTree.likelihood ((ρ : ℝ) • Q) π (tipIndicator (x k)) t))
    fun k => ENNReal.measurable_ofReal.comp (measurable_likelihood_rate Q π _ t)]
  unfold mixSeqLik
  rw [ENNReal.ofReal_prod_of_nonneg (f := fun k => mixLik w r Q π (tipIndicator (x k)) t)
    fun k _ => mixLik_tipIndicator_nonneg hw hr hQ hπ0 (x k) t]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [lintegral_rateLaw, mixLik, ENNReal.ofReal_sum_of_nonneg fun c _ =>
    mul_nonneg (hw c) (likelihood_tipIndicator_nonneg (hQ.smul (hr c)) hπ0 (x k) t)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Real.coe_toNNReal _ (hr c), ENNReal.ofReal_mul (hw c)]

/-! ### The discretised gamma with invariant sites -/

/-- The weights of the discretised gamma with a proportion `p` of invariant sites: `p` for the
invariant class `none`, `(1 - p) / K` for each gamma class. -/
noncomputable def gammaInvWeights (p : ℝ) (K : ℕ) : Option (Fin K) → ℝ :=
  fun c => c.elim p fun _ => (1 - p) * ((1 : ℝ) / K)

/-- The rates of the discretised gamma with a proportion `p` of invariant sites: `0` for the
invariant class, the class means of the gamma law of mean one scaled by `1 / (1 - p)` for the
others, so that the mean rate is `1`. -/
noncomputable def gammaInvRates (α : ℝ) (K : ℕ) (p : ℝ) : Option (Fin K) → ℝ :=
  fun c => c.elim 0 fun c => gammaRates α K c / (1 - p)

/-- The "+Γ+I" model is a mixture of rates of mean one. -/
theorem isRateMixture_gammaInv {α : ℝ} (hα : 0 < α) {K : ℕ} (hK : 0 < K) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) : IsRateMixture (gammaInvWeights p K) (gammaInvRates α K p) :=
  (isRateMixture_gammaRates hα hK).withInvariant hp0 hp1

/-- **PhyloSpec's `DiscreteGammaInv(shape = α, numCategories = K, invariantProportion = p,
numSites = m)`**: `m` independent site rates, each from the "+Γ+I" mixture. -/
noncomputable def discreteGammaInvLaw (α : ℝ) (K : ℕ) (p : ℝ) (m : ℕ) : Measure (Fin m → ℝ≥0) :=
  Measure.pi fun _ => rateLaw (gammaInvWeights p K) (gammaInvRates α K p)

theorem isProbabilityMeasure_discreteGammaInvLaw {α : ℝ} (hα : 0 < α) {K : ℕ} (hK : 0 < K)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (m : ℕ) :
    IsProbabilityMeasure (discreteGammaInvLaw α K p m) := by
  have h := isRateMixture_gammaInv hα hK hp0 hp1
  have := isProbabilityMeasure_rateLaw (r := gammaInvRates α K p) h.weight_nonneg h.sum_weight
  unfold discreteGammaInvLaw
  infer_instance

/-- **Integrating out site rates drawn from `DiscreteGammaInv` gives the "+Γ+I" mixture
likelihood.** -/
theorem lintegral_ratesLik_discreteGammaInv {α : ℝ} (hα : 0 < α) {K : ℕ}
    (hK : 0 < K) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {m : ℕ} {Q : Matrix S S ℝ}
    (hQ : IsRateMatrix Q) {π : S → ℝ} (hπ0 : ∀ s, 0 ≤ π s) (x : Fin m → ι → S)
    (t : TimeTree ι) :
    ∫⁻ ρ, ratesLik Q π ρ x t ∂discreteGammaInvLaw α K p m
      = mixSeqLik (gammaInvWeights p K) (gammaInvRates α K p) Q π x t := by
  have h := isRateMixture_gammaInv hα hK hp0 hp1
  exact lintegral_ratesLik h.weight_nonneg h.rate_nonneg hQ hπ0 x t

end PhyloLean
