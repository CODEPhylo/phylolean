import PhyloLean.Cites
import PhyloLean.Substitution.Posterior
import PhyloLean.Substitution.Clock

/-!
# Rate variation across sites

Sites evolve at different rates: each site draws a rate `r c` with probability `w c`, from finitely
many categories, independently of the other sites, and then evolves under `r c • Q`. The likelihood
of a site is the mixture `∑_c w c * likelihood (r c • Q) π y t`. The discretised gamma model
(Yang 1994) is the case of `K` categories of equal weight whose rates are the means of the
quantile classes of a gamma law of mean one; a proportion `p` of invariant sites is a category of
rate `0`, whose likelihood is `∑_s π s ∏_i y i s`: the same state at every tip.

| Object | Meaning |
|---|---|
| `mixLik w r Q π y t` | `∑_c w c * likelihood (r c • Q) π y t`, on time-trees |
| `mixSeqLik w r Q π x t` | the likelihood of an alignment `x` of independent sites under the mixture |
| `IsRateMixture w r` | `w ≥ 0`, `∑ w = 1`, `r ≥ 0`, `∑ w r = 1`: a law of rates of mean one |

| Theorem | Statement |
|---|---|
| `IsRateMatrix.smul` | a nonnegative multiple of a rate matrix is a rate matrix |
| `partialLik_zero`, `likelihood_zero` | **at rate `0` nothing changes**: the likelihood is `∑_s π s ∏_{i ∈ tips} y i s` |
| `sum_mixLik_tipIndicator`, `sum_mixSeqLik` | **the likelihoods of all the data sum to `1`** under a mixture |
| `mixLik_single` | one category of rate `1` is the model without rate variation |
| `measurable_mixSeqLik` | the likelihood of an alignment under a mixture is measurable in the tree |
| `IsRateMixture.withInvariant` | adding invariant sites with proportion `p < 1`, and rescaling the other rates by `1 / (1 - p)`, keeps the mean rate `1` |
-/

open Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {S : Type*} [Fintype S] [DecidableEq S] {ι : Type*}

/-- A nonnegative multiple of a rate matrix is a rate matrix. -/
theorem IsRateMatrix.smul {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {c : ℝ} (hc : 0 ≤ c) :
    IsRateMatrix (c • Q) where
  nonneg i j hij := by rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hc (hQ.nonneg i j hij)
  sum_eq_zero i := by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hQ.sum_eq_zero i, mul_zero]

/-! ### Sites that do not change -/

namespace OrientedTimeTree

/-- **At rate `0` nothing changes**: the partial likelihood is the product of the tip likelihoods
of the same state. -/
theorem partialLik_zero [DecidableEq ι] (Q : Matrix S S ℝ) (y : ι → S → ℝ) {t : OrientedTimeTree ι}
    (ht : t.WellFormed) (s : S) : partialLik ((0 : ℝ) • Q) y t s = ∏ i ∈ tips t, y i s := by
  induction t with
  | leaf i _ => simp [partialLik, tips]
  | node h l r ihl ihr =>
    obtain ⟨hd, -, -, hwl, hwr⟩ := ht
    have hT : ∀ u, transition ((0 : ℝ) • Q) u = 1 := fun u => by
      rw [transition_smul, zero_mul, transition_zero]
    simp only [partialLik, hT, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ihl hwl, ihr hwr, tips]
    rw [Finset.prod_union hd]

/-- **The likelihood of a site that does not change**: `∑_s π s ∏_{i ∈ tips} y i s`. -/
theorem likelihood_zero [DecidableEq ι] (Q : Matrix S S ℝ) (π : S → ℝ) (y : ι → S → ℝ)
    {t : OrientedTimeTree ι} (ht : t.WellFormed) :
    likelihood ((0 : ℝ) • Q) π y t = ∑ s, π s * ∏ i ∈ tips t, y i s := by
  unfold likelihood
  simp_rw [partialLik_zero Q y ht]

end OrientedTimeTree

namespace TimeTree

variable [DecidableEq ι]

theorem likelihood_zero (Q : Matrix S S ℝ) (π : S → ℝ) (y : ι → S → ℝ) (t : TimeTree ι) :
    likelihood ((0 : ℝ) • Q) π y t = ∑ s, π s * ∏ i ∈ tips t, y i s := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  rw [likelihood_mk, OrientedTimeTree.likelihood_zero Q π y ho]
  rfl

end TimeTree

/-! ### Mixtures of rates -/

/-- Weights and rates of finitely many categories that make a law of rates with mean one. -/
structure IsRateMixture {K : Type*} [Fintype K] (w r : K → ℝ) : Prop where
  weight_nonneg : ∀ c, 0 ≤ w c
  sum_weight : ∑ c, w c = 1
  rate_nonneg : ∀ c, 0 ≤ r c
  mean_rate : ∑ c, w c * r c = 1

variable {K : Type*} [Fintype K] [DecidableEq ι]

/-- **The likelihood of a site under rate variation**: the mixture over the categories. -/
noncomputable def mixLik (w r : K → ℝ) (Q : Matrix S S ℝ) (π : S → ℝ) (y : ι → S → ℝ)
    (t : TimeTree ι) : ℝ :=
  ∑ c, w c * TimeTree.likelihood (r c • Q) π y t

/-- One category of rate `1` is the model without rate variation. -/
theorem mixLik_single (Q : Matrix S S ℝ) (π : S → ℝ) (y : ι → S → ℝ) (t : TimeTree ι) :
    mixLik (fun _ : Unit => (1 : ℝ)) (fun _ => 1) Q π y t = TimeTree.likelihood Q π y t := by
  simp [mixLik]

variable [Fintype ι]

/-- **Under a mixture of rates the likelihoods of all the data at a site sum to `1`**, on a
time-tree with all the tips. -/
theorem sum_mixLik_tipIndicator {w r : K → ℝ} (hw1 : ∑ c, w c = 1) (hr : ∀ c, 0 ≤ r c)
    {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ} (hπ1 : ∑ s, π s = 1) {t : TimeTree ι}
    (ht : t.tips = Finset.univ) :
    ∑ x : ι → S, mixLik w r Q π (tipIndicator x) t = 1 := by
  unfold mixLik
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_likelihood_tipIndicator' (hQ.smul (hr _)) hπ1 ht, mul_one, hw1]

theorem mixLik_tipIndicator_nonneg {w r : K → ℝ} (hw : ∀ c, 0 ≤ w c) (hr : ∀ c, 0 ≤ r c)
    {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ} (hπ0 : ∀ s, 0 ≤ π s) (x : ι → S)
    (t : TimeTree ι) : 0 ≤ mixLik w r Q π (tipIndicator x) t :=
  Finset.sum_nonneg fun c _ =>
    mul_nonneg (hw c) (likelihood_tipIndicator_nonneg (hQ.smul (hr c)) hπ0 x t)

/-- The likelihood of an alignment of independent sites, each with its own draw of the rate. -/
noncomputable def mixSeqLik {m : ℕ} (w r : K → ℝ) (Q : Matrix S S ℝ) (π : S → ℝ)
    (x : Fin m → ι → S) (t : TimeTree ι) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ k, mixLik w r Q π (tipIndicator (x k)) t)

/-- **Under a mixture of rates the likelihoods of all the alignments sum to `1`.** -/
theorem sum_mixSeqLik {m : ℕ} {w r : K → ℝ} (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    (hr : ∀ c, 0 ≤ r c) {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) {t : TimeTree ι} (ht : t.tips = Finset.univ) :
    ∑ x : Fin m → ι → S, mixSeqLik w r Q π x t = 1 := by
  unfold mixSeqLik
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ =>
    Finset.prod_nonneg fun k _ => mixLik_tipIndicator_nonneg hw hr hQ hπ0 (x k) t]
  have e : ∑ x : Fin m → ι → S, ∏ k, mixLik w r Q π (tipIndicator (x k)) t
      = ∏ _k : Fin m, ∑ x : ι → S, mixLik w r Q π (tipIndicator x) t := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [e, sum_mixLik_tipIndicator hw1 hr hQ hπ1 ht, Finset.prod_const_one, ENNReal.ofReal_one]

theorem measurable_mixSeqLik {m : ℕ} (w r : K → ℝ) (Q : Matrix S S ℝ) (π : S → ℝ)
    (x : Fin m → ι → S) : Measurable (mixSeqLik w r Q π x) := by
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ => ?_)
  exact Finset.measurable_sum _ fun c _ =>
    (TimeTree.measurable_likelihood _ π _).const_mul (w c)

/-! ### Invariant sites -/

/-- **Invariant sites.** A proportion `p < 1` of sites at rate `0`, the rest drawn from a mixture of
mean one with every rate scaled by `1 / (1 - p)`, is again a mixture of mean one, on the
categories `Option K` (`none` the invariant sites). -/
@[cites gu1995
  "a proportion of invariant sites combined with gamma rates"]
theorem IsRateMixture.withInvariant {w r : K → ℝ} (h : IsRateMixture w r) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) :
    IsRateMixture (fun c : Option K => c.elim p fun c => (1 - p) * w c)
      (fun c => c.elim 0 fun c => r c / (1 - p)) where
  weight_nonneg c := by
    cases c with
    | none => exact hp0
    | some c => exact mul_nonneg (by linarith) (h.weight_nonneg c)
  sum_weight := by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, ← Finset.mul_sum, h.sum_weight]
    ring
  rate_nonneg c := by
    cases c with
    | none => exact le_rfl
    | some c => exact div_nonneg (h.rate_nonneg c) (by linarith)
  mean_rate := by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, mul_zero, zero_add]
    have hp : (1 - p) ≠ 0 := by linarith
    calc ∑ c, (1 - p) * w c * (r c / (1 - p)) = ∑ c, w c * r c :=
          Finset.sum_congr rfl fun c _ => by field_simp
      _ = 1 := h.mean_rate

end PhyloLean
