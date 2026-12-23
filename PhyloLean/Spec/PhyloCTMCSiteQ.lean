import PhyloLean.Cites
import PhyloLean.Spec.PhyloCTMCBranchRates

/-!
# `PhyloCTMC` with a rate matrix per site

PhyloSpec's `PhyloCTMC(tree, siteQMatrices, …)` gives every site `k` its own rate matrix `Q_k` and
stationary frequencies `π_k`: the sites evolve independently, the site `k` by Felsenstein's model
with `Q_k`. With the site rates `σ`, the branch rates `r` and the overall rate `μ` the site `k` on
the branch above the clade `C` of duration `d` has the transition matrix `exp(μ σ_k r_C d Q_k)`.

The alignment has the probability `∏_k L_k`, and the likelihoods of the data at a single site sum
to `1` (`sum_rateLik_tipIndicator`), so the probabilities of all the alignments sum to `1`
(`sum_siteQLik`), whatever matrix each site has.

| Object | Meaning |
|---|---|
| `phyloCTMCSiteQ m` | **`PhyloCTMC(tree, siteQMatrices)`** on alignments of `m` sites |
| `phyloCTMCSiteQFull m` | **`PhyloCTMC(tree, siteQMatrices, siteRates, branchRates, rate)`** |

| Theorem | Statement |
|---|---|
| `sum_siteQLik` | for rate matrices and frequencies at every site, and positive branch rates, the probabilities of the alignments sum to `1` |
| `phyloCTMCSiteQ_law_singleton`, `phyloCTMCSiteQFull_law_singleton` | the alignment `x` has the probability `∏_k L_k` |
| `_density`, `_leaf`, `_node` | the display theorems: pruning at the site `k` with `Q_k` |
-/

open MeasureTheory Matrix
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The probability of the alignment `x` with the rate matrix `Q k` and the frequencies `π k` at
the site `k` and the clade rates `ρ`. -/
noncomputable def siteQLik {m : ℕ} (Q : Fin m → Matrix S S ℝ) (π : Fin m → S → ℝ)
    (ρ : Finset ι → ℝ) (x : Fin m → ι → S) (t : TimeTree ι) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ k, TimeTree.rateLik (Q k) (π k) ρ (tipIndicator (x k)) t)

/-- **The probabilities of all the alignments sum to `1`**, for a rate matrix and stationary
frequencies at every site and positive clade rates. -/
theorem sum_siteQLik {m : ℕ} {Q : Fin m → Matrix S S ℝ} (hQ : ∀ k, IsRateMatrix (Q k))
    {π : Fin m → S → ℝ} (hπ0 : ∀ k s, 0 ≤ π k s) (hπ1 : ∀ k, ∑ s, π k s = 1)
    {ρ : Finset ι → ℝ} (hρ : ∀ C, 0 < ρ C) {t : TimeTree ι} (ht : t.tips = Finset.univ) :
    ∑ x : Fin m → ι → S, siteQLik Q π ρ x t = 1 := by
  unfold siteQLik
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.prod_nonneg fun k _ =>
    rateLik_tipIndicator_nonneg (hQ k) (hπ0 k) hρ (x k) t]
  have e : ∑ x : Fin m → ι → S, ∏ k, TimeTree.rateLik (Q k) (π k) ρ (tipIndicator (x k)) t
      = ∏ k : Fin m, ∑ y : ι → S, TimeTree.rateLik (Q k) (π k) ρ (tipIndicator y) t := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [e]
  simp only [fun k => sum_rateLik_tipIndicator (hQ k) (hπ1 k) hρ ht, Finset.prod_const_one,
    ENNReal.ofReal_one]

theorem measurable_siteQLik_param {m : ℕ} {Φ : Type*} [MeasurableSpace Φ]
    {Q : Φ → Fin m → Matrix S S ℝ} (hQ : ∀ k i j, Measurable fun φ => Q φ k i j)
    {π : Φ → Fin m → S → ℝ} (hπ : ∀ k s, Measurable fun φ => π φ k s)
    {ρ : Φ → Finset (Finset ι) → Finset ι → ℝ} (hρ : ∀ K C, Measurable fun φ => ρ φ K C)
    {t : Φ → TimeTree ι} (ht : Measurable t) (x : Fin m → ι → S) :
    Measurable fun φ => siteQLik (Q φ) (π φ) (ρ φ (t φ).clusters) x (t φ) := by
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ => ?_)
  have h := TimeTree.measurable_rateLik_param (Q := fun φ => Q φ k) (hQ k) (π := fun φ => π φ k)
    (hπ k) hρ (tipIndicator (x k))
  have h2 := h.comp (measurable_id.prodMk ht : Measurable fun φ => (φ, t φ))
  exact h2

/-- The rate matrices of a vector of PhyloSpec `QMatrix`es are measurable in it. -/
theorem measurable_siteQ_entry {m : ℕ} {Φ : Type*} [MeasurableSpace Φ] {q : Φ → Fin m → QMatrix S}
    (hq : Measurable q) (k : Fin m) (i j : S) :
    Measurable fun φ => ((q φ k).1.1 : Matrix S S ℝ) i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_fst.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply k).comp hq))))

theorem measurable_siteFreq_entry {m : ℕ} {Φ : Type*} [MeasurableSpace Φ]
    {q : Φ → Fin m → QMatrix S} (hq : Measurable q) (k : Fin m) (s : S) :
    Measurable fun φ => (q φ k).1.2 s :=
  (measurable_pi_apply s).comp (measurable_snd.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply k).comp hq)))

/-! ### `PhyloCTMC(tree, siteQMatrices)` -/

/-- **PhyloSpec's `PhyloCTMC(tree, siteQMatrices)`** on alignments of `m` sites: the site `k`
evolves by Felsenstein's model with its own rate matrix and frequencies. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC" "tree,siteQMatrices" "",
  cites felsenstein1973a felsenstein1981]
noncomputable def phyloCTMCSiteQ (m : ℕ) :
    PSDistribution (FullTree ι × (Fin m → QMatrix S)) (Fin m → ι → S) where
  ref := Measure.count
  dens a x := siteQLik (fun k => ((a.2 k).1.1 : Matrix S S ℝ)) (fun k => (a.2 k).1.2) (fun _ => 1)
    x a.1.1
  measurable_dens := by
    refine measurable_from_prod_countable_left fun x => ?_
    have h := measurable_siteQLik_param (Φ := FullTree ι × (Fin m → QMatrix S))
      (Q := fun a k => ((a.2 k).1.1 : Matrix S S ℝ)) (measurable_siteQ_entry measurable_snd)
      (π := fun a k => (a.2 k).1.2) (measurable_siteFreq_entry measurable_snd)
      (ρ := fun _ _ _ => 1) (fun _ _ => measurable_const)
      (measurable_subtype_coe.comp measurable_fst) x
    exact h
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype]
    exact sum_siteQLik (fun k => (a.2 k).2.1) (fun k => (a.2 k).2.2.1) (fun k => (a.2 k).2.2.2.1)
      (fun _ => one_pos) a.1.2

/-- **Under `PhyloCTMC(tree = t, siteQMatrices = q)` the alignment `x` has probability
`∏_k L(Q_k, π_k, x_k, t)`.** -/
@[phylospec_law phyloCTMCSiteQ
  r"The $m$ sites evolve independently along the tree, the site $k$ by Felsenstein's model with its
    own rate matrix $Q_k$ and stationary frequencies $\pi_k$, the $k$-th entry of `siteQMatrices`:
    along a branch of duration $d$ its transition matrix is $P^{(k)}(d) = e^{d Q_k}$, and its state at
    the root is drawn from $\pi_k$. The probability of the alignment is the product over the sites
    of Felsenstein's likelihoods $\sum_z \pi_{k,z} L_k(o, z)$. Random: the alignment; given: the
    tree and the rate matrices. The number of sites is the length of `siteQMatrices`."
  r"Counting measure on the alignments $S^{m \times n}$: the density is the probability of each
    alignment."
  r"None: at each site the likelihoods of all the data sum to $1$, so the probabilities of all the
    alignments do (`sum_siteQLik`)."]
theorem phyloCTMCSiteQ_law_singleton (m : ℕ) (a : FullTree ι × (Fin m → QMatrix S))
    (x : Fin m → ι → S) :
    (phyloCTMCSiteQ m).law a {x}
      = siteQLik (fun k => ((a.2 k).1.1 : Matrix S S ℝ)) (fun k => (a.2 k).1.2) (fun _ => 1) x
          a.1.1 := by
  rw [PSDistribution.law, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  simp only [phyloCTMCSiteQ, Measure.count_singleton, mul_one]

/-! ### `PhyloCTMC(tree, siteQMatrices, siteRates, branchRates, rate)` -/

/-- The parameters: the tree, the rate matrices, the site rates, the branch rates and the overall
rate. -/
abbrev SiteQParams (ι : Type*) [Fintype ι] [LinearOrder ι] (S : Type*) [Fintype S]
    [DecidableEq S] (m : ℕ) : Type _ :=
  FullTree ι × (Fin m → QMatrix S) × (Fin m → NonNegativeReal) ×
    (Fin (numBranches ι) → PositiveReal) × NonNegativeReal

/-- The rate matrix of the site `k` with the overall and the site rates: `μ σ_k Q_k`. -/
noncomputable def scaledSiteQ {m : ℕ} (a : SiteQParams ι S m) (k : Fin m) : Matrix S S ℝ :=
  ((a.2.2.2.2 : ℝ) * (a.2.2.1 k : ℝ)) • ((a.2.1 k).1.1 : Matrix S S ℝ)

theorem isRateMatrix_scaledSiteQ {m : ℕ} (a : SiteQParams ι S m) (k : Fin m) :
    IsRateMatrix (scaledSiteQ a k) :=
  (a.2.1 k).2.1.smul (mul_nonneg a.2.2.2.2.2 (a.2.2.1 k).2)

/-- **PhyloSpec's `PhyloCTMC(tree, siteQMatrices, siteRates, branchRates, rate)`** on alignments of
`m` sites: the site `k` on the branch above the clade `C` evolves by `μ σ_k r_C Q_k`. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,siteQMatrices,siteRates,branchRates,rate" "",
  cites felsenstein1973a felsenstein1981 yang1994 thorne1998 drummond2006]
noncomputable def phyloCTMCSiteQFull (m : ℕ) :
    PSDistribution (SiteQParams ι S m) (Fin m → ι → S) where
  ref := Measure.count
  dens a x := siteQLik (scaledSiteQ a) (fun k => (a.2.1 k).1.2) (branchRatesOf a.2.2.2.1 a.1.1.clusters)
    x a.1.1
  measurable_dens := by
    refine measurable_from_prod_countable_left fun x => ?_
    set A := SiteQParams ι S m
    have hq : Measurable fun a : A => a.2.1 := measurable_fst.comp measurable_snd
    have hμ : Measurable fun a : A => (a.2.2.2.2 : ℝ) :=
      measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd)))
    have hσ : ∀ k, Measurable fun a : A => (a.2.2.1 k : ℝ) := fun k =>
      measurable_subtype_coe.comp ((measurable_pi_apply k).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have hv : ∀ i, Measurable fun a : A => (a.2.2.2.1 i : ℝ) := fun i =>
      measurable_subtype_coe.comp ((measurable_pi_apply i).comp (measurable_fst.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have hQ : ∀ k i j, Measurable fun a : A => scaledSiteQ a k i j := fun k i j => by
      have h := (hμ.mul (hσ k)).mul (measurable_siteQ_entry hq k i j)
      exact h
    have h := measurable_siteQLik_param (Φ := A) (Q := fun a => scaledSiteQ a) hQ
      (π := fun a k => (a.2.1 k).1.2) (measurable_siteFreq_entry hq)
      (ρ := fun a K => branchRatesOf a.2.2.2.1 K) (fun K C => measurable_vecRates hv K C)
      (measurable_subtype_coe.comp measurable_fst) x
    exact h
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype]
    exact sum_siteQLik (isRateMatrix_scaledSiteQ a) (fun k => (a.2.1 k).2.2.1)
      (fun k => (a.2.1 k).2.2.2.1) (branchRatesOf_pos _ _) a.1.2

/-- **Under `PhyloCTMC(tree = t, siteQMatrices = q, siteRates = σ, branchRates = v, rate = μ)` the
alignment `x` has probability `∏_k L(μ σ_k Q_k, π_k, r, x_k, t)`.** -/
@[phylospec_law phyloCTMCSiteQFull
  r"As `PhyloCTMC(tree, siteQMatrices)`, with the site $k$ on the branch above the clade $C$ (the
    set of tips below the branch) evolving at the rate $\mu \sigma_k r_C$: along that branch, of
    duration $d$, its transition matrix is $P^{(k)}(\mu \sigma_k r_C d) = e^{\mu \sigma_k r_C d Q_k}$,
    with the overall rate $\mu$ (`rate`), the site rate $\sigma_k$ (`siteRates`) and the branch rate
    $r_C$ read from `branchRates` as for `PhyloCTMC(tree, qMatrix, branchRates)`
    (CODEPhylo/phylospec#211). $L_k(o, z)$ is the partial likelihood at the site $k$. Random: the
    alignment; given: the tree, the rate matrices and the rates. The overall and the site rates are
    nonnegative and the branch rates positive."
  r"Counting measure on the alignments $S^{m \times n}$."
  r"None: for any such rates the probabilities of all the alignments sum to $1$
    (`sum_siteQLik`)."]
theorem phyloCTMCSiteQFull_law_singleton (m : ℕ) (a : SiteQParams ι S m) (x : Fin m → ι → S) :
    (phyloCTMCSiteQFull m).law a {x}
      = siteQLik (scaledSiteQ a) (fun k => (a.2.1 k).1.2)
          (branchRatesOf a.2.2.2.1 a.1.1.clusters) x a.1.1 := by
  rw [PSDistribution.law, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  simp only [phyloCTMCSiteQFull, Measure.count_singleton, mul_one]

/-! ### Display -/

/-- `π_{k,z}`: the stationary frequency of the state `z` at the site `k`. -/
noncomputable def siteFreq {m : ℕ} (q : Fin m → QMatrix S) (k : Fin m) (z : S) : ℝ :=
  (q k).1.2 z

/-- `P^{(k)}_{a,b}(t)`: the entry of `exp(t Q_k)`, `Q_k` the rate matrix of the site `k`. -/
noncomputable def siteTransition {m : ℕ} (q : Fin m → QMatrix S) (k : Fin m) (t : ℝ) (a b : S) :
    ℝ :=
  transition ((q k).1.1 : Matrix S S ℝ) t a b

/-- `L_k(o, z)` under `PhyloCTMC(tree, siteQMatrices)`. -/
noncomputable def siteQSiteLik {m : ℕ} (q : Fin m → QMatrix S) (x : Fin m → ι → S) (k : Fin m)
    (o : OrientedTimeTree ι) (z : S) : ℝ :=
  OrientedTimeTree.ratePartial ((q k).1.1 : Matrix S S ℝ) (fun _ => 1) (tipIndicator (x k)) o z

/-- `L_k(o, z)` under `PhyloCTMC(tree, siteQMatrices, siteRates, branchRates, rate)`. -/
noncomputable def siteQFullSiteLik {m : ℕ} (q : Fin m → QMatrix S) (σ : Fin m → NonNegativeReal)
    (v : Fin (numBranches ι) → PositiveReal) (μ : NonNegativeReal) (K : Finset (Finset ι))
    (x : Fin m → ι → S) (k : Fin m) (o : OrientedTimeTree ι) (z : S) : ℝ :=
  OrientedTimeTree.ratePartial (((μ : ℝ) * (σ k : ℝ)) • ((q k).1.1 : Matrix S S ℝ))
    (branchRatesOf v K) (tipIndicator (x k)) o z

/-- **The density of `PhyloCTMC(tree, siteQMatrices)`**, the tree given by an oriented tree `o`. -/
@[phylospec_display phyloCTMCSiteQ]
theorem phyloCTMCSiteQ_density (m : ℕ) (o : OrientedTimeTree ι) (ho : o.WellFormed)
    (htips : (TimeTree.mk o ho).tips = Finset.univ) (q : Fin m → QMatrix S) (x : Fin m → ι → S) :
    (phyloCTMCSiteQ (ι := ι) (S := S) m).dens (⟨TimeTree.mk o ho, htips⟩, q) x
      = ENNReal.ofReal (∏ k, ∑ z, siteFreq q k z * siteQSiteLik q x k o z) := rfl

/-- At a tip, the partial likelihood is `1` at the observed state and `0` elsewhere. -/
@[phylospec_display phyloCTMCSiteQ]
theorem phyloCTMCSiteQ_leaf {m : ℕ} (q : Fin m → QMatrix S) (x : Fin m → ι → S) (k : Fin m)
    (i : ι) (a : ℝ) (z : S) :
    siteQSiteLik q x k (OrientedTimeTree.leaf i a) z = if z = x k i then 1 else 0 :=
  rfl

/-- **Pruning at the site `k` with its own rate matrix**: a branch of duration `d` has the
transition matrix `P^{(k)}(d)`. -/
@[phylospec_display phyloCTMCSiteQ]
theorem phyloCTMCSiteQ_node {m : ℕ} (q : Fin m → QMatrix S) (x : Fin m → ι → S) (k : Fin m)
    (u : ℝ) (l r : OrientedTimeTree ι) (z : S) :
    siteQSiteLik q x k (OrientedTimeTree.node u l r) z
      = (∑ z', siteTransition q k (u - l.height) z z' * siteQSiteLik q x k l z') *
        (∑ z', siteTransition q k (u - r.height) z z' * siteQSiteLik q x k r z') := by
  simp only [siteQSiteLik, siteTransition, OrientedTimeTree.ratePartial, one_mul]

/-- **The density of `PhyloCTMC(tree, siteQMatrices, siteRates, branchRates, rate)`**. -/
@[phylospec_display phyloCTMCSiteQFull]
theorem phyloCTMCSiteQFull_density (m : ℕ) (o : OrientedTimeTree ι) (ho : o.WellFormed)
    (htips : (TimeTree.mk o ho).tips = Finset.univ) (q : Fin m → QMatrix S)
    (σ : Fin m → NonNegativeReal) (v : Fin (numBranches ι) → PositiveReal) (μ : NonNegativeReal)
    (x : Fin m → ι → S) :
    (phyloCTMCSiteQFull (ι := ι) (S := S) m).dens (⟨TimeTree.mk o ho, htips⟩, q, σ, v, μ) x
      = ENNReal.ofReal (∏ k, ∑ z, siteFreq q k z * siteQFullSiteLik q σ v μ o.clusters x k o z) :=
  rfl

/-- At a tip, the partial likelihood is `1` at the observed state and `0` elsewhere. -/
@[phylospec_display phyloCTMCSiteQFull]
theorem phyloCTMCSiteQFull_leaf {m : ℕ} (q : Fin m → QMatrix S) (σ : Fin m → NonNegativeReal)
    (v : Fin (numBranches ι) → PositiveReal) (μ : NonNegativeReal) (K : Finset (Finset ι))
    (x : Fin m → ι → S) (k : Fin m) (i : ι) (a : ℝ) (z : S) :
    siteQFullSiteLik q σ v μ K x k (OrientedTimeTree.leaf i a) z = if z = x k i then 1 else 0 :=
  rfl

/-- **Pruning at the site `k` with its own rate matrix and the rates**: the branch above the clade
`C` of duration `d` has the transition matrix `P^{(k)}(μ σ_k r_C d)`. -/
@[phylospec_display phyloCTMCSiteQFull]
theorem phyloCTMCSiteQFull_node {m : ℕ} (q : Fin m → QMatrix S) (σ : Fin m → NonNegativeReal)
    (v : Fin (numBranches ι) → PositiveReal) (μ : NonNegativeReal) (K : Finset (Finset ι))
    (x : Fin m → ι → S) (k : Fin m) (u : ℝ) (l r : OrientedTimeTree ι) (z : S) :
    siteQFullSiteLik q σ v μ K x k (OrientedTimeTree.node u l r) z
      = (∑ z', siteTransition q k
              ((μ : ℝ) * (σ k : ℝ) * (branchRatesOf v K l.tips * (u - l.height))) z z'
            * siteQFullSiteLik q σ v μ K x k l z') *
        (∑ z', siteTransition q k
              ((μ : ℝ) * (σ k : ℝ) * (branchRatesOf v K r.tips * (u - r.height))) z z'
            * siteQFullSiteLik q σ v μ K x k r z') := by
  simp only [siteQFullSiteLik, siteTransition, OrientedTimeTree.ratePartial]
  congr 1 <;> refine Finset.sum_congr rfl fun z' _ => ?_ <;> congr 1 <;>
    exact congrFun (congrFun (transition_smul ((μ : ℝ) * (σ k : ℝ))
      ((q k).1.1 : Matrix S S ℝ) _) z) z'

end PhyloLean.Spec
