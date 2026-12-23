import PhyloLean.Cites
import PhyloLean.Spec.PhyloCTMCRates
import PhyloLean.Substitution.BranchRates

/-!
# `PhyloCTMC` with branch rates

PhyloSpec's `PhyloCTMC(tree, qMatrix, branchRates)` multiplies the duration of each branch by its
rate, and `PhyloCTMC(tree, qMatrix, siteRates, branchRates)` multiplies by the rate of the site as
well. The rates are a vector of `tree.numBranches = 2n - 2` positive entries, and the entry at
position `i` belongs to the `i`-th clade of the tree, ordered by size and then
colexicographically, by the order of the taxa (`cladeIndex`, `Substitution/BranchRates.lean`;
CODEPhylo/phylospec#211, where PhyloSpec leaves the order open). The root clade comes last, so the
branches take the positions `0, …, 2n - 3`, one each (`cladeIndex_lt_iff`, `cladeIndex_injOn`).

The rates are positive (PhyloSpec: `Vector<Real>`, and `StrictClock`, `RelaxedClock` generate
`Vector<PositiveReal>`). A negative rate gives a transition matrix that is not stochastic; a zero
rate gives a well-defined law, but is excluded here since the rescaled tree would not be well
formed.

| Object | Meaning |
|---|---|
| `phyloCTMCBranch m` | **`PhyloCTMC(tree, qMatrix, branchRates)`** on alignments of `m` sites |
| `phyloCTMCSiteBranch m` | **`PhyloCTMC(tree, qMatrix, siteRates, branchRates)`** |
| `branchSiteLik`, `siteBranchLik` | the partial likelihoods at a site, for the display theorems |

| Theorem | Statement |
|---|---|
| `phyloCTMCBranch_law_singleton`, `phyloCTMCSiteBranch_law_singleton` | the alignment `x` has probability the product over the sites of the likelihood given the rates |
| `phyloCTMCBranch_const` | with every branch rate `μ` it is `PhyloCTMC(tree, μ Q)` |
| `_density`, `_leaf`, `_node` | the display theorems: pruning with the branch above the clade `C` scaled by `r_C` |
-/

open MeasureTheory Matrix
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The number of branches of a rooted binary tree on all the taxa. -/
abbrev numBranches (ι : Type*) [Fintype ι] : ℕ := 2 * Fintype.card ι - 2

/-- The clade rates of a tree with the clades `K`, read from a vector of positive rates. -/
noncomputable def branchRatesOf (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι)) :
    Finset ι → ℝ :=
  vecRates (fun i => (v i : ℝ)) K

theorem branchRatesOf_pos (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι))
    (C : Finset ι) : 0 < branchRatesOf v K C :=
  vecRates_pos (fun i => (v i).2) K C

/-- **A branch has a position in the vector**: a clade of a tree on all the taxa other than the
root clade has a position below `2n - 2`. -/
theorem branchIndex_lt {t : TimeTree ι} (ht : t.tips = Finset.univ) {C : Finset ι}
    (hC : C ∈ t.clusters) (hne : C ≠ t.tips) : cladeIndex t.clusters C < numBranches ι := by
  have hcard : t.clusters.card = numBranches ι + 1 := by
    have h1 := TimeTree.card_clusters t
    have h2 := TimeTree.card_tips t
    rw [ht, Finset.card_univ] at h2
    have := Fintype.card_pos (α := ι)
    unfold numBranches
    omega
  have h := (cladeIndex_lt_iff (TimeTree.tips_mem_clusters t)
    (fun D hD => TimeTree.subset_tips_of_mem_clusters hD) hC).2 hne
  omega

/-- The density of `PhyloCTMC(tree, qMatrix, siteRates, branchRates)`, with the site rates `σ`. -/
noncomputable def siteBranchLik {m : ℕ} (Q : Matrix S S ℝ) (π : S → ℝ) (σ : Fin m → ℝ)
    (v : Fin (numBranches ι) → PositiveReal) (x : Fin m → ι → S) (t : TimeTree ι) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ k, TimeTree.rateLik ((σ k) • Q) π (branchRatesOf v t.clusters)
    (tipIndicator (x k)) t)

theorem siteBranchLik_eq_prod {m : ℕ} {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ0 : ∀ s, 0 ≤ π s) {σ : Fin m → ℝ} (hσ : ∀ k, 0 ≤ σ k)
    (v : Fin (numBranches ι) → PositiveReal) (x : Fin m → ι → S) (t : TimeTree ι) :
    siteBranchLik Q π σ v x t = ∏ k, ENNReal.ofReal (TimeTree.rateLik ((σ k) • Q) π
      (branchRatesOf v t.clusters) (tipIndicator (x k)) t) :=
  ENNReal.ofReal_prod_of_nonneg fun k _ =>
    rateLik_tipIndicator_nonneg (hQ.smul (hσ k)) hπ0 (branchRatesOf_pos v _) (x k) t

theorem sum_siteBranchLik {m : ℕ} {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) {σ : Fin m → ℝ} (hσ : ∀ k, 0 ≤ σ k)
    (v : Fin (numBranches ι) → PositiveReal) {t : TimeTree ι} (ht : t.tips = Finset.univ) :
    ∑ x : Fin m → ι → S, siteBranchLik Q π σ v x t = 1 := by
  unfold siteBranchLik
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.prod_nonneg fun k _ =>
    rateLik_tipIndicator_nonneg (hQ.smul (hσ k)) hπ0 (branchRatesOf_pos v _) (x k) t]
  have e : ∑ x : Fin m → ι → S, ∏ k, TimeTree.rateLik ((σ k) • Q) π (branchRatesOf v t.clusters)
        (tipIndicator (x k)) t
      = ∏ k : Fin m, ∑ y : ι → S, TimeTree.rateLik ((σ k) • Q) π (branchRatesOf v t.clusters)
        (tipIndicator y) t := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h1 : ∀ k : Fin m, ∑ y : ι → S, TimeTree.rateLik ((σ k) • Q) π
      (branchRatesOf v t.clusters) (tipIndicator y) t = 1 := fun k =>
    sum_rateLik_tipIndicator (hQ.smul (hσ k)) hπ1 (branchRatesOf_pos v _) ht
  rw [e]
  simp only [h1, Finset.prod_const_one, ENNReal.ofReal_one]

theorem measurable_siteBranchLik_param {m : ℕ} {Φ : Type*} [MeasurableSpace Φ]
    {Q : Φ → Matrix S S ℝ} (hQ : ∀ i j, Measurable fun φ => Q φ i j) {π : Φ → S → ℝ}
    (hπ : ∀ s, Measurable fun φ => π φ s) {σ : Φ → Fin m → ℝ} (hσ : ∀ k, Measurable fun φ => σ φ k)
    {v : Φ → Fin (numBranches ι) → PositiveReal} (hv : ∀ i, Measurable fun φ => (v φ i : ℝ))
    {t : Φ → TimeTree ι} (ht : Measurable t) (x : Fin m → ι → S) :
    Measurable fun φ => siteBranchLik (Q φ) (π φ) (σ φ) (v φ) x (t φ) := by
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ => ?_)
  have hQk : ∀ i j, Measurable fun φ => ((σ φ k) • Q φ) i j := fun i j =>
    (hσ k).mul (hQ i j)
  have h := TimeTree.measurable_rateLik_param hQk hπ
    (ρ := fun φ K => branchRatesOf (v φ) K) (fun K C => measurable_vecRates hv K C)
    (tipIndicator (x k))
  have h2 := h.comp (measurable_id.prodMk ht : Measurable fun φ => (φ, t φ))
  simp only [Function.comp_def] at h2
  exact h2

/-! ### `PhyloCTMC(tree, qMatrix, siteRates, branchRates)` -/

/-- The parameters: the tree, the rate matrix, the site rates and the branch rates. -/
abbrev SiteBranchParams (ι : Type*) [Fintype ι] [LinearOrder ι] (S : Type*) [Fintype S]
    [DecidableEq S] (m : ℕ) : Type _ :=
  FullTree ι × QMatrix S × (Fin m → NonNegativeReal) × (Fin (numBranches ι) → PositiveReal)

theorem measurable_siteBranchDens (m : ℕ) :
    Measurable (Function.uncurry fun (a : SiteBranchParams ι S m) (x : Fin m → ι → S) =>
      siteBranchLik (a.2.1.1.1 : Matrix S S ℝ) a.2.1.1.2 (fun k => (a.2.2.1 k : ℝ)) a.2.2.2 x
        a.1.1) := by
  refine measurable_from_prod_countable_left fun x => ?_
  set A := SiteBranchParams ι S m
  have hp : Measurable fun a : A => (a.2.1 : (S → S → ℝ) × (S → ℝ)) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  exact measurable_siteBranchLik_param
    (fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_fst.comp hp)))
    (fun b => (measurable_pi_apply b).comp (measurable_snd.comp hp))
    (fun k => measurable_subtype_coe.comp ((measurable_pi_apply k).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    (fun i => measurable_subtype_coe.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    (measurable_subtype_coe.comp measurable_fst) x

/-- **PhyloSpec's `PhyloCTMC(tree, qMatrix, siteRates, branchRates)`** on alignments of `m` sites:
the site `k` on the branch above the clade `C` evolves at the rate `σ_k r_C`. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC" "tree,qMatrix,siteRates,branchRates"
  "numSites",
  cites felsenstein1973a felsenstein1981 yang1994 thorne1998 drummond2006]
noncomputable def phyloCTMCSiteBranch (m : ℕ) :
    PSDistribution (SiteBranchParams ι S m) (Fin m → ι → S) where
  ref := Measure.count
  dens a x := siteBranchLik (a.2.1.1.1 : Matrix S S ℝ) a.2.1.1.2 (fun k => (a.2.2.1 k : ℝ))
    a.2.2.2 x a.1.1
  measurable_dens := measurable_siteBranchDens m
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype]
    exact sum_siteBranchLik a.2.1.2.1 a.2.1.2.2.1 a.2.1.2.2.2.1 (fun k => (a.2.2.1 k).2) _ a.1.2

/-- **Under `PhyloCTMC(tree = t, qMatrix = Q, siteRates = σ, branchRates = v)` the alignment `x`
has probability `∏_k L(σ_k Q, r, x_k, t)`**, `r` the clade rates read from `v`. -/
@[phylospec_law phyloCTMCSiteBranch
  r"As for `PhyloCTMC(tree, qMatrix)`, with the site $k$ on the branch above the clade $C$ (the set
    of tips below the branch) evolving at the rate $\sigma_k r_C$: along that branch, of duration
    $d$, its transition matrix is $P(\sigma_k r_C d) = e^{\sigma_k r_C d Q}$. $L_k(o, z)$ is the
    partial likelihood at the site $k$. The branch rates are the vector `branchRates` of
    $2n - 2$ entries, the entry at position $i$ the rate of the $i$-th clade of the tree ordered
    by size and then colexicographically by the order of the taxa (the root clade, the largest,
    comes last and has no branch); PhyloSpec does not fix this order (CODEPhylo/phylospec#211).
    Random: the alignment; given: the tree, $Q$ and the rates. The site rates are nonnegative and
    the branch rates positive."
  r"Counting measure on the alignments $S^{m \times n}$: the density is the probability of each
    alignment."
  r"None: for any such rates the likelihoods of all the alignments sum to $1$
    (`sum_siteBranchLik`)."]
theorem phyloCTMCSiteBranch_law_singleton (m : ℕ) (a : SiteBranchParams ι S m)
    (x : Fin m → ι → S) :
    (phyloCTMCSiteBranch m).law a {x}
      = siteBranchLik (a.2.1.1.1 : Matrix S S ℝ) a.2.1.1.2 (fun k => (a.2.2.1 k : ℝ)) a.2.2.2 x
          a.1.1 := by
  rw [PSDistribution.law, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  simp only [phyloCTMCSiteBranch, Measure.count_singleton, mul_one]

/-! ### `PhyloCTMC(tree, qMatrix, branchRates)` -/

/-- The parameters: the tree, the rate matrix and the branch rates. -/
abbrev BranchParams (ι : Type*) [Fintype ι] [LinearOrder ι] (S : Type*) [Fintype S]
    [DecidableEq S] : Type _ :=
  FullTree ι × QMatrix S × (Fin (numBranches ι) → PositiveReal)

/-- **PhyloSpec's `PhyloCTMC(tree, qMatrix, branchRates)`** on alignments of `m` sites: the branch
above the clade `C` evolves at the rate `r_C`. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC" "tree,qMatrix,branchRates" "numSites",
  cites felsenstein1973a felsenstein1981 thorne1998 drummond2006]
noncomputable def phyloCTMCBranch (m : ℕ) :
    PSDistribution (BranchParams ι S) (Fin m → ι → S) where
  ref := Measure.count
  dens a x := siteBranchLik (a.2.1.1.1 : Matrix S S ℝ) a.2.1.1.2 (fun _ => 1) a.2.2 x a.1.1
  measurable_dens := by
    refine measurable_from_prod_countable_left fun x => ?_
    have hp : Measurable fun a : BranchParams ι S => (a.2.1 : (S → S → ℝ) × (S → ℝ)) :=
      measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
    exact measurable_siteBranchLik_param
      (fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (measurable_fst.comp hp)))
      (fun b => (measurable_pi_apply b).comp (measurable_snd.comp hp))
      (fun _ => measurable_const)
      (fun i => measurable_subtype_coe.comp ((measurable_pi_apply i).comp
        (measurable_snd.comp measurable_snd)))
      (measurable_subtype_coe.comp measurable_fst) x
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype]
    exact sum_siteBranchLik a.2.1.2.1 a.2.1.2.2.1 a.2.1.2.2.2.1 (fun _ => zero_le_one) _ a.1.2

/-- **Under `PhyloCTMC(tree = t, qMatrix = Q, branchRates = v)` the alignment `x` has probability
`∏_k L(Q, r, x_k, t)`**, `r` the clade rates read from `v`. -/
@[phylospec_law phyloCTMCBranch
  r"As for `PhyloCTMC(tree, qMatrix)`, with the branch above the clade $C$ (the set of tips below
    the branch) evolving at the rate $r_C$: along that branch, of duration $d$, the transition
    matrix is $P(r_C d) = e^{r_C d Q}$. $L_k(o, z)$ is the partial likelihood at the site $k$. The
    rates are the vector `branchRates` of $2n - 2$ entries, the entry at position $i$ the rate of
    the $i$-th clade of the tree ordered by size and then colexicographically by the order of the
    taxa (the root clade, the largest, comes last and has no branch); PhyloSpec does not fix this
    order (CODEPhylo/phylospec#211). Random: the alignment; given: the tree, $Q$ and the rates,
    which are positive. With every rate $\mu$ it is `PhyloCTMC(tree, μ Q)`."
  r"Counting measure on the alignments $S^{m \times n}$: the density is the probability of each
    alignment."
  r"None: for any positive rates the likelihoods of all the alignments sum to $1$
    (`sum_siteBranchLik`)."]
theorem phyloCTMCBranch_law_singleton (m : ℕ) (a : BranchParams ι S) (x : Fin m → ι → S) :
    (phyloCTMCBranch m).law a {x}
      = siteBranchLik (a.2.1.1.1 : Matrix S S ℝ) a.2.1.1.2 (fun _ => 1) a.2.2 x a.1.1 := by
  rw [PSDistribution.law, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  simp only [phyloCTMCBranch, Measure.count_singleton, mul_one]

/-- **With every branch rate `μ` it is Felsenstein's likelihood under `μ Q`.** -/
theorem phyloCTMCBranch_const (m : ℕ) (t : FullTree ι) (Q : QMatrix S) (μ : PositiveReal)
    (x : Fin m → ι → S) :
    (phyloCTMCBranch m).dens (t, Q, fun _ => μ) x
      = seqLik ((μ : ℝ) • (Q.1.1 : Matrix S S ℝ)) Q.1.2 x t.1 := by
  have hb : ∀ C ∈ t.1.clusters, C ≠ t.1.tips →
      branchRatesOf (fun _ : Fin (numBranches ι) => μ) t.1.clusters C = (μ : ℝ) := fun C hC hne => by
    unfold branchRatesOf vecRates
    rw [dite_eq_left (branchIndex_lt t.2 hC hne)]
  show siteBranchLik _ _ _ _ x _ = _
  unfold siteBranchLik seqLik TimeTree.alignmentLik
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have e1 : ((1 : ℝ) • (Q.1.1 : Matrix S S ℝ)) = (Q.1.1 : Matrix S S ℝ) := one_smul ℝ _
  have e2 := TimeTree.rateLik_congr (Q.1.1 : Matrix S S ℝ) Q.1.2 (tipIndicator (x k)) t.1 hb
  rw [TimeTree.rateLik_const (Q.1.1 : Matrix S S ℝ) Q.1.2 (μ : ℝ)] at e2
  exact (congrArg (fun M : Matrix S S ℝ => TimeTree.rateLik M Q.1.2
    (branchRatesOf (fun _ => μ) t.1.clusters) (tipIndicator (x k)) t.1) e1).trans e2

/-! ### Display -/

/-- `L_k(o, z)` under `PhyloCTMC(tree, qMatrix, branchRates)`: the partial likelihood at the site
`k` with the branch above the clade `C` scaled by `r_C`, the clades `K` those of the whole tree. -/
noncomputable def branchSiteLik {m : ℕ} (Q : Matrix S S ℝ) (v : Fin (numBranches ι) → PositiveReal)
    (K : Finset (Finset ι)) (x : Fin m → ι → S) (k : Fin m) (o : OrientedTimeTree ι) (z : S) : ℝ :=
  OrientedTimeTree.ratePartial Q (branchRatesOf v K) (tipIndicator (x k)) o z

/-- `L_k(o, z)` under `PhyloCTMC(tree, qMatrix, siteRates, branchRates)`. -/
noncomputable def siteBranchSiteLik {m : ℕ} (Q : Matrix S S ℝ) (σ : Fin m → NonNegativeReal)
    (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι)) (x : Fin m → ι → S)
    (k : Fin m) (o : OrientedTimeTree ι) (z : S) : ℝ :=
  OrientedTimeTree.ratePartial (((σ k : NonNegativeReal) : ℝ) • Q) (branchRatesOf v K)
    (tipIndicator (x k)) o z


/-- **The density of `PhyloCTMC(tree, qMatrix, branchRates)`**, the tree given by an oriented
tree `o`. -/
@[phylospec_display phyloCTMCBranch]
theorem phyloCTMCBranch_density (m : ℕ) (o : OrientedTimeTree ι) (ho : o.WellFormed)
    (htips : (TimeTree.mk o ho).tips = Finset.univ) (Q : S → S → ℝ) (π : S → ℝ)
    (hQ : IsRateMatrix (Q : Matrix S S ℝ) ∧ (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧
      π ᵥ* (Q : Matrix S S ℝ) = 0)
    (v : Fin (numBranches ι) → PositiveReal) (x : Fin m → ι → S) :
    (phyloCTMCBranch (ι := ι) (S := S) m).dens (⟨TimeTree.mk o ho, htips⟩, ⟨(Q, π), hQ⟩, v) x
      = ENNReal.ofReal (∏ k, ∑ z, π z * branchSiteLik Q v o.clusters x k o z) := by
  show ENNReal.ofReal _ = _
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have e1 : ((1 : ℝ) • (Q : Matrix S S ℝ)) = (Q : Matrix S S ℝ) := one_smul ℝ _
  exact congrArg (fun M : Matrix S S ℝ => TimeTree.rateLik M π (branchRatesOf v o.clusters)
    (tipIndicator (x k)) (TimeTree.mk o ho)) e1

/-- At a tip, the partial likelihood is `1` at the observed state and `0` elsewhere. -/
@[phylospec_display phyloCTMCBranch]
theorem phyloCTMCBranch_leaf {m : ℕ} (Q : S → S → ℝ) (v : Fin (numBranches ι) → PositiveReal)
    (K : Finset (Finset ι)) (x : Fin m → ι → S) (k : Fin m) (i : ι) (a : ℝ) (z : S) :
    branchSiteLik (Q : Matrix S S ℝ) v K x k (OrientedTimeTree.leaf i a) z
      = if z = x k i then 1 else 0 :=
  rfl

/-- **Pruning with branch rates**: the branch above the clade `C` of duration `d` has the
transition matrix `P(r_C d)`. -/
@[phylospec_display phyloCTMCBranch]
theorem phyloCTMCBranch_node {m : ℕ} (Q : S → S → ℝ) (v : Fin (numBranches ι) → PositiveReal)
    (K : Finset (Finset ι)) (x : Fin m → ι → S) (k : Fin m) (u : ℝ) (l r : OrientedTimeTree ι)
    (z : S) :
    branchSiteLik (Q : Matrix S S ℝ) v K x k (OrientedTimeTree.node u l r) z
      = (∑ z', transition (Q : Matrix S S ℝ) (branchRatesOf v K l.tips * (u - l.height)) z z'
            * branchSiteLik Q v K x k l z') *
        (∑ z', transition (Q : Matrix S S ℝ) (branchRatesOf v K r.tips * (u - r.height)) z z'
            * branchSiteLik Q v K x k r z') :=
  rfl

/-- **The density of `PhyloCTMC(tree, qMatrix, siteRates, branchRates)`**. -/
@[phylospec_display phyloCTMCSiteBranch]
theorem phyloCTMCSiteBranch_density (m : ℕ) (o : OrientedTimeTree ι) (ho : o.WellFormed)
    (htips : (TimeTree.mk o ho).tips = Finset.univ) (Q : S → S → ℝ) (π : S → ℝ)
    (hQ : IsRateMatrix (Q : Matrix S S ℝ) ∧ (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧
      π ᵥ* (Q : Matrix S S ℝ) = 0)
    (σ : Fin m → NonNegativeReal) (v : Fin (numBranches ι) → PositiveReal) (x : Fin m → ι → S) :
    (phyloCTMCSiteBranch (ι := ι) (S := S) m).dens
        (⟨TimeTree.mk o ho, htips⟩, ⟨(Q, π), hQ⟩, σ, v) x
      = ENNReal.ofReal (∏ k, ∑ z, π z * siteBranchSiteLik Q σ v o.clusters x k o z) := rfl

/-- At a tip, the partial likelihood is `1` at the observed state and `0` elsewhere. -/
@[phylospec_display phyloCTMCSiteBranch]
theorem phyloCTMCSiteBranch_leaf {m : ℕ} (Q : S → S → ℝ) (σ : Fin m → NonNegativeReal)
    (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι)) (x : Fin m → ι → S)
    (k : Fin m) (i : ι) (a : ℝ) (z : S) :
    siteBranchSiteLik (Q : Matrix S S ℝ) σ v K x k (OrientedTimeTree.leaf i a) z
      = if z = x k i then 1 else 0 :=
  rfl

/-- **Pruning with site and branch rates**: the site `k` on the branch above the clade `C` of
duration `d` has the transition matrix `P(σ_k r_C d)`. -/
@[phylospec_display phyloCTMCSiteBranch]
theorem phyloCTMCSiteBranch_node {m : ℕ} (Q : S → S → ℝ) (σ : Fin m → NonNegativeReal)
    (v : Fin (numBranches ι) → PositiveReal) (K : Finset (Finset ι)) (x : Fin m → ι → S)
    (k : Fin m) (u : ℝ) (l r : OrientedTimeTree ι) (z : S) :
    siteBranchSiteLik (Q : Matrix S S ℝ) σ v K x k (OrientedTimeTree.node u l r) z
      = (∑ z', transition (Q : Matrix S S ℝ)
              ((σ k : ℝ) * (branchRatesOf v K l.tips * (u - l.height))) z z'
            * siteBranchSiteLik Q σ v K x k l z') *
        (∑ z', transition (Q : Matrix S S ℝ)
              ((σ k : ℝ) * (branchRatesOf v K r.tips * (u - r.height))) z z'
            * siteBranchSiteLik Q σ v K x k r z') := by
  simp only [siteBranchSiteLik, OrientedTimeTree.ratePartial]
  congr 1 <;> refine Finset.sum_congr rfl fun z' _ => ?_ <;> congr 1 <;>
    exact congrFun (congrFun (transition_smul ((σ k : NonNegativeReal) : ℝ)
      (Q : Matrix S S ℝ) _) z) z'

end PhyloLean.Spec
