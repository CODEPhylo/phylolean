import PhyloLean.Cites
import PhyloLean.Spec.Display
import PhyloLean.Substitution.SiteRateLaw

/-!
# `PhyloCTMC` with site rates

PhyloSpec's `PhyloCTMC(tree, qMatrix, siteRates)` gives every site `k` its own rate `ρ_k`: the site
evolves under `ρ_k Q`, independently of the other sites (`ratesLik`,
`Substitution/SiteRateLaw.lean`). With the rates themselves random, for example from
`DiscreteGammaInv`, integrating them out gives the mixture likelihood engines compute
(`lintegral_ratesLik`, `lintegral_ratesLik_discreteGammaInv`).

The rates are nonnegative (`Fin m → NonNegativeReal`); PhyloSpec types them `Vector<Real>`, and a
negative rate gives no probability law (the transition matrix `e^{ρ t Q}` of a negative multiple of
a rate matrix is not stochastic).

| Object | Meaning |
|---|---|
| `phyloCTMCRates m` | **`PhyloCTMC(tree, qMatrix, siteRates)`** on alignments of `m` sites |
| `rateSiteLik Q ρ x k o z` | `L_k(o, z)` with the site `k` at the rate `ρ_k` |

| Theorem | Statement |
|---|---|
| `phyloCTMCRates_law_singleton` | the alignment `x` has probability `ratesLik Q π ρ x t` |
| `phyloCTMCRates_one` | with every rate `1` it is `PhyloCTMC(tree, qMatrix)` |
| `phyloCTMCRates_density`, `_leaf`, `_node` | the display theorems: pruning with the branch lengths multiplied by `ρ_k` |
-/

open MeasureTheory Matrix
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Site rates as nonnegative reals. -/
def toNNRates {m : ℕ} (ρ : Fin m → NonNegativeReal) : Fin m → ℝ≥0 := fun k => ⟨(ρ k).1, (ρ k).2⟩

/-- The density of `PhyloCTMC(tree, qMatrix, siteRates)`: the likelihood of the alignment given
the site rates. -/
noncomputable def ctmcRatesDens (m : ℕ) (a : FullTree ι × QMatrix S × (Fin m → NonNegativeReal))
    (x : Fin m → ι → S) : ℝ≥0∞ :=
  ratesLik ((a.2.1.1.1 : Matrix S S ℝ)) a.2.1.1.2 (toNNRates a.2.2) x a.1.1

theorem measurable_ctmcRatesDens (m : ℕ) :
    Measurable (Function.uncurry (ctmcRatesDens (ι := ι) (S := S) m)) := by
  refine measurable_from_prod_countable_left fun x => ?_
  set A := FullTree ι × QMatrix S × (Fin m → NonNegativeReal)
  have hp : Measurable fun a : A => (a.2.1 : (S → S → ℝ) × (S → ℝ)) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  have hρ : ∀ k, Measurable fun a : A => ((a.2.2 k : NonNegativeReal) : ℝ) := fun k =>
    measurable_subtype_coe.comp ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have h1 : Measurable fun a : A => (a.1 : TimeTree ι) := measurable_subtype_coe.comp measurable_fst
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ => ?_)
  have hQ : ∀ i j, Measurable fun a : A =>
      (((a.2.2 k : NonNegativeReal) : ℝ) • (a.2.1.1.1 : Matrix S S ℝ)) i j := fun i j =>
    (hρ k).mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_fst.comp hp)))
  have hπ : ∀ b, Measurable fun a : A => a.2.1.1.2 b :=
    fun b => (measurable_pi_apply b).comp (measurable_snd.comp hp)
  have h := TimeTree.measurable_likelihood_param hQ hπ (tipIndicator (x k))
  have h2 := h.comp (measurable_id.prodMk h1 : Measurable fun a : A => (a, (a.1 : TimeTree ι)))
  simp only [Function.comp_def] at h2
  exact h2

/-- **PhyloSpec's `PhyloCTMC(tree, qMatrix, siteRates)`** on alignments of `m` sites: the counting
measure with the density `ratesLik Q π ρ x t`, the site `k` evolving under `ρ_k Q`. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC" "tree,qMatrix,siteRates" "numSites",
  cites felsenstein1973a felsenstein1981 yang1994]
noncomputable def phyloCTMCRates (m : ℕ) :
    PSDistribution (FullTree ι × QMatrix S × (Fin m → NonNegativeReal)) (Fin m → ι → S) where
  ref := Measure.count
  dens := ctmcRatesDens m
  measurable_dens := measurable_ctmcRatesDens m
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype]
    exact sum_ratesLik a.2.1.2.1 a.2.1.2.2.1 a.2.1.2.2.2.1 _ a.1.2

/-- **Under `PhyloCTMC(tree = t, qMatrix = Q, siteRates = ρ)` the alignment `x` has probability
`ratesLik Q π ρ x t`.** -/
@[phylospec_law phyloCTMCRates
  r"As for `PhyloCTMC(tree, qMatrix)`, with the site $k$ at the rate $\rho_k \ge 0$
    (`siteRates`): it evolves under $\rho_k Q$, so along a branch of length $t$ its transition
    matrix is $P(\rho_k t) = e^{\rho_k t Q}$, and $L_k(o, z)$ is its partial likelihood. Random:
    the alignment; given: the tree, $Q$ and the rates. The sites are independent given the rates.
    **With the rates random**, independent, each the rate $r_c$ with probability $w_c$ (for
    example `DiscreteGammaInv`, the discretised gamma with invariant sites,
    `discreteGammaInvLaw`), integrating them out gives the mixture likelihood
    $\prod_k \sum_c w_c L(r_c Q, x_k)$ that engines compute (`lintegral_ratesLik`,
    `lintegral_ratesLik_discreteGammaInv`). The rates are nonnegative: a negative rate gives a
    transition matrix that is not stochastic, and no law."
  r"Counting measure on the alignments $S^{m \times n}$: the density is the probability of each
    alignment."
  r"None: for any nonnegative rates the likelihoods of all the alignments sum to $1$
    (`sum_ratesLik`)."]
theorem phyloCTMCRates_law_singleton (m : ℕ)
    (a : FullTree ι × QMatrix S × (Fin m → NonNegativeReal)) (x : Fin m → ι → S) :
    (phyloCTMCRates m).law a {x}
      = ratesLik ((a.2.1.1.1 : Matrix S S ℝ)) a.2.1.1.2 (toNNRates a.2.2) x a.1.1 := by
  rw [PSDistribution.law, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  simp only [phyloCTMCRates, Measure.count_singleton, mul_one, ctmcRatesDens]

/-- With every rate `1` it is `PhyloCTMC(tree, qMatrix)`. -/
theorem phyloCTMCRates_one (m : ℕ) (t : FullTree ι) (Q : QMatrix S) (x : Fin m → ι → S) :
    (phyloCTMCRates m).dens (t, Q, fun _ => ⟨1, zero_le_one⟩) x = (phyloCTMC m).dens (t, Q) x := by
  have h : toNNRates (fun _ : Fin m => (⟨1, zero_le_one⟩ : NonNegativeReal)) = fun _ => 1 := by
    funext k; rfl
  simp only [phyloCTMCRates, phyloCTMC, ctmcRatesDens, ctmcDens, h]
  exact ratesLik_one _ _ x _

/-- `L_k(o, z)` with the site `k` at the rate `ρ_k`: the partial likelihood under `ρ_k Q`. -/
noncomputable def rateSiteLik {m : ℕ} (Q : Matrix S S ℝ) (ρ : Fin m → NonNegativeReal)
    (x : Fin m → ι → S) (k : Fin m) (o : OrientedTimeTree ι) (z : S) : ℝ :=
  siteLik (((ρ k : NonNegativeReal) : ℝ) • Q) x k o z

/-- **The density of `PhyloCTMC(tree, qMatrix, siteRates)`**, the tree given by an oriented tree
`o`: the product over the sites of the partial likelihood at the root at the site's rate,
averaged over the root frequencies. -/
@[phylospec_display phyloCTMCRates]
theorem phyloCTMCRates_density (m : ℕ) (o : OrientedTimeTree ι) (ho : o.WellFormed)
    (htips : (TimeTree.mk o ho).tips = Finset.univ) (Q : S → S → ℝ) (π : S → ℝ)
    (hQ : IsRateMatrix (Q : Matrix S S ℝ) ∧ (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧
      π ᵥ* (Q : Matrix S S ℝ) = 0)
    (ρ : Fin m → NonNegativeReal) (x : Fin m → ι → S) :
    (phyloCTMCRates (ι := ι) (S := S) m).dens (⟨TimeTree.mk o ho, htips⟩, ⟨(Q, π), hQ⟩, ρ) x
      = ENNReal.ofReal (∏ k, ∑ z, π z * rateSiteLik Q ρ x k o z) := rfl

/-- At a tip, the partial likelihood is `1` at the observed state and `0` elsewhere. -/
@[phylospec_display phyloCTMCRates]
theorem phyloCTMCRates_leaf {m : ℕ} (Q : S → S → ℝ) (ρ : Fin m → NonNegativeReal)
    (x : Fin m → ι → S) (k : Fin m) (i : ι) (a : ℝ) (z : S) :
    rateSiteLik (Q : Matrix S S ℝ) ρ x k (OrientedTimeTree.leaf i a) z
      = if z = x k i then 1 else 0 :=
  rfl

/-- **Pruning at the site's rate**: along a branch of length `u - h` the site `k` has the
transition matrix `P(ρ_k (u - h))`. -/
@[phylospec_display phyloCTMCRates]
theorem phyloCTMCRates_node {m : ℕ} (Q : S → S → ℝ) (ρ : Fin m → NonNegativeReal)
    (x : Fin m → ι → S) (k : Fin m) (u : ℝ) (l r : OrientedTimeTree ι) (z : S) :
    rateSiteLik (Q : Matrix S S ℝ) ρ x k (OrientedTimeTree.node u l r) z
      = (∑ z', transition (Q : Matrix S S ℝ) ((ρ k : ℝ) * (u - l.height)) z z'
            * rateSiteLik Q ρ x k l z') *
        (∑ z', transition (Q : Matrix S S ℝ) ((ρ k : ℝ) * (u - r.height)) z z'
            * rateSiteLik Q ρ x k r z') := by
  simp only [rateSiteLik, siteLik, OrientedTimeTree.partialLik]
  congr 1 <;> refine Finset.sum_congr rfl fun z' _ => ?_ <;> congr 1 <;>
    exact congrFun (congrFun (transition_smul ((ρ k : NonNegativeReal) : ℝ)
      (Q : Matrix S S ℝ) _) z) z'


/-! ### The overall rate -/

/-- **PhyloSpec's `PhyloCTMC(tree, qMatrix, rate)`**: every site at the rate `μ ≥ 0`, that is
`PhyloCTMC(tree, qMatrix, siteRates = [μ, …, μ])`. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC" "tree,qMatrix,rate" "numSites",
  cites felsenstein1973a felsenstein1981]
noncomputable def phyloCTMCRate (m : ℕ) :
    PSDistribution (FullTree ι × QMatrix S × NonNegativeReal) (Fin m → ι → S) :=
  (phyloCTMCRates m).comap (fun a => (a.1, a.2.1, fun _ => a.2.2))
    (measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_pi_iff.2 fun _ => measurable_snd.snd)))

/-- **Under `PhyloCTMC(tree = t, qMatrix = Q, rate = μ)` the alignment `x` has probability
`seqLik (μ Q) π x t`**, Felsenstein's likelihood under the rate matrix `μ Q`. -/
@[phylospec_law phyloCTMCRate
  r"As `PhyloCTMC(tree, qMatrix)` with the rate matrix $\mu Q$ in place of $Q$, $\mu \ge 0$ =
    `rate`: every branch length is multiplied by $\mu$, $P(\mu t)$ the transition matrix along a
    branch of length $t$ (`transition_smul`). It is `PhyloCTMC(tree, qMatrix, siteRates)` with every
    site rate $\mu$, and with $\mu = 1$ it is `PhyloCTMC(tree, qMatrix)`. At $\mu = 0$ no state
    changes. Random: the alignment; given: the tree, $Q$ and $\mu$."
  r"Counting measure on the alignments $S^{m \times n}$."
  r"None: the likelihoods of all the alignments sum to $1$ (`sum_seqLik`, for the rate matrix
    $\mu Q$)."]
theorem phyloCTMCRate_law (m : ℕ) (t : FullTree ι) (Q : QMatrix S) (μ : NonNegativeReal) :
    (phyloCTMCRate m).law (t, Q, μ) = (phyloCTMCRates m).law (t, Q, fun _ => μ) := rfl

/-- **The probability of an alignment is Felsenstein's likelihood under `μ Q`.** -/
theorem phyloCTMCRate_dens (m : ℕ) (t : FullTree ι) (Q : QMatrix S) (μ : NonNegativeReal)
    (x : Fin m → ι → S) :
    (phyloCTMCRate m).dens (t, Q, μ) x = seqLik ((μ : ℝ) • (Q.1.1 : Matrix S S ℝ)) Q.1.2 x t.1 := by
  show ratesLik _ _ (toNNRates fun _ => μ) x t.1 = _
  unfold ratesLik seqLik TimeTree.alignmentLik
  rfl

/-- **With the rate `1` it is `PhyloCTMC(tree, qMatrix)`.** -/
theorem phyloCTMCRate_one (m : ℕ) (t : FullTree ι) (Q : QMatrix S) (x : Fin m → ι → S) :
    (phyloCTMCRate m).dens (t, Q, ⟨1, zero_le_one⟩) x = (phyloCTMC m).dens (t, Q) x :=
  phyloCTMCRates_one m t Q x

/-- `L_k(o, z)` at the rate `μ`: the partial likelihood under the rate matrix `μ Q`. -/
noncomputable def uniformSiteLik {m : ℕ} (Q : Matrix S S ℝ) (μ : NonNegativeReal)
    (x : Fin m → ι → S) (k : Fin m) (o : OrientedTimeTree ι) (z : S) : ℝ :=
  siteLik ((μ : ℝ) • Q) x k o z

/-- **The density of `PhyloCTMC(tree, qMatrix, rate)`**: the product over the sites of the
partial likelihood at the root at the rate `μ`, averaged over the root frequencies. -/
@[phylospec_display phyloCTMCRate]
theorem phyloCTMCRate_density (m : ℕ) (o : OrientedTimeTree ι) (ho : o.WellFormed)
    (htips : (TimeTree.mk o ho).tips = Finset.univ) (Q : S → S → ℝ) (π : S → ℝ)
    (hQ : IsRateMatrix (Q : Matrix S S ℝ) ∧ (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧
      π ᵥ* (Q : Matrix S S ℝ) = 0)
    (μ : NonNegativeReal) (x : Fin m → ι → S) :
    (phyloCTMCRate (ι := ι) (S := S) m).dens (⟨TimeTree.mk o ho, htips⟩, ⟨(Q, π), hQ⟩, μ) x
      = ENNReal.ofReal (∏ k, ∑ z, π z * uniformSiteLik Q μ x k o z) := rfl

/-- At a tip, the partial likelihood is `1` at the observed state and `0` elsewhere. -/
@[phylospec_display phyloCTMCRate]
theorem phyloCTMCRate_leaf {m : ℕ} (Q : S → S → ℝ) (μ : NonNegativeReal)
    (x : Fin m → ι → S) (k : Fin m) (i : ι) (a : ℝ) (z : S) :
    uniformSiteLik (Q : Matrix S S ℝ) μ x k (OrientedTimeTree.leaf i a) z
      = if z = x k i then 1 else 0 :=
  rfl

/-- **Pruning at the rate `μ`**: along a branch of length `u - h` the transition matrix is
`P(μ (u - h))`. -/
@[phylospec_display phyloCTMCRate]
theorem phyloCTMCRate_node {m : ℕ} (Q : S → S → ℝ) (μ : NonNegativeReal)
    (x : Fin m → ι → S) (k : Fin m) (u : ℝ) (l r : OrientedTimeTree ι) (z : S) :
    uniformSiteLik (Q : Matrix S S ℝ) μ x k (OrientedTimeTree.node u l r) z
      = (∑ z', transition (Q : Matrix S S ℝ) ((μ : ℝ) * (u - l.height)) z z'
            * uniformSiteLik Q μ x k l z') *
        (∑ z', transition (Q : Matrix S S ℝ) ((μ : ℝ) * (u - r.height)) z z'
            * uniformSiteLik Q μ x k r z') := by
  simp only [uniformSiteLik, siteLik, OrientedTimeTree.partialLik]
  congr 1 <;> refine Finset.sum_congr rfl fun z' _ => ?_ <;> congr 1 <;>
    exact congrFun (congrFun (transition_smul ((μ : NonNegativeReal) : ℝ)
      (Q : Matrix S S ℝ) _) z) z'

end PhyloLean.Spec
