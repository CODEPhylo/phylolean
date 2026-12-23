import PhyloLean.Cites
import PhyloLean.Spec.Bindings
import PhyloLean.Coalescent.SkylineDensity

/-!
# The classic Bayesian skyline

PhyloSpec's `SkylineCoalescent(populationSizes, groupSizes, taxa)` (Drummond et al. 2005): the
`n - 1` coalescences, counted from the tips, fall into groups of `groupSizes[0], groupSizes[1], …`
consecutive coalescences, summing to `n - 1`, and the coalescences of the group `g` are at the
constant population size `populationSizes[g]`. The epochs end at coalescences, so they depend on
the tree: this is not a coalescent with a population function of time (`skylineCoalescent`, the
`changeTimes` overload), and its law is `skyTreePrior` (`Coalescent/Skyline.lean`).

| Object | Meaning |
|---|---|
| `skyGroup g c` | the group of the coalescence `c`, counted from `0`: the number of groups that end by it |
| `skySize a c` | the population size at the coalescence `c`: `populationSizes[skyGroup groupSizes c]` |
| `classicSkylineCoalescent K s` | the binding, with `K` groups |

| Theorem | Statement |
|---|---|
| `classicSkylineCoalescent_law` | the law is `skyTreePrior (skySize a) s 0` |
| `classicSkylineCoalescent_density` | the density as a sum over intervals, at every tree sampled at `s` |
-/

open MeasureTheory Finset
open scoped ENNReal

namespace PhyloLean.Spec

/-- The group of the coalescence `c` (counted from the tips from `0`) when the groups have the sizes
`g`: the number of groups `i` whose last coalescence, `g 0 + … + g i - 1`, is before `c`. -/
def skyGroup {K : ℕ} (g : Fin K → PositiveInteger) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin K => ∑ h ∈ Finset.univ.filter (· ≤ i), (g h : ℕ) ≤ c).card

/-- The population size at the coalescence `c`: the size of its group; `1` past the last group,
where no coalescence is when the group sizes sum to `n - 1`. -/
noncomputable def skySize {K : ℕ} (a : (Fin K → PositiveReal) × (Fin K → PositiveInteger))
    (c : ℕ) : ℝ :=
  if h : skyGroup a.2 c < K then (a.1 ⟨_, h⟩ : ℝ) else 1

theorem skySize_pos {K : ℕ} (a : (Fin K → PositiveReal) × (Fin K → PositiveInteger)) (c : ℕ) :
    0 < skySize a c := by
  unfold skySize
  split_ifs
  exacts [(a.1 _).2, one_pos]

theorem measurable_skySize (K c : ℕ) :
    Measurable fun a : (Fin K → PositiveReal) × (Fin K → PositiveInteger) => skySize a c := by
  refine measurable_from_prod_countable_left fun g => ?_
  unfold skySize
  by_cases h : skyGroup g c < K
  · simp only [h, dite_true]
    exact (measurable_pi_apply (⟨_, h⟩ : Fin K)).subtype_val
  · simp only [h, dite_false]
    exact measurable_const

/-- Each of the `n - 1` coalescences is in one of the `K` groups. -/
theorem skyGroup_lt {K n : ℕ} {g : Fin K → PositiveInteger} (hg : ∑ i, (g i : ℕ) = n - 1)
    {j : ℕ} (hj : j < n - 1) : skyGroup g j < K := by
  unfold skyGroup
  refine lt_of_le_of_ne ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin K)) fun h => ?_
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp at hg; omega
    · exact hK
  have hlast : ∑ h ∈ Finset.univ.filter (· ≤ (⟨K - 1, by omega⟩ : Fin K)), (g h : ℕ) ≤ j := by
    by_contra hc
    have hlt := Finset.card_lt_card ((Finset.filter_ssubset (s := Finset.univ)
      (p := fun i : Fin K => ∑ h ∈ Finset.univ.filter (· ≤ i), (g h : ℕ) ≤ j)).2
      ⟨(⟨K - 1, by omega⟩ : Fin K), Finset.mem_univ _, hc⟩)
    rw [Finset.card_fin] at hlt
    omega
  have e : Finset.univ.filter (· ≤ (⟨K - 1, by omega⟩ : Fin K)) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Fin.le_def.2 (by have := i.2; simp only; omega)
  rw [e, hg] at hlast
  omega

/-- The arguments of the classic skyline with `K` groups on `n` taxa: the sizes and the group sizes,
which sum to the number of coalescences. -/
abbrev ClassicSkylineArgs (n K : ℕ) : Type :=
  {a : (Fin K → PositiveReal) × (Fin K → PositiveInteger) // ∑ i, (a.2 i : ℕ) = n - 1}

section ClassicSkyline

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem skyTreeDens_ne_top (θ : ℕ → ℝ) (s : ι → ℝ) (t₀ : ℝ) (t : TimeTree ι) :
    skyTreeDens θ s t₀ t ≠ ∞ := by
  unfold skyTreeDens treeDensOf
  refine ENNReal.sum_ne_top.2 fun r _ => ?_
  split_ifs
  · exact histDensOf_ne_top (fun 𝒜 T t p σ => stepDens_ne_top _ 𝒜 T t p σ) _ _ _ _ _ _
  · exact ENNReal.zero_ne_top

/-- **PhyloSpec's `SkylineCoalescent(populationSizes = θ, groupSizes = g, taxa)`**, the classic
Bayesian skyline with `K` groups: the coalescence `c`, counted from the tips, is at the size
`θ[skyGroup g c]`; on `refMeasure s` with the density `skyTreeDens (skySize a) s 0`. -/
@[phylospec "phylospec.distributions.tree.SkylineCoalescent" "populationSizes,groupSizes" "taxa",
  cites pybus2000 strimmer2001 drummond2005
  "the classic Bayesian skyline: the population size piecewise constant, changing at given \
  numbers of coalescences"
  "Pybus et al. for the skyline plot, a size per coalescent interval; Strimmer and Pybus for \
  grouping the intervals; Drummond et al. for the grouped sizes as a prior. The density is \
  proved here, with dated tips"
  with PhyloLean.skyTreePrior PhyloLean.skyTreePrior_eq_withDensity,
  cites pybus2000 strimmer2001 drummond2005]
noncomputable def classicSkylineCoalescent (K : ℕ) (s : ι → NonNegativeReal) :
    PSDistribution (ClassicSkylineArgs (Fintype.card ι) K) (TimeTree ι) where
  ref := refMeasure fun i => (s i : ℝ)
  dens a := skyTreeDens (skySize a.1) (fun i => (s i : ℝ)) 0
  measurable_dens := measurable_treeDensOf_param
    (D := fun a : ClassicSkylineArgs (Fintype.card ι) K => skyStepDens (skySize a.1))
    (fun 𝒜 p => measurable_stepDens_param
      ((measurable_skySize K _).comp measurable_subtype_coe) 𝒜 p) _ 0
  dens_ne_top a t := skyTreeDens_ne_top _ _ 0 t
  isProb a := by
    rw [skyTreeDens, ← skyTreePrior_eq_withDensity (skySize_pos a.1)]
    infer_instance

/-- The law of the classic skyline is `skyTreePrior` at the sizes of the coalescences. -/
@[phylospec_law classicSkylineCoalescent
  r"$t$ is a time-tree on the $n$ taxa, sampled at the ages $s_a \ge 0$ (data, `taxa`): a labelled
    ranked tree and the coalescence heights $x_0 < x_1 < \dots < x_{n-2}$ in order of rank
    (`rankHeights`), each above the sampling ages of the tips below it; the formula holds at every
    such tree with distinct coalescence heights, where the density is positive (`SampledAt`,
    `Coalescent/Support.lean`). $\tau_0 < \tau_1 < \cdots < \tau_m$ are $0$, the sampling ages and the
    coalescence heights, without repeats, in increasing order (`eventTime`, `eventCount`), so
    $\tau_0 = 0$: at most $2n$ points ($0$, $n$ sampling ages, $n - 1$ coalescences), so $m \le 2n -
    1$, and $m = n - 1$ with every tip at the present. The sum is over all the $m$ intervals between
    consecutive events, those that end at a sampling age included; $k_i$ is the number of lineages
    in $(\tau_i, \tau_{i+1})$: the tips sampled by $\tau_i$ less the coalescences by $\tau_i$
    (`intervalLineages`). The coalescences, counted from the tips from $0$, fall into $K$ groups of
    $g_0, g_1, \dots, g_{K-1} \ge 1$ consecutive coalescences (`groupSizes`), with $g_0 + \dots +
    g_{K-1} = n - 1$; the coalescence $j$ is at the population size $N_j = \theta_{h(j)}$, the
    entry of $\theta$ (`populationSizes`) for its group $h(j)$, the least $h$ with $g_0 + \dots +
    g_h > j$ (`skySize`, `skyGroup`), so the product has one factor $1/N_j$ for each coalescence. $c(u)$ is the number of coalescences by the age $u$
    (`skyEpoch`): the interval $(\tau_i, \tau_{i+1})$ lies in the wait for the coalescence
    $c(\tau_i)$, and has its size. While the coalescence $j$ is waited for, every pair of lineages
    coalesces at rate $1/N_j$; the size changes at the coalescences, not at fixed times, so
    this is not a coalescent with a population function of time. Random: the ranked tree and the
    heights; given: the sizes, the group sizes and the sampling ages. The density is defined
    coalescence by coalescence (`skyStepDens`); `skyTreeDens_eq_intervals` turns it into the sum
    over intervals."
  r"`refMeasure s`: the sum over the labelled ranked trees of Lebesgue measure $dx_0 \cdots
    dx_{n-2}$ on the heights in order of rank that are valid for the sampling ages, carried to tree
    space."
  r"None: the density is that of the process `skyTreePrior`, the coalescent at rate one with the
    clocks of the coalescence $j$ scaled by $N_j$, a probability measure
    (`skyTreePrior_eq_withDensity`)."]
theorem classicSkylineCoalescent_law (K : ℕ) (s : ι → NonNegativeReal)
    (a : ClassicSkylineArgs (Fintype.card ι) K) :
    (classicSkylineCoalescent K s).law a = skyTreePrior (skySize a.1) (fun i => (s i : ℝ)) 0 :=
  (skyTreePrior_eq_withDensity (skySize_pos a.1) _ 0).symm

/-- **The density of `SkylineCoalescent(populationSizes = θ, groupSizes = g, taxa)`**, at every tree
sampled at the ages `s`: `∏_{j<n-1} N_j⁻¹ · exp(-∑_{i<m} C(k_i, 2) (τ_{i+1} - τ_i) / N_{c(τ_i)})`,
`N_j = θ[skyGroup g j]` the size of the group of the coalescence `j` and `c(u)` the number of
coalescences by `u`. -/
@[phylospec_display classicSkylineCoalescent]
theorem classicSkylineCoalescent_density (K : ℕ) (s : ι → NonNegativeReal)
    (θ : Fin K → PositiveReal) (g : Fin K → PositiveInteger)
    (hg : ∑ i, (g i : ℕ) = Fintype.card ι - 1) (t : TimeTree ι)
    (ht : SampledAt (fun a => (s a : ℝ)) t) :
    (classicSkylineCoalescent K s).dens ⟨(θ, g), hg⟩ t = ENNReal.ofReal
      ((∏ j : Fin (Fintype.card ι - 1), (skySize (θ, g) j)⁻¹) * Real.exp (-
        ∑ i ∈ Finset.range
            (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
          ((intervalLineages (fun a => (s a : ℝ))
              (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
            ((eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1)
                - eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)
              / skySize (θ, g) (skyEpoch (rankHeights t.toGen (Fintype.card ι - 1))
                  (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))
                    i))))) :=
  skyTreeDens_eq_intervals (skySize_pos (θ, g)) (fun a => (s a).2) ht

end ClassicSkyline

end PhyloLean.Spec
