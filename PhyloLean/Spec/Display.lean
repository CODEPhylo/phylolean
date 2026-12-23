import PhyloLean.Spec.PopulationFunctions
import PhyloLean.Spec.ClassicSkyline
import PhyloLean.Exec.DensityCorrect
import PhyloLean.Coalescent.Support
import PhyloLean.BirthDeath.Forward.FBDTaxaWritten
import PhyloLean.BirthDeath.Forward.FBDAgesWritten

/-!
# Display theorems: the density of each binding, in textbook form

The law theorem of a binding (`@[phylospec_law]`) says which measure the binding is. A **display
theorem** (`@[phylospec_display]`) states its density as an explicit expression of the parameters
and the coordinates of the tree, and is proved. The formula shown on the site is printed from the
statement of the display theorem by `Spec/Latex.lean`: nothing is written by hand, so the page
cannot say something the library has not proved.

**Shapes.** For a `PSDistribution` the statement is `D.dens a t = ENNReal.ofReal (…)` at every
tree on all the taxa with distinct node heights sampled at the ages `s` (`SampledAt`,
`Coalescent/Support.lean`; `s = 0` for Yule), reading the tree through `rankHeights t.toGen (n -
1)`, its heights in order of rank (`x_0 < … < x_{n-2}`). The density is positive at every such
tree, and almost every tree of the reference measure is one (`ae_sampledAt_refMeasure`), so the
formula describes the density almost everywhere. For a
kernel conditioned on the root age, which has no density on a fixed reference measure, the
statement is the law as a sum over the ranked trees of the image of
`(volume.restrict {0 < y_0 < … < y_{n-3} < R}).withDensity (fun y => …)`, and the formula is the
density under the `withDensity`. A function that a density names (`F`, `N`, `I`, `L`) has its own
display theorems, `F(t) = …`, and so do the counts that the coalescent densities name: `k_i`
(`intervalLineages_display`, shared by every coalescent binding: one theorem may name several
bindings), the events `E`, their number of intervals `m` and the sorted events `τ_i`
(`eventPoints_display`, `eventCount_display`, `eventTime_display`), `e(u)`, `c(u)`, `N_j` and
`h(j)`. The normaliser `Z` of a coalescent with a population function is printed as the integral
over the reference measure that defines it (`…_Z`, from `popNorm_eq_lintegral`).

| Binding | Display theorems | Density |
|---|---|---|
| `yule` | `yule_density` | `2^{n-1}/(n-1)! · e^{-b x_{n-2}} ∏_j b e^{-b x_j}` |
| `yuleRootAge` | `yuleRootAge_density` | `(n-2)! 2^{n-1}/(n! (n-1)!) ∏_j b e^{-b y_j}/(1 - e^{-bR})` |
| `birthDeathRootAge` | `birthDeathRootAge_density`, `_F`, `_F'` | `(n-2)! 2^{n-1}/(n! (n-1)!) ∏_j F'(y_j)/(F(y_j)² (1 - 1/F(R)))` |
| `birthDeathRootAgeDivTurnover` | `birthDeathRootAgeDivTurnover_density`, `_F`, `_F'` | the same, `F` in `r`, `ε` |
| `fbdGivenAges` | `fbdGivenAges_density`, `_Z`, `_Psi0`, `_Psi`, `_u`, `_gbar`, `_s`, `_m`, `_k`, `_D`, `_nu`, `_alpha`, and the shared `fossilizedBirthDeath_w`, `_p0`, `_g`, `_B`, `_B'`, `_c1`, `_c2`, `_a`, `_b` | `Z⁻¹ ∏_i (ψ/2 or w(d_i)) ∏_j (1 or λ g(y_j))` at the ages `d`, for each set of sampled ancestors and ranked tree; `Z = Ψ_k''(u(R))/2^{n-1}`, `Ψ_{i+1}(y) = (y - u(s_i))(ψ + w(s_i)(y - u(s_i)))Ψ_i'(y)` |
| `fbdGivenAgesTaxa` | `fbdGivenAgesTaxa_density`, `_Z`, `_M`, `_D`, `_nu`, the others shared with `fbdGivenAges` | `ḡ(M) Z⁻¹ ∏_i (ψ/2 or w(d_i)) ∏_j (1 or λ g(y_j))`; `Z = Ψ_k(λ ḡ(0))/(λ 2^{n-1})` |
| `fbdGivenAgesDivTurnover`, `fbdGivenAgesTaxaDivTurnover` | the same | the same at `λ = r/(1 - ε)`, `μ = ελ` |
| `coalescent` | `coalescent_density` | `θ^{-(n-1)} exp(-(1/θ) ∑_{i<m} C(k_i,2) (τ_{i+1} - τ_i))` |
| the seven coalescents with a population function | `…_density`, `…_N`, `…_I`, `…_Z` | `Z⁻¹ ∏_j N(x_j)⁻¹ exp(-∑_{i<m} C(k_i,2) (I(τ_{i+1}) - I(τ_i)))` |
| `phyloCTMC` | `phyloCTMC_density`, `_leaf`, `_node` | `∏_k ∑_z π_z L_k(o, z)`, with the pruning recursion for `L` |

**The laws conditioned on the number of taxa.** `fossilizedBirthDeath`, `fossilizedBirthDeathTaxa`
and their diversification/turnover forms are not PhyloSpec bindings: their display theorems are tagged
`@[law_display]`, printed under the key `laws` of the map.

| Law | Display theorems | Density |
|---|---|---|
| `fossilizedBirthDeath` | `fossilizedBirthDeath_density`, `_Z`, `_q`, `_G`, `_d`, `_D`, `_nu`, `_nutip` and the shared symbols | `2^{n-1} g(R)²/(n! Z) ∏_i (ψ/2 or w(d_i)) ∏_j (1 or λ g(y_j))`, the ages `d_i` random |
| `fossilizedBirthDeathTaxa` | `fossilizedBirthDeathTaxa_density`, `_Z`, `_gbar`, `_c1at`, `_c2at`, `_M`, `_d`, `_D` and the symbols | `2^{n-1} ḡ(M)/(n! Zₙ) ∏_i (ψ/2 or w(d_i)) ∏_j (1 or λ g(y_j))`, on the trees with a sample at the present; `Zₙ` the coefficient of `zⁿ` in `log((1 + c₂(λ, μ, ψ(1 - z), ρ))/(1 + c₂(λ, μ, ψ(1 - z), ρ(1 - z))))/λ` |

**The coalescent with dated tips.** The sum is over the `m` intervals between consecutive events
(`0`, the sampling ages, the coalescences), `m ≤ 2n - 1`, while the product has one factor for each
of the `n - 1` coalescences: `Coalescent/Intervals.lean` proves that the per-coalescence form the
density is defined by is this sum (`histExp_eq_sum_intervals`), and `treeDens_eq_intervals`,
`popDens_eq_intervals` read the densities on tree space through it.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Nat

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Where a density that reads a tree through its ranked tree and its heights in order of rank is
not zero, the tree has a ranked tree, and the density is the function at it and at the heights. -/
theorem rankTreeDens_of_ne_zero {g : RankedTree ι → (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞}
    {t : TimeTree ι} (h : rankTreeDens g t ≠ 0) :
    ∃ r : RankedTrees ι, rankedOfGen t.toGen = some r.1 ∧
      rankTreeDens g t = g r.1 (rankHeights t.toGen (Fintype.card ι - 1)) := by
  classical
  unfold rankTreeDens at h ⊢
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hr1 : rankedOfGen t.toGen = some r.1 := by
    by_contra hc; exact hr (if_neg hc)
  refine ⟨r, hr1, ?_⟩
  rw [Finset.sum_eq_single r]
  · rw [if_pos hr1]
  · intro r' _ hne
    rw [if_neg]
    intro h'
    rw [hr1, Option.some.injEq] at h'
    exact hne (Subtype.ext h'.symm)
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- `2^{n-1} R = n! (n-1)!` over the reals, `R` the number of ranked trees on `n` tips. -/
theorem two_pow_mul_card_rankedTrees (hn : 1 ≤ Fintype.card ι) :
    (2 : ℝ) ^ (Fintype.card ι - 1) * Fintype.card (RankedTrees ι)
      = (Fintype.card ι)! * (Fintype.card ι - 1)! ∧ (0 : ℝ) < Fintype.card (RankedTrees ι) := by
  have hc : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
  have hmul := OrientedRankedTree.card_rankedTrees_mul (ι := ι) hc
  have hR : (0 : ℝ) < Fintype.card (RankedTrees ι) := by
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
    exact_mod_cast Fintype.card_pos
  have hm : ((2 ^ (Fintype.card ι - 1) * Fintype.card (RankedTrees ι) : ℕ) : ℝ)
      = (((Fintype.card ι - 1 + 1)! * (Fintype.card ι - 1)! : ℕ) : ℝ) := by rw [hmul]
  push_cast at hm
  rw [← hc] at hm
  exact ⟨hm, hR⟩

/-- `n!/R = 2^{n-1}/(n-1)!`, with `R` the number of ranked trees on `n` tips. -/
theorem yuleConst_eq (hn : 1 ≤ Fintype.card ι) :
    yuleConst ι = ENNReal.ofReal (2 ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1)! : ℝ)) := by
  obtain ⟨hm, hR⟩ := two_pow_mul_card_rankedTrees (ι := ι) hn
  unfold yuleConst
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card (RankedTrees ι)),
    ← ENNReal.ofReal_div_of_pos hR]
  congr 1
  rw [div_eq_div_iff hR.ne' (by positivity)]
  linarith

/-- `(n - 2)!/R = (n - 2)! 2^{n-1} / (n! (n - 1)!)`, with `R` the number of ranked trees. -/
theorem rootConst_eq (hn : 1 ≤ Fintype.card ι) :
    rootConst ι = ENNReal.ofReal (((Fintype.card ι - 2)! : ℝ) * 2 ^ (Fintype.card ι - 1)
      / ((Fintype.card ι)! * (Fintype.card ι - 1)!)) := by
  obtain ⟨hm, hR⟩ := two_pow_mul_card_rankedTrees (ι := ι) hn
  unfold rootConst
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card (RankedTrees ι)),
    ← ENNReal.ofReal_div_of_pos hR]
  congr 1
  rw [div_eq_div_iff hR.ne' (by positivity)]
  rw [mul_assoc, hm]

/-! ### Root-age priors -/

/-- The heights below a root at `R`: positive, increasing, below `R`. -/
theorem measurableSet_belowRoot (k : ℕ) (R : ℝ) :
    MeasurableSet {y : Fin k → ℝ | StrictMono y ∧ ∀ j, 0 < y j ∧ y j < R} := by
  have e : {y : Fin k → ℝ | StrictMono y ∧ ∀ j, 0 < y j ∧ y j < R}
      = posIncr k ∩ ⋂ j, {y | y j < R} := by
    ext y
    simp only [posIncr, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.1, fun j => (h.2 j).1⟩, fun j => (h.2 j).2⟩,
      fun h => ⟨h.1.1, fun j => ⟨h.1.2 j, h.2 j⟩⟩⟩
  rw [e]
  exact (measurableSet_posIncr k).inter
    (MeasurableSet.iInter fun j => measurableSet_lt (measurable_pi_apply j) measurable_const)

/-- **The prior with the root at `R` and the other heights independent with the density `h` on
`(0, R)`, written out**: for each ranked tree, the heights below the root have the density
`(n-2)! 2^{n-1} / (n! (n-1)!) ∏_j h(y_j)` on `0 < y_0 < … < y_{n-3} < R`. -/
theorem rootIidPrior_indicator_eq [Nonempty ι] {R : ℝ} {h : ℝ → ℝ}
    (hh : ∀ y ∈ Set.Ioo 0 R, 0 ≤ h y) :
    rootIidPrior (ι := ι) ((Set.Ioo 0 R).indicator fun y => ENNReal.ofReal (h y)) R
      = Measure.sum fun r : RankedTrees ι =>
        (((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).restrict
            {y | StrictMono y ∧ ∀ j, 0 < y j ∧ y j < R}).withDensity fun y => ENNReal.ofReal
          (((Fintype.card ι - 2)! : ℝ) * 2 ^ (Fintype.card ι - 1)
              / ((Fintype.card ι)! * (Fintype.card ι - 1)!) * ∏ j, h (y j))).map
          fun y => treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights R y) := by
  unfold rootIidPrior
  congr 1
  funext r
  congr 1
  rw [← withDensity_indicator (measurableSet_belowRoot _ R)]
  congr 1
  funext y
  unfold rootDens
  by_cases hS : y ∈ {y : Fin (Fintype.card ι - 2) → ℝ | StrictMono y ∧ ∀ j, 0 < y j ∧ y j < R}
  · have hP : y ∈ posIncr (Fintype.card ι - 2) := ⟨hS.1, fun j => (hS.2 j).1⟩
    rw [Set.indicator_of_mem hS, Set.indicator_of_mem hP, rootConst_eq Fintype.card_pos]
    have hj : ∀ j, (Set.Ioo 0 R).indicator (fun y => ENNReal.ofReal (h y)) (y j)
        = ENNReal.ofReal (h (y j)) := fun j => Set.indicator_of_mem (hS.2 j) _
    simp_rw [hj]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => hh _ (hS.2 j)),
      ← ENNReal.ofReal_mul (by positivity)]
  · rw [Set.indicator_of_notMem hS]
    by_cases hP : y ∈ posIncr (Fintype.card ι - 2)
    · rw [Set.indicator_of_mem hP]
      have : ∃ j, ¬ y j < R := by
        by_contra hc
        exact hS ⟨hP.1, fun j => ⟨hP.2 j, not_not.1 (not_exists.1 hc j)⟩⟩
      obtain ⟨j, hj⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ j)
        (Set.indicator_of_notMem (fun hm : y j ∈ Set.Ioo 0 R => hj hm.2) _), mul_zero]
    · rw [Set.indicator_of_notMem hP]

/-- The birth-death prior conditioned on the root age, written out. -/
theorem bdRootPrior_eq_sum [Nonempty ι] {b d ρ R : ℝ} (hρb : 0 < ρ * b) :
    bdRootPrior (ι := ι) b d ρ R
      = Measure.sum fun r : RankedTrees ι =>
        (((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).restrict
            {y | StrictMono y ∧ ∀ j, 0 < y j ∧ y j < R}).withDensity fun y => ENNReal.ofReal
          (((Fintype.card ι - 2)! : ℝ) * 2 ^ (Fintype.card ι - 1)
              / ((Fintype.card ι)! * (Fintype.card ι - 1)!) *
            ∏ j, bdF' b d ρ (y j) / (bdF b d ρ (y j) ^ 2 * (1 - 1 / bdF b d ρ R)))).map
          fun y => treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights R y) := by
  have hg : bdDepth b d ρ R = (Set.Ioo 0 R).indicator fun y =>
      ENNReal.ofReal (bdF' b d ρ y / (bdF b d ρ y ^ 2 * (1 - 1 / bdF b d ρ R))) := by
    funext x
    unfold bdDepth
    congr 1
    funext y
    rw [div_div]
  unfold bdRootPrior
  rw [hg]
  exact rootIidPrior_indicator_eq (ι := ι) (R := R)
    (h := fun y => bdF' b d ρ y / (bdF b d ρ y ^ 2 * (1 - 1 / bdF b d ρ R))) (fun y hy => by
      have hR : 0 < R := hy.1.trans hy.2
      have hFR : 1 < bdF b d ρ R := one_lt_bdF hρb hR
      have hden : 0 < 1 - 1 / bdF b d ρ R := by
        rw [sub_pos, div_lt_one (one_pos.trans hFR)]; exact hFR
      exact div_nonneg (by unfold bdF'; positivity) (mul_nonneg (sq_nonneg _) hden.le))

/-! ### The coalescent -/

theorem stepDens_ne_zero {θ : ℝ} (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) (σ : ℝ) (h : stepDens θ 𝒜 T t₀ p σ ≠ 0) : pairStart T t₀ p < σ := by
  by_contra hc
  exact h (by unfold stepDens firstRingDens; rw [if_neg hc])

/-- **The density of the coalescent with a constant size and dated tips, over the intervals between
events**: at every tree sampled at the ages `s`, with `x` the heights of the tree in order of rank,
`treeDens θ s 0 t = θ^{-(n-1)} exp(-(1/θ) ∑_{i<m} C(k_i, 2) (τ_{i+1} - τ_i))`. -/
theorem treeDens_eq_intervals [Nonempty ι] {θ : ℝ} (hθ : 0 < θ) {s : ι → ℝ} (hs : ∀ a, 0 ≤ s a)
    (t : TimeTree ι) (h : treeDens θ s 0 t ≠ 0) :
    treeDens θ s 0 t = ENNReal.ofReal (1 / θ ^ (Fintype.card ι - 1) * Real.exp (-(1 / θ *
      ∑ i ∈ Finset.range (eventCount s (rankHeights t.toGen (Fintype.card ι - 1))),
        ((intervalLineages s (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
          (eventTime s (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1)
            - eventTime s (rankHeights t.toGen (Fintype.card ι - 1)) i)))) := by
  rw [treeDens_eq_rankTreeDens] at h ⊢
  obtain ⟨r, -, hr⟩ := rankTreeDens_of_ne_zero h
  rw [hr] at h ⊢
  set x := rankHeights t.toGen (Fintype.card ι - 1)
  obtain ⟨hL, -, -⟩ := historyOf_spec r.1 r.2
  unfold rankDens at h ⊢
  have hOK : histOK (Fintype.card ι - 1) (singletons ι) (startGen s) 0 (historyOf r.1) x := by
    rw [histDens_eq_histDensOf] at h
    exact histOK_of_histDensOf_ne_zero (fun 𝒜 T t₀ p σ => stepDens_ne_zero 𝒜 T t₀ p σ) _ _ _ _ _ _ h
  rw [histDens_eq_histExp hθ _ _ _ _ _ _ hOK,
    histExp_eq_sum_intervals (I := fun u => u) (fun _ _ h => h) hs hL hOK]

/-- **The density of the coalescent with a population size and dated tips, over the intervals
between events**: at every tree sampled at the ages `s`,
`popDens f s 0 t = ∏_j N(x_j)⁻¹ · exp(-∑_{i<m} C(k_i, 2) (I τ_{i+1} - I τ_i))`, `I` the
intensity. -/
theorem popDens_eq_intervals [Nonempty ι] (f : SizeFun) {s : ι → ℝ} (hs : ∀ a, 0 ≤ s a)
    (t : TimeTree ι) (h : popDens f s 0 t ≠ 0) :
    popDens f s 0 t = ENNReal.ofReal
      ((∏ j, (f.N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
        ∑ i ∈ Finset.range (eventCount s (rankHeights t.toGen (Fintype.card ι - 1))),
          ((intervalLineages s (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
            (f.intensity (eventTime s (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
              - f.intensity (eventTime s (rankHeights t.toGen (Fintype.card ι - 1)) i)))) := by
  have e : popDens f s 0 = rankTreeDens (rankDensOf (popStepDens f) s 0) := rfl
  rw [e] at h ⊢
  obtain ⟨r, -, hr⟩ := rankTreeDens_of_ne_zero h
  rw [hr] at h ⊢
  set x := rankHeights t.toGen (Fintype.card ι - 1)
  obtain ⟨hL, -, -⟩ := historyOf_spec r.1 r.2
  unfold rankDensOf at h ⊢
  have hOK : histOK (Fintype.card ι - 1) (singletons ι) (startGen s) 0 (historyOf r.1) x :=
    histOK_of_histDensOf_ne_zero
      (fun 𝒜 T t₀ p σ hne => (popStepDens_ne_zero_iff f 𝒜 T t₀ p σ).1 hne) _ _ _ _ _ _ h
  rw [histDensOf_popStepDens_eq_histExp f _ _ _ _ _ _ le_rfl hOK,
    histExp_eq_sum_intervals f.strictMono_intensity.monotone hs hL hOK]

namespace Spec

/-- **`Z` as an integral**: the probability that the coalescent with the size `f` completes is the
integral of the interval form of the density over the reference measure, which agrees with
`popDens` at almost every tree (`ae_sampledAt_refMeasure`). -/
theorem popNorm_eq_lintegral [Nonempty ι] (f : SizeFun) {s : ι → ℝ} (hs : ∀ a, 0 ≤ s a) :
    popNorm f s 0 = ∫⁻ t, ENNReal.ofReal
      ((∏ j, (f.N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount s (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages s (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              (f.intensity (eventTime s (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - f.intensity (eventTime s (rankHeights t.toGen (Fintype.card ι - 1)) i)))) ∂refMeasure s := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_sampledAt_refMeasure s] with t ht
  exact popDens_eq_intervals f hs t (popDens_ne_zero_of_sampledAt f hs ht)

variable [Nonempty ι]

/-! ### Yule -/

/-- **The density of `Yule(birthRate = b, taxa)`**, at every tree sampled at the ages `s`:
`2^{n-1}/(n-1)! · e^{-b x_{n-2}} ∏_j b e^{-b x_j}`, with `x_0 < … < x_{n-2}` the heights of the
interior nodes in order of rank, `x_{n-2}` the root. -/
@[phylospec_display yule]
theorem yule_density (hn : 2 ≤ Fintype.card ι) (b : PositiveReal) (t : TimeTree ι)
    (ht : SampledAt (fun _ => (0 : ℝ)) t) :
    (yule hn).dens b t = ENNReal.ofReal
      (2 ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1)! : ℝ) *
        Real.exp (-(b * rankHeights t.toGen (Fintype.card ι - 1) ⟨Fintype.card ι - 2, by omega⟩)) *
        ∏ j, b * Real.exp (-(b * rankHeights t.toGen (Fintype.card ι - 1) j))) := by
  classical
  change yuleTaxaDens b.1 t = _
  obtain ⟨htu, hd, hst⟩ := ht
  have hr : (t.toRanked hd).tips = Finset.univ := by rw [TimeTree.tips_toRanked]; exact htu
  have he := rankedOfGen_eq t htu rfl hd
  have hOK := histOK_tree t htu hd fun a => (hst a).ge
  unfold yuleTaxaDens rankTreeDens
  rw [Finset.sum_eq_single ⟨_, hr⟩]
  rotate_left
  · intro r _ hne
    rw [if_neg]
    rw [he]
    intro h
    exact hne (Subtype.ext (Option.some_inj.1 h).symm)
  · intro h; exact absurd (Finset.mem_univ _) h
  rw [if_pos he]
  set x := rankHeights t.toGen (Fintype.card ι - 1)
  have hx : x ∈ posIncr (Fintype.card ι - 1) :=
    ⟨strictMono_rankHeights_toGen t htu hd, histOK_lt _ _ _ _ _ _ hOK⟩
  have hb := b.2
  unfold yuleTaxaG
  beta_reduce
  rw [Set.indicator_of_mem hx, yuleConst_eq (by omega)]
  have htop : topHeight x = x ⟨Fintype.card ι - 2, by omega⟩ := by
    unfold topHeight; rw [dif_pos (by omega)]
  rw [htop, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (mul_pos hb (Real.exp_pos _)).le),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-! ### Birth-death and Yule, conditioned on the root age -/

/-- **The density of `BirthDeath(birthRate = b, deathRate = d, samplingProbability = ρ,
rootAge = R)`**: the ranked tree is uniform, the root is at `R`, and the heights
`0 < y_0 < … < y_{n-3} < R` below the root have the density
`(n-2)! 2^{n-1} / (n! (n-1)!) ∏_j F'(y_j) / (F(y_j)² (1 - 1/F(R)))`. -/
@[phylospec_display birthDeathRootAge]
theorem birthDeathRootAge_density (b : PositiveReal) (d : NonNegativeReal) (ρ : PosProbability)
    (R : PositiveReal) :
    birthDeathRootAge (ι := ι) (b, d, ρ, R)
      = Measure.sum fun r : RankedTrees ι =>
        (((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).restrict
            {y | StrictMono y ∧ ∀ j, 0 < y j ∧ y j < R}).withDensity fun y => ENNReal.ofReal
          (((Fintype.card ι - 2)! : ℝ) * 2 ^ (Fintype.card ι - 1)
              / ((Fintype.card ι)! * (Fintype.card ι - 1)!) *
            ∏ j, bdF' b d ρ (y j) / (bdF b d ρ (y j) ^ 2 * (1 - 1 / bdF b d ρ R)))).map
          fun y => treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights R y) := by
  rw [birthDeathRootAge_apply]
  exact bdRootPrior_eq_sum (mul_pos ρ.2.1 b.2)

/-- `F(t) = 1 + ρ b ∫₀ᵗ e^{(b - d) s} ds`. -/
@[phylospec_display birthDeathRootAge]
theorem birthDeathRootAge_F (b : PositiveReal) (d : NonNegativeReal) (ρ : PosProbability)
    (t : ℝ) :
    bdF b d ρ t = 1 + ρ * b * ∫ s in (0 : ℝ)..t, Real.exp ((b - d) * s) := rfl

/-- `F'(t) = ρ b e^{(b - d) t}`. -/
@[phylospec_display birthDeathRootAge]
theorem birthDeathRootAge_F' (b : PositiveReal) (d : NonNegativeReal) (ρ : PosProbability)
    (t : ℝ) :
    bdF' b d ρ t = ρ * b * Real.exp ((b - d) * t) := rfl

/-- **The density of `BirthDeath(diversificationRate = r, turnover = ε, samplingProbability = ρ,
rootAge = R)`**: that of `birthDeathRootAge` at the birth rate `r / (1 - ε)` and the death rate
`ε r / (1 - ε)`. -/
@[phylospec_display birthDeathRootAgeDivTurnover]
theorem birthDeathRootAgeDivTurnover_density (r : PositiveReal) (ε : Turnover)
    (ρ : PosProbability) (R : PositiveReal) :
    birthDeathRootAgeDivTurnover (ι := ι) (r, ε, ρ, R)
      = Measure.sum fun q : RankedTrees ι =>
        (((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).restrict
            {y | StrictMono y ∧ ∀ j, 0 < y j ∧ y j < R}).withDensity fun y => ENNReal.ofReal
          (((Fintype.card ι - 2)! : ℝ) * 2 ^ (Fintype.card ι - 1)
              / ((Fintype.card ι)! * (Fintype.card ι - 1)!) *
            ∏ j, bdF' (r / (1 - ε)) (ε * (r / (1 - ε))) ρ (y j)
              / (bdF (r / (1 - ε)) (ε * (r / (1 - ε))) ρ (y j) ^ 2
                * (1 - 1 / bdF (r / (1 - ε)) (ε * (r / (1 - ε))) ρ R)))).map
          fun y => treeOfHeights (fun _ : ι => (0 : ℝ)) q.1 (rootHeights R y) := by
  rw [birthDeathRootAgeDivTurnover_apply, birthDeathRootAge_apply]
  exact bdRootPrior_eq_sum (mul_pos ρ.2.1 (div_pos r.2 (by linarith [ε.2.2])))

/-- With a diversification rate and a turnover, `F(t) = 1 + ρ r/(1 - ε) ∫₀ᵗ e^{r s} ds`. -/
@[phylospec_display birthDeathRootAgeDivTurnover]
theorem birthDeathRootAgeDivTurnover_F (r : PositiveReal) (ε : Turnover) (ρ : PosProbability)
    (t : ℝ) :
    bdF (r / (1 - ε)) (ε * (r / (1 - ε))) ρ t
      = 1 + ρ * (r / (1 - ε)) * ∫ s in (0 : ℝ)..t, Real.exp (r * s) := by
  have h1 : (1 : ℝ) - ε ≠ 0 := by linarith [ε.2.2]
  have e : (r : ℝ) / (1 - ε) - ε * (r / (1 - ε)) = r := by field_simp
  unfold bdF
  rw [e]

/-- With a diversification rate and a turnover, `F'(t) = ρ r/(1 - ε) e^{r t}`. -/
@[phylospec_display birthDeathRootAgeDivTurnover]
theorem birthDeathRootAgeDivTurnover_F' (r : PositiveReal) (ε : Turnover) (ρ : PosProbability)
    (t : ℝ) :
    bdF' (r / (1 - ε)) (ε * (r / (1 - ε))) ρ t = ρ * (r / (1 - ε)) * Real.exp (r * t) := by
  have h1 : (1 : ℝ) - ε ≠ 0 := by linarith [ε.2.2]
  have e : (r : ℝ) / (1 - ε) - ε * (r / (1 - ε)) = r := by field_simp
  unfold bdF'
  rw [e]

/-! ### Birth-death, conditioned on the number of taxa only -/

/-- The density of the birth-death prior conditioned on the number of taxa, at a tree sampled at the
present: the generic form, for both overloads. -/
theorem bdTaxaDens_sampledAt (hn : 2 ≤ Fintype.card ι) (b d ρ : ℝ) (hρb : 0 < ρ * b)
    (t : TimeTree ι) (ht : SampledAt (fun _ => (0 : ℝ)) t) :
    bdTaxaDens b d ρ t = ENNReal.ofReal
      (2 ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1)! : ℝ) *
        ((bdWInf b d ρ - bdW b d ρ (rankHeights t.toGen (Fintype.card ι - 1) ⟨Fintype.card ι - 2, by omega⟩))
          / bdWInf b d ρ ^ Fintype.card ι) *
        ∏ j, bdF' b d ρ (rankHeights t.toGen (Fintype.card ι - 1) j) / bdF b d ρ (rankHeights t.toGen (Fintype.card ι - 1) j) ^ 2) := by
  classical
  obtain ⟨htu, hd, hst⟩ := ht
  have hr : (t.toRanked hd).tips = Finset.univ := by rw [TimeTree.tips_toRanked]; exact htu
  have he := rankedOfGen_eq t htu rfl hd
  have hOK := histOK_tree t htu hd fun a => (hst a).ge
  unfold bdTaxaDens rankTreeDens
  rw [Finset.sum_eq_single ⟨_, hr⟩]
  rotate_left
  · intro r _ hne
    rw [if_neg]
    rw [he]
    intro h
    exact hne (Subtype.ext (Option.some_inj.1 h).symm)
  · intro h; exact absurd (Finset.mem_univ _) h
  rw [if_pos he]
  set x := rankHeights t.toGen (Fintype.card ι - 1)
  have hx : x ∈ posIncr (Fintype.card ι - 1) :=
    ⟨strictMono_rankHeights_toGen t htu hd, histOK_lt _ _ _ _ _ _ hOK⟩
  unfold bdTaxaG
  beta_reduce
  rw [Set.indicator_of_mem hx, yuleConst_eq (by omega)]
  have htop : topHeight x = x ⟨Fintype.card ι - 2, by omega⟩ := by
    unfold topHeight; rw [dif_pos (by omega)]
  have hR0 : 0 < x ⟨Fintype.card ι - 2, by omega⟩ := hx.2 _
  have hI := bdWInf_pos (d := d) hρb
  have hIu : 0 ≤ bdWInf b d ρ - bdW b d ρ (x ⟨Fintype.card ι - 2, by omega⟩) := by
    linarith [bdW_le_bdWInf (d := d) hρb hR0.le]
  have hq : ∀ j, 0 ≤ bdF' b d ρ (x j) / bdF b d ρ (x j) ^ 2 := fun j => by
    have := bdF_pos (d := d) hρb (hx.2 j).le
    unfold bdF'; positivity
  rw [htop, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => hq j),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- **The density of `BirthDeath(birthRate = b, deathRate = d, samplingProbability = ρ, taxa)`**,
without a root age, at every tree sampled at the present:
`2^{n-1}/(n-1)! · (W∞ - W(x_{n-2}))/W∞ⁿ · ∏_j F'(x_j)/F(x_j)²`, with `x_0 < … < x_{n-2}` the
heights of the interior nodes in order of rank, `x_{n-2}` the root. -/
@[phylospec_display birthDeathTaxa]
theorem birthDeathTaxa_density (hn : 2 ≤ Fintype.card ι) (b : PositiveReal) (d : NonNegativeReal)
    (ρ : PosProbability) (t : TimeTree ι) (ht : SampledAt (fun _ => (0 : ℝ)) t) :
    (birthDeathTaxa hn).dens (b, d, ρ) t = ENNReal.ofReal
      (2 ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1)! : ℝ) *
        ((bdWInf b d ρ - bdW b d ρ (rankHeights t.toGen (Fintype.card ι - 1) ⟨Fintype.card ι - 2, by omega⟩))
          / bdWInf b d ρ ^ Fintype.card ι) *
        ∏ j, bdF' b d ρ (rankHeights t.toGen (Fintype.card ι - 1) j) / bdF b d ρ (rankHeights t.toGen (Fintype.card ι - 1) j) ^ 2) :=
  bdTaxaDens_sampledAt hn b d ρ (mul_pos ρ.2.1 b.2) t ht

/-- `W(t) = 1 - 1/F(t)`. -/
@[phylospec_display birthDeathTaxa birthDeathTaxaDivTurnover]
theorem birthDeathTaxa_W (b d ρ t : ℝ) : bdW b d ρ t = 1 - 1 / bdF b d ρ t := rfl

/-- `W∞ = ρ b / (ρ b + (d - b)⁺)`, the limit of `W(t)` (`tendsto_bdW`). -/
@[phylospec_display birthDeathTaxa]
theorem birthDeathTaxa_Winf (b : PositiveReal) (d : NonNegativeReal) (ρ : PosProbability) :
    bdWInf b d ρ = ρ * b / (ρ * b + max ((d : ℝ) - b) 0) := rfl

/-- `F(t) = 1 + ρ b ∫₀ᵗ e^{(b - d) s} ds`. -/
@[phylospec_display birthDeathTaxa]
theorem birthDeathTaxa_F (b : PositiveReal) (d : NonNegativeReal) (ρ : PosProbability) (t : ℝ) :
    bdF b d ρ t = 1 + ρ * b * ∫ s in (0 : ℝ)..t, Real.exp ((b - d) * s) := rfl

/-- `F'(t) = ρ b e^{(b - d) t}`. -/
@[phylospec_display birthDeathTaxa]
theorem birthDeathTaxa_F' (b : PositiveReal) (d : NonNegativeReal) (ρ : PosProbability) (t : ℝ) :
    bdF' b d ρ t = ρ * b * Real.exp ((b - d) * t) := rfl

/-- **The density of `BirthDeath(diversificationRate = r, turnover = ε, samplingProbability = ρ,
taxa)`**, without a root age: that of `birthDeathTaxa` at the birth rate `r / (1 - ε)` and the
death rate `ε r / (1 - ε)`. -/
@[phylospec_display birthDeathTaxaDivTurnover]
theorem birthDeathTaxaDivTurnover_density (hn : 2 ≤ Fintype.card ι) (r : PositiveReal)
    (ε : Turnover) (ρ : PosProbability) (t : TimeTree ι) (ht : SampledAt (fun _ => (0 : ℝ)) t) :
    (birthDeathTaxaDivTurnover hn).dens (r, ε, ρ) t = ENNReal.ofReal
      (2 ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1)! : ℝ) *
        ((bdWInf (r / (1 - ε)) (ε * (r / (1 - ε))) ρ
            - bdW (r / (1 - ε)) (ε * (r / (1 - ε))) ρ (rankHeights t.toGen (Fintype.card ι - 1) ⟨Fintype.card ι - 2, by omega⟩))
          / bdWInf (r / (1 - ε)) (ε * (r / (1 - ε))) ρ ^ Fintype.card ι) *
        ∏ j, bdF' (r / (1 - ε)) (ε * (r / (1 - ε))) ρ (rankHeights t.toGen (Fintype.card ι - 1) j)
          / bdF (r / (1 - ε)) (ε * (r / (1 - ε))) ρ (rankHeights t.toGen (Fintype.card ι - 1) j) ^ 2) :=
  bdTaxaDens_sampledAt hn _ _ _ (mul_pos ρ.2.1 (div_pos r.2 (by linarith [ε.2.2]))) t ht

/-- With a diversification rate and a turnover, `W∞ = 1`: the death rate is below the birth rate. -/
@[phylospec_display birthDeathTaxaDivTurnover]
theorem birthDeathTaxaDivTurnover_Winf (r : PositiveReal) (ε : Turnover) (ρ : PosProbability) :
    bdWInf (r / (1 - ε)) (ε * (r / (1 - ε))) ρ = 1 := by
  have h1 : (0 : ℝ) < 1 - ε := by linarith [ε.2.2]
  have hb : (0 : ℝ) < r / (1 - ε) := div_pos r.2 h1
  have hm : max ((ε : ℝ) * (r / (1 - ε)) - r / (1 - ε)) 0 = 0 :=
    max_eq_right (by nlinarith [ε.2.2])
  rw [bdWInf, hm, add_zero, div_self (mul_pos ρ.2.1 hb).ne']

/-- With a diversification rate and a turnover, `F(t) = 1 + ρ r/(1 - ε) ∫₀ᵗ e^{r s} ds`. -/
@[phylospec_display birthDeathTaxaDivTurnover]
theorem birthDeathTaxaDivTurnover_F (r : PositiveReal) (ε : Turnover) (ρ : PosProbability)
    (t : ℝ) :
    bdF (r / (1 - ε)) (ε * (r / (1 - ε))) ρ t
      = 1 + ρ * (r / (1 - ε)) * ∫ s in (0 : ℝ)..t, Real.exp (r * s) :=
  birthDeathRootAgeDivTurnover_F r ε ρ t

/-- With a diversification rate and a turnover, `F'(t) = ρ r/(1 - ε) e^{r t}`. -/
@[phylospec_display birthDeathTaxaDivTurnover]
theorem birthDeathTaxaDivTurnover_F' (r : PositiveReal) (ε : Turnover) (ρ : PosProbability)
    (t : ℝ) :
    bdF' (r / (1 - ε)) (ε * (r / (1 - ε))) ρ t = ρ * (r / (1 - ε)) * Real.exp (r * t) :=
  birthDeathRootAgeDivTurnover_F' r ε ρ t

/-- **The density of `Yule(birthRate = b, rootAge = R)`**: the ranked tree is uniform, the root is
at `R`, and the heights `0 < y_0 < … < y_{n-3} < R` below the root have the density
`(n-2)! 2^{n-1} / (n! (n-1)!) ∏_j b e^{-b y_j} / (1 - e^{-b R})`. -/
@[phylospec_display yuleRootAge]
theorem yuleRootAge_density (b R : PositiveReal) :
    yuleRootAge (ι := ι) (b, R)
      = Measure.sum fun r : RankedTrees ι =>
        (((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).restrict
            {y | StrictMono y ∧ ∀ j, 0 < y j ∧ y j < R}).withDensity fun y => ENNReal.ofReal
          (((Fintype.card ι - 2)! : ℝ) * 2 ^ (Fintype.card ι - 1)
              / ((Fintype.card ι)! * (Fintype.card ι - 1)!) *
            ∏ j, b * Real.exp (-(b * y j)) / (1 - Real.exp (-(b * R))))).map
          fun y => treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights R y) := by
  rw [yuleRootAge_apply]
  unfold yuleRootPrior bdRootPrior
  have hg : bdDepth (b : ℝ) 0 1 R = (Set.Ioo 0 (R : ℝ)).indicator fun y =>
      ENNReal.ofReal (b * Real.exp (-(b * y)) / (1 - Real.exp (-(b * R)))) :=
    funext fun x => yuleDepth_eq b.2 R x
  rw [hg]
  exact rootIidPrior_indicator_eq (ι := ι) (R := (R : ℝ))
    (h := fun y => b * Real.exp (-(b * y)) / (1 - Real.exp (-(b * R)))) fun y _ => by
      have hbR : 0 < (b : ℝ) * R := mul_pos b.2 R.2
      have : Real.exp (-(b * R)) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      exact div_nonneg (mul_pos b.2 (Real.exp_pos _)).le (by linarith)

/-! ### Fossilized birth-death given the taxa and their ages: PhyloSpec's `FossilizedBirthDeath`

The functions `w`, `p₀`, `g`, `B`, `B'`, `c₁`, `c₂` and the indicators `a_i`, `b_j` are those of the
laws conditioned on the number of taxa, and their display theorems, below, are shared. The symbols
that depend on the ages are defined here. -/

open Classical in
/-- **The density of `FossilizedBirthDeath(speciationRate = λ, extinctionRate = μ,
serialSamplingRate = ψ, samplingProbability = ρ, rootAge = R, taxa)`**, for taxa of ages `d`: for each set `A` of sampled
ancestors and each ranked tree carrying it below the root at `R`, the heights `0 < y_0 < … < y_{n-3}
< R` of the vertices below the root have the density `1/Z · ∏_i (ψ/2 for a sampled ancestor, w(d_i)
for a tip) · ∏_j (λ g(y_j) for a branching)`. -/
@[phylospec_display fbdGivenAges]
theorem fbdGivenAges_density (d : ι → NonNegativeReal) («λ» μ : PositiveReal) (ψ : PositiveReal)
    (ρ : Probability)
    (R : PositiveReal) (h : (∀ i, (d i : ℝ) < R) ∧ ((ρ : ℝ) = 0 → ∀ i, 0 < (d i : ℝ))) :
    fbdGivenAges d ⟨(«λ», μ, ψ, ρ, R), h⟩
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          (((saRootHeightMeasure (fun i => (d i : ℝ)) A τ.1).restrict
            (agesRootSupport (fun i => (d i : ℝ)) A τ.1 R)).withDensity fun y =>
              1 / fbdRootAgesNorm «λ» μ ψ ρ 0 R (fun i => (d i : ℝ)) *
              (∏ i, ENNReal.ofReal (if saAncestor A i = 1 then (ψ : ℝ) / 2
                else saTip «λ» μ ψ ρ 0 (d i))) *
              ∏ j : Fin (Fintype.card ι - 2), ENNReal.ofReal (if saAncestorNode τ.1 A j = 1 then 1
                else («λ» : ℝ) * bdsG «λ» μ ψ ρ (y j))).map
                  (saTreeOfRoot (fun i => (d i : ℝ)) A τ.1 R)
        else 0 :=
  saRootPrior_eq_sum _ _

/-- The normaliser: `Z = Ψ_k''(u(R)) / 2^{n-1}`, for distinct fossil ages and at least one extant
taxon (`fbdRootAgesNorm_eq_rec`). -/
@[phylospec_display fbdGivenAges]
theorem fbdGivenAges_Z (hn : 2 ≤ Fintype.card ι) (d : ι → NonNegativeReal)
    («λ» μ : PositiveReal) (ψ : PositiveReal)
    (ρ : Probability) (R : PositiveReal) (hR : ∀ i, (d i : ℝ) < R)
    (hinj : ∀ i j, (d i : ℝ) = d j → (d i : ℝ) ≠ 0 → i = j) (h0 : ∃ i, (d i : ℝ) = 0) :
    fbdRootAgesNorm «λ» μ ψ ρ 0 R (fun i => (d i : ℝ))
      = ENNReal.ofReal (agesPsi'' «λ» μ ψ ρ (fun i => (d i : ℝ))
          (fossilNum (fun i => (d i : ℝ))) (agesU «λ» μ ψ ρ R) / 2 ^ (Fintype.card ι - 1)) :=
  fbdRootAgesNorm_eq_agesPsi (bdsrParams_zero «λ».2 (μ.2).le ψ.2 ρ.2.1 ρ.2.2) «λ».2 ψ.2 hn
    (fun i => (d i).2) hR hinj h0

open Classical in
/-- **The density of `FossilizedBirthDeath(speciationRate = λ, extinctionRate = μ,
serialSamplingRate = ψ, samplingProbability = ρ, taxa)`**, without a root age, for taxa of ages `d`, one at least extant: for
each set `A` of sampled ancestors and each ranked tree carrying it, the heights `0 < y_0 < … <
y_{n-2}` of the `n - 1` vertices have the density `ḡ(M)/Z · ∏_i (ψ/2 for a sampled ancestor, w(d_i)
for a tip) · ∏_j (λ g(y_j) for a branching)`, `ḡ(M)` the origin's factor integrated over the origins
above the root vertex. -/
@[phylospec_display fbdGivenAgesTaxa]
theorem fbdGivenAgesTaxa_density (d : ι → NonNegativeReal)
    (h0 : ∃ i, (d i : ℝ) = 0) («λ» μ : PositiveReal) (ψ : PositiveReal)
    (ρ : PosProbability) :
    (fbdGivenAgesTaxa d h0).law («λ», μ, ψ, ρ)
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          (((saHeightMeasure (fun i => (d i : ℝ)) A τ.1).restrict
            (agesSupport (fun i => (d i : ℝ)) A τ.1)).withDensity fun y =>
              ENNReal.ofReal (bdsGTail «λ» μ ψ ρ (agesRootHeight y))
                / fbdAgesNorm «λ» μ ψ ρ 0 (fun i => (d i : ℝ)) *
              (∏ i, ENNReal.ofReal (if saAncestor A i = 1 then (ψ : ℝ) / 2
                else saTip «λ» μ ψ ρ 0 (d i))) *
              ∏ j : Fin (Fintype.card ι - 1), ENNReal.ofReal (if saAncestorNode τ.1 A j = 1 then 1
                else («λ» : ℝ) * bdsG «λ» μ ψ ρ (y j))).map
                  (saTreeOf (fun i => (d i : ℝ)) A τ.1)
        else 0 := by
  rw [fbdGivenAgesTaxa_law]
  exact fbdAgesLaw_eq_sum «λ».2 ψ.2 ρ.2.1.le (fun i => (d i).2) h0

/-- The normaliser: `Z = Ψ_k(λ ḡ(0)) / (λ 2^{n-1})`, for distinct fossil ages and at least one
extant taxon (`fbdAgesNorm_eq_rec`). -/
@[phylospec_display fbdGivenAgesTaxa]
theorem fbdGivenAgesTaxa_Z (d : ι → NonNegativeReal) («λ» μ : PositiveReal) (ψ : PositiveReal)
    (ρ : PosProbability)
    (hinj : ∀ i j, (d i : ℝ) = d j → (d i : ℝ) ≠ 0 → i = j) (h0 : ∃ i, (d i : ℝ) = 0) :
    fbdAgesNorm «λ» μ ψ ρ 0 (fun i => (d i : ℝ))
      = ENNReal.ofReal (agesPsi «λ» μ ψ ρ (fun i => (d i : ℝ))
          (fossilNum (fun i => (d i : ℝ))) ((«λ» : ℝ) * bdsGTail «λ» μ ψ ρ 0)
            / ((«λ» : ℝ) * 2 ^ (Fintype.card ι - 1))) :=
  fbdAgesNorm_eq_agesPsi (bdsrParams_zero «λ».2 (μ.2).le ψ.2 ρ.2.1.le ρ.2.2) «λ».2 ψ.2
    (fun i => (d i).2) hinj h0

open Classical in
/-- **The density of `FossilizedBirthDeath(diversificationRate = r, turnover = ε,
serialSamplingRate = ψ, samplingProbability = ρ, rootAge = R, taxa)`**, for taxa of ages `d`: for each set `A` of sampled
ancestors and each ranked tree carrying it below the root at `R`, the heights `0 < y_0 < … < y_{n-3}
< R` of the vertices below the root have the density `1/Z · ∏_i (ψ/2 for a sampled ancestor, w(d_i)
for a tip) · ∏_j (λ g(y_j) for a branching)`. -/
@[phylospec_display fbdGivenAgesDivTurnover]
theorem fbdGivenAgesDivTurnover_density (d : ι → NonNegativeReal) (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal)
    (ρ : Probability)
    (R : PositiveReal) (h : (∀ i, (d i : ℝ) < R) ∧ ((ρ : ℝ) = 0 → ∀ i, 0 < (d i : ℝ))) :
    fbdGivenAgesDivTurnover d ⟨(r, ε, ψ, ρ, R), h⟩
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          (((saRootHeightMeasure (fun i => (d i : ℝ)) A τ.1).restrict
            (agesRootSupport (fun i => (d i : ℝ)) A τ.1 R)).withDensity fun y =>
              1 / fbdRootAgesNorm ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 R (fun i => (d i : ℝ)) *
              (∏ i, ENNReal.ofReal (if saAncestor A i = 1 then (ψ : ℝ) / 2
                else saTip ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 (d i))) *
              ∏ j : Fin (Fintype.card ι - 2), ENNReal.ofReal (if saAncestorNode τ.1 A j = 1 then 1
                else ((r : ℝ) / (1 - ε)) * bdsG ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ (y j))).map
                  (saTreeOfRoot (fun i => (d i : ℝ)) A τ.1 R)
        else 0 :=
  saRootPrior_eq_sum _ _

/-- The normaliser: `Z = Ψ_k''(u(R)) / 2^{n-1}`, for distinct fossil ages and at least one extant
taxon (`fbdRootAgesNorm_eq_rec`). -/
@[phylospec_display fbdGivenAgesDivTurnover]
theorem fbdGivenAgesDivTurnover_Z (hn : 2 ≤ Fintype.card ι) (d : ι → NonNegativeReal)
    (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal)
    (ρ : Probability) (R : PositiveReal) (hR : ∀ i, (d i : ℝ) < R)
    (hinj : ∀ i j, (d i : ℝ) = d j → (d i : ℝ) ≠ 0 → i = j) (h0 : ∃ i, (d i : ℝ) = 0) :
    fbdRootAgesNorm ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 R (fun i => (d i : ℝ))
      = ENNReal.ofReal (agesPsi'' ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ (fun i => (d i : ℝ))
          (fossilNum (fun i => (d i : ℝ))) (agesU ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ R) / 2 ^ (Fintype.card ι - 1)) :=
  fbdRootAgesNorm_eq_agesPsi (bdsrParams_zero (div_pos r.2 (sub_pos.2 ε.2.2)) ((mul_pos ε.2.1 (div_pos r.2 (sub_pos.2 ε.2.2)))).le ψ.2 ρ.2.1 ρ.2.2) (div_pos r.2 (sub_pos.2 ε.2.2)) ψ.2 hn
    (fun i => (d i).2) hR hinj h0

open Classical in
/-- **The density of `FossilizedBirthDeath(diversificationRate = r, turnover = ε,
serialSamplingRate = ψ, samplingProbability = ρ, taxa)`**, without a root age, for taxa of ages `d`, one at least extant: for
each set `A` of sampled ancestors and each ranked tree carrying it, the heights `0 < y_0 < … <
y_{n-2}` of the `n - 1` vertices have the density `ḡ(M)/Z · ∏_i (ψ/2 for a sampled ancestor, w(d_i)
for a tip) · ∏_j (λ g(y_j) for a branching)`, `ḡ(M)` the origin's factor integrated over the origins
above the root vertex. -/
@[phylospec_display fbdGivenAgesTaxaDivTurnover]
theorem fbdGivenAgesTaxaDivTurnover_density (d : ι → NonNegativeReal)
    (h0 : ∃ i, (d i : ℝ) = 0) (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal)
    (ρ : PosProbability) :
    (fbdGivenAgesTaxaDivTurnover d h0).law (r, ε, ψ, ρ)
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          (((saHeightMeasure (fun i => (d i : ℝ)) A τ.1).restrict
            (agesSupport (fun i => (d i : ℝ)) A τ.1)).withDensity fun y =>
              ENNReal.ofReal (bdsGTail ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ (agesRootHeight y))
                / fbdAgesNorm ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 (fun i => (d i : ℝ)) *
              (∏ i, ENNReal.ofReal (if saAncestor A i = 1 then (ψ : ℝ) / 2
                else saTip ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 (d i))) *
              ∏ j : Fin (Fintype.card ι - 1), ENNReal.ofReal (if saAncestorNode τ.1 A j = 1 then 1
                else ((r : ℝ) / (1 - ε)) * bdsG ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ (y j))).map
                  (saTreeOf (fun i => (d i : ℝ)) A τ.1)
        else 0 := by
  rw [fbdGivenAgesTaxaDivTurnover_law, fbdGivenAgesTaxa_law]
  exact fbdAgesLaw_eq_sum (div_pos r.2 (sub_pos.2 ε.2.2)) ψ.2 ρ.2.1.le (fun i => (d i).2) h0

/-- The normaliser: `Z = Ψ_k(λ ḡ(0)) / (λ 2^{n-1})`, for distinct fossil ages and at least one
extant taxon (`fbdAgesNorm_eq_rec`). -/
@[phylospec_display fbdGivenAgesTaxaDivTurnover]
theorem fbdGivenAgesTaxaDivTurnover_Z (d : ι → NonNegativeReal) (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal)
    (ρ : PosProbability)
    (hinj : ∀ i j, (d i : ℝ) = d j → (d i : ℝ) ≠ 0 → i = j) (h0 : ∃ i, (d i : ℝ) = 0) :
    fbdAgesNorm ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 (fun i => (d i : ℝ))
      = ENNReal.ofReal (agesPsi ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ (fun i => (d i : ℝ))
          (fossilNum (fun i => (d i : ℝ))) (((r : ℝ) / (1 - ε)) * bdsGTail ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0)
            / (((r : ℝ) / (1 - ε)) * 2 ^ (Fintype.card ι - 1))) :=
  fbdAgesNorm_eq_agesPsi (bdsrParams_zero (div_pos r.2 (sub_pos.2 ε.2.2)) ((mul_pos ε.2.1 (div_pos r.2 (sub_pos.2 ε.2.2)))).le ψ.2 ρ.2.1.le ρ.2.2) (div_pos r.2 (sub_pos.2 ε.2.2)) ψ.2
    (fun i => (d i).2) hinj h0

/-- The start of the recursion for the normaliser: `Ψ_0(y) = (m - 1)! (4ρ)^m y^m`, `m` the number of
extant taxa. -/
@[phylospec_display fbdGivenAges fbdGivenAgesTaxa]
theorem fbdGivenAges_Psi0 (d : ι → NonNegativeReal) («λ» μ : PositiveReal) (ψ : PositiveReal)
    (ρ : Probability) (y : ℝ) :
    agesPsi «λ» μ ψ ρ (fun i => (d i : ℝ)) 0 y
      = ((extantNum (fun i => (d i : ℝ)) - 1)! : ℝ) * (4 * (ρ : ℝ)) ^ extantNum (fun i => (d i : ℝ))
          * y ^ extantNum (fun i => (d i : ℝ)) :=
  agesPsi_zero _ y

/-- The step of the recursion, for `i < k`: the fossil of age `s_i` is a sampled ancestor (`ψ`) or a
tip (`w`) of a lineage, and `Ψ_i'` is the derivative of `Ψ_i` (`hasDerivAt_agesPsi`). -/
@[phylospec_display fbdGivenAges fbdGivenAgesTaxa]
theorem fbdGivenAges_Psi (d : ι → NonNegativeReal) («λ» μ : PositiveReal) (ψ : PositiveReal)
    (ρ : Probability) (y : ℝ) (i : ℕ)
    (hi : i < fossilNum (fun i => (d i : ℝ))) :
    agesPsi «λ» μ ψ ρ (fun i => (d i : ℝ)) (i + 1) y
      = (y - agesU «λ» μ ψ ρ (fossilAge (fun i => (d i : ℝ)) i)) *
          ((ψ : ℝ) + saTip «λ» μ ψ ρ 0 (fossilAge (fun i => (d i : ℝ)) i) *
            (y - agesU «λ» μ ψ ρ (fossilAge (fun i => (d i : ℝ)) i))) *
          agesPsi' «λ» μ ψ ρ (fun i => (d i : ℝ)) i y :=
  agesPsi_succ _ hi y

/-- `u(t) = λ (ḡ(0) - ḡ(t)) = λ ∫₀ᵗ g`, the time in which a branching has rate `1`. -/
@[phylospec_display fbdGivenAges fbdGivenAgesTaxa]
theorem fbdGivenAges_u («λ» μ : PositiveReal) (ψ : PositiveReal)
    (ρ : Probability) (t : ℝ) :
    agesU «λ» μ ψ ρ t
      = («λ» : ℝ) * (bdsGTail «λ» μ ψ ρ 0 - bdsGTail «λ» μ ψ ρ t) := rfl

/-- `ḡ(h) = ∫_h^∞ g = 1 / (c₁ (1 + c₂) ((1 - c₂) + (1 + c₂) e^{c₁ h}))` (`lintegral_bdsG_Ioi`). -/
@[phylospec_display fbdGivenAges fbdGivenAgesTaxa]
theorem fbdGivenAges_gbar («λ» μ : PositiveReal) (ψ : PositiveReal)
    (ρ : Probability) (h : ℝ) :
    bdsGTail «λ» μ ψ ρ h
      = 1 / (bdsC1 «λ» μ ψ * (1 + bdsC2 «λ» μ ψ ρ) *
          ((1 - bdsC2 «λ» μ ψ ρ) + (1 + bdsC2 «λ» μ ψ ρ) * Real.exp (bdsC1 «λ» μ ψ * h))) := rfl

/-- The start of the recursion for the normaliser: `Ψ_0(y) = (m - 1)! (4ρ)^m y^m`, `m` the number of
extant taxa. -/
@[phylospec_display fbdGivenAgesDivTurnover fbdGivenAgesTaxaDivTurnover]
theorem fbdGivenAgesDivTurnover_Psi0 (d : ι → NonNegativeReal) (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal)
    (ρ : Probability) (y : ℝ) :
    agesPsi ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ (fun i => (d i : ℝ)) 0 y
      = ((extantNum (fun i => (d i : ℝ)) - 1)! : ℝ) * (4 * (ρ : ℝ)) ^ extantNum (fun i => (d i : ℝ))
          * y ^ extantNum (fun i => (d i : ℝ)) :=
  agesPsi_zero _ y

/-- The step of the recursion, for `i < k`: the fossil of age `s_i` is a sampled ancestor (`ψ`) or a
tip (`w`) of a lineage, and `Ψ_i'` is the derivative of `Ψ_i` (`hasDerivAt_agesPsi`). -/
@[phylospec_display fbdGivenAgesDivTurnover fbdGivenAgesTaxaDivTurnover]
theorem fbdGivenAgesDivTurnover_Psi (d : ι → NonNegativeReal) (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal)
    (ρ : Probability) (y : ℝ) (i : ℕ)
    (hi : i < fossilNum (fun i => (d i : ℝ))) :
    agesPsi ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ (fun i => (d i : ℝ)) (i + 1) y
      = (y - agesU ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ (fossilAge (fun i => (d i : ℝ)) i)) *
          ((ψ : ℝ) + saTip ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 (fossilAge (fun i => (d i : ℝ)) i) *
            (y - agesU ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ (fossilAge (fun i => (d i : ℝ)) i))) *
          agesPsi' ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ (fun i => (d i : ℝ)) i y :=
  agesPsi_succ _ hi y

/-- `u(t) = λ (ḡ(0) - ḡ(t)) = λ ∫₀ᵗ g`, the time in which a branching has rate `1`. -/
@[phylospec_display fbdGivenAgesDivTurnover fbdGivenAgesTaxaDivTurnover]
theorem fbdGivenAgesDivTurnover_u (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal)
    (ρ : Probability) (t : ℝ) :
    agesU ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t
      = ((r : ℝ) / (1 - ε)) * (bdsGTail ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 - bdsGTail ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t) := rfl

/-- `ḡ(h) = ∫_h^∞ g = 1 / (c₁ (1 + c₂) ((1 - c₂) + (1 + c₂) e^{c₁ h}))` (`lintegral_bdsG_Ioi`). -/
@[phylospec_display fbdGivenAgesDivTurnover fbdGivenAgesTaxaDivTurnover]
theorem fbdGivenAgesDivTurnover_gbar (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal)
    (ρ : Probability) (h : ℝ) :
    bdsGTail ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ h
      = 1 / (bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ * (1 + bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ) *
          ((1 - bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ) + (1 + bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ) * Real.exp (bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ * h))) := rfl

/-- **The heights fit the ranked tree**: with the root at `R`, the heights `y` below it are those of
a time-tree with the ranked tree `τ`, the sampled ancestors `A` and the ages `d` (`validHeights`,
`saTimes`). -/
def agesRootValid (d : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) (R : ℝ)
    (y : Fin (Fintype.card ι - 2) → ℝ) : Prop :=
  rootHeights R y ∈ validHeights (saTimes d A) τ

/-- **The heights fit the ranked tree**: the heights `y` of all the vertices are those of a time-tree
with the ranked tree `τ`, the sampled ancestors `A` and the ages `d`. -/
def agesValid (d : ι → ℝ) (A : Finset ι) (τ : RankedTree ι)
    (y : Fin (Fintype.card ι - 1) → ℝ) : Prop :=
  y ∈ validHeights (saTimes d A) τ

/-- The domain of the density given the root age: heights that fit `τ`, `0 < y_0 < ⋯ < y_{n-3} < R`. -/
@[phylospec_display fbdGivenAges fbdGivenAgesDivTurnover]
theorem fbdGivenAges_D (d : ι → NonNegativeReal) (A : Finset ι) (τ : RankedTree ι) (R : ℝ) :
    agesRootSupport (fun i => (d i : ℝ)) A τ R = {y | agesRootValid (fun i => (d i : ℝ)) A τ R y ∧
      rootHeights R y ∈ posIncr (Fintype.card ι - 1)} := rfl

/-- The domain of the density without a root age: heights that fit `τ`, `0 < y_0 < ⋯ < y_{n-2}`. -/
@[phylospec_display fbdGivenAgesTaxa fbdGivenAgesTaxaDivTurnover]
theorem fbdGivenAgesTaxa_D (d : ι → NonNegativeReal) (A : Finset ι) (τ : RankedTree ι) :
    agesSupport (fun i => (d i : ℝ)) A τ = {y | agesValid (fun i => (d i : ℝ)) A τ y ∧
      y ∈ posIncr (Fintype.card ι - 1)} := rfl

/-- **The reference measure of the heights below the root**: a point mass at the age of the taxon
for a sampled ancestor, Lebesgue measure for a branching. -/
@[phylospec_display fbdGivenAges fbdGivenAgesDivTurnover]
theorem fbdGivenAges_nu (d : ι → NonNegativeReal) (A : Finset ι) (τ : RankedTree ι) :
    saRootHeightMeasure (fun i => (d i : ℝ)) A τ = Measure.pi fun j : Fin (Fintype.card ι - 2) =>
      if saAncestorNode τ A j = 1 then Measure.dirac (ancestorAge (fun i => (d i : ℝ)) A τ j)
      else volume := by
  unfold saRootHeightMeasure
  congr 1
  funext j
  exact saCoord_eq _ A τ _

/-- **The reference measure of the heights**: a point mass at the age of the taxon for a sampled
ancestor, Lebesgue measure for a branching. -/
@[phylospec_display fbdGivenAgesTaxa fbdGivenAgesTaxaDivTurnover]
theorem fbdGivenAgesTaxa_nu (d : ι → NonNegativeReal) (A : Finset ι) (τ : RankedTree ι) :
    saHeightMeasure (fun i => (d i : ℝ)) A τ = Measure.pi fun j : Fin (Fintype.card ι - 1) =>
      if saAncestorNode τ A j = 1 then Measure.dirac (ancestorAge (fun i => (d i : ℝ)) A τ j)
      else volume := by
  unfold saHeightMeasure
  congr 1
  funext j
  exact saCoord_eq _ A τ j

/-- `α_j`, the height of the vertex of rank `j` when it is a sampled ancestor: at the vertex
`r(i)` of the ancestor `i ∈ A` it is the age `d_i`. -/
@[phylospec_display fbdGivenAges fbdGivenAgesDivTurnover fbdGivenAgesTaxa
  fbdGivenAgesTaxaDivTurnover]
theorem fbdGivenAges_alpha (d : ι → NonNegativeReal) (A : Finset ι) (τ : RankedTree ι)
    (hfit : FitsAncestors τ A) (i : ι) (hi : i ∈ A) :
    ancestorAge (fun i => (d i : ℝ)) A τ (parentRank τ i) = d i :=
  ancestorAge_parentRank _ hfit hi

/-- `M`, the height of the root vertex: the highest of the `n - 1` vertices (`0` for one taxon), the
largest age (`maxAge_eq_agesRootHeight`), the lower end of the origins integrated out. -/
@[phylospec_display fbdGivenAgesTaxa fbdGivenAgesTaxaDivTurnover]
theorem fbdGivenAgesTaxa_M (y : Fin (Fintype.card ι - 1) → ℝ) :
    agesRootHeight y = if h : 2 ≤ Fintype.card ι then y ⟨Fintype.card ι - 2, by omega⟩ else 0 := rfl

/-- `m`, the number of extant taxa: the taxa of age `0`. -/
@[phylospec_display fbdGivenAges fbdGivenAgesDivTurnover fbdGivenAgesTaxa
  fbdGivenAgesTaxaDivTurnover]
theorem fbdGivenAges_m (d : ι → NonNegativeReal) :
    extantNum (fun i => (d i : ℝ)) = #{i | (d i : ℝ) = 0} := rfl

/-- `k`, the number of fossils: the taxa of positive age. -/
@[phylospec_display fbdGivenAges fbdGivenAgesDivTurnover fbdGivenAgesTaxa
  fbdGivenAgesTaxaDivTurnover]
theorem fbdGivenAges_k (d : ι → NonNegativeReal) :
    fossilNum (fun i => (d i : ℝ)) = #{i | (d i : ℝ) ≠ 0} := rfl

/-- `s_i`, the `i`-th youngest fossil age, `s_0 < ⋯ < s_{k-1}`, for distinct fossil ages. -/
@[phylospec_display fbdGivenAges fbdGivenAgesDivTurnover fbdGivenAgesTaxa
  fbdGivenAgesTaxaDivTurnover]
theorem fbdGivenAges_s (d : ι → NonNegativeReal)
    (hinj : ∀ i j, (d i : ℝ) = d j → (d i : ℝ) ≠ 0 → i = j) (i : ℕ) :
    fossilAge (fun i => (d i : ℝ)) i
      = (((univ.filter fun a => (d a : ℝ) ≠ 0).image fun a => (d a : ℝ)).sort (· ≤ ·)).getD i 0 :=
  fossilAge_eq_sort hinj i

/-! ### Fossilized birth-death, conditioned on the root age and the number of taxa -/

open Classical in
/-- **The density of `fossilizedBirthDeath` at `(λ, μ, ψ, ρ, R)`**, conditioned on the root age and
the number of taxa, the ages random: for each set `A` of sampled ancestors
and each ranked tree carrying it below the root at `R`, the sampling ages `d_i` of the tips and the
heights `0 < y_0 < … < y_{n-3} < R` of the vertices below the root have the density
`2^{n-1} g(R)² / (n! Z) · ∏_i (ψ/2 for a sampled ancestor, w(d_i) for a tip) · ∏_j (λ g(y_j) for a
branching)`. -/
@[law_display fossilizedBirthDeath]
theorem fossilizedBirthDeath_density (hn : 2 ≤ Fintype.card ι) («λ» μ : PositiveReal) (ψ : PositiveReal)
    (ρ : Probability) (R : PositiveReal) :
    fossilizedBirthDeath (ι := ι) («λ», μ, ψ, ρ, R)
      = (∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          ((((Measure.pi (saTipRef A)).prod
              (volume : Measure (Fin (Fintype.card ι - 2) → ℝ))).restrict
            (fbdSupport R A τ.1)).withDensity fun z => ENNReal.ofReal
              (2 ^ (Fintype.card ι - 1) * bdsG «λ» μ ψ ρ R ^ 2
                / (((Fintype.card ι)! : ℝ) * fbdNorm ι «λ» μ ψ ρ 0 R) *
              (∏ i, if saAncestor A i = 1 then (ψ : ℝ) / 2
                else saTip «λ» μ ψ ρ 0 (fbdAge τ.1 A z i)) *
              ∏ j : Fin (Fintype.card ι - 2), if saAncestorNode τ.1 A j = 1 then 1
                else («λ» : ℝ) * bdsG «λ» μ ψ ρ (fbdHeight z j))).map (saRootJointMap R A τ.1)
        else 0).map Prod.snd := by
  rw [fossilizedBirthDeath_apply]
  exact fbdTreeLaw_eq_sum «λ».2 μ.2 ψ.2 ρ.2.1 ρ.2.2 hn R.2

/-- The normaliser: `Z = ∑_{i=1}^{n-1} q_i q_{n-i}`, with `q_i` the probability that one lineage at
the root age leaves `i` samples; it is the coefficient of `zⁿ` in `(G(z, R) - p₀(R))²`
(`fbdNorm_eq_of_hasSum`). -/
@[law_display fossilizedBirthDeath]
theorem fossilizedBirthDeath_Z (hn : 2 ≤ Fintype.card ι) («λ» μ : PositiveReal) (ψ : PositiveReal)
    (ρ : Probability) (R : PositiveReal) :
    fbdNorm ι «λ» μ ψ ρ 0 R
      = ∑ i ∈ Finset.Ico 1 (Fintype.card ι),
          sampleCountProb (bdsrParams_zero (lam := «λ») (mu := μ) «λ».2 (μ.2).le ψ.2 ρ.2.1 ρ.2.2) R i *
            sampleCountProb (bdsrParams_zero (lam := «λ») (mu := μ) «λ».2 (μ.2).le ψ.2 ρ.2.1 ρ.2.2) R
              (Fintype.card ι - i) :=
  fbdNorm_eq_sum _ «λ».2 ψ.2 hn R.2

/-- The factor of a tip: `w(0) = 4ρ` at the present, `w(s) = ψ p₀(s) / g(s)` for a fossil. -/
@[phylospec_display fbdGivenAges fbdGivenAgesTaxa,
  law_display fossilizedBirthDeath]
theorem fossilizedBirthDeath_w («λ» μ : PositiveReal) (ψ : PositiveReal) (ρ : Probability) (s : ℝ) :
    saTip «λ» μ ψ ρ 0 s
      = if s = 0 then 4 * (ρ : ℝ) else (ψ : ℝ) * bdsP0 «λ» μ ψ ρ s / bdsG «λ» μ ψ ρ s := by
  unfold saTip
  simp

/-- `p₀(t) = (λ + μ + ψ - 2 B'(t)/B(t)) / (2λ)`. -/
@[phylospec_display fbdGivenAges fbdGivenAgesTaxa,
  law_display fossilizedBirthDeath]
theorem fossilizedBirthDeath_p0 («λ» μ : PositiveReal) (ψ : PositiveReal) (ρ : Probability) (t : ℝ) :
    bdsP0 «λ» μ ψ ρ t
      = ((«λ» : ℝ) + μ + ψ - 2 * (bdsB' «λ» μ ψ ρ t / bdsB «λ» μ ψ ρ t)) / (2 * («λ» : ℝ)) := rfl

/-- `g(t) = 1 / B(t)²`. -/
@[phylospec_display fbdGivenAges fbdGivenAgesTaxa,
  law_display fossilizedBirthDeath]
theorem fossilizedBirthDeath_g («λ» μ : PositiveReal) (ψ : PositiveReal) (ρ : Probability) (t : ℝ) :
    bdsG «λ» μ ψ ρ t = 1 / bdsB «λ» μ ψ ρ t ^ 2 := rfl

/-- `B(t) = e^{-c₁ t/2} (1 - c₂) + e^{c₁ t/2} (1 + c₂)`. -/
@[phylospec_display fbdGivenAges fbdGivenAgesTaxa,
  law_display fossilizedBirthDeath]
theorem fossilizedBirthDeath_B («λ» μ : PositiveReal) (ψ : PositiveReal) (ρ : Probability) (t : ℝ) :
    bdsB «λ» μ ψ ρ t
      = Real.exp (-(bdsC1 «λ» μ ψ * t / 2)) * (1 - bdsC2 «λ» μ ψ ρ)
        + Real.exp (bdsC1 «λ» μ ψ * t / 2) * (1 + bdsC2 «λ» μ ψ ρ) := rfl

/-- `B'(t) = c₁/2 (e^{c₁ t/2} (1 + c₂) - e^{-c₁ t/2} (1 - c₂))`. -/
@[phylospec_display fbdGivenAges fbdGivenAgesTaxa,
  law_display fossilizedBirthDeath]
theorem fossilizedBirthDeath_B' («λ» μ : PositiveReal) (ψ : PositiveReal) (ρ : Probability) (t : ℝ) :
    bdsB' «λ» μ ψ ρ t
      = bdsC1 «λ» μ ψ / 2 * (Real.exp (bdsC1 «λ» μ ψ * t / 2) * (1 + bdsC2 «λ» μ ψ ρ)
        - Real.exp (-(bdsC1 «λ» μ ψ * t / 2)) * (1 - bdsC2 «λ» μ ψ ρ)) := rfl

/-- `c₁ = √((λ - μ - ψ)² + 4λψ)`. -/
@[phylospec_display fbdGivenAges fbdGivenAgesTaxa,
  law_display fossilizedBirthDeath]
theorem fossilizedBirthDeath_c1 («λ» μ : PositiveReal) (ψ : PositiveReal) :
    bdsC1 «λ» μ ψ = Real.sqrt (((«λ» : ℝ) - μ - ψ) ^ 2 + 4 * «λ» * ψ) := rfl

/-- `c₂ = -(λ - μ - 2λρ - ψ) / c₁`. -/
@[phylospec_display fbdGivenAges fbdGivenAgesTaxa,
  law_display fossilizedBirthDeath]
theorem fossilizedBirthDeath_c2 («λ» μ : PositiveReal) (ψ : PositiveReal) (ρ : Probability) :
    bdsC2 «λ» μ ψ ρ = -((«λ» : ℝ) - μ - 2 * «λ» * ρ - ψ) / bdsC1 «λ» μ ψ := rfl

/-! #### The symbols of the fossilized birth-death density

`x_i` (`fbdTipAge`) and `y_j` (`fbdHeight`) are the coordinates the density is taken in: the age of
the taxon `i` and the height of the vertex of rank `j` below the root. Every other symbol is defined
by a display theorem below. -/

/-- **The age coordinate `x_i` of the taxon `i`**, the first block of the coordinates `z`. -/
def fbdTipAge (z : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ)) (i : ι) : ℝ := z.1 i

/-- **The heights fit the ranked tree**: with the root at `R`, the heights `y` (the second block of
`z`) are those of a time-tree with the ranked tree `τ`, the sampled ancestors `A` and the sampling
ages `d_i` (`validHeights`, `saTimes`). -/
def fbdValid (τ : RankedTree ι) (A : Finset ι) (z : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ))
    (R : ℝ) : Prop :=
  rootHeights R z.2 ∈ validHeights (saTimes (saSubstRoot τ A z.1 z.2) A) τ

/-- **The domain of the FBD density** for the ancestors `A` and the ranked tree `τ`: the sampling
ages in `[0, R]`, heights that fit `τ`, and `0 < y_0 < ⋯ < y_{n-3} < R`. -/
@[law_display fossilizedBirthDeath fossilizedBirthDeathDivTurnover]
theorem fossilizedBirthDeath_D (R : ℝ) (A : Finset ι) (τ : RankedTree ι) :
    fbdSupport R A τ = {z | (∀ i, 0 ≤ fbdAge τ A z i ∧ fbdAge τ A z i ≤ R) ∧ fbdValid τ A z R ∧
      rootHeights R z.2 ∈ posIncr (Fintype.card ι - 1)} := by
  ext z
  simp only [fbdSupport, fbdValid, fbdAge, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ,
    Set.mem_Icc, true_implies]

/-- **The reference measure of the sampling age of a taxon**: a point mass for a sampled ancestor
(its age is the height of its vertex), and `δ_0 + Leb` on `(0, ∞)` for a tip. -/
@[law_display fossilizedBirthDeath fossilizedBirthDeathDivTurnover fossilizedBirthDeathTaxa
  fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeath_nu (A : Finset ι) (i : ι) :
    saTipRef A i = if i ∈ A then Measure.dirac 0 else bdsTipRef := rfl

/-- The reference measure of the sampling age of a tip: a point mass at the present and Lebesgue
measure on the past. -/
@[law_display fossilizedBirthDeath fossilizedBirthDeathDivTurnover fossilizedBirthDeathTaxa
  fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeath_nutip : bdsTipRef = Measure.dirac 0 + volume.restrict (Set.Ioi 0) := rfl

/-- **`p₀` with its parameters as arguments**, `p₀(t; λ, μ, ψ, ρ)`: the generating function `G`
is `p₀` at substituted parameters. -/
noncomputable def bdsP0At (t lam mu psi rho : ℝ) : ℝ := bdsP0 lam mu psi rho t

/-- **`q_i` are the coefficients of `G(z, R)`**: `G(z, R) = ∑_i q_i z^i` for `z ∈ [0, 1)`, with
`G` the generating function of the number of samples left by one lineage at the height `R`
(`hasSum_bdsrPgf`, `bdsrPgf_eq_sampleCountPgf`). -/
theorem sampleCountPgf_eq_tsum {lam mu psi rho : ℝ} (hp : BdsrParams lam mu psi rho 0)
    (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {R : ℝ} (hR : 0 ≤ R) :
    sampleCountPgf lam mu psi rho 0 z R = ∑' i, sampleCountProb hp R i * z ^ i := by
  rw [← bdsrPgf_eq_sampleCountPgf hp hl hpsi hz0 hz1 hR]
  exact (hasSum_bdsrPgf hp hz0 hz1.le R).tsum_eq.symm

/-- `a_i = 1` for a sampled ancestor, `0` for a tip. -/
@[phylospec_display fbdGivenAges fbdGivenAgesDivTurnover fbdGivenAgesTaxa
    fbdGivenAgesTaxaDivTurnover,
  law_display fossilizedBirthDeath fossilizedBirthDeathDivTurnover fossilizedBirthDeathTaxa
  fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeath_a (A : Finset ι) (i : ι) :
    saAncestor A i = if i ∈ A then 1 else 0 := rfl

/-- `b_j = 1` if the vertex of rank `j` is the parent `r(i)` of a sampled ancestor `i`, so a sampled
ancestor rather than a branching. -/
@[phylospec_display fbdGivenAges fbdGivenAgesDivTurnover fbdGivenAgesTaxa
    fbdGivenAgesTaxaDivTurnover,
  law_display fossilizedBirthDeath fossilizedBirthDeathDivTurnover fossilizedBirthDeathTaxa
  fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeath_b (τ : RankedTree ι) (A : Finset ι) (j : ℕ) :
    saAncestorNode τ A j = if j ∈ A.image (parentRank τ) then 1 else 0 := rfl

/-- `d_i`, the sampling age of the taxon `i`: the height `y_{r(i)}` of its vertex for a sampled
ancestor, its own coordinate `x_i` for a tip. -/
@[law_display fossilizedBirthDeath fossilizedBirthDeathDivTurnover]
theorem fossilizedBirthDeath_d (τ : RankedTree ι) (A : Finset ι)
    (z : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ)) (i : ι) :
    fbdAge τ A z i = if h : i ∈ A ∧ parentRank τ i < Fintype.card ι - 2
      then fbdHeight z ⟨parentRank τ i, h.2⟩ else fbdTipAge z i := rfl

/-- `q_i`, the probability that one lineage at the root age leaves `i` samples: the coefficients of
`G(z, R)`, for `z ∈ [0, 1)`. -/
@[law_display fossilizedBirthDeath]
theorem fossilizedBirthDeath_q («λ» μ : PositiveReal) (ψ : PositiveReal) (ρ : Probability) (R : PositiveReal)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    sampleCountPgf ((«λ» : ℝ)) ((μ : ℝ)) ψ ρ 0 z R
      = ∑' i, sampleCountProb (bdsrParams_zero (lam := («λ» : ℝ)) (mu := (μ : ℝ)) «λ».2 (μ.2).le ψ.2 ρ.2.1 ρ.2.2) R i
          * z ^ i :=
  sampleCountPgf_eq_tsum _ «λ».2 ψ.2 hz0 hz1 R.2.le

/-- `G(z, t) = p₀(t; λ, μ, ψ (1 - z), ρ (1 - z))`, the generating function of the number of
samples left by one lineage at the height `t`. -/
@[law_display fossilizedBirthDeath]
theorem fossilizedBirthDeath_G («λ» μ : PositiveReal) (ψ : PositiveReal) (ρ : Probability) (z t : ℝ) :
    sampleCountPgf ((«λ» : ℝ)) ((μ : ℝ)) ψ ρ 0 z t
      = bdsP0At t ((«λ» : ℝ)) ((μ : ℝ)) ((ψ : ℝ) * (1 - z)) ((ρ : ℝ) * (1 - z)) := by
  simp only [sampleCountPgf, bdsP0At, zero_mul, add_zero]

open Classical in
/-- **The density of `fossilizedBirthDeathDivTurnover` at `(r, ε, ψ, ρ, R)`**, conditioned on the
root age and the number of taxa, the ages random: for each set `A` of sampled ancestors
and each ranked tree carrying it below the root at `R`, the sampling ages `d_i` of the tips and the
heights `0 < y_0 < … < y_{n-3} < R` of the vertices below the root have the density
`2^{n-1} g(R)² / (n! Z) · ∏_i (ψ/2 for a sampled ancestor, w(d_i) for a tip) · ∏_j (λ g(y_j) for a
branching)`. -/
@[law_display fossilizedBirthDeathDivTurnover]
theorem fossilizedBirthDeathDivTurnover_density (hn : 2 ≤ Fintype.card ι) (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal)
    (ρ : Probability) (R : PositiveReal) :
    fossilizedBirthDeathDivTurnover (ι := ι) (r, ε, ψ, ρ, R)
      = (∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          ((((Measure.pi (saTipRef A)).prod
              (volume : Measure (Fin (Fintype.card ι - 2) → ℝ))).restrict
            (fbdSupport R A τ.1)).withDensity fun z => ENNReal.ofReal
              (2 ^ (Fintype.card ι - 1) * bdsG ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ R ^ 2
                / (((Fintype.card ι)! : ℝ) * fbdNorm ι ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 R) *
              (∏ i, if saAncestor A i = 1 then (ψ : ℝ) / 2
                else saTip ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 (fbdAge τ.1 A z i)) *
              ∏ j : Fin (Fintype.card ι - 2), if saAncestorNode τ.1 A j = 1 then 1
                else ((r : ℝ) / (1 - ε)) * bdsG ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ (fbdHeight z j))).map (saRootJointMap R A τ.1)
        else 0).map Prod.snd := by
  rw [fossilizedBirthDeathDivTurnover_apply, fossilizedBirthDeath_apply]
  exact fbdTreeLaw_eq_sum (div_pos r.2 (by linarith [ε.2.2])) (mul_pos ε.2.1 (div_pos r.2 (by linarith [ε.2.2]))) ψ.2 ρ.2.1 ρ.2.2 hn R.2

/-- The normaliser: `Z = ∑_{i=1}^{n-1} q_i q_{n-i}`, with `q_i` the probability that one lineage at
the root age leaves `i` samples; it is the coefficient of `zⁿ` in `(G(z, R) - p₀(R))²`
(`fbdNorm_eq_of_hasSum`). -/
@[law_display fossilizedBirthDeathDivTurnover]
theorem fossilizedBirthDeathDivTurnover_Z (hn : 2 ≤ Fintype.card ι) (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal)
    (ρ : Probability) (R : PositiveReal) :
    fbdNorm ι ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 R
      = ∑ i ∈ Finset.Ico 1 (Fintype.card ι),
          sampleCountProb (bdsrParams_zero (lam := ((r : ℝ) / (1 - ε))) (mu := ((ε : ℝ) * ((r : ℝ) / (1 - ε)))) (div_pos r.2 (by linarith [ε.2.2])) ((mul_pos ε.2.1 (div_pos r.2 (by linarith [ε.2.2])))).le ψ.2 ρ.2.1 ρ.2.2) R i *
            sampleCountProb (bdsrParams_zero (lam := ((r : ℝ) / (1 - ε))) (mu := ((ε : ℝ) * ((r : ℝ) / (1 - ε)))) (div_pos r.2 (by linarith [ε.2.2])) ((mul_pos ε.2.1 (div_pos r.2 (by linarith [ε.2.2])))).le ψ.2 ρ.2.1 ρ.2.2) R
              (Fintype.card ι - i) :=
  fbdNorm_eq_sum _ (div_pos r.2 (by linarith [ε.2.2])) ψ.2 hn R.2

/-- The factor of a tip: `w(0) = 4ρ` at the present, `w(s) = ψ p₀(s) / g(s)` for a fossil. -/
@[phylospec_display fbdGivenAgesDivTurnover fbdGivenAgesTaxaDivTurnover,
  law_display fossilizedBirthDeathDivTurnover]
theorem fossilizedBirthDeathDivTurnover_w (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal) (ρ : Probability) (s : ℝ) :
    saTip ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 s
      = if s = 0 then 4 * (ρ : ℝ) else (ψ : ℝ) * bdsP0 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ s / bdsG ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ s := by
  unfold saTip
  simp

/-- `p₀(t) = (λ + μ + ψ - 2 B'(t)/B(t)) / (2λ)`. -/
@[phylospec_display fbdGivenAgesDivTurnover fbdGivenAgesTaxaDivTurnover,
  law_display fossilizedBirthDeathDivTurnover]
theorem fossilizedBirthDeathDivTurnover_p0 (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal) (ρ : Probability) (t : ℝ) :
    bdsP0 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t
      = (((r : ℝ) / (1 - ε)) + ((ε : ℝ) * ((r : ℝ) / (1 - ε))) + ψ - 2 * (bdsB' ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t / bdsB ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t)) / (2 * ((r : ℝ) / (1 - ε))) := rfl

/-- `g(t) = 1 / B(t)²`. -/
@[phylospec_display fbdGivenAgesDivTurnover fbdGivenAgesTaxaDivTurnover,
  law_display fossilizedBirthDeathDivTurnover]
theorem fossilizedBirthDeathDivTurnover_g (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal) (ρ : Probability) (t : ℝ) :
    bdsG ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t = 1 / bdsB ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t ^ 2 := rfl

/-- `B(t) = e^{-c₁ t/2} (1 - c₂) + e^{c₁ t/2} (1 + c₂)`. -/
@[phylospec_display fbdGivenAgesDivTurnover fbdGivenAgesTaxaDivTurnover,
  law_display fossilizedBirthDeathDivTurnover]
theorem fossilizedBirthDeathDivTurnover_B (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal) (ρ : Probability) (t : ℝ) :
    bdsB ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t
      = Real.exp (-(bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ * t / 2)) * (1 - bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ)
        + Real.exp (bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ * t / 2) * (1 + bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ) := rfl

/-- `B'(t) = c₁/2 (e^{c₁ t/2} (1 + c₂) - e^{-c₁ t/2} (1 - c₂))`. -/
@[phylospec_display fbdGivenAgesDivTurnover fbdGivenAgesTaxaDivTurnover,
  law_display fossilizedBirthDeathDivTurnover]
theorem fossilizedBirthDeathDivTurnover_B' (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal) (ρ : Probability) (t : ℝ) :
    bdsB' ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t
      = bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ / 2 * (Real.exp (bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ * t / 2) * (1 + bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ)
        - Real.exp (-(bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ * t / 2)) * (1 - bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ)) := rfl

/-- `c₁ = √((λ - μ - ψ)² + 4λψ)`. -/
@[phylospec_display fbdGivenAgesDivTurnover fbdGivenAgesTaxaDivTurnover,
  law_display fossilizedBirthDeathDivTurnover]
theorem fossilizedBirthDeathDivTurnover_c1 (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal) :
    bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ = Real.sqrt ((((r : ℝ) / (1 - ε)) - ((ε : ℝ) * ((r : ℝ) / (1 - ε))) - ψ) ^ 2 + 4 * ((r : ℝ) / (1 - ε)) * ψ) := rfl

/-- `c₂ = -(λ - μ - 2λρ - ψ) / c₁`. -/
@[phylospec_display fbdGivenAgesDivTurnover fbdGivenAgesTaxaDivTurnover,
  law_display fossilizedBirthDeathDivTurnover]
theorem fossilizedBirthDeathDivTurnover_c2 (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal) (ρ : Probability) :
    bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ = -(((r : ℝ) / (1 - ε)) - ((ε : ℝ) * ((r : ℝ) / (1 - ε))) - 2 * ((r : ℝ) / (1 - ε)) * ρ - ψ) / bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ := rfl

/-- `q_i`, the probability that one lineage at the root age leaves `i` samples: the coefficients of
`G(z, R)`, for `z ∈ [0, 1)`. -/
@[law_display fossilizedBirthDeathDivTurnover]
theorem fossilizedBirthDeathDivTurnover_q (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal) (ρ : Probability) (R : PositiveReal)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    sampleCountPgf ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 z R
      = ∑' i, sampleCountProb (bdsrParams_zero (lam := (r : ℝ) / (1 - ε)) (mu := (ε : ℝ) * ((r : ℝ) / (1 - ε))) (div_pos r.2 (sub_pos.2 ε.2.2)) (mul_nonneg ε.2.1.le (div_pos r.2 (sub_pos.2 ε.2.2)).le) ψ.2 ρ.2.1 ρ.2.2) R i
          * z ^ i :=
  sampleCountPgf_eq_tsum _ (div_pos r.2 (sub_pos.2 ε.2.2)) ψ.2 hz0 hz1 R.2.le

/-- `G(z, t) = p₀(t; λ, μ, ψ (1 - z), ρ (1 - z))`, the generating function of the number of
samples left by one lineage at the height `t`. -/
@[law_display fossilizedBirthDeathDivTurnover]
theorem fossilizedBirthDeathDivTurnover_G (r : PositiveReal) (ε : PosTurnover) (ψ : PositiveReal) (ρ : Probability) (z t : ℝ) :
    sampleCountPgf ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 z t
      = bdsP0At t ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ((ψ : ℝ) * (1 - z)) ((ρ : ℝ) * (1 - z)) := by
  simp only [sampleCountPgf, bdsP0At, zero_mul, add_zero]

/-! ### Fossilized birth-death conditioned on the number of taxa, the origin integrated out -/

/-! #### The symbols shared by both overloads -/

/-- **The age coordinate `x_i` of the taxon `i`**, the first block of the coordinates `z` of a tree
without a root age. -/
def taxaTipAge (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) (i : ι) : ℝ := z.1 i

/-- **The heights fit the ranked tree**: the heights `y` (the second block of `z`) are those of a
time-tree with the ranked tree `τ`, the sampled ancestors `A` and the sampling ages `d_i`
(`validHeights`, `saTimes`). -/
def taxaValid (τ : RankedTree ι) (A : Finset ι) (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) :
    Prop :=
  z.2 ∈ validHeights (saTimes (saSubst τ A z.1 z.2) A) τ

/-- **`c₁` with its parameters as arguments**, `c₁(λ, μ, ψ)`. -/
noncomputable def bdsC1At (lam mu psi : ℝ) : ℝ := bdsC1 lam mu psi

/-- **`c₂` with its parameters as arguments**, `c₂(λ, μ, ψ, ρ)`: the generating function of the
normaliser `Z_k` is written with `c₂` at substituted parameters. -/
noncomputable def bdsC2At (lam mu psi rho : ℝ) : ℝ := bdsC2 lam mu psi rho

/-- **The domain of the density without a root age** for the ancestors `A` and the ranked tree
`τ`: the sampling ages `≥ 0`, heights that fit `τ`, `0 < y_0 < ⋯ < y_{n-2}`, and a sample at the
present. -/
@[law_display fossilizedBirthDeathTaxa fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxa_D (A : Finset ι) (τ : RankedTree ι) :
    taxaSupport A τ = {z | (∀ i, 0 ≤ taxaAge τ A z i) ∧ taxaValid τ A z ∧
      z.2 ∈ posIncr (Fintype.card ι - 1) ∧ ∃ i, taxaAge τ A z i = 0} := rfl

/-- `d_i`, the sampling age of the taxon `i`: the height `y_{r(i)}` of its vertex for a sampled
ancestor, its own coordinate `x_i` for a tip. -/
@[law_display fossilizedBirthDeathTaxa fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxa_d (τ : RankedTree ι) (A : Finset ι)
    (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) (i : ι) :
    taxaAge τ A z i = if h : i ∈ A ∧ parentRank τ i < Fintype.card ι - 1
      then taxaHeight z ⟨parentRank τ i, h.2⟩ else taxaTipAge z i := rfl

/-- `M`, the height of the root vertex: `y_{n-2}`, and `0` for one taxon. On the domain it is the
largest age (`maxAge_eq_taxaRootHeight`), the lower end of the origins integrated out. -/
@[law_display fossilizedBirthDeathTaxa fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxa_M (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) :
    taxaRootHeight z = if h : 2 ≤ Fintype.card ι
      then taxaHeight z ⟨Fintype.card ι - 2, by omega⟩ else 0 := rfl

/-- `c₁(λ, μ, ψ) = √((λ - μ - ψ)² + 4λψ)`, at the parameters written out. -/
@[law_display fossilizedBirthDeathTaxa fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxa_c1at («λ» μ ψ : ℝ) :
    bdsC1At «λ» μ ψ = Real.sqrt ((«λ» - μ - ψ) ^ 2 + 4 * «λ» * ψ) := rfl

/-- `c₂(λ, μ, ψ, ρ) = -(λ - μ - 2λρ - ψ) / c₁(λ, μ, ψ)`, at the parameters written out. -/
@[law_display fossilizedBirthDeathTaxa fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxa_c2at («λ» μ ψ ρ : ℝ) :
    bdsC2At «λ» μ ψ ρ = -(«λ» - μ - 2 * «λ» * ρ - ψ) / bdsC1At «λ» μ ψ := rfl

/-- **The generating function of the normaliser**, as a real number. -/
theorem tsum_fbdTaxaNorm_eq {lam mu psi rho : ℝ} (hp : BdsrParams lam mu psi rho 0)
    (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∑' k, ENNReal.ofReal z ^ k * fbdTaxaNorm hp k
      = ENNReal.ofReal (Real.log ((1 + bdsC2At lam mu (psi * (1 - z)) rho)
          / (1 + bdsC2At lam mu (psi * (1 - z)) (rho * (1 - z)))) / lam) := by
  rw [tsum_fbdTaxaNorm hp hl hpsi hz0 hz1, extantPgfInt]
  simp only [bdsC2At, zero_mul, add_zero]


open Classical in
/-- **The density of `fossilizedBirthDeathTaxa` at `(λ, μ, ψ, ρ)`**, conditioned on the number of taxa,
the ages random, without a root age: for each set `A` of sampled ancestors and
each ranked tree carrying it, the sampling ages `d_i` of the tips and the heights `0 < y_0 < … <
y_{n-2}` of the `n - 1` vertices have the density `2^{n-1} ḡ(M) / (n! Z_n) · ∏_i (ψ/2 for a
sampled ancestor, w(d_i) for a tip) · ∏_j (λ g(y_j) for a branching)` on the trees with a sample at
the present, `ḡ(M)` the origin's factor integrated over the origins above the root vertex. -/
@[law_display fossilizedBirthDeathTaxa]
theorem fossilizedBirthDeathTaxa_density («λ» : PositiveReal) (μ : NonNegativeReal) (ψ : PositiveReal)
    (ρ : PosProbability) :
    fossilizedBirthDeathTaxa (ι := ι) («λ», μ, ψ, ρ)
      = (∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ((((Measure.pi (saTipRef A)).prod
              (volume : Measure (Fin (Fintype.card ι - 1) → ℝ))).restrict
            (taxaSupport A τ.1)).withDensity fun z =>
              2 ^ (Fintype.card ι - 1) * ENNReal.ofReal (bdsGTail («λ» : ℝ) (μ : ℝ) ψ ρ (taxaRootHeight z))
                / (((Fintype.card ι)! : ℝ≥0∞) * fbdTaxaNorm (FBDTaxaArgs.params («λ», μ, ψ, ρ)) (Fintype.card ι)) *
              (∏ i, ENNReal.ofReal (if saAncestor A i = 1 then (ψ : ℝ) / 2
                else saTip («λ» : ℝ) (μ : ℝ) ψ ρ 0 (taxaAge τ.1 A z i))) *
              ∏ j : Fin (Fintype.card ι - 1), ENNReal.ofReal (if saAncestorNode τ.1 A j = 1 then 1
                else («λ» : ℝ) * bdsG («λ» : ℝ) (μ : ℝ) ψ ρ (taxaHeight z j))).map (taxaJointMap A τ.1)
        else 0).map Prod.snd :=
  fbdTaxaTreeLaw_eq_sum _ «λ».2 ψ.2

/-- **The normaliser `Z_n`** is the coefficient of `zⁿ` in its generating function
`∑_k z^k Z_k = log((1 + c₂(λ, μ, ψ(1 - z), ρ)) / (1 + c₂(λ, μ, ψ(1 - z), ρ(1 - z)))) / λ`, for
`z ∈ [0, 1)` (`tsum_fbdTaxaNorm`). -/
@[law_display fossilizedBirthDeathTaxa]
theorem fossilizedBirthDeathTaxa_Z («λ» : PositiveReal) (μ : NonNegativeReal) (ψ : PositiveReal)
    (ρ : PosProbability) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∑' k, ENNReal.ofReal z ^ k * fbdTaxaNorm (FBDTaxaArgs.params («λ», μ, ψ, ρ)) k
      = ENNReal.ofReal (Real.log ((1 + bdsC2At («λ» : ℝ) (μ : ℝ) ((ψ : ℝ) * (1 - z)) ρ)
          / (1 + bdsC2At («λ» : ℝ) (μ : ℝ) ((ψ : ℝ) * (1 - z)) ((ρ : ℝ) * (1 - z)))) / («λ» : ℝ)) :=
  tsum_fbdTaxaNorm_eq _ «λ».2 ψ.2 hz0 hz1

/-- `ḡ(h) = 1 / (c₁ (1 + c₂) ((1 - c₂) + (1 + c₂) e^{c₁ h}))`, the origin's factor `g(T)`
integrated over the origins `T > h` (`lintegral_bdsG_Ioi`). -/
@[law_display fossilizedBirthDeathTaxa]
theorem fossilizedBirthDeathTaxa_gbar («λ» : PositiveReal) (μ : NonNegativeReal) (ψ : PositiveReal)
    (ρ : PosProbability) (h : ℝ) :
    bdsGTail («λ» : ℝ) (μ : ℝ) ψ ρ h
      = 1 / (bdsC1 («λ» : ℝ) (μ : ℝ) ψ * (1 + bdsC2 («λ» : ℝ) (μ : ℝ) ψ ρ) *
          ((1 - bdsC2 («λ» : ℝ) (μ : ℝ) ψ ρ) + (1 + bdsC2 («λ» : ℝ) (μ : ℝ) ψ ρ) * Real.exp (bdsC1 («λ» : ℝ) (μ : ℝ) ψ * h))) := rfl

/-- The factor of a tip: `w(0) = 4ρ` at the present, `w(s) = ψ p₀(s) / g(s)` for a fossil. -/
@[law_display fossilizedBirthDeathTaxa]
theorem fossilizedBirthDeathTaxa_w («λ» : PositiveReal) (μ : NonNegativeReal) (ψ : PositiveReal)
    (ρ : PosProbability) (s : ℝ) :
    saTip («λ» : ℝ) (μ : ℝ) ψ ρ 0 s
      = if s = 0 then 4 * (ρ : ℝ) else (ψ : ℝ) * bdsP0 («λ» : ℝ) (μ : ℝ) ψ ρ s / bdsG («λ» : ℝ) (μ : ℝ) ψ ρ s := by
  unfold saTip
  simp

/-- `p₀(t) = (λ + μ + ψ - 2 B'(t)/B(t)) / (2λ)`. -/
@[law_display fossilizedBirthDeathTaxa]
theorem fossilizedBirthDeathTaxa_p0 («λ» : PositiveReal) (μ : NonNegativeReal) (ψ : PositiveReal)
    (ρ : PosProbability) (t : ℝ) :
    bdsP0 («λ» : ℝ) (μ : ℝ) ψ ρ t
      = ((«λ» : ℝ) + (μ : ℝ) + ψ - 2 * (bdsB' («λ» : ℝ) (μ : ℝ) ψ ρ t / bdsB («λ» : ℝ) (μ : ℝ) ψ ρ t)) / (2 * («λ» : ℝ)) := rfl

/-- `g(t) = 1 / B(t)²`. -/
@[law_display fossilizedBirthDeathTaxa]
theorem fossilizedBirthDeathTaxa_g («λ» : PositiveReal) (μ : NonNegativeReal) (ψ : PositiveReal)
    (ρ : PosProbability) (t : ℝ) :
    bdsG («λ» : ℝ) (μ : ℝ) ψ ρ t = 1 / bdsB («λ» : ℝ) (μ : ℝ) ψ ρ t ^ 2 := rfl

/-- `B(t) = e^{-c₁ t/2} (1 - c₂) + e^{c₁ t/2} (1 + c₂)`. -/
@[law_display fossilizedBirthDeathTaxa]
theorem fossilizedBirthDeathTaxa_B («λ» : PositiveReal) (μ : NonNegativeReal) (ψ : PositiveReal)
    (ρ : PosProbability) (t : ℝ) :
    bdsB («λ» : ℝ) (μ : ℝ) ψ ρ t
      = Real.exp (-(bdsC1 («λ» : ℝ) (μ : ℝ) ψ * t / 2)) * (1 - bdsC2 («λ» : ℝ) (μ : ℝ) ψ ρ)
        + Real.exp (bdsC1 («λ» : ℝ) (μ : ℝ) ψ * t / 2) * (1 + bdsC2 («λ» : ℝ) (μ : ℝ) ψ ρ) := rfl

/-- `B'(t) = c₁/2 (e^{c₁ t/2} (1 + c₂) - e^{-c₁ t/2} (1 - c₂))`. -/
@[law_display fossilizedBirthDeathTaxa]
theorem fossilizedBirthDeathTaxa_B' («λ» : PositiveReal) (μ : NonNegativeReal) (ψ : PositiveReal)
    (ρ : PosProbability) (t : ℝ) :
    bdsB' («λ» : ℝ) (μ : ℝ) ψ ρ t
      = bdsC1 («λ» : ℝ) (μ : ℝ) ψ / 2 * (Real.exp (bdsC1 («λ» : ℝ) (μ : ℝ) ψ * t / 2) * (1 + bdsC2 («λ» : ℝ) (μ : ℝ) ψ ρ)
        - Real.exp (-(bdsC1 («λ» : ℝ) (μ : ℝ) ψ * t / 2)) * (1 - bdsC2 («λ» : ℝ) (μ : ℝ) ψ ρ)) := rfl

/-- `c₁ = √((λ - μ - ψ)² + 4λψ)`. -/
@[law_display fossilizedBirthDeathTaxa]
theorem fossilizedBirthDeathTaxa_c1 («λ» : PositiveReal) (μ : NonNegativeReal) (ψ : PositiveReal)
    (ρ : PosProbability) :
    bdsC1 («λ» : ℝ) (μ : ℝ) ψ = Real.sqrt (((«λ» : ℝ) - (μ : ℝ) - ψ) ^ 2 + 4 * («λ» : ℝ) * ψ) := rfl

/-- `c₂ = -(λ - μ - 2λρ - ψ) / c₁`. -/
@[law_display fossilizedBirthDeathTaxa]
theorem fossilizedBirthDeathTaxa_c2 («λ» : PositiveReal) (μ : NonNegativeReal) (ψ : PositiveReal)
    (ρ : PosProbability) :
    bdsC2 («λ» : ℝ) (μ : ℝ) ψ ρ = -((«λ» : ℝ) - (μ : ℝ) - 2 * («λ» : ℝ) * ρ - ψ) / bdsC1 («λ» : ℝ) (μ : ℝ) ψ := rfl

open Classical in
/-- **The density of `fossilizedBirthDeathTaxaDivTurnover` at `(r, ε, ψ, ρ)`**, conditioned on the
number of taxa, the ages random, without a root age: for each set `A` of sampled ancestors and
each ranked tree carrying it, the sampling ages `d_i` of the tips and the heights `0 < y_0 < … <
y_{n-2}` of the `n - 1` vertices have the density `2^{n-1} ḡ(M) / (n! Z_n) · ∏_i (ψ/2 for a
sampled ancestor, w(d_i) for a tip) · ∏_j (λ g(y_j) for a branching)` on the trees with a sample at
the present, `ḡ(M)` the origin's factor integrated over the origins above the root vertex. -/
@[law_display fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxaDivTurnover_density (r : PositiveReal) (ε : Turnover) (ψ : PositiveReal)
    (ρ : PosProbability) :
    fossilizedBirthDeathTaxaDivTurnover (ι := ι) (r, ε, ψ, ρ)
      = (∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ((((Measure.pi (saTipRef A)).prod
              (volume : Measure (Fin (Fintype.card ι - 1) → ℝ))).restrict
            (taxaSupport A τ.1)).withDensity fun z =>
              2 ^ (Fintype.card ι - 1) * ENNReal.ofReal (bdsGTail ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ (taxaRootHeight z))
                / (((Fintype.card ι)! : ℝ≥0∞) * fbdTaxaNorm (FBDTaxaArgs.params (ofDivTurnoverFBDTaxa (r, ε, ψ, ρ))) (Fintype.card ι)) *
              (∏ i, ENNReal.ofReal (if saAncestor A i = 1 then (ψ : ℝ) / 2
                else saTip ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 (taxaAge τ.1 A z i))) *
              ∏ j : Fin (Fintype.card ι - 1), ENNReal.ofReal (if saAncestorNode τ.1 A j = 1 then 1
                else ((r : ℝ) / (1 - ε)) * bdsG ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ (taxaHeight z j))).map (taxaJointMap A τ.1)
        else 0).map Prod.snd :=
  fbdTaxaTreeLaw_eq_sum _ (div_pos r.2 (sub_pos.2 ε.2.2)) ψ.2

/-- **The normaliser `Z_n`** is the coefficient of `zⁿ` in its generating function
`∑_k z^k Z_k = log((1 + c₂(λ, μ, ψ(1 - z), ρ)) / (1 + c₂(λ, μ, ψ(1 - z), ρ(1 - z)))) / λ`, for
`z ∈ [0, 1)` (`tsum_fbdTaxaNorm`). -/
@[law_display fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxaDivTurnover_Z (r : PositiveReal) (ε : Turnover) (ψ : PositiveReal)
    (ρ : PosProbability) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∑' k, ENNReal.ofReal z ^ k * fbdTaxaNorm (FBDTaxaArgs.params (ofDivTurnoverFBDTaxa (r, ε, ψ, ρ))) k
      = ENNReal.ofReal (Real.log ((1 + bdsC2At ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ((ψ : ℝ) * (1 - z)) ρ)
          / (1 + bdsC2At ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ((ψ : ℝ) * (1 - z)) ((ρ : ℝ) * (1 - z)))) / ((r : ℝ) / (1 - ε))) :=
  tsum_fbdTaxaNorm_eq _ (div_pos r.2 (sub_pos.2 ε.2.2)) ψ.2 hz0 hz1

/-- `ḡ(h) = 1 / (c₁ (1 + c₂) ((1 - c₂) + (1 + c₂) e^{c₁ h}))`, the origin's factor `g(T)`
integrated over the origins `T > h` (`lintegral_bdsG_Ioi`). -/
@[law_display fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxaDivTurnover_gbar (r : PositiveReal) (ε : Turnover) (ψ : PositiveReal)
    (ρ : PosProbability) (h : ℝ) :
    bdsGTail ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ h
      = 1 / (bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ * (1 + bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ) *
          ((1 - bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ) + (1 + bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ) * Real.exp (bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ * h))) := rfl

/-- The factor of a tip: `w(0) = 4ρ` at the present, `w(s) = ψ p₀(s) / g(s)` for a fossil. -/
@[law_display fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxaDivTurnover_w (r : PositiveReal) (ε : Turnover) (ψ : PositiveReal)
    (ρ : PosProbability) (s : ℝ) :
    saTip ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ 0 s
      = if s = 0 then 4 * (ρ : ℝ) else (ψ : ℝ) * bdsP0 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ s / bdsG ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ s := by
  unfold saTip
  simp

/-- `p₀(t) = (λ + μ + ψ - 2 B'(t)/B(t)) / (2λ)`. -/
@[law_display fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxaDivTurnover_p0 (r : PositiveReal) (ε : Turnover) (ψ : PositiveReal)
    (ρ : PosProbability) (t : ℝ) :
    bdsP0 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t
      = (((r : ℝ) / (1 - ε)) + ((ε : ℝ) * ((r : ℝ) / (1 - ε))) + ψ - 2 * (bdsB' ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t / bdsB ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t)) / (2 * ((r : ℝ) / (1 - ε))) := rfl

/-- `g(t) = 1 / B(t)²`. -/
@[law_display fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxaDivTurnover_g (r : PositiveReal) (ε : Turnover) (ψ : PositiveReal)
    (ρ : PosProbability) (t : ℝ) :
    bdsG ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t = 1 / bdsB ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t ^ 2 := rfl

/-- `B(t) = e^{-c₁ t/2} (1 - c₂) + e^{c₁ t/2} (1 + c₂)`. -/
@[law_display fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxaDivTurnover_B (r : PositiveReal) (ε : Turnover) (ψ : PositiveReal)
    (ρ : PosProbability) (t : ℝ) :
    bdsB ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t
      = Real.exp (-(bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ * t / 2)) * (1 - bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ)
        + Real.exp (bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ * t / 2) * (1 + bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ) := rfl

/-- `B'(t) = c₁/2 (e^{c₁ t/2} (1 + c₂) - e^{-c₁ t/2} (1 - c₂))`. -/
@[law_display fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxaDivTurnover_B' (r : PositiveReal) (ε : Turnover) (ψ : PositiveReal)
    (ρ : PosProbability) (t : ℝ) :
    bdsB' ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ t
      = bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ / 2 * (Real.exp (bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ * t / 2) * (1 + bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ)
        - Real.exp (-(bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ * t / 2)) * (1 - bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ)) := rfl

/-- `c₁ = √((λ - μ - ψ)² + 4λψ)`. -/
@[law_display fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxaDivTurnover_c1 (r : PositiveReal) (ε : Turnover) (ψ : PositiveReal)
    (ρ : PosProbability) :
    bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ = Real.sqrt ((((r : ℝ) / (1 - ε)) - ((ε : ℝ) * ((r : ℝ) / (1 - ε))) - ψ) ^ 2 + 4 * ((r : ℝ) / (1 - ε)) * ψ) := rfl

/-- `c₂ = -(λ - μ - 2λρ - ψ) / c₁`. -/
@[law_display fossilizedBirthDeathTaxaDivTurnover]
theorem fossilizedBirthDeathTaxaDivTurnover_c2 (r : PositiveReal) (ε : Turnover) (ψ : PositiveReal)
    (ρ : PosProbability) :
    bdsC2 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ ρ = -(((r : ℝ) / (1 - ε)) - ((ε : ℝ) * ((r : ℝ) / (1 - ε))) - 2 * ((r : ℝ) / (1 - ε)) * ρ - ψ) / bdsC1 ((r : ℝ) / (1 - ε)) ((ε : ℝ) * ((r : ℝ) / (1 - ε))) ψ := rfl

/-! ### The coalescent -/

/-- **The density of `Coalescent(populationSize = θ, taxa)`**, the tips sampled at the ages `s`,
at every tree sampled at the ages `s`: `θ^{-(n-1)} exp(-(1/θ) ∑_{i=0}^{m-1} C(k_i, 2) (τ_{i+1} - τ_i))`, over the
`m` intervals between the events `τ_0 < … < τ_m` (`0`, the sampling ages, the coalescences), `k_i`
lineages in the `i`-th. -/
@[phylospec_display coalescent]
theorem coalescent_density (s : ι → NonNegativeReal) (θ : PositiveReal) (t : TimeTree ι)
    (ht : SampledAt (fun a => (s a : ℝ)) t) :
    (coalescent s).dens θ t = ENNReal.ofReal (1 / θ ^ (Fintype.card ι - 1) * Real.exp (-(1 / θ *
      ∑ i ∈ Finset.range
          (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
        ((intervalLineages (fun a => (s a : ℝ))
            (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
          (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1)
            - eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) :=
  treeDens_eq_intervals θ.2 (fun a => (s a).2) t
    (treeDens_ne_zero_of_sampledAt θ.2 (fun a => (s a).2) ht)

/-! ### The coalescent with a population function -/

section Pop

variable {Φ : Type*} [MeasurableSpace Φ]

/-- **The density of `Coalescent(populationSize: F a, taxa)`**, at every tree sampled at the ages `s`:
`Z⁻¹ ∏_j N(x_j)⁻¹ · exp(-∑_{i=0}^{m-1} C(k_i, 2) (I(τ_{i+1}) - I(τ_i)))`, with `N` the size, `I` its
intensity and `Z` the probability of completion. -/
theorem popCoalescent_density (F : Φ → SizeFun) (hF : Measurable fun z : Φ × ℝ => (F z.1).N z.2)
    (s : ι → NonNegativeReal) (a : Φ) (t : TimeTree ι)
    (ht : SampledAt (fun a => (s a : ℝ)) t) :
    (popCoalescent F hF s).dens a t = (popNorm (F a) (fun a => (s a : ℝ)) 0)⁻¹ * ENNReal.ofReal
      ((∏ j, ((F a).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
        ∑ i ∈ Finset.range
            (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
          ((intervalLineages (fun a => (s a : ℝ))
              (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
            ((F a).intensity
                (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
              - (F a).intensity
                (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) := by
  change (popNorm (F a) (fun i => (s i : ℝ)) 0)⁻¹ * popDens (F a) (fun i => (s i : ℝ)) 0 t = _
  rw [popDens_eq_intervals (F a) (fun a => (s a).2) t (popDens_ne_zero_of_sampledAt (F a) (fun a => (s a).2) ht)]

/-- **The density of `Coalescent(constantPopulationFunction(populationSize = θ))`**, at every tree sampled at the ages `s`. -/
@[phylospec_display constantCoalescent]
theorem constantCoalescent_density (s : ι → NonNegativeReal) (θ : PositiveReal)
    (t : TimeTree ι) (ht : SampledAt (fun a => (s a : ℝ)) t) :
    (constantCoalescent s).dens θ t
      = (popNorm (SizeFun.constant θ θ.2) (fun a => (s a : ℝ)) 0)⁻¹ * ENNReal.ofReal
        ((∏ j, ((SizeFun.constant θ θ.2).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((SizeFun.constant θ θ.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (SizeFun.constant θ θ.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) :=
  popCoalescent_density _ _ s _ t ht

/-- The population size of `Coalescent(constantPopulationFunction(populationSize = θ))`. -/
@[phylospec_display constantCoalescent]
theorem constantCoalescent_N (θ : PositiveReal) (u : ℝ) :
    (SizeFun.constant θ θ.2).N u = θ := rfl

/-- The intensity of `Coalescent(constantPopulationFunction(populationSize = θ))`: `I(t) = ∫₀ᵗ du / N(u)`. -/
@[phylospec_display constantCoalescent]
theorem constantCoalescent_I (θ : PositiveReal) (t : ℝ) (ht : 0 ≤ t) :
    (SizeFun.constant θ θ.2).intensity t = ∫ u in (0 : ℝ)..t, ((SizeFun.constant θ θ.2).N u)⁻¹ :=
  SizeFun.intensity_eq _ ht

/-- **The density of `Coalescent(exponentialPopulationFunction(populationSize = N₀, growthRate = g))`**, at every tree sampled at the ages `s`. -/
@[phylospec_display exponentialCoalescent]
theorem exponentialCoalescent_density (s : ι → NonNegativeReal) (N₀ : PositiveReal) (g : ℝ)
    (t : TimeTree ι) (ht : SampledAt (fun a => (s a : ℝ)) t) :
    (exponentialCoalescent s).dens (N₀, g) t
      = (popNorm (SizeFun.exponential N₀ g N₀.2) (fun a => (s a : ℝ)) 0)⁻¹ * ENNReal.ofReal
        ((∏ j, ((SizeFun.exponential N₀ g N₀.2).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((SizeFun.exponential N₀ g N₀.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (SizeFun.exponential N₀ g N₀.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) :=
  popCoalescent_density _ _ s _ t ht

/-- The population size of `Coalescent(exponentialPopulationFunction(populationSize = N₀, growthRate = g))`. -/
@[phylospec_display exponentialCoalescent]
theorem exponentialCoalescent_N (N₀ : PositiveReal) (g : ℝ) (u : ℝ) :
    (SizeFun.exponential N₀ g N₀.2).N u = N₀ * Real.exp (-g * u) := rfl

/-- The intensity of `Coalescent(exponentialPopulationFunction(populationSize = N₀, growthRate = g))`: `I(t) = ∫₀ᵗ du / N(u)`. -/
@[phylospec_display exponentialCoalescent]
theorem exponentialCoalescent_I (N₀ : PositiveReal) (g : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (SizeFun.exponential N₀ g N₀.2).intensity t = ∫ u in (0 : ℝ)..t, ((SizeFun.exponential N₀ g N₀.2).N u)⁻¹ :=
  SizeFun.intensity_eq _ ht

/-- **The density of `Coalescent(exponentialPopulationFunction(populationSize = N₀, growthRate = g, ancestralPopulationSize = N_A))`**, at every tree sampled at the ages `s`. -/
@[phylospec_display exponentialAsymCoalescent]
theorem exponentialAsymCoalescent_density (s : ι → NonNegativeReal) (N₀ : PositiveReal) (g : ℝ) (N_A : PositiveReal)
    (hg : 0 ≤ g ∨ (N_A : ℝ) ≤ N₀)
    (t : TimeTree ι) (ht : SampledAt (fun a => (s a : ℝ)) t) :
    (exponentialAsymCoalescent s).dens ⟨(N₀, g, N_A), hg⟩ t
      = (popNorm (SizeFun.exponentialAsym N₀ g N_A N₀.2 N_A.2 hg) (fun a => (s a : ℝ)) 0)⁻¹ * ENNReal.ofReal
        ((∏ j, ((SizeFun.exponentialAsym N₀ g N_A N₀.2 N_A.2 hg).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((SizeFun.exponentialAsym N₀ g N_A N₀.2 N_A.2 hg).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (SizeFun.exponentialAsym N₀ g N_A N₀.2 N_A.2 hg).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) :=
  popCoalescent_density _ _ s _ t ht

/-- The population size of `Coalescent(exponentialPopulationFunction(populationSize = N₀, growthRate = g, ancestralPopulationSize = N_A))`. -/
@[phylospec_display exponentialAsymCoalescent]
theorem exponentialAsymCoalescent_N (N₀ : PositiveReal) (g : ℝ) (N_A : PositiveReal)
    (hg : 0 ≤ g ∨ (N_A : ℝ) ≤ N₀) (u : ℝ) :
    (SizeFun.exponentialAsym N₀ g N_A N₀.2 N_A.2 hg).N u = N_A + (N₀ - N_A) * Real.exp (-g * u) := rfl

/-- The intensity of `Coalescent(exponentialPopulationFunction(populationSize = N₀, growthRate = g, ancestralPopulationSize = N_A))`: `I(t) = ∫₀ᵗ du / N(u)`. -/
@[phylospec_display exponentialAsymCoalescent]
theorem exponentialAsymCoalescent_I (N₀ : PositiveReal) (g : ℝ) (N_A : PositiveReal)
    (hg : 0 ≤ g ∨ (N_A : ℝ) ≤ N₀) (t : ℝ) (ht : 0 ≤ t) :
    (SizeFun.exponentialAsym N₀ g N_A N₀.2 N_A.2 hg).intensity t = ∫ u in (0 : ℝ)..t, ((SizeFun.exponentialAsym N₀ g N_A N₀.2 N_A.2 hg).N u)⁻¹ :=
  SizeFun.intensity_eq _ ht

/-- **The density of `Coalescent(logisticPopulationFunction(inflectionAge = t₅₀, carryingCapacity = K, growthRate = g))`**, at every tree sampled at the ages `s`. -/
@[phylospec_display logisticCoalescent]
theorem logisticCoalescent_density (s : ι → NonNegativeReal) (t₅₀ : NonNegativeReal) (K : PositiveReal) (g : ℝ)
    (t : TimeTree ι) (ht : SampledAt (fun a => (s a : ℝ)) t) :
    (logisticCoalescent s).dens (t₅₀, K, g) t
      = (popNorm (SizeFun.logistic t₅₀ K g K.2) (fun a => (s a : ℝ)) 0)⁻¹ * ENNReal.ofReal
        ((∏ j, ((SizeFun.logistic t₅₀ K g K.2).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((SizeFun.logistic t₅₀ K g K.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (SizeFun.logistic t₅₀ K g K.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) :=
  popCoalescent_density _ _ s _ t ht

/-- The population size of `Coalescent(logisticPopulationFunction(inflectionAge = t₅₀, carryingCapacity = K, growthRate = g))`. -/
@[phylospec_display logisticCoalescent]
theorem logisticCoalescent_N (t₅₀ : NonNegativeReal) (K : PositiveReal) (g : ℝ) (u : ℝ) :
    (SizeFun.logistic t₅₀ K g K.2).N u = K / (1 + Real.exp (g * (u - t₅₀))) := rfl

/-- The intensity of `Coalescent(logisticPopulationFunction(inflectionAge = t₅₀, carryingCapacity = K, growthRate = g))`: `I(t) = ∫₀ᵗ du / N(u)`. -/
@[phylospec_display logisticCoalescent]
theorem logisticCoalescent_I (t₅₀ : NonNegativeReal) (K : PositiveReal) (g : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (SizeFun.logistic t₅₀ K g K.2).intensity t = ∫ u in (0 : ℝ)..t, ((SizeFun.logistic t₅₀ K g K.2).N u)⁻¹ :=
  SizeFun.intensity_eq _ ht

/-- **The density of `Coalescent(expansionPopulationFunction(populationSize = N_C, growthRate = g, transitionAge = t_x))`**, at every tree sampled at the ages `s`. -/
@[phylospec_display exponentialPlateauCoalescent]
theorem exponentialPlateauCoalescent_density (s : ι → NonNegativeReal) (N_C : PositiveReal) (g : ℝ) (t_x : NonNegativeReal)
    (t : TimeTree ι) (ht : SampledAt (fun a => (s a : ℝ)) t) :
    (exponentialPlateauCoalescent s).dens (N_C, g, t_x) t
      = (popNorm (SizeFun.exponentialPlateau N_C g t_x N_C.2) (fun a => (s a : ℝ)) 0)⁻¹ * ENNReal.ofReal
        ((∏ j, ((SizeFun.exponentialPlateau N_C g t_x N_C.2).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((SizeFun.exponentialPlateau N_C g t_x N_C.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (SizeFun.exponentialPlateau N_C g t_x N_C.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) :=
  popCoalescent_density _ _ s _ t ht

/-- The population size of `Coalescent(expansionPopulationFunction(populationSize = N_C, growthRate = g, transitionAge = t_x))`. -/
@[phylospec_display exponentialPlateauCoalescent]
theorem exponentialPlateauCoalescent_N (N_C : PositiveReal) (g : ℝ) (t_x : NonNegativeReal) (u : ℝ) :
    (SizeFun.exponentialPlateau N_C g t_x N_C.2).N u = N_C * Real.exp (-g * max (u - t_x) 0) := rfl

/-- The intensity of `Coalescent(expansionPopulationFunction(populationSize = N_C, growthRate = g, transitionAge = t_x))`: `I(t) = ∫₀ᵗ du / N(u)`. -/
@[phylospec_display exponentialPlateauCoalescent]
theorem exponentialPlateauCoalescent_I (N_C : PositiveReal) (g : ℝ) (t_x : NonNegativeReal) (t : ℝ) (ht : 0 ≤ t) :
    (SizeFun.exponentialPlateau N_C g t_x N_C.2).intensity t = ∫ u in (0 : ℝ)..t, ((SizeFun.exponentialPlateau N_C g t_x N_C.2).N u)⁻¹ :=
  SizeFun.intensity_eq _ ht

/-- **The density of `Coalescent(expansionPopulationFunction(populationSize = N_C, growthRate = g, transitionAge = t_x, ancestralPopulationSize = N_A))`**, at every tree sampled at the ages `s`. -/
@[phylospec_display exponentialPlateauAsymCoalescent]
theorem exponentialPlateauAsymCoalescent_density (s : ι → NonNegativeReal) (N_C : PositiveReal) (g : ℝ) (t_x : NonNegativeReal)
    (N_A : PositiveReal) (hg : 0 ≤ g ∨ (N_A : ℝ) ≤ N_C)
    (t : TimeTree ι) (ht : SampledAt (fun a => (s a : ℝ)) t) :
    (exponentialPlateauAsymCoalescent s).dens ⟨(N_C, g, t_x, N_A), hg⟩ t
      = (popNorm (SizeFun.exponentialPlateauAsym N_C g t_x N_A N_C.2 N_A.2 hg) (fun a => (s a : ℝ)) 0)⁻¹ * ENNReal.ofReal
        ((∏ j, ((SizeFun.exponentialPlateauAsym N_C g t_x N_A N_C.2 N_A.2 hg).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((SizeFun.exponentialPlateauAsym N_C g t_x N_A N_C.2 N_A.2 hg).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (SizeFun.exponentialPlateauAsym N_C g t_x N_A N_C.2 N_A.2 hg).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) :=
  popCoalescent_density _ _ s _ t ht

/-- The population size of `Coalescent(expansionPopulationFunction(populationSize = N_C, growthRate = g, transitionAge = t_x, ancestralPopulationSize = N_A))`. -/
@[phylospec_display exponentialPlateauAsymCoalescent]
theorem exponentialPlateauAsymCoalescent_N (N_C : PositiveReal) (g : ℝ) (t_x : NonNegativeReal)
    (N_A : PositiveReal) (hg : 0 ≤ g ∨ (N_A : ℝ) ≤ N_C) (u : ℝ) :
    (SizeFun.exponentialPlateauAsym N_C g t_x N_A N_C.2 N_A.2 hg).N u = N_A + (N_C - N_A) * Real.exp (-g * max (u - t_x) 0) := rfl

/-- The intensity of `Coalescent(expansionPopulationFunction(populationSize = N_C, growthRate = g, transitionAge = t_x, ancestralPopulationSize = N_A))`: `I(t) = ∫₀ᵗ du / N(u)`. -/
@[phylospec_display exponentialPlateauAsymCoalescent]
theorem exponentialPlateauAsymCoalescent_I (N_C : PositiveReal) (g : ℝ) (t_x : NonNegativeReal)
    (N_A : PositiveReal) (hg : 0 ≤ g ∨ (N_A : ℝ) ≤ N_C) (t : ℝ) (ht : 0 ≤ t) :
    (SizeFun.exponentialPlateauAsym N_C g t_x N_A N_C.2 N_A.2 hg).intensity t = ∫ u in (0 : ℝ)..t, ((SizeFun.exponentialPlateauAsym N_C g t_x N_A N_C.2 N_A.2 hg).N u)⁻¹ :=
  SizeFun.intensity_eq _ ht

/-- **The density of `SkylineCoalescent(populationSizes = θ, changeTimes = c)`**, at every tree sampled at the ages `s`. -/
@[phylospec_display skylineCoalescent]
theorem skylineCoalescent_density (k : ℕ) (s : ι → NonNegativeReal) (θ : Fin (k + 1) → PositiveReal)
    (c : Fin k → PositiveReal) (hc : StrictMono fun i => (c i : ℝ))
    (t : TimeTree ι) (ht : SampledAt (fun a => (s a : ℝ)) t) :
    (skylineCoalescent k s).dens ⟨(θ, c), hc⟩ t
      = (popNorm (skylineSize ⟨(θ, c), hc⟩) (fun a => (s a : ℝ)) 0)⁻¹ * ENNReal.ofReal
        ((∏ j, ((skylineSize ⟨(θ, c), hc⟩).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((skylineSize ⟨(θ, c), hc⟩).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (skylineSize ⟨(θ, c), hc⟩).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) :=
  popCoalescent_density _ _ s _ t ht

/-- The population size of `SkylineCoalescent(populationSizes = θ, changeTimes = c)`. -/
@[phylospec_display skylineCoalescent]
theorem skylineCoalescent_N (k : ℕ) (θ : Fin (k + 1) → PositiveReal)
    (c : Fin k → PositiveReal) (hc : StrictMono fun i => (c i : ℝ)) (u : ℝ) :
    (skylineSize ⟨(θ, c), hc⟩).N u = θ (epoch (fun i => (c i : ℝ)) u) := rfl

/-- The intensity of `SkylineCoalescent(populationSizes = θ, changeTimes = c)`: `I(t) = ∫₀ᵗ du / N(u)`. -/
@[phylospec_display skylineCoalescent]
theorem skylineCoalescent_I (k : ℕ) (θ : Fin (k + 1) → PositiveReal)
    (c : Fin k → PositiveReal) (hc : StrictMono fun i => (c i : ℝ)) (t : ℝ) (ht : 0 ≤ t) :
    (skylineSize ⟨(θ, c), hc⟩).intensity t = ∫ u in (0 : ℝ)..t, ((skylineSize ⟨(θ, c), hc⟩).N u)⁻¹ :=
  SizeFun.intensity_eq _ ht

/-- `Z` for `constantCoalescent`: the probability that the coalescent completes, as an integral over the reference
measure `ν` of the time-trees with tips sampled at the ages `s`. -/
@[phylospec_display constantCoalescent]
theorem constantCoalescent_Z (s : ι → NonNegativeReal) (θ : PositiveReal) :
    popNorm (SizeFun.constant θ θ.2) (fun a => (s a : ℝ)) 0 = ∫⁻ t, ENNReal.ofReal
      ((∏ j, ((SizeFun.constant θ θ.2).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((SizeFun.constant θ θ.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (SizeFun.constant θ θ.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) ∂refMeasure (fun a => (s a : ℝ)) :=
  popNorm_eq_lintegral _ fun a => (s a).2

/-- `Z` for `exponentialCoalescent`: the probability that the coalescent completes, as an integral over the reference
measure `ν` of the time-trees with tips sampled at the ages `s`. -/
@[phylospec_display exponentialCoalescent]
theorem exponentialCoalescent_Z (s : ι → NonNegativeReal) (N₀ : PositiveReal) (g : ℝ) :
    popNorm (SizeFun.exponential N₀ g N₀.2) (fun a => (s a : ℝ)) 0 = ∫⁻ t, ENNReal.ofReal
      ((∏ j, ((SizeFun.exponential N₀ g N₀.2).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((SizeFun.exponential N₀ g N₀.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (SizeFun.exponential N₀ g N₀.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) ∂refMeasure (fun a => (s a : ℝ)) :=
  popNorm_eq_lintegral _ fun a => (s a).2

/-- `Z` for `exponentialAsymCoalescent`: the probability that the coalescent completes, as an integral over the reference
measure `ν` of the time-trees with tips sampled at the ages `s`. -/
@[phylospec_display exponentialAsymCoalescent]
theorem exponentialAsymCoalescent_Z (s : ι → NonNegativeReal) (N₀ : PositiveReal) (g : ℝ) (N_A : PositiveReal) (hg : 0 ≤ g ∨ (N_A : ℝ) ≤ N₀) :
    popNorm (SizeFun.exponentialAsym N₀ g N_A N₀.2 N_A.2 hg) (fun a => (s a : ℝ)) 0 = ∫⁻ t, ENNReal.ofReal
      ((∏ j, ((SizeFun.exponentialAsym N₀ g N_A N₀.2 N_A.2 hg).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((SizeFun.exponentialAsym N₀ g N_A N₀.2 N_A.2 hg).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (SizeFun.exponentialAsym N₀ g N_A N₀.2 N_A.2 hg).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) ∂refMeasure (fun a => (s a : ℝ)) :=
  popNorm_eq_lintegral _ fun a => (s a).2

/-- `Z` for `logisticCoalescent`: the probability that the coalescent completes, as an integral over the reference
measure `ν` of the time-trees with tips sampled at the ages `s`. -/
@[phylospec_display logisticCoalescent]
theorem logisticCoalescent_Z (s : ι → NonNegativeReal) (t₅₀ : NonNegativeReal) (K : PositiveReal) (g : ℝ) :
    popNorm (SizeFun.logistic t₅₀ K g K.2) (fun a => (s a : ℝ)) 0 = ∫⁻ t, ENNReal.ofReal
      ((∏ j, ((SizeFun.logistic t₅₀ K g K.2).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((SizeFun.logistic t₅₀ K g K.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (SizeFun.logistic t₅₀ K g K.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) ∂refMeasure (fun a => (s a : ℝ)) :=
  popNorm_eq_lintegral _ fun a => (s a).2

/-- `Z` for `exponentialPlateauCoalescent`: the probability that the coalescent completes, as an integral over the reference
measure `ν` of the time-trees with tips sampled at the ages `s`. -/
@[phylospec_display exponentialPlateauCoalescent]
theorem exponentialPlateauCoalescent_Z (s : ι → NonNegativeReal) (N_C : PositiveReal) (g : ℝ) (t_x : NonNegativeReal) :
    popNorm (SizeFun.exponentialPlateau N_C g t_x N_C.2) (fun a => (s a : ℝ)) 0 = ∫⁻ t, ENNReal.ofReal
      ((∏ j, ((SizeFun.exponentialPlateau N_C g t_x N_C.2).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((SizeFun.exponentialPlateau N_C g t_x N_C.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (SizeFun.exponentialPlateau N_C g t_x N_C.2).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) ∂refMeasure (fun a => (s a : ℝ)) :=
  popNorm_eq_lintegral _ fun a => (s a).2

/-- `Z` for `exponentialPlateauAsymCoalescent`: the probability that the coalescent completes, as an integral over the reference
measure `ν` of the time-trees with tips sampled at the ages `s`. -/
@[phylospec_display exponentialPlateauAsymCoalescent]
theorem exponentialPlateauAsymCoalescent_Z (s : ι → NonNegativeReal) (N_C : PositiveReal) (g : ℝ) (t_x : NonNegativeReal) (N_A : PositiveReal) (hg : 0 ≤ g ∨ (N_A : ℝ) ≤ N_C) :
    popNorm (SizeFun.exponentialPlateauAsym N_C g t_x N_A N_C.2 N_A.2 hg) (fun a => (s a : ℝ)) 0 = ∫⁻ t, ENNReal.ofReal
      ((∏ j, ((SizeFun.exponentialPlateauAsym N_C g t_x N_A N_C.2 N_A.2 hg).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((SizeFun.exponentialPlateauAsym N_C g t_x N_A N_C.2 N_A.2 hg).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (SizeFun.exponentialPlateauAsym N_C g t_x N_A N_C.2 N_A.2 hg).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) ∂refMeasure (fun a => (s a : ℝ)) :=
  popNorm_eq_lintegral _ fun a => (s a).2

/-- `Z` for `skylineCoalescent`: the probability that the coalescent completes, as an integral over the reference
measure `ν` of the time-trees with tips sampled at the ages `s`. -/
@[phylospec_display skylineCoalescent]
theorem skylineCoalescent_Z (k : ℕ) (s : ι → NonNegativeReal) (θ : Fin (k + 1) → PositiveReal) (c : Fin k → PositiveReal) (hc : StrictMono fun i => (c i : ℝ)) :
    popNorm (skylineSize ⟨(θ, c), hc⟩) (fun a => (s a : ℝ)) 0 = ∫⁻ t, ENNReal.ofReal
      ((∏ j, ((skylineSize ⟨(θ, c), hc⟩).N (rankHeights t.toGen (Fintype.card ι - 1) j))⁻¹) * Real.exp (-
          ∑ i ∈ Finset.range (eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))),
            ((intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
              ((skylineSize ⟨(θ, c), hc⟩).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1))
                - (skylineSize ⟨(θ, c), hc⟩).intensity (eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i)))) ∂refMeasure (fun a => (s a : ℝ)) :=
  popNorm_eq_lintegral _ fun a => (s a).2

end Pop

/-! ### The phylogenetic CTMC -/

section CTMC

open Matrix

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- `L_k(o, z)`: the partial likelihood of the tips of the oriented tree `o` at the site `k` of the
alignment `x`, given the state `z` at the root of `o` (Felsenstein's pruning, `partialLik`). -/
noncomputable def siteLik {m : ℕ} (Q : Matrix S S ℝ) (x : Fin m → ι → S) (k : Fin m)
    (o : OrientedTimeTree ι) (z : S) : ℝ :=
  OrientedTimeTree.partialLik Q (tipIndicator (x k)) o z

/-- **The density of `PhyloCTMC(tree, qMatrix)`**, the tree given by an oriented tree `o`: the
product over the sites of the partial likelihood at the root, averaged over the root
frequencies. -/
@[phylospec_display phyloCTMC]
theorem phyloCTMC_density (m : ℕ) (o : OrientedTimeTree ι) (ho : o.WellFormed)
    (htips : (TimeTree.mk o ho).tips = Finset.univ) (Q : S → S → ℝ) (π : S → ℝ)
    (hQ : IsRateMatrix (Q : Matrix S S ℝ) ∧ (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧
      π ᵥ* (Q : Matrix S S ℝ) = 0)
    (x : Fin m → ι → S) :
    (phyloCTMC (ι := ι) (S := S) m).dens (⟨TimeTree.mk o ho, htips⟩, ⟨(Q, π), hQ⟩) x
      = ENNReal.ofReal (∏ k, ∑ z, π z * siteLik Q x k o z) := rfl

/-- At a tip, the partial likelihood is `1` at the observed state and `0` elsewhere. -/
@[phylospec_display phyloCTMC]
theorem phyloCTMC_leaf {m : ℕ} (Q : S → S → ℝ) (x : Fin m → ι → S) (k : Fin m) (i : ι) (a : ℝ)
    (z : S) :
    siteLik (Q : Matrix S S ℝ) x k (OrientedTimeTree.leaf i a) z = if z = x k i then 1 else 0 :=
  rfl

/-- **Felsenstein's pruning**: at a node at the height `u` with the subtrees `l` and `r`, the
partial likelihood is the product over the two branches of the sum over the state at the lower end
of the transition probability along the branch times the partial likelihood below. -/
@[phylospec_display phyloCTMC]
theorem phyloCTMC_node {m : ℕ} (Q : S → S → ℝ) (x : Fin m → ι → S) (k : Fin m) (u : ℝ)
    (l r : OrientedTimeTree ι) (z : S) :
    siteLik (Q : Matrix S S ℝ) x k (OrientedTimeTree.node u l r) z
      = (∑ z', transition (Q : Matrix S S ℝ) (u - l.height) z z' * siteLik Q x k l z') *
        (∑ z', transition (Q : Matrix S S ℝ) (u - r.height) z z' * siteLik Q x k r z') := rfl

end CTMC

/-! ### The symbols of the coalescent densities -/

/-- `E`, the event points: `0`, the sampling ages and the coalescence heights. -/
@[phylospec_display coalescent constantCoalescent exponentialCoalescent exponentialAsymCoalescent
  logisticCoalescent exponentialPlateauCoalescent exponentialPlateauAsymCoalescent skylineCoalescent
  classicSkylineCoalescent]
theorem eventPoints_display (s : ι → NonNegativeReal) (t : TimeTree ι) :
    eventPoints (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))
      = insert 0 (Finset.univ.image (fun a => (s a : ℝ)) ∪ Finset.univ.image (rankHeights t.toGen (Fintype.card ι - 1))) := rfl

/-- `m`, the number of intervals between consecutive events: one less than the number of events. -/
@[phylospec_display coalescent constantCoalescent exponentialCoalescent exponentialAsymCoalescent
  logisticCoalescent exponentialPlateauCoalescent exponentialPlateauAsymCoalescent skylineCoalescent
  classicSkylineCoalescent]
theorem eventCount_display (s : ι → NonNegativeReal) (t : TimeTree ι) :
    eventCount (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) = #(eventPoints (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))) - 1 := rfl

/-- `τ_i`, the `i`-th smallest event, counted from `τ_0 = 0`. -/
@[phylospec_display coalescent constantCoalescent exponentialCoalescent exponentialAsymCoalescent
  logisticCoalescent exponentialPlateauCoalescent exponentialPlateauAsymCoalescent skylineCoalescent
  classicSkylineCoalescent]
theorem eventTime_display (s : ι → NonNegativeReal) (t : TimeTree ι) (i : ℕ) :
    eventTime (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i = ((eventPoints (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1))).sort (· ≤ ·)).getD i 0 := rfl

/-- `k_i`, the number of lineages in `(τ_i, τ_{i+1})`: the tips sampled by `τ_i` less the
coalescences by `τ_i`. -/
@[phylospec_display coalescent constantCoalescent exponentialCoalescent exponentialAsymCoalescent
  logisticCoalescent exponentialPlateauCoalescent exponentialPlateauAsymCoalescent skylineCoalescent
  classicSkylineCoalescent]
theorem intervalLineages_display (s : ι → NonNegativeReal) (t : TimeTree ι) (i : ℕ) :
    intervalLineages (fun a => (s a : ℝ)) (rankHeights t.toGen (Fintype.card ι - 1)) i
      = #{a | (s a : ℝ) ≤ eventTime (fun a => (s a : ℝ))
            (rankHeights t.toGen (Fintype.card ι - 1)) i}
        - #{j | rankHeights t.toGen (Fintype.card ι - 1) j ≤ eventTime (fun a => (s a : ℝ))
            (rankHeights t.toGen (Fintype.card ι - 1)) i} := rfl

/-- `e(u)`, the epoch of the age `u` in `SkylineCoalescent(populationSizes, changeTimes)`: the
number of change times by `u`. -/
@[phylospec_display skylineCoalescent]
theorem skylineCoalescent_e (k : ℕ) (c : Fin k → PositiveReal) (u : ℝ) :
    (epoch (fun i => (c i : ℝ)) u : ℕ) = #{i | (c i : ℝ) ≤ u} := rfl

/-- `c(u)`, the number of coalescences by the age `u`, in the classic skyline. -/
@[phylospec_display classicSkylineCoalescent]
theorem classicSkylineCoalescent_c (t : TimeTree ι) (u : ℝ) :
    skyEpoch (rankHeights t.toGen (Fintype.card ι - 1)) u
      = #{j | rankHeights t.toGen (Fintype.card ι - 1) j ≤ u} := rfl

/-- `N_j = θ_{h(j)}`, the size at the coalescence `j` of the classic skyline: the size of its group,
for each of the `n - 1` coalescences. -/
@[phylospec_display classicSkylineCoalescent]
theorem classicSkylineCoalescent_N {K : ℕ} (θ : Fin K → PositiveReal) (g : Fin K → PositiveInteger)
    (hg : ∑ i, (g i : ℕ) = Fintype.card ι - 1) (j : ℕ) (hj : j < Fintype.card ι - 1) :
    skySize (θ, g) j = θ ⟨skyGroup g j, skyGroup_lt hg hj⟩ := by
  unfold skySize
  rw [dif_pos (skyGroup_lt hg hj)]

/-- `h(j)`, the group of the coalescence `j` in the classic skyline: the number of groups whose
coalescences all come before it. -/
@[phylospec_display classicSkylineCoalescent]
theorem classicSkylineCoalescent_h {K : ℕ} (g : Fin K → PositiveInteger) (j : ℕ) :
    skyGroup g j = #{i | ∑ l ∈ Finset.Iic i, (g l : ℕ) ≤ j} := by
  unfold skyGroup
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [show Finset.univ.filter (· ≤ i) = Finset.Iic i by ext; simp]

end Spec

end PhyloLean
