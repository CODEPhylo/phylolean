import PhyloLean.Coalescent.TreeDensity
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The density of the coalescent with a varying population size

With a population size `N(u)` that varies with the height `u`, pairs of lineages coalesce at rate
`1 / N(u)`. The coalescent here measures time by the time change `Λ` (its intensity
`Λ(u) = ∫ du / N(u)`), and its clocks ring after `Λ` has advanced by a mean-one exponential amount.
When `Λ` has a derivative `Λ' = 1 / N` outside a countable set (a population size that is
continuous, or piecewise continuous like a skyline, will do), the coalescence of the pair `p`
first, at height `σ`, has density
`Λ'(σ) exp(-∑_q (Λ(σ) - Λ(start q))⁺)` after the start of `p`, the sum over the pairs `q` present.
The density along a history, on each ranked tree, and on tree space follows as for a constant
size, from the step density alone.

| Object | Meaning |
|---|---|
| `DiffOffCountable Λ` | `Λ` is differentiable outside a countable set |
| `varStepDens Λ 𝒜 T t₀ p σ` | `Λ'(σ) exp(-∑_q (Λ σ - Λ (start q))⁺)` for `σ` after the start of `p`, else `0` |

| Theorem | Statement |
|---|---|
| `lintegral_comp_timeChange` | the change of variables `∫ h(v) dv = ∫ Λ'(σ) h(Λ σ) dσ` |
| `lintegral_firstPair_var` | the law of the first coalescence: density `varStepDens Λ` |
| `isStepDens_varStepDens` | `varStepDens Λ` is a step density of `Λ` |
| `history_times_law_var` | the history and the heights of the coalescences: density `histDensOf (varStepDens Λ)` |
| `treePrior_ranked_rankHeights_var` | on each ranked tree, the heights in order of rank: density `rankDensOf (varStepDens Λ)` |
| `treePrior_eq_withDensity_var` | **`treePrior Λ s t₀ = (refMeasure s).withDensity (treeDensOf (varStepDens Λ) s t₀)`** |
| `varStepDens_of_isConstRate` | for a constant size `θ`, `varStepDens Λ = stepDens θ` |
-/

open MeasureTheory Finset Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The change of variables -/

/-- The time change has a derivative outside a countable set. -/
def DiffOffCountable (Λ : ℝ ≃o ℝ) : Prop :=
  ∃ N : Set ℝ, N.Countable ∧ ∀ σ ∉ N, DifferentiableAt ℝ Λ σ

/-- **The change of variables along the time change**: `∫ h(v) dv = ∫ Λ'(σ) h(Λ σ) dσ`. -/
theorem lintegral_comp_timeChange {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ v, h v = ∫⁻ σ, ENNReal.ofReal (deriv Λ σ) * h (Λ σ) := by
  obtain ⟨N, hN, hd⟩ := hΛ
  have hs : MeasurableSet Nᶜ := hN.measurableSet.compl
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun x hx => (hd x hx).hasDerivAt.hasDerivWithinAt) Λ.injective.injOn h
  rw [Set.image_compl_eq Λ.bijective,
    Measure.restrict_eq_self_of_ae_mem
      (measure_eq_zero_iff_ae_notMem.1 ((hN.image _).measure_zero volume)),
    Measure.restrict_eq_self_of_ae_mem
      (measure_eq_zero_iff_ae_notMem.1 (hN.measure_zero volume))] at h1
  rw [h1]
  refine lintegral_congr fun σ => ?_
  rw [abs_of_nonneg Λ.monotone.deriv_nonneg]

/-! ### The first coalescence -/

/-- The density at `σ` of "the pair `p` is the first to merge, at height `σ`", from the state
`(𝒜, T, t₀)`, for the time change `Λ`: `Λ'(σ)` times the density of the first clock in the time of
`Λ`, at `Λ σ`. See `varStepDens_eq` for it written out. -/
noncomputable def varStepDens (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) (σ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (deriv Λ σ) *
    firstRingDens 1 (fun q => Λ (pairStart T t₀ q)) (pairsOf 𝒜) p (Λ σ)

/-- **The density of a coalescence for a varying population size**:
`Λ'(σ) exp(-∑_q (Λ σ - Λ (start q))⁺)` after the start of `p`, the sum over the pairs of `𝒜`. -/
theorem varStepDens_eq (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) (σ : ℝ) :
    varStepDens Λ 𝒜 T t₀ p σ
      = if pairStart T t₀ p < σ then
          ENNReal.ofReal (deriv Λ σ *
            Real.exp (-∑ q ∈ pairsOf 𝒜, max (Λ σ - Λ (pairStart T t₀ q)) 0))
        else 0 := by
  unfold varStepDens firstRingDens
  simp only [Λ.lt_iff_lt, inv_one, one_mul, div_one]
  split_ifs
  · rw [ENNReal.ofReal_mul Λ.monotone.deriv_nonneg]
  · rw [mul_zero]

theorem measurable_varStepDens (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)) :
    Measurable fun y : Gen ι × ℝ × ℝ => varStepDens Λ 𝒜 y.1 y.2.1 p y.2.2 := by
  unfold varStepDens firstRingDens
  have hps : ∀ q, Measurable fun y : Gen ι × ℝ × ℝ => Λ (pairStart y.1 y.2.1 q) := fun q =>
    (measurable_orderIso Λ).comp
      ((measurable_pairStart q).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hσ : Measurable fun y : Gen ι × ℝ × ℝ => Λ y.2.2 :=
    (measurable_orderIso Λ).comp (measurable_snd.comp measurable_snd)
  refine (ENNReal.measurable_ofReal.comp
    ((measurable_deriv (Λ : ℝ → ℝ)).comp (measurable_snd.comp measurable_snd))).mul ?_
  refine Measurable.ite (measurableSet_lt (hps p) hσ) ?_ measurable_const
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp ?_))
  refine (Measurable.neg ?_).div_const 1
  exact Finset.measurable_sum _ fun q _ => (hσ.sub (hps q)).max measurable_const

/-- **The law of the first coalescence, for a varying population size.** On the event that the
pair `p` merges first, the height of the merge has density `varStepDens Λ 𝒜 T t₀ p`. -/
theorem lintegral_firstPair_var {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    {p : Sym2 (Finset ι)} (hp : IsPair 𝒜 p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ E, {E : Sym2 (Finset ι) → ℝ | (firstPair Λ 𝒜 T t₀ E).2 = p}.indicator
        (fun E => g (firstPair Λ 𝒜 T t₀ E).1) E ∂clocks (Sym2 (Finset ι))
      = ∫⁻ σ, g σ * varStepDens Λ 𝒜 T t₀ p σ := by
  have key := lintegral_clocks_first one_pos (fun q => Λ (pairStart T t₀ q)) (pairsOf 𝒜)
    (mem_pairsOf.2 hp) (g := fun v => g (Λ.symm v)) (hg.comp (measurable_orderIso Λ.symm))
  have hR : ∫⁻ σ, g σ * varStepDens Λ 𝒜 T t₀ p σ
      = ∫⁻ v, g (Λ.symm v) *
          firstRingDens 1 (fun q => Λ (pairStart T t₀ q)) (pairsOf 𝒜) p v := by
    rw [lintegral_comp_timeChange hΛ (fun v => g (Λ.symm v) *
      firstRingDens 1 (fun q => Λ (pairStart T t₀ q)) (pairsOf 𝒜) p v)]
    refine lintegral_congr fun σ => ?_
    simp only [varStepDens, OrderIso.symm_apply_apply]
    ring
  refine Eq.trans ?_ (key.trans hR.symm)
  have hring : ∀ (E : Sym2 (Finset ι) → ℝ) q,
      pairRing Λ T t₀ E q = Λ.symm (Λ (pairStart T t₀ q) + 1 * E q) := fun E q => by
    rw [one_mul]; rfl
  have hlt : ∀ (E : Sym2 (Finset ι) → ℝ) q q', pairRing Λ T t₀ E q < pairRing Λ T t₀ E q' ↔
      Λ (pairStart T t₀ q) + 1 * E q < Λ (pairStart T t₀ q') + 1 * E q' := fun E q q' => by
    simp only [one_mul]; exact ring_lt_ring_iff
  apply lintegral_congr_ae
  filter_upwards [ae_no_ties (Λ := Λ) T t₀] with E hE
  by_cases h : (firstPair Λ 𝒜 T t₀ E).2 = p
  · have hfirst := first_of_firstPair_snd hp hE h
    have hW : E ∈ {E : Sym2 (Finset ι) → ℝ | ∀ q ∈ pairsOf 𝒜, q ≠ p →
        Λ (pairStart T t₀ p) + 1 * E p < Λ (pairStart T t₀ q) + 1 * E q} := fun q hq hne =>
      (hlt E p q).1 (hfirst q (mem_pairsOf.1 hq) hne)
    rw [Set.indicator_of_mem (show E ∈ {E : Sym2 (Finset ι) → ℝ |
        (firstPair Λ 𝒜 T t₀ E).2 = p} from h), Set.indicator_of_mem hW,
      firstPair_eq_of_first hp hfirst]
    show g (pairRing Λ T t₀ E p) = _
    rw [hring]
  · have hW : E ∉ {E : Sym2 (Finset ι) → ℝ | ∀ q ∈ pairsOf 𝒜, q ≠ p →
        Λ (pairStart T t₀ p) + 1 * E p < Λ (pairStart T t₀ q) + 1 * E q} := fun hW =>
      h (by
        rw [firstPair_eq_of_first hp fun q hq hne =>
          (hlt E p q).2 (hW q (mem_pairsOf.2 hq) hne)])
    rw [Set.indicator_of_notMem (show E ∉ {E : Sym2 (Finset ι) → ℝ |
        (firstPair Λ 𝒜 T t₀ E).2 = p} from h), Set.indicator_of_notMem hW]

/-- `varStepDens Λ` is a step density of `Λ`. -/
theorem isStepDens_varStepDens {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ) :
    IsStepDens Λ (varStepDens Λ : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞) :=
  ⟨fun 𝒜 T t₀ _ hp _ hg => lintegral_firstPair_var hΛ 𝒜 T t₀ hp hg,
    fun 𝒜 p => measurable_varStepDens Λ 𝒜 p⟩

/-! ### The density of the coalescent -/

/-- **The density of the coalescent with dated tips, for a varying population size.** From any
state, the probability that the `k` coalescences have the history `L` and heights in `A` is the
integral over `A` of `histDensOf (varStepDens Λ) k 𝒜 T t₀ L`. -/
theorem history_times_law_var {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ)
    (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t₀ : ℝ) (L : List (Sym2 (Finset ι))) (hL : IsHistory 𝒜 L) (hlen : L.length = k)
    {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin k => clocks (Sym2 (Finset ι)))
        {E | history Λ k 𝒜 T t₀ E = L ∧ times Λ k 𝒜 T t₀ E ∈ A}
      = ∫⁻ x in A, histDensOf (varStepDens Λ) k 𝒜 T t₀ L x :=
  history_times_law_of (isStepDens_varStepDens hΛ) k 𝒜 T t₀ L hL hlen hA

/-- **The density of the coalescent on each ranked tree, for a varying population size.** The
probability that a draw from `treePrior` has the ranked tree `r` and heights in order of rank in
`A` is the integral over `A` of `rankDensOf (varStepDens Λ) s t₀ r`. -/
theorem treePrior_ranked_rankHeights_var [Nonempty ι] {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ)
    (s : ι → ℝ) (t₀ : ℝ) (r : RankedTree ι) (hr : r.tips = Finset.univ)
    {A : Set (Fin (Fintype.card ι - 1) → ℝ)} (hA : MeasurableSet A) :
    treePrior Λ s t₀
        {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r ∧
          rankHeights t.toGen (Fintype.card ι - 1) ∈ A}
      = ∫⁻ x in A, rankDensOf (varStepDens Λ) s t₀ r x :=
  treePrior_ranked_rankHeights_of (isStepDens_varStepDens hΛ) s t₀ r hr hA

/-- **The coalescent with a varying population size is a density on tree space.** When the time
change `Λ` is differentiable outside a countable set, the law of the time-tree is the reference
measure `refMeasure s` with the density `treeDensOf (varStepDens Λ) s t₀`. -/
theorem treePrior_eq_withDensity_var [Nonempty ι] {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ)
    (s : ι → ℝ) (t₀ : ℝ) :
    treePrior Λ s t₀ = (refMeasure s).withDensity (treeDensOf (varStepDens Λ) s t₀) :=
  treePrior_eq_withDensity_of (isStepDens_varStepDens hΛ) s t₀

/-! ### A constant population size -/

theorem apply_of_isConstRate {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ θ) (y : ℝ) :
    Λ y = Λ 0 + θ⁻¹ * y := by
  have h := hΛ 0 (θ⁻¹ * y)
  rw [zero_add, ← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul] at h
  rw [← apply_ring Λ 0 (θ⁻¹ * y), h]

theorem diffOffCountable_of_isConstRate {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ}
    (hΛ : IsConstRate Λ θ) : DiffOffCountable Λ := by
  refine ⟨∅, Set.countable_empty, fun σ _ => ?_⟩
  have e : (Λ : ℝ → ℝ) = fun y => Λ 0 + θ⁻¹ * y := funext (apply_of_isConstRate hθ hΛ)
  rw [e]
  fun_prop

/-- **For a constant population size the two densities agree**: `varStepDens Λ = stepDens θ`. -/
theorem varStepDens_of_isConstRate {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ θ) :
    (varStepDens Λ : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞)
      = stepDens θ := by
  have e : (Λ : ℝ → ℝ) = fun y => Λ 0 + θ⁻¹ * y := funext (apply_of_isConstRate hθ hΛ)
  have hd : ∀ σ, deriv Λ σ = θ⁻¹ := fun σ => by
    rw [e]
    exact (((hasDerivAt_id σ).const_mul θ⁻¹).const_add (Λ 0)).deriv.trans (mul_one _)
  funext 𝒜 T t₀ p σ
  rw [varStepDens_eq]
  unfold stepDens firstRingDens
  congr 1
  rw [hd]
  congr 2
  have hs : ∑ q ∈ pairsOf 𝒜, max (Λ σ - Λ (pairStart T t₀ q)) 0
      = θ⁻¹ * ∑ q ∈ pairsOf 𝒜, max (σ - pairStart T t₀ q) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e' : Λ 0 + θ⁻¹ * σ - (Λ 0 + θ⁻¹ * pairStart T t₀ q) = θ⁻¹ * (σ - pairStart T t₀ q) := by
      ring
    rw [apply_of_isConstRate hθ hΛ σ, apply_of_isConstRate hθ hΛ (pairStart T t₀ q), e',
      mul_max_of_nonneg _ _ (inv_nonneg.2 hθ.le), mul_zero]
  rw [hs, div_eq_inv_mul, neg_mul_eq_mul_neg, mul_comm θ⁻¹]

end PhyloLean
