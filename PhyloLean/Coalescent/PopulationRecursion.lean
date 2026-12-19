import PhyloLean.Coalescent.PopulationCompletion

/-!
# The probability of completion with dated tips, as a recursion over the number of lineages

For a coalescent whose intensity `I(t) = ∫₀ᵗ du / N(u)` is bounded, `I∞ < ∞` (for example an
exponential size `N₀ e^{-g u}` with a negative growth rate and no ancestral size; see
CODEPhylo/phylospec#205), the process may fail to coalesce, and the density an engine computes has
to be divided by the probability of completion `Z` (`coalescentCond`). By `popNorm_eq`
(`PopulationTimeChange.lean`), `Z` is the probability that the standard coalescent (pairs merging
at rate `1`), with the tips at the ages `τᵢ = I(sᵢ)`, has every coalescence before `c = I∞`. This
file gives that probability, for tips at any ages, as a recursion an engine can implement.

**The recursion** (`lineageRec c t k M`). The state is the current time `t`, the number `k` of
lineages present and the multiset `M` of the sampling times still to come. With `t'` the next
sampling time, `m'` the number of tips sampled at `t'` and `M'` the later ones,

  `Z(t, k, M) = ∫_t^{min(t', c)} C(k,2) e^{-C(k,2)(σ - t)} Z(σ, k - 1, M) dσ
                + [t' < c] e^{-C(k,2)(t' - t)} Z(t', k + m', M')`,

`Z(t, k, M) = Z(t', k + m', M')` when `k ≤ 1` (nothing can merge before `t'`), `Z(t, k, ∅) = 1`
when `k ≤ 1`, and with no tip to come the integral runs over `(t, c)`. The definition is by
well-founded recursion on (the number of tips to come, `k`); it is a function of integrals of
exponentials only. With no tip to come it is the law of a sum of independent exponential waiting
times, `P(t + E_k + ... + E_2 < c)` (`lineageRec_zero_eq_coalWaits`). The cost: there are at most
`n` sampling events, and between two of them the recursion is the pure-death chain of the number
of lineages, so an engine propagates the vector of `P(k lineages)` between consecutive sampling
times (one matrix exponential of the bidiagonal generator, or its closed form) and adds `m'`
lineages at each; that forward computation is `forwardZ`, proved equal in
`PopulationForward.lean` (`popNorm_eq_forwardZ`).

**The proof** is first-step analysis on the construction of the coalescent from exponential
clocks. A state `(𝒜, T, t₀)` is read as its number of present lineages (`presentCount`) and the
times at which its other lineages enter (`futureBirths`). By the Markov property at the first
coalescence (`lintegral_coal_succ`), memorylessness up to the next sampling time `t'`
(`lintegral_step_restart`), the law of the first pair to merge and its height
(`lintegral_firstPair`: density `e^{-C(k,2)(σ - t₀)}` for each pair of present lineages,
`stepDens_one_of_births`), and what a merge and a restart do to the counts
(`presentCount_mergeBlocks`, `futureBirths_mergeBlocks`, `presentCount_restart`,
`futureBirths_restart`), the probability that the remaining coalescences keep every height below
`c` satisfies the recursion (`compStatement`, by induction on the number of coalescences left and
the number of tips to come). The event is read on the matrix of coalescence heights as "every
entry off the diagonal is below `c`" (`offDiagBelow`), which is "every height in order of rank is
below `c`" on time-trees (`treePrior_heightsBelow`).

**The converse of `popNorm_eq_one_of_intensityLim`.** By induction on the recursion, it is at most
`1`, and before a finite horizon it is less than `1`: once no tip is to come, the probability that
the next coalescence is before `c` is at most `1 - e^{-C(k,2)(c - t)} < 1`; with tips to come,
either the next sampling time is past `c` and the same bound holds, or the process reaches it
with positive probability `e^{-C(k,2)(t' - t)}` and restarts from a state completing with
probability `< 1`. So with at least two tips `Z = 1` exactly when `I∞ = ∞` (`popNorm_eq_one_iff`):
the conditioning on completion matters exactly for the sizes whose intensity stays bounded.

| Object | Meaning |
|---|---|
| `nextTime M` | the next sampling time: the smallest element of `M` |
| `coalDensity k t σ` | `C(k, 2) e^{-C(k, 2)(σ - t)}`, the density of the first coalescence among `k` lineages |
| `lineageRec c t k M` | **the probability of completing before `c` from time `t`, with `k` lineages and the tips to come at `M`** |
| `offDiagBelow c` | the matrices whose entries off the diagonal (the coalescence heights) are below `c` |
| `BlocksBelow c 𝒜 T` | the heights already recorded within the blocks are below `c` |
| `presentCount 𝒜 T t₀`, `futureBirths 𝒜 T t₀` | the lineages present at `t₀`, and the times at which the others enter |
| `compProb c n x` | the probability that the `n` coalescences from the state `x` keep the heights below `c` |

| Theorem | Statement |
|---|---|
| `lineageRec_zero`, `lineageRec_of_le_one`, `lineageRec_of_two_le` | the equations of the recursion |
| `lineageRec_eq_one` | at most one lineage present or to come: `1` |
| `lineageRec_eq_zero` | from a time past the horizon, with two lineages present or to come: `0` |
| `lineageRec_zero_eq_coalWaits` | **no tip to come: `Z(t, k, ∅) = P(t + E_k + ... + E_2 < c)`** |
| `setLIntegral_coalDensity_Ioo` | the first coalescence falls in `(t, u)` with probability `1 - e^{-C(k,2)(u - t)}` |
| `lineageRec_le_one` | the recursion is at most `1` |
| `lineageRec_lt_one` | **before a finite horizon `c < ∞`, with two lineages present or to come: `< 1`** |
| `lintegral_step_stdRate` | the first coalescence of the standard coalescent, pair by pair, with its density |
| `run_apply_of_mem` | the run keeps the heights recorded within a block |
| `compStatement` | **first-step analysis: from any valid state, `P(heights below c) = [BlocksBelow] · lineageRec`** |
| `prior_offDiagBelow`, `treePrior_stdRate_heightsBelow` | **the standard coalescent with tips at any ages `τ` completes before `c` with probability `lineageRec c 0 k₀ M₀`** |
| `popNorm_eq_lineageRec` | **`Z = popNorm f s 0 = lineageRec I∞ 0 k₀ M₀` with the tips at `I(sᵢ)`** |
| `popNorm_lt_one` | with at least two tips and `I∞ < ∞`: `Z < 1` |
| `popNorm_eq_one_iff` | **with at least two tips: `Z = 1 ↔ I∞ = ∞`** |
| `popNorm_eq_one_of_card_le_one` | with one tip: `Z = 1` |
-/

open MeasureTheory ProbabilityTheory Finset Set Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

/-! ### The recursion over the number of lineages -/

/-- The next sampling time: the smallest of the sampling times still to come. -/
noncomputable def nextTime (M : Multiset ℝ) (hM : M ≠ 0) : ℝ :=
  M.toFinset.min' (Multiset.toFinset_nonempty.2 hM)

theorem nextTime_mem {M : Multiset ℝ} (hM : M ≠ 0) : nextTime M hM ∈ M :=
  Multiset.mem_toFinset.1 (Finset.min'_mem _ _)

theorem nextTime_le {M : Multiset ℝ} (hM : M ≠ 0) {x : ℝ} (hx : x ∈ M) : nextTime M hM ≤ x :=
  Finset.min'_le _ _ (Multiset.mem_toFinset.2 hx)

theorem card_filter_nextTime_lt {M : Multiset ℝ} (hM : M ≠ 0) :
    Multiset.card (M.filter (nextTime M hM < ·)) < Multiset.card M := by
  have h := Multiset.filter_add_not (nextTime M hM < ·) M
  have hpos : 0 < Multiset.card (M.filter fun x => ¬ nextTime M hM < x) :=
    Multiset.card_pos_iff_exists_mem.2 ⟨nextTime M hM,
      Multiset.mem_filter.2 ⟨nextTime_mem hM, lt_irrefl _⟩⟩
  have h2 := congrArg Multiset.card h
  rw [Multiset.card_add] at h2
  omega

/-- The density `C(k, 2) e^{-C(k, 2) (σ - t)}` of the first coalescence among `k` lineages present
from `t` on, at `σ`. -/
noncomputable def coalDensity (k : ℕ) (t σ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((k.choose 2 : ℝ) * Real.exp (-(k.choose 2 : ℝ) * (σ - t)))

/-- **The probability of completion by the horizon `c`, as a recursion over the number of
lineages.** At time `t` there are `k` lineages, and the tips still to come are sampled at the times
in `M` (all after `t`). With `t'` the next sampling time, `m'` the number of tips sampled at `t'`
and `M'` the later ones:

* no tip to come and at most one lineage: `1`;
* no tip to come and `k ≥ 2` lineages: the first coalescence, at `σ > t` with density
  `C(k, 2) e^{-C(k, 2) (σ - t)}`, is before `c` and the `k - 1` lineages then complete;
* at most one lineage: nothing can merge before `t'`, jump to `(t', k + m', M')`;
* otherwise: either the first coalescence is at `σ ∈ (t, t')`, before `c`, and the `k - 1`
  lineages complete with the same tips to come; or nothing merges by `t'` (probability
  `e^{-C(k, 2) (t' - t)}`), `t' < c`, and the process restarts from `(t', k + m', M')`. -/
noncomputable def lineageRec (c : ℝ≥0∞) (t : ℝ) (k : ℕ) (M : Multiset ℝ) : ℝ≥0∞ :=
  if hM : M = 0 then
    if k ≤ 1 then 1
    else ∫⁻ σ in Ioi t, coalDensity k t σ *
      (if ENNReal.ofReal σ < c then lineageRec c σ (k - 1) M else 0)
  else
    if k ≤ 1 then
      lineageRec c (nextTime M hM) (k + M.count (nextTime M hM)) (M.filter (nextTime M hM < ·))
    else
      (∫⁻ σ in Ioo t (nextTime M hM), coalDensity k t σ *
        (if ENNReal.ofReal σ < c then lineageRec c σ (k - 1) M else 0))
      + if ENNReal.ofReal (nextTime M hM) < c then
          ENNReal.ofReal (Real.exp (-(k.choose 2 : ℝ) * (nextTime M hM - t)))
            * lineageRec c (nextTime M hM) (k + M.count (nextTime M hM))
                (M.filter (nextTime M hM < ·))
        else 0
termination_by (Multiset.card M, k)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (card_filter_nextTime_lt hM)
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (card_filter_nextTime_lt hM)

theorem lineageRec_zero_of_le_one (c : ℝ≥0∞) (t : ℝ) {k : ℕ} (hk : k ≤ 1) :
    lineageRec c t k 0 = 1 := by
  rw [lineageRec, dif_pos rfl, if_pos hk]

theorem lineageRec_zero (c : ℝ≥0∞) (t : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    lineageRec c t k 0 = ∫⁻ σ in Ioi t, coalDensity k t σ *
      (if ENNReal.ofReal σ < c then lineageRec c σ (k - 1) 0 else 0) := by
  rw [lineageRec, dif_pos rfl, if_neg (by omega)]

theorem lineageRec_of_le_one (c : ℝ≥0∞) (t : ℝ) {k : ℕ} (hk : k ≤ 1) {M : Multiset ℝ}
    (hM : M ≠ 0) :
    lineageRec c t k M = lineageRec c (nextTime M hM) (k + M.count (nextTime M hM))
      (M.filter (nextTime M hM < ·)) := by
  rw [lineageRec, dif_neg hM, if_pos hk]

theorem lineageRec_of_two_le (c : ℝ≥0∞) (t : ℝ) {k : ℕ} (hk : 2 ≤ k) {M : Multiset ℝ}
    (hM : M ≠ 0) :
    lineageRec c t k M = (∫⁻ σ in Ioo t (nextTime M hM), coalDensity k t σ *
        (if ENNReal.ofReal σ < c then lineageRec c σ (k - 1) M else 0))
      + if ENNReal.ofReal (nextTime M hM) < c then
          ENNReal.ofReal (Real.exp (-(k.choose 2 : ℝ) * (nextTime M hM - t)))
            * lineageRec c (nextTime M hM) (k + M.count (nextTime M hM))
                (M.filter (nextTime M hM < ·))
        else 0 := by
  rw [lineageRec, dif_neg hM, if_neg (by omega)]

theorem count_nextTime_add_card_filter {M : Multiset ℝ} (hM : M ≠ 0) :
    M.count (nextTime M hM) + Multiset.card (M.filter (nextTime M hM < ·)) = Multiset.card M := by
  have h := Multiset.filter_add_not (nextTime M hM < ·) M
  have e : M.filter (fun x => ¬ nextTime M hM < x) = M.filter (nextTime M hM = ·) :=
    Multiset.filter_congr fun x hx => by
      have := nextTime_le hM hx
      constructor
      · intro h'; exact le_antisymm this (not_lt.1 h')
      · intro h'; rw [h']; exact lt_irrefl _
  rw [e] at h
  have h2 := congrArg Multiset.card h
  rw [Multiset.card_add, ← Multiset.count_eq_card_filter_eq] at h2
  omega

theorem filter_nextTime_mem {M : Multiset ℝ} (hM : M ≠ 0) {x : ℝ}
    (hx : x ∈ M.filter (nextTime M hM < ·)) : nextTime M hM < x :=
  (Multiset.mem_filter.1 hx).2

/-- With at most one lineage present or to come, the process has completed. -/
theorem lineageRec_eq_one (c : ℝ≥0∞) (t : ℝ) {k : ℕ} {M : Multiset ℝ}
    (h : k + Multiset.card M ≤ 1) : lineageRec c t k M = 1 := by
  by_cases hM : M = 0
  · subst hM
    exact lineageRec_zero_of_le_one c t (by simpa using h)
  · have hc := count_nextTime_add_card_filter hM
    have hpos : 0 < M.count (nextTime M hM) := Multiset.count_pos.2 (nextTime_mem hM)
    rw [lineageRec_of_le_one c t (by omega) hM]
    have hf : M.filter (nextTime M hM < ·) = 0 := Multiset.card_eq_zero.1 (by omega)
    rw [hf]
    exact lineageRec_zero_of_le_one c _ (by omega)

/-- **Past the horizon nothing completes**: from a time `t` with `c ≤ t`, with at least two
lineages present or to come, the probability of completing before `c` is `0`. -/
theorem lineageRec_eq_zero (c : ℝ≥0∞) : ∀ (m : ℕ) (t : ℝ) (k : ℕ) (M : Multiset ℝ),
    Multiset.card M = m → c ≤ ENNReal.ofReal t → (∀ x ∈ M, t ≤ x) →
    2 ≤ k + Multiset.card M → lineageRec c t k M = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t k M hm hc hM h2
    have hzero : ∀ (k' : ℕ) (M' : Multiset ℝ) (S : Set ℝ), MeasurableSet S → S ⊆ Ioi t →
        ∫⁻ σ in S, coalDensity k t σ *
          (if ENNReal.ofReal σ < c then lineageRec c σ k' M' else 0) = 0 := by
      intro k' M' S hSm hS
      rw [setLIntegral_congr_fun hSm (g := fun _ => 0) fun σ hσ => by
        rw [if_neg, mul_zero]
        exact not_lt.2 (hc.trans (ENNReal.ofReal_le_ofReal (le_of_lt (hS hσ))))]
      simp
    by_cases hM0 : M = 0
    · subst hM0
      rw [lineageRec_zero c t (by simpa using h2)]
      exact hzero _ _ _ measurableSet_Ioi subset_rfl
    have hnt : t ≤ nextTime M hM0 := hM _ (nextTime_mem hM0)
    have hcn : c ≤ ENNReal.ofReal (nextTime M hM0) := hc.trans (ENNReal.ofReal_le_ofReal hnt)
    have hcount := count_nextTime_add_card_filter hM0
    have hrec : lineageRec c (nextTime M hM0) (k + M.count (nextTime M hM0))
        (M.filter (nextTime M hM0 < ·)) = 0 :=
      ih _ (hm ▸ card_filter_nextTime_lt hM0) _ _ _ rfl hcn
        (fun x hx => (filter_nextTime_mem hM0 hx).le) (by omega)
    by_cases hk : k ≤ 1
    · rw [lineageRec_of_le_one c t hk hM0, hrec]
    · rw [lineageRec_of_two_le c t (by omega) hM0, hzero _ _ _ measurableSet_Ioo
        Ioo_subset_Ioi_self, if_neg (not_lt.2 hcn), add_zero]

/-! ### No tip to come: the sum of independent exponential waiting times -/

theorem measurable_coalWaits_sum_lt (c : ℝ≥0∞) (j : ℕ) :
    Measurable fun σ : ℝ => coalWaits j {e | ENNReal.ofReal (σ + ∑ i, e i) < c} := by
  have hs : MeasurableSet {p : ℝ × (Fin j → ℝ) | ENNReal.ofReal (p.1 + ∑ i, p.2 i) < c} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp
      (by fun_prop : Measurable fun p : ℝ × (Fin j → ℝ) => p.1 + ∑ i, p.2 i)) measurable_const
  exact measurable_measure_prodMk_left (ν := coalWaits j) hs

/-- The first waiting time apart from the others. -/
theorem coalWaits_succ_sum_lt (c : ℝ≥0∞) (j : ℕ) (t : ℝ) :
    coalWaits (j + 1) {e | ENNReal.ofReal (t + ∑ i, e i) < c}
      = ∫⁻ y, coalWaits j {e | ENNReal.ofReal ((t + y) + ∑ i, e i) < c}
          ∂expMeasure (coalRate (j + 1) 0) := by
  have mp := measurePreserving_piFinSuccAbove
    (fun i : Fin (j + 1) => expMeasure (coalRate (j + 1) i)) 0
  have e1 : (Measure.pi fun i : Fin j => expMeasure (coalRate (j + 1)
      ((0 : Fin (j + 1)).succAbove i))) = coalWaits j := by
    unfold coalWaits
    refine congrArg Measure.pi (funext fun i => ?_)
    rw [Fin.succAbove_zero, coalRate_succ_succ]
  rw [e1] at mp
  set S : Set (ℝ × (Fin j → ℝ)) := {p | ENNReal.ofReal ((t + p.1) + ∑ i, p.2 i) < c} with hS
  have hSm : MeasurableSet S :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp
      (by fun_prop : Measurable fun p : ℝ × (Fin j → ℝ) => (t + p.1) + ∑ i, p.2 i))
      measurable_const
  have hpre : {e : Fin (j + 1) → ℝ | ENNReal.ofReal (t + ∑ i, e i) < c}
      = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0 ⁻¹' S := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hS, Fin.sum_univ_succ, add_assoc]
    rfl
  rw [hpre]
  unfold coalWaits
  rw [mp.measure_preimage hSm.nullMeasurableSet, Measure.prod_apply hSm]
  rfl

theorem coalWaits_zero_sum_lt (c : ℝ≥0∞) (σ : ℝ) :
    coalWaits 0 {e | ENNReal.ofReal (σ + ∑ i, e i) < c}
      = if ENNReal.ofReal σ < c then 1 else 0 := by
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  split_ifs with h
  · rw [show {e : Fin 0 → ℝ | ENNReal.ofReal σ < c} = Set.univ from Set.eq_univ_of_forall
      fun _ => h, measure_univ]
  · rw [show {e : Fin 0 → ℝ | ENNReal.ofReal σ < c} = ∅ from Set.eq_empty_of_forall_notMem
      fun _ => h, measure_empty]

/-- The first waiting time, as the height `σ > t` of the first coalescence. -/
theorem coalWaits_succ_sum_lt' (c : ℝ≥0∞) (j : ℕ) (t : ℝ) :
    coalWaits (j + 1) {e | ENNReal.ofReal (t + ∑ i, e i) < c}
      = ∫⁻ σ in Ioi t, coalDensity (j + 2) t σ
          * coalWaits j {e | ENNReal.ofReal (σ + ∑ i, e i) < c} := by
  rw [coalWaits_succ_sum_lt]
  have hm := measurable_coalWaits_sum_lt c j
  show ∫⁻ y, _ ∂volume.withDensity (exponentialPDF (coalRate (j + 1) 0)) = _
  have hpdf : Measurable (exponentialPDF (coalRate (j + 1) 0)) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal _)
  rw [lintegral_withDensity_eq_lintegral_mul _ hpdf
    (g := fun y => coalWaits j {e | ENNReal.ofReal ((t + y) + ∑ i, e i) < c})
    (hm.comp (measurable_const_add t))]
  have htr : ∫⁻ y, exponentialPDF (coalRate (j + 1) 0) y
        * coalWaits j {e | ENNReal.ofReal ((t + y) + ∑ i, e i) < c}
      = ∫⁻ σ, exponentialPDF (coalRate (j + 1) 0) (σ - t)
        * coalWaits j {e | ENNReal.ofReal (σ + ∑ i, e i) < c} := by
    rw [← lintegral_add_right_eq_self (fun σ => exponentialPDF (coalRate (j + 1) 0) (σ - t)
      * coalWaits j {e | ENNReal.ofReal (σ + ∑ i, e i) < c}) t]
    refine lintegral_congr fun y => ?_
    simp only [add_sub_cancel_right, add_comm t y]
  simp only [Pi.mul_apply]
  rw [htr]
  have hsub : (fun σ => exponentialPDF (coalRate (j + 1) 0) (σ - t)
      * coalWaits j {e | ENNReal.ofReal (σ + ∑ i, e i) < c}).support ⊆ Ici t :=
    fun σ hσ => by
      by_contra h
      exact hσ (by
        simp only [Set.mem_Ici, not_le] at h
        simp only [exponentialPDF_of_neg (show σ - t < 0 by linarith), zero_mul])
  rw [← setLIntegral_eq_of_support_subset hsub, ← setLIntegral_congr Ioi_ae_eq_Ici]
  refine setLIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
  rw [exponentialPDF_of_nonneg (sub_nonneg.2 (le_of_lt hσ)), coalDensity, coalRate_succ_zero]
  simp only [neg_mul]

/-- **With no tip to come, the recursion is the law of the sum of the waiting times**: with
`k = j + 2` lineages from `t` on, `lineageRec c t k 0 = P(t + E_k + ... + E_2 < c)`, the `E_i`
independent exponential with the rates `C(i, 2)` (`coalWaits`, `PopulationCompletion.lean`). -/
theorem lineageRec_zero_eq_coalWaits (c : ℝ≥0∞) : ∀ (j : ℕ) (t : ℝ),
    lineageRec c t (j + 2) 0 = coalWaits (j + 1) {e | ENNReal.ofReal (t + ∑ i, e i) < c} := by
  intro j
  induction j with
  | zero =>
    intro t
    rw [lineageRec_zero c t (by omega), coalWaits_succ_sum_lt']
    refine setLIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
    rw [coalWaits_zero_sum_lt]
    split_ifs <;> simp [lineageRec_zero_of_le_one]
  | succ j ih =>
    intro t
    rw [lineageRec_zero c t (by omega), coalWaits_succ_sum_lt']
    refine setLIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
    rw [← ih σ]
    congr 1
    split_ifs with h
    · rfl
    · exact (lineageRec_eq_zero c _ σ _ _ rfl (not_lt.1 h) (by simp) (by simp)).symm

/-! ### At most one, and less than one before a finite horizon -/

/-- The first coalescence among `k` lineages falls in `(t, u)` with probability
`1 - e^{-C(k,2)(u - t)}`. -/
theorem setLIntegral_coalDensity_Ioo (k : ℕ) {t u : ℝ} (h : t ≤ u) :
    ∫⁻ σ in Ioo t u, coalDensity k t σ
      = ENNReal.ofReal (1 - Real.exp (-(k.choose 2 : ℝ) * (u - t))) := by
  set C : ℝ := (k.choose 2 : ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hcont : Continuous fun σ : ℝ => C * Real.exp (-C * (σ - t)) := by fun_prop
  unfold coalDensity
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hcont.integrableOn_Icc (a := t) (b := u)).mono_set Ioo_subset_Icc_self)
    (Filter.Eventually.of_forall fun σ => by positivity)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun σ => -Real.exp (-C * (σ - t)))
      (fun σ _ => ((((hasDerivAt_id σ).sub_const t).const_mul (-C)).exp.neg).congr_deriv
        (by simp only [id]; ring))
      (hcont.intervalIntegrable t u)]
  simp
  ring

/-- `(1 - e) + e = 1` in `ℝ≥0∞`, for `e ∈ [0, 1]`. -/
theorem ofReal_one_sub_add_ofReal {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    ENNReal.ofReal (1 - e) + ENNReal.ofReal e = 1 := by
  rw [← ENNReal.ofReal_add (by linarith) h0, sub_add_cancel, ENNReal.ofReal_one]

theorem exp_coal_le_one (k : ℕ) {t u : ℝ} (h : t ≤ u) :
    Real.exp (-(k.choose 2 : ℝ) * (u - t)) ≤ 1 :=
  Real.exp_le_one_iff.2 (by
    have hC : (0 : ℝ) ≤ (k.choose 2 : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hC (sub_nonneg.2 h)])

/-- The part of the recursion in which the first coalescence falls in `(t, u)`, with what follows
at most `1`, is at most `1 - e^{-C(k,2)(u - t)}`. -/
theorem setLIntegral_coalDensity_mul_le (k : ℕ) {t u : ℝ} (h : t ≤ u) {g : ℝ → ℝ≥0∞}
    (hg : ∀ σ ∈ Ioo t u, g σ ≤ 1) :
    ∫⁻ σ in Ioo t u, coalDensity k t σ * g σ
      ≤ ENNReal.ofReal (1 - Real.exp (-(k.choose 2 : ℝ) * (u - t))) :=
  (setLIntegral_mono' measurableSet_Ioo fun σ hσ =>
    mul_le_of_le_one_right' (hg σ hσ)).trans_eq (setLIntegral_coalDensity_Ioo k h)

theorem ite_le_one {p : Prop} [Decidable p] {x : ℝ≥0∞} (hx : p → x ≤ 1) :
    (if p then x else 0) ≤ 1 := by
  split_ifs with h
  exacts [hx h, zero_le_one]

/-- **The recursion is a probability**: `lineageRec c t k M ≤ 1` when the tips to come are not
before `t`. -/
theorem lineageRec_le_one (c : ℝ≥0∞) : ∀ (m : ℕ) (t : ℝ) (k : ℕ) (M : Multiset ℝ),
    Multiset.card M = m → (∀ x ∈ M, t ≤ x) → lineageRec c t k M ≤ 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t k
    induction k using Nat.strong_induction_on generalizing t with
    | _ k ihk =>
      intro M hm hM
      by_cases hM0 : M = 0
      · subst hM0
        by_cases hk : k ≤ 1
        · rw [lineageRec_zero_of_le_one c t hk]
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          rw [lineageRec_zero_eq_coalWaits]
          exact prob_le_one
      have hnt : t ≤ nextTime M hM0 := hM _ (nextTime_mem hM0)
      have hnext : lineageRec c (nextTime M hM0) (k + M.count (nextTime M hM0))
          (M.filter (nextTime M hM0 < ·)) ≤ 1 :=
        ih _ (hm ▸ card_filter_nextTime_lt hM0) _ _ _ rfl
          (fun x hx => (filter_nextTime_mem hM0 hx).le)
      by_cases hk : k ≤ 1
      · rw [lineageRec_of_le_one c t hk hM0]
        exact hnext
      rw [lineageRec_of_two_le c t (by omega) hM0]
      have hint := setLIntegral_coalDensity_mul_le k hnt (g := fun σ =>
        if ENNReal.ofReal σ < c then lineageRec c σ (k - 1) M else 0) fun σ hσ =>
          ite_le_one fun _ => ihk (k - 1) (by omega) σ M hm
            fun x hx => (hσ.2.trans_le (nextTime_le hM0 hx)).le
      have he0 := (Real.exp_pos (-(k.choose 2 : ℝ) * (nextTime M hM0 - t))).le
      have he1 := exp_coal_le_one k hnt
      split_ifs
      · calc _ ≤ ENNReal.ofReal (1 - Real.exp (-(k.choose 2 : ℝ) * (nextTime M hM0 - t)))
              + ENNReal.ofReal (Real.exp (-(k.choose 2 : ℝ) * (nextTime M hM0 - t))) * 1 :=
              add_le_add hint (by gcongr)
          _ = 1 := by rw [mul_one, ofReal_one_sub_add_ofReal he0 he1]
      · rw [add_zero]
        exact hint.trans (ENNReal.ofReal_le_one.2 (by linarith))

/-- **Before a finite horizon, completion has probability less than `1`**: with `c < ∞` and at
least two lineages present or to come, `lineageRec c t k M < 1`. The last coalescence has an
exponential waiting time, which exceeds any finite horizon with positive probability. -/
theorem lineageRec_lt_one {c : ℝ≥0∞} (hc : c ≠ ∞) : ∀ (m : ℕ) (t : ℝ) (k : ℕ) (M : Multiset ℝ),
    Multiset.card M = m → (∀ x ∈ M, t ≤ x) → 2 ≤ k + Multiset.card M →
    lineageRec c t k M < 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t k M hm hM h2
    by_cases hM0 : M = 0
    · subst hM0
      have hk : 2 ≤ k := by simpa using h2
      rw [lineageRec_zero c t hk]
      set b := max t c.toReal
      have hpt : ∀ σ ∈ Ioi t, coalDensity k t σ *
          (if ENNReal.ofReal σ < c then lineageRec c σ (k - 1) 0 else 0)
            ≤ (Ioc t b).indicator (coalDensity k t) σ := by
        intro σ hσ
        by_cases hσb : σ ≤ b
        · rw [Set.indicator_of_mem (show σ ∈ Ioc t b from ⟨hσ, hσb⟩)]
          exact mul_le_of_le_one_right' (ite_le_one fun _ =>
            lineageRec_le_one c 0 σ _ 0 rfl (by simp))
        · have : ¬ ENNReal.ofReal σ < c := by
            rw [not_lt, ← ENNReal.ofReal_toReal hc]
            exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (not_le.1 hσb).le)
          rw [if_neg this, mul_zero]
          exact zero_le
      calc _ ≤ ∫⁻ σ in Ioi t, (Ioc t b).indicator (coalDensity k t) σ :=
            setLIntegral_mono' measurableSet_Ioi hpt
        _ = ∫⁻ σ in Ioc t b, coalDensity k t σ := by
            rw [setLIntegral_indicator measurableSet_Ioc,
              Set.inter_eq_left.2 Set.Ioc_subset_Ioi_self]
        _ = ∫⁻ σ in Ioo t b, coalDensity k t σ := setLIntegral_congr Ioo_ae_eq_Ioc.symm
        _ = _ := setLIntegral_coalDensity_Ioo k (le_max_left _ _)
        _ < 1 := ENNReal.ofReal_lt_one.2 (by linarith [Real.exp_pos (-(k.choose 2 : ℝ) * (b - t))])
    have hnt : t ≤ nextTime M hM0 := hM _ (nextTime_mem hM0)
    have hcount := count_nextTime_add_card_filter hM0
    have hnext : lineageRec c (nextTime M hM0) (k + M.count (nextTime M hM0))
        (M.filter (nextTime M hM0 < ·)) < 1 :=
      ih _ (hm ▸ card_filter_nextTime_lt hM0) _ _ _ rfl
        (fun x hx => (filter_nextTime_mem hM0 hx).le) (by omega)
    by_cases hk : k ≤ 1
    · rw [lineageRec_of_le_one c t hk hM0]
      exact hnext
    rw [lineageRec_of_two_le c t (by omega) hM0]
    have hint := setLIntegral_coalDensity_mul_le k hnt (g := fun σ =>
      if ENNReal.ofReal σ < c then lineageRec c σ (k - 1) M else 0) fun σ hσ =>
        ite_le_one fun _ => lineageRec_le_one c _ σ (k - 1) M rfl
          fun x hx => (hσ.2.trans_le (nextTime_le hM0 hx)).le
    have he0 := Real.exp_pos (-(k.choose 2 : ℝ) * (nextTime M hM0 - t))
    have he1 := exp_coal_le_one k hnt
    split_ifs
    · calc _ ≤ ENNReal.ofReal (1 - Real.exp (-(k.choose 2 : ℝ) * (nextTime M hM0 - t)))
            + ENNReal.ofReal (Real.exp (-(k.choose 2 : ℝ) * (nextTime M hM0 - t)))
              * lineageRec c (nextTime M hM0) (k + M.count (nextTime M hM0))
                (M.filter (nextTime M hM0 < ·)) := add_le_add_left hint _
        _ < ENNReal.ofReal (1 - Real.exp (-(k.choose 2 : ℝ) * (nextTime M hM0 - t)))
            + ENNReal.ofReal (Real.exp (-(k.choose 2 : ℝ) * (nextTime M hM0 - t))) * 1 :=
            ENNReal.add_lt_add_left ENNReal.ofReal_ne_top
              (ENNReal.mul_right_strictMono (ENNReal.ofReal_pos.2 he0).ne' ENNReal.ofReal_ne_top hnext)
        _ = 1 := by rw [mul_one, ofReal_one_sub_add_ofReal he0.le he1]
    · rw [add_zero]
      exact hint.trans_lt (ENNReal.ofReal_lt_one.2 (by linarith))

/-! ### The states of the coalescent, read as numbers of lineages -/

section States

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The genealogies whose coalescence heights (the entries off the diagonal) are all below
`c ∈ [0, ∞]`. -/
def offDiagBelow (c : ℝ≥0∞) : Set (Gen ι) :=
  {G | ∀ a b, a ≠ b → ENNReal.ofReal (G a b) < c}

theorem measurableSet_offDiagBelow (c : ℝ≥0∞) : MeasurableSet (offDiagBelow (ι := ι) c) := by
  simp only [offDiagBelow, Set.setOf_forall]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
    measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_entry a b)) measurable_const

/-- Every coalescence height already recorded within a block is below `c`. -/
def BlocksBelow (c : ℝ≥0∞) (𝒜 : Finset (Finset ι)) (T : Gen ι) : Prop :=
  ∀ W ∈ 𝒜, ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ENNReal.ofReal (T a b) < c

/-- The number of lineages of the state `(𝒜, T, t₀)` present at its time `t₀`. -/
noncomputable def presentCount (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) : ℕ :=
  (𝒜.filter fun W => birth T W t₀ ≤ t₀).card

/-- The times at which the lineages of the state `(𝒜, T, t₀)` not yet present enter. -/
noncomputable def futureBirths (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) : Multiset ℝ :=
  (𝒜.filter fun W => t₀ < birth T W t₀).val.map fun W => birth T W t₀

theorem presentCount_add_card_futureBirths (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) :
    presentCount 𝒜 T t₀ + Multiset.card (futureBirths 𝒜 T t₀) = 𝒜.card := by
  unfold presentCount futureBirths
  rw [Multiset.card_map, ← Finset.card_def]
  have e : (𝒜.filter fun W => t₀ < birth T W t₀) = 𝒜.filter fun W => ¬ birth T W t₀ ≤ t₀ :=
    Finset.filter_congr fun W _ => not_le.symm
  rw [e, Finset.card_filter_add_card_filter_not]

theorem eq_of_mem_of_mem {𝒜 : Finset (Finset ι)} (hV : Valid 𝒜) {Z Z' : Finset ι} (hZ : Z ∈ 𝒜)
    (hZ' : Z' ∈ 𝒜) {a : ι} (ha : a ∈ Z) (ha' : a ∈ Z') : Z = Z' := by
  by_contra h
  exact Finset.disjoint_left.1 (hV.disjoint Z hZ Z' hZ' h) ha ha'

/-- Merging two blocks does not change the entries within a block. -/
theorem mergeGen_apply_of_mem {𝒜 : Finset (Finset ι)} (hV : Valid 𝒜) {X Y W : Finset ι}
    (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (hXY : X ≠ Y) (hW : W ∈ 𝒜) {a b : ι} (ha : a ∈ W) (hb : b ∈ W)
    (T : Gen ι) (σ : ℝ) : mergeGen T σ X Y a b = T a b := by
  unfold mergeGen
  rw [if_neg]
  rintro (⟨haX, hbY⟩ | ⟨haY, hbX⟩)
  · have h1 := eq_of_mem_of_mem hV hW hX ha haX
    have h2 := eq_of_mem_of_mem hV hW hY hb hbY
    exact hXY (h1.symm.trans h2)
  · have h1 := eq_of_mem_of_mem hV hW hY ha haY
    have h2 := eq_of_mem_of_mem hV hW hX hb hbX
    exact hXY (h2.symm.trans h1)

/-- Every block is contained in a block after a merge. -/
theorem exists_mergeBlocks_superset {𝒜 : Finset (Finset ι)} {X Y W : Finset ι} (hW : W ∈ 𝒜) :
    ∃ W' ∈ mergeBlocks 𝒜 X Y, W ⊆ W' := by
  by_cases h1 : W = X
  · exact ⟨X ∪ Y, mem_mergeBlocks.2 (Or.inl rfl), h1 ▸ Finset.subset_union_left⟩
  by_cases h2 : W = Y
  · exact ⟨X ∪ Y, mem_mergeBlocks.2 (Or.inl rfl), h2 ▸ Finset.subset_union_right⟩
  · exact ⟨W, mem_mergeBlocks.2 (Or.inr ⟨hW, h1, h2⟩), subset_rfl⟩

/-- **The run keeps the entries within a block**: the coalescence heights already recorded. -/
theorem run_apply_of_mem (Λ : ℝ ≃o ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Fin k → Sym2 (Finset ι) → ℝ), Valid 𝒜 → ∀ W ∈ 𝒜, ∀ a ∈ W, ∀ b ∈ W,
    run Λ k 𝒜 T t₀ E a b = T a b
  | 0, _, _, _, _ => fun _ _ _ _ _ _ _ => rfl
  | k + 1, 𝒜, T, t₀, E => fun hV W hW a ha b hb => by
    simp only [run]
    by_cases hp : ∃ p, IsPair 𝒜 p
    · obtain ⟨X, Y, hX, hY, hXY, -, hstep⟩ := step_eq Λ 𝒜 T t₀ hp (E 0)
      rw [hstep]
      obtain ⟨W', hW', hWW'⟩ := exists_mergeBlocks_superset (X := X) (Y := Y) hW
      rw [run_apply_of_mem Λ k _ _ _ _ (hV.mergeBlocks hX hY hXY) W' hW' a (hWW' ha) b (hWW' hb)]
      exact mergeGen_apply_of_mem hV hX hY hXY hW ha hb T _
    · have hstep : step Λ 𝒜 T t₀ (E 0) = (𝒜, T, t₀) := by
        unfold step
        rw [if_neg fun h => hp ⟨_, h⟩]
      rw [hstep]
      exact run_apply_of_mem Λ k _ _ _ _ hV W hW a ha b hb

/-- The probability of the set `S` after `n` coalescences is measurable in the state. -/
theorem measurable_coal_apply (Λ : ℝ ≃o ℝ) (n : ℕ) {S : Set (Gen ι)} (hS : MeasurableSet S) :
    Measurable fun x : Finset (Finset ι) × Gen ι × ℝ => coal Λ n x.1 x.2.1 x.2.2 S := by
  refine measurable_comp_discrete (g := fun 𝒜 (x : Finset (Finset ι) × Gen ι × ℝ) =>
    coal Λ n 𝒜 x.2.1 x.2.2 S) (fun 𝒜 => ?_) measurable_fst
  have hrun : Measurable fun y : (Finset (Finset ι) × Gen ι × ℝ) ×
      (Fin n → Sym2 (Finset ι) → ℝ) => run Λ n 𝒜 y.1.2.1 y.1.2.2 y.2 :=
    (measurable_run Λ n 𝒜).comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  have h := measurable_measure_prodMk_left (ν := Measure.pi fun _ : Fin n =>
    clocks (Sym2 (Finset ι))) (hrun hS)
  convert h using 1
  funext x
  simp only [coal]
  rw [Measure.map_apply (measurable_run_clocks _ _ _ _ _) hS]
  rfl

/-- The Markov property at the first coalescence, for the probability of a set. -/
theorem coal_succ_apply (Λ : ℝ ≃o ℝ) (n : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    {S : Set (Gen ι)} (hS : MeasurableSet S) :
    coal Λ (n + 1) 𝒜 T t₀ S = ∫⁻ E, coal Λ n (step Λ 𝒜 T t₀ E).1 (step Λ 𝒜 T t₀ E).2.1
      (step Λ 𝒜 T t₀ E).2.2 S ∂clocks (Sym2 (Finset ι)) := by
  have h := lintegral_coal_succ Λ n 𝒜 T t₀ (measurable_one.indicator hS)
  simp only [lintegral_indicator_one hS] at h
  exact h

/-- **The first coalescence, pair by pair**: for the standard coalescent, the expectation of a
function of the state after one coalescence is the sum over the pairs `p` of the integral over the
height `σ` of the merge of `p` against its density `stepDens 1`. -/
theorem lintegral_step_stdRate (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (hpair : ∃ p, IsPair 𝒜 p) {G : Finset (Finset ι) × Gen ι × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ E, G (step stdRate 𝒜 T t₀ E) ∂clocks (Sym2 (Finset ι))
      = ∑ p ∈ pairsOf 𝒜, ∫⁻ σ, G (mergeState 𝒜 T σ p) * stepDens 1 𝒜 T t₀ p σ := by
  have hm : ∀ p, Measurable fun σ : ℝ => G (mergeState 𝒜 T σ p) := fun p =>
    hG.comp ((measurable_mergeState 𝒜 p).comp (measurable_const.prodMk measurable_id))
  have hfp := measurable_firstPair_clocks stdRate 𝒜 T t₀
  have hsum : ∀ E, G (step stdRate 𝒜 T t₀ E) = ∑ p ∈ pairsOf 𝒜,
      {E : Sym2 (Finset ι) → ℝ | (firstPair stdRate 𝒜 T t₀ E).2 = p}.indicator
        (fun E => G (mergeState 𝒜 T (firstPair stdRate 𝒜 T t₀ E).1 p)) E := by
    intro E
    have hspec := firstAlarm_spec (IsPair 𝒜) (pairRing stdRate T t₀ E) Finset.univ.toList
      s(∅, ∅) (not_isPair_diag 𝒜 ∅)
    have hok : IsPair 𝒜 (firstPair stdRate 𝒜 T t₀ E).2 := by
      obtain ⟨p, hp⟩ := hpair
      exact hspec.1.2 ⟨p, by simp, hp⟩
    rw [Finset.sum_eq_single (firstPair stdRate 𝒜 T t₀ E).2]
    · rw [Set.indicator_of_mem (a := E) (s := {E' : Sym2 (Finset ι) → ℝ |
        (firstPair stdRate 𝒜 T t₀ E').2 = (firstPair stdRate 𝒜 T t₀ E).2}) rfl,
        step_eq_of_firstPair_snd rfl hok]
    · intro q _ hq
      exact Set.indicator_of_notMem (fun h => hq (Eq.symm h)) _
    · intro h; exact absurd (mem_pairsOf.2 hok) h
  rw [lintegral_congr hsum, lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    exact lintegral_firstPair one_pos (isConstRate_constRate 1 one_pos) 𝒜 T t₀ (mem_pairsOf.1 hp)
      (hm p)
  · intro p _
    exact ((hm p).comp hfp.fst).indicator (hfp.snd (measurableSet_singleton p))

theorem self_le_pairStart (T : Gen ι) (t₀ : ℝ) (q : Sym2 (Finset ι)) : t₀ ≤ pairStart T t₀ q := by
  induction q using Sym2.ind with
  | _ X Y => rw [pairStart_mk]; exact le_max_of_le_left (le_birth T X t₀)

theorem stepDens_eq_zero_of_le (θ : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) {t₀ σ : ℝ}
    (hσ : σ ≤ t₀) (p : Sym2 (Finset ι)) : stepDens θ 𝒜 T t₀ p σ = 0 := by
  unfold stepDens firstRingDens
  rw [if_neg (not_lt.2 (hσ.trans (self_le_pairStart T t₀ p)))]

theorem pairsOf_mono {𝒜 𝒜' : Finset (Finset ι)} (h : 𝒜' ⊆ 𝒜) : pairsOf 𝒜' ⊆ pairsOf 𝒜 :=
  fun _ hp => mem_pairsOf.2 ⟨(mem_pairsOf.1 hp).1, fun X hX => h ((mem_pairsOf.1 hp).2 X hX)⟩

/-- When every block is present at `t₀` or enters at `x` or later, a pair of present blocks starts
at `t₀` and any other pair at `x` or later. -/
theorem pairStart_of_births {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ x : ℝ}
    (hb : ∀ W ∈ 𝒜, birth T W t₀ ≤ t₀ ∨ x ≤ birth T W t₀) {q : Sym2 (Finset ι)}
    (hq : q ∈ pairsOf 𝒜) :
    (q ∈ pairsOf (𝒜.filter fun W => birth T W t₀ ≤ t₀) → pairStart T t₀ q = t₀) ∧
      (q ∉ pairsOf (𝒜.filter fun W => birth T W t₀ ≤ t₀) → x ≤ pairStart T t₀ q) := by
  induction q using Sym2.ind with
  | _ X Y =>
    obtain ⟨hXY, hX, hY⟩ := isPair_mk_iff.1 (mem_pairsOf.1 hq)
    rw [mem_pairsOf, isPair_mk_iff, pairStart_mk]
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨_, ⟨_, h1⟩, ⟨_, h2⟩⟩ => ?_, fun h => ?_⟩
    · rw [le_antisymm h1 (le_birth T X t₀), le_antisymm h2 (le_birth T Y t₀), max_self]
    · by_cases h1 : birth T X t₀ ≤ t₀
      · by_cases h2 : birth T Y t₀ ≤ t₀
        · exact absurd ⟨hXY, ⟨hX, h1⟩, ⟨hY, h2⟩⟩ h
        · exact le_max_of_le_right ((hb Y hY).resolve_left h2)
      · exact le_max_of_le_left ((hb X hX).resolve_left h1)

/-- **The hazard of a coalescence with `k` lineages present**: `∑_q (x - start q)⁺ =
C(k, 2) (x - t₀)` when no other lineage enters before `x`. -/
theorem sum_max_pairStart {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ x : ℝ} (hx : t₀ ≤ x)
    (hb : ∀ W ∈ 𝒜, birth T W t₀ ≤ t₀ ∨ x ≤ birth T W t₀) :
    ∑ q ∈ pairsOf 𝒜, max (x - pairStart T t₀ q) 0
      = ((presentCount 𝒜 T t₀).choose 2 : ℝ) * (x - t₀) := by
  set P := 𝒜.filter fun W => birth T W t₀ ≤ t₀
  have e : ∀ q ∈ pairsOf 𝒜, max (x - pairStart T t₀ q) 0 = if q ∈ pairsOf P then x - t₀ else 0 :=
    fun q hq => by
      obtain ⟨h1, h2⟩ := pairStart_of_births hb hq
      split_ifs with h
      · rw [h1 h]; exact max_eq_left (by linarith)
      · exact max_eq_right (by linarith [h2 h])
  rw [Finset.sum_congr rfl e, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 (pairsOf_mono (Finset.filter_subset _ _)), Finset.sum_const,
    card_pairsOf, nsmul_eq_mul]
  rfl

/-- **The density of a coalescence with `k` lineages present**: when no other lineage enters by
`σ > t₀`, the pair `p` merges first at `σ` with density `e^{-C(k, 2) (σ - t₀)}` if both its blocks
are present, and `0` otherwise. -/
theorem stepDens_one_of_births {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ σ : ℝ} (hσ : t₀ < σ)
    (hb : ∀ W ∈ 𝒜, birth T W t₀ ≤ t₀ ∨ σ ≤ birth T W t₀) {p : Sym2 (Finset ι)}
    (hp : p ∈ pairsOf 𝒜) :
    stepDens 1 𝒜 T t₀ p σ = if p ∈ pairsOf (𝒜.filter fun W => birth T W t₀ ≤ t₀) then
      ENNReal.ofReal (Real.exp (-((presentCount 𝒜 T t₀).choose 2 : ℝ) * (σ - t₀))) else 0 := by
  obtain ⟨h1, h2⟩ := pairStart_of_births hb hp
  unfold stepDens firstRingDens
  rw [sum_max_pairStart hσ.le hb]
  split_ifs with ha hP hP
  · congr 1
    simp [neg_mul]
  · exact absurd (h2 hP) (not_le.2 ha)
  · exact absurd (by rw [h1 hP]; exact hσ) ha
  · rfl

/-! ### After a merge, and after a restart -/

variable {𝒜 : Finset (Finset ι)} {T : Gen ι} {X Y : Finset ι}

theorem union_notMem_blocks (hV : Valid 𝒜) (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (hXY : X ≠ Y) : X ∪ Y ∉ 𝒜 := by
  intro h
  obtain ⟨x, hx⟩ := hV.nonempty X hX
  obtain ⟨y, hy⟩ := hV.nonempty Y hY
  have e1 := eq_of_mem_of_mem hV h hX (Finset.mem_union_left _ hx) hx
  have e2 := eq_of_mem_of_mem hV h hY (Finset.mem_union_right _ hy) hy
  exact hXY (e1.symm.trans e2)

theorem card_mergeBlocks_of_notMem {S : Finset (Finset ι)} (hX : X ∈ S) (hY : Y ∈ S)
    (hXY : X ≠ Y) (hU : X ∪ Y ∉ S) : (mergeBlocks S X Y).card + 1 = S.card := by
  have hnot : X ∪ Y ∉ (S.erase X).erase Y := fun h =>
    hU (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  unfold mergeBlocks
  rw [Finset.card_insert_of_notMem hnot,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hXY, hY⟩), Finset.card_erase_of_mem hX]
  have : 2 ≤ S.card := Finset.one_lt_card.2 ⟨X, hX, Y, hY, hXY⟩
  omega

section Merge

variable {t₀ σ : ℝ} (hV : Valid 𝒜) (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (hXY : X ≠ Y)
  (hbX : birth T X t₀ ≤ t₀) (hbY : birth T Y t₀ ≤ t₀) (hσ : t₀ < σ)

include hV hX hY hXY hbX hbY hσ in
theorem birth_mergeGen_union : birth (mergeGen T σ X Y) (X ∪ Y) σ = σ := by
  refine le_antisymm ?_ (le_birth _ _ _)
  rw [birth_le_iff]
  refine ⟨le_rfl, fun i hi j hj => ?_⟩
  unfold mergeGen
  split_ifs with h
  · exact le_rfl
  · rcases Finset.mem_union.1 hi with hiX | hiY
    · rcases Finset.mem_union.1 hj with hjX | hjY
      · exact (le_birth_of_mem T t₀ hiX hjX).trans (hbX.trans hσ.le)
      · exact absurd (Or.inl ⟨hiX, hjY⟩) h
    · rcases Finset.mem_union.1 hj with hjX | hjY
      · exact absurd (Or.inr ⟨hiY, hjX⟩) h
      · exact (le_birth_of_mem T t₀ hiY hjY).trans (hbY.trans hσ.le)

include hV hX hY hXY hσ in
theorem birth_mergeGen_of_mem {Z : Finset ι} (hZ : Z ∈ 𝒜) :
    birth (mergeGen T σ X Y) Z σ = max (birth T Z t₀) σ := by
  rw [birth_congr σ fun i hi j hj => mergeGen_apply_of_mem hV hX hY hXY hZ hi hj T σ,
    ← max_eq_right hσ.le, birth_max, max_eq_right hσ.le]

include hV hX hY hXY in
theorem blocksBelow_mergeBlocks (c : ℝ≥0∞) :
    BlocksBelow c (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y)
      ↔ BlocksBelow c 𝒜 T ∧ ENNReal.ofReal σ < c := by
  constructor
  · intro h
    refine ⟨fun W hW a ha b hb hab => ?_, ?_⟩
    · obtain ⟨W', hW', hWW'⟩ := exists_mergeBlocks_superset (X := X) (Y := Y) hW
      have := h W' hW' a (hWW' ha) b (hWW' hb) hab
      rwa [mergeGen_apply_of_mem hV hX hY hXY hW ha hb] at this
    · obtain ⟨x, hx⟩ := hV.nonempty X hX
      obtain ⟨y, hy⟩ := hV.nonempty Y hY
      have hxy : x ≠ y := fun e => hXY (eq_of_mem_of_mem hV hX hY hx (e ▸ hy))
      have := h (X ∪ Y) (mem_mergeBlocks.2 (Or.inl rfl)) x (Finset.mem_union_left _ hx) y
        (Finset.mem_union_right _ hy) hxy
      unfold mergeGen at this
      rwa [if_pos (Or.inl ⟨hx, hy⟩)] at this
  · rintro ⟨h, hσc⟩ Z hZ a ha b hb hab
    rcases mem_mergeBlocks.1 hZ with rfl | ⟨hZ𝒜, -, -⟩
    · unfold mergeGen
      split_ifs with hc
      · exact hσc
      · rcases Finset.mem_union.1 ha with haX | haY
        · rcases Finset.mem_union.1 hb with hbX | hbY
          · exact h X hX a haX b hbX hab
          · exact absurd (Or.inl ⟨haX, hbY⟩) hc
        · rcases Finset.mem_union.1 hb with hbX | hbY
          · exact absurd (Or.inr ⟨haY, hbX⟩) hc
          · exact h Y hY a haY b hbY hab
    · rw [mergeGen_apply_of_mem hV hX hY hXY hZ𝒜 ha hb]
      exact h Z hZ𝒜 a ha b hb hab

include hV hX hY hXY hbX hbY hσ in
theorem presentCount_mergeBlocks (hb : ∀ W ∈ 𝒜, birth T W t₀ ≤ t₀ ∨ σ < birth T W t₀) :
    presentCount (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ + 1 = presentCount 𝒜 T t₀ := by
  have e : (mergeBlocks 𝒜 X Y).filter (fun W => birth (mergeGen T σ X Y) W σ ≤ σ)
      = mergeBlocks (𝒜.filter fun W => birth T W t₀ ≤ t₀) X Y := by
    ext Z
    simp only [Finset.mem_filter, mem_mergeBlocks]
    constructor
    · rintro ⟨rfl | ⟨hZ, hZX, hZY⟩, h⟩
      · exact Or.inl rfl
      · rw [birth_mergeGen_of_mem hV hX hY hXY hσ hZ, max_le_iff] at h
        exact Or.inr ⟨⟨hZ, ((hb Z hZ).resolve_right (not_lt.2 h.1))⟩, hZX, hZY⟩
    · rintro (rfl | ⟨⟨hZ, h⟩, hZX, hZY⟩)
      · exact ⟨Or.inl rfl, (birth_mergeGen_union hV hX hY hXY hbX hbY hσ).le⟩
      · refine ⟨Or.inr ⟨hZ, hZX, hZY⟩, ?_⟩
        rw [birth_mergeGen_of_mem hV hX hY hXY hσ hZ]
        exact max_le (h.trans hσ.le) le_rfl
  unfold presentCount
  rw [e]
  exact card_mergeBlocks_of_notMem (Finset.mem_filter.2 ⟨hX, hbX⟩)
    (Finset.mem_filter.2 ⟨hY, hbY⟩) hXY
    (fun h => union_notMem_blocks hV hX hY hXY (Finset.mem_of_mem_filter _ h))

include hV hX hY hXY hbX hbY hσ in
theorem futureBirths_mergeBlocks (hb : ∀ W ∈ 𝒜, birth T W t₀ ≤ t₀ ∨ σ < birth T W t₀) :
    futureBirths (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ = futureBirths 𝒜 T t₀ := by
  have e : (mergeBlocks 𝒜 X Y).filter (fun W => σ < birth (mergeGen T σ X Y) W σ)
      = 𝒜.filter fun W => t₀ < birth T W t₀ := by
    ext Z
    simp only [Finset.mem_filter, mem_mergeBlocks]
    constructor
    · rintro ⟨rfl | ⟨hZ, hZX, hZY⟩, h⟩
      · rw [birth_mergeGen_union hV hX hY hXY hbX hbY hσ] at h
        exact absurd h (lt_irrefl _)
      · rw [birth_mergeGen_of_mem hV hX hY hXY hσ hZ, lt_max_iff] at h
        refine ⟨hZ, ?_⟩
        rcases h with h | h
        · exact hσ.trans h
        · exact absurd h (lt_irrefl _)
    · rintro ⟨hZ, h⟩
      have hZX : Z ≠ X := fun e => absurd (e ▸ hbX) (not_le.2 h)
      have hZY : Z ≠ Y := fun e => absurd (e ▸ hbY) (not_le.2 h)
      refine ⟨Or.inr ⟨hZ, hZX, hZY⟩, ?_⟩
      rw [birth_mergeGen_of_mem hV hX hY hXY hσ hZ]
      exact lt_max_of_lt_left ((hb Z hZ).resolve_left (not_le.2 h))
  unfold futureBirths
  rw [e]
  refine Multiset.map_congr rfl fun Z hZ => ?_
  have hZ' := Finset.mem_filter.1 (Finset.mem_def.2 hZ)
  rw [birth_mergeGen_of_mem hV hX hY hXY hσ hZ'.1]
  exact max_eq_left ((hb Z hZ'.1).resolve_left (not_le.2 hZ'.2)).le

end Merge

section Restart

variable {t₀ x : ℝ} (hx : t₀ < x) (hb : ∀ W ∈ 𝒜, birth T W t₀ ≤ t₀ ∨ x ≤ birth T W t₀)

include hx in
theorem birth_restart (W : Finset ι) : birth T W x = max (birth T W t₀) x := by
  rw [← max_eq_right hx.le, birth_max, max_eq_right hx.le]

include hx hb in
theorem presentCount_restart :
    presentCount 𝒜 T x = presentCount 𝒜 T t₀ + (futureBirths 𝒜 T t₀).count x := by
  unfold presentCount futureBirths
  rw [Multiset.count_map, Finset.filter_val, Multiset.filter_filter, ← Finset.filter_val,
    ← Finset.card_def]
  have e : (𝒜.filter fun W => birth T W x ≤ x)
      = (𝒜.filter fun W => birth T W t₀ ≤ t₀)
        ∪ 𝒜.filter fun W => x = birth T W t₀ ∧ t₀ < birth T W t₀ := by
    rw [← Finset.filter_or]
    refine Finset.filter_congr fun W hW => ?_
    rw [birth_restart hx, max_le_iff]
    constructor
    · rintro ⟨h, -⟩
      rcases hb W hW with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨le_antisymm h' h, hx.trans_le h'⟩
    · rintro (h | ⟨h, -⟩)
      · exact ⟨h.trans hx.le, le_rfl⟩
      · exact ⟨h.symm.le, le_rfl⟩
  rw [e, Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 fun W _ h h' => absurd h'.2 (not_lt.2 h))]

include hx hb in
theorem futureBirths_restart :
    futureBirths 𝒜 T x = (futureBirths 𝒜 T t₀).filter (x < ·) := by
  unfold futureBirths
  rw [Multiset.filter_map]
  have e : (𝒜.filter fun W => x < birth T W x).val
      = (𝒜.filter fun W => t₀ < birth T W t₀).val.filter ((x < ·) ∘ fun W => birth T W t₀) := by
    rw [Finset.filter_val, Finset.filter_val, Multiset.filter_filter]
    refine Multiset.filter_congr fun W _ => ?_
    rw [birth_restart hx, lt_max_iff, Function.comp_apply]
    constructor
    · rintro (h | h)
      · exact ⟨h, hx.trans h⟩
      · exact absurd h (lt_irrefl _)
    · rintro ⟨h, -⟩; exact Or.inl h
  rw [e]
  refine Multiset.map_congr rfl fun W hW => ?_
  have hW' := Multiset.mem_filter.1 hW
  rw [birth_restart hx]
  exact max_eq_left (show x < birth T W t₀ from hW'.2).le

end Restart

/-! ### First-step analysis -/

/-- The probability that the `n` coalescences from the state `x` all keep the coalescence heights
below `c`. -/
noncomputable def compProb (c : ℝ≥0∞) (n : ℕ) (x : Finset (Finset ι) × Gen ι × ℝ) : ℝ≥0∞ :=
  coal stdRate n x.1 x.2.1 x.2.2 (offDiagBelow c)

theorem measurable_compProb (c : ℝ≥0∞) (n : ℕ) : Measurable (compProb (ι := ι) c n) :=
  measurable_coal_apply stdRate n (measurableSet_offDiagBelow c)

open Classical in
/-- The statement proved by induction on the number `n` of coalescences left. -/
def CompStatement (ι : Type*) [Fintype ι] [DecidableEq ι] (c : ℝ≥0∞) (n : ℕ) : Prop :=
  ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ), Valid 𝒜 → 𝒜.card = n + 1 →
    coal stdRate n 𝒜 T t₀ (offDiagBelow c)
      = (if BlocksBelow c 𝒜 T then 1 else 0)
        * lineageRec c t₀ (presentCount 𝒜 T t₀) (futureBirths 𝒜 T t₀)

open Classical in
/-- The merges of a pair of present lineages, integrated against their densities over heights
`σ ∈ S` before any other lineage enters. -/
theorem sum_lintegral_merge (c : ℝ≥0∞) (n : ℕ) (IH : CompStatement ι c n)
    {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ : ℝ} (hV : Valid 𝒜) (hcard : 𝒜.card = n + 2)
    {S : Set ℝ} (hS : MeasurableSet S) (hSt : S ⊆ Ioi t₀)
    (hb : ∀ σ ∈ S, ∀ W ∈ 𝒜, birth T W t₀ ≤ t₀ ∨ σ < birth T W t₀) :
    ∑ p ∈ pairsOf 𝒜, ∫⁻ σ in S, compProb c n (mergeState 𝒜 T σ p) * stepDens 1 𝒜 T t₀ p σ
      = (if BlocksBelow c 𝒜 T then 1 else 0) * ∫⁻ σ in S, coalDensity (presentCount 𝒜 T t₀) t₀ σ
          * (if ENNReal.ofReal σ < c then
              lineageRec c σ (presentCount 𝒜 T t₀ - 1) (futureBirths 𝒜 T t₀) else 0) := by
  set k := presentCount 𝒜 T t₀ with hkdef
  set M := futureBirths 𝒜 T t₀ with hMdef
  set P := 𝒜.filter fun W => birth T W t₀ ≤ t₀
  set B : ℝ≥0∞ := if BlocksBelow c 𝒜 T then 1 else 0 with hB
  set F : ℝ → ℝ≥0∞ := fun σ => ENNReal.ofReal (Real.exp (-(k.choose 2 : ℝ) * (σ - t₀)))
    * (B * if ENNReal.ofReal σ < c then lineageRec c σ (k - 1) M else 0) with hF
  have hval : ∀ X Y, X ≠ Y → X ∈ P → Y ∈ P → ∀ σ ∈ S,
      compProb c n (mergeState 𝒜 T σ s(X, Y))
        = B * if ENNReal.ofReal σ < c then lineageRec c σ (k - 1) M else 0 := by
    intro X Y hXY hXP hYP σ hσ
    obtain ⟨hX, hbX⟩ := Finset.mem_filter.1 hXP
    obtain ⟨hY, hbY⟩ := Finset.mem_filter.1 hYP
    have hσt : t₀ < σ := hSt hσ
    have hc := card_mergeBlocks hV hX hY hXY
    rw [mergeState_mk, compProb]
    dsimp only
    rw [IH _ _ _ (hV.mergeBlocks hX hY hXY) (by omega), blocksBelow_mergeBlocks hV hX hY hXY c,
      futureBirths_mergeBlocks hV hX hY hXY hbX hbY hσt (hb σ hσ), ← hMdef]
    have hp := presentCount_mergeBlocks hV hX hY hXY hbX hbY hσt (hb σ hσ)
    rw [show presentCount (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ = k - 1 by omega, hB]
    by_cases h1 : BlocksBelow c 𝒜 T <;> by_cases h2 : ENNReal.ofReal σ < c <;> simp [h1, h2]
  have hterm : ∀ p ∈ pairsOf 𝒜, ∫⁻ σ in S, compProb c n (mergeState 𝒜 T σ p)
      * stepDens 1 𝒜 T t₀ p σ = if p ∈ pairsOf P then ∫⁻ σ in S, F σ else 0 := by
    intro p hp
    have hd : ∀ σ ∈ S, stepDens 1 𝒜 T t₀ p σ = if p ∈ pairsOf P then
        ENNReal.ofReal (Real.exp (-(k.choose 2 : ℝ) * (σ - t₀))) else 0 := fun σ hσ =>
      stepDens_one_of_births (hSt hσ) (fun W hW => (hb σ hσ W hW).imp_right le_of_lt) hp
    split_ifs with hpP
    · refine setLIntegral_congr_fun hS fun σ hσ => ?_
      rw [hd σ hσ, if_pos hpP, hF]
      dsimp only
      induction p using Sym2.ind with
      | _ X Y =>
        obtain ⟨hXY, hX, hY⟩ := isPair_mk_iff.1 (mem_pairsOf.1 hpP)
        rw [hval X Y hXY hX hY σ hσ, mul_comm]
    · rw [setLIntegral_congr_fun hS (g := fun _ => 0) fun σ hσ => by
        rw [hd σ hσ, if_neg hpP, mul_zero]]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 (pairsOf_mono (Finset.filter_subset _ _)), Finset.sum_const,
    card_pairsOf, nsmul_eq_mul]
  have hBt : B ≠ ⊤ := by rw [hB]; split_ifs <;> simp
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), ← lintegral_const_mul' _ _ hBt]
  refine lintegral_congr fun σ => ?_
  rw [hF, coalDensity]
  dsimp only
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hPk : P.card = k := rfl
  rw [hPk]
  ring

open Classical in
theorem compStatement_zero (c : ℝ≥0∞) : CompStatement ι c 0 := by
  intro 𝒜 T t₀ hV hcard
  have hc : coal stdRate 0 𝒜 T t₀ = Measure.dirac T := by
    unfold coal
    have e : (run stdRate 0 𝒜 T t₀ : (Fin 0 → Sym2 (Finset ι) → ℝ) → Gen ι) = fun _ => T := rfl
    rw [e, Measure.map_const, measure_univ, one_smul]
  have h1 := presentCount_add_card_futureBirths 𝒜 T t₀
  rw [hc, Measure.dirac_apply' _ (measurableSet_offDiagBelow c),
    lineageRec_eq_one c t₀ (by omega), mul_one]
  obtain ⟨W, rfl⟩ := Finset.card_eq_one.1 hcard
  have hW : ∀ a, a ∈ W := fun a => by
    obtain ⟨Z, hZ, ha⟩ := hV.cover a
    rwa [Finset.mem_singleton.1 hZ] at ha
  have hiff : T ∈ offDiagBelow c ↔ BlocksBelow c {W} T := by
    constructor
    · intro h Z _ a _ b _ hab; exact h a b hab
    · intro h a b hab; exact h W (Finset.mem_singleton_self W) a (hW a) b (hW b) hab
  by_cases h : BlocksBelow c {W} T
  · rw [if_pos h, Set.indicator_of_mem (hiff.2 h)]; rfl
  · rw [if_neg h, Set.indicator_of_notMem (fun h' => h (hiff.1 h'))]

open Classical in
theorem compStatement_succ (c : ℝ≥0∞) (n : ℕ) (IH : CompStatement ι c n) :
    ∀ (m : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ),
      Multiset.card (futureBirths 𝒜 T t₀) = m → Valid 𝒜 → 𝒜.card = n + 1 + 1 →
      coal stdRate (n + 1) 𝒜 T t₀ (offDiagBelow c)
        = (if BlocksBelow c 𝒜 T then 1 else 0)
          * lineageRec c t₀ (presentCount 𝒜 T t₀) (futureBirths 𝒜 T t₀) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro 𝒜 T t₀ hm hV hcard
  have hpair : ∃ p, IsPair 𝒜 p := exists_isPair_of_two_le (by omega)
  have hQ := measurable_compProb (ι := ι) c n
  rw [coal_succ_apply stdRate n 𝒜 T t₀ (measurableSet_offDiagBelow c)]
  show ∫⁻ E, compProb c n (step stdRate 𝒜 T t₀ E) ∂clocks (Sym2 (Finset ι)) = _
  have hk := presentCount_add_card_futureBirths 𝒜 T t₀
  set k := presentCount 𝒜 T t₀ with hkdef
  set M := futureBirths 𝒜 T t₀ with hMdef
  set B : ℝ≥0∞ := if BlocksBelow c 𝒜 T then 1 else 0 with hB
  have hmemM : ∀ W ∈ 𝒜, t₀ < birth T W t₀ → birth T W t₀ ∈ M := fun W hW h =>
    Multiset.mem_map.2 ⟨W, Finset.mem_filter.2 ⟨hW, h⟩, rfl⟩
  by_cases hM : M = 0
  · -- every lineage is present
    have hall : ∀ W ∈ 𝒜, birth T W t₀ ≤ t₀ := fun W hW => by
      by_contra h
      have := hmemM W hW (not_le.1 h)
      rw [hM] at this
      simp at this
    have hk2 : 2 ≤ k := by rw [hM] at hk; simp at hk; omega
    rw [lintegral_step_stdRate 𝒜 T t₀ hpair hQ]
    have hsupp : ∀ p, ∫⁻ σ, compProb c n (mergeState 𝒜 T σ p) * stepDens 1 𝒜 T t₀ p σ
        = ∫⁻ σ in Ioi t₀, compProb c n (mergeState 𝒜 T σ p) * stepDens 1 𝒜 T t₀ p σ :=
      fun p => (setLIntegral_eq_of_support_subset fun σ hσ => by
        by_contra h
        exact hσ (by simp only [stepDens_eq_zero_of_le 1 𝒜 T (not_lt.1 h) p, mul_zero])).symm
    rw [Finset.sum_congr rfl fun p _ => hsupp p, sum_lintegral_merge c n IH hV hcard
      measurableSet_Ioi subset_rfl (fun σ _ W hW => Or.inl (hall W hW)), ← hkdef, ← hMdef, ← hB,
      hM, lineageRec_zero c t₀ hk2]
  · set t' := nextTime M hM with ht'
    have ht : t₀ < t' := by
      have h1 : t' ∈ (𝒜.filter fun W => t₀ < birth T W t₀).val.map fun W => birth T W t₀ :=
        nextTime_mem hM
      obtain ⟨W, hW, e⟩ := Multiset.mem_map.1 h1
      rw [← e]; exact (Finset.mem_filter.1 hW).2
    have hb' : ∀ W ∈ 𝒜, birth T W t₀ ≤ t₀ ∨ t' ≤ birth T W t₀ := fun W hW =>
      (le_or_gt _ _).imp_right fun h => nextTime_le hM (hmemM W hW h)
    have hfp := measurable_firstPair_clocks stdRate 𝒜 T t₀
    set A : Set (Sym2 (Finset ι) → ℝ) := {E | (firstPair stdRate 𝒜 T t₀ E).1 ≤ t'} with hA
    have hAm : MeasurableSet A := measurableSet_le hfp.fst measurable_const
    have hstepm : Measurable fun E => compProb c n (step stdRate 𝒜 T t₀ E) :=
      hQ.comp (measurable_step_clocks stdRate 𝒜 T t₀)
    have hsplit : ∫⁻ E, compProb c n (step stdRate 𝒜 T t₀ E) ∂clocks (Sym2 (Finset ι))
        = ∫⁻ E, A.indicator (fun E => compProb c n (step stdRate 𝒜 T t₀ E)) E
            ∂clocks (Sym2 (Finset ι))
          + ∫⁻ E, {E | t' < (firstPair stdRate 𝒜 T t₀ E).1}.indicator
              (fun E => compProb c n (step stdRate 𝒜 T t₀ E)) E ∂clocks (Sym2 (Finset ι)) := by
      have hc : {E | t' < (firstPair stdRate 𝒜 T t₀ E).1} = Aᶜ := by
        ext E; simp [hA]
      rw [hc, ← lintegral_add_left (hstepm.indicator hAm)]
      refine lintegral_congr fun E => ?_
      exact (Set.indicator_self_add_compl_apply A
        (fun E => compProb c n (step stdRate 𝒜 T t₀ E)) E).symm
    -- the restart at `t'`
    have hhaz : ∑ p ∈ Finset.univ.filter (IsPair 𝒜),
        max (stdRate t' - stdRate (pairStart T t₀ p)) 0 = (k.choose 2 : ℝ) * (t' - t₀) := by
      simp only [constRate_apply, inv_one, one_mul]
      exact sum_max_pairStart ht.le hb'
    rw [hsplit, lintegral_step_restart 𝒜 T t₀ t' hpair hQ, hhaz, max_eq_right ht.le]
    have hrest : ∫⁻ E, compProb c n (step stdRate 𝒜 T t' E) ∂clocks (Sym2 (Finset ι))
        = B * lineageRec c t' (k + M.count t') (M.filter (t' < ·)) := by
      have e := (coal_succ_apply stdRate n 𝒜 T t' (measurableSet_offDiagBelow c)).symm
      refine e.trans ?_
      have hfr := futureBirths_restart ht hb'
      rw [ihm _ (by rw [← hm, hfr]; exact card_filter_nextTime_lt hM) 𝒜 T t' rfl hV hcard,
        presentCount_restart ht hb', hfr]
    rw [hrest]
    -- the merges before `t'`
    let G' : Finset (Finset ι) × Gen ι × ℝ → ℝ≥0∞ :=
      {x | x.2.2 ≤ t'}.indicator (compProb c n)
    have hG' : Measurable G' :=
      hQ.indicator (measurableSet_le measurable_snd.snd measurable_const)
    have hfirst : ∫⁻ E, A.indicator (fun E => compProb c n (step stdRate 𝒜 T t₀ E)) E
        ∂clocks (Sym2 (Finset ι)) = ∫⁻ E, G' (step stdRate 𝒜 T t₀ E) ∂clocks (Sym2 (Finset ι)) := by
      refine lintegral_congr fun E => ?_
      obtain ⟨X, Y, -, -, -, hfp1, hstep⟩ := step_eq stdRate 𝒜 T t₀ hpair E
      have e : (step stdRate 𝒜 T t₀ E).2.2 = (firstPair stdRate 𝒜 T t₀ E).1 := by
        rw [hstep, hfp1]
      show _ = {x : Finset (Finset ι) × Gen ι × ℝ | x.2.2 ≤ t'}.indicator (compProb c n)
        (step stdRate 𝒜 T t₀ E)
      by_cases h : (firstPair stdRate 𝒜 T t₀ E).1 ≤ t'
      · rw [Set.indicator_of_mem (show E ∈ A from h),
          Set.indicator_of_mem (show step stdRate 𝒜 T t₀ E ∈ {x : Finset (Finset ι) × Gen ι × ℝ |
            x.2.2 ≤ t'} by rw [Set.mem_setOf_eq, e]; exact h)]
      · rw [Set.indicator_of_notMem (show E ∉ A from h),
          Set.indicator_of_notMem (show step stdRate 𝒜 T t₀ E ∉ {x : Finset (Finset ι) × Gen ι × ℝ |
            x.2.2 ≤ t'} by rw [Set.mem_setOf_eq, e]; exact h)]
    have hper : ∀ p, ∫⁻ σ, G' (mergeState 𝒜 T σ p) * stepDens 1 𝒜 T t₀ p σ
        = ∫⁻ σ in Ioo t₀ t', compProb c n (mergeState 𝒜 T σ p) * stepDens 1 𝒜 T t₀ p σ := by
      intro p
      have hsub : (fun σ => G' (mergeState 𝒜 T σ p) * stepDens 1 𝒜 T t₀ p σ).support
          ⊆ Ioc t₀ t' := fun σ hσ => by
        by_contra h
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
        apply hσ
        rcases h with h | h
        · simp only [stepDens_eq_zero_of_le 1 𝒜 T h p, mul_zero]
        · simp only [G', Set.indicator, Set.mem_setOf_eq, mergeState_snd_snd, if_neg (not_le.2 h),
            zero_mul]
      rw [← setLIntegral_eq_of_support_subset hsub,
        setLIntegral_congr_fun measurableSet_Ioc
          (g := fun σ => compProb c n (mergeState 𝒜 T σ p) * stepDens 1 𝒜 T t₀ p σ) fun σ hσ => by
          simp only [G', Set.indicator, Set.mem_setOf_eq, mergeState_snd_snd, if_pos hσ.2],
        setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    rw [hfirst, lintegral_step_stdRate 𝒜 T t₀ hpair hG', Finset.sum_congr rfl fun p _ => hper p,
      sum_lintegral_merge c n IH hV hcard measurableSet_Ioo Ioo_subset_Ioi_self
        (fun σ hσ W hW => (hb' W hW).imp_right fun h => hσ.2.trans_le h), ← hkdef, ← hMdef, ← hB]
    by_cases hk1 : k ≤ 1
    · have h0 : (k.choose 2 : ℝ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [lineageRec_of_le_one c t₀ hk1 hM]
      simp only [coalDensity, h0, zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_zero,
        ENNReal.ofReal_one, lintegral_zero, mul_zero, zero_add, one_mul]
      rfl
    · rw [lineageRec_of_two_le c t₀ (by omega) hM, mul_add, neg_mul]
      congr 1
      split_ifs with hc
      · ring
      · have hz : lineageRec c t' (k + M.count t') (M.filter (t' < ·)) = 0 :=
          lineageRec_eq_zero c _ t' _ _ rfl (not_lt.1 hc)
            (fun x hx => (filter_nextTime_mem hM hx).le)
            (by have := count_nextTime_add_card_filter hM; omega)
        rw [hz]; simp

/-- **The completion probability of a state, by first-step analysis.** From a valid state with
`n + 1` blocks, the probability that the `n` remaining coalescences of the standard coalescent all
leave the coalescence heights below `c` is `lineageRec` at the time of the state, its number of
present lineages and the times at which the others enter, provided the heights already recorded
within the blocks are below `c` (and `0` otherwise). -/
theorem compStatement (c : ℝ≥0∞) : ∀ n, CompStatement ι c n
  | 0 => compStatement_zero c
  | n + 1 => fun 𝒜 T t₀ hV hcard =>
    compStatement_succ c n (compStatement c n) _ 𝒜 T t₀ rfl hV hcard

/-! ### From the start of the coalescent to time-trees and the probability of completion -/

/-- **The standard coalescent with tips at any ages completes before `c` with probability
`lineageRec`**, on genealogies: started at time `0` with the tips at the ages `τ`, the coalescence
heights are all below `c` with probability `lineageRec c 0 k₀ M₀`, `k₀` the number of tips at
ages `≤ 0` and `M₀` the ages of the others. -/
theorem prior_offDiagBelow [Nonempty ι] (c : ℝ≥0∞) (τ : ι → ℝ) :
    prior stdRate τ 0 (offDiagBelow c)
      = lineageRec c 0 (Finset.univ.filter fun i => τ i ≤ 0).card
          ((Finset.univ.filter fun i => 0 < τ i).val.map τ) := by
  have hn := Fintype.card_pos (α := ι)
  unfold prior
  rw [compStatement c (Fintype.card ι - 1) (singletons ι) (startGen τ) 0 valid_singletons
    (by rw [card_singletons_eq]; omega)]
  have hB : BlocksBelow c (singletons ι) (startGen τ) := by
    intro W hW a ha b hb hab
    obtain ⟨i, rfl⟩ := mem_singletons_iff.1 hW
    exact absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab
  rw [if_pos hB, one_mul]
  have hbirth : ∀ i, birth (startGen τ) {i} 0 = max 0 (τ i) := fun i =>
    birth_startGen_singleton_eq τ i 0
  congr 1
  · unfold presentCount singletons
    rw [Finset.filter_image, Finset.card_image_of_injective _ Finset.singleton_injective]
    congr 1
    exact Finset.filter_congr fun i _ => by rw [hbirth, max_le_iff]; simp
  · unfold futureBirths singletons
    rw [Finset.filter_image, Finset.image_val_of_injOn Finset.singleton_injective.injOn,
      Multiset.map_map]
    have e : (Finset.univ.filter fun i => 0 < birth (startGen τ) {i} 0)
        = Finset.univ.filter fun i => 0 < τ i :=
      Finset.filter_congr fun i _ => by rw [hbirth, lt_max_iff]; simp
    rw [e]
    refine Multiset.map_congr rfl fun i hi => ?_
    have hi' := Finset.mem_filter.1 (Finset.mem_def.2 hi)
    simp only [Function.comp_apply, hbirth]
    exact max_eq_right hi'.2.le

/-- On a time-tree on all the tips with distinct heights, the heights in order of rank are all
below `c` exactly when every entry off the diagonal of its matrix is. -/
theorem forall_rankHeights_lt_iff [Nonempty ι] {c : ℝ≥0∞} {t : TimeTree ι}
    (ht : t.tips = Finset.univ) (hd : t.DistinctHeights) :
    (∀ j, ENNReal.ofReal (rankHeights t.toGen (Fintype.card ι - 1) j) < c)
      ↔ t.toGen ∈ offDiagBelow c := by
  constructor
  · intro h a b hab
    have e := congrFun (congrFun (genOf_rankHeights t ht hd) a) b
    unfold genOf at e
    rw [if_neg hab] at e
    split_ifs at e with hlt
    · rw [← e]; exact h _
    · rw [← e, ENNReal.ofReal_zero]
      have h2 : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨a, b, hab⟩
      exact zero_le.trans_lt (h ⟨0, by omega⟩)
  · intro h j
    have hdc : DistinctClusterHeights t.toGen :=
      (TimeTree.distinctClusterHeights_toGen_iff t ht).2 hd
    by_cases hex : ∃ B, (B, (j : ℕ)) ∈ rankedClustersOfGen t.toGen
    · obtain ⟨B, hB⟩ := hex
      have e := rankHeights_apply_of_mem hdc j.isLt hB
      rw [show j = ⟨j, j.isLt⟩ from rfl, e]
      have hBi := (mem_rankedClustersOfGen_iff.1 hB).1
      have h2 : 2 ≤ B.card := (Finset.mem_filter.1 hBi).2
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < B.card)
      have hne : B.offDiag.Nonempty := ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩⟩
      rw [clusterHeight, dif_pos hne]
      obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup' hne fun p : ι × ι => t.toGen p.1 p.2
      rw [hqe]
      exact h q.1 q.2 (Finset.mem_offDiag.1 hq).2.2
    · push Not at hex
      have e : rankHeights t.toGen (Fintype.card ι - 1) j = 0 := by
        unfold rankHeights
        exact Finset.sum_eq_zero fun B _ => if_neg (hex B)
      rw [e, ENNReal.ofReal_zero]
      have h2 : 1 < Fintype.card ι := by have := j.isLt; omega
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 h2
      exact zero_le.trans_lt (h a b hab)

/-- The trees whose coalescences are all below `c`, on time-trees and on genealogies. -/
theorem treePrior_heightsBelow [Nonempty ι] (Λ : ℝ ≃o ℝ) (c : ℝ≥0∞) (s : ι → ℝ) (t₀ : ℝ) :
    treePrior Λ s t₀ (heightsBelow c) = prior Λ s t₀ (offDiagBelow c) := by
  unfold treePrior
  rw [Measure.map_apply measurable_treeOfGen (measurableSet_heightsBelow c)]
  refine measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [ae_isTimeTree_prior (Λ := Λ) s t₀ Fintype.card_pos] with G hG
  obtain ⟨t, ht, rfl, hd⟩ := hG
  rw [Set.mem_preimage, treeOfGen_toGen t ht]
  exact forall_rankHeights_lt_iff ht hd

/-- **The standard coalescent with tips at any ages completes before `c` with probability
`lineageRec`.** With the tips at the ages `τ` and the horizon `c ∈ [0, ∞]`, the probability that
every coalescence is strictly before `c` is the recursion over the number of lineages started at
time `0` with the `k₀` tips of age `≤ 0` present and the others to come at their ages. -/
theorem treePrior_stdRate_heightsBelow [Nonempty ι] (c : ℝ≥0∞) (τ : ι → ℝ) :
    treePrior stdRate τ 0 (heightsBelow c)
      = lineageRec c 0 (Finset.univ.filter fun i => τ i ≤ 0).card
          ((Finset.univ.filter fun i => 0 < τ i).val.map τ) := by
  rw [treePrior_heightsBelow, prior_offDiagBelow]

/-- **The probability of completion of the coalescent with a population size, as a recursion over
the number of lineages**: `Z = popNorm f s 0` is `lineageRec` with the horizon `I∞`, started at
time `0`, with the tips at the intensities `I(s i)` of their sampling times. -/
theorem popNorm_eq_lineageRec [Nonempty ι] (f : SizeFun) (s : ι → ℝ) :
    popNorm f s 0
      = lineageRec f.intensityLim 0 (Finset.univ.filter fun i => f.intensity (s i) ≤ 0).card
          ((Finset.univ.filter fun i => 0 < f.intensity (s i)).val.map (f.intensity ∘ s)) := by
  rw [popNorm_eq, treePrior_stdRate_heightsBelow]
  rfl

/-- The tips present at time `0` and the tips to come are all the tips. -/
theorem card_present_add_card_toCome [Nonempty ι] (f : SizeFun) (s : ι → ℝ) :
    (Finset.univ.filter fun i => f.intensity (s i) ≤ 0).card
      + Multiset.card ((Finset.univ.filter fun i => 0 < f.intensity (s i)).val.map
          (f.intensity ∘ s)) = Fintype.card ι := by
  rw [Multiset.card_map, Finset.card_val, ← Finset.card_univ]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => f.intensity (s i) ≤ 0)
  simpa only [not_le] using h

/-- **Before a finite limit of the intensity, completion has probability less than `1`**: with at
least two tips and `I∞ < ∞`, `Z < 1`. -/
theorem popNorm_lt_one [Nonempty ι] (f : SizeFun) (s : ι → ℝ) (hι : 2 ≤ Fintype.card ι)
    (hI : f.intensityLim ≠ ∞) : popNorm f s 0 < 1 := by
  rw [popNorm_eq_lineageRec]
  refine lineageRec_lt_one hI _ 0 _ _ rfl ?_ (by rw [card_present_add_card_toCome]; exact hι)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
  have hi' : 0 < f.intensity (s i) := by simpa using hi
  exact hi'.le

/-- **The coalescent with a population size needs no conditioning exactly when the intensity
diverges**: with at least two tips, `Z = 1 ↔ I∞ = ∞`. -/
theorem popNorm_eq_one_iff [Nonempty ι] (f : SizeFun) (s : ι → ℝ) (hι : 2 ≤ Fintype.card ι) :
    popNorm f s 0 = 1 ↔ f.intensityLim = ∞ :=
  ⟨fun h => by_contra fun hI => (popNorm_lt_one f s hι hI).ne h,
    popNorm_eq_one_of_intensityLim f s⟩

/-- With one tip, `Z = 1`: there is nothing to coalesce. -/
theorem popNorm_eq_one_of_card_le_one [Nonempty ι] (f : SizeFun) (s : ι → ℝ)
    (hι : Fintype.card ι ≤ 1) : popNorm f s 0 = 1 := by
  rw [popNorm_eq_lineageRec]
  exact lineageRec_eq_one _ _ (by rw [card_present_add_card_toCome]; exact hι)

end States

end PhyloLean
