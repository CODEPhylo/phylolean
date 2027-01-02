import PhyloLean.PointProcess.DiversifiedCut
import PhyloLean.BirthDeath.BDTaxa

/-!
# The birth-death tree prior under diversified sampling

The birth-death process, with birth rate `b` and death rate `d`, has `m` species at the present, and
`n` of them, the taxa, are chosen to span the diversity of the group: the `n - 1` oldest branchings
of the tree of the `m` species cut it into `n` clades, and one species is taken from each
(`diversify`; Höhna et al. 2011). The law of the tree of the `n` taxa, given `m` and `n`, is here in
three forms: given the time of origin, given the root age, and with the time of origin integrated
out as in `bdTaxaPrior`. The number `m` of species is the argument, and `m = n` is the birth-death
prior with every species sampled.

With `W = 1 - 1/F` (`bdW` at sampling probability `1`), `q = m - n`, `R` the number of ranked trees
on `n` labelled tips and heights `x` in order of rank, `x₀` the lowest, the densities on labelled
time-trees that do not tell left from right (`refMeasure 0`) are

| Law | Density |
|---|---|
| given the origin `T` | `(m - 1)! / (q! R) · ∏_j W'(x_j) / W(T) · (W(x₀) / W(T))^q` |
| given the root age `A` | `(m - 2)! / (q! R) · ∏_{j below the root} W'(x_j) / W(A) · (W(x₀) / W(A))^q` |
| given `m` and `n` only | `m! / (q! R) · ∏_j W'(x_j) · (W∞ - W(root)) / W∞^m · W(x₀)^q` |

with `x₀ = A` in the second for two taxa. The factor `W(x₀)^q / q!` is the integral over the `q`
heights that the sampling removes, all below `x₀`. In the third the normaliser is finite for every
`b > 0` and every `d`.

Each law is defined by its density, and **is the image of the law with every species sampled under
diversified sampling**, on any set `κ` of `m` species (`bdPrior_bind_diversify`,
`bdRootPrior_bind_diversify`, `bdTaxaPrior_bind_diversify`); that it is a probability measure
follows. From the forward process: `Forward/Diversified.lean`.

| Object | Meaning |
|---|---|
| `lowHeight R x` | the lowest height, `R` if there is none |
| `divConst ι a m` | `a! / ((m - n)! R)` |
| `bdDivPrior b d m T` | **the prior given the origin `T`** |
| `bdDivRootPrior b d m A` | **the prior given the root age `A`** |
| `bdDivTaxaPrior b d m` | **the prior given the numbers of species and of taxa only** |

| Theorem | Statement |
|---|---|
| `lintegral_split_low` | Lebesgue measure on the heights splits at a rank |
| `lintegral_posIncr_marginal` | the lowest `q` of independent ordered heights integrated out |
| `bind_diversify` | diversified sampling of a law with a uniform ranked tree, on densities |
| `bdPrior_bind_diversify`, `bdRootPrior_bind_diversify`, `bdTaxaPrior_bind_diversify` | **the laws are those of the sampled tree** |
| `isProbabilityMeasure_bdDivPrior`, `isProbabilityMeasure_bdDivRootPrior`, `isProbabilityMeasure_bdDivTaxaPrior` | **they are probability measures** |
| `bdDivPrior_card`, `bdDivRootPrior_card`, `bdDivTaxaPrior_card` | **at `m = n` they are the birth-death priors with every species sampled** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

/-! ### Integrating out the lowest heights -/

/-- Heights `w` at the ranks below `q` and `z` at the ranks from `q`. -/
def joinHeights {N q K : ℕ} (h : N = q + K) (w : Fin q → ℝ) (z : Fin K → ℝ) : Fin N → ℝ :=
  fun j => if hj : (j : ℕ) < q then w ⟨j, hj⟩ else z ⟨(j : ℕ) - q, by omega⟩

theorem measurable_joinHeights {N q K : ℕ} (h : N = q + K) :
    Measurable fun p : (Fin K → ℝ) × (Fin q → ℝ) => joinHeights h p.2 p.1 := by
  refine measurable_pi_iff.2 fun j => ?_
  unfold joinHeights
  by_cases hj : (j : ℕ) < q
  · simp only [hj, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_snd
  · simp only [hj, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_fst

/-- **Lebesgue measure on `q + K` heights is that on the `q` lowest ranks times that on the `K`
highest.** -/
theorem lintegral_split_low {q : ℕ} : ∀ {K N : ℕ} (h : N = q + K) {F : (Fin N → ℝ) → ℝ≥0∞}
    (_ : Measurable F), ∫⁻ x, F x = ∫⁻ z : Fin K → ℝ, ∫⁻ w : Fin q → ℝ, F (joinHeights h w z) := by
  intro K
  induction K with
  | zero =>
    intro N h F _
    obtain rfl : N = q := by omega
    have e : ∀ (z : Fin 0 → ℝ) (w : Fin N → ℝ), joinHeights h w z = w :=
      fun z w => funext fun j => by simp [joinHeights]
    simp_rw [e]
    have h1 : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      rw [volume_pi, Measure.pi_univ]; simp
    rw [lintegral_const, h1, mul_one]
  | succ K ih =>
    intro N h F hF
    have hN : N = (q + K) + 1 := by omega
    rw [lintegral_split_top hN hF]
    have hm : Measurable fun z : Fin (K + 1) → ℝ => ∫⁻ w : Fin q → ℝ, F (joinHeights h w z) :=
      (hF.comp (measurable_joinHeights h)).lintegral_prod_right'
    rw [lintegral_split_top rfl hm]
    refine lintegral_congr fun R => ?_
    have hg : Measurable fun y : Fin (q + K) → ℝ =>
        F (fun j => if h : (j : ℕ) < q + K then y ⟨j, h⟩ else R) := by
      refine hF.comp (measurable_pi_iff.2 fun j => ?_)
      by_cases hj : (j : ℕ) < q + K
      · simp only [hj, ↓reduceDIte]; exact measurable_pi_apply _
      · simp only [hj, ↓reduceDIte]; exact measurable_const
    rw [ih rfl hg]
    refine lintegral_congr fun z => lintegral_congr fun w => congrArg F (funext fun j => ?_)
    have hj := j.isLt
    unfold joinHeights
    by_cases h1 : (j : ℕ) < q
    · have h2 : (j : ℕ) < q + K := by omega
      simp [h1, h2]
    · by_cases h2 : (j : ℕ) < q + K
      · have h3 : (j : ℕ) - q < K := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ (j : ℕ) - q < K := by omega
        simp [h1, h2, h3]

/-- The lowest of some heights in order of rank, `R` if there is none. -/
def lowHeight {K : ℕ} (R : ℝ) (z : Fin K → ℝ) : ℝ := if h : 0 < K then z ⟨0, h⟩ else R

theorem measurable_lowHeight {K : ℕ} (R : ℝ) : Measurable (lowHeight (K := K) R) := by
  unfold lowHeight
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

theorem measurable_lowHeight_param {K : ℕ} :
    Measurable fun p : ℝ × (Fin K → ℝ) => lowHeight p.1 p.2 := by
  unfold lowHeight
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact measurable_fst

/-- Ordered draws from a finite measure on the positive reals with density `f`: the mass is
`M^q / q!`. -/
theorem setLIntegral_posIncr_pow {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hf0 : ∀ x ≤ 0, f x = 0)
    (hfin : ∫⁻ x, f x ≠ ∞) (q : ℕ) :
    ∫⁻ w in posIncr q, ∏ i, f (w i) = ((q ! : ℕ) : ℝ≥0∞)⁻¹ * (∫⁻ x, f x) ^ q := by
  set M := ∫⁻ x, f x with hM
  rcases eq_or_ne M 0 with h0 | h0
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · have : posIncr 0 = univ := eq_univ_of_forall fun x =>
        ⟨fun i => i.elim0, fun i => i.elim0⟩
      rw [this, Measure.restrict_univ, volume_pi]
      simp
    · rw [h0, zero_pow hq.ne', mul_zero]
      have hae : f =ᵐ[volume] 0 := (lintegral_eq_zero_iff hf).1 h0
      refine le_antisymm ((setLIntegral_le_lintegral _ _).trans ?_) bot_le
      obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      rw [lintegral_split_top rfl (measurable_prod_apply hf _)]
      have e : ∀ (R : ℝ) (y : Fin k → ℝ),
          ∏ j : Fin (k + 1), f (if h : (j : ℕ) < k then y ⟨j, h⟩ else R)
            = (∏ j, f (y j)) * f R := by
        intro R y
        rw [prod_split_top rfl]
        simp
      simp_rw [e]
      rw [lintegral_congr fun R => lintegral_mul_const _ (measurable_prod_apply hf k),
        lintegral_const_mul _ hf, ← hM, h0, mul_zero]
  · have hg : Measurable fun x => M⁻¹ * f x := measurable_const.mul hf
    have : IsProbabilityMeasure (volume.withDensity fun x => M⁻¹ * f x) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const_mul _ hf,
        ← hM, ENNReal.inv_mul_cancel h0 hfin]⟩
    have h1 := setLIntegral_posIncr_prod hg (fun x hx => by rw [hf0 x hx, mul_zero]) q
    rw [← h1, mul_comm, ← lintegral_const_mul _ (measurable_prod_apply hg _)]
    refine lintegral_congr fun w => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
      ← mul_pow, ENNReal.mul_inv_cancel h0 hfin, one_pow, one_mul]

theorem joinHeights_mem_posIncr_iff {N q K : ℕ} (h : N = q + K) {w : Fin q → ℝ} {z : Fin K → ℝ} :
    joinHeights h w z ∈ posIncr N ↔
      z ∈ posIncr K ∧ w ∈ posIncr q ∧ ∀ i j, w i < z j := by
  have hw : ∀ i : Fin q, joinHeights h w z ⟨i, by omega⟩ = w i := fun i => by
    simp [joinHeights, i.isLt]
  have hz : ∀ i : Fin K, joinHeights h w z ⟨q + i, by omega⟩ = z i := fun i => by
    simp [joinHeights]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i j hij => ?_, fun i => hz i ▸ h2 _⟩, ⟨fun i j hij => ?_, fun i => hw i ▸ h2 _⟩,
      fun i j => ?_⟩
    · rw [← hz i, ← hz j]
      exact h1 (Fin.mk_lt_mk.2 (Nat.add_lt_add_left (Fin.lt_def.1 hij) q))
    · rw [← hw i, ← hw j]
      exact h1 (Fin.mk_lt_mk.2 (Fin.lt_def.1 hij))
    · rw [← hw i, ← hz j]
      exact h1 (Fin.mk_lt_mk.2 (by omega))
  · rintro ⟨hzP, hwP, hlt⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have hij' := Fin.lt_def.1 hij
      unfold joinHeights
      by_cases hj : (j : ℕ) < q
      · have hi : (i : ℕ) < q := by omega
        simp only [hi, hj, ↓reduceDIte]
        exact hwP.1 (Fin.mk_lt_mk.2 hij')
      · by_cases hi : (i : ℕ) < q
        · simp only [hi, hj, ↓reduceDIte]; exact hlt _ _
        · simp only [hi, hj, ↓reduceDIte]
          exact hzP.1 (Fin.mk_lt_mk.2 (by omega))
    · unfold joinHeights
      split_ifs
      exacts [hwP.2 _, hzP.2 _]

/-- **The lowest `q` of ordered independent heights integrated out**: all below the lowest `z₀` of
the others, they leave the factor `(∫_{y < z₀} f)^q / q!`. With no others, `f` vanishes from `R`. -/
theorem lintegral_posIncr_marginal {N q K : ℕ} (h : N = q + K) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hf0 : ∀ x ≤ 0, f x = 0) {R : ℝ} (hfin : ∀ B, ∫⁻ y in Iio B, f y ≠ ∞)
    (hR : 0 < K ∨ ∀ x, R ≤ x → f x = 0) {G : (Fin K → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in posIncr N, (∏ j, f (x j)) * G (fun j => x ⟨q + j, by omega⟩)
      = ∫⁻ z in posIncr K, (∏ j, f (z j)) *
          (((q ! : ℕ) : ℝ≥0∞)⁻¹ * (∫⁻ y in Iio (lowHeight R z), f y) ^ q) * G z := by
  have hk : Measurable fun x : Fin N → ℝ => fun j : Fin K => x ⟨q + j, by omega⟩ :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hint : Measurable ((posIncr N).indicator fun x : Fin N → ℝ =>
      (∏ j, f (x j)) * G (fun j => x ⟨q + j, by omega⟩)) :=
    ((measurable_prod_apply hf N).mul (hG.comp hk)).indicator (measurableSet_posIncr N)
  rw [← lintegral_indicator (measurableSet_posIncr N), lintegral_split_low h hint,
    ← lintegral_indicator (measurableSet_posIncr K)]
  refine lintegral_congr fun z => ?_
  have hzk : ∀ w : Fin q → ℝ, (fun j : Fin K => joinHeights h w z ⟨q + j, by omega⟩) = z :=
    fun w => funext fun j => by simp [joinHeights]
  by_cases hz : z ∈ posIncr K
  swap
  · rw [indicator_of_notMem hz]
    refine (lintegral_congr fun w => ?_).trans lintegral_zero
    exact indicator_of_notMem (fun hc => hz ((joinHeights_mem_posIncr_iff h).1 hc).1) _
  rw [indicator_of_mem hz]
  set B := lowHeight R z with hB
  set fB := (Iio B).indicator f with hfB
  have hfBm : Measurable fB := hf.indicator measurableSet_Iio
  have hM : ∫⁻ y, fB y = ∫⁻ y in Iio B, f y := lintegral_indicator measurableSet_Iio _
  have hprod : ∀ w : Fin q → ℝ, ∏ j, f (joinHeights h w z j) = (∏ i, f (w i)) * ∏ j, f (z j) := by
    intro w
    subst h
    rw [Fin.prod_univ_add]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by simp [joinHeights]
    · exact Finset.prod_congr rfl fun i _ => by simp [joinHeights]
  have hpt : ∀ w : Fin q → ℝ, (posIncr N).indicator (fun x => (∏ j, f (x j)) *
      G (fun j => x ⟨q + j, by omega⟩)) (joinHeights h w z)
        = (posIncr q).indicator (fun w => ∏ i, fB (w i)) w * ((∏ j, f (z j)) * G z) := by
    intro w
    by_cases hw : w ∈ posIncr q
    swap
    · rw [indicator_of_notMem hw, zero_mul]
      exact indicator_of_notMem (fun hc => hw ((joinHeights_mem_posIncr_iff h).1 hc).2.1) _
    rw [indicator_of_mem hw]
    by_cases hlt : ∀ i, w i < B
    · have hmem : joinHeights h w z ∈ posIncr N := by
        refine (joinHeights_mem_posIncr_iff h).2 ⟨hz, hw, fun i j => (hlt i).trans_le ?_⟩
        have hK : 0 < K := by have := j.isLt; omega
        rw [hB, lowHeight, dif_pos hK]
        exact hz.1.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
      rw [indicator_of_mem hmem, hprod, hzk, mul_assoc]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (mem_Iio.2 (hlt i)) _).symm
    · push Not at hlt
      obtain ⟨i, hi⟩ := hlt
      have h0 : ∏ i, fB (w i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem (by simpa using hi) _)
      rw [h0, zero_mul]
      rcases Nat.eq_zero_or_pos K with hK | hK
      · have hR' := hR.resolve_left (by omega)
        have hBR : B = R := by rw [hB, lowHeight, dif_neg (by omega)]
        by_cases hc : joinHeights h w z ∈ posIncr N
        · rw [indicator_of_mem hc, hprod,
            Finset.prod_eq_zero (Finset.mem_univ i) (hR' _ (hBR ▸ hi)), zero_mul, zero_mul]
        · exact indicator_of_notMem hc _
      · refine indicator_of_notMem (fun hc => ?_) _
        have := ((joinHeights_mem_posIncr_iff h).1 hc).2.2 i ⟨0, hK⟩
        rw [hB, lowHeight, dif_pos hK] at hi
        linarith
  simp_rw [hpt]
  rw [lintegral_mul_const _ ((measurable_prod_apply hfBm q).indicator (measurableSet_posIncr q)),
    lintegral_indicator (measurableSet_posIncr q), setLIntegral_posIncr_pow hfBm
      (fun x hx => by
        rw [hfB, indicator_apply]; split_ifs
        exacts [hf0 x hx, rfl]) (hM ▸ hfin B), hM]
  ring

/-! ### Diversified sampling of a law with a uniform ranked tree -/

section Bind

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
  [Nonempty κ]

theorem measurable_mul_tree {g : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞} (hg : Measurable g)
    {H : TimeTree ι → ℝ≥0∞} (hH : Measurable H) (r : RankedTree ι) :
    Measurable fun x => g x * H (treeOfHeights (fun _ => 0) r x) :=
  hg.mul (hH.comp (measurable_treeOfHeights _ r))

theorem measurable_mul_rootTree {D : (Fin (Fintype.card ι - 2) → ℝ) → ℝ≥0∞} (hD : Measurable D)
    {H : TimeTree ι → ℝ≥0∞} (hH : Measurable H) (r : RankedTree ι) (A : ℝ) :
    Measurable fun y => D y * H (treeOfHeights (fun _ => 0) r (rootHeights A y)) :=
  hD.mul (hH.comp (measurable_treeOfRootHeights' r A))

/-- An integral against a law whose density depends on positive increasing heights only. -/
theorem lintegral_rankTreeDens_posIncr {g : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞}
    (hg : Measurable g) {H : TimeTree ι → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ t, H t ∂(refMeasure fun _ : ι => (0 : ℝ)).withDensity
        (rankTreeDens fun _ => (posIncr (Fintype.card ι - 1)).indicator g)
      = ∑ r : RankedTrees ι, ∫⁻ x in posIncr (Fintype.card ι - 1),
          g x * H (treeOfHeights (fun _ => 0) r.1 x) := by
  have hG : ∀ r : RankedTree ι, Measurable
      ((fun _ : RankedTree ι => (posIncr (Fintype.card ι - 1)).indicator g) r) :=
    fun _ => hg.indicator (measurableSet_posIncr _)
  have hD := measurable_rankTreeDens hG
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hH, refMeasure, lintegral_sum_measure,
    tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lintegral_map (hD.mul hH) (measurable_treeOfHeights _ r.1)]
  have h1 : ∀ x ∈ validHeights (fun _ : ι => (0 : ℝ)) r.1,
      (rankTreeDens (fun _ => (posIncr (Fintype.card ι - 1)).indicator g) * H)
          (treeOfHeights (fun _ => 0) r.1 x)
        = (posIncr (Fintype.card ι - 1)).indicator
            (fun x => g x * H (treeOfHeights (fun _ => 0) r.1 x)) x := fun x hx => by
    rw [Pi.mul_apply, rankTreeDens_treeOfHeights r hx, indicator_mul_left]
  rw [setLIntegral_congr_fun (measurableSet_validHeights _ r.1) h1,
    setLIntegral_indicator (measurableSet_posIncr _),
    inter_eq_left.2 (posIncr_subset_validHeights r)]

/-- The average of `F` over the ranked trees with heights `z`. -/
noncomputable def avgTree (F : TimeTree ι → ℝ≥0∞) (z : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  ((Fintype.card (RankedTrees ι) : ℕ) : ℝ≥0∞)⁻¹ *
    ∑ r : RankedTrees ι, F (treeOfHeights (fun _ => 0) r.1 z)

theorem measurable_avgTree {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) : Measurable (avgTree F) :=
  measurable_const.mul (Finset.measurable_sum _ fun r _ =>
    hF.comp (measurable_treeOfHeights _ r.1))

theorem avgTree_one (z : Fin (Fintype.card ι - 1) → ℝ) :
    avgTree (ι := ι) (fun _ => 1) z = 1 := by
  have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
  rw [avgTree, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (by simp)]

theorem sum_diversify_avg (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ Fintype.card κ)
    {x : Fin (Fintype.card κ - 1) → ℝ} (hx : x ∈ posIncr (Fintype.card κ - 1))
    {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∑ r : RankedTrees κ, ∫⁻ u, F u ∂diversify ι (treeOfHeights (fun _ => 0) r.1 x)
      = (Fintype.card (RankedTrees κ) : ℝ≥0∞) * avgTree F (keptHeights ι x) := by
  have : Nonempty (RankedTrees κ) := nonempty_rankedTrees
  rw [avgTree, ← sum_diversify hn hm hx hF, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp), one_mul]

/-- **Diversified sampling of a law with a uniform ranked tree**: the sampled tree has a uniform
ranked tree and the highest heights. -/
theorem lintegral_bind_diversify (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ Fintype.card κ)
    {g : (Fin (Fintype.card κ - 1) → ℝ) → ℝ≥0∞} (hg : Measurable g) {F : TimeTree ι → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ u, F u ∂((refMeasure fun _ : κ => (0 : ℝ)).withDensity
        (rankTreeDens fun _ => (posIncr (Fintype.card κ - 1)).indicator g)).bind (diversify ι)
      = ∫⁻ x in posIncr (Fintype.card κ - 1),
          g x * ((Fintype.card (RankedTrees κ) : ℝ≥0∞) * avgTree F (keptHeights ι x)) := by
  have hd := measurable_lintegral_diversify (κ := κ) hF
  rw [Measure.lintegral_bind measurable_diversify.aemeasurable hF.aemeasurable,
    lintegral_rankTreeDens_posIncr hg hd, ← lintegral_finsetSum _ fun r _ =>
      measurable_mul_tree hg hd r.1]
  refine setLIntegral_congr_fun (measurableSet_posIncr _) fun x hx => ?_
  rw [← Finset.mul_sum, sum_diversify_avg hn hm hx hF]

/-- Diversified sampling of such a law keeps its mass. -/
theorem bind_diversify_univ (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ Fintype.card κ)
    {g : (Fin (Fintype.card κ - 1) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (((refMeasure fun _ : κ => (0 : ℝ)).withDensity
        (rankTreeDens fun _ => (posIncr (Fintype.card κ - 1)).indicator g)).bind (diversify ι)) univ
      = ((refMeasure fun _ : κ => (0 : ℝ)).withDensity
          (rankTreeDens fun _ => (posIncr (Fintype.card κ - 1)).indicator g)) univ := by
  rw [← lintegral_one, lintegral_bind_diversify hn hm hg measurable_const, ← lintegral_one,
    lintegral_rankTreeDens_posIncr hg measurable_const]
  simp_rw [avgTree_one, mul_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, lintegral_mul_const _ hg, mul_comm]

theorem keptHeights_eq (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ Fintype.card κ)
    (x : Fin (Fintype.card κ - 1) → ℝ) :
    keptHeights ι x = fun j : Fin (Fintype.card ι - 1) =>
      x ⟨Fintype.card κ - Fintype.card ι + j, by omega⟩ := by
  funext j
  have h : Fintype.card κ - Fintype.card ι + (j : ℕ) < Fintype.card κ - 1 := by omega
  simp only [keptHeights, OrientedRankedTree.extHeights, h, ↓reduceDIte]

theorem topHeight_keptHeights (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ Fintype.card κ)
    (x : Fin (Fintype.card κ - 1) → ℝ) : topHeight (keptHeights ι x) = topHeight x := by
  have h1 : Fintype.card ι - 2 < Fintype.card ι - 1 := by omega
  have h2 : Fintype.card κ - 2 < Fintype.card κ - 1 := by omega
  rw [keptHeights_eq hn hm, topHeight, topHeight, dif_pos h1, dif_pos h2]
  congr 2
  show Fintype.card κ - Fintype.card ι + (Fintype.card ι - 2) = Fintype.card κ - 2
  omega

/-- The density of a law with a uniform ranked tree and ordered heights, after diversified sampling:
the heights that are removed are integrated out. -/
noncomputable def divG (c : ℝ≥0∞) (ψ : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞) (f : ℝ → ℝ≥0∞)
    (q : ℕ) (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  c * (((q ! : ℕ) : ℝ≥0∞)⁻¹ * ((Fintype.card (RankedTrees ι) : ℕ) : ℝ≥0∞)⁻¹) * ψ x *
    (∏ j, f (x j)) * (∫⁻ y in Iio (lowHeight 0 x), f y) ^ q

/-- **Diversified sampling of a law with the density `c/R_m · ψ(top heights) · ∏_j f(x_j)`**. -/
theorem bind_diversify (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ Fintype.card κ)
    {c : ℝ≥0∞} {ψ : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞} (hψ : Measurable ψ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hf0 : ∀ x ≤ 0, f x = 0) (hfin : ∀ B, ∫⁻ y in Iio B, f y ≠ ∞)
    {h : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞} (hh : Measurable h)
    (hhf : ∀ x ∈ posIncr (Fintype.card ι - 1),
      h x = divG c ψ f (Fintype.card κ - Fintype.card ι) x) :
    ((refMeasure fun _ : κ => (0 : ℝ)).withDensity
        (rankTreeDens fun _ => (posIncr (Fintype.card κ - 1)).indicator fun x =>
          c / Fintype.card (RankedTrees κ) * ψ (keptHeights ι x) * ∏ j, f (x j))).bind (diversify ι)
      = (refMeasure fun _ : ι => (0 : ℝ)).withDensity
          (rankTreeDens fun _ => (posIncr (Fintype.card ι - 1)).indicator h) := by
  have : Nonempty (RankedTrees κ) := nonempty_rankedTrees
  have hNK : Fintype.card κ - 1 = (Fintype.card κ - Fintype.card ι) + (Fintype.card ι - 1) := by
    omega
  have hgm : Measurable fun x : Fin (Fintype.card κ - 1) → ℝ =>
      c / Fintype.card (RankedTrees κ) * ψ (keptHeights ι x) * ∏ j, f (x j) :=
    (measurable_const.mul (hψ.comp measurable_keptHeights)).mul (measurable_prod_apply hf _)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_bind_diversify hn hm hgm hF, lintegral_rankTreeDens_posIncr hh hF]
  have hGm : Measurable fun z => c * ψ z * avgTree (ι := ι) F z :=
    (measurable_const.mul hψ).mul (measurable_avgTree hF)
  have hc : ∀ x : Fin (Fintype.card κ - 1) → ℝ,
      c / Fintype.card (RankedTrees κ) * ψ (keptHeights ι x) * (∏ j, f (x j)) *
        ((Fintype.card (RankedTrees κ) : ℝ≥0∞) * avgTree F (keptHeights ι x))
      = (∏ j, f (x j)) * (fun z => c * ψ z * avgTree (ι := ι) F z)
          (fun j => x ⟨Fintype.card κ - Fintype.card ι + j, by omega⟩) := fun x => by
    rw [← keptHeights_eq hn hm]
    have e : c / Fintype.card (RankedTrees κ) * (Fintype.card (RankedTrees κ) : ℝ≥0∞) = c :=
      ENNReal.div_mul_cancel (by simp [Fintype.card_ne_zero]) (by simp)
    calc _ = c / Fintype.card (RankedTrees κ) * (Fintype.card (RankedTrees κ) : ℝ≥0∞) *
          ψ (keptHeights ι x) * (∏ j, f (x j)) * avgTree F (keptHeights ι x) := by ring
      _ = _ := by rw [e]; ring
  simp_rw [hc]
  rw [lintegral_posIncr_marginal hNK hf hf0 (R := 0) hfin (Or.inl (by omega)) hGm,
    ← lintegral_finsetSum _ fun r _ => measurable_mul_tree hh hF r.1]
  refine setLIntegral_congr_fun (measurableSet_posIncr _) fun z hz => ?_
  rw [← Finset.mul_sum, hhf z hz, divG, avgTree]
  ring

/-! ### The root fixed -/

/-- An integral against the prior given the root age. -/
theorem lintegral_sum_rootHeights {D : (Fin (Fintype.card ι - 2) → ℝ) → ℝ≥0∞} (hD : Measurable D)
    (A : ℝ) {H : TimeTree ι → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ t, H t ∂(Measure.sum fun r : RankedTrees ι =>
        ((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).withDensity D).map
          fun y => treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights A y))
      = ∑ r : RankedTrees ι, ∫⁻ y, D y *
          H (treeOfHeights (fun _ => 0) r.1 (rootHeights A y)) := by
  rw [lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hT := measurable_treeOfRootHeights' (ι := ι) r.1 A
  rw [lintegral_map hH hT]
  exact lintegral_withDensity_eq_lintegral_mul _ hD (hH.comp hT)

theorem keptHeights_rootHeights (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ Fintype.card κ)
    (A : ℝ) (y : Fin (Fintype.card κ - 2) → ℝ) :
    keptHeights ι (rootHeights A y)
      = rootHeights A fun j => y ⟨Fintype.card κ - Fintype.card ι + j, by omega⟩ := by
  rw [keptHeights_eq hn hm]
  funext j
  unfold rootHeights
  by_cases hj : (j : ℕ) < Fintype.card ι - 2
  · have h2 : Fintype.card κ - Fintype.card ι + (j : ℕ) < Fintype.card κ - 2 := by omega
    simp only [hj, h2, ↓reduceDIte]
  · have h2 : ¬ Fintype.card κ - Fintype.card ι + (j : ℕ) < Fintype.card κ - 2 := by omega
    simp only [hj, h2, ↓reduceDIte]

end Bind

/-! ### The three laws -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `a! / ((m - n)! R)`, with `n` the number of taxa and `R` the number of ranked trees on them. -/
noncomputable def divConst (ι : Type*) [Fintype ι] [DecidableEq ι] (a m : ℕ) : ℝ≥0∞ :=
  ((a ! : ℕ) : ℝ≥0∞) / (((m - Fintype.card ι)! : ℕ) : ℝ≥0∞) / Fintype.card (RankedTrees ι)

/-- The density of the prior given the origin `T` at positive increasing heights `x` in order of
rank. -/
noncomputable def bdDivG (b d : ℝ) (m : ℕ) (T : ℝ) (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  divConst ι (m - 1) m * (∏ j, bdDepth b d 1 T (x j)) *
    ENNReal.ofReal (bdW b d 1 (lowHeight T x) / bdW b d 1 T) ^ (m - Fintype.card ι)

/-- The density on tree space of the prior given the origin `T`. -/
noncomputable def bdDivDens (b d : ℝ) (m : ℕ) (T : ℝ) : TimeTree ι → ℝ≥0∞ :=
  rankTreeDens fun _ => (posIncr (Fintype.card ι - 1)).indicator (bdDivG b d m T)

/-- **The birth-death prior under diversified sampling, given the time of origin `T`**: `m` species
at the present, of which one is taken from each of the clades that the oldest branchings cut. -/
@[cites hohna2011
  "the density of the branching times under diversified taxon sampling"
  "here on labelled time-trees, normalised, given the numbers of species and of taxa"]
noncomputable def bdDivPrior [Nonempty ι] (b d : ℝ) (m : ℕ) (T : ℝ) : Measure (TimeTree ι) :=
  (refMeasure fun _ : ι => (0 : ℝ)).withDensity (bdDivDens b d m T)

/-- The density of the heights `y` below the root in the prior given the root age `A`. -/
noncomputable def bdDivRootDens (b d : ℝ) (m : ℕ) (A : ℝ) :
    (Fin (Fintype.card ι - 2) → ℝ) → ℝ≥0∞ :=
  (posIncr _).indicator fun y => divConst ι (m - 2) m * (∏ j, bdDepth b d 1 A (y j)) *
    ENNReal.ofReal (bdW b d 1 (lowHeight A y) / bdW b d 1 A) ^ (m - Fintype.card ι)

/-- **The birth-death prior under diversified sampling, given the root age `A`**. -/
@[cites hohna2011
  "the density of the branching times under diversified taxon sampling"
  "here on labelled time-trees, normalised, given the root age and the numbers of species and of \
  taxa"]
noncomputable def bdDivRootPrior [Nonempty ι] (b d : ℝ) (m : ℕ) (A : ℝ) : Measure (TimeTree ι) :=
  Measure.sum fun r : RankedTrees ι =>
    ((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).withDensity
      (bdDivRootDens (ι := ι) b d m A)).map
      fun y => treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights A y)

/-- The density of the prior given the numbers of species and of taxa, at positive increasing
heights `x` in order of rank. -/
noncomputable def bdDivTaxaG (b d : ℝ) (m : ℕ) (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  divConst ι m m *
    ENNReal.ofReal ((bdWInf b d 1 - bdW b d 1 (topHeight x)) / bdWInf b d 1 ^ m) *
      (∏ j, ENNReal.ofReal (bdF' b d 1 (x j) / bdF b d 1 (x j) ^ 2)) *
        ENNReal.ofReal (bdW b d 1 (lowHeight 0 x)) ^ (m - Fintype.card ι)

/-- The density on tree space of the prior given the numbers of species and of taxa. -/
noncomputable def bdDivTaxaDens (b d : ℝ) (m : ℕ) : TimeTree ι → ℝ≥0∞ :=
  rankTreeDens fun _ => (posIncr (Fintype.card ι - 1)).indicator (bdDivTaxaG b d m)

/-- **The birth-death prior under diversified sampling, given the numbers of species `m` and of
taxa only**, the time of origin integrated out as in `bdTaxaPrior`. -/
@[cites hohna2011 gernhard2008
  "diversified taxon sampling, with the improper uniform prior on the time of origin"]
noncomputable def bdDivTaxaPrior [Nonempty ι] (b d : ℝ) (m : ℕ) : Measure (TimeTree ι) :=
  (refMeasure fun _ : ι => (0 : ℝ)).withDensity (bdDivTaxaDens b d m)

variable {b d : ℝ}

theorem measurable_bdW (b d ρ : ℝ) : Measurable (bdW b d ρ) :=
  measurable_const.sub (measurable_const.div (continuous_bdF b d ρ).measurable)

theorem measurable_bdDivG (m : ℕ) (T : ℝ) : Measurable (bdDivG (ι := ι) b d m T) :=
  (measurable_const.mul (measurable_prod_apply (measurable_bdDepth b d 1 T) _)).mul
    ((ENNReal.measurable_ofReal.comp (((measurable_bdW b d 1).comp
      (measurable_lowHeight T)).div_const _)).pow_const _)

theorem measurable_bdDivDens (m : ℕ) (T : ℝ) : Measurable (bdDivDens (ι := ι) b d m T) :=
  measurable_rankTreeDens fun _ => (measurable_bdDivG m T).indicator (measurableSet_posIncr _)

theorem measurable_bdDivRootDens (m : ℕ) (A : ℝ) : Measurable (bdDivRootDens (ι := ι) b d m A) :=
  ((measurable_const.mul (measurable_prod_apply (measurable_bdDepth b d 1 A) _)).mul
    ((ENNReal.measurable_ofReal.comp (((measurable_bdW b d 1).comp
      (measurable_lowHeight A)).div_const _)).pow_const _)).indicator (measurableSet_posIncr _)

/-- The density `W'` of the depth of a node, on `(0, ∞)`. -/
noncomputable def bdWd (b d : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioi 0).indicator fun y => ENNReal.ofReal (bdF' b d 1 y / bdF b d 1 y ^ 2)

theorem measurable_bdWd : Measurable (bdWd b d) :=
  (ENNReal.measurable_ofReal.comp ((continuous_bdF' b d 1).measurable.div
    ((continuous_bdF b d 1).measurable.pow_const 2))).indicator measurableSet_Ioi

theorem measurable_bdDivTaxaG (m : ℕ) : Measurable (bdDivTaxaG (ι := ι) b d m) :=
  ((measurable_const.mul (ENNReal.measurable_ofReal.comp ((measurable_const.sub
    ((measurable_bdW b d 1).comp measurable_topHeight)).div_const _))).mul
      (measurable_prod_apply (ENNReal.measurable_ofReal.comp ((continuous_bdF' b d 1).measurable.div
        ((continuous_bdF b d 1).measurable.pow_const 2))) _)).mul
    ((ENNReal.measurable_ofReal.comp ((measurable_bdW b d 1).comp
      (measurable_lowHeight 0))).pow_const _)

theorem measurable_bdDivTaxaDens (m : ℕ) : Measurable (bdDivTaxaDens (ι := ι) b d m) :=
  measurable_rankTreeDens fun _ => (measurable_bdDivTaxaG m).indicator (measurableSet_posIncr _)

theorem bdWd_of_pos {y : ℝ} (hy : 0 < y) :
    bdWd b d y = ENNReal.ofReal (bdF' b d 1 y / bdF b d 1 y ^ 2) :=
  indicator_of_mem (mem_Ioi.2 hy) _

theorem bdWd_of_nonpos {y : ℝ} (hy : y ≤ 0) : bdWd b d y = 0 :=
  indicator_of_notMem (fun h => absurd (mem_Ioi.1 h) (not_lt.2 hy)) _

/-- The mass of `W'` below `B` is `W(B)`. -/
theorem setLIntegral_bdWd (hb : 0 < b) {B : ℝ} (hB : 0 < B) :
    ∫⁻ y in Iio B, bdWd b d y = ENNReal.ofReal (bdW b d 1 B) := by
  have hρb : 0 < 1 * b := by simpa using hb
  have hW := bdW_pos (d := d) hρb hB
  have h : ∀ y, (Iio B).indicator (bdWd b d) y
      = ENNReal.ofReal (bdW b d 1 B) * bdDepth b d 1 B y := by
    intro y
    unfold bdDepth bdWd
    by_cases hy : y ∈ Ioo 0 B
    · rw [indicator_of_mem (mem_Iio.2 hy.2), indicator_of_mem (mem_Ioi.2 hy.1),
        indicator_of_mem hy, ← ENNReal.ofReal_mul hW.le]
      congr 1
      show _ = bdW b d 1 B * (_ / bdW b d 1 B)
      rw [mul_div_cancel₀ _ hW.ne']
    · rw [indicator_of_notMem hy, mul_zero]
      simp only [indicator_apply, mem_Iio, mem_Ioi]
      split_ifs with h1 h2
      · exact absurd ⟨h2, h1⟩ hy
      · rfl
      · rfl
  rw [← lintegral_indicator measurableSet_Iio, lintegral_congr h,
    lintegral_const_mul _ (measurable_bdDepth _ _ _ _), lintegral_bdDepth hρb hB, mul_one]

theorem bdDepth_eq_bdWd (hb : 0 < b) {T y : ℝ} (hT : 0 < T) (hy : y < T) :
    bdDepth b d 1 T y = ENNReal.ofReal (bdW b d 1 T)⁻¹ * bdWd b d y := by
  have hW := bdW_pos (d := d) (by simpa using hb : 0 < 1 * b) hT
  unfold bdDepth bdWd
  by_cases h0 : 0 < y
  · rw [indicator_of_mem (show y ∈ Ioo 0 T from ⟨h0, hy⟩), indicator_of_mem (mem_Ioi.2 h0),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hW.le)]
    congr 1
    show _ / bdW b d 1 T = _
    rw [div_eq_inv_mul]
  · rw [indicator_of_notMem (fun h : y ∈ Ioo 0 T => h0 h.1),
      indicator_of_notMem (by simpa using h0), mul_zero]

/-- The mass of the node depth conditioned to be below `T`, below `B ≤ T`: `W(B) / W(T)`. -/
theorem setLIntegral_bdDepth (hb : 0 < b) {B T : ℝ} (hB : 0 < B) (hBT : B ≤ T) :
    ∫⁻ y in Iio B, bdDepth b d 1 T y = ENNReal.ofReal (bdW b d 1 B / bdW b d 1 T) := by
  have hT := hB.trans_le hBT
  have hW := bdW_pos (d := d) (by simpa using hb : 0 < 1 * b) hT
  rw [setLIntegral_congr_fun measurableSet_Iio fun y hy =>
    bdDepth_eq_bdWd hb hT (lt_of_lt_of_le hy hBT), lintegral_const_mul _ measurable_bdWd,
    setLIntegral_bdWd hb hB, ← ENNReal.ofReal_mul (inv_nonneg.2 hW.le), div_eq_inv_mul]

section Push

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Nonempty ι]

theorem setLIntegral_bdDepth_ne_top (hb : 0 < b) {T : ℝ} (hT : 0 < T) (B : ℝ) :
    ∫⁻ y in Iio B, bdDepth b d 1 T y ≠ ∞ :=
  ((setLIntegral_le_lintegral _ _).trans_lt (by
    rw [lintegral_bdDepth (by simpa using hb) hT]; exact ENNReal.one_lt_top)).ne

/-- **The prior given the origin is the law of the sampled tree**: `card κ` species at the present
on the birth-death tree given the origin, every species in it, and diversified sampling. -/
theorem bdPrior_bind_diversify (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ Fintype.card κ)
    (hb : 0 < b) {T : ℝ} (hT : 0 < T) :
    (bdPrior (ι := κ) b d 1 T).bind (diversify ι) = bdDivPrior (ι := ι) b d (Fintype.card κ) T := by
  have h := bind_diversify (ι := ι) (κ := κ) hn hm
    (c := (((Fintype.card κ - 1)! : ℕ) : ℝ≥0∞)) (ψ := fun _ => 1) measurable_const
    (measurable_bdDepth b d 1 T) (fun _ hx => bdDepth_of_nonpos hx)
    (setLIntegral_bdDepth_ne_top hb hT) (measurable_bdDivG (b := b) (d := d) (Fintype.card κ) T)
    (fun x hx => ?_)
  · simp only [mul_one] at h
    exact h
  · have hK : 0 < Fintype.card ι - 1 := by omega
    have hlow : ∀ R, lowHeight R x = x ⟨0, hK⟩ := fun R => by rw [lowHeight, dif_pos hK]
    unfold bdDivG divG divConst
    rw [hlow, hlow]
    by_cases hx0 : x ⟨0, hK⟩ < T
    · rw [setLIntegral_bdDepth hb (hx.2 _) hx0.le]
      simp only [div_eq_mul_inv]
      ring
    · rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hK⟩ : Fin _)) (bdDepth_of_ge (not_lt.1 hx0))]
      simp

/-- **The prior given the numbers of species and of taxa is the law of the sampled tree**. -/
theorem bdTaxaPrior_bind_diversify (hn : 2 ≤ Fintype.card ι)
    (hm : Fintype.card ι ≤ Fintype.card κ) (hb : 0 < b) :
    (bdTaxaPrior (ι := κ) b d 1).bind (diversify ι)
      = bdDivTaxaPrior (ι := ι) b d (Fintype.card κ) := by
  have hρb : 0 < 1 * b := by simpa using hb
  have h := bind_diversify (ι := ι) (κ := κ) hn hm
    (c := (((Fintype.card κ)! : ℕ) : ℝ≥0∞))
    (ψ := fun z => ENNReal.ofReal ((bdWInf b d 1 - bdW b d 1 (topHeight z)) /
      bdWInf b d 1 ^ Fintype.card κ))
    (ENNReal.measurable_ofReal.comp ((measurable_const.sub
      ((measurable_bdW b d 1).comp measurable_topHeight)).div_const _))
    (measurable_bdWd (b := b) (d := d)) (fun _ hx => bdWd_of_nonpos hx)
    (fun B => ?_) (measurable_bdDivTaxaG (b := b) (d := d) (Fintype.card κ)) (fun x hx => ?_)
  · rw [bdTaxaPrior_eq_withDensity (hn.trans hm) hρb, bdDivTaxaPrior, bdDivTaxaDens, ← h]
    congr 2
    unfold bdTaxaDens
    congr 1
    funext _ x
    unfold bdTaxaG
    by_cases hx : x ∈ posIncr (Fintype.card κ - 1)
    · rw [indicator_of_mem hx, indicator_of_mem hx, topHeight_keptHeights hn hm]
      congr 1
      exact Finset.prod_congr rfl fun j _ => (bdWd_of_pos (hx.2 j)).symm
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  · rcases le_or_gt B 0 with hB | hB
    · rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Iio fun y hy =>
        bdWd_of_nonpos (lt_of_lt_of_le hy hB).le]
      simp
    · rw [setLIntegral_bdWd hb hB]; exact ENNReal.ofReal_ne_top
  · have hK : 0 < Fintype.card ι - 1 := by omega
    have hlow : lowHeight 0 x = x ⟨0, hK⟩ := by rw [lowHeight, dif_pos hK]
    have hp : ∏ j, bdWd b d (x j)
        = ∏ j, ENNReal.ofReal (bdF' b d 1 (x j) / bdF b d 1 (x j) ^ 2) :=
      Finset.prod_congr rfl fun j _ => bdWd_of_pos (hx.2 j)
    unfold bdDivTaxaG divG divConst
    rw [hlow, setLIntegral_bdWd hb (hx.2 _), hp]
    simp only [div_eq_mul_inv]
    ring

/-- **The prior given the root age is the law of the sampled tree**. -/
theorem bdRootPrior_bind_diversify (hn : 2 ≤ Fintype.card ι)
    (hm : Fintype.card ι ≤ Fintype.card κ) (hb : 0 < b) {A : ℝ} (hA : 0 < A) :
    (bdRootPrior (ι := κ) b d 1 A).bind (diversify ι)
      = bdDivRootPrior (ι := ι) b d (Fintype.card κ) A := by
  have : Nonempty (RankedTrees κ) := nonempty_rankedTrees
  have hρb : 0 < 1 * b := by simpa using hb
  have hNK : Fintype.card κ - 2 = (Fintype.card κ - Fintype.card ι) + (Fintype.card ι - 2) := by
    omega
  set f := bdDepth b d 1 A with hf
  have hfm : Measurable f := measurable_bdDepth b d 1 A
  have hfA : ∀ x, A ≤ x → f x = 0 := fun _ hx => bdDepth_of_ge hx
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hd := measurable_lintegral_diversify (κ := κ) hF
  have hDm := measurable_bdDivRootDens (ι := ι) (b := b) (d := d) (Fintype.card κ) A
  rw [Measure.lintegral_bind measurable_diversify.aemeasurable hF.aemeasurable, bdRootPrior,
    rootIidPrior, lintegral_sum_rootHeights (measurable_rootDens hfm) A hd, bdDivRootPrior,
    lintegral_sum_rootHeights hDm A hF,
    ← lintegral_finsetSum _ fun r _ => measurable_mul_rootTree
      (measurable_rootDens hfm) hd r.1 A,
    ← lintegral_finsetSum _ fun r _ => measurable_mul_rootTree hDm hF r.1 A]
  have hrm : Measurable fun z : Fin (Fintype.card ι - 2) → ℝ => rootHeights (ι := ι) A z :=
    measurable_rootHeights.comp (measurable_const.prodMk measurable_id)
  have hGm : Measurable fun z : Fin (Fintype.card ι - 2) → ℝ =>
      (((Fintype.card κ - 2)! : ℕ) : ℝ≥0∞) * avgTree (ι := ι) F (rootHeights A z) :=
    measurable_const.mul ((measurable_avgTree hF).comp hrm)
  have hL : ∀ y : Fin (Fintype.card κ - 2) → ℝ, ∑ r : RankedTrees κ, rootDens (ι := κ) f y *
      (∫⁻ u, F u ∂diversify ι (treeOfHeights (fun _ => 0) r.1 (rootHeights A y)))
        = (posIncr _).indicator (fun y => (∏ j, f (y j)) *
          (fun z => (((Fintype.card κ - 2)! : ℕ) : ℝ≥0∞) * avgTree (ι := ι) F (rootHeights A z))
            (fun j => y ⟨Fintype.card κ - Fintype.card ι + j, by omega⟩)) y := by
    intro y
    rw [← Finset.mul_sum]
    by_cases h0 : rootDens (ι := κ) f y = 0
    · rw [h0, zero_mul]
      by_cases hy : y ∈ posIncr (Fintype.card κ - 2)
      · rw [indicator_of_mem hy]
        rw [rootDens, indicator_of_mem hy, mul_eq_zero] at h0
        rcases h0 with h0 | h0
        · exfalso
          rw [rootConst, ENNReal.div_eq_zero_iff] at h0
          rcases h0 with h0 | h0
          · exact Nat.factorial_ne_zero _ (by exact_mod_cast h0)
          · simp at h0
        · rw [h0, zero_mul]
      · rw [indicator_of_notMem hy]
    · obtain ⟨hy, hyA⟩ := mem_of_rootDens_ne_zero hfA h0
      rw [sum_diversify_avg hn hm (rootHeights_mem_posIncr hA hy hyA) hF,
        keptHeights_rootHeights hn hm, indicator_of_mem hy, rootDens, indicator_of_mem hy,
        rootConst]
      have e : (((Fintype.card κ - 2)! : ℕ) : ℝ≥0∞) / Fintype.card (RankedTrees κ) *
          (Fintype.card (RankedTrees κ) : ℝ≥0∞) = (((Fintype.card κ - 2)! : ℕ) : ℝ≥0∞) :=
        ENNReal.div_mul_cancel (by simp [Fintype.card_ne_zero]) (by simp)
      have e2 : ∀ a p v u : ℝ≥0∞, a * p * (u * v) = a * u * p * v := fun _ _ _ _ => by ring
      rw [e2, e]
      ring
  rw [lintegral_congr hL, lintegral_indicator (measurableSet_posIncr _),
    lintegral_posIncr_marginal hNK hfm (fun _ hx => bdDepth_of_nonpos hx) (R := A)
      (setLIntegral_bdDepth_ne_top hb hA) (Or.inr hfA) hGm,
    ← lintegral_indicator (measurableSet_posIncr _)]
  refine lintegral_congr fun z => ?_
  rw [← Finset.mul_sum, bdDivRootDens]
  by_cases hz : z ∈ posIncr (Fintype.card ι - 2)
  swap
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
  rw [indicator_of_mem hz, indicator_of_mem hz]
  by_cases hz0 : 0 < lowHeight A z ∧ lowHeight A z ≤ A
  · rw [setLIntegral_bdDepth hb hz0.1 hz0.2, avgTree, divConst]
    simp only [div_eq_mul_inv]
    ring
  · have hK : 0 < Fintype.card ι - 2 := by
      by_contra hK
      exact hz0 (by rw [lowHeight, dif_neg hK]; exact ⟨hA, le_rfl⟩)
    have hzA : A ≤ z ⟨0, hK⟩ := by
      by_contra hc
      exact hz0 (by rw [lowHeight, dif_pos hK]; exact ⟨hz.2 _, (not_le.1 hc).le⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hK⟩ : Fin _)) (hfA _ hzA)]
    simp

end Push

/-! ### They are probability measures -/

section Prob

variable [Nonempty ι] {m : ℕ}

/-- **The prior given the origin is a probability measure**, for every death rate. -/
theorem isProbabilityMeasure_bdDivPrior (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ m)
    (hb : 0 < b) {T : ℝ} (hT : 0 < T) : IsProbabilityMeasure (bdDivPrior (ι := ι) b d m T) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hP := isProbabilityMeasure_bdPrior (ι := Fin m) (d := d) (by simpa using hb : 0 < 1 * b) hT
  have hm' : Fintype.card ι ≤ Fintype.card (Fin m) := by rwa [Fintype.card_fin]
  have h := bdPrior_bind_diversify (κ := Fin m) (d := d) hn hm' hb hT
  rw [Fintype.card_fin] at h
  constructor
  rw [← h]
  exact (bind_diversify_univ hn hm' (measurable_const.mul
    (measurable_prod_apply (measurable_bdDepth b d 1 T) _))).trans hP.measure_univ

/-- **The prior given the numbers of species and of taxa is a probability measure**, for every
death rate. -/
theorem isProbabilityMeasure_bdDivTaxaPrior (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ m)
    (hb : 0 < b) : IsProbabilityMeasure (bdDivTaxaPrior (ι := ι) b d m) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hρb : 0 < 1 * b := by simpa using hb
  have hP := isProbabilityMeasure_bdTaxaPrior (ι := Fin m) (d := d) hρb
  have hm' : Fintype.card ι ≤ Fintype.card (Fin m) := by rwa [Fintype.card_fin]
  have h := bdTaxaPrior_bind_diversify (κ := Fin m) (d := d) hn hm' hb
  have hw := bdTaxaPrior_eq_withDensity (ι := Fin m) (d := d) (hn.trans hm') hρb
  rw [Fintype.card_fin] at h
  constructor
  rw [← h]
  refine Eq.trans ?_ hP.measure_univ
  rw [hw]
  refine bind_diversify_univ hn hm' ?_
  exact (measurable_const.mul (ENNReal.measurable_ofReal.comp ((measurable_const.sub
    ((measurable_bdW b d 1).comp measurable_topHeight)).div_const _))).mul
      (measurable_prod_apply (ENNReal.measurable_ofReal.comp ((continuous_bdF' b d 1).measurable.div
        ((continuous_bdF b d 1).measurable.pow_const 2))) _)

/-- **The prior given the root age is a probability measure**, for every death rate. -/
theorem isProbabilityMeasure_bdDivRootPrior (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ m)
    (hb : 0 < b) {A : ℝ} (hA : 0 < A) :
    IsProbabilityMeasure (bdDivRootPrior (ι := ι) b d m A) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (RankedTrees (Fin m)) := nonempty_rankedTrees
  have hP := isProbabilityMeasure_bdRootPrior (ι := Fin m) (d := d)
    (by simpa using hb : 0 < 1 * b) hA
  have hm' : Fintype.card ι ≤ Fintype.card (Fin m) := by rwa [Fintype.card_fin]
  have h := bdRootPrior_bind_diversify (κ := Fin m) (d := d) hn hm' hb hA
  rw [Fintype.card_fin] at h
  have hfm := measurable_bdDepth b d 1 A
  have hone : Measurable fun _ : TimeTree ι => (1 : ℝ≥0∞) := measurable_const
  have hd := measurable_lintegral_diversify (κ := Fin m) hone
  constructor
  rw [← h, ← lintegral_one, Measure.lintegral_bind measurable_diversify.aemeasurable
    hone.aemeasurable]
  refine Eq.trans ?_ (lintegral_one.trans hP.measure_univ)
  rw [bdRootPrior, rootIidPrior, lintegral_sum_rootHeights (measurable_rootDens hfm) A hd,
    lintegral_sum_rootHeights (measurable_rootDens hfm) A measurable_const,
    ← lintegral_finsetSum _ fun r _ => measurable_mul_rootTree
      (measurable_rootDens hfm) hd r.1 A,
    ← lintegral_finsetSum (f := fun (_ : RankedTrees (Fin m)) y =>
      rootDens (bdDepth b d 1 A) y * 1) _ fun r _ => (measurable_rootDens hfm).mul measurable_const]
  refine lintegral_congr fun y => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  by_cases h0 : rootDens (ι := Fin m) (bdDepth b d 1 A) y = 0
  · rw [h0, zero_mul, zero_mul]
  · obtain ⟨hy, hyA⟩ := mem_of_rootDens_ne_zero (fun _ hx => bdDepth_of_ge hx) h0
    rw [sum_diversify_avg hn hm' (rootHeights_mem_posIncr hA hy hyA) hone, avgTree_one]
    simp

end Prob

/-! ### Every species sampled -/

section All

variable [Nonempty ι]

/-- **With as many species as taxa, the prior given the origin is the birth-death prior with every
species sampled.** -/
theorem bdDivPrior_card (b d T : ℝ) :
    bdDivPrior (ι := ι) b d (Fintype.card ι) T = bdPrior b d 1 T := by
  unfold bdDivPrior bdPrior iidPrior bdDivDens iidDens
  congr 2
  funext _
  congr 1
  funext x
  simp [bdDivG, divConst, iidConst]

/-- **With as many species as taxa, the prior given the root age is the birth-death prior with every
species sampled.** -/
theorem bdDivRootPrior_card (b d A : ℝ) :
    bdDivRootPrior (ι := ι) b d (Fintype.card ι) A = bdRootPrior b d 1 A := by
  have h : bdDivRootDens (ι := ι) b d (Fintype.card ι) A = rootDens (bdDepth b d 1 A) := by
    unfold bdDivRootDens rootDens
    congr 1
    funext y
    simp [divConst, rootConst]
  rw [bdDivRootPrior, h]
  rfl

/-- **With as many species as taxa, the prior given their number only is the birth-death prior with
every species sampled.** -/
theorem bdDivTaxaPrior_card (hn : 2 ≤ Fintype.card ι) (hb : 0 < b) :
    bdDivTaxaPrior (ι := ι) b d (Fintype.card ι) = bdTaxaPrior b d 1 := by
  rw [bdTaxaPrior_eq_withDensity hn (by simpa using hb), bdDivTaxaPrior]
  congr 1
  unfold bdDivTaxaDens bdTaxaDens
  congr 1
  funext _
  unfold bdTaxaG
  funext x
  congr 1
  funext x
  simp [bdDivTaxaG, divConst, yuleConst]

end All

end PhyloLean
