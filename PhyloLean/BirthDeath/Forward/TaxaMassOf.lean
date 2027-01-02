import PhyloLean.BirthDeath.Forward.TaxaChain
import PhyloLean.BirthDeath.Forward.RootBridge

/-!
# The total mass of the fossilized birth-death density, for functions of age

`2^{n-1}/n! · saMeasureOf T d` is the density of the sampled-ancestor tree of `n` labelled samples and
of their ages `d`, given the origin `T`, without the condition that there is a sample. Here its mass
is summed over the trees, the ages and the number of samples: **it is `1 - p₀(T)`, the probability
of a sample** (`tsum_mass_saMeasureOf`), and given the root age, with the factor `g(R)²` of the two
lineages, **it is `(1 - p₀(R))²`** (`tsum_mass_saRootMeasureOf`). These hold for the rates as
functions of age, from the equations of `p₀` and `g` (`SAProcess`), for `ρ > 0` (#112).

The mass over the trees at given ages is a sum over the orders of the samples in a planar tree
(`saMeasureOf_univ_eq_cppSumOf`); summed over the kinds of the samples each term is the weight of a
chain (`sum_cppWOf`, `sum_derivative_cppWOf`), and the `n!` orders have one integral, which cancels
the `n!` of the labels. The sum over `n` is that of `TaxaChain`.

| Theorem | Statement |
|---|---|
| `sum_cppWOf`, `sum_derivative_cppWOf` | the weight of an order, summed over the kinds of the samples, is the weight of the chain of the ages; its derivative, that with a gap marked |
| `ae_distinct_bdsTipRef`, `ae_ages` | almost surely the ages before the present are distinct, and below `T` |
| `orientConst_mul_lintegral_saMeasureOf`, `orientConst_mul_lintegral_saRootMeasureOf` | the mass of `n` taxa |
| `tsum_mass_saMeasureOf` | **given the origin the masses sum to `1 - p₀(T)`** |
| `tsum_mass_saRootMeasureOf` | **given the root age they sum to `(1 - p₀(R))²`** |
-/

open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lamF muF psiF p0 g u : ℝ → ℝ} {rho rem T : ℝ}

/-! ### The weight of an ordering, summed over the kinds of the samples -/

theorem cppWOf_cons_ofFn {n : ℕ} (x : ℝ × Bool) (G : Fin (n + 1) → ℝ × Bool) :
    cppWOf psiF p0 g u rho rem (x :: List.ofFn G)
      = C (cppItemOf psiF p0 g rho rem x) * cppGapOf u x (G 0) *
          cppWOf psiF p0 g u rho rem (List.ofFn G) := by
  rw [List.ofFn_succ, cppWOf_cons_cons]

section Kinds

variable (hu : MonotoneOn u (Ici 0)) (hr1 : rem ≤ 1)
  (hpsi : ∀ x ∈ Icc 0 T, 0 ≤ psiF x) (htip : ∀ x ∈ Icc 0 T, 0 ≤ saTipOf psiF p0 g rho rem x)
include hu hr1 hpsi htip

/-- One sample and its right neighbour: the sum over the two kinds is `taxaKer`. -/
theorem sum_item_gap {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) (b' : Bool) :
    ∑ b : Bool, ENNReal.ofReal (cppItemOf psiF p0 g rho rem (x, b) *
        (cppGapOf u (x, b) (y, b')).eval (u T)) = taxaKer psiF p0 g u rho rem T x y := by
  have h1 : y < x ∧ 0 < x ↔ y < x := ⟨fun h => h.1, fun h => ⟨h, hy.1.trans_lt h⟩⟩
  rw [Fintype.sum_bool, add_comm]
  unfold taxaKer
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [cppItemOf, cppGapOf, Bool.false_eq_true, ↓reduceIte, eval_sub, eval_X, eval_C]
    rw [ENNReal.ofReal_mul (htip x hx)]
  · simp only [cppItemOf, cppGapOf, ↓reduceIte, h1]
    split_ifs <;> simp

theorem cppWOf_nonneg' {n : ℕ} {z : Fin (n + 1) → ℝ} (hz : ∀ k, z k ∈ Icc 0 T)
    (b : Fin (n + 1) → Bool) :
    0 ≤ (cppWOf psiF p0 g u rho rem (List.ofFn fun k => (z k, b k))).eval (u T) :=
  cppWOf_eval_nonneg hu _ (fun k => cppItemOf_nonneg hr1 (hpsi _ (hz k)) (htip _ (hz k)) _)
    (fun k => (hz k).1) (fun k => (hz k).2)

/-- **The weights of an ordering sum over the kinds to the weight of the chain of the ages.** -/
theorem sum_cppWOf {n : ℕ} : ∀ {z : Fin (n + 1) → ℝ}, (∀ k, z k ∈ Icc 0 T) →
    ∑ b : Fin (n + 1) → Bool,
        ENNReal.ofReal ((cppWOf psiF p0 g u rho rem (List.ofFn fun k => (z k, b k))).eval (u T))
      = chainWeight (taxaKer psiF p0 g u rho rem T)
          (fun x => ENNReal.ofReal (saTipOf psiF p0 g rho rem x)) n z := by
  induction n with
  | zero =>
    intro z _
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    simp [cppWOf, cppItemOf, chainWeight]
  | succ n ih =>
    intro z hz
    have hz' : ∀ k, Fin.tail z k ∈ Icc 0 T := fun k => hz k.succ
    rw [← (Fin.consEquiv fun _ : Fin (n + 2) => Bool).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm, chainWeight_succ, ← ih hz', Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ∀ b0 : Bool, (List.ofFn fun k : Fin (n + 2) =>
        (z k, (Fin.consEquiv fun _ : Fin (n + 2) => Bool) (b0, b) k))
        = (z 0, b0) :: List.ofFn fun k => (Fin.tail z k, b k) := fun b0 => by
      rw [List.ofFn_succ]; rfl
    rw [← sum_item_gap hu hr1 hpsi htip (hz 0) (hz 1) (b 0), Finset.sum_mul]
    refine Finset.sum_congr rfl fun b0 _ => ?_
    rw [e, cppWOf_cons_ofFn, eval_mul, eval_mul, eval_C,
      ENNReal.ofReal_mul' (cppWOf_nonneg' hu hr1 hpsi htip hz' b)]
    rfl

/-- **The derivatives of the weights of an ordering sum over the kinds to the weight of the chain
with a free gap marked.** -/
theorem sum_derivative_cppWOf {n : ℕ} : ∀ {z : Fin (n + 1) → ℝ}, (∀ k, z k ∈ Icc 0 T) →
    ∑ b : Fin (n + 1) → Bool, ENNReal.ofReal ((derivative
        (cppWOf psiF p0 g u rho rem (List.ofFn fun k => (z k, b k)))).eval (u T))
      = chainWeightMark (taxaKer psiF p0 g u rho rem T)
          (fun x => ENNReal.ofReal (saTipOf psiF p0 g rho rem x)) n z := by
  induction n with
  | zero =>
    intro z _
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    simp [cppWOf, chainWeightMark]
  | succ n ih =>
    intro z hz
    have hz' : ∀ k, Fin.tail z k ∈ Icc 0 T := fun k => hz k.succ
    rw [← (Fin.consEquiv fun _ : Fin (n + 2) => Bool).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm, chainWeightMark_succ, ← ih hz', ← sum_cppWOf hu hr1 hpsi htip hz',
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ∀ b0 : Bool, (List.ofFn fun k : Fin (n + 2) =>
        (z k, (Fin.consEquiv fun _ : Fin (n + 2) => Bool) (b0, b) k))
        = (z 0, b0) :: List.ofFn fun k => (Fin.tail z k, b k) := fun b0 => by
      rw [List.ofFn_succ]; rfl
    set W := cppWOf psiF p0 g u rho rem (List.ofFn fun k => (Fin.tail z k, b k)) with hW
    have hW0 : 0 ≤ W.eval (u T) := cppWOf_nonneg' hu hr1 hpsi htip hz' b
    have hW1 : 0 ≤ (derivative W).eval (u T) := eval_derivative_cppWOf_nonneg hu _
      (fun k => cppItemOf_nonneg hr1 (hpsi _ (hz' k)) (htip _ (hz' k)) _)
      (fun k => (hz' k).1) (fun k => (hz' k).2)
    have hg : ∀ b0 : Bool, derivative (cppGapOf u (z 0, b0) (Fin.tail z 0, b 0))
        = C (if b0 then 0 else 1) := fun b0 => by
      unfold cppGapOf; split_ifs <;> simp_all
    have hi : ∀ b0 : Bool, 0 ≤ cppItemOf psiF p0 g rho rem (z 0, b0) := fun b0 =>
      cppItemOf_nonneg hr1 (hpsi _ (hz 0)) (htip _ (hz 0)) _
    have hgap : ∀ b0 : Bool, 0 ≤ (cppGapOf u (z 0, b0) (Fin.tail z 0, b 0)).eval (u T) := fun b0 =>
      cppGapOf_eval_nonneg hu (hz 0).1 (hz 0).2 (hz' 0).2
    have e2 : ∀ b0 : Bool, ENNReal.ofReal ((derivative (cppWOf psiF p0 g u rho rem
        (List.ofFn fun k : Fin (n + 2) =>
          (z k, (Fin.consEquiv fun _ : Fin (n + 2) => Bool) (b0, b) k)))).eval (u T))
        = ENNReal.ofReal (if b0 then 0 else saTipOf psiF p0 g rho rem (z 0)) *
            ENNReal.ofReal (W.eval (u T))
          + ENNReal.ofReal (cppItemOf psiF p0 g rho rem (z 0, b0) *
              (cppGapOf u (z 0, b0) (Fin.tail z 0, b 0)).eval (u T)) *
            ENNReal.ofReal ((derivative W).eval (u T)) := by
      intro b0
      have ht0 : 0 ≤ (if b0 then 0 else saTipOf psiF p0 g rho rem (z 0)) := by
        split_ifs
        · exact le_rfl
        · exact htip _ (hz 0)
      rw [e, cppWOf_cons_ofFn, ← hW, ← ENNReal.ofReal_mul ht0,
        ← ENNReal.ofReal_mul (mul_nonneg (hi b0) (hgap b0)), ← ENNReal.ofReal_add
          (mul_nonneg ht0 hW0) (mul_nonneg (mul_nonneg (hi b0) (hgap b0)) hW1)]
      congr 1
      rw [derivative_mul, derivative_C_mul, hg b0]
      simp only [eval_add, eval_mul, eval_C]
      cases b0 <;> simp [cppItemOf]
    rw [Finset.sum_congr rfl fun b0 _ => e2 b0, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, sum_item_gap hu hr1 hpsi htip (hz 0) (hz' 0) (b 0)]
    congr 1
    rw [Fintype.sum_bool]; simp

end Kinds

/-! ### Ages that do not tie -/

section Ages

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bdsTipRef_singleton {x : ℝ} (hx : x ≠ 0) : bdsTipRef {x} = 0 := by
  unfold bdsTipRef
  rw [add_apply, Measure.restrict_apply (measurableSet_singleton x),
    Measure.dirac_apply' _ (measurableSet_singleton x),
    indicator_of_notMem (by simpa using hx.symm), zero_add]
  exact measure_mono_null inter_subset_left Real.volume_singleton

/-- **Almost surely the ages before the present are distinct.** -/
theorem ae_distinct_bdsTipRef :
    ∀ᵐ d ∂Measure.pi fun _ : ι => bdsTipRef, ∀ i j, d i = d j → d i ≠ 0 → i = j := by
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ _ => hij
  have hS : MeasurableSet {d : ι → ℝ | d i = d j ∧ d i ≠ 0} :=
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).inter
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl
  have h0 : (Measure.pi fun _ : ι => bdsTipRef) {d : ι → ℝ | d i = d j ∧ d i ≠ 0} = 0 := by
    have hm := measurable_one.indicator (β := ℝ≥0∞) hS
    rw [← lintegral_indicator_one hS, lintegral_eq_lmarginal_univ (fun _ => 0),
      lmarginal_erase' _ hm (Finset.mem_univ i)]
    have e : (fun d : ι → ℝ => ∫⁻ x, {d : ι → ℝ | d i = d j ∧ d i ≠ 0}.indicator
        (1 : (ι → ℝ) → ℝ≥0∞) (Function.update d i x) ∂bdsTipRef) = fun _ => 0 := by
      funext d
      have e1 : (fun x => {d : ι → ℝ | d i = d j ∧ d i ≠ 0}.indicator
          (1 : (ι → ℝ) → ℝ≥0∞) (Function.update d i x)) = {x | x = d j ∧ x ≠ 0}.indicator 1 := by
        funext x
        simp only [indicator, mem_ofPred_eq, Function.update_self,
          Function.update_of_ne (Ne.symm hij), Pi.one_apply]
      have hS1 : MeasurableSet {x : ℝ | x = d j ∧ x ≠ 0} :=
        (measurableSet_singleton (d j)).inter (measurableSet_singleton (0 : ℝ)).compl
      rw [e1, lintegral_indicator_one hS1]
      by_cases hd : d j = 0
      · have : {x : ℝ | x = d j ∧ x ≠ 0} = ∅ := by ext x; simp [hd]
        rw [this, measure_empty]
      · exact measure_mono_null (fun x hx => hx.1) (bdsTipRef_singleton hd)
    rw [e]; simp [lmarginal]
  refine (ae_iff.2 ?_)
  refine measure_mono_null (fun d hd => ?_) h0
  simp only [mem_ofPred_eq, Classical.not_imp] at hd ⊢
  exact ⟨hd.1, hd.2.1⟩

theorem pi_taxaRef (T : ℝ) : Measure.pi (fun _ : ι => taxaRef T)
    = (Measure.pi fun _ : ι => bdsTipRef).restrict (univ.pi fun _ => Icc 0 T) := by
  unfold taxaRef; rw [Measure.restrict_pi_pi]

/-- Almost surely the ages in `[0, T]` are below `T`, and distinct before the present. -/
theorem ae_ages [Nonempty ι] (hT : 0 < T) : ∀ᵐ d ∂Measure.pi fun _ : ι => taxaRef T,
    (∀ i, d i ∈ Icc 0 T) ∧ (∀ i, d i < T) ∧ ∀ i j, d i = d j → d i ≠ 0 → i = j := by
  rw [pi_taxaRef, ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
  filter_upwards [ae_distinct_bdsTipRef (ι := ι), ae_pi_bdsTipRef_ne (ι := ι) hT] with d h1 h2 hd
  have hd' : ∀ i, d i ∈ Icc 0 T := fun i => hd i (mem_univ i)
  exact ⟨hd', fun i => lt_of_le_of_ne (hd' i).2 (h2 i), h1⟩

end Ages

/-! ### The mass of a number of taxa, and its sum -/

section Mass

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (h : SARateFns lamF g) (hp : SAProcess lamF muF psiF p0 g rho) (hu : SAClock lamF g u)
  (hum : Measurable u) (hT : 0 < T) (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1)

/-- The labels of the positions do not matter for the integral over the ages. -/
theorem lintegral_comp_equiv {m : ℕ} (e : Fin (m + 1) ≃ ι) (G : (Fin (m + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ d, G (fun k => d (e k)) ∂Measure.pi (fun _ : ι => taxaRef T)
      = ∫⁻ z, G z ∂Measure.pi (fun _ : Fin (m + 1) => taxaRef T) := by
  rw [← (measurePreserving_piCongrLeft (fun _ : ι => taxaRef T) e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun z => congrArg G (funext fun k => ?_)
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e z k

/-- From a sum over the labellings of the positions to one integral. -/
theorem orientConst_mul_lintegral_of_sum {Z : (ι → ℝ) → ℝ≥0∞} {a : ℝ≥0∞} (ha : a ≠ ∞)
    {G : (Fin (Fintype.card ι - 1 + 1) → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hZ : ∀ᵐ d ∂Measure.pi fun _ : ι => taxaRef T, 2 ^ (Fintype.card ι - 1) * Z d
      = a * ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι, G fun k => d (e k)) :
    orientConst ι * ∫⁻ d, Z d ∂Measure.pi (fun _ : ι => taxaRef T)
      = a * ∫⁻ z, G z ∂Measure.pi (fun _ : Fin (Fintype.card ι - 1 + 1) => taxaRef T) := by
  have hcard : Fintype.card (Fin (Fintype.card ι - 1 + 1) ≃ ι) = (Fintype.card ι).factorial := by
    have hn : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hn])), Fintype.card_fin, hn]
  have hm : ∀ e : Fin (Fintype.card ι - 1 + 1) ≃ ι, Measurable fun d : ι → ℝ =>
      G fun k => d (e k) := fun e =>
    hG.comp (measurable_pi_iff.2 fun k => measurable_pi_apply (e k))
  rw [orientConst, div_eq_mul_inv, mul_comm (2 ^ _ : ℝ≥0∞), mul_assoc,
    ← lintegral_const_mul' _ _ (by simp), lintegral_congr_ae hZ, lintegral_const_mul' _ _ ha,
    lintegral_finsetSum _ fun e _ => hm e, Finset.sum_congr rfl fun e _ => lintegral_comp_equiv e G,
    Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_left_comm a, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

include h hp hu hum hT hr0 hr1

/-- **The mass of `n` taxa given the origin**: `2^{n-1}/n! ∫ Z_T(d)` is `g(T)` times the integral of
the chains of `n` samples. -/
theorem orientConst_mul_lintegral_saMeasureOf :
    orientConst ι * ∫⁻ d, saMeasureOf lamF psiF p0 g rho rem T d univ
        ∂Measure.pi (fun _ : ι => taxaRef T)
      = ENNReal.ofReal (g T) * ∫⁻ x, chainIter (taxaKer psiF p0 g u rho rem T) (taxaRef T)
          (fun x => ENNReal.ofReal (saTipOf psiF p0 g rho rem x)) (Fintype.card ι - 1) x
            ∂taxaRef T := by
  have hk := measurable_taxaKer (rem := rem) (T := T) h hp hum
  have hf := (SAProcess.measurable_tip (rem := rem) h hp).ennreal_ofReal
  have hmono := hu.monotoneOn h
  have hpsi : ∀ x ∈ Icc 0 T, 0 ≤ psiF x := fun x hx => hp.psi_nonneg x hx.1
  have htip : ∀ x ∈ Icc 0 T, 0 ≤ saTipOf psiF p0 g rho rem x := fun x hx =>
    SAProcess.tip_nonneg h hp hr0 hr1 hx.1
  have h1 := lintegral_chainWeight (ν := taxaRef T) hk hf (Fintype.card ι - 1) (φ := fun _ => 1)
    measurable_const
  simp only [one_mul] at h1
  rw [← h1]
  refine orientConst_mul_lintegral_of_sum ENNReal.ofReal_ne_top
    (measurable_chainWeight hk hf _) ?_
  filter_upwards [ae_ages (ι := ι) hT] with d hd
  rw [saMeasureOf_univ_eq_cppSumOf h hu (fun i b => cppItemOf_nonneg hr1 (hpsi _ (hd.1 i))
    (htip _ (hd.1 i)) b) (fun i => (hd.1 i).1) hd.2.1 hd.2.2, ENNReal.ofReal_mul (h.g_pos T hT.le).le]
  congr 1
  have hnn : ∀ (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (b : Fin (Fintype.card ι - 1 + 1) → Bool),
      0 ≤ (cppWOf psiF p0 g u rho rem (List.ofFn fun k => (d (e k), b k))).eval (u T) := fun e b =>
    cppWOf_nonneg' hmono hr1 hpsi htip (fun k => hd.1 (e k)) b
  rw [cppSumOf, eval_finsetSum, ENNReal.ofReal_sum_of_nonneg fun e _ => by
    rw [eval_finsetSum]; exact Finset.sum_nonneg fun b _ => hnn e b]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_finsetSum, ENNReal.ofReal_sum_of_nonneg fun b _ => hnn e b]
  exact sum_cppWOf hmono hr1 hpsi htip fun k => hd.1 (e k)

/-- **The mass of `n` taxa given the root age**: `2^{n-1}/n! ∫ Z_R(d)` is the integral of the chains
of `n` samples with a free gap marked, the root. -/
theorem orientConst_mul_lintegral_saRootMeasureOf (hn : 2 ≤ Fintype.card ι) :
    orientConst ι * ∫⁻ d, saRootMeasureOf lamF psiF p0 g rho rem d T univ
        ∂Measure.pi (fun _ : ι => taxaRef T)
      = ∫⁻ x, chainMark (taxaKer psiF p0 g u rho rem T) (taxaRef T)
          (fun x => ENNReal.ofReal (saTipOf psiF p0 g rho rem x)) (Fintype.card ι - 1) x
            ∂taxaRef T := by
  have hk := measurable_taxaKer (rem := rem) (T := T) h hp hum
  have hf := (SAProcess.measurable_tip (rem := rem) h hp).ennreal_ofReal
  have hmono := hu.monotoneOn h
  have hpsi : ∀ x ∈ Icc 0 T, 0 ≤ psiF x := fun x hx => hp.psi_nonneg x hx.1
  have htip : ∀ x ∈ Icc 0 T, 0 ≤ saTipOf psiF p0 g rho rem x := fun x hx =>
    SAProcess.tip_nonneg h hp hr0 hr1 hx.1
  have h1 := lintegral_chainWeightMark (ν := taxaRef T) hk hf (Fintype.card ι - 1)
    (φ := fun _ => 1) measurable_const
  simp only [one_mul] at h1
  rw [← h1, ← one_mul (∫⁻ z, chainWeightMark _ _ _ z ∂_)]
  refine orientConst_mul_lintegral_of_sum ENNReal.one_ne_top
    (measurable_chainWeightMark hk hf _) ?_
  filter_upwards [ae_ages (ι := ι) hT] with d hd
  rw [saRootMeasureOf_univ_eq_cppSumOf h hu hn (fun i b => cppItemOf_nonneg hr1 (hpsi _ (hd.1 i))
    (htip _ (hd.1 i)) b) (fun i => (hd.1 i).1) hd.2.1 hd.2.2, one_mul]
  have hnn : ∀ (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (b : Fin (Fintype.card ι - 1 + 1) → Bool),
      0 ≤ (derivative (cppWOf psiF p0 g u rho rem
        (List.ofFn fun k => (d (e k), b k)))).eval (u T) := fun e b =>
    eval_derivative_cppWOf_nonneg hmono _ (fun k => cppItemOf_nonneg hr1 (hpsi _ (hd.1 (e k)))
      (htip _ (hd.1 (e k))) _) (fun k => (hd.1 (e k)).1) fun k => (hd.1 (e k)).2
  rw [cppSumOf, derivative_sum, eval_finsetSum, ENNReal.ofReal_sum_of_nonneg fun e _ => by
    rw [derivative_sum, eval_finsetSum]; exact Finset.sum_nonneg fun b _ => hnn e b]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [derivative_sum, eval_finsetSum, ENNReal.ofReal_sum_of_nonneg fun b _ => hnn e b]
  exact sum_derivative_cppWOf hmono hr1 hpsi htip fun k => hd.1 (e k)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- **The masses of every number of taxa sum to the probability of a sample**, `1 - p₀(T)`. -/
theorem tsum_mass_saMeasureOf (hrho : 0 < rho) :
    ∑' n : ℕ, orientConst (Fin (n + 1)) * ∫⁻ d, saMeasureOf lamF psiF p0 g rho rem T d univ
        ∂Measure.pi (fun _ : Fin (n + 1) => taxaRef T)
      = ENNReal.ofReal (1 - p0 T) := by
  have hg := h.g_pos T hT.le
  rw [tsum_congr fun n => orientConst_mul_lintegral_saMeasureOf (ι := Fin (n + 1)) h hp hu hum hT
    hr0 hr1, ENNReal.tsum_mul_left]
  simp only [Fintype.card_fin, Nat.add_sub_cancel]
  rw [tsum_lintegral_taxaChain h hp hu hum hrho hT hr0 hr1, ← ENNReal.ofReal_mul hg.le,
    mul_div_cancel₀ _ hg.ne']

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- **Given the root age the masses sum to the probability of a sample on each side of the root**,
`(1 - p₀(R))²`. -/
theorem tsum_mass_saRootMeasureOf (hrho : 0 < rho) :
    ∑' n : ℕ, orientConst (Fin (n + 2)) * (ENNReal.ofReal (g T ^ 2) *
        ∫⁻ d, saRootMeasureOf lamF psiF p0 g rho rem d T univ
          ∂Measure.pi (fun _ : Fin (n + 2) => taxaRef T))
      = ENNReal.ofReal ((1 - p0 T) ^ 2) := by
  have hg := h.g_pos T hT.le
  have hs : 0 ≤ 1 - p0 T := sub_nonneg.2 (hp.p0_mem T hT.le).2
  have hk := measurable_taxaKer (rem := rem) (T := T) h hp hum
  have hf := (SAProcess.measurable_tip (rem := rem) h hp).ennreal_ofReal
  simp only [mul_left_comm (orientConst _)]
  rw [ENNReal.tsum_mul_left, tsum_congr fun n => orientConst_mul_lintegral_saRootMeasureOf
    (ι := Fin (n + 2)) h hp hu hum hT hr0 hr1 (by simp)]
  simp only [Fintype.card_fin, show ∀ n : ℕ, n + 2 - 1 = n + 1 from fun n => rfl]
  rw [tsum_lintegral_chainMark hk hf, tsum_lintegral_taxaChain h hp hu hum hrho hT hr0 hr1,
    ← ENNReal.ofReal_pow (div_nonneg hs hg.le), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end Mass

end PhyloLean
