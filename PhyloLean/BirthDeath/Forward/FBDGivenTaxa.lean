import PhyloLean.BirthDeath.Forward.FBDExtLaw

/-!
# The fossilized birth-death law conditioned on the taxa

The law with the ages random (CODEPhylo/phylospec#207, phylolean #40), for which PhyloSpec has no
signature: its `FossilizedBirthDeath` is bound to this law conditioned on the ages as well
(`FBDGivenAges`). The taxa are fixed,
`E` of them extant and the rest fossils, and the tree, including the fossil ages and which fossils
are sampled ancestors, is random. One lineage starts at an
origin `T` with the improper uniform prior on `(0, ∞)`, and the samples are labelled uniformly at
random.

**The construction.** On the labelled samples `ι`, `fbdTaxaMass` (#39) restricted to the trees whose
samples at the present are exactly the labels in `E` (`taxaSet E`) is `fbdGivenTaxaPiece`. The law is
exchangeable, so every choice of `m = card E` extant labels has the same mass
(`fbdTaxaMass_taxaSet_map`), and the mass is `∫₀^∞ P_T(N = n, M = m) dT / C(n, m)`
(`fbdGivenTaxaPiece_univ`). `fbdGivenTaxaLaw` divides by it.

| Object | Meaning |
|---|---|
| `taxaSet E` | the labelled trees whose samples at the present are exactly `E` |
| `fbdGivenTaxaPiece hp E` | `fbdTaxaMass` restricted to `taxaSet E` |
| `fbdGivenTaxaLaw hp E` | **the law conditioned on the taxa**, divided by its mass |

| Theorem | Statement |
|---|---|
| `fbdTaxaMass_taxaSet_map` | exchangeability: relabelling `E` does not change its mass |
| `fbdGivenTaxaPiece_univ` | the mass times `C(n, m)` is `∫₀^∞ P_T(N = n, M = m) dT` |
| `fbdGivenTaxaPiece_univ_ne_top` | the mass is finite, for `λ, ρ > 0` |
| `isProbabilityMeasure_fbdGivenTaxaLaw` | **the law is a probability measure** when its mass is positive |
| `lintegral_fbdGivenTaxaLaw_tail` | **its density with the origin integrated out**, for `λ, ψ, ρ > 0` |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

section Labelled

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The labelled trees whose samples at the present are exactly the labels in `E`. -/
def taxaSet (E : Finset ι) : Set ((ι → ℝ) × SATree ι) := {p | ∀ i, p.1 i = 0 ↔ i ∈ E}

theorem measurableSet_taxaSet (E : Finset ι) : MeasurableSet (taxaSet E) := by
  have h : taxaSet E = ⋂ i, {p : (ι → ℝ) × SATree ι | p.1 i = 0 ↔ i ∈ E} := by
    ext p; simp [taxaSet]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  have hz : MeasurableSet {p : (ι → ℝ) × SATree ι | p.1 i = 0} :=
    (measurableSet_singleton 0).preimage ((measurable_pi_apply i).comp measurable_fst)
  by_cases hi : i ∈ E
  · have h1 : {p : (ι → ℝ) × SATree ι | p.1 i = 0 ↔ i ∈ E} = {p | p.1 i = 0} := by ext p; simp [hi]
    rw [h1]; exact hz
  · have h1 : {p : (ι → ℝ) × SATree ι | p.1 i = 0 ↔ i ∈ E} = {p | p.1 i = 0}ᶜ := by ext p; simp [hi]
    rw [h1]; exact hz.compl

theorem taxaSet_subset_exactExtSet (E : Finset ι) : taxaSet E ⊆ exactExtSet E.card := by
  intro p hp
  simp only [exactExtSet, mem_preimage, mem_singleton_iff, extAges]
  have h : ∀ i, (if p.1 i = 0 then 1 else 0 : ℕ) = if i ∈ E then 1 else 0 := fun i => by
    by_cases hi : i ∈ E <;> simp [hi, hp i]
  simp only [h, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem taxaSet_subset_extantSet {E : Finset ι} (hE : E.Nonempty) : taxaSet E ⊆ extantSet :=
  (taxaSet_subset_exactExtSet E).trans (exactExtSet_subset_extantSet hE.card_pos.ne')

/-- `exactExtSet m` is the disjoint union of the `taxaSet E` over the `m`-element `E`. -/
theorem exactExtSet_eq_biUnion (m : ℕ) :
    exactExtSet (ι := ι) m = ⋃ E ∈ Finset.powersetCard m (Finset.univ : Finset ι), taxaSet E := by
  ext p
  simp only [mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and, exists_prop]
  constructor
  · intro hp
    refine ⟨Finset.univ.filter fun i => p.1 i = 0, ?_, fun i => by simp⟩
    simp only [exactExtSet, mem_preimage, mem_singleton_iff, extAges] at hp
    rw [← hp, Finset.card_filter]
  · rintro ⟨E, rfl, hE⟩
    exact taxaSet_subset_exactExtSet E hE

theorem pairwiseDisjoint_taxaSet (m : ℕ) :
    (Finset.powersetCard m (Finset.univ : Finset ι) : Set (Finset ι)).PairwiseDisjoint taxaSet := by
  intro E _ E' _ hne
  refine Set.disjoint_left.2 fun p hp hp' => hne ?_
  ext i
  exact (hp i).symm.trans (hp' i)

/-- A permutation carrying `E` to any `E'` of the same size. -/
theorem exists_perm_map_eq {E E' : Finset ι} (h : E.card = E'.card) :
    ∃ σ : Equiv.Perm ι, E.map σ.toEmbedding = E' := by
  have h1 : Fintype.card {x // x ∈ E} = Fintype.card {x // x ∈ E'} := by simp [h]
  have h2 : Fintype.card {x // ¬x ∈ E} = Fintype.card {x // ¬x ∈ E'} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [h]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2), ?_⟩
  ext x
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  have hl : ∀ y (hy : y ∈ E), Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2) y
      = (Fintype.equivOfCardEq h1 ⟨y, hy⟩).1 := fun y hy => by
    simp [Equiv.subtypeCongr, Equiv.sumCompl, hy]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hl y hy]
    exact (Fintype.equivOfCardEq h1 ⟨y, hy⟩).2
  · intro hx
    set e := Fintype.equivOfCardEq h1
    refine ⟨(e.symm ⟨x, hx⟩).1, (e.symm ⟨x, hx⟩).2, ?_⟩
    rw [hl _ (e.symm ⟨x, hx⟩).2]
    simp [e]

end Labelled

variable (hp : BdsrParams lam mu psi rho r)

section Piece

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Exchangeability**: relabelling the extant labels does not change the mass. -/
theorem fbdTaxaMass_taxaSet_map (E : Finset ι) (σ : Equiv.Perm ι) :
    fbdTaxaMass (ι := ι) hp (taxaSet (E.map σ.toEmbedding)) = fbdTaxaMass (ι := ι) hp (taxaSet E) := by
  have hm := measurableSet_taxaSet (ι := ι)
  simp only [fbdTaxaMass, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  congr 1
  simp only [Measure.map_apply (measurable_saLabelledOf_snd _) (hm _)]
  refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) σ.symm) _ _ fun e => ?_
  congr 1
  ext x
  simp only [mem_preimage, taxaSet, mem_ofPred_eq]
  constructor
  · intro h i
    have := h (σ i)
    simpa [saLabelledOf, tipsOf, Finset.mem_map_equiv] using this
  · intro h j
    have := h (σ.symm j)
    simpa [saLabelledOf, tipsOf, Finset.mem_map_equiv] using this

/-- `fbdTaxaMass` on the labelled trees whose samples at the present are exactly `E`. -/
noncomputable def fbdGivenTaxaPiece (E : Finset ι) : Measure ((ι → ℝ) × SATree ι) :=
  (fbdTaxaMass (ι := ι) hp).restrict (taxaSet E)

/-- **The mass times `C(n, m)` is `∫₀^∞ P_T(N = n, M = m) dT`**, `n = card ι`, `m = card E ≥ 1`. -/
theorem fbdGivenTaxaPiece_univ {E : Finset ι} (hE : E.Nonempty) :
    fbdGivenTaxaPiece hp E univ * ((Fintype.card ι).choose E.card : ℝ≥0∞)
      = ∫⁻ T in Ioi 0, bdsrLaw hp T
          ({a : Planar | a.count = Fintype.card ι} ∩ Planar.extantCount ⁻¹' {E.card}) := by
  rw [← fbdExtPiece_univ hp hE.card_pos.ne', fbdExtPiece, fbdGivenTaxaPiece,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, exactExtSet_eq_biUnion,
    measure_biUnion_finset (pairwiseDisjoint_taxaSet _) fun E' _ => measurableSet_taxaSet E']
  have hall : ∀ E' ∈ Finset.powersetCard E.card (Finset.univ : Finset ι),
      fbdTaxaMass (ι := ι) hp (taxaSet E') = fbdTaxaMass (ι := ι) hp (taxaSet E) := by
    intro E' hE'
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq (E := E) (E' := E') (Finset.mem_powersetCard.1 hE').2.symm
    rw [← hσ, fbdTaxaMass_taxaSet_map]
  rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_eq_mul, mul_comm]

theorem fbdGivenTaxaPiece_univ_le {E : Finset ι} (hE : E.Nonempty) :
    fbdGivenTaxaPiece hp E univ ≤ fbdExtNorm hp E.card := by
  have hc : (1 : ℝ≥0∞) ≤ ((Fintype.card ι).choose E.card : ℝ≥0∞) := by
    exact_mod_cast Nat.choose_pos (E.card_le_univ)
  calc fbdGivenTaxaPiece hp E univ
      ≤ fbdGivenTaxaPiece hp E univ * ((Fintype.card ι).choose E.card : ℝ≥0∞) := le_mul_of_one_le_right' hc
    _ = _ := fbdGivenTaxaPiece_univ hp hE
    _ ≤ fbdExtNorm hp E.card := by
        unfold fbdExtNorm
        exact setLIntegral_mono' measurableSet_Ioi fun T _ => measure_mono inter_subset_right

/-- **The mass is finite**, for `λ, ρ > 0`. -/
theorem fbdGivenTaxaPiece_univ_ne_top (hl : 0 < lam) (hrho : 0 < rho) {E : Finset ι}
    (hE : E.Nonempty) : fbdGivenTaxaPiece hp E univ ≠ ∞ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hE.card_pos.ne'
  refine ne_top_of_le_ne_top ?_ (fbdGivenTaxaPiece_univ_le hp hE)
  rw [hk]
  exact fbdExtNorm_ne_top hp hl hrho k

/-- **The fossilized birth-death law conditioned on the taxa**, `E` extant, the origin integrated out: the
piece divided by its mass. -/
noncomputable def fbdGivenTaxaLaw (E : Finset ι) : Measure ((ι → ℝ) × SATree ι) :=
  (fbdGivenTaxaPiece hp E univ)⁻¹ • fbdGivenTaxaPiece hp E

/-- **The law is a probability measure** when its mass is positive, for `λ, ρ > 0`. -/
theorem isProbabilityMeasure_fbdGivenTaxaLaw (hl : 0 < lam) (hrho : 0 < rho) {E : Finset ι}
    (hE : E.Nonempty) (hpos : 0 < fbdGivenTaxaPiece hp E univ) :
    IsProbabilityMeasure (fbdGivenTaxaLaw hp E) :=
  ⟨by rw [fbdGivenTaxaLaw, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos.ne' (fbdGivenTaxaPiece_univ_ne_top hp hl hrho hE)]⟩

open Classical in
/-- **The density of the law, with the origin integrated out**, for `λ, ψ, ρ > 0`: the density of #39
(`taxaIntegrand`: `bdsGTail` of the root age in place of `g(T)`, `∏ λ g(xⱼ)` over the branchings, the
sampling factors) on the trees whose samples at the present are exactly `E`, over the mass. -/
theorem lintegral_fbdGivenTaxaLaw_tail (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho)
    {E : Finset ι} (hE : E.Nonempty) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdGivenTaxaLaw hp E
      = (fbdGivenTaxaPiece hp E univ)⁻¹ * (orientConst ι * ∑ A : Finset ι, ∑ τ : RankedTrees ι,
          if FitsAncestors τ.1 A then
            ∫⁻ d, (∫⁻ y, taxaIntegrand lam mu psi rho r ((taxaSet E).indicator F) A τ.1
              (saSubst τ.1 A d y, y)) ∂Measure.pi (saTipRef A) else 0) := by
  have hS := measurableSet_taxaSet E
  have hZ0 := (fbdTaxaNorm_pos hp hl hrho (n := Fintype.card ι) Fintype.card_pos).ne'
  have hZt := fbdTaxaNorm_ne_top hp hl hpsi (Fintype.card ι)
  have hmass : fbdTaxaMass (ι := ι) hp = fbdTaxaNorm hp (Fintype.card ι) • fbdTaxaLaw hp := by
    rw [fbdTaxaLaw, smul_smul, ENNReal.mul_inv_cancel hZ0 hZt, one_smul]
  have hii : extantSet.indicator ((taxaSet E).indicator F) = (taxaSet E).indicator F := by
    rw [indicator_indicator, inter_eq_right.2 (taxaSet_subset_extantSet hE)]
  have key : ∫⁻ p, F p ∂fbdGivenTaxaPiece hp E = orientConst ι * ∑ A : Finset ι, ∑ τ : RankedTrees ι,
      if FitsAncestors τ.1 A then
        ∫⁻ d, (∫⁻ y, taxaIntegrand lam mu psi rho r ((taxaSet E).indicator F) A τ.1
          (saSubst τ.1 A d y, y)) ∂Measure.pi (saTipRef A) else 0 := by
    rw [fbdGivenTaxaPiece, ← lintegral_indicator hS, hmass, lintegral_smul_measure, smul_eq_mul,
      lintegral_fbdTaxaLaw_tail hp hl hpsi (hF.indicator hS), ← mul_assoc,
      ENNReal.mul_inv_cancel hZ0 hZt, one_mul, hii]
  rw [fbdGivenTaxaLaw, lintegral_smul_measure, smul_eq_mul, key]

/-! ### The mass is positive -/

/-- The planar outcomes with `n` samples, exactly `m` of them at the present. -/
noncomputable def Planar.countExt (n m : ℕ) : Set Planar := {a | a.count = n} ∩ Planar.extantCount ⁻¹' {m}

theorem Planar.measurableSet_countExt (n m : ℕ) : MeasurableSet (Planar.countExt n m) :=
  (measurable_fst (measurableSet_singleton _)).inter
    (Planar.measurable_extantCount (measurableSet_singleton m))

/-- Positivity through the first event: an integrand bound, positive before `T`, below the event
kernel. -/
theorem bdsrLaw_pos_of_event {S : Set Planar} (hS : MeasurableSet S) {T : ℝ} (hT : 0 < T)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hpos : ∀ u < T, 0 < g u)
    (hle : ∀ u < T, g u ≤ bdsrEvent lam mu psi r (bdsrLaw hp) (T - u) S) :
    0 < bdsrLaw hp T S := by
  have hR := hp.rate_pos
  rw [← bdsrStep_bdsrLaw hp, bdsrStep_apply _ T hS]
  have hgi : Measurable ((Iio T).indicator g) := hg.indicator measurableSet_Iio
  calc (0 : ℝ≥0∞) < ∫⁻ u, (Iio T).indicator g u ∂expMeasure (bdsRate lam mu psi) := by
        rw [lintegral_pos_iff_support hgi]
        refine (expMeasure_Iio_pos hR hT).trans_le (measure_mono fun u hu => ?_)
        rw [Function.mem_support, indicator_of_mem hu]
        exact (hpos u hu).ne'
    _ ≤ _ := by
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ Iio T
        · rw [indicator_of_mem hu, ite_eq_left (mem_Iio.1 hu)]
          exact hle u hu
        · rw [indicator_of_notMem hu]; exact bot_le

/-- One fossil and no extant sample: a sampling with removal before the present, for `ψ, r > 0`. -/
theorem bdsrLaw_countExt_one_zero_pos (hpsi : 0 < psi) (hr : 0 < r) {T : ℝ} (hT : 0 < T) :
    0 < bdsrLaw hp T (Planar.countExt 1 0) := by
  have hR := hp.rate_pos
  refine bdsrLaw_pos_of_event hp (Planar.measurableSet_countExt 1 0) hT
    (fun _ => ENNReal.ofReal (psi * r / bdsRate lam mu psi)) measurable_const
    (fun _ _ => ENNReal.ofReal_pos.2 (div_pos (mul_pos hpsi hr) hR)) fun u hu => ?_
  have hy : T - u ≠ 0 := (sub_pos.2 hu).ne'
  have htip : Planar.tip (T - u) ∈ Planar.countExt 1 0 :=
    ⟨rfl, by simp [Planar.extantCount_tip, hy]⟩
  rw [bdsrEvent_apply, Measure.dirac_apply_of_mem htip, mul_one]
  exact le_add_right le_add_self

/-- **Every `m ≥ 1` extant samples among `n` has positive probability**, for `λ, ψ, ρ > 0`. -/
theorem bdsrLaw_countExt_pos (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) :
    ∀ n m : ℕ, 1 ≤ m → m ≤ n → ∀ T : ℝ, 0 < T → 0 < bdsrLaw hp T (Planar.countExt n m) := by
  have hR := hp.rate_pos
  have hm : ∀ n m, Measurable fun x : ℝ => bdsrLaw hp x (Planar.countExt n m) := fun n m =>
    (bdsrLaw hp).measurable_coe (Planar.measurableSet_countExt n m)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m hm1 hmn T hT
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- one sample, at the present
    obtain rfl : n = 1 := by omega
    obtain rfl : m = 1 := by omega
    have htip : Planar.tip 0 ∈ Planar.countExt 1 1 := ⟨rfl, by simp [Planar.extantCount_tip]⟩
    rw [← bdsrStep_bdsrLaw hp, bdsrStep_apply _ T (Planar.measurableSet_countExt 1 1)]
    calc (0 : ℝ≥0∞) < ENNReal.ofReal rho * expMeasure (bdsRate lam mu psi) (Ici T) := by
          rw [expMeasure_Ici hR hT.le]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hrho).ne' (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      _ = ∫⁻ u, (Ici T).indicator (fun _ => ENNReal.ofReal rho) u ∂expMeasure (bdsRate lam mu psi) := by
          rw [lintegral_indicator_const measurableSet_Ici]
      _ ≤ _ := by
          refine lintegral_mono fun u => ?_
          by_cases hu : u ∈ Ici T
          · rw [indicator_of_mem hu, ite_eq_right (not_lt.2 (mem_Ici.1 hu))]
            simp only [bdsPresent, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem htip, mul_one]
            exact le_self_add
          · rw [indicator_of_notMem hu]; exact bot_le
  -- a birth into `(n₁, m₁)` and `(n₂, m₂)`, both positive
  have birth : ∀ n₁ m₁ n₂ m₂, n₁ + n₂ = n → m₁ + m₂ = m →
      (∀ y, 0 < y → 0 < bdsrLaw hp y (Planar.countExt n₁ m₁)) →
      (∀ y, 0 < y → 0 < bdsrLaw hp y (Planar.countExt n₂ m₂)) →
      0 < bdsrLaw hp T (Planar.countExt n m) := by
    intro n₁ m₁ n₂ m₂ hn hm' hA hB
    refine bdsrLaw_pos_of_event hp (Planar.measurableSet_countExt n m) hT
      (fun u => ENNReal.ofReal (lam / bdsRate lam mu psi) *
        (bdsrLaw hp (T - u) (Planar.countExt n₁ m₁) * bdsrLaw hp (T - u) (Planar.countExt n₂ m₂)))
      ((((hm n₁ m₁).comp (measurable_const.sub measurable_id)).mul
        ((hm n₂ m₂).comp (measurable_const.sub measurable_id))).const_mul _)
      (fun u hu => ENNReal.mul_pos (ENNReal.ofReal_pos.2 (div_pos hl hR)).ne'
        (ENNReal.mul_pos (hA _ (sub_pos.2 hu)).ne' (hB _ (sub_pos.2 hu)).ne').ne') fun u hu => ?_
    rw [bdsrEvent_apply, bdsBirth_apply _ _ (Planar.measurableSet_countExt n m), ← Measure.prod_prod]
    refine le_trans ?_ (le_add_right (le_add_right (le_add_right le_rfl)))
    gcongr
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · show (Planar.join (T - u) a b).count = n
      rw [Planar.count_join, ha.1, hb.1, hn]
    · show Planar.extantCount (Planar.join (T - u) a b) ∈ ({m} : Set ℕ)
      rw [Planar.extantCount_join, mem_singleton_iff.1 ha.2, mem_singleton_iff.1 hb.2, hm']
      rfl
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain rfl : m = 1 := by omega
    rcases lt_or_eq_of_le hp.r_nonneg with hr | hr
    · -- a fossil tip with removal on one side, the rest on the other
      exact birth 1 0 (n - 1) 1 (by omega) rfl (fun y hy => bdsrLaw_countExt_one_zero_pos hp hpsi hr hy)
        (fun y hy => ih (n - 1) (by omega) 1 le_rfl (by omega) y hy)
    · -- no removal: a sampled ancestor, then `n - 1` samples with one at the present
      subst hr
      refine bdsrLaw_pos_of_event hp (Planar.measurableSet_countExt n 1) hT
        (fun u => ENNReal.ofReal (psi * (1 - 0) / bdsRate lam mu psi) *
          bdsrLaw hp (T - u) (Planar.countExt (n - 1) 1))
        (((hm (n - 1) 1).comp (measurable_const.sub measurable_id)).const_mul _)
        (fun u hu => ENNReal.mul_pos (ENNReal.ofReal_pos.2 (div_pos (by simpa using hpsi) hR)).ne'
          (ih (n - 1) (by omega) 1 le_rfl (by omega) _ (sub_pos.2 hu)).ne') fun u hu => ?_
      have hy : T - u ≠ 0 := (sub_pos.2 hu).ne'
      rw [bdsrEvent_apply, bdsrSample_apply _ _ (Planar.measurableSet_countExt n 1)]
      refine le_trans ?_ le_add_self
      gcongr
      intro a ha
      refine ⟨?_, ?_⟩
      · show (Planar.sa (T - u) a).count = n
        rw [Planar.count_sa, ha.1]; omega
      · show Planar.extantCount (Planar.sa (T - u) a) ∈ ({1} : Set ℕ)
        rw [Planar.extantCount_sa hy]; exact ha.2
  · exact birth 1 1 (n - 1) (m - 1) (by omega) (by omega)
      (fun y hy => ih 1 (by omega) 1 le_rfl le_rfl y hy)
      (fun y hy => ih (n - 1) (by omega) (m - 1) (by omega) (by omega) y hy)

/-- **The mass is positive**, for `λ, ψ, ρ > 0` and `E` nonempty. -/
theorem fbdGivenTaxaPiece_univ_pos (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {E : Finset ι}
    (hE : E.Nonempty) : 0 < fbdGivenTaxaPiece hp E univ := by
  have h := fbdGivenTaxaPiece_univ hp hE
  have hint : 0 < ∫⁻ T in Ioi 0, bdsrLaw hp T
      ({a : Planar | a.count = Fintype.card ι} ∩ Planar.extantCount ⁻¹' {E.card}) := by
    change 0 < ∫⁻ T in Ioi 0, bdsrLaw hp T (Planar.countExt (Fintype.card ι) E.card)
    rw [setLIntegral_pos_iff ((bdsrLaw hp).measurable_coe
      (Planar.measurableSet_countExt (Fintype.card ι) E.card))]
    refine lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top)
      (measure_mono fun T (hT : T ∈ Ioi 0) => ?_)
    exact ⟨(bdsrLaw_countExt_pos hp hl hpsi hrho _ _ hE.card_pos E.card_le_univ T hT).ne', hT⟩
  rw [← h] at hint
  exact pos_of_ne_zero fun h0 => by simp [h0] at hint

/-- **The law conditioned on the taxa is a probability measure**, for `λ, ψ, ρ > 0` and `E`
nonempty. -/
theorem isProbabilityMeasure_fbdGivenTaxaLaw' (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho)
    {E : Finset ι} (hE : E.Nonempty) : IsProbabilityMeasure (fbdGivenTaxaLaw hp E) :=
  isProbabilityMeasure_fbdGivenTaxaLaw hp hl hrho hE (fbdGivenTaxaPiece_univ_pos hp hl hpsi hrho hE)

end Piece

end PhyloLean
