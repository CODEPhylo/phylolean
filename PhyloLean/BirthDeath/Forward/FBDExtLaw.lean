import PhyloLean.BirthDeath.Forward.ExtantCountNorm
import PhyloLean.BirthDeath.Forward.FBDTaxaDensity

/-!
# The fossilized birth-death law conditioned on the number of extant samples

An alternative to the PhyloSpec binding (#40, CODEPhylo/phylospec#207): one lineage starts at an
origin `T` with the improper uniform prior on `(0, ∞)` and runs the process with removal
probability `r`; the outcome is conditioned on `m ≥ 1` samples at the present, and the fossils,
their number and which of them are sampled ancestors, stay random. The samples are labelled
uniformly at random.

**The space.** The total number of samples `n` is random, so the law is on the disjoint union
`FBDExtSpace = Σ k, (Fin (k + 1) → ℝ) × SATree (Fin (k + 1))` of the labelled spaces with
`n = k + 1` samples.

**The construction.** On `n` labelled samples, `fbdTaxaMass` (#39) restricted to the trees with
exactly `m` sampling ages `0` (`exactExtSet m`) has mass `∫₀^∞ P_T(N = n, M = m) dT`
(`fbdExtPiece_univ`). Summed over `n` this is `Zₘ = ∫₀^∞ P_T(M = m) dT` (`fbdExtMass_univ`), finite
and positive for all rates (`ExtantCountNorm`), and `fbdExtLaw`, the sum divided by `Zₘ`, is a
probability measure (`isProbabilityMeasure_fbdExtLaw`).

**The density** (`lintegral_fbdExtLaw_tail`): on each `n`, the density of #39 with the origin
integrated out (`lintegral_fbdTaxaLaw_tail`: `bdsGTail` of the root age in place of `g(T)`) on the
trees with exactly `m` extant samples, over `Zₘ`; and `Zₘ⁻¹ = λ m` for `λ ≥ μ + r ψ`
(`fbdExtNorm_eq_of_le`).

| Object | Meaning |
|---|---|
| `extAges p` | the number of sampling ages equal to `0` |
| `exactExtSet m` | the labelled trees with exactly `m` extant samples |
| `fbdExtPiece hp m ι` | `fbdTaxaMass` restricted to `exactExtSet m` |
| `FBDExtSpace` | `Σ k, (Fin (k + 1) → ℝ) × SATree (Fin (k + 1))` |
| `fbdExtMass hp m`, `fbdExtLaw hp m` | the sum of the pieces; **the law, divided by `Zₘ`** |

| Theorem | Statement |
|---|---|
| `extAges_saLabelledOf` | in labelled coordinates `extAges` is the number of extant samples |
| `fbdExtPiece_univ`, `fbdExtMass_univ` | the masses: `∫₀^∞ P_T(N = n, M = m) dT`, and `Zₘ` in all |
| `isProbabilityMeasure_fbdExtLaw` | **the law is a probability measure**, for `λ, ρ > 0` |
| `lintegral_fbdExtLaw_tail` | **its density with the origin integrated out**, for `λ, ψ, ρ > 0` |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

section Labelled

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of sampling ages equal to `0`: the samples at the present. -/
noncomputable def extAges (p : (ι → ℝ) × SATree ι) : ℕ := ∑ i, if p.1 i = 0 then 1 else 0

theorem measurable_extAges : Measurable (extAges (ι := ι)) := by
  refine measurable_to_countable' fun k => ?_
  have hm : Measurable fun p : (ι → ℝ) × SATree ι => ∑ i, (if p.1 i = 0 then 1 else 0 : ℕ) :=
    Finset.measurable_sum _ fun i _ => Measurable.ite
      ((measurableSet_singleton 0).preimage ((measurable_pi_apply i).comp measurable_fst))
      measurable_const measurable_const
  exact hm (measurableSet_singleton k)

/-- The labelled trees with exactly `m` samples at the present. -/
noncomputable def exactExtSet (m : ℕ) : Set ((ι → ℝ) × SATree ι) := extAges ⁻¹' {m}

theorem measurableSet_exactExtSet (m : ℕ) : MeasurableSet (exactExtSet (ι := ι) m) :=
  measurable_extAges (measurableSet_singleton m)

theorem exactExtSet_subset_extantSet {m : ℕ} (hm : m ≠ 0) :
    exactExtSet (ι := ι) m ⊆ extantSet := by
  intro p hp
  simp only [exactExtSet, mem_preimage, mem_singleton_iff, extAges] at hp
  by_contra h
  simp only [extantSet, mem_ofPred_eq, not_exists] at h
  exact hm (by rw [← hp]; simp [h])

/-- **In labelled coordinates, `extAges` is the number of extant samples.** -/
theorem extAges_saLabelledOf [Nonempty ι] {k : ℕ} (e : Fin (k + 1) ≃ ι) {a : Planar} (ha : a.count = k + 1) :
    extAges (saLabelledOf e a) = Planar.extantCount a := by
  simp only [extAges, saLabelledOf, tipsOf, Planar.rt, Planar.extantCount, ha]
  rw [← Fin.sum_univ_eq_sum_range (fun j => if a.2.1 j = 0 then 1 else 0),
    ← e.symm.sum_comp (fun j : Fin (k + 1) => if a.2.1 j = 0 then 1 else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

end Labelled

theorem Planar.not_mem_noExtant {a : Planar} (h : Planar.extantCount a ≠ 0) :
    a ∉ Planar.noExtant := by
  intro ha
  apply h
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [ha i (Finset.mem_range.1 hi)]

variable (hp : BdsrParams lam mu psi rho r)

section Piece

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- `fbdTaxaMass` on the labelled trees with exactly `m` extant samples. -/
noncomputable def fbdExtPiece (m : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Measure ((ι → ℝ) × SATree ι) :=
  (fbdTaxaMass (ι := ι) hp).restrict (exactExtSet m)

/-- **The mass of a piece is `∫₀^∞ P_T(N = n, M = m) dT`**, `n = card ι`, `m ≥ 1`. -/
theorem fbdExtPiece_univ {m : ℕ} (hm : m ≠ 0) :
    fbdExtPiece hp m ι univ = ∫⁻ T in Ioi 0, bdsrLaw hp T
      ({a : Planar | a.count = Fintype.card ι} ∩ Planar.extantCount ⁻¹' {m}) := by
  rw [fbdExtPiece, Measure.restrict_apply MeasurableSet.univ, univ_inter, fbdTaxaMass, smul_apply,
    FunLike.coe_sum, Finset.sum_apply]
  set k := Fintype.card ι - 1
  have hk : k + 1 = Fintype.card ι := card_sub_one_add_one
  have hcard : Fintype.card (Fin (k + 1) ≃ ι) = (Fintype.card ι).factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hk])), Fintype.card_fin, hk]
  have hS : MeasurableSet ({a : Planar | a.count = k + 1} ∩ Planar.extantCount ⁻¹' {m}) :=
    (measurable_fst (measurableSet_singleton _)).inter
      (Planar.measurable_extantCount (measurableSet_singleton m))
  have hmap : ∀ e : Fin (k + 1) ≃ ι,
      ((fbdTaxaJoint hp (k + 1)).map fun x => saLabelledOf e x.2) (exactExtSet m)
        = ∫⁻ T in Ioi 0, bdsrLaw hp T
            ({a : Planar | a.count = k + 1} ∩ Planar.extantCount ⁻¹' {m}) := fun e => by
    rw [Measure.map_apply (measurable_saLabelledOf_snd e) (measurableSet_exactExtSet m),
      ← lintegral_indicator_one ((measurableSet_exactExtSet m).preimage
        (measurable_saLabelledOf_snd e)),
      lintegral_fbdTaxaJoint hp _ (measurable_one.indicator ((measurableSet_exactExtSet m).preimage
        (measurable_saLabelledOf_snd e)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun T _ => ?_
    rw [← lintegral_indicator (Planar.measurableSet_extCount _), ← lintegral_indicator_one hS]
    refine lintegral_congr fun a => ?_
    by_cases hc : a.count = k + 1
    · have hx := extAges_saLabelledOf e hc
      by_cases hE : Planar.extantCount a = m
      · have hn : a ∈ Planar.extCount (k + 1) :=
          ⟨hc, Planar.not_mem_noExtant (by rw [hE]; exact hm)⟩
        have : a ∈ {a : Planar | a.count = k + 1} ∩ Planar.extantCount ⁻¹' {m} := ⟨hc, hE⟩
        simp [indicator, hn, this, exactExtSet, hx, hE]
      · have : a ∉ {a : Planar | a.count = k + 1} ∩ Planar.extantCount ⁻¹' {m} :=
          fun h => hE h.2
        simp [indicator, this, exactExtSet, hx, hE]
    · have h1 : a ∉ Planar.extCount (k + 1) := fun h => hc h.1
      have h2 : a ∉ {a : Planar | a.count = k + 1} ∩ Planar.extantCount ⁻¹' {m} :=
        fun h => hc h.1
      simp [indicator, h1, h2]
  simp only [hmap]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul, hk]

open Classical in
/-- **Integrals against a piece**, by the density of #39 with the origin integrated out, for
`λ, ψ, ρ > 0` and `m ≥ 1`. -/
theorem lintegral_fbdExtPiece_tail (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {m : ℕ}
    (hm : m ≠ 0) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdExtPiece hp m ι
      = orientConst ι * ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ∫⁻ d, (∫⁻ y, taxaIntegrand lam mu psi rho r ((exactExtSet m).indicator F) A τ.1
            (saSubst τ.1 A d y, y)) ∂Measure.pi (saTipRef A) else 0 := by
  have hE := measurableSet_exactExtSet (ι := ι) m
  have hFi := hF.indicator hE
  have hZ0 := (fbdTaxaNorm_pos hp hl hrho (n := Fintype.card ι) Fintype.card_pos).ne'
  have hZt := fbdTaxaNorm_ne_top hp hl hpsi (Fintype.card ι)
  have hmass : fbdTaxaMass (ι := ι) hp = fbdTaxaNorm hp (Fintype.card ι) • fbdTaxaLaw hp := by
    rw [fbdTaxaLaw, smul_smul, ENNReal.mul_inv_cancel hZ0 hZt, one_smul]
  have hii : extantSet.indicator ((exactExtSet m).indicator F) = (exactExtSet m).indicator F := by
    rw [indicator_indicator, inter_eq_right.2 (exactExtSet_subset_extantSet hm)]
  rw [fbdExtPiece, ← lintegral_indicator hE, hmass, lintegral_smul_measure,
    smul_eq_mul, lintegral_fbdTaxaLaw_tail hp hl hpsi hFi, ← mul_assoc,
    ENNReal.mul_inv_cancel hZ0 hZt, one_mul, hii]

end Piece

/-! ### The law on trees of every size -/

/-- The labelled trees with any number `n = k + 1` of samples. -/
abbrev FBDExtSpace : Type := Σ k : ℕ, (Fin (k + 1) → ℝ) × SATree (Fin (k + 1))

theorem measurable_sigmaMk_ext (k : ℕ) :
    Measurable (fun p : (Fin (k + 1) → ℝ) × SATree (Fin (k + 1)) => (⟨k, p⟩ : FBDExtSpace)) :=
  measurable_iff_le_map.2 (iInf_le (fun k => MeasurableSpace.map (Sigma.mk k) inferInstance) k)

/-- The pieces summed over the number of samples. -/
noncomputable def fbdExtMass (m : ℕ) : Measure FBDExtSpace :=
  Measure.sum fun k => (fbdExtPiece hp m (Fin (k + 1))).map fun p => (⟨k, p⟩ : FBDExtSpace)

/-- **The fossilized birth-death law conditioned on `m` extant samples, the origin integrated out**:
`fbdExtMass` divided by `Zₘ`. -/
noncomputable def fbdExtLaw (m : ℕ) : Measure FBDExtSpace :=
  (fbdExtNorm hp m)⁻¹ • fbdExtMass hp m

theorem lintegral_fbdExtMass (m : ℕ) {F : FBDExtSpace → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂fbdExtMass hp m = ∑' k, ∫⁻ p, F ⟨k, p⟩ ∂fbdExtPiece hp m (Fin (k + 1)) := by
  rw [fbdExtMass, lintegral_sum_measure]
  exact tsum_congr fun k => lintegral_map hF (measurable_sigmaMk_ext k)

/-- **The mass is `Zₘ`**, `m ≥ 1`. -/
theorem fbdExtMass_univ {m : ℕ} (hm : m ≠ 0) : fbdExtMass hp m univ = fbdExtNorm hp m := by
  rw [← lintegral_one, lintegral_fbdExtMass hp m measurable_const]
  simp only [lintegral_one]
  simp_rw [fbdExtPiece_univ hp hm, Fintype.card_fin]
  have hS : ∀ k : ℕ, MeasurableSet ({a : Planar | a.count = k + 1} ∩ Planar.extantCount ⁻¹' {m}) :=
    fun k => (measurable_fst (measurableSet_singleton _)).inter
      (Planar.measurable_extantCount (measurableSet_singleton m))
  rw [← lintegral_tsum fun k => ((bdsrLaw hp).measurable_coe (hS k)).aemeasurable]
  unfold fbdExtNorm
  refine setLIntegral_congr_fun measurableSet_Ioi fun T _ => ?_
  rw [← measure_iUnion (fun i j hij => ?_) hS]
  · congr 1
    ext a
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨k, -, h⟩; exact h
    · intro h
      refine ⟨a.count - 1, ?_, h⟩
      have : a.count ≠ 0 := by
        intro h0
        apply hm
        rw [← h]; simp [Planar.extantCount, h0]
      omega
  · refine Set.disjoint_left.2 fun a ha hb => hij ?_
    have := ha.1.symm.trans hb.1
    omega

/-- **The law is a probability measure**, for `λ, ρ > 0` and `m ≥ 1`: proper for every `μ, ψ ≥ 0`
and `r ∈ [0, 1]`. -/
theorem isProbabilityMeasure_fbdExtLaw (hl : 0 < lam) (hrho : 0 < rho) {m : ℕ} (hm : m ≠ 0) :
    IsProbabilityMeasure (fbdExtLaw hp m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  exact ⟨by rw [fbdExtLaw, smul_apply, fbdExtMass_univ hp hm, smul_eq_mul,
    ENNReal.inv_mul_cancel (fbdExtNorm_pos hp hl hrho k).ne' (fbdExtNorm_ne_top hp hl hrho k)]⟩

open Classical in
/-- **The density of the law, with the origin integrated out**, for `λ, ψ, ρ > 0` and `m ≥ 1`: on
the trees with `n = k + 1` samples, exactly `m` of them at the present, the density of #39
(`taxaIntegrand`: `bdsGTail` of the root age in place of `g(T)`, `∏ λ g(xⱼ)` over the branchings,
the sampling factors) times `2^{n-1}/n!`, over `Zₘ` (`= 1/(λ m)` for `λ ≥ μ + r ψ`). -/
theorem lintegral_fbdExtLaw_tail (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {m : ℕ}
    (hm : m ≠ 0) {F : FBDExtSpace → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂fbdExtLaw hp m
      = (fbdExtNorm hp m)⁻¹ * ∑' k, orientConst (Fin (k + 1)) *
          ∑ A : Finset (Fin (k + 1)), ∑ τ : RankedTrees (Fin (k + 1)), if FitsAncestors τ.1 A then
            ∫⁻ d, (∫⁻ y, taxaIntegrand lam mu psi rho r
              ((exactExtSet m).indicator fun p => F ⟨k, p⟩) A τ.1
              (saSubst τ.1 A d y, y)) ∂Measure.pi (saTipRef A) else 0 := by
  rw [fbdExtLaw, lintegral_smul_measure, smul_eq_mul, lintegral_fbdExtMass hp m hF]
  congr 1
  exact tsum_congr fun k =>
    lintegral_fbdExtPiece_tail hp hl hpsi hrho hm (hF.comp (measurable_sigmaMk_ext k))

end PhyloLean
