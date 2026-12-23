import PhyloLean.BirthDeath.Forward.FossilCountNorm
import PhyloLean.BirthDeath.Forward.FBDRootExtLaw

/-!
# The fossilized birth-death law conditioned on the taxa, given the origin or the root age

The two forms of the law conditioned on the taxa (CODEPhylo/phylospec#207, #40) with
the age of the tree fixed instead of integrated out (`FBDGivenTaxa`). The labelled samples `ι`,
`n = card ι`, and the extant labels `E`, `m = card E`, are fixed; `k = n - m` samples are fossils,
and their ages and which of them are sampled ancestors are random.

**Exchangeability.** Both labelled laws of the forward process (`bdsrLabelled`, one lineage, and
`bdsrRootLabelled`, two lineages at the root) label the samples uniformly at random, so every
choice of `m` extant labels has the same mass (`bdsrLabelled_taxaSet_map`,
`bdsrRootLabelled_taxaSet_map`), and the mass of `taxaSet E` is that of exactly `m` extant samples
over `C(n, m)` (`measure_taxaSet_mul_choose`).

**Given the origin `T`.** The labelled law of one lineage at `T` on `taxaSet E` has mass
`P_T(N = n, M = m) / C(n, m)` (`fbdOriginTaxaPiece_univ`), positive for `λ, ψ, ρ, T > 0` by
`bdsrLaw_countExt_pos`; `fbdOriginTaxaLaw` divides by it.

**Given the root age `R`.** The root-age law (`fbdRootMass`: a bifurcation at `R`, a sample on each side)
on `n` samples labelled by `ι` is `fbdRootTaxaPiece` before the restriction to `taxaSet E`. With
`F(k, j) = P_R(K = k, M = j, some sample)` for one lineage, its mass on `taxaSet E` is
`Z_{k,m}(R) / C(n, m)`, the convolution

  `Z_{k,m}(R) = ∑_{k₁ + k₂ = k} ∑_{m₁ + m₂ = m} F(k₁, m₁) F(k₂, m₂)`

(`fbdRootTaxaPiece_univ`). It is positive for `m ≥ 2` (`fbdRootTaxaNorm_pos`), and for `m = 1`
when `ρ < 1` or `μ + r ψ > 0` (`fbdRootTaxaNorm_one_pos`): one side then has fossils only, which
has positive probability (`bdsrLaw_countExt_fossil_pos`).

| Object | Meaning |
|---|---|
| `fbdOriginTaxaPiece hp T E` | the labelled law at the origin `T` on `taxaSet E` |
| `fbdOriginTaxaLaw hp T E` | **the law given the origin**, divided by its mass |
| `fbdRootTaxaF hp R k j` | `F(k, j) = P_R(K = k, M = j, some sample)` |
| `fbdRootTaxaNorm hp R k m` | `Z_{k,m}(R)`, the convolution of `F` with itself |
| `fbdRootTaxaPiece … R E` | the root-age law on `n = card ι` samples labelled by `ι`, on `taxaSet E` |
| `fbdRootTaxaLaw … R E` | **the law given the root age**, divided by its mass |

| Theorem | Statement |
|---|---|
| `bdsrLabelled_taxaSet_map`, `bdsrRootLabelled_taxaSet_map` | exchangeability |
| `measure_taxaSet_mul_choose` | an exchangeable measure of `taxaSet E` times `C(n, m)` is that of `m` extant samples |
| `fbdOriginTaxaPiece_univ` | given the origin, the mass times `C(n, m)` is `P_T(N = n, M = m)` |
| `isProbabilityMeasure_fbdOriginTaxaLaw`, `lintegral_fbdOriginTaxaLaw` | **the origin form: a probability measure, for `λ, ψ, ρ, T > 0`; its density** |
| `bdsrLaw_prod_bothCount_extSum` | two lineages, both sampled, `n` samples, `m` extant: `Z_{n-m,m}(R)` |
| `fbdRootTaxaPiece_univ` | **given the root age, the mass times `C(n, m)` is `Z_{n-m,m}(R)`** |
| `bdsrLaw_countExt_fossil_pos` | `P_T(N = j, M = 0) > 0` for `j ≥ 1` when `ρ < 1` or `μ + r ψ > 0` |
| `fbdRootTaxaNorm_pos`, `fbdRootTaxaNorm_one_pos` | `Z_{n-m,m}(R) > 0` for `m ≥ 2`; for `m = 1` when `ρ < 1` or `μ + r ψ > 0` |
| `isProbabilityMeasure_fbdRootTaxaLaw'`, `isProbabilityMeasure_fbdRootTaxaLaw_one`, `lintegral_fbdRootTaxaLaw` | **the root-age form: a probability measure; its density** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-! ### Exchangeability -/

section Exchange

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The mass of `taxaSet E` times `C(n, m)` is the mass of exactly `m` extant samples**, for a
measure invariant under relabelling. -/
theorem measure_taxaSet_mul_choose (μ : Measure ((ι → ℝ) × SATree ι))
    (hμ : ∀ (E : Finset ι) (σ : Equiv.Perm ι), μ (taxaSet (E.map σ.toEmbedding)) = μ (taxaSet E))
    (E : Finset ι) :
    μ (taxaSet E) * ((Fintype.card ι).choose E.card : ℝ≥0∞) = μ (exactExtSet E.card) := by
  rw [exactExtSet_eq_biUnion,
    measure_biUnion_finset (pairwiseDisjoint_taxaSet _) fun E' _ => measurableSet_taxaSet E']
  have hall : ∀ E' ∈ Finset.powersetCard E.card (Finset.univ : Finset ι),
      μ (taxaSet E') = μ (taxaSet E) := by
    intro E' hE'
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq (E := E) (E' := E') (Finset.mem_powersetCard.1 hE').2.symm
    rw [← hσ, hμ]
  rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_eq_mul, mul_comm]

variable [Nonempty ι]

/-- Relabelling the extant labels does not change the mass of a sum over the labellings. -/
theorem sum_map_saLabelledOf_taxaSet_map {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {f : X → Planar} (hf : Measurable f) (E : Finset ι) (σ : Equiv.Perm ι) :
    (∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι, ν.map fun x => saLabelledOf e (f x))
        (taxaSet (E.map σ.toEmbedding))
      = (∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι, ν.map fun x => saLabelledOf e (f x))
          (taxaSet E) := by
  have hm := measurableSet_taxaSet (ι := ι)
  have hmeas : ∀ e : Fin (Fintype.card ι - 1 + 1) ≃ ι, Measurable fun x => saLabelledOf e (f x) :=
    fun e => (measurable_saLabelledOf e).comp hf
  simp only [FunLike.coe_sum, Finset.sum_apply, Measure.map_apply (hmeas _) (hm _)]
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

variable (hp : BdsrParams lam mu psi rho r)

/-- **Exchangeability of the labelled law of one lineage.** -/
theorem bdsrLabelled_taxaSet_map (T : ℝ) (E : Finset ι) (σ : Equiv.Perm ι) :
    bdsrLabelled (ι := ι) hp T (taxaSet (E.map σ.toEmbedding))
      = bdsrLabelled (ι := ι) hp T (taxaSet E) := by
  simp only [bdsrLabelled, smul_apply, smul_eq_mul]
  congr 1
  exact sum_map_saLabelledOf_taxaSet_map _ measurable_id E σ

/-- **Exchangeability of the labelled law of two lineages at the root.** -/
theorem bdsrRootLabelled_taxaSet_map (R : ℝ) (E : Finset ι) (σ : Equiv.Perm ι) :
    bdsrRootLabelled (ι := ι) hp R (taxaSet (E.map σ.toEmbedding))
      = bdsrRootLabelled (ι := ι) hp R (taxaSet E) := by
  simp only [bdsrRootLabelled, smul_apply, smul_eq_mul]
  congr 1
  exact sum_map_saLabelledOf_taxaSet_map _ (Planar.measurable_join_right R) E σ

end Exchange

variable (hp : BdsrParams lam mu psi rho r)

/-! ### Positivity: births, sampled ancestors, no sample -/

/-- A birth into `(n₁, m₁)` and `(n₂, m₂)`, both positive, gives `(n₁ + n₂, m₁ + m₂)` positive. -/
theorem bdsrLaw_countExt_birth_pos (hl : 0 < lam) {n₁ m₁ n₂ m₂ : ℕ}
    (hA : ∀ y, 0 < y → 0 < bdsrLaw hp y (Planar.countExt n₁ m₁))
    (hB : ∀ y, 0 < y → 0 < bdsrLaw hp y (Planar.countExt n₂ m₂)) {T : ℝ} (hT : 0 < T) :
    0 < bdsrLaw hp T (Planar.countExt (n₁ + n₂) (m₁ + m₂)) := by
  have hR := hp.rate_pos
  have hm : ∀ n m, Measurable fun x : ℝ => bdsrLaw hp x (Planar.countExt n m) := fun n m =>
    (bdsrLaw hp).measurable_coe (Planar.measurableSet_countExt n m)
  refine bdsrLaw_pos_of_event hp (Planar.measurableSet_countExt _ _) hT
    (fun u => ENNReal.ofReal (lam / bdsRate lam mu psi) *
      (bdsrLaw hp (T - u) (Planar.countExt n₁ m₁) * bdsrLaw hp (T - u) (Planar.countExt n₂ m₂)))
    ((((hm n₁ m₁).comp (measurable_const.sub measurable_id)).mul
      ((hm n₂ m₂).comp (measurable_const.sub measurable_id))).const_mul _)
    (fun u hu => ENNReal.mul_pos (ENNReal.ofReal_pos.2 (div_pos hl hR)).ne'
      (ENNReal.mul_pos (hA _ (sub_pos.2 hu)).ne' (hB _ (sub_pos.2 hu)).ne').ne') fun u hu => ?_
  rw [bdsrEvent_apply, bdsBirth_apply _ _ (Planar.measurableSet_countExt _ _), ← Measure.prod_prod]
  refine le_trans ?_ (le_add_right (le_add_right (le_add_right le_rfl)))
  gcongr
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  refine ⟨?_, ?_⟩
  · show (Planar.join (T - u) a b).count = n₁ + n₂
    rw [Planar.count_join, ha.1, hb.1]
  · show Planar.extantCount (Planar.join (T - u) a b) ∈ ({m₁ + m₂} : Set ℕ)
    rw [Planar.extantCount_join, mem_singleton_iff.1 ha.2, mem_singleton_iff.1 hb.2]
    rfl

/-- A sampled ancestor before `(n, m)` positive gives `(n + 1, m)` positive, for `ψ > 0`, `r < 1`. -/
theorem bdsrLaw_countExt_sa_pos (hpsi : 0 < psi) (hr1 : r < 1) {n m : ℕ}
    (hA : ∀ y, 0 < y → 0 < bdsrLaw hp y (Planar.countExt n m)) {T : ℝ} (hT : 0 < T) :
    0 < bdsrLaw hp T (Planar.countExt (n + 1) m) := by
  have hR := hp.rate_pos
  refine bdsrLaw_pos_of_event hp (Planar.measurableSet_countExt _ _) hT
    (fun u => ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) *
      bdsrLaw hp (T - u) (Planar.countExt n m))
    ((((bdsrLaw hp).measurable_coe (Planar.measurableSet_countExt n m)).comp
      (measurable_const.sub measurable_id)).const_mul _)
    (fun u hu => ENNReal.mul_pos
      (ENNReal.ofReal_pos.2 (div_pos (mul_pos hpsi (by linarith)) hR)).ne'
      (hA _ (sub_pos.2 hu)).ne') fun u hu => ?_
  have hy : T - u ≠ 0 := (sub_pos.2 hu).ne'
  rw [bdsrEvent_apply, bdsrSample_apply _ _ (Planar.measurableSet_countExt _ _)]
  refine le_trans ?_ le_add_self
  gcongr
  intro a ha
  refine ⟨?_, ?_⟩
  · show (Planar.sa (T - u) a).count = n + 1
    rw [Planar.count_sa, ha.1]
  · show Planar.extantCount (Planar.sa (T - u) a) ∈ ({m} : Set ℕ)
    rw [Planar.extantCount_sa hy]; exact ha.2

/-- **No sample with positive probability**, for `T > 0`, when `ρ < 1` or `μ > 0`. -/
theorem bdsrLaw_countExt_zero_zero_pos (hc : rho < 1 ∨ 0 < mu) {T : ℝ} (hT : 0 < T) :
    0 < bdsrLaw hp T (Planar.countExt 0 0) := by
  have hR := hp.rate_pos
  have hemp : Planar.empty ∈ Planar.countExt 0 0 := ⟨Planar.count_empty, by simp⟩
  rcases hc with hc | hc
  · rw [← bdsrStep_bdsrLaw hp, bdsrStep_apply _ T (Planar.measurableSet_countExt 0 0)]
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 - rho) * expMeasure (bdsRate lam mu psi) (Ici T) := by
          rw [expMeasure_Ici hR hT.le]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne'
            (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      _ = ∫⁻ u, (Ici T).indicator (fun _ => ENNReal.ofReal (1 - rho)) u
            ∂expMeasure (bdsRate lam mu psi) := by
          rw [lintegral_indicator_const measurableSet_Ici]
      _ ≤ _ := by
          refine lintegral_mono fun u => ?_
          by_cases hu : u ∈ Ici T
          · rw [indicator_of_mem hu, ite_eq_right (not_lt.2 (mem_Ici.1 hu))]
            simp only [bdsPresent, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hemp, mul_one]
            exact le_add_self
          · rw [indicator_of_notMem hu]; exact bot_le
  · refine bdsrLaw_pos_of_event hp (Planar.measurableSet_countExt 0 0) hT
      (fun _ => ENNReal.ofReal (mu / bdsRate lam mu psi)) measurable_const
      (fun _ _ => ENNReal.ofReal_pos.2 (div_pos hc hR)) fun u hu => ?_
    rw [bdsrEvent_apply, Measure.dirac_apply_of_mem hemp, mul_one]
    exact le_add_right (le_add_right le_add_self)

/-- **Fossils only, with positive probability**: `P_T(N = j, M = 0) > 0` for `j ≥ 1`, `T > 0`,
`λ, ψ > 0`, when `ρ < 1` or `μ + r ψ > 0`: with removal, `j` fossil tips; without, `j` sampled
ancestors and then no sample. -/
theorem bdsrLaw_countExt_fossil_pos (hl : 0 < lam) (hpsi : 0 < psi)
    (hc : rho < 1 ∨ 0 < mu + r * psi) :
    ∀ j, 1 ≤ j → ∀ T, 0 < T → 0 < bdsrLaw hp T (Planar.countExt j 0) := by
  rcases lt_or_eq_of_le hp.r_nonneg with hr | hr
  · intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun T hT => bdsrLaw_countExt_one_zero_pos hp hpsi hr hT
    | succ j hj ih =>
      intro T hT
      have h := bdsrLaw_countExt_birth_pos hp hl (n₁ := 1) (m₁ := 0) (n₂ := j) (m₂ := 0)
        (fun y hy => bdsrLaw_countExt_one_zero_pos hp hpsi hr hy) ih hT
      rwa [show 1 + j = j + 1 by omega] at h
  · subst hr
    have hc' : rho < 1 ∨ 0 < mu := by simpa using hc
    have key : ∀ j T, 0 < T → 0 < bdsrLaw hp T (Planar.countExt j 0) := by
      intro j
      induction j with
      | zero => exact fun T hT => bdsrLaw_countExt_zero_zero_pos hp hc' hT
      | succ j ih => exact fun T hT => bdsrLaw_countExt_sa_pos hp hpsi zero_lt_one ih hT
    exact fun j _ => key j

/-! ### Given the origin -/

section Origin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The labelled law of one lineage at the origin `T` on the trees whose samples at the present are
exactly `E`. -/
noncomputable def fbdOriginTaxaPiece (T : ℝ) (E : Finset ι) : Measure ((ι → ℝ) × SATree ι) :=
  (bdsrLabelled (ι := ι) hp T).restrict (taxaSet E)

/-- **The mass times `C(n, m)` is `P_T(N = n, M = m)`**, `n = card ι`, `m = card E`. -/
theorem fbdOriginTaxaPiece_univ (T : ℝ) (E : Finset ι) :
    fbdOriginTaxaPiece hp T E univ * ((Fintype.card ι).choose E.card : ℝ≥0∞)
      = bdsrLaw hp T (Planar.countExt (Fintype.card ι) E.card) := by
  have h := fbdOriginExtPiece_univ hp (ι := ι) T E.card
  rw [fbdOriginExtPiece, Measure.restrict_apply_univ] at h
  rw [fbdOriginTaxaPiece, Measure.restrict_apply_univ,
    measure_taxaSet_mul_choose _ (bdsrLabelled_taxaSet_map hp T), h]
  rfl

theorem one_le_choose_card (E : Finset ι) :
    (1 : ℝ≥0∞) ≤ ((Fintype.card ι).choose E.card : ℝ≥0∞) := by
  exact_mod_cast Nat.choose_pos E.card_le_univ

theorem fbdOriginTaxaPiece_univ_ne_top (T : ℝ) (E : Finset ι) :
    fbdOriginTaxaPiece hp T E univ ≠ ∞ := by
  refine ne_top_of_le_ne_top (measure_ne_top (bdsrLaw hp T)
    (Planar.countExt (Fintype.card ι) E.card)) ?_
  rw [← fbdOriginTaxaPiece_univ hp T E]
  exact le_mul_of_one_le_right' (one_le_choose_card E)

/-- **The mass is positive**, for `λ, ψ, ρ, T > 0` and `E` nonempty. -/
theorem fbdOriginTaxaPiece_univ_pos (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {T : ℝ}
    (hT : 0 < T) {E : Finset ι} (hE : E.Nonempty) : 0 < fbdOriginTaxaPiece hp T E univ := by
  have h := fbdOriginTaxaPiece_univ hp T E
  have hpos := bdsrLaw_countExt_pos hp hl hpsi hrho _ _ hE.card_pos E.card_le_univ T hT
  rw [← h] at hpos
  exact pos_of_ne_zero fun h0 => by simp [h0] at hpos

/-- **The fossilized birth-death law conditioned on the taxa, given the origin `T`**: the labelled law of
one lineage at `T` on `taxaSet E`, divided by its mass `P_T(N = n, M = m) / C(n, m)`. -/
noncomputable def fbdOriginTaxaLaw (T : ℝ) (E : Finset ι) : Measure ((ι → ℝ) × SATree ι) :=
  (fbdOriginTaxaPiece hp T E univ)⁻¹ • fbdOriginTaxaPiece hp T E

/-- **The law given the origin is a probability measure**, for `λ, ψ, ρ, T > 0`, `E` nonempty. -/
theorem isProbabilityMeasure_fbdOriginTaxaLaw (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho)
    {T : ℝ} (hT : 0 < T) {E : Finset ι} (hE : E.Nonempty) :
    IsProbabilityMeasure (fbdOriginTaxaLaw hp T E) :=
  ⟨by rw [fbdOriginTaxaLaw, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (fbdOriginTaxaPiece_univ_pos hp hl hpsi hrho hT hE).ne'
      (fbdOriginTaxaPiece_univ_ne_top hp T E)]⟩

/-- **The density of the law given the origin**: the labelled density of the forward process
(`saMeasure`, with `g(T)`) on the trees whose samples at the present are exactly `E`, over the
mass; for `λ, ψ > 0`, `T ≥ 0`. -/
theorem lintegral_fbdOriginTaxaLaw (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ} (hT : 0 ≤ T)
    (E : Finset ι) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdOriginTaxaLaw hp T E
      = (fbdOriginTaxaPiece hp T E univ)⁻¹ * (orientConst ι * ∫⁻ d in univ.pi fun _ => Icc 0 T,
          ∫⁻ t, (taxaSet E).indicator F (d, t) ∂saMeasure lam mu psi rho r T d
            ∂Measure.pi fun _ : ι => bdsTipRef) := by
  have hS := measurableSet_taxaSet E
  rw [fbdOriginTaxaLaw, lintegral_smul_measure, smul_eq_mul, fbdOriginTaxaPiece,
    ← lintegral_indicator hS, lintegral_bdsrLabelled hp hl hpsi hT (hF.indicator hS)]

end Origin

/-! ### Given the root age: the normaliser -/

/-- `F(k, j) = P_R(K = k, M = j, some sample)` for one lineage at `R`. -/
noncomputable def fbdRootTaxaF (R : ℝ) (k j : ℕ) : ℝ≥0∞ :=
  bdsrLaw hp R ({a : Planar | a.count ≠ 0} ∩ Planar.countExt (k + j) j)

theorem measurableSet_sampledCountExt (n j : ℕ) :
    MeasurableSet ({a : Planar | a.count ≠ 0} ∩ Planar.countExt n j) :=
  (measurable_fst (Set.to_countable {k : ℕ | k ≠ 0}).measurableSet).inter
    (Planar.measurableSet_countExt n j)

theorem fbdRootTaxaF_eq (R : ℝ) {k j : ℕ} (h : k + j ≠ 0) :
    fbdRootTaxaF hp R k j = bdsrLaw hp R (Planar.countExt (k + j) j) := by
  rw [fbdRootTaxaF]
  congr 1
  refine inter_eq_right.2 fun a ha => ?_
  simp only [mem_ofPred_eq]
  rw [ha.1]; exact h

/-- **`Z_{k,m}(R) = ∑_{k₁ + k₂ = k} ∑_{m₁ + m₂ = m} F(k₁, m₁) F(k₂, m₂)`**: the probability that two
lineages at `R` are both sampled, with `k` fossils and `m` extant samples in all. -/
noncomputable def fbdRootTaxaNorm (R : ℝ) (k m : ℕ) : ℝ≥0∞ :=
  ∑ p ∈ Finset.antidiagonal k, ∑ q ∈ Finset.antidiagonal m,
    fbdRootTaxaF hp R p.1 q.1 * fbdRootTaxaF hp R p.2 q.2

theorem fbdRootTaxaNorm_ne_top (R : ℝ) (k m : ℕ) : fbdRootTaxaNorm hp R k m ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun _ _ => ENNReal.sum_ne_top.2 fun _ _ =>
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- **Two lineages, both sampled, `n` samples, `m` of them extant: `Z_{n-m,m}(R)`.** -/
theorem bdsrLaw_prod_bothCount_extSum (R : ℝ) {n m : ℕ} (hmn : m ≤ n) :
    ((bdsrLaw hp R).prod (bdsrLaw hp R)) (Planar.bothCount n ∩ Planar.extSum m)
      = fbdRootTaxaNorm hp R (n - m) m := by
  set S : ℕ → ℕ → Set Planar := fun k j => {a : Planar | a.count ≠ 0} ∩ Planar.countExt (k + j) j
    with hS
  have e : Planar.bothCount n ∩ Planar.extSum m =
      ⋃ pq ∈ Finset.antidiagonal (n - m) ×ˢ Finset.antidiagonal m,
        S pq.1.1 pq.2.1 ×ˢ S pq.1.2 pq.2.2 := by
    ext z
    have h1 := Planar.extantCount_le_count z.1
    have h2 := Planar.extantCount_le_count z.2
    simp only [Planar.bothCount, Planar.both, Planar.extSum, Planar.countExt, hS, mem_inter_iff,
      mem_ofPred_eq, mem_iUnion, Finset.mem_product, Finset.mem_antidiagonal, mem_prod,
      mem_preimage, mem_singleton_iff, exists_prop, Prod.exists]
    constructor
    · rintro ⟨⟨hc, ha, hb⟩, he⟩
      exact ⟨z.1.count - Planar.extantCount z.1, z.2.count - Planar.extantCount z.2,
        Planar.extantCount z.1, Planar.extantCount z.2, ⟨by omega, by omega⟩,
        ⟨ha, by omega, rfl⟩, ⟨hb, by omega, rfl⟩⟩
    · rintro ⟨k₁, k₂, m₁, m₂, ⟨hk, hm⟩, ⟨ha, hca, hea⟩, ⟨hb, hcb, heb⟩⟩
      exact ⟨⟨by omega, ha, hb⟩, by omega⟩
  rw [e, measure_biUnion_finset, fbdRootTaxaNorm, Finset.sum_product]
  · simp only [Measure.prod_prod]; rfl
  · intro pq _ pq' _ hne
    refine Set.disjoint_left.2 fun z h h' => hne ?_
    simp only [hS, Planar.countExt, mem_prod, mem_inter_iff, mem_ofPred_eq, mem_preimage,
      mem_singleton_iff] at h h'
    obtain ⟨⟨-, h1, h2⟩, ⟨-, h3, h4⟩⟩ := h
    obtain ⟨⟨-, h1', h2'⟩, ⟨-, h3', h4'⟩⟩ := h'
    ext <;> omega
  · exact fun pq _ => (measurableSet_sampledCountExt _ _).prod (measurableSet_sampledCountExt _ _)

/-! ### Given the root age: the law -/

section Root

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable (lam mu psi rho r) in
/-- The root-age law (`fbdRootMass`: two lineages at the root age `R`, both sampled) on `n = card ι` samples
labelled by `ι`, on the trees whose samples at the present are exactly `E`. -/
noncomputable def fbdRootTaxaPiece (R : ℝ) (E : Finset ι) : Measure ((ι → ℝ) × SATree ι) :=
  ((orientConst ι * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2)) •
    saRootJoint (ι := ι) lam mu psi rho r R).restrict (taxaSet E)

variable (lam mu psi rho r) in
/-- **The fossilized birth-death law conditioned on the taxa, given the root age `R`**, the root a
bifurcation with a sample on each side: the root-age law on `taxaSet E`, divided by its mass
`Z_{n-m,m}(R) / C(n, m)`. -/
noncomputable def fbdRootTaxaLaw (R : ℝ) (E : Finset ι) : Measure ((ι → ℝ) × SATree ι) :=
  (fbdRootTaxaPiece lam mu psi rho r R E univ)⁻¹ • fbdRootTaxaPiece lam mu psi rho r R E

/-- The piece is the labelled law of the forward process on `taxaSet E`. -/
theorem fbdRootTaxaPiece_eq (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ}
    (hR : 0 < R) (E : Finset ι) :
    fbdRootTaxaPiece lam mu psi rho r R E = (bdsrRootLabelled (ι := ι) hp R).restrict (taxaSet E) := by
  rw [fbdRootTaxaPiece, bdsrRootLabelled_eq_saRootJoint hp hl hpsi hn hR]

/-- **The mass times `C(n, m)` is `Z_{n-m,m}(R)`**, `n = card ι ≥ 2`, `m = card E`, `λ, ψ, R > 0`. -/
theorem fbdRootTaxaPiece_univ (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ}
    (hR : 0 < R) (E : Finset ι) :
    fbdRootTaxaPiece lam mu psi rho r R E univ * ((Fintype.card ι).choose E.card : ℝ≥0∞)
      = fbdRootTaxaNorm hp R (Fintype.card ι - E.card) E.card := by
  rw [fbdRootTaxaPiece_eq hp hl hpsi hn hR, Measure.restrict_apply_univ,
    measure_taxaSet_mul_choose _ (bdsrRootLabelled_taxaSet_map hp R),
    bdsrRootLabelled_exactExtSet, bdsrLaw_prod_bothCount_extSum hp R E.card_le_univ]

include hp in
theorem fbdRootTaxaPiece_univ_ne_top (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι)
    {R : ℝ} (hR : 0 < R) (E : Finset ι) : fbdRootTaxaPiece lam mu psi rho r R E univ ≠ ∞ := by
  refine ne_top_of_le_ne_top (fbdRootTaxaNorm_ne_top hp R (Fintype.card ι - E.card) E.card) ?_
  rw [← fbdRootTaxaPiece_univ hp hl hpsi hn hR E]
  exact le_mul_of_one_le_right' (one_le_choose_card E)

/-- **The law given the root age is a probability measure** when `Z_{n-m,m}(R) > 0`: for every
`m ≥ 2` (`fbdRootTaxaNorm_pos`), and for `m = 1` when `ρ < 1` or `μ + r ψ > 0`
(`fbdRootTaxaNorm_one_pos`). -/
theorem isProbabilityMeasure_fbdRootTaxaLaw (hl : 0 < lam) (hpsi : 0 < psi)
    (hn : 2 ≤ Fintype.card ι) {R : ℝ} (hR : 0 < R) {E : Finset ι}
    (hZ : 0 < fbdRootTaxaNorm hp R (Fintype.card ι - E.card) E.card) :
    IsProbabilityMeasure (fbdRootTaxaLaw lam mu psi rho r R E) := by
  have h := fbdRootTaxaPiece_univ hp hl hpsi hn hR E
  have h0 : fbdRootTaxaPiece lam mu psi rho r R E univ ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h; rw [← h] at hZ; exact lt_irrefl _ hZ
  exact ⟨by rw [fbdRootTaxaLaw, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 (fbdRootTaxaPiece_univ_ne_top hp hl hpsi hn hR E)]⟩

variable (lam mu psi rho r) in
/-- **The density of the law given the root age**: the root-age law's density (`2 ^ (n - 1) / n! · g(R)²`
times `saRootMeasure d R`, the sampling times against `δ₀ + Leb` on `[0, R]`) on the trees whose
samples at the present are exactly `E`, over the mass. -/
theorem lintegral_fbdRootTaxaLaw (hn : 2 ≤ Fintype.card ι) (R : ℝ) (E : Finset ι)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdRootTaxaLaw lam mu psi rho r R E
      = (fbdRootTaxaPiece lam mu psi rho r R E univ)⁻¹ *
        (orientConst ι * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R,
            ∫⁻ t, (taxaSet E).indicator F (d, t) ∂saRootMeasure lam mu psi rho r d R
            ∂Measure.pi fun _ : ι => bdsTipRef) := by
  have hS := measurableSet_taxaSet E
  rw [fbdRootTaxaLaw, lintegral_smul_measure, smul_eq_mul, fbdRootTaxaPiece,
    ← lintegral_indicator hS, lintegral_smul_measure, smul_eq_mul,
    lintegral_saRootJoint hn R (hF.indicator hS)]

end Root

/-! ### Given the root age: the mass is positive -/

/-- **`Z_{n-m,m}(R) > 0` for `m ≥ 2`**, `λ, ψ, ρ, R > 0`: one extant sample on one side, the
rest on the other. -/
theorem fbdRootTaxaNorm_pos (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {R : ℝ} (hR : 0 < R)
    {n m : ℕ} (hm : 2 ≤ m) : 0 < fbdRootTaxaNorm hp R (n - m) m := by
  have hA : 0 < fbdRootTaxaF hp R 0 1 := by
    rw [fbdRootTaxaF_eq hp R (by omega)]
    exact bdsrLaw_countExt_pos hp hl hpsi hrho 1 1 le_rfl le_rfl R hR
  have hB : 0 < fbdRootTaxaF hp R (n - m) (m - 1) := by
    rw [fbdRootTaxaF_eq hp R (by omega)]
    exact bdsrLaw_countExt_pos hp hl hpsi hrho _ _ (by omega) (by omega) R hR
  have h1 : fbdRootTaxaF hp R 0 1 * fbdRootTaxaF hp R (n - m) (m - 1)
      ≤ ∑ q ∈ Finset.antidiagonal m, fbdRootTaxaF hp R 0 q.1 * fbdRootTaxaF hp R (n - m) q.2 :=
    Finset.single_le_sum (f := fun q : ℕ × ℕ => fbdRootTaxaF hp R 0 q.1 *
      fbdRootTaxaF hp R (n - m) q.2) (fun _ _ => bot_le) (a := (1, m - 1))
      (Finset.mem_antidiagonal.2 (by simp only; omega))
  have h2 : ∑ q ∈ Finset.antidiagonal m, fbdRootTaxaF hp R 0 q.1 * fbdRootTaxaF hp R (n - m) q.2
      ≤ fbdRootTaxaNorm hp R (n - m) m :=
    Finset.single_le_sum (f := fun p : ℕ × ℕ => ∑ q ∈ Finset.antidiagonal m,
      fbdRootTaxaF hp R p.1 q.1 * fbdRootTaxaF hp R p.2 q.2) (fun _ _ => bot_le) (a := (0, n - m))
      (Finset.mem_antidiagonal.2 (by simp only; omega))
  exact (ENNReal.mul_pos hA.ne' hB.ne').trans_le (h1.trans h2)

/-- **`Z_{n-1,1}(R) > 0` for `n ≥ 2`**, `λ, ψ, ρ, R > 0`, when `ρ < 1` or `μ + r ψ > 0`: the extant
sample on one side, fossils only on the other. -/
theorem fbdRootTaxaNorm_one_pos (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {R : ℝ}
    (hR : 0 < R) {n : ℕ} (hn : 2 ≤ n) (hc : rho < 1 ∨ 0 < mu + r * psi) :
    0 < fbdRootTaxaNorm hp R (n - 1) 1 := by
  have hA : 0 < fbdRootTaxaF hp R (n - 1) 0 := by
    rw [fbdRootTaxaF_eq hp R (by omega)]
    exact bdsrLaw_countExt_fossil_pos hp hl hpsi hc _ (by omega) R hR
  have hB : 0 < fbdRootTaxaF hp R 0 1 := by
    rw [fbdRootTaxaF_eq hp R (by omega)]
    exact bdsrLaw_countExt_pos hp hl hpsi hrho 1 1 le_rfl le_rfl R hR
  have h1 : fbdRootTaxaF hp R (n - 1) 0 * fbdRootTaxaF hp R 0 1
      ≤ ∑ q ∈ Finset.antidiagonal 1, fbdRootTaxaF hp R (n - 1) q.1 * fbdRootTaxaF hp R 0 q.2 :=
    Finset.single_le_sum (f := fun q : ℕ × ℕ => fbdRootTaxaF hp R (n - 1) q.1 *
      fbdRootTaxaF hp R 0 q.2) (fun _ _ => bot_le) (a := (0, 1))
      (Finset.mem_antidiagonal.2 rfl)
  have h2 : ∑ q ∈ Finset.antidiagonal 1, fbdRootTaxaF hp R (n - 1) q.1 * fbdRootTaxaF hp R 0 q.2
      ≤ fbdRootTaxaNorm hp R (n - 1) 1 :=
    Finset.single_le_sum (f := fun p : ℕ × ℕ => ∑ q ∈ Finset.antidiagonal 1,
      fbdRootTaxaF hp R p.1 q.1 * fbdRootTaxaF hp R p.2 q.2) (fun _ _ => bot_le) (a := (n - 1, 0))
      (Finset.mem_antidiagonal.2 (by simp only; omega))
  exact (ENNReal.mul_pos hA.ne' hB.ne').trans_le (h1.trans h2)

section RootPos

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

include hp in
/-- **The law given the root age is a probability measure for `m ≥ 2`**, `λ, ψ, ρ, R > 0`. -/
theorem isProbabilityMeasure_fbdRootTaxaLaw' (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho)
    {R : ℝ} (hR : 0 < R) {E : Finset ι} (hE : 2 ≤ E.card) :
    IsProbabilityMeasure (fbdRootTaxaLaw lam mu psi rho r R E) :=
  isProbabilityMeasure_fbdRootTaxaLaw hp hl hpsi (hE.trans E.card_le_univ) hR
    (fbdRootTaxaNorm_pos hp hl hpsi hrho hR hE)

include hp in
/-- **The law given the root age is a probability measure for `m = 1`**, `n ≥ 2`, `λ, ψ, ρ, R > 0`,
when `ρ < 1` or `μ + r ψ > 0`. -/
theorem isProbabilityMeasure_fbdRootTaxaLaw_one (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho)
    {R : ℝ} (hR : 0 < R) (hn : 2 ≤ Fintype.card ι) (hc : rho < 1 ∨ 0 < mu + r * psi)
    {E : Finset ι} (hE : E.card = 1) :
    IsProbabilityMeasure (fbdRootTaxaLaw lam mu psi rho r R E) := by
  refine isProbabilityMeasure_fbdRootTaxaLaw hp hl hpsi hn hR ?_
  rw [hE]
  exact fbdRootTaxaNorm_one_pos hp hl hpsi hrho hR hn hc

end RootPos

end PhyloLean
