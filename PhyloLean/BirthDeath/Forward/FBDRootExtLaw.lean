import PhyloLean.BirthDeath.Forward.FBDExtLaw
import PhyloLean.BirthDeath.Forward.RootLawSA

/-!
# The fossilized birth-death law given the root age, conditioned on the number of extant samples

The root-age form of the law of #40: two independent lineages of the process with removal
probability `r` start at the root age `R`, conditioned on a sample on each side of the root and on
`m` samples at the present; the fossils stay random. It is the root-age law (`fbdRootLaw`) conditioned on
the number of extant samples.

**The normaliser.** Let `Fᵢ = P_R(some sample, M = i)` for one lineage. For `i ≥ 1` this is
`P_R(M = i) = K (1 - u) u^{i-1}` (`bdsrExtProb_eq`); for `i = 0` it is `P_R(M = 0) - p₀(R) =
1 - K - p₀(R)`. Both sides are independent, so the probability of `m` extant samples with both
sides sampled is the convolution `∑_{i + j = m} Fᵢ Fⱼ` (`fbdRootMass_exactExt`), which is

  **`Zₘ(R) = 2 a₀ b u^{m-1} + (m - 1) b² u^{m-2}`**, `b = K (1 - u)`, `a₀ = 1 - K - p₀(R)`

(`fbdRootExtNorm_eq`), with `K`, `u` at `R` and `μ' = μ + r ψ`: `O(1)`.

**The origin form.** Given the origin `T` instead, the law is the labelled law of one lineage at
`T` on the trees with exactly `m` extant samples, over `P_T(M = m) = K (1 - u) u^{m-1}`
(`fbdOriginExtLaw`, `fbdOriginExtMass_univ`), a probability measure for `λ, ρ, T > 0`.

| Object | Meaning |
|---|---|
| `extCountTree m` | the trees (any number of samples) with exactly `m` extant samples |
| `fbdRootExtF R i` | `Fᵢ`, in closed form |
| `fbdRootExtNorm R m` | `∑_{i + j = m} Fᵢ Fⱼ` |
| `fbdRootExtLaw m R` | **the law: the root-age law's mass on `extCountTree m`, over `Zₘ(R)`** |
| `fbdOriginExtLaw hp T m` | **the origin form**, over `P_T(M = m)` |

| Theorem | Statement |
|---|---|
| `bdsrRootLabelled_exactExtSet` | labelled, the event is "`M₁ + M₂ = m`, both sides sampled" |
| `fbdRootMass_exactExt` | **its mass is the convolution of the `Fᵢ`** |
| `fbdRootExtNorm_eq` | **`Zₘ(R) = 2 a₀ b u^{m-1} + (m - 1) b² u^{m-2}`** |
| `fbdRootExtNorm_pos` | `Zₘ(R) > 0` for `m ≥ 2` |
| `isProbabilityMeasure_fbdRootExtLaw`, `lintegral_fbdRootExtLaw` | **a probability measure; its density** |
| `fbdRootExtNorm_one_pos` | `Z₁(R) > 0` when `ρ < 1` or `μ + r ψ > 0` |
| `fbdOriginExtMass_univ` | given the origin, the mass is `P_T(M = m)` |
| `isProbabilityMeasure_fbdOriginExtLaw`, `lintegral_fbdOriginExtLaw` | **the origin form: a probability measure; its density** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-- The trees with exactly `m` samples at the present, for any number of samples. -/
def extCountTree (m : ℕ) : Set FBDTree := {x | x.2 ∈ exactExtSet m}

theorem measurableSet_extCountTree (m : ℕ) : MeasurableSet (extCountTree m) :=
  measurableSet_sigma_iff.2 fun _ => measurableSet_exactExtSet m

/-- Two lineages with `m` extant samples in all. -/
def Planar.extSum (m : ℕ) : Set (Planar × Planar) :=
  {z | Planar.extantCount z.1 + Planar.extantCount z.2 = m}

theorem Planar.measurableSet_extSum (m : ℕ) : MeasurableSet (Planar.extSum m) :=
  ((Planar.measurable_extantCount.comp measurable_fst).add
    (Planar.measurable_extantCount.comp measurable_snd)) (measurableSet_singleton m)

theorem Planar.extantCount_le_count (a : Planar) : Planar.extantCount a ≤ a.count := by
  unfold Planar.extantCount
  calc ∑ i ∈ Finset.range a.count, (if a.2.1 i = 0 then 1 else 0)
      ≤ ∑ _i ∈ Finset.range a.count, 1 :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
    _ = a.count := by simp

variable (hp : BdsrParams lam mu psi rho r)

section Labelled

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Labelled, the event of `m` extant samples is `M₁ + M₂ = m` with both sides sampled.** -/
theorem bdsrRootLabelled_exactExtSet (R : ℝ) (m : ℕ) :
    bdsrRootLabelled (ι := ι) hp R (exactExtSet m)
      = ((bdsrLaw hp R).prod (bdsrLaw hp R))
          (Planar.bothCount (Fintype.card ι) ∩ Planar.extSum m) := by
  have hn : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  have hcard : Fintype.card (Fin (Fintype.card ι - 1 + 1) ≃ ι) = (Fintype.card ι).factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hn])), Fintype.card_fin, hn]
  have hE := measurableSet_exactExtSet (ι := ι) m
  have he : ∀ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
      ((((bdsrLaw hp R).prod (bdsrLaw hp R)).restrict
        (Planar.bothCount (Fintype.card ι - 1 + 1))).map
          (fun z => saLabelledOf e (Planar.join R z.1 z.2))) (exactExtSet m)
        = ((bdsrLaw hp R).prod (bdsrLaw hp R))
            (Planar.bothCount (Fintype.card ι) ∩ Planar.extSum m) := fun e => by
    rw [Measure.map_apply (measurable_saLabelledOf_join _ R) hE,
      Measure.restrict_apply (hE.preimage (measurable_saLabelledOf_join _ R))]
    congr 1
    ext z
    simp only [mem_inter_iff, mem_preimage, Planar.extSum, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have hc : (Planar.join R z.1 z.2).count = Fintype.card ι - 1 + 1 := by
        rw [Planar.count_join]; exact h2.1
      have := extAges_saLabelledOf e hc
      simp only [exactExtSet, mem_preimage, mem_singleton_iff] at h1
      rw [hn] at h2
      exact ⟨h2, by rw [← Planar.extantCount_join R, ← this, h1]⟩
    · rintro ⟨h2, h3⟩
      have h2' : z ∈ Planar.bothCount (Fintype.card ι - 1 + 1) := by rw [hn]; exact h2
      have hc : (Planar.join R z.1 z.2).count = Fintype.card ι - 1 + 1 := by
        rw [Planar.count_join]; exact h2'.1
      refine ⟨?_, h2'⟩
      simp only [exactExtSet, mem_preimage, mem_singleton_iff]
      rw [extAges_saLabelledOf e hc, Planar.extantCount_join, h3]
  rw [bdsrRootLabelled, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [hcard, ← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp),
    one_mul]

end Labelled

/-! ### The normaliser -/

/-- `Fᵢ = P_R(some sample, M = i)`, as a measure. -/
noncomputable def fbdRootExtFE (R : ℝ) (i : ℕ) : ℝ≥0∞ :=
  bdsrLaw hp R ({a : Planar | a.count ≠ 0} ∩ Planar.extantCount ⁻¹' {i})

theorem measurableSet_sampledExt (i : ℕ) :
    MeasurableSet ({a : Planar | a.count ≠ 0} ∩ Planar.extantCount ⁻¹' {i}) :=
  (measurable_fst (Set.to_countable {k : ℕ | k ≠ 0}).measurableSet).inter
    (Planar.measurable_extantCount (measurableSet_singleton i))

/-- **The mass of `m` extant samples with both sides sampled is the convolution of the `Fᵢ`.** -/
theorem bdsrLaw_prod_both_extSum (R : ℝ) (m : ℕ) :
    ((bdsrLaw hp R).prod (bdsrLaw hp R)) (Planar.both ∩ Planar.extSum m)
      = ∑ i ∈ Finset.range (m + 1), fbdRootExtFE hp R i * fbdRootExtFE hp R (m - i) := by
  have e : Planar.both ∩ Planar.extSum m = ⋃ i ∈ Finset.range (m + 1),
      ({a : Planar | a.count ≠ 0} ∩ Planar.extantCount ⁻¹' {i}) ×ˢ
        ({a : Planar | a.count ≠ 0} ∩ Planar.extantCount ⁻¹' {m - i}) := by
    ext z
    simp only [Planar.both, Planar.extSum, mem_inter_iff, mem_ofPred_eq, mem_iUnion,
      Finset.mem_range, mem_prod, mem_preimage, mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨Planar.extantCount z.1, by omega, ⟨h1, rfl⟩, h2, by omega⟩
    · rintro ⟨i, hi, ⟨h1, h3⟩, h2, h4⟩
      exact ⟨⟨h1, h2⟩, by omega⟩
  rw [e, measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun i _ => Measure.prod_prod _ _
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun z hi hj => hij (hi.1.2.symm.trans hj.1.2)
  · exact fun i _ => (measurableSet_sampledExt i).prod (measurableSet_sampledExt (m - i))

/-- `Fᵢ` in closed form: `1 - K - p₀(R)` at `0`, `K (1 - u) u^{i-1}` at `i ≥ 1`. -/
noncomputable def fbdRootExtF (lam mu psi rho r R : ℝ) : ℕ → ℝ
  | 0 => 1 - extK lam (mu + r * psi) rho R - bdsP0 lam mu psi rho R
  | i + 1 => extantPmf lam (mu + r * psi) rho R (i + 1)

theorem fbdRootExtFE_eq (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 ≤ R) (i : ℕ) :
    fbdRootExtFE hp R i = ENNReal.ofReal (fbdRootExtF lam mu psi rho r R i) := by
  have hM : ∀ i, bdsrLaw hp R (Planar.extantCount ⁻¹' {i})
      = ENNReal.ofReal (extantPmf lam (mu + r * psi) rho R i) := fun i => by
    rw [← bdsrExtProb_eq hp hR, bdsrExtProb, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  cases i with
  | succ i =>
    rw [fbdRootExtF, ← hM, fbdRootExtFE]
    congr 1
    ext a
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
      and_iff_right_iff_imp]
    intro h h0
    have := Planar.extantCount_le_count a
    omega
  | zero =>
    have hsplit : Planar.extantCount ⁻¹' {0} =
        ({a : Planar | a.count ≠ 0} ∩ Planar.extantCount ⁻¹' {0}) ∪ Planar.noSample := by
      ext a
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
        Planar.noSample]
      constructor
      · intro h; by_cases hc : a.count = 0
        · exact Or.inr hc
        · exact Or.inl ⟨hc, h⟩
      · rintro (⟨-, h⟩ | h)
        · exact h
        · have := Planar.extantCount_le_count a; omega
    have hdisj : Disjoint ({a : Planar | a.count ≠ 0} ∩ Planar.extantCount ⁻¹' {0})
        Planar.noSample := Set.disjoint_left.2 fun a h1 h2 => h1.1 h2
    have h0 := hM 0
    rw [hsplit, measure_union hdisj Planar.measurableSet_noSample] at h0
    have hP0 : bdsrLaw hp R Planar.noSample = ENNReal.ofReal (bdsP0 lam mu psi rho R) := by
      rw [← bdsrExt_eq_bdsP0 hp hl hpsi hR, bdsrExt, bdsrExtE,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hP0] at h0
    rw [fbdRootExtFE, fbdRootExtF]
    have hne : ENNReal.ofReal (bdsP0 lam mu psi rho R) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hnn : 0 ≤ bdsP0 lam mu psi rho R := by
      rw [← bdsrExt_eq_bdsP0 hp hl hpsi hR]; exact ENNReal.toReal_nonneg
    rw [ENNReal.eq_sub_of_add_eq hne h0, extantPmf, ← ENNReal.ofReal_sub _ hnn]

/-- **The normaliser**: `∑_{i + j = m} Fᵢ Fⱼ`, the probability that two lineages at `R` are both
sampled with `m` extant samples in all. -/
noncomputable def fbdRootExtNorm (lam mu psi rho r R : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), fbdRootExtF lam mu psi rho r R i * fbdRootExtF lam mu psi rho r R (m - i)

include hp in
theorem fbdRootExtF_nonneg {R : ℝ} (hl : 0 < lam) (hpsi : 0 < psi) (hR : 0 ≤ R) (i : ℕ) :
    0 ≤ fbdRootExtF lam mu psi rho r R i := by
  have hK1 : 0 ≤ 1 - extK lam (mu + r * psi) rho R := by
    have := bdsrExtProb_nonneg hp R 0
    rwa [bdsrExtProb_eq hp hR 0] at this
  cases i with
  | succ i =>
    have h := bdsrExtProb_nonneg hp R (i + 1)
    rwa [bdsrExtProb_eq hp hR] at h
  | zero =>
    have hsub : Planar.noSample ⊆ Planar.extantCount ⁻¹' {0} := fun a ha => by
      have := Planar.extantCount_le_count a
      simp only [Planar.noSample, mem_ofPred_eq] at ha
      simp only [mem_preimage, mem_singleton_iff]; omega
    have h := measure_mono (μ := bdsrLaw hp R) hsub
    have hP0 : bdsrLaw hp R Planar.noSample = ENNReal.ofReal (bdsP0 lam mu psi rho R) := by
      rw [← bdsrExt_eq_bdsP0 hp hl hpsi hR, bdsrExt, bdsrExtE,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hM : bdsrLaw hp R (Planar.extantCount ⁻¹' {0})
        = ENNReal.ofReal (1 - extK lam (mu + r * psi) rho R) := by
      rw [← extantPmf, ← bdsrExtProb_eq hp hR, bdsrExtProb,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hP0, hM, ENNReal.ofReal_le_ofReal_iff hK1] at h
    simp only [fbdRootExtF]; linarith

include hp in
theorem fbdRootExtNorm_nonneg {R : ℝ} (hl : 0 < lam) (hpsi : 0 < psi) (hR : 0 ≤ R) (m : ℕ) :
    0 ≤ fbdRootExtNorm lam mu psi rho r R m :=
  Finset.sum_nonneg fun i _ => mul_nonneg (fbdRootExtF_nonneg hp hl hpsi hR i)
    (fbdRootExtF_nonneg hp hl hpsi hR (m - i))

include hp in
/-- **The mass of the root-age law on the trees with `m` extant samples is `Zₘ(R)`**, for `λ, ψ, R > 0`. -/
theorem fbdRootMass_exactExt (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 < R) (m : ℕ) :
    fbdRootMass lam mu psi rho r R (extCountTree m)
      = ENNReal.ofReal (fbdRootExtNorm lam mu psi rho r R m) := by
  have hT := Planar.measurableSet_both.inter (Planar.measurableSet_extSum m)
  rw [fbdRootMass_eq_forward hp hl hpsi hR (measurableSet_extCountTree m)]
  have e : ∀ k : ℕ, bdsrRootLabelled (ι := Fin (k + 2)) hp R (FBDTree.mk k ⁻¹' extCountTree m)
      = ((bdsrLaw hp R).prod (bdsrLaw hp R))
          (Planar.bothCount (k + 2) ∩ (Planar.both ∩ Planar.extSum m)) := fun k => by
    have h := bdsrRootLabelled_exactExtSet (ι := Fin (k + 2)) hp R m
    rw [Fintype.card_fin] at h
    rw [← inter_assoc, inter_eq_left.2 (fun z hz => hz.2 : Planar.bothCount (k + 2) ⊆ Planar.both)]
    exact h
  rw [tsum_congr e, tsum_bothCount_inter _ hT inter_subset_left, bdsrLaw_prod_both_extSum,
    fbdRootExtNorm, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg
      (fbdRootExtF_nonneg hp hl hpsi hR.le i) (fbdRootExtF_nonneg hp hl hpsi hR.le (m - i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fbdRootExtFE_eq hp hl hpsi hR.le, fbdRootExtFE_eq hp hl hpsi hR.le,
    ← ENNReal.ofReal_mul (fbdRootExtF_nonneg hp hl hpsi hR.le i)]

/-- **`Zₘ(R) = 2 a₀ b u^{m-1} + (m - 1) b² u^{m-2}`**, `m = j + 1`, `b = K (1 - u)`,
`a₀ = 1 - K - p₀(R)`. -/
theorem fbdRootExtNorm_eq (R : ℝ) (j : ℕ) :
    fbdRootExtNorm lam mu psi rho r R (j + 1)
      = 2 * fbdRootExtF lam mu psi rho r R 0 *
          (extK lam (mu + r * psi) rho R * (1 - extU lam (mu + r * psi) rho R) *
            extU lam (mu + r * psi) rho R ^ j)
        + j * (extK lam (mu + r * psi) rho R * (1 - extU lam (mu + r * psi) rho R)) ^ 2 *
            extU lam (mu + r * psi) rho R ^ (j - 1) := by
  set b := extK lam (mu + r * psi) rho R * (1 - extU lam (mu + r * psi) rho R)
  set u := extU lam (mu + r * psi) rho R
  have hF : ∀ n, fbdRootExtF lam mu psi rho r R (n + 1) = b * u ^ n := fun n => by
    simp only [fbdRootExtF, extantPmf, b, u]
  rw [fbdRootExtNorm, Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ i ∈ Finset.range j, fbdRootExtF lam mu psi rho r R (i + 1) *
      fbdRootExtF lam mu psi rho r R (j + 1 - (i + 1)) = j * b ^ 2 * u ^ (j - 1) := by
    rw [Finset.sum_congr rfl fun i hi => (show fbdRootExtF lam mu psi rho r R (i + 1) *
        fbdRootExtF lam mu psi rho r R (j + 1 - (i + 1)) = b ^ 2 * u ^ (j - 1) by
      have hi' := Finset.mem_range.1 hi
      rw [show j + 1 - (i + 1) = (j - i - 1) + 1 by omega, hF, hF,
        show j - 1 = i + (j - i - 1) by omega, pow_add]
      ring)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hmid, Nat.sub_zero, Nat.sub_self, hF]
  ring

theorem extPhi_pos (δ : ℝ) {h : ℝ} (hh : 0 < h) : 0 < extPhi δ h :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun s => Real.exp (δ * s)).intervalIntegrable _ _)
    (fun _ _ => Real.exp_pos _) hh

include hp in
/-- **`Zₘ(R) > 0` for `m ≥ 2`**, `λ, ψ, ρ, R > 0`: two lineages each with an extant sample. -/
theorem fbdRootExtNorm_pos (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {R : ℝ}
    (hR : 0 < R) {j : ℕ} (hj : 1 ≤ j) : 0 < fbdRootExtNorm lam mu psi rho r R (j + 1) := by
  set mu' := mu + r * psi
  have hD := extD_pos (mu' := mu') hl.le hrho.le hR.le
  have hK : 0 < extK lam mu' rho R := div_pos (mul_pos hrho (Real.exp_pos _)) hD
  have hu0 : 0 < extU lam mu' rho R :=
    div_pos (mul_pos (mul_pos hl hrho) (extPhi_pos _ hR)) hD
  have hu1 := extU_lt_one (mu' := mu') hl.le hrho.le hR.le
  have hb : 0 < extK lam mu' rho R * (1 - extU lam mu' rho R) := mul_pos hK (by linarith)
  have hF0 := fbdRootExtF_nonneg hp hl hpsi hR.le 0
  rw [fbdRootExtNorm_eq]
  have : (0 : ℝ) < j := by exact_mod_cast hj
  positivity

/-! ### The law -/

/-- **The fossilized birth-death law given the root age `R`, conditioned on `m` extant samples and a sample
on each side of the root**: the root-age law's unnormalised mass on `extCountTree m`, over `Zₘ(R)`. -/
noncomputable def fbdRootExtLaw (lam mu psi rho r R : ℝ) (m : ℕ) : Measure FBDTree :=
  (ENNReal.ofReal (fbdRootExtNorm lam mu psi rho r R m))⁻¹ •
    (fbdRootMass lam mu psi rho r R).restrict (extCountTree m)

include hp in
/-- **The law is a probability measure** when `Zₘ(R) > 0`: for every `m ≥ 2`
(`fbdRootExtNorm_pos`), and for `m = 1` when `ρ < 1` or `μ + r ψ > 0`
(`fbdRootExtNorm_one_pos`). -/
theorem isProbabilityMeasure_fbdRootExtLaw (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 < R)
    {m : ℕ} (hZ : 0 < fbdRootExtNorm lam mu psi rho r R m) :
    IsProbabilityMeasure (fbdRootExtLaw lam mu psi rho r R m) :=
  ⟨by rw [fbdRootExtLaw, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    fbdRootMass_exactExt hp hl hpsi hR]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top⟩

/-- **The density of the law**: the root-age law's density on the trees with exactly `m` extant samples,
over `Zₘ(R)`. -/
theorem lintegral_fbdRootExtLaw (R : ℝ) (m : ℕ) {F : FBDTree → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂fbdRootExtLaw lam mu psi rho r R m
      = (ENNReal.ofReal (fbdRootExtNorm lam mu psi rho r R m))⁻¹ *
        ∑' k : ℕ, orientConst (Fin (k + 2)) * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R,
            ∫⁻ t, (extCountTree m).indicator F ⟨k, (d, t)⟩ ∂saRootMeasure lam mu psi rho r d R
            ∂Measure.pi fun _ : Fin (k + 2) => bdsTipRef := by
  rw [fbdRootExtLaw, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_indicator (measurableSet_extCountTree m),
    lintegral_fbdRootMass _ _ _ _ _ _ (hF.indicator (measurableSet_extCountTree m))]

/-! ### The origin form -/

section Origin

/-- The labelled law at the origin `T` on the trees with `n = card ι` samples, exactly `m` of them
extant. -/
noncomputable def fbdOriginExtPiece (T : ℝ) (m : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] : Measure ((ι → ℝ) × SATree ι) :=
  (bdsrLabelled (ι := ι) hp T).restrict (exactExtSet m)

theorem fbdOriginExtPiece_univ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (T : ℝ)
    (m : ℕ) : fbdOriginExtPiece hp T m ι univ
      = bdsrLaw hp T ({a : Planar | a.count = Fintype.card ι} ∩ Planar.extantCount ⁻¹' {m}) := by
  have hn : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  have hcard : Fintype.card (Fin (Fintype.card ι - 1 + 1) ≃ ι) = (Fintype.card ι).factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hn])), Fintype.card_fin, hn]
  have hE := measurableSet_exactExtSet (ι := ι) m
  have he : ∀ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
      (((bdsrLaw hp T).restrict {a : Planar | a.count = Fintype.card ι - 1 + 1}).map
        (saLabelledOf e)) (exactExtSet m)
        = bdsrLaw hp T ({a : Planar | a.count = Fintype.card ι} ∩ Planar.extantCount ⁻¹' {m}) :=
    fun e => by
    rw [Measure.map_apply (measurable_saLabelledOf e) hE,
      Measure.restrict_apply (hE.preimage (measurable_saLabelledOf e))]
    congr 1
    ext a
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, exactExtSet, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rw [extAges_saLabelledOf e h2] at h1
      exact ⟨by rw [← hn]; exact h2, h1⟩
    · rintro ⟨h2, h1⟩
      have h2' : a.count = Fintype.card ι - 1 + 1 := by rw [hn]; exact h2
      exact ⟨by rw [extAges_saLabelledOf e h2']; exact h1, h2'⟩
  rw [fbdOriginExtPiece, Measure.restrict_apply MeasurableSet.univ, univ_inter, bdsrLabelled,
    smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [hcard, ← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp),
    one_mul]

/-- The pieces summed over the number of samples. -/
noncomputable def fbdOriginExtMass (T : ℝ) (m : ℕ) : Measure FBDExtSpace :=
  Measure.sum fun k => (fbdOriginExtPiece hp T m (Fin (k + 1))).map
    fun p => (⟨k, p⟩ : FBDExtSpace)

/-- **The mass is `P_T(M = m)`**, `m ≥ 1`. -/
theorem fbdOriginExtMass_univ (T : ℝ) {m : ℕ} (hm : m ≠ 0) :
    fbdOriginExtMass hp T m univ = bdsrLaw hp T (Planar.extantCount ⁻¹' {m}) := by
  rw [fbdOriginExtMass, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.map_apply (measurable_sigmaMk_ext _) MeasurableSet.univ, preimage_univ,
    fbdOriginExtPiece_univ, Fintype.card_fin]
  have hS : ∀ k : ℕ, MeasurableSet ({a : Planar | a.count = k + 1} ∩ Planar.extantCount ⁻¹' {m}) :=
    fun k => (measurable_fst (measurableSet_singleton _)).inter
      (Planar.measurable_extantCount (measurableSet_singleton m))
  rw [← measure_iUnion (fun i j hij => ?_) hS]
  · congr 1
    ext a
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨k, -, h⟩; exact h
    · intro h
      refine ⟨a.count - 1, ?_, h⟩
      have := Planar.extantCount_le_count a
      omega
  · refine Set.disjoint_left.2 fun a ha hb => hij ?_
    have := ha.1.symm.trans hb.1
    omega

/-- **The fossilized birth-death law given the origin `T`, conditioned on `m` extant samples**: the
labelled law at `T` on the trees with exactly `m` extant samples, over
`P_T(M = m) = K (1 - u) u^{m-1}`. -/
noncomputable def fbdOriginExtLaw (T : ℝ) (m : ℕ) : Measure FBDExtSpace :=
  (ENNReal.ofReal (extantPmf lam (mu + r * psi) rho T m))⁻¹ • fbdOriginExtMass hp T m

/-- **The law is a probability measure**, for `λ, ρ, T > 0`, `m ≥ 1`. -/
theorem isProbabilityMeasure_fbdOriginExtLaw (hl : 0 < lam) (hrho : 0 < rho) {T : ℝ} (hT : 0 < T)
    {m : ℕ} (hm : m ≠ 0) : IsProbabilityMeasure (fbdOriginExtLaw hp T m) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set mu' := mu + r * psi
  have hD := extD_pos (mu' := mu') hl.le hrho.le hT.le
  have hK : 0 < extK lam mu' rho T := div_pos (mul_pos hrho (Real.exp_pos _)) hD
  have hu0 : 0 < extU lam mu' rho T :=
    div_pos (mul_pos (mul_pos hl hrho) (extPhi_pos _ hT)) hD
  have hu1 := extU_lt_one (mu' := mu') hl.le hrho.le hT.le
  have hP : 0 < extantPmf lam mu' rho T (j + 1) := by
    simp only [extantPmf]
    have : 0 < 1 - extU lam mu' rho T := by linarith
    positivity
  refine ⟨?_⟩
  rw [fbdOriginExtLaw, smul_apply, smul_eq_mul, fbdOriginExtMass_univ hp T hm,
    ← bdsrExtProb_eq hp hT.le, bdsrExtProb, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hP' : bdsrLaw hp T (Planar.extantCount ⁻¹' {j + 1}) ≠ 0 := by
    have := bdsrExtProb_eq hp hT.le (j + 1)
    rw [bdsrExtProb] at this
    intro h0; rw [h0, ENNReal.toReal_zero] at this; linarith
  exact ENNReal.inv_mul_cancel hP' (measure_ne_top _ _)

/-- **The density of the law given the origin**: on `n = k + 1` samples, the labelled density of
the forward process (`saMeasure`, with `g(T)`) on the trees with exactly `m` extant samples, over
`P_T(M = m)`; for `λ, ψ > 0`, `T ≥ 0`. -/
theorem lintegral_fbdOriginExtLaw (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ} (hT : 0 ≤ T) (m : ℕ)
    {F : FBDExtSpace → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂fbdOriginExtLaw hp T m
      = (ENNReal.ofReal (extantPmf lam (mu + r * psi) rho T m))⁻¹ * ∑' k,
          orientConst (Fin (k + 1)) * ∫⁻ d in univ.pi fun _ => Icc 0 T,
            ∫⁻ t, (exactExtSet m).indicator (fun p => F ⟨k, p⟩) (d, t)
              ∂saMeasure lam mu psi rho r T d ∂Measure.pi fun _ : Fin (k + 1) => bdsTipRef := by
  rw [fbdOriginExtLaw, lintegral_smul_measure, smul_eq_mul, fbdOriginExtMass,
    lintegral_sum_measure]
  congr 1
  refine tsum_congr fun k => ?_
  rw [lintegral_map hF (measurable_sigmaMk_ext k), fbdOriginExtPiece,
    ← lintegral_indicator (measurableSet_exactExtSet m)]
  exact lintegral_bdsrLabelled hp hl hpsi hT (F := (exactExtSet m).indicator fun p => F ⟨k, p⟩)
    ((hF.comp (measurable_sigmaMk_ext k)).indicator (measurableSet_exactExtSet m))

end Origin

/-! ### `Z₁(R) > 0`: a side of the root with fossils only -/

theorem exp_sub_one_eq_mul_extPhi (δ h : ℝ) : Real.exp (δ * h) - 1 = δ * extPhi δ h := by
  by_cases hδ : δ = 0
  · simp [hδ]
  · rw [extPhi_eq hδ]; field_simp

/-- **`P_h(M = 0) = 1 - K = (1 - ρ + ρ μ' φ(h))/D`**: positive for `h > 0` when `ρ < 1` or
`μ' > 0`. -/
theorem one_sub_extK_pos {lam mu' rho h : ℝ} (hl : 0 ≤ lam) (hmu : 0 ≤ mu') (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) (hh : 0 < h) (hc : rho < 1 ∨ 0 < mu') : 0 < 1 - extK lam mu' rho h := by
  have hD := extD_pos (mu' := mu') hl hrho.le hh.le
  have hφ := extPhi_pos (lam - mu') hh
  have e : 1 - extK lam mu' rho h = (1 - rho + rho * mu' * extPhi (lam - mu') h) / extD lam mu' rho h := by
    unfold extK
    rw [eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']
    have := exp_sub_one_eq_mul_extPhi (lam - mu') h
    unfold extD
    linear_combination (-rho) * this
  rw [e]
  refine div_pos ?_ hD
  rcases hc with h1 | h1
  · have : 0 ≤ rho * mu' * extPhi (lam - mu') h := by positivity
    linarith
  · have := mul_pos (mul_pos hrho h1) hφ
    linarith

include hp in
/-- **`F₀ = P_R(some sample, no extant sample) > 0`** for `R > 0`, `λ, ψ, ρ > 0`, when `ρ < 1` or
`μ + r ψ > 0`: a sampling before the present, with removal, or without removal and then no extant
sample. -/
theorem fbdRootExtFE_zero_pos (hpsi : 0 < psi) (hrho : 0 < rho) {R : ℝ}
    (hR : 0 < R) (hc : rho < 1 ∨ 0 < mu + r * psi) : 0 < fbdRootExtFE hp R 0 := by
  have hRt := hp.rate_pos
  set S := {a : Planar | a.count ≠ 0} ∩ Planar.extantCount ⁻¹' {0}
  have hS : MeasurableSet S := measurableSet_sampledExt 0
  have hM0 : MeasurableSet (Planar.extantCount ⁻¹' {0}) :=
    Planar.measurable_extantCount (measurableSet_singleton 0)
  -- `P_y(M = 0) > 0` for `y > 0`
  have hP : ∀ y, 0 < y → 0 < bdsrLaw hp y (Planar.extantCount ⁻¹' {0}) := fun y hy => by
    have h := bdsrExtProb_eq hp hy.le 0
    rw [bdsrExtProb] at h
    have hpos := one_sub_extK_pos (mu' := mu + r * psi) hp.lam_nonneg
      (add_nonneg hp.mu_nonneg (mul_nonneg hp.r_nonneg hp.psi_nonneg)) hrho hp.rho_le_one hy hc
    rw [← extantPmf] at hpos
    rw [← h] at hpos
    exact ENNReal.toReal_pos_iff.1 hpos |>.1
  have hm : Measurable fun u => bdsrLaw hp (R - u) (Planar.extantCount ⁻¹' {0}) :=
    ((bdsrLaw hp).measurable_coe hM0).comp (measurable_const.sub measurable_id)
  set g : ℝ → ℝ≥0∞ := (Iio R).indicator fun u =>
    ENNReal.ofReal (psi * r / bdsRate lam mu psi) +
      ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) *
        bdsrLaw hp (R - u) (Planar.extantCount ⁻¹' {0})
  have hg : Measurable g := (measurable_const.add (hm.const_mul _)).indicator measurableSet_Iio
  rw [fbdRootExtFE, ← bdsrStep_bdsrLaw hp, bdsrStep_apply _ R hS]
  calc (0 : ℝ≥0∞) < ∫⁻ u, g u ∂expMeasure (bdsRate lam mu psi) := by
        rw [lintegral_pos_iff_support hg]
        refine (expMeasure_Iio_pos hRt hR).trans_le (measure_mono fun u hu => ?_)
        have hRu : 0 < R - u := sub_pos.2 hu
        rw [Function.mem_support, show g u = _ from indicator_of_mem hu _]
        rcases lt_or_eq_of_le hp.r_nonneg with hr | hr
        · exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (div_pos (mul_pos hpsi hr) hRt))
            le_self_add).ne'
        · subst hr
          have hc' : rho < 1 ∨ 0 < mu := by simpa using hc
          refine (lt_of_lt_of_le ?_ le_add_self).ne'
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (div_pos (by simpa using hpsi) hRt)).ne'
            (hP _ hRu).ne'
    _ ≤ _ := by
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ Iio R
        · have hy : R - u ≠ 0 := (sub_pos.2 (mem_Iio.1 hu)).ne'
          rw [show g u = _ from indicator_of_mem hu _, ite_eq_left (mem_Iio.1 hu), bdsrEvent_apply,
            bdsrSample_apply _ _ hS]
          have htip : Planar.tip (R - u) ∈ S := by
            refine ⟨by simp, ?_⟩
            simp [Planar.extantCount_tip, hy]
          have hsa : Planar.sa (R - u) ⁻¹' S = Planar.extantCount ⁻¹' {0} := by
            ext a
            simp only [S, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff,
              Planar.count_sa, Planar.extantCount_sa hy]
            simp
          rw [Measure.dirac_apply_of_mem htip, mul_one, hsa]
          calc ENNReal.ofReal (psi * r / bdsRate lam mu psi) +
                ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) *
                  bdsrLaw hp (R - u) (Planar.extantCount ⁻¹' {0})
              ≤ ENNReal.ofReal (lam / bdsRate lam mu psi) * bdsBirth (bdsrLaw hp) (R - u) S +
                  ENNReal.ofReal (mu / bdsRate lam mu psi) * Measure.dirac Planar.empty S +
                  ENNReal.ofReal (psi * r / bdsRate lam mu psi) +
                  ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) *
                    bdsrLaw hp (R - u) (Planar.extantCount ⁻¹' {0}) := by
                gcongr; exact le_add_self
            _ = _ := rfl
        · rw [show g u = 0 from indicator_of_notMem hu _]; exact bot_le

include hp in
/-- **`Z₁(R) > 0`** for `R > 0`, `λ, ψ, ρ > 0`, when `ρ < 1` or `μ + r ψ > 0`. (The condition is
needed: at `μ = 0`, `r ψ = 0`, `ρ = 1` every lineage leaves an extant sample, so no side of the root
has fossils only and `Z₁(R) = 0`; that converse is not proved here.) -/
theorem fbdRootExtNorm_one_pos (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {R : ℝ}
    (hR : 0 < R) (hc : rho < 1 ∨ 0 < mu + r * psi) :
    0 < fbdRootExtNorm lam mu psi rho r R 1 := by
  set mu' := mu + r * psi
  have hF0 : 0 < fbdRootExtF lam mu psi rho r R 0 := by
    have h := fbdRootExtFE_zero_pos hp hpsi hrho hR hc
    rw [fbdRootExtFE_eq hp hl hpsi hR.le] at h
    exact ENNReal.ofReal_pos.1 h
  have hD := extD_pos (mu' := mu') hl.le hrho.le hR.le
  have hK : 0 < extK lam mu' rho R := div_pos (mul_pos hrho (Real.exp_pos _)) hD
  have hu1 := extU_lt_one (mu' := mu') hl.le hrho.le hR.le
  have hb : 0 < extK lam mu' rho R * (1 - extU lam mu' rho R) := mul_pos hK (by linarith)
  rw [fbdRootExtNorm_eq]
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
  positivity

end PhyloLean
