import PhyloLean.BirthDeath.Forward.RootLawSA

/-!
# The fossilized birth-death law conditioned on the root age and the number of samples

The law given the root age and the number of samples (CODEPhylo/phylolean#15): the sampled-ancestor tree, with the sampling ages of its `n`
samples and the heights of its vertices, of two independent lineages of the process with removal
probability `r` started at the root age `R`, conditioned on a sample on each side of the root and
on `n` samples in all. It is the root-age law (`fbdRootLaw` of `RootLawSA`) conditioned on the number of
samples. At `r = 0` it is `fossilizedBirthDeath` of `Spec/Bindings`; PhyloSpec's `FossilizedBirthDeath`
is bound to this law conditioned on the ages as well, `fbdGivenAges`.

**The space.** The samples are labelled by `ι`, uniformly at random, `n = card ι`. The law
`fbdLaw` is on `(ι → ℝ) × SATree ι`, the sampling ages and the sampled-ancestor tree; `fbdTreeLaw`
is its marginal on `SATree ι`. The marginal loses nothing: a sampled-ancestor tree records the
sampling ages (`saAges`, `fbdLaw_eq_map_saAges`).

**The normaliser.** The unnormalised law `fbdCountMass` is the `n`-sample component of the root-age law's
`fbdRootMass`: the density `2 ^ (n - 1) / n! · g(R)²` times `saRootMeasure d R`. By the fixed-root
bridge (`RootBridgeSA`) it is the law of the two lineages on the event that both leave samples, `n`
in all, so its mass `fbdNorm` is the probability of that event. With `qᵢ` the probability that one
lineage at `R` leaves `i` samples, the Taylor coefficients in `z` of
`G(z, R) = p₀(R; λ, μ + r ψ z, ψ (1 - z), ρ (1 - z))` (`bdsrProb_count_eq_of_hasSum`),

  `fbdNorm = ∑_{i=1}^{n-1} qᵢ q_{n-i} = [zⁿ] (G(z, R) - p₀(R))²`

(`fbdNorm_eq_sum`, `fbdNorm_eq_of_hasSum`, `hasSum_fbdNorm`). It is at most `1`, and positive when
`μ > 0` (`fbdNorm_pos`).

**Hypotheses.** `λ > 0` and `ψ > 0` are those of the bridge and of the generating function;
`R > 0` and `n ≥ 2` are needed for a tree with a root at `R`. Positivity is proved from the trees
whose samples are all fossil tips, which have positive density when `p₀ > 0` before the present,
that is when `μ > 0` (`bdsP0_pos`). The normaliser is positive without that hypothesis (two
lineages each sampled once at the present, or sampled ancestors), but that is not proved here.

| Object | Meaning |
|---|---|
| `fbdCountMass … R` | the unnormalised law: the `n`-sample component of `fbdRootMass` |
| `fbdNorm ι … R` | **the normaliser**: `P(n samples, both sides sampled | root at R)` |
| `fbdLaw … R` | **the law given the root age and the number of samples**: the sampling ages and the tree, conditioned on `R` and on `n` |
| `fbdTreeLaw … R` | **the law given the root age and the number of samples on sampled-ancestor trees** |
| `saAges p` | the sampling ages recorded in a sampled-ancestor tree |
| `saRootAgesKernel … R` | `d ↦ saRootPrior d R`, the law given the sampling ages as a kernel in the sampling ages |
| `fbdKernel`, `fbdTreeKernel` | the law given the root age and the number of samples as a kernel in `(λ, μ, ψ, ρ, r, R)` |

| Theorem | Statement |
|---|---|
| `bdsrRootE_count` | **the normaliser link**: `(P_R ⊗ P_R)(bothCount n)` is `bdsrRootE {count = n} R` |
| `bdsrRootE_count_eq_sum` | it is the convolution `∑_{i=1}^{n-1} P(N = i) P(N = n - i)` |
| `bdsrRoot_count_eq_of_hasSum` | **it is the coefficient of `zⁿ` in `(G(z, R) - p₀(R))²`** |
| `fbdCountMass_eq_forward` | the unnormalised law is the labelled law of the two lineages |
| `fbdNorm_eq`, `fbdNorm_eq_sum`, `fbdNorm_eq_of_hasSum`, `hasSum_fbdNorm` | **the normaliser in closed form** |
| `fbdNorm_le_one`, `fbdNorm_pos` | **it is at most `1`, and positive for `μ > 0`** |
| `isProbabilityMeasure_fbdLaw`, `isProbabilityMeasure_fbdTreeLaw` | **the law given the root age and the number of samples is a probability measure** |
| `lintegral_fbdLaw` | **its density** (the shape of Gavryushkina et al. 2014 eq. (3), over the coefficient) |
| `fbdRootLaw_cond` | **(B) is (A) conditioned on the number of samples** |
| `fbdLaw_eq_compProd` | **(C) is (B) conditioned on the sampling ages** |
| `fbdLaw_eq_map_saAges` | the sampling ages are a function of the tree, almost surely |
| `measurable_fbdLaw`, `measurable_fbdTreeLaw` | **the law given the root age and the number of samples is measurable in the parameters** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-! ### The normaliser: two lineages at the root with `n` samples in all -/

section Count

variable (hp : BdsrParams lam mu psi rho r)

/-- **The normaliser link**: the probability that two independent lineages at `R` both leave
samples, `n` in all (`Planar.bothCount n`, the mass of `bdsrRootLabelled`), is `bdsrRootE` of the
event of `n` samples, whose generating function is `hasSum_bdsrRoot_count_closed`. -/
theorem bdsrRootE_count (n : ℕ) (R : ℝ) :
    bdsrRootE hp {a : Planar | a.count = n} R
      = ((bdsrLaw hp R).prod (bdsrLaw hp R)) (Planar.bothCount n) := by
  rw [bdsrRootE, join_preimage_count_inter_both, inter_comm]
  rfl

/-- **The normaliser is a convolution**: both lineages leave samples, `n` in all, when one leaves
`i` and the other `n - i`, for `1 ≤ i ≤ n - 1`. -/
theorem bdsrRootE_count_eq_sum (n : ℕ) (R : ℝ) :
    bdsrRootE hp {a : Planar | a.count = n} R
      = ∑ i ∈ Finset.Ico 1 n, bdsrLaw hp R {a : Planar | a.count = i} *
          bdsrLaw hp R {a : Planar | a.count = n - i} := by
  have hm : ∀ k : ℕ, MeasurableSet {a : Planar | a.count = k} := fun k =>
    measurable_fst (measurableSet_singleton k)
  have e : Planar.bothCount n = ⋃ i ∈ Finset.Ico 1 n,
      {a : Planar | a.count = i} ×ˢ {a : Planar | a.count = n - i} := by
    ext z
    simp only [Planar.bothCount, Planar.both, mem_inter_iff, mem_ofPred_eq, mem_iUnion,
      Finset.mem_Ico, mem_prod, exists_prop]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨z.1.count, ⟨by omega, by omega⟩, rfl, by omega⟩
    · rintro ⟨i, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨by omega, by omega, by omega⟩
  rw [bdsrRootE_count, e, measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun i _ => Measure.prod_prod _ _
  · intro i _ j _ hij
    refine Set.disjoint_left.2 fun z hi hj => hij ?_
    exact hi.1.symm.trans hj.1
  · exact fun i _ => (hm i).prod (hm (n - i))

/-- The convolution, as real numbers. -/
theorem bdsrRoot_count_eq_sum (n : ℕ) (R : ℝ) :
    bdsrRoot hp {a : Planar | a.count = n} R
      = ∑ i ∈ Finset.Ico 1 n, bdsrProb hp {a : Planar | a.count = i} R *
          bdsrProb hp {a : Planar | a.count = n - i} R := by
  rw [bdsrRoot, bdsrRootE_count_eq_sum, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_mul
  · exact fun i _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- **The normaliser is the coefficient of `zⁿ` in `(G(z, R) - p₀(R))²`**: the probabilities that
two lineages at the root age `R` both leave samples, `n` in all, are the unique bounded
coefficients of a power series whose sum on `(0, 1)` is
`(p₀(R; λ, μ + r ψ z, ψ (1 - z), ρ (1 - z)) - p₀(R; λ, μ, ψ, ρ))²`: its Taylor coefficients in `z`
at `0`. -/
theorem bdsrRoot_count_eq_of_hasSum (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 ≤ R)
    {q : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |q n| ≤ C)
    (hq : ∀ z ∈ Ioo (0 : ℝ) 1, HasSum (fun n => q n * z ^ n)
      ((sampleCountPgf lam mu psi rho r z R - bdsP0 lam mu psi rho R) ^ 2)) (n : ℕ) :
    q n = bdsrRoot hp {a : Planar | a.count = n} R := by
  have hd := eq_zero_of_hasSum_pow (d := fun n => q n - bdsrRoot hp {a : Planar | a.count = n} R)
    (C := C + 1) (fun n => by
      have h0 := bdsrRoot_nonneg hp {a : Planar | a.count = n} R
      have h1 := bdsrRoot_le_one hp {a : Planar | a.count = n} R
      calc |q n - _| ≤ |q n| + |bdsrRoot hp {a : Planar | a.count = n} R| := abs_sub _ _
        _ ≤ C + 1 := by rw [abs_of_nonneg h0]; linarith [hC n])
    (fun z hz => by
      simpa [sub_mul] using (hq z hz).sub
        (hasSum_bdsrRoot_count_closed hp hl hpsi hz.1.le hz.2 hR))
  exact sub_eq_zero.1 (congrFun hd n)

/-- Fewer than two samples cannot be on both sides of the root. -/
theorem bdsrRoot_count_lt_two {n : ℕ} (hn : n < 2) (R : ℝ) :
    bdsrRoot hp {a : Planar | a.count = n} R = 0 := by
  rw [bdsrRoot_count_eq_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  omega

end Count

/-! ### Measurability in the sampling ages -/

section Ages

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Integrals against `saRootMeasure d R` are measurable in the sampling ages `d`. -/
theorem measurable_lintegral_saRootMeasure (hn : 2 ≤ Fintype.card ι) (R : ℝ)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun d => ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d R := by
  classical
  have e : (fun d => ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d R)
      = fun d => ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          ∫⁻ y, saRootDens lam mu psi rho r d A τ.1 R y * F (d, saTreeOfRoot d A τ.1 R y)
            ∂saRootHeightMeasure d A τ.1
        else 0 := by
    funext d
    rw [lintegral_saRootMeasure d R (φ := fun t => F (d, t)) (hF.comp measurable_prodMk_left)]
  rw [e]
  refine Finset.measurable_sum _ fun A _ => Finset.measurable_sum _ fun τ _ => ?_
  split_ifs with hfit
  · exact measurable_lintegral_saRootHeightMeasure hn hfit
      (Ψ := fun z => saRootDens lam mu psi rho r z.1 A τ.1 R z.2 *
        F (z.1, saTreeOfRoot z.1 A τ.1 R z.2))
      ((measurable_saRootDens_comp measurable_const measurable_const measurable_const
        measurable_const measurable_const measurable_const measurable_fst measurable_snd A τ.1).mul
        (hF.comp (measurable_fst.prodMk
          (measurable_saTreeOfRoot_comp measurable_const measurable_fst measurable_snd A τ.1))))
  · exact measurable_const

/-- `saRootMeasure d R S` is measurable in the sampling ages `d`. -/
theorem measurable_saRootMeasure_ages (hn : 2 ≤ Fintype.card ι) (R : ℝ) {S : Set (SATree ι)}
    (hS : MeasurableSet S) :
    Measurable fun d : ι → ℝ => saRootMeasure lam mu psi rho r d R S := by
  have h := measurable_lintegral_saRootMeasure (lam := lam) (mu := mu) (psi := psi) (rho := rho)
    (r := r) hn R (F := fun p : (ι → ℝ) × SATree ι => S.indicator 1 p.2)
    ((measurable_one.indicator hS).comp measurable_snd)
  simp only [lintegral_indicator_one hS] at h
  exact h

variable (lam mu psi rho r) in
/-- **The law given the sampling ages as a kernel in the sampling ages**: `d ↦ saRootPrior d R`, the fossilized birth-death
prior of the tree given the sampling ages `d` and the root age `R`, for two or more samples. -/
noncomputable def saRootAgesKernel (hn : 2 ≤ Fintype.card ι) (R : ℝ) :
    Kernel (ι → ℝ) (SATree ι) where
  toFun d := saRootPrior lam mu psi rho r d R
  measurable' := Measure.measurable_of_measurable_coe _ fun S hS => by
    simp only [saRootPrior, smul_apply, smul_eq_mul]
    exact (measurable_saRootMeasure_ages hn R MeasurableSet.univ).inv.mul
      (measurable_saRootMeasure_ages hn R hS)

theorem saRootAgesKernel_apply (hn : 2 ≤ Fintype.card ι) (R : ℝ) (d : ι → ℝ) :
    saRootAgesKernel lam mu psi rho r hn R d = saRootPrior lam mu psi rho r d R := rfl

instance (hn : 2 ≤ Fintype.card ι) (R : ℝ) :
    IsFiniteKernel (saRootAgesKernel (ι := ι) lam mu psi rho r hn R) :=
  ⟨⟨1, ENNReal.one_lt_top, fun d => by
    rw [saRootAgesKernel_apply, saRootPrior, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _⟩⟩

end Ages

/-! ### The law -/

section Law

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The unnormalised law of the sampling ages and the tree of two lineages at the root age `R`,
both sampled, `n = card ι` samples in all**: `2 ^ (n - 1) / n! · g(R)²` times the joint measure
`saRootJoint`. It is the `n`-sample component of `fbdRootMass`. -/
noncomputable def fbdCountMass (lam mu psi rho r R : ℝ) : Measure ((ι → ℝ) × SATree ι) :=
  (orientConst ι * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2)) • saRootJoint lam mu psi rho r R

variable (ι) in
/-- **The normaliser of the law given the root age and the number of samples**: the probability that two independent lineages at the root age
`R` both leave samples, `n = card ι` in all (`fbdNorm_eq`), the coefficient of `zⁿ` in
`(G(z, R) - p₀(R))²` (`fbdNorm_eq_of_hasSum`). -/
noncomputable def fbdNorm (lam mu psi rho r R : ℝ) : ℝ :=
  (fbdCountMass (ι := ι) lam mu psi rho r R univ).toReal

/-- **The fossilized birth-death law conditioned on the root age `R` and on the number of
samples**, the root a birth with a sample on each side: the law given the root age and the number of samples (CODEPhylo/phylolean#15), with
removal probability `r`. A law of the sampling ages of the `n = card ι` samples, labelled uniformly
at random, and the sampled-ancestor tree on them. -/
noncomputable def fbdLaw (lam mu psi rho r R : ℝ) : Measure ((ι → ℝ) × SATree ι) :=
  (fbdCountMass (ι := ι) lam mu psi rho r R univ)⁻¹ • fbdCountMass lam mu psi rho r R

/-- **The law given the root age and the number of samples on sampled-ancestor trees**: the tree of `fbdLaw`, which records the sampling ages
(`fbdLaw_eq_map_saAges`). -/
noncomputable def fbdTreeLaw (lam mu psi rho r R : ℝ) : Measure (SATree ι) :=
  (fbdLaw lam mu psi rho r R).map Prod.snd

theorem orientConst_ne_zero : orientConst ι ≠ 0 := by
  unfold orientConst
  exact ENNReal.div_ne_zero.2 ⟨by simp, ENNReal.natCast_ne_top _⟩

theorem orientConst_ne_top : orientConst ι ≠ ∞ := by
  unfold orientConst
  exact ENNReal.div_ne_top (by simp) (by simp [Nat.factorial_ne_zero])

/-- Integrals against the unnormalised law: the density of the sampling ages and the tree. -/
theorem lintegral_fbdCountMass (hn : 2 ≤ Fintype.card ι) (lam mu psi rho r R : ℝ)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdCountMass lam mu psi rho r R
      = orientConst ι * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R,
            ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d R
            ∂Measure.pi fun _ : ι => bdsTipRef := by
  rw [fbdCountMass, lintegral_smul_measure, smul_eq_mul, lintegral_saRootJoint hn R hF]

/-- The mass of the unnormalised law: the density of the sampling ages, integrated. -/
theorem fbdCountMass_univ_eq_lintegral (hn : 2 ≤ Fintype.card ι) (lam mu psi rho r R : ℝ) :
    fbdCountMass (ι := ι) lam mu psi rho r R univ
      = orientConst ι * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R, saRootMeasure lam mu psi rho r d R univ
            ∂Measure.pi fun _ : ι => bdsTipRef := by
  have h := lintegral_fbdCountMass (ι := ι) hn lam mu psi rho r R (F := fun _ => 1)
    measurable_const
  simpa using h

/-- **It is the `n`-sample component of the root-age law's unnormalised law.** -/
theorem fbdRootMass_restrict_range (lam mu psi rho r R : ℝ) (k : ℕ) :
    (fbdRootMass lam mu psi rho r R).restrict (range (FBDTree.mk k))
      = (fbdCountMass (ι := Fin (k + 2)) lam mu psi rho r R).map (FBDTree.mk k) := by
  have hr : MeasurableSet (range (FBDTree.mk k)) := by
    refine measurableSet_sigma_iff.2 fun j => ?_
    by_cases hj : j = k
    · subst hj
      convert MeasurableSet.univ
      exact eq_univ_of_forall fun p => ⟨p, rfl⟩
    · convert MeasurableSet.empty
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨q, hq⟩ := hp
      exact hj (congrArg Sigma.fst hq).symm
  ext S hS
  rw [Measure.restrict_apply hS, fbdRootMass_apply _ _ _ _ _ _ (hS.inter hr),
    Measure.map_apply (measurable_fbdTreeMk k) hS, tsum_eq_single k]
  · rw [fbdCountMass, smul_apply, smul_eq_mul]
    congr 2
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, p, rfl⟩⟩
  · intro j hj
    have : FBDTree.mk j ⁻¹' (S ∩ range (FBDTree.mk k)) = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨q, hq⟩ := hp.2
      exact hj (congrArg Sigma.fst hq).symm
    rw [this, measure_empty, mul_zero]

variable (hp : BdsrParams lam mu psi rho r)
include hp

/-- **The unnormalised law is the law of the forward process**: two independent lineages at `R`,
both sampled, `n` samples in all, labelled uniformly at random. -/
theorem fbdCountMass_eq_forward (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι)
    {R : ℝ} (hR : 0 < R) :
    fbdCountMass (ι := ι) lam mu psi rho r R = bdsrRootLabelled hp R :=
  (bdsrRootLabelled_eq_saRootJoint hp hl hpsi hn hR).symm

/-- **The mass of the unnormalised law is the probability that both lineages at the root leave
samples, `n` in all.** -/
theorem fbdCountMass_univ (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι)
    {R : ℝ} (hR : 0 < R) :
    fbdCountMass (ι := ι) lam mu psi rho r R univ
      = bdsrRootE hp {a : Planar | a.count = Fintype.card ι} R := by
  rw [fbdCountMass_eq_forward hp hl hpsi hn hR, bdsrRootLabelled_univ, bdsrRootE_count]

theorem fbdCountMass_univ_le_one (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι)
    {R : ℝ} (hR : 0 < R) : fbdCountMass (ι := ι) lam mu psi rho r R univ ≤ 1 := by
  rw [fbdCountMass_univ hp hl hpsi hn hR]
  exact bdsrRootE_le_one hp _ R

theorem fbdCountMass_univ_ne_top (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι)
    {R : ℝ} (hR : 0 < R) : fbdCountMass (ι := ι) lam mu psi rho r R univ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (fbdCountMass_univ_le_one hp hl hpsi hn hR)

/-- **The mass is positive when `μ > 0`**: the trees whose samples are all fossil tips, sampled
strictly between the present and the root, have positive density. -/
theorem fbdCountMass_univ_ne_zero (hl : 0 < lam) (hm : 0 < mu) (hpsi : 0 < psi)
    (hn : 2 ≤ Fintype.card ι) {R : ℝ} (hR : 0 < R) :
    fbdCountMass (ι := ι) lam mu psi rho r R univ ≠ 0 := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  rw [fbdCountMass_univ_eq_lintegral hn]
  refine mul_ne_zero (mul_ne_zero orientConst_ne_zero
    (ENNReal.ofReal_pos.2 (pow_pos (bdsG_pos hc1 hc2 hR.le) 2)).ne') fun h0 => ?_
  have hbox : MeasurableSet (univ.pi fun _ : ι => Icc (0 : ℝ) R) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hae := (setLIntegral_eq_zero_iff hbox
    (measurable_saRootMeasure_ages hn R MeasurableSet.univ)).1 h0
  rw [Filter.eventually_iff, mem_ae_iff] at hae
  -- the open box has positive measure, and the mass is positive on it
  have hsub : (univ.pi fun _ : ι => Ioo (0 : ℝ) R) ⊆
      {d | d ∈ (univ.pi fun _ : ι => Icc (0 : ℝ) R) →
        saRootMeasure lam mu psi rho r d R univ = 0}ᶜ := by
    intro d hd hd'
    refine saRootMeasure_univ_ne_zero hl hc1 hc2 hpsi (fun i => (hd i trivial).1.le)
      (fun i => (hd i trivial).2) (fun i => ?_)
      (hd' fun i _ => ⟨(hd i trivial).1.le, (hd i trivial).2.le⟩)
    have hi := (hd i trivial).1
    refine saTip_pos hc1 hc2 hi.le (fun h => absurd h hi.ne') fun _ => ⟨hpsi, ?_⟩
    have hp0 := bdsP0_pos hl hm hpsi.le hp.rho_le_one hc1 hc2 hi
    rcases hp.r_nonneg.eq_or_lt with h | h
    · rw [← h]; simpa using hp0
    · have := mul_nonneg (sub_nonneg.2 hp.r_le_one) hp0.le
      linarith
  have hz := measure_mono_null hsub hae
  rw [Measure.pi_pi, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, -, hi⟩ := hz
  have hle : volume (Ioo (0 : ℝ) R) ≤ bdsTipRef (Ioo (0 : ℝ) R) := by
    unfold bdsTipRef
    rw [add_apply, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 Ioo_subset_Ioi_self]
    exact le_add_self
  rw [hi, nonpos_iff_eq_zero, Real.volume_Ioo, sub_zero] at hle
  exact absurd (ENNReal.ofReal_eq_zero.1 hle) (not_le.2 hR)

/-- **The normaliser is the probability that both lineages at the root leave samples, `n` in
all.** -/
theorem fbdNorm_eq (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ}
    (hR : 0 < R) :
    fbdNorm ι lam mu psi rho r R = bdsrRoot hp {a : Planar | a.count = Fintype.card ι} R := by
  rw [fbdNorm, fbdCountMass_univ hp hl hpsi hn hR, bdsrRoot]

/-- **The normaliser is the convolution** `∑_{i=1}^{n-1} qᵢ q_{n-i}` of the distribution `q` of
the number of samples of one lineage at `R`. -/
theorem fbdNorm_eq_sum (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ}
    (hR : 0 < R) :
    fbdNorm ι lam mu psi rho r R
      = ∑ i ∈ Finset.Ico 1 (Fintype.card ι), bdsrProb hp {a : Planar | a.count = i} R *
          bdsrProb hp {a : Planar | a.count = Fintype.card ι - i} R := by
  rw [fbdNorm_eq hp hl hpsi hn hR, bdsrRoot_count_eq_sum]

/-- **The normaliser is the coefficient of `zⁿ` in `(G(z, R) - p₀(R))²`**, with
`G(z, R) = p₀(R; λ, μ + r ψ z, ψ (1 - z), ρ (1 - z))`: for any bounded sequence `q` with
`∑ₙ qₙ zⁿ = (G(z, R) - p₀(R))²` on `(0, 1)`, the normaliser for `n` samples is `qₙ`. -/
theorem fbdNorm_eq_of_hasSum (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ}
    (hR : 0 < R) {q : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |q n| ≤ C)
    (hq : ∀ z ∈ Ioo (0 : ℝ) 1, HasSum (fun n => q n * z ^ n)
      ((sampleCountPgf lam mu psi rho r z R - bdsP0 lam mu psi rho R) ^ 2)) :
    fbdNorm ι lam mu psi rho r R = q (Fintype.card ι) := by
  rw [fbdNorm_eq hp hl hpsi hn hR, bdsrRoot_count_eq_of_hasSum hp hl hpsi hR.le hC hq]

/-- **The generating function of the normalisers**: for `z ∈ [0, 1)`,
`∑_{n ≥ 2} fbdNorm_n zⁿ = (p₀(R; λ, μ + r ψ z, ψ (1 - z), ρ (1 - z)) - p₀(R; λ, μ, ψ, ρ))²`. -/
theorem hasSum_fbdNorm (hl : 0 < lam) (hpsi : 0 < psi) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    {R : ℝ} (hR : 0 < R) :
    HasSum (fun k : ℕ => fbdNorm (Fin (k + 2)) lam mu psi rho r R * z ^ (k + 2))
      ((sampleCountPgf lam mu psi rho r z R - bdsP0 lam mu psi rho R) ^ 2) := by
  have h := (hasSum_nat_add_iff' 2).2 (hasSum_bdsrRoot_count_closed hp hl hpsi hz0 hz1 hR.le)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    bdsrRoot_count_lt_two hp (show 0 < 2 by norm_num), bdsrRoot_count_lt_two hp
      (show 1 < 2 by norm_num), zero_mul, sub_zero, add_zero] at h
  refine h.congr_fun fun k => ?_
  rw [fbdNorm_eq hp hl hpsi (by simp) hR, Fintype.card_fin]

theorem fbdNorm_nonneg (R : ℝ) : 0 ≤ fbdNorm ι lam mu psi rho r R := ENNReal.toReal_nonneg

theorem fbdNorm_le_one (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ}
    (hR : 0 < R) : fbdNorm ι lam mu psi rho r R ≤ 1 := by
  rw [fbdNorm_eq hp hl hpsi hn hR]
  exact bdsrRoot_le_one hp _ R

/-- **The normaliser is positive** for `λ, μ, ψ > 0`, `R > 0` and `n ≥ 2`. -/
theorem fbdNorm_pos (hl : 0 < lam) (hm : 0 < mu) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι)
    {R : ℝ} (hR : 0 < R) : 0 < fbdNorm ι lam mu psi rho r R :=
  ENNReal.toReal_pos (fbdCountMass_univ_ne_zero hp hl hm hpsi hn hR)
    (fbdCountMass_univ_ne_top hp hl hpsi hn hR)

theorem ofReal_fbdNorm (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ}
    (hR : 0 < R) :
    ENNReal.ofReal (fbdNorm ι lam mu psi rho r R) = fbdCountMass (ι := ι) lam mu psi rho r R univ :=
  ENNReal.ofReal_toReal (fbdCountMass_univ_ne_top hp hl hpsi hn hR)

/-- **The law given the root age and the number of samples is a probability measure**, for `λ, μ, ψ > 0`, `R > 0` and `n ≥ 2`. -/
theorem isProbabilityMeasure_fbdLaw (hl : 0 < lam) (hm : 0 < mu) (hpsi : 0 < psi)
    (hn : 2 ≤ Fintype.card ι) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (fbdLaw (ι := ι) lam mu psi rho r R) :=
  ⟨by rw [fbdLaw, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel
    (fbdCountMass_univ_ne_zero hp hl hm hpsi hn hR) (fbdCountMass_univ_ne_top hp hl hpsi hn hR)]⟩

/-- **The law given the root age and the number of samples on sampled-ancestor trees is a probability measure.** -/
theorem isProbabilityMeasure_fbdTreeLaw (hl : 0 < lam) (hm : 0 < mu) (hpsi : 0 < psi)
    (hn : 2 ≤ Fintype.card ι) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (fbdTreeLaw (ι := ι) lam mu psi rho r R) := by
  have := isProbabilityMeasure_fbdLaw (ι := ι) hp hl hm hpsi hn hR
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 this

/-- **The density of the law given the root age and the number of samples** (the shape of Gavryushkina et al. 2014 eq. (3), over the
coefficient): the sampling ages `d` in `[0, R]` against `δ₀ + Leb` and the tree against
`saRootMeasure d R` — `ψ (1 - r)` for each sampled ancestor, `ρ` or
`ψ (r + (1 - r) p₀(dᵢ)) / g(dᵢ)` for each other sample, `λ g(x)` for each branching below the
root — times `2 ^ (n - 1) / n! · g(R)²`, divided by the normaliser
`[zⁿ](G(z, R) - p₀(R))²`. -/
theorem lintegral_fbdLaw (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ}
    (hR : 0 < R) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdLaw lam mu psi rho r R
      = (ENNReal.ofReal (fbdNorm ι lam mu psi rho r R))⁻¹ *
        (orientConst ι * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R,
            ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d R
            ∂Measure.pi fun _ : ι => bdsTipRef) := by
  rw [fbdLaw, lintegral_smul_measure, smul_eq_mul, lintegral_fbdCountMass hn _ _ _ _ _ _ hF,
    ofReal_fbdNorm hp hl hpsi hn hR]

/-- **The law given the root age and the number of samples is the root-age law conditioned on the number of samples**: `fbdRootLaw`, the law of the tree
with a random number of samples, conditioned on `k + 2` samples, is `fbdLaw` on the samples
`Fin (k + 2)`. -/
theorem fbdRootLaw_cond (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    (fbdRootLaw lam mu psi rho r R)[|range (FBDTree.mk k)]
      = (fbdLaw (ι := Fin (k + 2)) lam mu psi rho r R).map (FBDTree.mk k) := by
  have hx : 0 < 1 - bdsP0 lam mu psi rho R :=
    sub_pos.2 (bdsP0_lt_one hl hpsi hp.rho_nonneg hR)
  have hc0 : ENNReal.ofReal ((1 - bdsP0 lam mu psi rho R) ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (pow_pos hx 2)).ne'
  have hct : ENNReal.ofReal ((1 - bdsP0 lam mu psi rho R) ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  set c := ENNReal.ofReal ((1 - bdsP0 lam mu psi rho R) ^ 2) with hcdef
  set M := fbdCountMass (ι := Fin (k + 2)) lam mu psi rho r R with hM
  have hrange : (fbdRootMass lam mu psi rho r R) (range (FBDTree.mk k)) = M univ := by
    rw [← Measure.restrict_apply_univ, fbdRootMass_restrict_range,
      Measure.map_apply (measurable_fbdTreeMk k) MeasurableSet.univ, preimage_univ]
  rw [ProbabilityTheory.cond, fbdRootLaw, Measure.restrict_smul, fbdRootMass_restrict_range,
    smul_apply, smul_eq_mul, hrange, smul_smul, fbdLaw,
    Measure.map_smul _ (measurable_fbdTreeMk k).aemeasurable]
  congr 1
  rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hct)) (Or.inl (ENNReal.inv_ne_top.2 hc0)),
    inv_inv, mul_comm c, mul_assoc, ENNReal.mul_inv_cancel hc0 hct, mul_one]

/-- **The law given the sampling ages is the law given the root age and the number of samples conditioned on the sampling ages**: the law given the root age and the number of samples is the law of its sampling
ages followed by `saRootPrior d R`, the fossilized birth-death prior of the tree given the
sampling ages `d` (`saRootAgesKernel`), which is thus a version of the conditional law of the tree
given the sampling ages. -/
theorem fbdLaw_eq_compProd (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ}
    (hR : 0 < R) :
    fbdLaw (ι := ι) lam mu psi rho r R
      = ((fbdLaw (ι := ι) lam mu psi rho r R).map Prod.fst) ⊗ₘ
          saRootAgesKernel lam mu psi rho r hn R := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have hfin : IsFiniteMeasure (fbdLaw (ι := ι) lam mu psi rho r R) := ⟨by
    rw [fbdLaw, smul_apply, smul_eq_mul]
    exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top⟩
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hG : Measurable fun d => ∫⁻ t, F (d, t) ∂saRootPrior lam mu psi rho r d R :=
    hF.lintegral_kernel_prod_right' (κ := saRootAgesKernel lam mu psi rho r hn R)
  rw [Measure.lintegral_compProd hF]
  simp only [saRootAgesKernel_apply]
  rw [lintegral_map hG measurable_fst]
  rw [lintegral_fbdLaw hp hl hpsi hn hR hF, lintegral_fbdLaw hp hl hpsi hn hR
    (F := fun p => ∫⁻ t, F (p.1, t) ∂saRootPrior lam mu psi rho r p.1 R) (hG.comp measurable_fst)]
  congr 2
  refine lintegral_congr fun d => ?_
  rw [lintegral_saRootMeasure_eq_mul hn hl hc1 hc2 d R,
    lintegral_saRootMeasure_eq_mul hn hl hc1 hc2 d R]
  simp only [lintegral_const]
  by_cases h0 : saRootMeasure lam mu psi rho r d R univ = 0
  · rw [h0, zero_mul, zero_mul]
  · have h1 : saRootPrior lam mu psi rho r d R univ = 1 := by
      rw [saRootPrior, smul_apply, smul_eq_mul,
        ENNReal.inv_mul_cancel h0 (saRootMeasure_lt_top hn hl hc1 hc2 d R).ne]
    rw [h1, mul_one]

end Law

/-! ### The sampling ages are recorded in the tree -/

section AgesOfTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The sampling ages recorded in a sampled-ancestor tree** `(A, t)`: the height of the tip of
each taxon, and for a sampled ancestor, whose tip is at the dummy height one below its sampling
age (`saTimes`), that height plus one. -/
noncomputable def saAges (p : SATree ι) (i : ι) : ℝ := p.2.toGen i i + if i ∈ p.1 then 1 else 0

theorem measurable_saAges : Measurable (saAges (ι := ι)) := by
  rw [measurable_pi_iff]
  intro i
  have h1 : Measurable fun p : SATree ι => p.2.toGen i i :=
    ((measurable_pi_apply i).comp (measurable_pi_apply i)).comp
      (TimeTree.measurable_toGen.comp measurable_snd)
  have h2 : Measurable fun p : SATree ι => if i ∈ p.1 then (1 : ℝ) else 0 :=
    (measurable_from_top (f := fun A : Finset ι => if i ∈ A then (1 : ℝ) else 0)).comp
      measurable_fst
  exact h1.add h2

/-- The ages recorded in the tree with ancestors `A`, ranked tree `τ` and valid heights are the
sampling ages it was built from. -/
theorem saAges_saTreeOfRoot {d : ι → ℝ} {A : Finset ι} {τ : RankedTree ι} {R : ℝ}
    {y : Fin (Fintype.card ι - 2) → ℝ}
    (hv : rootHeights R y ∈ validHeights (saTimes d A) τ) :
    saAges (saTreeOfRoot d A τ R y) = d := by
  obtain ⟨u, -, hu, huG, -⟩ := rankedOfGen_eq_some_iff.1 hv.1
  have hG : (treeOfHeights (saTimes d A) τ (rootHeights R y)).toGen
      = genOf (saTimes d A) τ (rootHeights R y) := toGen_treeOfGen ⟨u, hu, huG⟩
  funext i
  simp only [saAges, saTreeOfRoot, hG, genOf, saTimes, ↓reduceIte]
  by_cases hi : i ∈ A
  · simp [hi]
  · simp [hi]

/-- **The sampling ages are a function of the tree, almost surely**: under the unnormalised law
the sampling ages are those recorded in the sampled-ancestor tree. -/
theorem fbdCountMass_ages (lam mu psi rho r R : ℝ) :
    fbdCountMass (ι := ι) lam mu psi rho r R {p | saAges p.2 ≠ p.1} = 0 := by
  classical
  have hB : MeasurableSet {p : (ι → ℝ) × SATree ι | saAges p.2 ≠ p.1} :=
    (measurableSet_eq_fun (measurable_saAges.comp measurable_snd) measurable_fst).compl
  rw [fbdCountMass, smul_apply, saRootJoint_apply R hB, smul_eq_mul]
  refine mul_eq_zero.2 (Or.inr (Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun τ _ => ?_))
  split_ifs
  · refine (lintegral_congr fun z => ?_).trans lintegral_zero
    by_cases hz : z ∈ {z | saRootJointMap R A τ.1 z ∈
        {p : (ι → ℝ) × SATree ι | saAges p.2 ≠ p.1}}
    · rw [indicator_of_mem hz]
      unfold saRootJointDens saRootDens
      by_cases hv : rootHeights R z.2 ∈ validHeights (saTimes (saSubstRoot τ.1 A z.1 z.2) A) τ.1
      · exact absurd (saAges_saTreeOfRoot hv) hz
      · rw [indicator_of_notMem hv, mul_zero]
    · rw [indicator_of_notMem hz]
  · rfl

/-- **The law given the root age and the number of samples is carried by its marginal on sampled-ancestor trees**: it is the image of
`fbdTreeLaw` under the map that reads the sampling ages off the tree. -/
theorem fbdLaw_eq_map_saAges (lam mu psi rho r R : ℝ) :
    fbdLaw (ι := ι) lam mu psi rho r R
      = (fbdTreeLaw (ι := ι) lam mu psi rho r R).map fun t => (saAges t, t) := by
  have hm : Measurable fun t : SATree ι => (saAges t, t) := measurable_saAges.prodMk measurable_id
  rw [fbdTreeLaw, Measure.map_map hm measurable_snd]
  have hae : (fun p : (ι → ℝ) × SATree ι => (saAges p.2, p.2))
      =ᵐ[fbdLaw (ι := ι) lam mu psi rho r R] id := by
    have h0 : fbdLaw (ι := ι) lam mu psi rho r R {p | saAges p.2 ≠ p.1} = 0 := by
      rw [fbdLaw, smul_apply, fbdCountMass_ages, smul_zero]
    rw [Filter.EventuallyEq, Filter.eventually_iff, mem_ae_iff]
    refine measure_mono_null (fun p hp => ?_) h0
    intro h
    exact hp (Prod.ext h rfl)
  exact ((Measure.map_congr hae).trans Measure.map_id).symm

end AgesOfTree

/-! ### The density written out, without removal -/

section WrittenOut

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Parameters of the fossilized birth-death process: `λ, ψ > 0`, `μ ≥ 0`, `ρ ∈ [0, 1]`, removal
probability `0`. -/
theorem bdsrParams_zero (hl : 0 < lam) (hm : 0 ≤ mu) (hpsi : 0 < psi) (h0 : 0 ≤ rho)
    (h1 : rho ≤ 1) : BdsrParams lam mu psi rho 0 :=
  { lam_nonneg := hl.le
    mu_nonneg := hm
    psi_nonneg := hpsi.le
    rate_pos := by unfold bdsRate; linarith
    rho_nonneg := h0
    rho_le_one := h1
    r_nonneg := le_rfl
    r_le_one := zero_le_one }

/-- `qᵢ`: the probability that one lineage of the process at the height `R` leaves `i` samples. -/
noncomputable def sampleCountProb (hp : BdsrParams lam mu psi rho r) (R : ℝ) (i : ℕ) : ℝ :=
  bdsrProb hp {a : Planar | a.count = i} R

/-- `aᵢ`: `1` if the taxon `i` is a sampled ancestor, `0` if it is a tip. -/
def saAncestor (A : Finset ι) (i : ι) : ℕ := if i ∈ A then 1 else 0

/-- `bⱼ`: `1` if the vertex of rank `j` is a sampled ancestor (the parent of the tip of a taxon of
`A`) rather than a branching, `0` otherwise. -/
noncomputable def saAncestorNode (τ : RankedTree ι) (A : Finset ι) (j : ℕ) : ℕ :=
  if j ∈ A.image (parentRank τ) then 1 else 0

/-- `dᵢ`: the sampling age of the taxon `i` at the coordinates `z` — its own coordinate for a tip,
the height of its vertex for a sampled ancestor (`saSubstRoot`). -/
noncomputable def fbdAge (τ : RankedTree ι) (A : Finset ι)
    (z : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ)) (i : ι) : ℝ := saSubstRoot τ A z.1 z.2 i

/-- `yⱼ`: the height of the vertex of rank `j` below the root at the coordinates `z`. -/
def fbdHeight (z : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ)) (j : Fin (Fintype.card ι - 2)) : ℝ :=
  z.2 j

/-- The coordinates `z` of a tree with ancestors `A`, ranked tree `τ` and root age `R`: the
sampling ages are in `[0, R]` and the heights are positive, increasing and valid for them. -/
def fbdSupport (R : ℝ) (A : Finset ι) (τ : RankedTree ι) :
    Set ((ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ)) :=
  {z | saSubstRoot τ A z.1 z.2 ∈ (univ.pi fun _ : ι => Icc (0 : ℝ) R) ∧
    rootHeights R z.2 ∈ validHeights (saTimes (saSubstRoot τ A z.1 z.2) A) τ ∧
    rootHeights R z.2 ∈ posIncr (Fintype.card ι - 1)}

theorem measurableSet_fbdSupport (R : ℝ) (A : Finset ι) (τ : RankedTree ι) :
    MeasurableSet (fbdSupport R A τ) := by
  have hd := measurable_saSubstRoot (ι := ι) τ A
  have hx : Measurable fun z : (ι → ℝ) × (Fin (Fintype.card ι - 2) → ℝ) => rootHeights R z.2 :=
    measurable_rootHeights.comp (measurable_const.prodMk measurable_snd)
  exact (hd (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).inter
    (((hd.prodMk hx) (measurableSet_validHeights_saTimes A τ)).inter
      (hx (measurableSet_posIncr _)))

open Classical in
/-- **The law given the root age and the number of samples without removal, written out.** For `λ, μ, ψ > 0`, `ρ ∈ [0, 1]`, `R > 0` and
`n ≥ 2`: for each set `A` of sampled ancestors and each ranked tree `τ` carrying it below the
root, the sampling ages of the tips (against `δ₀ + Leb`) and the heights `y` of the vertices below
the root (against Lebesgue measure; a sampled ancestor's age is the height of its vertex) have the
density

`2^{n-1} g(R)² / (n! Z) · ∏ᵢ (ψ/2 if i ∈ A, else w(dᵢ)) · ∏ⱼ (λ g(yⱼ) if j is a branching)`

on the valid coordinates, with `w(0) = 4 ρ`, `w(s) = ψ p₀(s) / g(s)` and `Z` the normaliser
`fbdNorm`. -/
theorem fbdTreeLaw_eq_sum (hl : 0 < lam) (hm : 0 < mu) (hpsi : 0 < psi) (h0 : 0 ≤ rho)
    (h1 : rho ≤ 1) (hn : 2 ≤ Fintype.card ι) {R : ℝ} (hR : 0 < R) :
    fbdTreeLaw (ι := ι) lam mu psi rho 0 R
      = (∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          ((((Measure.pi (saTipRef A)).prod
              (volume : Measure (Fin (Fintype.card ι - 2) → ℝ))).restrict
            (fbdSupport R A τ.1)).withDensity fun z => ENNReal.ofReal
              (2 ^ (Fintype.card ι - 1) * bdsG lam mu psi rho R ^ 2
                / (((Fintype.card ι).factorial : ℝ) * fbdNorm ι lam mu psi rho 0 R) *
              (∏ i, if saAncestor A i = 1 then psi / 2
                else saTip lam mu psi rho 0 (fbdAge τ.1 A z i)) *
              ∏ j : Fin (Fintype.card ι - 2), if saAncestorNode τ.1 A j = 1 then 1
                else lam * bdsG lam mu psi rho (fbdHeight z j))).map (saRootJointMap R A τ.1)
        else 0).map Prod.snd := by
  have hp := bdsrParams_zero hl hm.le hpsi h0 h1
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi h0
  have hZ := fbdNorm_pos (ι := ι) hp hl hm hpsi hn hR
  have hgR := bdsG_pos hc1 hc2 hR.le
  set K : ℝ≥0∞ := (fbdCountMass (ι := ι) lam mu psi rho 0 R univ)⁻¹ *
    (orientConst ι * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2)) with hK
  have hKeq : K = ENNReal.ofReal (2 ^ (Fintype.card ι - 1) * bdsG lam mu psi rho R ^ 2
      / (((Fintype.card ι).factorial : ℝ) * fbdNorm ι lam mu psi rho 0 R)) := by
    have hf : (0 : ℝ) < (Fintype.card ι).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [hK, ← ofReal_fbdNorm hp hl hpsi hn hR, orientConst, ← ENNReal.ofReal_inv_of_pos hZ,
      show (2 : ℝ≥0∞) ^ (Fintype.card ι - 1) = ENNReal.ofReal (2 ^ (Fintype.card ι - 1)) by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
      ← ENNReal.ofReal_natCast ((Fintype.card ι).factorial), ← ENNReal.ofReal_div_of_pos hf,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have e : fbdLaw (ι := ι) lam mu psi rho 0 R = K • saRootJoint lam mu psi rho 0 R := by
    rw [fbdLaw, hK, ← smul_smul]
    rfl
  rw [fbdTreeLaw, e, saRootJoint, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs with hfit
  swap
  · rw [smul_zero]
  have hmap := measurable_saRootJointMap (ι := ι) R A τ.1
  have hdens := measurable_saRootJointDens (lam := lam) (mu := mu) (psi := psi) (rho := rho)
    (r := 0) R A τ.1
  rw [← Measure.map_smul _ hmap.aemeasurable, ← withDensity_smul _ hdens,
    ← withDensity_indicator (measurableSet_fbdSupport R A τ.1)]
  congr 2
  funext z
  by_cases hz : z ∈ fbdSupport R A τ.1
  · obtain ⟨hbox, hv, hpos⟩ := hz
    have hy : ∀ j, 0 < z.2 j := fun j => ((rootHeights_mem_posIncr_iff hn).1 hpos).2.1.2 j
    have htip : ∀ i, 0 ≤ saTip lam mu psi rho 0 (saSubstRoot τ.1 A z.1 z.2 i) := by
      intro i
      have hi := (hbox i trivial).1
      rcases hi.eq_or_lt with h | h
      · rw [← h, saTip_zero]; positivity
      · exact (saTip_zero_pos hl hm hpsi h0 h1 h.le fun h' => absurd h' h.ne').le
    have hC : 0 ≤ 2 ^ (Fintype.card ι - 1) * bdsG lam mu psi rho R ^ 2
        / (((Fintype.card ι).factorial : ℝ) * fbdNorm ι lam mu psi rho 0 R) := by positivity
    have hP : ∀ i ∈ Finset.univ, 0 ≤ (if saAncestor A i = 1 then psi / 2
        else saTip lam mu psi rho 0 (fbdAge τ.1 A z i)) := by
      intro i _
      split_ifs
      · positivity
      · exact htip i
    rw [indicator_of_mem (show z ∈ fbdSupport R A τ.1 from ⟨hbox, hv, hpos⟩), Pi.smul_apply,
      smul_eq_mul, hKeq, saRootJointDens, indicator_of_mem hbox, Pi.one_apply, one_mul,
      saRootDens, indicator_of_mem hv, saRootH, indicator_of_mem hpos, saTaxa,
      lowerHeights_rootHeights, ENNReal.ofReal_mul (mul_nonneg hC (Finset.prod_nonneg hP)),
      ENNReal.ofReal_mul hC, mul_assoc]
    congr 2
    · rw [ENNReal.ofReal_prod_of_nonneg hP]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A
      · simp [saAncestor, hi]
      · simp [saAncestor, hi, fbdAge]
    · rw [ENNReal.ofReal_prod_of_nonneg]
      · refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : (j : ℕ) ∈ A.image (parentRank τ.1)
        · simp [saAncestorNode, hj]
        · simp [saAncestorNode, hj, fbdHeight]
      · intro j _
        split_ifs
        · exact zero_le_one
        · exact (mul_pos hl (bdsG_pos hc1 hc2 (hy j).le)).le
  · rw [indicator_of_notMem hz, Pi.smul_apply, smul_eq_mul, saRootJointDens]
    by_cases hbox : saSubstRoot τ.1 A z.1 z.2 ∈ (univ.pi fun _ : ι => Icc (0 : ℝ) R)
    · by_cases hv : rootHeights R z.2 ∈
          validHeights (saTimes (saSubstRoot τ.1 A z.1 z.2) A) τ.1
      · have hpos : rootHeights R z.2 ∉ posIncr (Fintype.card ι - 1) :=
          fun hpos => hz ⟨hbox, hv, hpos⟩
        rw [saRootDens, indicator_of_mem hv, saRootH, indicator_of_notMem hpos, mul_zero,
          mul_zero, mul_zero]
      · rw [saRootDens, indicator_of_notMem hv, mul_zero, mul_zero]
    · rw [indicator_of_notMem hbox, zero_mul, mul_zero]

end WrittenOut

/-! ### Kernels in the parameters -/

section Kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {Φ : Type*} [MeasurableSpace Φ] {lamF muF psiF rhoF remF RF : Φ → ℝ}

/-- **The law given the root age and the number of samples is measurable in the parameters** `φ ↦ (λ, μ, ψ, ρ, r, R)`. -/
theorem measurable_fbdLaw (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF)
    {S : Set ((ι → ℝ) × SATree ι)} (hS : MeasurableSet S) :
    Measurable fun φ => fbdLaw (ι := ι) (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ) S := by
  have hc : Measurable fun φ => orientConst ι *
      ENNReal.ofReal (bdsG (lamF φ) (muF φ) (psiF φ) (rhoF φ) (RF φ) ^ 2) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((measurable_bdsG_comp hl hm hp hr hR).pow_const 2))
  have hJ : ∀ {T : Set ((ι → ℝ) × SATree ι)}, MeasurableSet T → Measurable fun φ =>
      saRootJoint (ι := ι) (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ) T := fun hT =>
    measurable_saRootJoint_apply hl hm hp hr hrem hR (S := Prod.snd ⁻¹' _) (measurable_snd hT)
  simp only [fbdLaw, fbdCountMass, smul_apply, smul_eq_mul]
  exact (hc.mul (hJ MeasurableSet.univ)).inv.mul (hc.mul (hJ hS))

/-- **The law given the root age and the number of samples on sampled-ancestor trees is measurable in the parameters.** -/
theorem measurable_fbdTreeLaw (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF)
    {S : Set (SATree ι)} (hS : MeasurableSet S) :
    Measurable fun φ =>
      fbdTreeLaw (ι := ι) (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ) S := by
  simp only [fbdTreeLaw, Measure.map_apply measurable_snd hS]
  exact measurable_fbdLaw hl hm hp hr hrem hR (measurable_snd hS)

/-- **The law given the root age and the number of samples, the sampling ages and the tree, as a kernel in its parameters**
`φ ↦ (λ, μ, ψ, ρ, r, R)`. -/
noncomputable def fbdKernel (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF) :
    Kernel Φ ((ι → ℝ) × SATree ι) where
  toFun φ := fbdLaw (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ)
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hS =>
    measurable_fbdLaw hl hm hp hr hrem hR hS

/-- **The law given the root age and the number of samples on sampled-ancestor trees, as a kernel in its parameters**
`φ ↦ (λ, μ, ψ, ρ, r, R)`. -/
noncomputable def fbdTreeKernel (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF) :
    Kernel Φ (SATree ι) where
  toFun φ := fbdTreeLaw (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ)
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hS =>
    measurable_fbdTreeLaw hl hm hp hr hrem hR hS

theorem fbdKernel_apply (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF)
    (φ : Φ) : fbdKernel (ι := ι) hl hm hp hr hrem hR φ
      = fbdLaw (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ) := rfl

theorem fbdTreeKernel_apply (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF)
    (φ : Φ) : fbdTreeKernel (ι := ι) hl hm hp hr hrem hR φ
      = fbdTreeLaw (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ) := rfl

end Kernel

end PhyloLean
