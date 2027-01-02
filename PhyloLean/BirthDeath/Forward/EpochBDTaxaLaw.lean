import PhyloLean.BirthDeath.Forward.EpochTaxaLaw
import PhyloLean.BirthDeath.Forward.EpochBDLaws
import PhyloLean.BirthDeath.Forward.BDTaxaRoot
import PhyloLean.BirthDeath.Forward.BDTaxaLaw

/-!
# The law of the number of taxa of the birth-death model with rates by epoch

With rates constant within epochs, no sampling through time, and so all the taxa at the present, the
density of the tree and its number of tips jointly is a tree prior, `epochBdPrior` given the origin or
`epochBdRootPrior` given the root age, times a law of the number of taxa (#112).

**Given the origin `T`** and a sampled tip the mass at `n` taxa is
`(4 ρ)ⁿ g(T) u(T)^{n-1} / (1 - p₀(T))` (`epochBdTaxaOriginLaw`, `epochBdTaxaOriginLaw_singleton`).
**Given the root age `R`** and a sampled tip on each side of the root it is
`(n - 1) (4 ρ)ⁿ g(R)² u(R)^{n-2} / (1 - p₀(R))²` (`epochBdTaxaRootAgeLaw`,
`epochBdTaxaRootAgeLaw_singleton`). The laws are on `ℕ`, at `n - 1` and at `n - 2`, as
`bdTaxaOriginLaw` and `bdTaxaRootAgeLaw` are.

**They are probability measures**: the masses sum to `1 - p₀(T)` and `(1 - p₀(R))²`, by the sum over
the chains of samples of `TaxaChain` with the sampling rate `0`, from the equations of `p₀` and `g`
and not from a process, as in `EpochTaxaLaw`. The joint densities, with the factor `2^{n-1}/n!` of
the unoriented labelled trees, are probability laws too, and each is the law of the number of taxa
composed with the tree prior. With the same rates in every epoch they are the laws of the process
with constant rates, `λ = μ` and `λ < μ` included.

**Hypotheses.** `EpochRatesNonneg` with the sampling rates `0`: `λ_i > 0`, `μ_i ≥ 0`, increasing
positive change times, `ρ ≤ 1`; besides, `ρ > 0`, without which there is no taxon, and a positive
origin or root age.

| Object | Meaning |
|---|---|
| `bdOriginJointOf`, `bdRootJointOf` | the density of the tree and its number of tips, as a measure on the trees of the taxa `ι` |
| `epochBdTaxaOriginLaw`, `epochBdTaxaRootAgeLaw` | **the laws of the number of taxa given the origin, given the root age** |
| `epochBdSampleOriginLaw`, `epochBdSampleRootAgeLaw` | the joint densities given a sampled tip, as measures |

| Theorem | Statement |
|---|---|
| `iidConst_eq_orientConst`, `mul_rootConst` | the constants of the tree priors against `2^{n-1}/n!` |
| `bdOriginJointOf_eq`, `bdRootJointOf_eq` | the joint densities are multiples of the tree priors |
| `epochBdTaxaOriginMeasure_univ`, `epochBdTaxaRootAgeMeasure_univ` | **the masses are `1 - p₀(T)` and `(1 - p₀(R))²`** |
| `isProbabilityMeasure_epochBdTaxaOriginLaw`, `isProbabilityMeasure_epochBdTaxaRootAgeLaw` | **the laws of the number of taxa are probability measures** |
| `isProbabilityMeasure_epochBdSampleOriginLaw`, `isProbabilityMeasure_epochBdSampleRootAgeLaw` | **the joint densities integrate to `1`** |
| `lintegral_epochBdSampleOriginLaw`, `lintegral_epochBdSampleRootAgeLaw` | **the joint law is the law of the number of taxa composed with the tree prior** |
| `epochBdTaxaOriginLaw_singleton`, `epochBdTaxaRootAgeLaw_singleton` | the masses at each number of taxa |
| `epochBdOriginLaws_const`, `epochBdRootAgeLaws_const`, `…_one` | **with the same rates in every epoch, or one epoch, the laws of the process with constant rates** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### The chains with no sampling through time -/

section Chain

variable {p0 g u : ℝ → ℝ} {rho rem T : ℝ}

theorem lintegral_taxaRef_of_ne (hT : 0 < T) {f : ℝ → ℝ≥0∞} (hf : ∀ x, x ≠ 0 → f x = 0) :
    ∫⁻ x, f x ∂taxaRef T = f 0 := by
  rw [taxaRef, lintegral_Icc_bdsTipRef hT, setLIntegral_congr_fun measurableSet_Ioc
    (g := fun _ => 0) fun x hx => hf x hx.1.ne']
  simp

theorem saTipOf_psi_zero {x : ℝ} (hx : x ≠ 0) : saTipOf (fun _ => 0) p0 g rho rem x = 0 := by
  simp [saTipOf, hx]

theorem taxaKer_psi_zero_of_ne {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    taxaKer (fun _ => 0) p0 g u rho rem T x y = 0 := by
  simp [taxaKer, saTipOf_psi_zero hx]

theorem taxaKer_psi_zero (hu0 : u 0 = 0) :
    taxaKer (fun _ => 0) p0 g u rho rem T 0 0 = ENNReal.ofReal (4 * rho) * ENNReal.ofReal (u T) := by
  simp [taxaKer, saTipOf_zero, hu0]

/-- With no sampling through time every sample is at the present, and the chain of `n + 1` of them
has the weight `(4 ρ)^{n+1} u(T)^n`. -/
theorem chainIter_psi_zero (hT : 0 < T) (hu0 : u 0 = 0) (n : ℕ) :
    (∀ x, x ≠ 0 → chainIter (taxaKer (fun _ => 0) p0 g u rho rem T) (taxaRef T)
        (fun x => ENNReal.ofReal (saTipOf (fun _ => 0) p0 g rho rem x)) n x = 0) ∧
      chainIter (taxaKer (fun _ => 0) p0 g u rho rem T) (taxaRef T)
        (fun x => ENNReal.ofReal (saTipOf (fun _ => 0) p0 g rho rem x)) n 0
          = ENNReal.ofReal (4 * rho) ^ (n + 1) * ENNReal.ofReal (u T) ^ n := by
  induction n with
  | zero => exact ⟨fun x hx => by simp [chainIter, saTipOf_psi_zero hx], by
      simp [chainIter, saTipOf_zero]⟩
  | succ n ih =>
    refine ⟨fun x hx => by simp [chainIter, taxaKer_psi_zero_of_ne hx], ?_⟩
    have e := lintegral_taxaRef_of_ne hT (f := fun y => taxaKer (fun _ => 0) p0 g u rho rem T 0 y *
      chainIter (taxaKer (fun _ => 0) p0 g u rho rem T) (taxaRef T)
        (fun x => ENNReal.ofReal (saTipOf (fun _ => 0) p0 g rho rem x)) n y)
      fun y hy => by rw [ih.1 y hy, mul_zero]
    refine e.trans ?_
    rw [ih.2, taxaKer_psi_zero hu0]
    ring

theorem lintegral_chainIter_psi_zero (hT : 0 < T) (hu0 : u 0 = 0) (n : ℕ) :
    ∫⁻ x, chainIter (taxaKer (fun _ => 0) p0 g u rho rem T) (taxaRef T)
        (fun x => ENNReal.ofReal (saTipOf (fun _ => 0) p0 g rho rem x)) n x ∂taxaRef T
      = ENNReal.ofReal (4 * rho) ^ (n + 1) * ENNReal.ofReal (u T) ^ n := by
  rw [lintegral_taxaRef_of_ne hT (chainIter_psi_zero hT hu0 n).1, (chainIter_psi_zero hT hu0 n).2]

/-- With a gap marked, `(n + 1) (4 ρ)^{n+2} u(T)^n`. -/
theorem lintegral_chainMark_psi_zero (hT : 0 < T) (hu0 : u 0 = 0)
    (hk : Measurable (Function.uncurry (taxaKer (fun _ => 0) p0 g u rho rem T)))
    (hf : Measurable fun x => ENNReal.ofReal (saTipOf (fun _ => 0) p0 g rho rem x)) (n : ℕ) :
    ∫⁻ x, chainMark (taxaKer (fun _ => 0) p0 g u rho rem T) (taxaRef T)
        (fun x => ENNReal.ofReal (saTipOf (fun _ => 0) p0 g rho rem x)) (n + 1) x ∂taxaRef T
      = (n + 1) * (ENNReal.ofReal (4 * rho) ^ (n + 2) * ENNReal.ofReal (u T) ^ n) := by
  rw [lintegral_congr (chainMark_succ hk hf n), lintegral_finsetSum _ fun p _ =>
    (measurable_chainIter hk hf p.2).const_mul _]
  have e : ∀ p ∈ Finset.antidiagonal n, ∫⁻ x, (∫⁻ y, chainIter (taxaKer (fun _ => 0) p0 g u rho rem T)
      (taxaRef T) (fun x => ENNReal.ofReal (saTipOf (fun _ => 0) p0 g rho rem x)) p.1 y ∂taxaRef T) *
        chainIter (taxaKer (fun _ => 0) p0 g u rho rem T) (taxaRef T)
          (fun x => ENNReal.ofReal (saTipOf (fun _ => 0) p0 g rho rem x)) p.2 x ∂taxaRef T
      = ENNReal.ofReal (4 * rho) ^ (n + 2) * ENNReal.ofReal (u T) ^ n := by
    intro p hp
    rw [lintegral_const_mul _ (measurable_chainIter hk hf p.2), lintegral_chainIter_psi_zero hT hu0,
      lintegral_chainIter_psi_zero hT hu0, ← Finset.mem_antidiagonal.1 hp]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  ring

end Chain

/-! ### The constants of the trees -/

section Const

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- `(n - 1)!/R = 2^{n-1}/n!`, `R` the number of ranked trees: the density of the birth-death prior
is against the unoriented labelled trees. -/
theorem iidConst_eq_orientConst : iidConst ι = orientConst ι := by
  have hc : Fintype.card ι = (Fintype.card ι - 1) + 1 := by have := Fintype.card_pos (α := ι); omega
  have hmul := OrientedRankedTree.card_rankedTrees_mul (ι := ι) hc
  rw [← hc] at hmul
  have hR : (Fintype.card (RankedTrees ι) : ℝ≥0∞) ≠ 0 := by
    have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
    simp
  have hf : ((Fintype.card ι)! : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
  have hm : (2 : ℝ≥0∞) ^ (Fintype.card ι - 1) * Fintype.card (RankedTrees ι)
      = (Fintype.card ι)! * (Fintype.card ι - 1)! := by exact_mod_cast hmul
  rw [iidConst, orientConst, ENNReal.div_eq_div_iff hf (by simp) hR (by simp), ← hm, mul_comm]

theorem mul_rootConst (hn : 2 ≤ Fintype.card ι) :
    ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * rootConst ι = orientConst ι := by
  rw [← iidConst_eq_orientConst, iidConst, rootConst, ← mul_div_assoc]
  congr 1
  have e : Fintype.card ι - 1 = Fintype.card ι - 2 + 1 := by omega
  rw [e, Nat.factorial_succ]
  push_cast
  ring

end Const

/-! ### The densities of the tree and its number of tips -/

section Joint

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable (ι) in
/-- The birth-death density of the tree on the taxa `ι` and its number of tips, given the origin
`T`: `2^{n-1}/n! · (4 ρ)ⁿ g(T) ∏ⱼ λ(xⱼ) g(xⱼ)` at the heights `x` in `(0, T)`. -/
noncomputable def bdOriginJointOf (lamF g : ℝ → ℝ) (rho T : ℝ) : Measure (TimeTree ι) :=
  (refMeasure fun _ : ι => (0 : ℝ)).withDensity (rankTreeDens fun _ =>
    (posIncr (Fintype.card ι - 1)).indicator fun x => orientConst ι *
      (ENNReal.ofReal (4 * rho) ^ Fintype.card ι * (ENNReal.ofReal (g T) *
        ∏ j, (Ioo 0 T).indicator (fun y => ENNReal.ofReal (lamF y * g y)) (x j))))

variable (ι) in
/-- The birth-death density of the tree on the taxa `ι` and its number of tips, given the root age
`R`: `2^{n-1}/n! · (4 ρ)ⁿ g(R)² ∏ⱼ λ(yⱼ) g(yⱼ)` at the heights `y` below the root, in `(0, R)`. -/
noncomputable def bdRootJointOf (lamF g : ℝ → ℝ) (rho R : ℝ) : Measure (TimeTree ι) :=
  Measure.sum fun r : RankedTrees ι => ((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).withDensity
    ((posIncr _).indicator fun y => orientConst ι * (ENNReal.ofReal (4 * rho) ^ Fintype.card ι *
      (ENNReal.ofReal (g R) ^ 2 *
        ∏ j, (Ioo 0 R).indicator (fun y => ENNReal.ofReal (lamF y * g y)) (y j))))).map
      fun y => treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights R y)

variable {lamF g u : ℝ → ℝ} {rho T : ℝ}

/-- The joint density is a multiple of the prior given the origin. -/
theorem bdOriginJointOf_eq (h : SARateFns lamF g) (hu : SAClock lamF g u) (hT : 0 < T) :
    bdOriginJointOf ι lamF g rho T = (ENNReal.ofReal (4 * rho) ^ Fintype.card ι *
      (ENNReal.ofReal (g T) * ENNReal.ofReal (u T) ^ (Fintype.card ι - 1))) •
        bdPriorOf (ι := ι) lamF g u T := by
  have hp := hu.pos h hT
  have hm : Measurable (rankTreeDens (ι := ι) fun _ => bdOriginGOf lamF g ι T) :=
    measurable_rankTreeDens fun _ => (measurable_bdOriginGOf h).comp measurable_prodMk_left
  rw [← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul (h.g_pos T hT.le).le, mul_smul,
    smul_bdPriorOf h hu hT, ← withDensity_smul _ hm, bdOriginJointOf]
  congr 1
  funext t
  simp only [rankTreeDens, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  swap
  · simp
  unfold bdOriginGOf
  by_cases hx : rankHeights t.toGen (Fintype.card ι - 1) ∈ posIncr (Fintype.card ι - 1)
  · rw [indicator_of_mem hx, indicator_of_mem hx, iidConst_eq_orientConst]; ring
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

/-- The joint density is a multiple of the prior given the root age. -/
theorem bdRootJointOf_eq (hn : 2 ≤ Fintype.card ι) (h : SARateFns lamF g) (hu : SAClock lamF g u)
    (hT : 0 < T) :
    bdRootJointOf ι lamF g rho T = (((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) *
      (ENNReal.ofReal (4 * rho) ^ Fintype.card ι *
        (ENNReal.ofReal (g T) ^ 2 * ENNReal.ofReal (u T) ^ (Fintype.card ι - 2)))) •
          bdRootPriorOf (ι := ι) lamF g u T := by
  have hp := hu.pos h hT
  have hd := measurable_rootDens (ι := ι) (measurable_bdDepthOf (u := u) h T)
  have e : ((posIncr (Fintype.card ι - 2)).indicator fun y => orientConst ι *
      (ENNReal.ofReal (4 * rho) ^ Fintype.card ι * (ENNReal.ofReal (g T) ^ 2 *
        ∏ j, (Ioo 0 T).indicator (fun y => ENNReal.ofReal (lamF y * g y)) (y j))))
      = (((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * rho) ^ Fintype.card ι *
        (ENNReal.ofReal (g T) ^ 2 * ENNReal.ofReal (u T) ^ (Fintype.card ι - 2)))) •
          rootDens (ι := ι) (bdDepthOf lamF g u T) := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, rootDens]
    by_cases hy : y ∈ posIncr (Fintype.card ι - 2)
    · rw [indicator_of_mem hy, indicator_of_mem hy, ← mul_rootConst hn]
      simp only [indicator_eq_mul_bdDepthOf hp]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  rw [bdRootJointOf, bdRootPriorOf, rootIidPrior, e]
  simp only [withDensity_smul _ hd]
  refine Measure.ext fun s hs => ?_
  simp only [Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun r => ?_
  have hm : Measurable fun y => treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights T y) :=
    measurable_treeOfRootHeights' r.1 T
  rw [Measure.map_apply hm hs, Measure.map_apply hm hs, smul_apply, smul_eq_mul]

end Joint

/-! ### The laws -/

section Defs

variable {k : ℕ} (lam mu : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ)

/-- The measure of the number of taxa given the origin `T`, at `j` for `j + 1` taxa:
`(4 ρ)^{j+1} g(T) u(T)^j`. -/
noncomputable def epochBdTaxaOriginMeasure (T : ℝ) : Measure ℕ :=
  Measure.sum fun j => (ENNReal.ofReal (4 * rho) ^ (j + 1) *
    (ENNReal.ofReal (epochRegG lam mu (fun _ => 0) c rho T) *
      ENNReal.ofReal (epochRegU lam mu (fun _ => 0) c rho T) ^ j)) • Measure.dirac j

/-- The measure of the number of taxa given the root age `R`, at `j` for `j + 2` taxa:
`(j + 1) (4 ρ)^{j+2} g(R)² u(R)^j`. -/
noncomputable def epochBdTaxaRootAgeMeasure (R : ℝ) : Measure ℕ :=
  Measure.sum fun j => ((j + 1 : ℕ) * (ENNReal.ofReal (4 * rho) ^ (j + 2) *
    (ENNReal.ofReal (epochRegG lam mu (fun _ => 0) c rho R) ^ 2 *
      ENNReal.ofReal (epochRegU lam mu (fun _ => 0) c rho R) ^ j))) • Measure.dirac j

/-- **The law of the number of taxa given the origin `T` and a sampled tip, rates by epoch**, with
no sampling through time. -/
noncomputable def epochBdTaxaOriginLaw (T : ℝ) : Measure ℕ :=
  (epochBdTaxaOriginMeasure lam mu c rho T univ)⁻¹ • epochBdTaxaOriginMeasure lam mu c rho T

/-- **The law of the number of taxa given the root age `R` and a sampled tip on each side of the
root, rates by epoch**, with no sampling through time. -/
noncomputable def epochBdTaxaRootAgeLaw (R : ℝ) : Measure ℕ :=
  (epochBdTaxaRootAgeMeasure lam mu c rho R univ)⁻¹ • epochBdTaxaRootAgeMeasure lam mu c rho R

/-- **The birth-death density of the tree and its number of tips jointly, given the origin `T` and
a sampled tip, rates by epoch**, as a measure: `bdOriginJointOf` over the number of taxa. -/
noncomputable def epochBdSampleOriginLaw (T : ℝ) : Measure (Σ j : ℕ, TimeTree (Fin (j + 1))) :=
  (epochBdTaxaOriginMeasure lam mu c rho T univ)⁻¹ • Measure.sum fun j =>
    (bdOriginJointOf (Fin (j + 1)) (epochLam lam c) (epochRegG lam mu (fun _ => 0) c rho) rho T).map
      (Sigma.mk j)

/-- **The birth-death density of the tree and its number of tips jointly, given the root age `R`
and a sampled tip on each side of the root, rates by epoch**, as a measure. -/
noncomputable def epochBdSampleRootAgeLaw (R : ℝ) : Measure (Σ j : ℕ, TimeTree (Fin (j + 2))) :=
  (epochBdTaxaRootAgeMeasure lam mu c rho R univ)⁻¹ • Measure.sum fun j =>
    (bdRootJointOf (Fin (j + 2)) (epochLam lam c) (epochRegG lam mu (fun _ => 0) c rho) rho R).map
      (Sigma.mk j)

end Defs

section Laws

variable {k : ℕ} {lam mu : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho T R : ℝ}

theorem lintegral_sum_dirac (w G : ℕ → ℝ≥0∞) :
    ∫⁻ j, G j ∂Measure.sum (fun j => w j • Measure.dirac j) = ∑' j, w j * G j := by
  rw [lintegral_sum_measure]
  refine tsum_congr fun j => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem sum_dirac_univ (w : ℕ → ℝ≥0∞) :
    Measure.sum (fun j => w j • Measure.dirac j) univ = ∑' j, w j := by
  rw [← lintegral_one, lintegral_sum_dirac]; simp

theorem sum_dirac_singleton (w : ℕ → ℝ≥0∞) (j : ℕ) :
    Measure.sum (fun j => w j • Measure.dirac j) {j} = w j := by
  rw [← lintegral_indicator_one (measurableSet_singleton j), lintegral_sum_dirac,
    tsum_eq_single j fun i hi => by rw [indicator_of_notMem (by simpa using hi), mul_zero],
    indicator_of_mem (mem_singleton j), Pi.one_apply, mul_one]

/-- **The mass given the origin is the probability of a sampled tip, `1 - p₀(T)`.** -/
theorem epochBdTaxaOriginMeasure_univ (h : EpochRatesNonneg lam mu (fun _ => 0) c rho)
    (hrho : 0 < rho) (hT : 0 < T) : epochBdTaxaOriginMeasure lam mu c rho T univ
      = ENNReal.ofReal (1 - epochRegP0 lam mu (fun _ => 0) c rho T) := by
  have hg := epochRegG_pos h hT.le
  have e := tsum_lintegral_taxaChain (rem := 0) h.saRateFns h.saProcess h.saClock
    (measurable_epochRegU lam mu (fun _ => 0) c rho) hrho hT le_rfl zero_le_one
  have e2 : epochPsi (fun _ => 0) c = fun _ => 0 := rfl
  rw [e2, tsum_congr fun n => lintegral_chainIter_psi_zero hT (epochRegU_zero h) n] at e
  rw [epochBdTaxaOriginMeasure, sum_dirac_univ]
  simp only [mul_left_comm (_ ^ _) (ENNReal.ofReal (epochRegG _ _ _ _ _ _))]
  rw [ENNReal.tsum_mul_left, e, ← ENNReal.ofReal_mul hg.le, mul_div_cancel₀ _ hg.ne']

/-- **The mass given the root age is the probability of a sampled tip on each side of the root,
`(1 - p₀(R))²`.** -/
theorem epochBdTaxaRootAgeMeasure_univ (h : EpochRatesNonneg lam mu (fun _ => 0) c rho)
    (hrho : 0 < rho) (hR : 0 < R) : epochBdTaxaRootAgeMeasure lam mu c rho R univ
      = ENNReal.ofReal ((1 - epochRegP0 lam mu (fun _ => 0) c rho R) ^ 2) := by
  have hg := epochRegG_pos h hR.le
  have hs := one_sub_epochRegP0_pos h hrho hR
  have hum := measurable_epochRegU lam mu (fun _ => 0) c rho
  have hk := measurable_taxaKer (rem := 0) (T := R) h.saRateFns h.saProcess hum
  have hf := (SAProcess.measurable_tip (rem := 0) h.saRateFns h.saProcess).ennreal_ofReal
  have e := tsum_lintegral_chainMark (ν := taxaRef R) hk hf
  rw [tsum_lintegral_taxaChain h.saRateFns h.saProcess h.saClock hum hrho hR le_rfl zero_le_one]
    at e
  have e2 : epochPsi (fun _ => 0) c = fun _ => 0 := rfl
  rw [e2] at e hk hf
  rw [tsum_congr fun n => lintegral_chainMark_psi_zero hR (epochRegU_zero h) hk hf n] at e
  rw [epochBdTaxaRootAgeMeasure, sum_dirac_univ]
  have e3 : ∀ j : ℕ, (((j + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * rho) ^ (j + 2) *
      (ENNReal.ofReal (epochRegG lam mu (fun _ => 0) c rho R) ^ 2 *
        ENNReal.ofReal (epochRegU lam mu (fun _ => 0) c rho R) ^ j)))
      = ENNReal.ofReal (epochRegG lam mu (fun _ => 0) c rho R) ^ 2 * ((j + 1) *
        (ENNReal.ofReal (4 * rho) ^ (j + 2) *
          ENNReal.ofReal (epochRegU lam mu (fun _ => 0) c rho R) ^ j)) := fun j => by
    push_cast; ring
  rw [tsum_congr e3, ENNReal.tsum_mul_left, e, ← mul_pow, ← ENNReal.ofReal_mul hg.le,
    mul_div_cancel₀ _ hg.ne', ENNReal.ofReal_pow hs.le]

/-- **The law of the number of taxa given the origin is a probability measure**, for `λ_i > 0`,
`μ_i ≥ 0`, `0 < ρ ≤ 1` and `T > 0`. -/
theorem isProbabilityMeasure_epochBdTaxaOriginLaw
    (h : EpochRatesNonneg lam mu (fun _ => 0) c rho) (hrho : 0 < rho) (hT : 0 < T) :
    IsProbabilityMeasure (epochBdTaxaOriginLaw lam mu c rho T) :=
  ⟨by
    rw [epochBdTaxaOriginLaw, smul_apply, smul_eq_mul, epochBdTaxaOriginMeasure_univ h hrho hT]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (one_sub_epochRegP0_pos h hrho hT)).ne'
      ENNReal.ofReal_ne_top⟩

/-- **The law of the number of taxa given the root age is a probability measure**, for `λ_i > 0`,
`μ_i ≥ 0`, `0 < ρ ≤ 1` and `R > 0`. -/
theorem isProbabilityMeasure_epochBdTaxaRootAgeLaw
    (h : EpochRatesNonneg lam mu (fun _ => 0) c rho) (hrho : 0 < rho) (hR : 0 < R) :
    IsProbabilityMeasure (epochBdTaxaRootAgeLaw lam mu c rho R) :=
  ⟨by
    rw [epochBdTaxaRootAgeLaw, smul_apply, smul_eq_mul, epochBdTaxaRootAgeMeasure_univ h hrho hR]
    exact ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.2 (pow_pos (one_sub_epochRegP0_pos h hrho hR) 2)).ne'
      ENNReal.ofReal_ne_top⟩

/-- **The joint law given the origin is the law of the number of taxa composed with the tree prior
`epochBdPrior`.** -/
theorem lintegral_epochBdSampleOriginLaw (h : EpochRatesNonneg lam mu (fun _ => 0) c rho)
    (hT : 0 < T) (G : (Σ j : ℕ, TimeTree (Fin (j + 1))) → ℝ≥0∞) :
    ∫⁻ x, G x ∂epochBdSampleOriginLaw lam mu c rho T
      = ∫⁻ j, ∫⁻ t, G ⟨j, t⟩ ∂epochBdPrior (ι := Fin (j + 1)) lam mu (fun _ => 0) c rho T
          ∂epochBdTaxaOriginLaw lam mu c rho T := by
  rw [epochBdSampleOriginLaw, epochBdTaxaOriginLaw, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_sum_measure, epochBdTaxaOriginMeasure, lintegral_sum_dirac]
  refine congrArg _ (tsum_congr fun j => ?_)
  rw [(measurableEmbedding_sigmaMk j).lintegral_map, bdOriginJointOf_eq h.saRateFns h.saClock hT,
    lintegral_smul_measure, smul_eq_mul, Fintype.card_fin]
  rfl

/-- **The joint law given the root age is the law of the number of taxa composed with the tree prior
`epochBdRootPrior`.** -/
theorem lintegral_epochBdSampleRootAgeLaw (h : EpochRatesNonneg lam mu (fun _ => 0) c rho)
    (hR : 0 < R) (G : (Σ j : ℕ, TimeTree (Fin (j + 2))) → ℝ≥0∞) :
    ∫⁻ x, G x ∂epochBdSampleRootAgeLaw lam mu c rho R
      = ∫⁻ j, ∫⁻ t, G ⟨j, t⟩ ∂epochBdRootPrior (ι := Fin (j + 2)) lam mu (fun _ => 0) c rho R
          ∂epochBdTaxaRootAgeLaw lam mu c rho R := by
  rw [epochBdSampleRootAgeLaw, epochBdTaxaRootAgeLaw, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_sum_measure, epochBdTaxaRootAgeMeasure, lintegral_sum_dirac]
  refine congrArg _ (tsum_congr fun j => ?_)
  rw [(measurableEmbedding_sigmaMk j).lintegral_map,
    bdRootJointOf_eq (by simp) h.saRateFns h.saClock hR, lintegral_smul_measure, smul_eq_mul,
    Fintype.card_fin]
  rfl

/-- **The joint density of the tree and its number of tips given the origin is a probability law**
over the number of taxa and the unoriented labelled time-trees. -/
theorem isProbabilityMeasure_epochBdSampleOriginLaw
    (h : EpochRatesNonneg lam mu (fun _ => 0) c rho) (hrho : 0 < rho) (hT : 0 < T) :
    IsProbabilityMeasure (epochBdSampleOriginLaw lam mu c rho T) := by
  have := isProbabilityMeasure_epochBdTaxaOriginLaw h hrho hT
  have hp : ∀ j, IsProbabilityMeasure (epochBdPrior (ι := Fin (j + 1)) lam mu (fun _ => 0) c rho T) :=
    fun j => isProbabilityMeasure_epochBdPrior h hT
  have e := lintegral_epochBdSampleOriginLaw h hT (fun _ => 1)
  exact ⟨by simpa using e⟩

/-- **The joint density of the tree and its number of tips given the root age is a probability
law.** -/
theorem isProbabilityMeasure_epochBdSampleRootAgeLaw
    (h : EpochRatesNonneg lam mu (fun _ => 0) c rho) (hrho : 0 < rho) (hR : 0 < R) :
    IsProbabilityMeasure (epochBdSampleRootAgeLaw lam mu c rho R) := by
  have := isProbabilityMeasure_epochBdTaxaRootAgeLaw h hrho hR
  have hp : ∀ j, IsProbabilityMeasure
      (epochBdRootPrior (ι := Fin (j + 2)) lam mu (fun _ => 0) c rho R) :=
    fun j => isProbabilityMeasure_epochBdRootPrior h hR
  have e := lintegral_epochBdSampleRootAgeLaw h hR (fun _ => 1)
  exact ⟨by simpa using e⟩

/-- **The mass at `j + 1` taxa** is `(4 ρ)^{j+1} g(T) u(T)^j / (1 - p₀(T))`. -/
theorem epochBdTaxaOriginLaw_singleton (h : EpochRatesNonneg lam mu (fun _ => 0) c rho)
    (hrho : 0 < rho) (hT : 0 < T) (j : ℕ) : epochBdTaxaOriginLaw lam mu c rho T {j}
      = ENNReal.ofReal ((4 * rho) ^ (j + 1) * epochRegG lam mu (fun _ => 0) c rho T *
          epochRegU lam mu (fun _ => 0) c rho T ^ j
            / (1 - epochRegP0 lam mu (fun _ => 0) c rho T)) := by
  have h1 := one_sub_epochRegP0_pos h hrho hT
  have hg := epochRegG_pos h hT.le
  have hu := epochRegU_pos h hT
  rw [epochBdTaxaOriginLaw, smul_apply, smul_eq_mul, epochBdTaxaOriginMeasure_univ h hrho hT,
    epochBdTaxaOriginMeasure, sum_dirac_singleton, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow hu.le, ← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv]; ring

/-- **The mass at `j + 2` taxa** is `(j + 1) (4 ρ)^{j+2} g(R)² u(R)^j / (1 - p₀(R))²`. -/
theorem epochBdTaxaRootAgeLaw_singleton (h : EpochRatesNonneg lam mu (fun _ => 0) c rho)
    (hrho : 0 < rho) (hR : 0 < R) (j : ℕ) : epochBdTaxaRootAgeLaw lam mu c rho R {j}
      = ENNReal.ofReal ((j + 1) * (4 * rho) ^ (j + 2) * epochRegG lam mu (fun _ => 0) c rho R ^ 2 *
          epochRegU lam mu (fun _ => 0) c rho R ^ j
            / (1 - epochRegP0 lam mu (fun _ => 0) c rho R) ^ 2) := by
  have h1 := one_sub_epochRegP0_pos h hrho hR
  have hg := epochRegG_pos h hR.le
  have hu := epochRegU_pos h hR
  rw [epochBdTaxaRootAgeLaw, smul_apply, smul_eq_mul, epochBdTaxaRootAgeMeasure_univ h hrho hR,
    epochBdTaxaRootAgeMeasure, sum_dirac_singleton, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow hu.le, ← ENNReal.ofReal_pow hg.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [div_eq_mul_inv]; ring

end Laws

/-! ### Constant rates -/

section ConstRates

variable {b d rho T R : ℝ} {k : ℕ} {c : Fin k → ℝ}

private theorem four_mul_g (h : EpochRatesNonneg (fun _ => b) (fun _ => d) (fun _ => 0) c rho)
    (hrho : 0 < rho) : 4 * rho * epochRegG (fun _ => b) (fun _ => d) (fun _ => 0) c rho T
      = bdCountW b d rho T 0 := by
  have hb := h.lam_pos 0
  have e := mul_regG_psi_zero (b := b) (d := d) hrho T
  rw [epochRegG_const h, bdCountW, pow_zero, mul_one, eq_div_iff hb.ne',
    show 4 * rho * regG b d 0 rho T * b = 4 * rho * (b * regG b d 0 rho T) by ring, e]
  field_simp

private theorem four_mul_u (h : EpochRatesNonneg (fun _ => b) (fun _ => d) (fun _ => 0) c rho)
    (hrho : 0 < rho) (hT : 0 ≤ T) :
    4 * rho * epochRegU (fun _ => b) (fun _ => d) (fun _ => 0) c rho T = bdW b d rho T := by
  rw [epochRegU_const h hT, regU_psi_zero (h.lam_pos 0).le hrho.le hT]

/-- **With the same rates in every epoch the measure of the number of taxa given the origin is that
of the process.** -/
theorem epochBdTaxaOriginMeasure_const (hp : BdsParams b d 0 rho)
    (h : EpochRatesNonneg (fun _ => b) (fun _ => d) (fun _ => 0) c rho) (hrho : 0 < rho)
    (hT : 0 < T) : epochBdTaxaOriginMeasure (fun _ => b) (fun _ => d) c rho T
      = bdTaxaOriginMeasure hp T := by
  have hg := epochRegG_pos h hT.le
  have hu := epochRegU_pos h hT
  rw [epochBdTaxaOriginMeasure, bdTaxaOriginMeasure]
  refine congrArg _ (funext fun j => congrArg (· • Measure.dirac j) ?_)
  rw [bdsLaw_count_psi_zero hp (h.lam_pos 0) hT.le, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow hu.le, ← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 := four_mul_g (T := T) h hrho
  have e2 := four_mul_u h hrho hT.le
  have e3 : bdCountW b d rho T j = bdCountW b d rho T 0 * bdW b d rho T ^ j := by
    unfold bdCountW; rw [pow_zero]; ring
  rw [e3, ← e1, ← e2]
  ring

/-- **With the same rates in every epoch the measure of the number of taxa given the root age is
that of the process.** -/
theorem epochBdTaxaRootAgeMeasure_const (hp : BdsParams b d 0 rho)
    (h : EpochRatesNonneg (fun _ => b) (fun _ => d) (fun _ => 0) c rho) (hrho : 0 < rho)
    (hR : 0 < R) : epochBdTaxaRootAgeMeasure (fun _ => b) (fun _ => d) c rho R
      = bdTaxaRootAgeMeasure hp R := by
  have hg := epochRegG_pos h hR.le
  have hu := epochRegU_pos h hR
  refine Measure.ext_of_singleton fun j => ?_
  rw [epochBdTaxaRootAgeMeasure, sum_dirac_singleton,
    bdTaxaRootAgeMeasure_singleton_eq hp (h.lam_pos 0) hrho hR.le,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hu.le, ← ENNReal.ofReal_pow hg.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← four_mul_g (T := R) h hrho, ← four_mul_u h hrho hR.le]
  push_cast
  ring

/-- **With the same rates in every epoch the laws given the origin are those of the process with
constant rates**: `bdTaxaOriginLaw`, and the law `bdSampleOriginLaw` of the process. -/
theorem epochBdOriginLaws_const (hp : BdsParams b d 0 rho)
    (h : EpochRatesNonneg (fun _ => b) (fun _ => d) (fun _ => 0) c rho) (hrho : 0 < rho)
    (hT : 0 < T) :
    epochBdTaxaOriginLaw (fun _ => b) (fun _ => d) c rho T = bdTaxaOriginLaw hp T ∧
      epochBdSampleOriginLaw (fun _ => b) (fun _ => d) c rho T = bdSampleOriginLaw hp T := by
  have e : epochBdTaxaOriginLaw (fun _ => b) (fun _ => d) c rho T = bdTaxaOriginLaw hp T := by
    rw [epochBdTaxaOriginLaw, bdTaxaOriginLaw, epochBdTaxaOriginMeasure_const hp h hrho hT]
  refine ⟨e, Measure.ext_of_lintegral _ fun G hG => ?_⟩
  rw [lintegral_epochBdSampleOriginLaw h hT G,
    lintegral_bdSampleOriginLaw hp (h.lam_pos 0) hrho hT hG, e]
  simp only [epochBdPrior_const h hrho]

/-- **With the same rates in every epoch the laws given the root age are those of the process with
constant rates**: `bdTaxaRootAgeLaw`, and the law `bdSampleRootAgeLaw` of the process. -/
theorem epochBdRootAgeLaws_const (hp : BdsParams b d 0 rho)
    (h : EpochRatesNonneg (fun _ => b) (fun _ => d) (fun _ => 0) c rho) (hrho : 0 < rho)
    (hR : 0 < R) :
    epochBdTaxaRootAgeLaw (fun _ => b) (fun _ => d) c rho R = bdTaxaRootAgeLaw hp R ∧
      epochBdSampleRootAgeLaw (fun _ => b) (fun _ => d) c rho R = bdSampleRootAgeLaw hp R := by
  have e : epochBdTaxaRootAgeLaw (fun _ => b) (fun _ => d) c rho R = bdTaxaRootAgeLaw hp R := by
    rw [epochBdTaxaRootAgeLaw, bdTaxaRootAgeLaw, epochBdTaxaRootAgeMeasure_const hp h hrho hR]
  refine ⟨e, Measure.ext_of_lintegral _ fun G hG => ?_⟩
  rw [lintegral_epochBdSampleRootAgeLaw h hR G,
    lintegral_bdSampleRootAgeLaw hp (h.lam_pos 0) hrho hR hG, e]
  simp only [epochBdRootPrior_const h hrho]

/-- **One epoch: the laws given the origin are those of the process.** -/
theorem epochBdOriginLaws_one {lam mu : Fin 1 → ℝ} {c : Fin 0 → ℝ}
    (hp : BdsParams (lam 0) (mu 0) 0 rho) (h : EpochRatesNonneg lam mu (fun _ => 0) c rho)
    (hrho : 0 < rho) (hT : 0 < T) :
    epochBdTaxaOriginLaw lam mu c rho T = bdTaxaOriginLaw hp T ∧
      epochBdSampleOriginLaw lam mu c rho T = bdSampleOriginLaw hp T := by
  have e : ∀ f : Fin 1 → ℝ, ∃ a, f = fun _ => a := fun f =>
    ⟨f 0, funext fun i => congrArg f (Subsingleton.elim i 0)⟩
  obtain ⟨l, rfl⟩ := e lam
  obtain ⟨m, rfl⟩ := e mu
  exact epochBdOriginLaws_const hp h hrho hT

/-- **One epoch: the laws given the root age are those of the process.** -/
theorem epochBdRootAgeLaws_one {lam mu : Fin 1 → ℝ} {c : Fin 0 → ℝ}
    (hp : BdsParams (lam 0) (mu 0) 0 rho) (h : EpochRatesNonneg lam mu (fun _ => 0) c rho)
    (hrho : 0 < rho) (hR : 0 < R) :
    epochBdTaxaRootAgeLaw lam mu c rho R = bdTaxaRootAgeLaw hp R ∧
      epochBdSampleRootAgeLaw lam mu c rho R = bdSampleRootAgeLaw hp R := by
  have e : ∀ f : Fin 1 → ℝ, ∃ a, f = fun _ => a := fun f =>
    ⟨f 0, funext fun i => congrArg f (Subsingleton.elim i 0)⟩
  obtain ⟨l, rfl⟩ := e lam
  obtain ⟨m, rfl⟩ := e mu
  exact epochBdRootAgeLaws_const hp h hrho hR

end ConstRates

end PhyloLean
