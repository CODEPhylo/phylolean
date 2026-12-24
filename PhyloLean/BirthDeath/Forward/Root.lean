import PhyloLean.BirthDeath.Forward.OneSample

/-!
# The root of the reconstructed tree

When the process started from one lineage at height `h` leaves at least two sampled tips, the
reconstructed tree has a root: the first birth on the lineage at which both daughters leave sampled
tips. Its law is the **root decomposition**: for a set `S` of outcomes with at least two tips,

  `P_h(S) = ∫₀ʰ λ g(h) / g(x) · (P_x ⊗ P_x)(join_x⁻¹ S ∩ {both daughters sampled}) dx`.

The root is at `x` with density `λ g(h)/g(x)` (a birth, on an edge from `h` down to `x` with no
other sampled descendant), and the two subtrees below it are independent copies of the process
from `x`, both with a sampled tip. This is the step of the induction on the number of tips that
gives the density of the reconstructed tree.

By the first step, `P_h(S)` satisfies the linear equation of `Linear` with `c = 0` and the source
`λ (P_y ⊗ P_y)(join_y⁻¹ S ∩ both)`, since a birth with one daughter unsampled passes the outcome of
the other on; `EdgeSolution.eq_edgeLin` solves it, for any solution `g` of its equation.

| Object | Meaning |
|---|---|
| `Planar.twoPlus` | the outcomes with at least two tips |
| `Planar.both` | pairs of outcomes that both have a tip |
| `bdsRootE hp S y` | `(P_y ⊗ P_y)(join_y⁻¹ S ∩ both)` |

| Theorem | Statement |
|---|---|
| `bdsLaw_twoPlus_eq` | the first step |
| `EdgeSolution.bdsLaw_root` | **the root decomposition** |
| `bdsLaw_root` | the same with Stadler's closed form |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace Planar

/-- The outcomes with at least two tips. -/
def twoPlus : Set Planar := {a | 2 ≤ a.count}

/-- Pairs of outcomes that both have a tip. -/
def both : Set (Planar × Planar) := {z | z.1.count ≠ 0 ∧ z.2.count ≠ 0}

theorem measurableSet_both : MeasurableSet both :=
  (measurable_fst.comp measurable_fst (Set.to_countable {k : ℕ | k ≠ 0}).measurableSet).inter
    (measurable_fst.comp measurable_snd (Set.to_countable {k : ℕ | k ≠ 0}).measurableSet)

theorem join_preimage_twoPlus (y : ℝ) {S : Set Planar} (hS : S ⊆ twoPlus) :
    (fun z : Planar × Planar => join y z.1 z.2) ⁻¹' S
      = (noSample ×ˢ S ∪ S ×ˢ noSample) ∪ ((fun z : Planar × Planar => join y z.1 z.2) ⁻¹' S ∩ both) := by
  ext ⟨a, b⟩
  simp only [mem_preimage, mem_union, mem_prod, mem_inter_iff, noSample, both, mem_ofPred_eq]
  by_cases ha : a.count = 0
  · have : join y a b = b := by unfold join; simp [show a.1 = 0 from ha]
    rw [this]
    constructor
    · intro hb; exact Or.inl (Or.inl ⟨ha, hb⟩)
    · rintro ((⟨-, hb⟩ | ⟨haS, -⟩) | ⟨hb, -⟩)
      · exact hb
      · have := hS haS; simp only [twoPlus, mem_ofPred_eq] at this; omega
      · exact hb
  · by_cases hb : b.count = 0
    · have : join y a b = a := by unfold join; simp [show a.1 ≠ 0 from ha, show b.1 = 0 from hb]
      rw [this]
      constructor
      · intro haS; exact Or.inl (Or.inr ⟨haS, hb⟩)
      · rintro ((⟨h0, -⟩ | ⟨haS, -⟩) | ⟨haS, -⟩)
        · exact absurd h0 ha
        · exact haS
        · exact haS
    · constructor
      · intro hj; exact Or.inr ⟨hj, ha, hb⟩
      · rintro ((⟨h0, -⟩ | ⟨-, h0⟩) | ⟨hj, -⟩)
        · exact absurd h0 ha
        · exact absurd h0 hb
        · exact hj

theorem disjoint_twoPlus (y : ℝ) {S : Set Planar} (hS : S ⊆ twoPlus) :
    Disjoint (noSample ×ˢ S) (S ×ˢ noSample) ∧
      Disjoint (noSample ×ˢ S ∪ S ×ˢ noSample)
        ((fun z : Planar × Planar => join y z.1 z.2) ⁻¹' S ∩ both) := by
  constructor
  · rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha, -⟩ ⟨haS, -⟩
    have := hS haS; simp only [twoPlus, noSample, mem_ofPred_eq] at this ha; omega
  · rw [Set.disjoint_left]
    rintro ⟨a, b⟩ (⟨ha, -⟩ | ⟨-, hb⟩) ⟨-, ha', hb'⟩
    · exact ha' ha
    · exact hb' hb

theorem empty_notMem_twoPlus : empty ∉ twoPlus := by
  simp only [twoPlus, empty, mem_ofPred_eq, count]; omega

theorem tip_notMem_twoPlus (y : ℝ) : tip y ∉ twoPlus := by simp [twoPlus, tip]

end Planar

variable {lam mu psi rho : ℝ} (hp : BdsParams lam mu psi rho)

/-- `(P_y ⊗ P_y)(join_y⁻¹ S ∩ both)`: the two daughters of a birth at `y` both leave sampled tips,
and the joined outcome is in `S`. -/
noncomputable def bdsRootE (S : Set Planar) (y : ℝ) : ℝ≥0∞ :=
  ((bdsLaw hp y).prod (bdsLaw hp y)) ((fun z : Planar × Planar => Planar.join y z.1 z.2) ⁻¹' S ∩
    Planar.both)

theorem measurable_bdsRootE {S : Set Planar} (hS : MeasurableSet S) : Measurable (bdsRootE hp S) := by
  set T : Set (ℝ × Planar × Planar) :=
    {z | Planar.join z.1 z.2.1 z.2.2 ∈ S ∧ z.2 ∈ Planar.both} with hT_def
  have hT : MeasurableSet T :=
    (Planar.measurable_join hS).inter (measurable_snd Planar.measurableSet_both)
  have e : ∀ y, bdsRootE hp S y = (Kernel.deterministic id measurable_id ×ₖ
      (bdsLaw hp ×ₖ bdsLaw hp)) y T := by
    intro y
    rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left hT]
    rfl
  rw [show bdsRootE hp S = fun y => (Kernel.deterministic id measurable_id ×ₖ
      (bdsLaw hp ×ₖ bdsLaw hp)) y T from funext e]
  exact Kernel.measurable_coe _ hT

theorem bdsRootE_le_one (S : Set Planar) (y : ℝ) : bdsRootE hp S y ≤ 1 := prob_le_one

/-- The first step for outcomes with at least two tips. -/
theorem bdsLaw_twoPlus_eq {S : Set Planar} (hS : MeasurableSet S) (hS2 : S ⊆ Planar.twoPlus)
    (h : ℝ) :
    bdsLaw hp h S = ∫⁻ u, (if u < h then ENNReal.ofReal (lam / bdsRate lam mu psi) *
        (2 * (bdsExtE hp (h - u) * bdsLaw hp (h - u) S) + bdsRootE hp S (h - u))
      else 0) ∂expMeasure (bdsRate lam mu psi) := by
  conv_lhs => rw [← bdsStep_bdsLaw hp]
  rw [bdsStep_apply _ h hS]
  refine lintegral_congr fun u => ?_
  have hE : Measure.dirac Planar.empty S = 0 := by
    rw [Measure.dirac_apply' _ hS, indicator_of_notMem fun h => Planar.empty_notMem_twoPlus (hS2 h)]
  have hT : ∀ y, Measure.dirac (Planar.tip y) S = 0 := fun y => by
    rw [Measure.dirac_apply' _ hS, indicator_of_notMem fun h => Planar.tip_notMem_twoPlus y (hS2 h)]
  split_ifs
  · obtain ⟨hd1, hd2⟩ := Planar.disjoint_twoPlus (h - u) hS2
    rw [bdsEvent_apply, bdsBirth_apply _ _ hS, Planar.join_preimage_twoPlus _ hS2,
      measure_union hd2 ((Planar.measurable_join_right _ hS).inter Planar.measurableSet_both),
      measure_union hd1 ((hS.prod Planar.measurableSet_noSample)),
      Measure.prod_prod, Measure.prod_prod, hE, hT, mul_zero, mul_zero, add_zero, add_zero]
    unfold bdsExtE bdsRootE
    ring
  · simp [bdsPresent, hE, hT]

/-- The probability of `S`, as a real number. -/
noncomputable def bdsProb (S : Set Planar) (h : ℝ) : ℝ := (bdsLaw hp h S).toReal

theorem ofReal_bdsProb (S : Set Planar) (h : ℝ) : ENNReal.ofReal (bdsProb hp S h) = bdsLaw hp h S :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem bdsProb_nonneg (S : Set Planar) (h : ℝ) : 0 ≤ bdsProb hp S h := ENNReal.toReal_nonneg

theorem bdsProb_le_one (S : Set Planar) (h : ℝ) : bdsProb hp S h ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-- `(P_y ⊗ P_y)(join_y⁻¹ S ∩ both)`, as a real number. -/
noncomputable def bdsRoot (S : Set Planar) (y : ℝ) : ℝ := (bdsRootE hp S y).toReal

theorem ofReal_bdsRoot (S : Set Planar) (y : ℝ) : ENNReal.ofReal (bdsRoot hp S y) = bdsRootE hp S y :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsRootE_le_one hp S y))

theorem bdsRoot_nonneg (S : Set Planar) (y : ℝ) : 0 ≤ bdsRoot hp S y := ENNReal.toReal_nonneg

theorem bdsRoot_le_one (S : Set Planar) (y : ℝ) : bdsRoot hp S y ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact bdsRootE_le_one hp S y)

/-- **The root decomposition of the reconstructed tree**: for a set `S` of outcomes with at least
two tips, `P_h(S) = ∫₀ʰ λ g(h)/g(x) (P_x ⊗ P_x)(join_x⁻¹ S ∩ both) dx`, for
any solution `g` of its equation. -/
theorem EdgeSolution.bdsLaw_root {p₀ g : ℝ → ℝ}
    (sol : EdgeSolution lam mu psi rho p₀ g) (hl : 0 < lam)
    {S : Set Planar} (hS : MeasurableSet S) (hS2 : S ⊆ Planar.twoPlus) {H : ℝ} (hH : 0 ≤ H) :
    bdsProb hp S H = ∫ x in (0 : ℝ)..H, lam * g H / g x *
      bdsRoot hp S x := by
  have hr := hp.rate_pos
  have hr0 : bdsRate lam mu psi ≠ 0 := hr.ne'
  have hRm : Measurable (bdsRoot hp S) := (measurable_bdsRootE hp hS).ennreal_toReal
  have hσm : Measurable fun y => lam * bdsRoot hp S y := measurable_const.mul hRm
  have hσC : ∀ y, |lam * bdsRoot hp S y| ≤ lam := fun y => by
    rw [abs_mul, abs_of_pos hl, abs_of_nonneg (bdsRoot_nonneg hp S y)]
    exact mul_le_of_le_one_right hl.le (bdsRoot_le_one hp S y)
  have hqm : Measurable (bdsProb hp S) := ((bdsLaw hp).measurable_coe hS).ennreal_toReal
  have heq : ∀ h, 0 ≤ h → bdsProb hp S h = 0 / 4 * exp (-(bdsRate lam mu psi * h)) +
      ∫ y in (0 : ℝ)..h, bdsRate lam mu psi * exp (-(bdsRate lam mu psi * (h - y))) *
        (lam / bdsRate lam mu psi * (2 * bdsExt hp y * bdsProb hp S y) +
          lam * bdsRoot hp S y / bdsRate lam mu psi) := by
    intro h hh
    have e := bdsLaw_twoPlus_eq hp hS hS2 h
    set f : ℝ → ℝ := fun y => lam / bdsRate lam mu psi * (2 * bdsExt hp y * bdsProb hp S y) +
      lam * bdsRoot hp S y / bdsRate lam mu psi with hf
    have hf0 : ∀ y, 0 ≤ f y := fun y => by
      have := bdsExt_nonneg hp y; have := bdsProb_nonneg hp S y; have := bdsRoot_nonneg hp S y
      simp only [hf]; positivity
    have hpt : ∀ u, (if u < h then ENNReal.ofReal (lam / bdsRate lam mu psi) *
        (2 * (bdsExtE hp (h - u) * bdsLaw hp (h - u) S) + bdsRootE hp S (h - u)) else 0)
        = (if u < h then ENNReal.ofReal (f (h - u)) else ENNReal.ofReal 0) := by
      intro u
      split_ifs
      · have h1 := div_nonneg hl.le hr.le
        have h3 := bdsExt_nonneg hp (h - u)
        have h4 := bdsProb_nonneg hp S (h - u)
        have h5 := bdsRoot_nonneg hp S (h - u)
        simp only [hf]
        rw [show lam * bdsRoot hp S (h - u) / bdsRate lam mu psi
            = lam / bdsRate lam mu psi * bdsRoot hp S (h - u) by ring, ← mul_add,
          ENNReal.ofReal_mul h1, ENNReal.ofReal_add (by have := bdsExt_nonneg hp (h - u); positivity) h5,
          ENNReal.ofReal_mul (by have := bdsExt_nonneg hp (h - u); positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ofReal_bdsExt, ofReal_bdsProb,
          ofReal_bdsRoot, ENNReal.ofReal_ofNat, mul_assoc 2]
      · simp
    simp_rw [hpt] at e
    rw [lintegral_firstStep (M := lam / bdsRate lam mu psi * 2 + lam / bdsRate lam mu psi) hr hh
      (by simp only [hf]
          exact (measurable_const.mul ((measurable_const.mul (measurable_bdsExt hp)).mul hqm)).add
            (hσm.div_const _))
      hf0 (fun y _ => by
        simp only [hf]
        have h1 := div_nonneg hl.le hr.le
        have := bdsExt_le_one hp y; have := bdsExt_nonneg hp y
        have := bdsProb_le_one hp S y; have := bdsProb_nonneg hp S y
        have := bdsRoot_le_one hp S y; have := bdsRoot_nonneg hp S y
        have h6 : 2 * bdsExt hp y * bdsProb hp S y ≤ 2 := by nlinarith
        have h7 : lam * bdsRoot hp S y / bdsRate lam mu psi ≤ lam / bdsRate lam mu psi := by
          rw [mul_div_right_comm]; exact mul_le_of_le_one_right h1 (bdsRoot_le_one hp S y)
        gcongr) le_rfl] at e
    rw [bdsProb, e, ENNReal.toReal_ofReal (add_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hh fun y _ => by have := hf0 y; positivity))]
    simp only [zero_mul, zero_div, zero_add]
    rfl
  rw [sol.eq_edgeLin hp hl hσm hσC 0 hqm (fun y => by
      rw [abs_of_nonneg (bdsProb_nonneg hp S y)]; exact bdsProb_le_one hp S y) heq hH, edgeLin,
    zero_add, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- **The root decomposition of the reconstructed tree**, with Stadler's `g`: for a set `S`
of outcomes with at least two tips,
`P_h(S) = ∫₀ʰ λ g(h)/g(x) (P_x ⊗ P_x)(join_x⁻¹ S ∩ both) dx`. -/
theorem bdsLaw_root (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho)
    {S : Set Planar} (hS : MeasurableSet S) (hS2 : S ⊆ Planar.twoPlus) {H : ℝ} (hH : 0 ≤ H) :
    bdsProb hp S H = ∫ x in (0 : ℝ)..H, lam * bdsG lam mu psi rho H / bdsG lam mu psi rho x *
      bdsRoot hp S x :=
  (edgeSolution_bds hp hl hc1 hc2).bdsLaw_root hp hl hS hS2 hH

end PhyloLean
