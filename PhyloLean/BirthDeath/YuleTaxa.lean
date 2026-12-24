import PhyloLean.BirthDeath.RootAge

/-!
# The Yule prior conditioned on the number of taxa only

PhyloSpec's `Yule(birthRate, taxa)`: the Yule process conditioned on its number of tips `n`, with
neither the time of origin nor the root age fixed. Taking the time of origin with the improper
uniform prior (Gernhard 2008), the probability `e^{-bT} (1 - e^{-bT})^{n-1}` of `n` tips at
origin `T` against the conditioned node depths `b e^{-bx} / (1 - e^{-bT})` integrates over
`T > R`, `R` the root height, to

  `∏_j b e^{-b x_j} · e^{-b R}`,

the density in which the root height counts twice. Here it is built as a root height with density
`n (n - 1) b e^{-2bR} (1 - e^{-bR})^(n-2)`, followed by the Yule prior conditioned on that root age,
and its density on `refMeasure 0` is computed: `n! / R · e^{-b R} · ∏_j b e^{-b x_j}` at positive
increasing heights `x` with `R` on top, `R` here the number of ranked trees. That this is the Yule
process given `n`, the origin integrated out, is `lintegral_yuleTaxaPrior_origin` in
`Forward/BDTaxaOrigin`.

| Object | Meaning |
|---|---|
| `yuleRootReal k b R` | `(k + 2)(k + 1) b e^{-2bR} (1 - e^{-bR})^k`, the root height density with `n = k + 2` tips |
| `yuleRootLaw ι b` | the root height density, on `(0, ∞)` |
| `yuleTaxaPrior b` | **the Yule prior conditioned on the number of taxa** |
| `yuleTaxaDens b` | its density on `refMeasure 0` |

| Theorem | Statement |
|---|---|
| `integral_yuleRootReal` | the root height density integrates to `1` |
| `isProbabilityMeasure_yuleTaxaPrior` | it is a probability measure |
| `yuleTaxaPrior_eq_withDensity` | **its density is `n! / R · e^{-b R} · ∏_j b e^{-b x_j}`** |
| `measurable_yuleTaxaDens` | the density is measurable jointly in the birth rate and the tree |
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### The root height -/

/-- `(k + 2)(k + 1) b e^{-2bR} (1 - e^{-bR})^k`: the density of the root height of the Yule tree
with `n = k + 2` tips conditioned on `n` only. -/
noncomputable def yuleRootReal (k : ℕ) (b R : ℝ) : ℝ :=
  ((k : ℝ) + 2) * ((k : ℝ) + 1) * b * Real.exp (-(b * R)) ^ 2 * (1 - Real.exp (-(b * R))) ^ k

/-- Its antiderivative, `(k + 2) u^(k + 1) - (k + 1) u^(k + 2)` with `u = 1 - e^{-bR}`. -/
noncomputable def yuleRootCdf (k : ℕ) (b R : ℝ) : ℝ :=
  ((k : ℝ) + 2) * (1 - Real.exp (-(b * R))) ^ (k + 1)
    - ((k : ℝ) + 1) * (1 - Real.exp (-(b * R))) ^ (k + 2)

theorem hasDerivAt_yuleRootCdf (k : ℕ) (b R : ℝ) :
    HasDerivAt (yuleRootCdf k b) (yuleRootReal k b R) R := by
  have h1 : HasDerivAt (fun R => -(b * R)) (-b) R := by
    simpa using (hasDerivAt_id R).const_mul (-b)
  have hu : HasDerivAt (fun R => 1 - Real.exp (-(b * R))) (b * Real.exp (-(b * R))) R := by
    have := h1.exp.const_sub 1
    convert this using 1; ring
  have h := ((hu.pow (k + 1)).const_mul ((k : ℝ) + 2)).sub ((hu.pow (k + 2)).const_mul ((k : ℝ) + 1))
  convert h using 1
  · funext y; simp only [yuleRootCdf, Pi.sub_apply, Pi.pow_apply]
  · rw [show k + 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega]
    unfold yuleRootReal
    push_cast
    ring

theorem yuleRootReal_nonneg (k : ℕ) {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    0 ≤ yuleRootReal k b R := by
  have h1 : Real.exp (-(b * R)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  unfold yuleRootReal
  have : 0 ≤ 1 - Real.exp (-(b * R)) := by linarith
  positivity

theorem tendsto_yuleRootCdf (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (yuleRootCdf k b) atTop (𝓝 1) := by
  have he : Tendsto (fun R => Real.exp (-(b * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb)
  have hu : Tendsto (fun R => 1 - Real.exp (-(b * R))) atTop (𝓝 1) := by
    simpa using he.const_sub 1
  have := ((hu.pow (k + 1)).const_mul ((k : ℝ) + 2)).sub ((hu.pow (k + 2)).const_mul ((k : ℝ) + 1))
  simp only [one_pow, mul_one] at this
  rw [show ((k : ℝ) + 2 - (k + 1)) = 1 by ring] at this
  exact this

/-- **The root height density integrates to `1`.** -/
theorem integral_yuleRootReal (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ R in Ioi 0, yuleRootReal k b R = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun R _ => hasDerivAt_yuleRootCdf k b R) (fun R hR => yuleRootReal_nonneg k hb (mem_Ioi.1 hR).le)
    (tendsto_yuleRootCdf k hb)]
  simp [yuleRootCdf]

theorem integrableOn_yuleRootReal (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (yuleRootReal k b) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun R _ => hasDerivAt_yuleRootCdf k b R)
    (fun _ hR => yuleRootReal_nonneg k hb (mem_Ioi.1 hR).le) (tendsto_yuleRootCdf k hb)

theorem continuous_yuleRootReal (k : ℕ) : Continuous fun p : ℝ × ℝ => yuleRootReal k p.1 p.2 := by
  unfold yuleRootReal; fun_prop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The density of the root height of the Yule tree conditioned on its `n` tips only. -/
noncomputable def yuleRootLaw (ι : Type*) [Fintype ι] (b R : ℝ) : ℝ≥0∞ :=
  (Ioi 0).indicator (fun R => ENNReal.ofReal (yuleRootReal (Fintype.card ι - 2) b R)) R

theorem measurable_yuleRootLaw (b : ℝ) : Measurable (yuleRootLaw ι b) :=
  (ENNReal.measurable_ofReal.comp ((continuous_yuleRootReal _).comp
    (continuous_const.prodMk continuous_id)).measurable).indicator measurableSet_Ioi

theorem isProbabilityMeasure_withDensity_yuleRootLaw {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (volume.withDensity (yuleRootLaw ι b)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold yuleRootLaw
  rw [lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_yuleRootReal _ hb)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun R hR =>
        yuleRootReal_nonneg _ hb (le_of_lt hR))),
    integral_yuleRootReal _ hb, ENNReal.ofReal_one]

/-! ### The prior -/

section Prior

variable [Nonempty ι]

/-- The Yule root-age kernel, `R ↦ yuleRootPrior b R`. -/
noncomputable def yuleRootKernelR (b : ℝ) : Kernel ℝ (TimeTree ι) :=
  bdRootKernel (Φ := ℝ) (b := fun _ => b) (d := fun _ => 0) (ρ := fun _ => 1) (R := id)
    measurable_const measurable_const measurable_const measurable_id

/-- **PhyloSpec's `Yule(birthRate, taxa)`: the Yule prior conditioned on the number of taxa
only**, its root height with density `yuleRootLaw` followed by the Yule prior conditioned on that
root age. -/
noncomputable def yuleTaxaPrior (b : ℝ) : Measure (TimeTree ι) :=
  (volume.withDensity (yuleRootLaw ι b)).bind (yuleRootKernelR b)

/-- **It is a probability measure.** -/
theorem isProbabilityMeasure_yuleTaxaPrior {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (yuleTaxaPrior (ι := ι) b) := by
  have := isProbabilityMeasure_withDensity_yuleRootLaw (ι := ι) hb
  constructor
  rw [yuleTaxaPrior, Measure.bind_apply MeasurableSet.univ
    (yuleRootKernelR b).measurable.aemeasurable]
  have h : ∀ᵐ R ∂volume.withDensity (yuleRootLaw ι b), yuleRootKernelR (ι := ι) b R univ = 1 := by
    rw [ae_withDensity_iff (measurable_yuleRootLaw b)]
    refine Eventually.of_forall fun R hR => ?_
    have hR0 : 0 < R := by
      by_contra h; exact hR (indicator_of_notMem (fun h' => h h') _)
    have := isProbabilityMeasure_yuleRootPrior (ι := ι) hb hR0
    show yuleRootPrior (ι := ι) b R univ = 1
    exact measure_univ
  rw [lintegral_congr_ae h, lintegral_one, measure_univ]

/-- `n! / R`, with `R` the number of ranked trees. -/
noncomputable def yuleConst (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ≥0∞ :=
  ((Fintype.card ι)! : ℝ≥0∞) / Fintype.card (RankedTrees ι)

/-- The density of the Yule prior conditioned on the number of taxa, at heights `x` in order of
rank: `n! / R · e^{-b R} · ∏_j b e^{-b x_j}` at positive increasing `x`, `R` the top. -/
noncomputable def yuleTaxaG (b : ℝ) (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  (posIncr (Fintype.card ι - 1)).indicator (fun x => yuleConst ι *
    ENNReal.ofReal (Real.exp (-(b * topHeight x))) *
      ∏ j, ENNReal.ofReal (b * Real.exp (-(b * x j)))) x

/-- The density on tree space of the Yule prior conditioned on the number of taxa. -/
noncomputable def yuleTaxaDens (b : ℝ) : TimeTree ι → ℝ≥0∞ :=
  rankTreeDens fun _ => yuleTaxaG b

theorem measurable_yuleTaxaG : Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) =>
    yuleTaxaG (ι := ι) q.1 q.2 := by
  have ht : Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) => topHeight q.2 :=
    measurable_topHeight.comp measurable_snd
  have h1 : Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) =>
      ENNReal.ofReal (Real.exp (-(q.1 * topHeight q.2))) := by fun_prop
  have h2 : ∀ j, Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) =>
      ENNReal.ofReal (q.1 * Real.exp (-(q.1 * q.2 j))) := fun j => by fun_prop
  have h : Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) => yuleConst ι *
      ENNReal.ofReal (Real.exp (-(q.1 * topHeight q.2))) *
        ∏ j, ENNReal.ofReal (q.1 * Real.exp (-(q.1 * q.2 j))) :=
    (measurable_const.mul h1).mul (Finset.measurable_prod _ fun j _ => h2 j)
  exact h.indicator ((measurableSet_posIncr _).preimage measurable_snd)

/-- **The density is measurable jointly in the birth rate and the tree.** -/
theorem measurable_yuleTaxaDens :
    Measurable fun z : ℝ × TimeTree ι => yuleTaxaDens (ι := ι) z.1 z.2 := by
  classical
  unfold yuleTaxaDens rankTreeDens
  refine Finset.measurable_sum _ fun r _ => Measurable.ite ?_ ?_ measurable_const
  · exact measurable_snd (TimeTree.measurable_toGen (measurableSet_rankedOfGen_eq_some r.1))
  · have := (measurable_yuleTaxaG (ι := ι)).comp (measurable_fst.prodMk
      ((measurable_rankHeights (ι := ι) (Fintype.card ι - 1)).comp
        (TimeTree.measurable_toGen.comp measurable_snd)))
    exact this

theorem yuleTaxaDens_ne_top (b : ℝ) (t : TimeTree ι) : yuleTaxaDens (ι := ι) b t ≠ ∞ := by
  have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
  unfold yuleTaxaDens rankTreeDens
  refine ENNReal.sum_ne_top.2 fun r _ => ?_
  split_ifs
  · dsimp only
    unfold yuleTaxaG
    by_cases h : rankHeights t.toGen (Fintype.card ι - 1) ∈ posIncr (Fintype.card ι - 1)
    · rw [Set.indicator_of_mem h]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.div_ne_top (by simp) (by simp [Fintype.card_ne_zero])) ENNReal.ofReal_ne_top)
        (ENNReal.prod_ne_top fun j _ => ENNReal.ofReal_ne_top)
    · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top
  · exact ENNReal.zero_ne_top

/-- **The density of the Yule prior conditioned on the number of taxa** on `refMeasure 0`:
`n! / R · e^{-b R} · ∏_j b e^{-b x_j}` at positive increasing heights `x` with `R` on top, the
root height counted twice. -/
theorem yuleTaxaPrior_eq_withDensity (hn : 2 ≤ Fintype.card ι) {b : ℝ} (hb : 0 < b) :
    yuleTaxaPrior (ι := ι) b = (refMeasure fun _ : ι => (0 : ℝ)).withDensity (yuleTaxaDens b) := by
  rw [yuleTaxaPrior, yuleRootKernelR, bdRootKernel,
    bind_rootIidKernel (g := fun p => bdDepth b 0 1 (id p)) hn (measurable_yuleRootLaw b) _
      (fun R hR => indicator_of_notMem (fun h => absurd (mem_Ioi.1 h) (not_lt.2 hR)) _)
      (fun R x hx => bdDepth_of_ge hx)]
  congr 1
  unfold rootJointDens yuleTaxaDens
  congr 1
  funext r
  unfold yuleTaxaG
  refine Set.indicator_congr fun x hx => ?_
  set m := Fintype.card ι - 2
  have hk : Fintype.card ι - 1 = m + 1 := by omega
  have ht : m < Fintype.card ι - 1 := by omega
  set R := topHeight x
  have hRx : R = x ⟨m, ht⟩ := by simp [R, topHeight, ht, m]
  have hR0 : 0 < R := hRx ▸ hx.2 _
  have hlR : ∀ j : Fin m, x ⟨j, by omega⟩ < R := fun j => hRx ▸
    hx.1 (show (⟨j, _⟩ : Fin (Fintype.card ι - 1)) < ⟨m, ht⟩ from (show (j : ℕ) < m from j.isLt))
  have hl0 : ∀ j : Fin m, 0 < x ⟨j, by omega⟩ := fun j => hx.2 _
  set u := 1 - Real.exp (-(b * R))
  have hu : 0 < u := by
    have : Real.exp (-(b * R)) < 1 := by
      simpa using Real.exp_lt_exp.2 (show -(b * R) < 0 by nlinarith)
    simp only [u]; linarith
  simp only [id]
  rw [prod_split_top hk, ← hRx]
  have hlow : ∀ j : Fin m, lowerHeights x j = x ⟨j, by omega⟩ := fun j => rfl
  simp only [hlow]
  rw [Finset.prod_congr rfl fun (j : Fin m) _ => yuleDepth_eq hb R (x ⟨j, by omega⟩),
    Finset.prod_congr rfl fun (j : Fin m) _ => indicator_of_mem (s := Ioo 0 R) ⟨hl0 j, hlR j⟩ _,
    yuleRootLaw, indicator_of_mem (mem_Ioi.2 hR0)]
  -- combine `u^m` with the `m` factors `1 / u`
  have hprod : ENNReal.ofReal u ^ m * ∏ j : Fin m,
      ENNReal.ofReal (b * Real.exp (-(b * x ⟨j, by omega⟩)) / u)
      = ∏ j : Fin m, ENNReal.ofReal (b * Real.exp (-(b * x ⟨j, by omega⟩))) := by
    rw [show ENNReal.ofReal u ^ m = ∏ _j : Fin m, ENNReal.ofReal u by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← ENNReal.ofReal_mul hu.le]
    congr 1
    field_simp
  have hroot : ENNReal.ofReal (yuleRootReal m b R)
      = (((m + 2) * (m + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(b * R)))
        * ENNReal.ofReal (b * Real.exp (-(b * R))) * ENNReal.ofReal u ^ m := by
    rw [yuleRootReal, ← ENNReal.ofReal_pow hu.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hfact : (Fintype.card ι)! = (m + 2) * (m + 1) * m ! := by
    rw [show Fintype.card ι = m + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
  have e1 : ((Fintype.card ι - 2)! : ℝ≥0∞) = (m ! : ℝ≥0∞) := rfl
  rw [hroot, ← hprod, yuleConst, rootConst, hfact, e1, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul, show (1 - Real.exp (-(b * R))) = u from rfl]
  push_cast
  ring

end Prior

end PhyloLean
