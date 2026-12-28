import PhyloLean.BirthDeath.Forward.RootBridgeSA

/-!
# Two lineages at a fixed root age: the planar tree, for any edge solution

Two independent lineages of the process, started at the root age `x`, on the event that both leave
sampled tips (`Planar.bothCount n`: `n` tips in all), joined at `x`. This is the form without
sampled ancestors of `RootPlanarSA`, for any solution `g` of the edge equation (`EdgeSolution`),
so that it covers the process with no sampling through time at every rate, the death rate equal
to the birth rate included, where Stadler's closed form is not defined.

The reference measure `vecMeasure` puts Lebesgue measure on every gap, the root gap included,
while here the root gap is fixed at `x`. The density is written with the root gap *pinned*
(`edgeRootPin`): the density of a lineage at a height `h > x` whose root is at gap `k`, with the
root gap replaced by `x` (`PlanarVec.setGap`), times the indicator that the root gap is in
`[x, x + 1]`. The integral over the root gap is exactly `1`, with no almost-everywhere statement
in the root age.

| Theorem | Statement |
|---|---|
| `EdgeSolution.bdsRootE_tree_set` | the two lineages at `x`, as sets of planar trees |
| `EdgeSolution.lintegral_bdsRoot_tree'` | **the planar tree of the two lineages at `x` has the pinned density** |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho : ℝ}

/-- The density of the planar tree of two lineages at the root age `x`, with the root at gap `k`,
in the coordinates of a tree from a lineage at `h > x`: the root gap of `w` is replaced by `x`,
and is integrated out over `[x, x + 1]`. -/
noncomputable def edgeRootPin (lam : ℝ) (g : ℝ → ℝ) (m k : ℕ) (x h : ℝ)
    (w : PlanarVec m) : ℝ≥0∞ :=
  (Icc x (x + 1)).indicator 1 (w.gapH k) *
    {w | PlanarVec.RootAt k w}.indicator (edgeTreeDens lam g m h) (PlanarVec.setGap k x w)

theorem measurable_edgeRootPin {g : ℝ → ℝ} (hg : Measurable g) (lam : ℝ) (m k : ℕ) (x h : ℝ) :
    Measurable (edgeRootPin lam g m k x h) :=
  ((measurable_one.indicator measurableSet_Icc).comp (PlanarVec.measurable_gapH _ k)).mul
    ((((measurable_edgeTreeDens hg lam m).comp (measurable_const.prodMk measurable_id)).indicator
      (PlanarVec.measurableSet_rootAt _ k)).comp (PlanarVec.measurable_setGap _ k x))

variable (hp : BdsParams lam mu psi rho)

/-- **Two lineages at the root age `x`, as a planar tree, set by set.** -/
theorem EdgeSolution.bdsRootE_tree_set {p₀ g : ℝ → ℝ} (sol : EdgeSolution lam mu psi rho p₀ g)
    (hl : 0 < lam) (m : ℕ) {x h : ℝ} (hx : 0 < x) (hxh : x < h) {B : Set (PlanarVec (m + 1))}
    (hB : MeasurableSet B) :
    ENNReal.ofReal (lam * g h / g x) *
        bdsRootE hp {a | a.count = m + 2 ∧ Planar.rt (m + 1) a ∈ B} x
      = ∑ k ∈ Finset.range (m + 1),
          ∫⁻ w, edgeRootPin lam g (m + 1) k x h w * B.indicator 1 (PlanarVec.setGap k x w)
            ∂vecMeasure rho psi (m + 1) := by
  have hxI : x ∈ Ioo 0 h := ⟨hx, hxh⟩
  have hD : ∀ j, Measurable (edgeTreeDens lam g j x) := fun j =>
    (measurable_edgeTreeDens sol.measurable_g lam j).comp (measurable_const.prodMk measurable_id)
  rw [bdsRootE, join_preimage_eq, measure_biUnion_finset, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := by have := Finset.mem_range.1 hk; omega
    rw [prod_piece_edge hp sol.measurable_g hB (sol.bdsLaw_tree hp hl k hx.le)
      (sol.bdsLaw_tree hp hl (m - k) hx.le)]
    have hf : Measurable fun z : PlanarVec k × PlanarVec (m - k) =>
        B.indicator (1 : PlanarVec (m + 1) → ℝ≥0∞) (PlanarVec.cat m k (x, z)) *
          (edgeTreeDens lam g k x z.1 * edgeTreeDens lam g (m - k) x z.2) :=
      ((measurable_one.indicator hB).comp ((PlanarVec.measurable_cat m k).comp
        (measurable_const.prodMk measurable_id))).mul
        (((hD k).comp measurable_fst).mul ((hD (m - k)).comp measurable_snd))
    have hG : Measurable fun w : PlanarVec (m + 1) =>
        edgeRootPin lam g (m + 1) k x h w * B.indicator 1 (PlanarVec.setGap k x w) :=
      (measurable_edgeRootPin sol.measurable_g lam (m + 1) k x h).mul
        ((measurable_one.indicator hB).comp (PlanarVec.measurable_setGap _ k x))
    rw [← map_cat rho psi hk', lintegral_map hG (PlanarVec.measurable_cat m k),
      lintegral_prod (fun a : ℝ × PlanarVec k × PlanarVec (m - k) =>
        edgeRootPin lam g (m + 1) k x h (PlanarVec.cat m k a) *
          B.indicator 1 (PlanarVec.setGap k x (PlanarVec.cat m k a)))
        (hG.comp (PlanarVec.measurable_cat m k)).aemeasurable]
    have key : ∀ (x' : ℝ) (z : PlanarVec k × PlanarVec (m - k)),
        edgeRootPin lam g (m + 1) k x h (PlanarVec.cat m k (x', z)) *
            B.indicator 1 (PlanarVec.setGap k x (PlanarVec.cat m k (x', z)))
          = (Icc x (x + 1)).indicator 1 x' *
            (ENNReal.ofReal (lam * g h / g x) *
              (B.indicator (1 : PlanarVec (m + 1) → ℝ≥0∞) (PlanarVec.cat m k (x, z)) *
                (edgeTreeDens lam g k x z.1 * edgeTreeDens lam g (m - k) x z.2))) := by
      rintro x' ⟨z1, z2⟩
      have hc := edgeTreeDens_cat sol.g_pos hl.le hk' h x z1 z2
      rw [indicator_of_mem hxI] at hc
      rw [edgeRootPin, PlanarVec.setGap_cat, PlanarVec.gapH_cat_root hk', ← hc]
      ring
    simp_rw [key]
    rw [lintegral_congr fun x' => lintegral_const_mul _ (hf.const_mul _),
      lintegral_mul_const _ (measurable_one.indicator measurableSet_Icc),
      lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, lintegral_const_mul _ hf]
    simp
  · intro k _ k' _ hne
    refine Set.disjoint_left.2 fun z h1 h2 => hne ?_
    have := h1.1.symm.trans h2.1
    omega
  · intro k _
    exact ((measurableSet_count _).preimage measurable_fst).inter
      (((measurableSet_count _).preimage measurable_snd).inter
        (((PlanarVec.measurable_cat m k).comp (measurable_const.prodMk
          ((Planar.measurable_rt k).prodMap (Planar.measurable_rt (m - k))))) hB))

/-- **Two lineages at the root age `x`, as a planar tree.** The two daughters of a birth at
`x > 0` both leave sampled tips, `m + 2` in all. The planar tree of the joined outcome has, for
each position `k` of the root, the density of the tree of a lineage at `h > x` with its root gap
set to `x`, divided by the weight `λ g(h) / g(x)` of the edge from `h` down to a birth at `x`. -/
theorem EdgeSolution.lintegral_bdsRoot_tree {p₀ g : ℝ → ℝ}
    (sol : EdgeSolution lam mu psi rho p₀ g) (hl : 0 < lam)
    (m : ℕ) {x h : ℝ} (hx : 0 < x) (hxh : x < h) {Φ : PlanarVec (m + 1) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ENNReal.ofReal (lam * g h / g x) *
        ∫⁻ z in Planar.bothCount (m + 2), Φ (Planar.rt (m + 1) (Planar.join x z.1 z.2))
          ∂((bdsLaw hp x).prod (bdsLaw hp x))
      = ∑ k ∈ Finset.range (m + 1),
          ∫⁻ w, edgeRootPin lam g (m + 1) k x h w * Φ (PlanarVec.setGap k x w)
            ∂vecMeasure rho psi (m + 1) := by
  set κ := ENNReal.ofReal (lam * g h / g x)
  set P2 := (bdsLaw hp x).prod (bdsLaw hp x)
  have hJ : Measurable fun z : Planar × Planar => Planar.rt (m + 1) (Planar.join x z.1 z.2) :=
    (Planar.measurable_rt _).comp (Planar.measurable_join_right x)
  set μL := (P2.restrict (Planar.bothCount (m + 2))).map
    (fun z : Planar × Planar => Planar.rt (m + 1) (Planar.join x z.1 z.2)) with hμL
  set μR : Measure (PlanarVec (m + 1)) := ∑ k ∈ Finset.range (m + 1),
      ((vecMeasure rho psi (m + 1)).withDensity (edgeRootPin lam g (m + 1) k x h)).map
        (PlanarVec.setGap k x) with hμR
  have hμ : κ • μL = μR := by
    ext B hB
    have hset : (fun z : Planar × Planar => Planar.rt (m + 1) (Planar.join x z.1 z.2)) ⁻¹' B ∩
        Planar.bothCount (m + 2)
        = (fun z : Planar × Planar => Planar.join x z.1 z.2) ⁻¹'
          {a | a.count = m + 2 ∧ Planar.rt (m + 1) a ∈ B} ∩ Planar.both := by
      ext z
      simp only [Planar.bothCount, mem_inter_iff, mem_preimage, mem_ofPred_eq, Planar.count_join]
      tauto
    have key := sol.bdsRootE_tree_set hp hl m hx hxh hB
    rw [bdsRootE] at key
    rw [smul_apply, smul_eq_mul, hμL, Measure.map_apply hJ hB, Measure.restrict_apply (hJ hB),
      hset, key, hμR]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpre := PlanarVec.measurable_setGap (m + 1) k x hB
    rw [Measure.map_apply (PlanarVec.measurable_setGap _ k x) hB, withDensity_apply _ hpre,
      ← lintegral_indicator hpre]
    refine lintegral_congr fun w => ?_
    by_cases hw : PlanarVec.setGap k x w ∈ B
    · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ PlanarVec.setGap k x ⁻¹' B from hw),
        Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hw,
        indicator_of_notMem (show w ∉ PlanarVec.setGap k x ⁻¹' B from hw), mul_zero]
  calc κ * ∫⁻ z in Planar.bothCount (m + 2), Φ (Planar.rt (m + 1) (Planar.join x z.1 z.2)) ∂P2
      = ∫⁻ w, Φ w ∂(κ • μL) := by
        rw [lintegral_smul_measure, hμL, lintegral_map hΦ hJ, smul_eq_mul]
    _ = ∫⁻ w, Φ w ∂μR := by rw [hμ]
    _ = _ := by
        rw [hμR, lintegral_finsetSum_measure]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_map hΦ (PlanarVec.measurable_setGap _ k x)]
        exact lintegral_withDensity_eq_lintegral_mul _
          (measurable_edgeRootPin sol.measurable_g lam _ k x h)
          (hΦ.comp (PlanarVec.measurable_setGap _ k x))

/-- The same for `M ≥ 1` gaps. -/
theorem EdgeSolution.lintegral_bdsRoot_tree' {p₀ g : ℝ → ℝ}
    (sol : EdgeSolution lam mu psi rho p₀ g) (hl : 0 < lam)
    {M : ℕ} (hM : 1 ≤ M) {x h : ℝ} (hx : 0 < x) (hxh : x < h)
    {Φ : PlanarVec M → ℝ≥0∞} (hΦ : Measurable Φ) :
    ENNReal.ofReal (lam * g h / g x) *
        ∫⁻ z in Planar.bothCount (M + 1), Φ (Planar.rt M (Planar.join x z.1 z.2))
          ∂((bdsLaw hp x).prod (bdsLaw hp x))
      = ∑ k ∈ Finset.range M,
          ∫⁻ w, edgeRootPin lam g M k x h w * Φ (PlanarVec.setGap k x w)
            ∂vecMeasure rho psi M := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  exact sol.lintegral_bdsRoot_tree hp hl m hx hxh hΦ

end PhyloLean
