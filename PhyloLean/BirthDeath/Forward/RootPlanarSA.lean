import PhyloLean.BirthDeath.Forward.DensitySA

/-!
# Two lineages at a fixed root age: the planar tree

Two independent lineages of the process with removal probability `r`, started at the root age `x`,
on the event that both leave samples (`Planar.bothCount n`: `n` samples in all), joined at `x`.
By `bdsrLaw_tree` for each lineage the planar tree has the density of `bdsrTreeDens` on each side.

The reference measures `saVec` put Lebesgue measure on every gap, the root gap included, while here
the root gap is fixed at `x`. The density is therefore written with the root gap *pinned*
(`rootPin`): the density of a lineage at a height `h > x` whose root, at gap `k`, is a birth, with
the root gap replaced by `x` (`PlanarVec.setGap`), times the indicator that the root gap is in
`[x, x + 1]`. The reference measure does not depend on the root gap, so the integral over it is
exactly `1`, with no almost-everywhere statement in the root age; the factor of the stem,
`λ g(h) / g(x)`, is the only trace of `h`.

| Object | Meaning |
|---|---|
| `PlanarVec.setGap k x w` | the planar tree `w` with gap `k` set to `x` |
| `rootPin … m k D x h` | the density of a lineage at `h` with the root at gap `k`, the root gap pinned at `x` |
| `Planar.bothCount n` | both lineages leave samples, `n` in all |

| Theorem | Statement |
|---|---|
| `bdsrRootE_tree_set` | the two lineages at `x`, as sets of planar trees |
| `lintegral_bdsrRoot_tree` | integrals over the planar tree of the two lineages, for `m + 2` samples |
| `lintegral_bdsrRoot_tree'` | **the planar tree of the two lineages at `x` has the pinned density**, for `M + 1 ≥ 2` samples |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace PlanarVec

/-- `w` with gap `k` set to `x`. -/
def setGap {m : ℕ} (k : ℕ) (x : ℝ) (w : PlanarVec m) : PlanarVec m
  | .inl i => w (.inl i)
  | .inr j => if (j : ℕ) = k then x else w (.inr j)

theorem measurable_setGap (m k : ℕ) (x : ℝ) : Measurable (setGap (m := m) k x) := by
  refine measurable_pi_iff.2 fun i => ?_
  rcases i with i | j
  · exact measurable_pi_apply _
  · simp only [setGap]
    split
    · exact measurable_const
    · exact measurable_pi_apply _

/-- Setting the root gap of two joined trees is joining them at the new height. -/
theorem setGap_cat {m k : ℕ} (x x' : ℝ) (z : PlanarVec k × PlanarVec (m - k)) :
    setGap k x (cat m k (x', z)) = cat m k (x, z) := by
  funext i
  rcases i with i | j
  · rfl
  · simp only [setGap, cat]
    by_cases hj : (j : ℕ) = k
    · simp [hj]
    · simp only [hj, ↓reduceIte, ↓reduceDIte]

end PlanarVec

variable {lam mu psi rho r : ℝ}

/-- The density of the planar tree of two lineages at the root age `x`, with the root at gap `k`
and sampled ancestors at `D`, in the coordinates of a tree from a lineage at `h > x`: the root gap
of `w` is replaced by `x`, and is integrated out over `[x, x + 1]`. -/
noncomputable def rootPin (lam mu psi rho r : ℝ) (m k : ℕ) (D : Finset ℕ) (x h : ℝ)
    (w : PlanarVec m) : ℝ≥0∞ :=
  (Icc x (x + 1)).indicator 1 (w.gapH k) *
    {w | PlanarVec.RootAt k w}.indicator (bdsrTreeDens lam mu psi rho r m D h)
      (PlanarVec.setGap k x w)

theorem measurable_rootPin (lam mu psi rho r : ℝ) (m k : ℕ) (D : Finset ℕ) (x h : ℝ) :
    Measurable (rootPin lam mu psi rho r m k D x h) :=
  ((measurable_one.indicator measurableSet_Icc).comp (PlanarVec.measurable_gapH _ k)).mul
    (((measurable_bdsrTreeDens_right lam mu psi rho r m D h).indicator
      (PlanarVec.measurableSet_rootAt _ k)).comp (PlanarVec.measurable_setGap _ k x))

/-- **Two lineages at the root age `x`, as a planar tree, set by set.** -/
theorem bdsrRootE_tree_set (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (m : ℕ) {x h : ℝ} (hx : 0 < x) (hxh : x < h) {B : Set (PlanarVec (m + 1))}
    (hB : MeasurableSet B) :
    ENNReal.ofReal (lam * bdsG lam mu psi rho h / bdsG lam mu psi rho x) *
        bdsrRootE hp {a | a.count = m + 2 ∧ Planar.rt (m + 1) a ∈ B} x
      = ∑ k ∈ Finset.range (m + 1), ∑ D ∈ (Finset.range (m + 1)).powerset with k ∉ D,
          ∫⁻ w, rootPin lam mu psi rho r (m + 1) k D x h w * B.indicator 1 (PlanarVec.setGap k x w)
            ∂saVec rho psi (m + 1) D := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have hxI : x ∈ Ioo 0 h := ⟨hx, hxh⟩
  rw [bdsrRootE, join_preimage_eq, measure_biUnion_finset, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := by have := Finset.mem_range.1 hk; omega
    rw [prod_pieceSA hp hB (bdsrLaw_tree hp hl hpsi k hx.le)
      (bdsrLaw_tree hp hl hpsi (m - k) hx.le), sum_birth_reindex hk', Finset.mul_sum]
    refine Finset.sum_congr rfl fun D1 hD1 => ?_
    have hD1' : ∀ i ∈ D1, i < k := fun i hi =>
      Finset.mem_range.1 (Finset.mem_powerset.1 hD1 hi)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D2 _ => ?_
    set D := D1 ∪ D2.image (· + (k + 1))
    have hf : Measurable fun z : PlanarVec k × PlanarVec (m - k) =>
        B.indicator (1 : PlanarVec (m + 1) → ℝ≥0∞) (PlanarVec.cat m k (x, z)) *
          (bdsrTreeDens lam mu psi rho r k D1 x z.1 *
            bdsrTreeDens lam mu psi rho r (m - k) D2 x z.2) :=
      ((measurable_one.indicator hB).comp ((PlanarVec.measurable_cat m k).comp
        (measurable_const.prodMk measurable_id))).mul
        (((measurable_bdsrTreeDens lam mu psi rho r k D1).comp
          (measurable_const.prodMk measurable_fst)).mul
        ((measurable_bdsrTreeDens lam mu psi rho r (m - k) D2).comp
          (measurable_const.prodMk measurable_snd)))
    have hG : Measurable fun w : PlanarVec (m + 1) =>
        rootPin lam mu psi rho r (m + 1) k D x h w * B.indicator 1 (PlanarVec.setGap k x w) :=
      (measurable_rootPin lam mu psi rho r (m + 1) k D x h).mul
        ((measurable_one.indicator hB).comp (PlanarVec.measurable_setGap _ k x))
    rw [← map_cat_saVec rho psi hk' hD1', lintegral_map hG (PlanarVec.measurable_cat m k),
      lintegral_prod (fun a : ℝ × PlanarVec k × PlanarVec (m - k) =>
        rootPin lam mu psi rho r (m + 1) k D x h (PlanarVec.cat m k a) *
          B.indicator 1 (PlanarVec.setGap k x (PlanarVec.cat m k a)))
        (hG.comp (PlanarVec.measurable_cat m k)).aemeasurable]
    have key : ∀ (x' : ℝ) (z : PlanarVec k × PlanarVec (m - k)),
        rootPin lam mu psi rho r (m + 1) k D x h (PlanarVec.cat m k (x', z)) *
            B.indicator 1 (PlanarVec.setGap k x (PlanarVec.cat m k (x', z)))
          = (Icc x (x + 1)).indicator 1 x' *
            (ENNReal.ofReal (lam * bdsG lam mu psi rho h / bdsG lam mu psi rho x) *
              (B.indicator (1 : PlanarVec (m + 1) → ℝ≥0∞) (PlanarVec.cat m k (x, z)) *
                (bdsrTreeDens lam mu psi rho r k D1 x z.1 *
                  bdsrTreeDens lam mu psi rho r (m - k) D2 x z.2))) := by
      rintro x' ⟨z1, z2⟩
      have hc := bdsrTreeDens_cat (r := r) (D2 := D2) hc1 hc2 hl.le hk' hD1' h x z1 z2
      rw [indicator_of_mem hxI] at hc
      rw [rootPin, PlanarVec.setGap_cat, PlanarVec.gapH_cat_root hk', ← hc]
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

namespace Planar

/-- Pairs of outcomes that both have a tip, with `n` tips in all: the two sides of a root over `n`
samples. -/
def bothCount (n : ℕ) : Set (Planar × Planar) := {z | z.1.count + z.2.count = n} ∩ both

theorem measurableSet_bothCount (n : ℕ) : MeasurableSet (bothCount n) := by
  have hf : Measurable fun x : Planar × Planar => x.1.count + x.2.count :=
    (measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)
  exact (hf (measurableSet_singleton n)).inter measurableSet_both

end Planar

/-- **Two lineages at the root age `x`, as a planar tree.** The two daughters of a birth at
`x > 0` both leave samples, `m + 2` in all. The planar tree of the joined outcome has, for each
position `k` of the root and each set `D ∌ k` of positions of sampled ancestors, the density of
the tree of a lineage at `h > x` with its root gap set to `x`, divided by the weight
`λ g(h) / g(x)` of the edge from `h` down to a birth at `x`. -/
theorem lintegral_bdsrRoot_tree (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (m : ℕ) {x h : ℝ} (hx : 0 < x) (hxh : x < h) {Φ : PlanarVec (m + 1) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ENNReal.ofReal (lam * bdsG lam mu psi rho h / bdsG lam mu psi rho x) *
        ∫⁻ z in Planar.bothCount (m + 2), Φ (Planar.rt (m + 1) (Planar.join x z.1 z.2))
          ∂((bdsrLaw hp x).prod (bdsrLaw hp x))
      = ∑ k ∈ Finset.range (m + 1), ∑ D ∈ (Finset.range (m + 1)).powerset with k ∉ D,
          ∫⁻ w, rootPin lam mu psi rho r (m + 1) k D x h w * Φ (PlanarVec.setGap k x w)
            ∂saVec rho psi (m + 1) D := by
  set κ := ENNReal.ofReal (lam * bdsG lam mu psi rho h / bdsG lam mu psi rho x)
  set P2 := (bdsrLaw hp x).prod (bdsrLaw hp x)
  have hJ : Measurable fun z : Planar × Planar => Planar.rt (m + 1) (Planar.join x z.1 z.2) :=
    (Planar.measurable_rt _).comp (Planar.measurable_join_right x)
  set μL := (P2.restrict (Planar.bothCount (m + 2))).map
    (fun z : Planar × Planar => Planar.rt (m + 1) (Planar.join x z.1 z.2)) with hμL
  set μR : Measure (PlanarVec (m + 1)) := ∑ k ∈ Finset.range (m + 1),
    ∑ D ∈ (Finset.range (m + 1)).powerset with k ∉ D,
      ((saVec rho psi (m + 1) D).withDensity (rootPin lam mu psi rho r (m + 1) k D x h)).map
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
    have key := bdsrRootE_tree_set hp hl hpsi m hx hxh hB
    rw [bdsrRootE] at key
    rw [smul_apply, smul_eq_mul, hμL, Measure.map_apply hJ hB, Measure.restrict_apply (hJ hB),
      hset, key, hμR]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun D _ => ?_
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
        rw [lintegral_finsetSum_measure]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [lintegral_map hΦ (PlanarVec.measurable_setGap _ k x)]
        exact lintegral_withDensity_eq_lintegral_mul _
          (measurable_rootPin lam mu psi rho r _ k D x h)
          (hΦ.comp (PlanarVec.measurable_setGap _ k x))

/-- The same for `M ≥ 1` gaps. -/
theorem lintegral_bdsrRoot_tree' (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) {M : ℕ} (hM : 1 ≤ M) {x h : ℝ} (hx : 0 < x) (hxh : x < h)
    {Φ : PlanarVec M → ℝ≥0∞} (hΦ : Measurable Φ) :
    ENNReal.ofReal (lam * bdsG lam mu psi rho h / bdsG lam mu psi rho x) *
        ∫⁻ z in Planar.bothCount (M + 1), Φ (Planar.rt M (Planar.join x z.1 z.2))
          ∂((bdsrLaw hp x).prod (bdsrLaw hp x))
      = ∑ k ∈ Finset.range M, ∑ D ∈ (Finset.range M).powerset with k ∉ D,
          ∫⁻ w, rootPin lam mu psi rho r M k D x h w * Φ (PlanarVec.setGap k x w)
            ∂saVec rho psi M D := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  exact lintegral_bdsrRoot_tree hp hl hpsi m hx hxh hΦ

end PhyloLean
