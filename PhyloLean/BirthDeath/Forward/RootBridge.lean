import PhyloLean.BirthDeath.Forward.RootPlanar
import PhyloLean.BirthDeath.Forward.ExtantOnly

/-!
# Two lineages at a fixed root age: the labelled tree, for any edge solution

The labelled form of `RootPlanar`, without sampled ancestors: two independent lineages at the root
age `x`, both leaving sampled tips, joined at `x` and labelled. Summed over the labellings of the
tips, the law of the sampling times and the labelled tree is `2 ^ (n - 1)` times the sum over
ranked trees of the integral, over the heights below the root, of the factors of a lineage at
`h > x` at the heights with the root at `x`, divided by the weight `λ g(h) / g(x)` of the edge
from `h` down to a birth at `x` (`EdgeSolution.bdsRoot_labelled_aux`). Each ordering of the gaps
contributes only where the root gap has the top rank (`edgeRootPin_planarOf`), and the root gap,
pinned, integrates to `1`.

| Theorem | Statement |
|---|---|
| `edgeRootPin_planarOf` | one ordering of the gaps with the root gap pinned |
| `lintegral_vecMeasure_planarOf` | an integral over planar trees, in the sampling times and the gaps |
| `EdgeSolution.bdsRoot_labelled_aux` | **the labelled tree of two lineages at a fixed root age** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {lam mu psi rho : ℝ}

section Integrand

variable [Nonempty ι]

/-- The factors of the origin and the nodes times `F`, on increasing heights. -/
noncomputable def edgeCoreInt (lam : ℝ) (g : ℝ → ℝ) (h : ℝ) (F : (ι → ℝ) × TimeTree ι → ℝ≥0∞)
    (d : ι → ℝ) (r : RankedTree ι) (y : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  {y | StrictMono y}.indicator
    (fun y' => edgeCoreDens lam g h d r y' * F (d, treeOfHeights d r y')) y

theorem measurable_edgeCoreInt {g : ℝ → ℝ} (hg : Measurable g) (lam h : ℝ)
    {F : (ι → ℝ) × TimeTree ι → ℝ≥0∞} (hF : Measurable F) (d : ι → ℝ) (r : RankedTree ι) :
    Measurable (edgeCoreInt lam g h F d r) := by
  refine Measurable.indicator (Measurable.mul ?_ ?_) PointProcess.measurableSet_strictMono
  · refine Measurable.indicator ?_ (MeasurableSet.inter ?_ (measurableSet_validHeights d r))
    · exact measurable_const.mul (Finset.measurable_prod _ fun k _ =>
        ENNReal.measurable_ofReal.comp (measurable_const.mul (hg.comp (measurable_pi_apply k))))
    · have : {y : Fin (Fintype.card ι - 1) → ℝ | ∀ k, y k ∈ Ioo 0 h}
          = ⋂ k, (fun y => y k) ⁻¹' Ioo 0 h := by ext y; simp
      rw [this]
      exact MeasurableSet.iInter fun k => measurable_pi_apply k measurableSet_Ioo
  · exact hF.comp (measurable_const.prodMk (measurable_treeOfHeights d r))

/-- **One ordering of the gaps with the root gap pinned.** -/
theorem edgeRootPin_planarOf (lam : ℝ) (g : ℝ → ℝ) {x : ℝ} (h : ℝ)
    (F : (ι → ℝ) × TimeTree ι → ℝ≥0∞)
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {k : ℕ} (hk : k < Fintype.card ι - 1)
    (d : ι → ℝ) {y : Fin (Fintype.card ι - 1) → ℝ} (hmono : StrictMono y)
    (hy : ∀ a j, d a ≠ y j) (hdx : ∀ a, d a ≠ x) :
    edgeRootPin lam g (Fintype.card ι - 1) k x h (planarOf d p.1 (y ∘ p.2)) *
        F (d, treeOfGen (labelGen p.1 (PlanarVec.setGap k x (planarOf d p.1 (y ∘ p.2)))))
      = if (p.2 ⟨k, hk⟩ : ℕ) = Fintype.card ι - 2 then
          (Icc x (x + 1)).indicator 1 (topHeight y) *
            (edgeTipFac g h d *
              edgeCoreInt lam g h F d (OrientedRankedTree.rankedOfPair p) (pinTop x y))
        else 0 := by
  have hn2 : Fintype.card ι - 2 < Fintype.card ι - 1 := by omega
  have hgap : (planarOf d p.1 (y ∘ p.2)).gapH k = y (p.2 ⟨k, hk⟩) := by
    rw [gapH_planarOf _ _ _ hk]; rfl
  rw [edgeRootPin, setGap_planarOf d p.1 (y ∘ p.2) hk x, hgap]
  by_cases htop : (p.2 ⟨k, hk⟩ : ℕ) = Fintype.card ι - 2
  · rw [ite_eq_left htop, ← topHeight_eq y htop, update_comp_eq_pinTop p.2 hk htop]
    set y' := pinTop x y with hy'
    unfold edgeCoreInt
    by_cases hm' : StrictMono y'
    · have hroot : PlanarVec.RootAt k (planarOf d p.1 (y' ∘ p.2)) := by
        intro j hj hjk
        rw [gapH_planarOf _ _ _ hj, gapH_planarOf _ _ _ hk]
        refine hm' ?_
        rw [Fin.lt_def, htop]
        have h1 := (p.2 ⟨j, hj⟩).isLt
        have h2 : (p.2 ⟨j, hj⟩ : ℕ) ≠ Fintype.card ι - 2 := fun h =>
          hjk (congrArg Fin.val (p.2.injective (Fin.ext (h.trans htop.symm))))
        omega
      have hyd : ∀ a j, d a ≠ y' j := by
        intro a j
        by_cases hj : (j : ℕ) < Fintype.card ι - 2
        · rw [hy', pinTop_apply_of_lt _ _ hj]; exact hy a j
        · rw [hy', pinTop_apply_of_not_lt _ _ hj]; exact hdx a
      rw [indicator_of_mem (s := {w | PlanarVec.RootAt k w}) hroot,
        indicator_of_mem (show y' ∈ {y | StrictMono y} from hm'),
        edgeTreeDens_planarOf lam g d p hm' hyd h, labelGen_eq_genOf d p hm']
      simp only [mul_assoc]
      rfl
    · have hnr : ¬ PlanarVec.RootAt k (planarOf d p.1 (y' ∘ p.2)) := by
        intro hr
        apply hm'
        intro i j hij
        have hij' : (i : ℕ) < j := hij
        have hj1 := j.isLt
        by_cases hj : (j : ℕ) < Fintype.card ι - 2
        · have hi : (i : ℕ) < Fintype.card ι - 2 := by omega
          rw [hy', pinTop_apply_of_lt _ _ hi, pinTop_apply_of_lt _ _ hj]
          exact hmono hij
        · have hjk : j = p.2 ⟨k, hk⟩ := Fin.ext (by omega)
          have hne : ((p.2.symm i : Fin _) : ℕ) ≠ k := fun hk' => by
            have : p.2.symm i = ⟨k, hk⟩ := Fin.ext hk'
            have h3 : i = p.2 ⟨k, hk⟩ := by rw [← this, Equiv.apply_symm_apply]
            rw [h3] at hij'
            omega
          have := hr (p.2.symm i) (p.2.symm i).isLt hne
          rw [gapH_planarOf _ _ _ (p.2.symm i).isLt, gapH_planarOf _ _ _ hk] at this
          simp only [Function.comp_apply, Fin.eta, Equiv.apply_symm_apply] at this
          rw [hjk]
          exact this
      rw [indicator_of_notMem (s := {w | PlanarVec.RootAt k w}) hnr,
        indicator_of_notMem (show y' ∉ {y | StrictMono y} from hm')]
      simp
  · rw [ite_eq_right htop]
    by_cases hI : y (p.2 ⟨k, hk⟩) ∈ Icc x (x + 1)
    · have hnr : ¬ PlanarVec.RootAt k (planarOf d p.1 (Function.update (y ∘ p.2) ⟨k, hk⟩ x)) := by
        intro hr
        set j0 := p.2.symm ⟨Fintype.card ι - 2, hn2⟩ with hj0
        have hj0k : (j0 : ℕ) ≠ k := fun h => htop (by
          have : j0 = ⟨k, hk⟩ := Fin.ext h
          rw [← this, hj0, Equiv.apply_symm_apply])
        have hne : j0 ≠ ⟨k, hk⟩ := fun h => hj0k (congrArg Fin.val h)
        have := hr j0 j0.isLt hj0k
        rw [gapH_planarOf _ _ _ j0.isLt, gapH_planarOf _ _ _ hk, Function.update_self,
          Fin.eta, Function.update_of_ne hne, Function.comp_apply, hj0,
          Equiv.apply_symm_apply] at this
        have h1 : y (p.2 ⟨k, hk⟩) ≤ y ⟨Fintype.card ι - 2, hn2⟩ :=
          hmono.monotone (by
            show (p.2 ⟨k, hk⟩ : ℕ) ≤ Fintype.card ι - 2
            have := (p.2 ⟨k, hk⟩).isLt; omega)
        linarith [hI.1]
      rw [indicator_of_notMem (s := {w | PlanarVec.RootAt k w}) hnr]
      simp
    · rw [indicator_of_notMem hI]
      simp

/-- With the top height in `[x, x + 1]`, the pinned integrand vanishes off increasing heights. -/
theorem edgeCoreInt_pinTop_eq_zero (lam : ℝ) (g : ℝ → ℝ) (x h : ℝ)
    (F : (ι → ℝ) × TimeTree ι → ℝ≥0∞) (d : ι → ℝ) (r : RankedTree ι)
    {y : Fin (Fintype.card ι - 1) → ℝ} (hy : ¬ StrictMono y) :
    (Icc x (x + 1)).indicator (1 : ℝ → ℝ≥0∞) (topHeight y) *
      edgeCoreInt lam g h F d r (pinTop x y) = 0 := by
  by_cases hI : topHeight y ∈ Icc x (x + 1)
  swap
  · rw [indicator_of_notMem hI, zero_mul]
  by_cases hP : StrictMono (pinTop x y)
  swap
  · rw [edgeCoreInt, indicator_of_notMem (show pinTop x y ∉ {y | StrictMono y} from hP), mul_zero]
  exfalso
  apply hy
  intro i j hij
  have hij' : (i : ℕ) < j := hij
  have hj1 := j.isLt
  by_cases hj : (j : ℕ) < Fintype.card ι - 2
  · have hi : (i : ℕ) < Fintype.card ι - 2 := by omega
    have := hP hij
    rwa [pinTop_apply_of_lt _ _ hi, pinTop_apply_of_lt _ _ hj] at this
  · have hi : (i : ℕ) < Fintype.card ι - 2 := by omega
    have := hP hij
    rw [pinTop_apply_of_lt _ _ hi, pinTop_apply_of_not_lt _ _ hj] at this
    have ht : topHeight y = y j := topHeight_eq y (by omega)
    rw [ht] at hI
    exact this.trans_le hI.1

end Integrand

section Main

variable [Nonempty ι]

theorem ae_pi_bdsTipRef_ne {x : ℝ} (hx : 0 < x) :
    ∀ᵐ d ∂Measure.pi (fun _ : ι => bdsTipRef), ∀ a, d a ≠ x := by
  rw [ae_all_iff]
  intro a
  have hd : (Measure.dirac (0 : ℝ)) {x} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton x),
      indicator_of_notMem (by simp [hx.ne])]
  have h0 : bdsTipRef {x} = 0 := by
    unfold bdsTipRef
    rw [add_apply, hd, zero_add, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left Real.volume_singleton
  have := Measure.pi_eval_preimage_null (fun _ : ι => bdsTipRef) (i := a) h0
  rw [ae_iff]
  convert this using 2
  ext d
  simp

/-- An integral over planar trees, as an integral over the sampling times of the labelled tips
and the gaps. -/
theorem lintegral_vecMeasure_planarOf {m : ℕ} (rho psi : ℝ) (e : Fin (m + 1) ≃ ι)
    {Ψ : PlanarVec m → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ w, Ψ w ∂vecMeasure rho psi m
      = ∫⁻ d, (∏ a, tipWeight rho psi (d a)) * (∫⁻ H : Fin m → ℝ, Ψ (planarOf d e H))
          ∂Measure.pi fun _ : ι => bdsTipRef := by
  rw [vecMeasure,
    ← (measurePreserving_sumPiEquivProdPi_symm (coordMeasure rho psi m)).lintegral_comp hΨ,
    lintegral_prod (f := fun z => Ψ
        ((MeasurableEquiv.sumPiEquivProdPi fun _ : PlanarIdx m => ℝ).symm z))
      (hΨ.comp (MeasurableEquiv.measurable _)).aemeasurable]
  rw [← lintegral_tipMeasure rho psi e (fun d => ∫⁻ H : Fin m → ℝ, Ψ (planarOf d e H))]
  refine lintegral_congr fun t => ?_
  have hw : ∀ H, (MeasurableEquiv.sumPiEquivProdPi fun _ : PlanarIdx m => ℝ).symm (t, H)
      = planarOf (fun a => t (e.symm a)) e H := fun H => by
    funext i
    rcases i with i | k
    · simp [planarOf]; rfl
    · rfl
  simp only [hw]
  rfl

variable (hp : BdsParams lam mu psi rho)

/-- **Two lineages at the root age `x`, labelled**: summed over the labellings of the tips, the
law of the sampling times and the labelled tree of the two lineages, both leaving sampled tips,
times the weight `λ g(h) / g(x)` of an edge from `h > x` down to a birth at `x`, is `2 ^ (n - 1)`
times the sum over ranked trees of the integral, over the heights below the root, of the factors
of a lineage at `h` at the heights with the root at `x`. -/
theorem EdgeSolution.bdsRoot_labelled_aux {p₀ g : ℝ → ℝ}
    (sol : EdgeSolution lam mu psi rho p₀ g)
    (hl : 0 < lam) (hn : 2 ≤ Fintype.card ι) {x h : ℝ} (hx : 0 < x) (hxh : x < h)
    {F : (ι → ℝ) × TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (lam * g h / g x) * ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
        ∫⁻ z in Planar.bothCount (Fintype.card ι - 1 + 1),
          F (labelled e (Planar.join x z.1 z.2)) ∂((bdsLaw hp x).prod (bdsLaw hp x))
      = ∫⁻ d, (∏ a, tipWeight rho psi (d a)) * (edgeTipFac g h d * (2 ^ (Fintype.card ι - 1) *
          ∑ r : RankedTrees ι, ∫⁻ z : Fin (Fintype.card ι - 2) → ℝ,
            edgeCoreInt lam g h F d r.1 (rootHeights x z)))
          ∂Measure.pi fun _ : ι => bdsTipRef := by
  set m := Fintype.card ι - 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hn2 : Fintype.card ι - 2 < m := by omega
  have hcard : Fintype.card ι = m + 1 := by omega
  set Q : (Fin (m + 1) ≃ ι) → Fin m → (ι → ℝ) → (Fin m → ℝ) → ℝ≥0∞ := fun e k d H =>
    edgeRootPin lam g m k x h (planarOf d e H) *
      F (d, treeOfGen (labelGen e (PlanarVec.setGap k x (planarOf d e H)))) with hQ
  have hQm : ∀ e k, Measurable fun q : (ι → ℝ) × (Fin m → ℝ) => Q e k q.1 q.2 := fun e k =>
    ((measurable_edgeRootPin sol.measurable_g lam m k x h).comp (measurable_planarOf e)).mul
      (hF.comp (measurable_fst.prodMk (measurable_treeOfGen.comp ((measurable_labelGen e).comp
        ((PlanarVec.measurable_setGap m k x).comp (measurable_planarOf e))))))
  have hKm : ∀ e k, Measurable fun d => ∫⁻ H, Q e k d H := fun e k =>
    Measurable.lintegral_prod_right' (hQm e k)
  have hΦ : ∀ e : Fin (m + 1) ≃ ι, Measurable fun w : PlanarVec m =>
      F (tipsOf e w, treeOfGen (labelGen e w)) := fun e =>
    hF.comp ((measurable_tipsOf e).prodMk (measurable_treeOfGen.comp (measurable_labelGen e)))
  have hTW : Measurable fun d : ι → ℝ => ∏ a, tipWeight rho psi (d a) :=
    Finset.measurable_prod _ fun a _ => (measurable_tipWeight rho psi).comp (measurable_pi_apply a)
  -- the planar tree, in the sampling times and the gaps
  have hL : ∀ e : Fin (m + 1) ≃ ι,
      ENNReal.ofReal (lam * g h / g x) * ∫⁻ z in Planar.bothCount (m + 1),
          F (labelled e (Planar.join x z.1 z.2)) ∂((bdsLaw hp x).prod (bdsLaw hp x))
        = ∫⁻ d, ∑ k : Fin m, (∏ a, tipWeight rho psi (d a)) * (∫⁻ H, Q e k d H)
            ∂Measure.pi fun _ : ι => bdsTipRef := by
    intro e
    refine (sol.lintegral_bdsRoot_tree' hp hl hm1 hx hxh (hΦ e)).trans ?_
    rw [Finset.sum_range (fun k => ∫⁻ w, edgeRootPin lam g m k x h w *
        F (tipsOf e (PlanarVec.setGap k x w), treeOfGen (labelGen e (PlanarVec.setGap k x w)))
        ∂vecMeasure rho psi m),
      lintegral_finsetSum Finset.univ (f := fun (k : Fin m) (d : ι → ℝ) =>
        (∏ a, tipWeight rho psi (d a)) * ∫⁻ H, Q e k d H) (fun k _ => hTW.mul (hKm e k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_vecMeasure_planarOf rho psi e (Ψ := fun w => edgeRootPin lam g m k x h w *
        F (tipsOf e (PlanarVec.setGap k x w), treeOfGen (labelGen e (PlanarVec.setGap k x w))))
      ((measurable_edgeRootPin sol.measurable_g lam m k x h).mul
        ((hΦ e).comp (PlanarVec.measurable_setGap m k x)))]
    refine lintegral_congr fun d => ?_
    congr 1
    refine lintegral_congr fun H => ?_
    have : tipsOf e (PlanarVec.setGap (k : ℕ) x (planarOf d e H)) = d := by
      funext a; simp [tipsOf, PlanarVec.setGap, planarOf]
    simp only [hQ]
    rw [this]
  -- for fixed sampling times, the labellings and the orders of the gaps
  have hpt : ∀ d : ι → ℝ, (∀ a, d a ≠ x) →
      ∑ e : Fin (m + 1) ≃ ι, ∑ k : Fin m, ∫⁻ H, Q e k d H
        = edgeTipFac g h d * (2 ^ m * ∑ r : RankedTrees ι,
            ∫⁻ z : Fin (Fintype.card ι - 2) → ℝ,
              edgeCoreInt lam g h F d r.1 (rootHeights x z)) := by
    intro d hdx
    have hties : ∀ᵐ y ∂(volume : Measure (Fin m → ℝ)), ∀ a k, d a ≠ y k := by
      rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro k
      rw [volume_pi]
      filter_upwards [Measure.ae_eval_ne (μ := fun _ : Fin m => (volume : Measure ℝ))
        k (d a)] with y hy
      exact fun h => hy h.symm
    set V : RankedTree ι → ℝ≥0∞ := fun r => ∫⁻ y in {y : Fin m → ℝ | StrictMono y},
      (Icc x (x + 1)).indicator 1 (topHeight y) *
        (edgeTipFac g h d * edgeCoreInt lam g h F d r (pinTop x y)) with hV
    have step : ∀ (e : Fin (m + 1) ≃ ι) (π : Fin m ≃ Fin m) (k : Fin m),
        ∫⁻ y in {y : Fin m → ℝ | StrictMono y}, Q e k d (y ∘ π)
          = if (π k : ℕ) = Fintype.card ι - 2 then V (OrientedRankedTree.rankedOfPair (e, π))
            else 0 := by
      intro e π k
      have hcongr : ∀ᵐ y ∂(volume : Measure (Fin m → ℝ)), y ∈ {y : Fin m → ℝ | StrictMono y} →
          Q e k d (y ∘ π) = if (π k : ℕ) = Fintype.card ι - 2 then
            (Icc x (x + 1)).indicator 1 (topHeight y) * (edgeTipFac g h d *
              edgeCoreInt lam g h F d (OrientedRankedTree.rankedOfPair (e, π)) (pinTop x y))
            else 0 := by
        filter_upwards [hties] with y hy hmono
        exact edgeRootPin_planarOf lam g h F (e, π) k.isLt d hmono hy hdx
      rw [setLIntegral_congr_fun_ae PointProcess.measurableSet_strictMono hcongr]
      split_ifs
      · rfl
      · simp
    have hk : ∀ (e : Fin (m + 1) ≃ ι) (π : Fin m ≃ Fin m),
        ∑ k : Fin m, (if (π k : ℕ) = Fintype.card ι - 2 then
          V (OrientedRankedTree.rankedOfPair (e, π)) else 0)
          = V (OrientedRankedTree.rankedOfPair (e, π)) := by
      intro e π
      rw [Finset.sum_eq_single (π.symm ⟨Fintype.card ι - 2, hn2⟩)]
      · simp
      · intro k _ hk
        refine ite_eq_right (fun h' => hk ?_)
        apply π.injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext h'
      · simp
    have hV' : ∀ r, V r = edgeTipFac g h d * ∫⁻ z : Fin (Fintype.card ι - 2) → ℝ,
        edgeCoreInt lam g h F d r (rootHeights x z) := by
      intro r
      have hcm := measurable_edgeCoreInt sol.measurable_g lam h hF d r
      set f : (Fin m → ℝ) → ℝ≥0∞ := fun y => (Icc x (x + 1)).indicator 1 (topHeight y) *
        (edgeTipFac g h d * edgeCoreInt lam g h F d r (pinTop x y)) with hf
      have hfm : Measurable f :=
        ((measurable_one.indicator measurableSet_Icc).comp measurable_topHeight).mul
          (measurable_const.mul (hcm.comp (measurable_pinTop x)))
      have h1 : V r = ∫⁻ y, f y := by
        rw [hV]
        simp only
        rw [← lintegral_indicator PointProcess.measurableSet_strictMono]
        refine lintegral_congr fun y => ?_
        by_cases hy : StrictMono y
        · rw [indicator_of_mem (show y ∈ {y : Fin m → ℝ | StrictMono y} from hy)]
        · rw [indicator_of_notMem (show y ∉ {y : Fin m → ℝ | StrictMono y} from hy), hf]
          simp only
          rw [mul_left_comm, edgeCoreInt_pinTop_eq_zero lam g x h F d r hy, mul_zero]
      rw [h1, lintegral_split_top (show m = (Fintype.card ι - 2) + 1 by omega) hfm]
      have h2 : ∀ (R : ℝ) (z : Fin (Fintype.card ι - 2) → ℝ),
          f (fun j => if hj : (j : ℕ) < Fintype.card ι - 2 then z ⟨j, hj⟩ else R)
            = (Icc x (x + 1)).indicator 1 R *
              (edgeTipFac g h d * edgeCoreInt lam g h F d r (rootHeights x z)) := by
        intro R z
        show f (rootHeights R z) = _
        rw [hf]
        simp only
        rw [topHeight_rootHeights hn, pinTop_rootHeights]
      simp_rw [h2]
      have hzm : Measurable fun z : Fin (Fintype.card ι - 2) → ℝ =>
          edgeTipFac g h d * edgeCoreInt lam g h F d r (rootHeights x z) :=
        measurable_const.mul (hcm.comp
          (measurable_rootHeights.comp (measurable_const.prodMk measurable_id)))
      rw [lintegral_congr fun R => lintegral_const_mul _ hzm,
        lintegral_mul_const _ (measurable_one.indicator measurableSet_Icc),
        lintegral_indicator_one measurableSet_Icc, Real.volume_Icc,
        lintegral_const_mul' _ _ (edgeTipFac_ne_top g h d)]
      simp
    calc ∑ e : Fin (m + 1) ≃ ι, ∑ k : Fin m, ∫⁻ H, Q e k d H
        = ∑ e : Fin (m + 1) ≃ ι, ∑ k : Fin m, ∑ π : Equiv.Perm (Fin m),
            ∫⁻ y in {y : Fin m → ℝ | StrictMono y}, Q e k d (y ∘ π) :=
          Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ =>
            lintegral_eq_sum_strictMono _
      _ = ∑ e : Fin (m + 1) ≃ ι, ∑ π : Fin m ≃ Fin m,
            V (OrientedRankedTree.rankedOfPair (e, π)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Finset.sum_congr rfl fun k _ => step e π k, hk]
      _ = ∑ p : (Fin (m + 1) ≃ ι) × (Fin m ≃ Fin m), V (OrientedRankedTree.rankedOfPair p) :=
          (Fintype.sum_prod_type' (fun e (π : Fin m ≃ Fin m) =>
            V (OrientedRankedTree.rankedOfPair (e, π)))).symm
      _ = _ := by
          rw [OrientedRankedTree.sum_rankedOfPair hcard V, nsmul_eq_mul]
          simp only [hV']
          rw [← Finset.mul_sum]
          push_cast
          ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun e _ => hL e,
    ← lintegral_finsetSum Finset.univ (f := fun (e : Fin (m + 1) ≃ ι) (d : ι → ℝ) =>
      ∑ k : Fin m, (∏ a, tipWeight rho psi (d a)) * ∫⁻ H, Q e k d H)
      (fun e _ => Finset.measurable_sum _ fun k _ => hTW.mul (hKm e k))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pi_bdsTipRef_ne hx] with d hdx
  simp only [← Finset.mul_sum]
  rw [hpt d hdx]

end Main

end PhyloLean
