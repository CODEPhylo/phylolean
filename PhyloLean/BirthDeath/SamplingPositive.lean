import PhyloLean.BirthDeath.SamplingKernel

/-!
# The birth-death-sampling model has positive mass

`bdsMeasure` has positive total mass for any sampling times `s` in `[0, T)`, as long as every tip
has a positive factor (`ρ > 0` for a tip at the present, `ψ > 0` for one before). So `bdsPrior`,
the law of the tree given its sampling times, is a probability measure.

The proof moves the tips. A tree with its tips at `0` and all its nodes above every `s i` stays a
tree, with the same ranked tree and the same node heights, when its tips are moved to the heights
`s i` (`setLeaves`). So the valid heights for the sampling times `s` contain the valid heights for
tips at `0` that lie above every `s i`, and these are almost all positive increasing vectors
(`volume_posIncr_diff_validHeights`). Those above `max s` and below `T` form an open set, of
positive volume, on which the density is positive.

| Object | Meaning |
|---|---|
| `OrientedTimeTree.setLeaves d o` | the tree `o` with every tip `i` moved to the height `d i` |

| Theorem | Statement |
|---|---|
| `mem_validHeights_of_zero` | heights valid for tips at `0` and above every `s i` are valid for the sampling times `s` |
| `bdsMeasure_univ_ne_zero` | **the total mass is positive** |
| `isProbabilityMeasure_bdsPrior'` | **so the law of the tree given its sampling times is a probability measure** |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace OrientedTimeTree

variable {ι : Type*} [DecidableEq ι]

/-- The tree with every tip `i` moved to the height `d i`. -/
def setLeaves (d : ι → ℝ) : OrientedTimeTree ι → OrientedTimeTree ι
  | leaf i _ => leaf i (d i)
  | node h l r => node h (setLeaves d l) (setLeaves d r)

variable (d : ι → ℝ)

@[simp] theorem tips_setLeaves (o : OrientedTimeTree ι) : (setLeaves d o).tips = o.tips := by
  induction o with
  | leaf i t => rfl
  | node h l r ihl ihr => simp [setLeaves, ihl, ihr]

@[simp] theorem nodeHeights_setLeaves (o : OrientedTimeTree ι) :
    (setLeaves d o).nodeHeights = o.nodeHeights := by
  induction o with
  | leaf i t => rfl
  | node h l r ihl ihr => simp [setLeaves, nodeHeights, ihl, ihr]

theorem distinctHeights_setLeaves (o : OrientedTimeTree ι) :
    (setLeaves d o).DistinctHeights ↔ o.DistinctHeights := by
  induction o with
  | leaf i t => exact Iff.rfl
  | node h l r ihl ihr => simp [setLeaves, DistinctHeights, ihl, ihr]

theorem rankWith_setLeaves (S : Finset ℝ) (o : OrientedTimeTree ι) :
    rankWith S (setLeaves d o) = rankWith S o := by
  induction o with
  | leaf i t => rfl
  | node h l r ihl ihr => simp [setLeaves, rankWith, ihl, ihr]

theorem toRanked_setLeaves (o : OrientedTimeTree ι) : (setLeaves d o).toRanked = o.toRanked := by
  simp [toRanked, rankWith_setLeaves]

theorem toGen_setLeaves_ne (o : OrientedTimeTree ι) {a b : ι} (hab : a ≠ b) :
    (setLeaves d o).toGen a b = o.toGen a b := by
  induction o with
  | leaf i t =>
    have : ¬ (a = i ∧ b = i) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
    simp [setLeaves, toGen, this]
  | node h l r ihl ihr => simp only [setLeaves, toGen, tips_setLeaves, ihl, ihr]

theorem toGen_setLeaves_self (o : OrientedTimeTree ι) {a : ι} (ha : a ∈ o.tips) :
    (setLeaves d o).toGen a a = d a := by
  induction o with
  | leaf i t =>
    rw [tips_leaf, Finset.mem_singleton] at ha
    subst ha
    simp [setLeaves, toGen]
  | node h l r ihl ihr =>
    simp only [setLeaves, toGen, tips_setLeaves, and_self]
    by_cases hl : a ∈ l.tips
    · rw [ite_eq_left_iff.2 (fun h => absurd hl h), ihl hl]
    · have hr : a ∈ r.tips := by
        rw [tips_node, Finset.mem_union] at ha; exact ha.resolve_left hl
      rw [ite_eq_right_iff.2 (fun h => absurd h hl), ite_eq_left_iff.2 (fun h => absurd hr h), ihr hr]

/-- Every node height of a well-formed tree is above the sampling time of one of its tips. -/
theorem exists_toGen_self_lt {o : OrientedTimeTree ι} (hw : o.WellFormed) {h : ℝ}
    (hh : h ∈ o.nodeHeights) : ∃ a ∈ o.tips, o.toGen a a < h := by
  induction o generalizing h with
  | leaf i t => simp [nodeHeights] at hh
  | node h' l r ihl ihr =>
    obtain ⟨hd, hlh, hrh, hwl, hwr⟩ := hw
    have hsel : ∀ a ∈ l.tips, (node h' l r).toGen a a = l.toGen a a := fun a ha => by
      simp [toGen, ha]
    simp only [nodeHeights, Finset.mem_insert, Finset.mem_union] at hh
    rcases hh with rfl | hh | hh
    · cases l with
      | leaf j t => exact ⟨j, by simp, by rw [hsel j (by simp)]; simpa [toGen] using hlh⟩
      | node h'' l' r' =>
        obtain ⟨a, ha, hlt⟩ := ihl hwl (show h'' ∈ (node h'' l' r').nodeHeights by
          simp [nodeHeights])
        exact ⟨a, Finset.mem_union_left _ ha, by rw [hsel a ha]; exact hlt.trans (by simpa using hlh)⟩
    · obtain ⟨a, ha, hlt⟩ := ihl hwl hh
      exact ⟨a, Finset.mem_union_left _ ha, by rw [hsel a ha]; exact hlt⟩
    · obtain ⟨a, ha, hlt⟩ := ihr hwr hh
      have hal : a ∉ l.tips := fun h => Finset.disjoint_left.1 hd h ha
      exact ⟨a, Finset.mem_union_right _ ha, by simpa [toGen, hal, ha] using hlt⟩

/-- Every node height of a well-formed tree is the entry of its matrix for two different tips. -/
theorem exists_toGen_eq {o : OrientedTimeTree ι} (hw : o.WellFormed) {h : ℝ}
    (hh : h ∈ o.nodeHeights) : ∃ a ∈ o.tips, ∃ b ∈ o.tips, a ≠ b ∧ o.toGen a b = h := by
  induction o with
  | leaf i t => simp [nodeHeights] at hh
  | node h' l r ihl ihr =>
    obtain ⟨hd, -, -, hwl, hwr⟩ := hw
    simp only [nodeHeights, Finset.mem_insert, Finset.mem_union] at hh
    rcases hh with rfl | hh | hh
    · obtain ⟨a, ha⟩ := tips_nonempty l
      obtain ⟨b, hb⟩ := tips_nonempty r
      have hbl : b ∉ l.tips := fun h => Finset.disjoint_left.1 hd h hb
      have har : a ∉ r.tips := fun h => Finset.disjoint_left.1 hd ha h
      refine ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_right _ hb,
        fun e => hbl (e ▸ ha), ?_⟩
      simp [toGen, ha, hb, hbl, har]
    · obtain ⟨a, ha, b, hb, hab, e⟩ := ihl hwl hh
      exact ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb, hab, by
        simp [toGen, ha, hb, e]⟩
    · obtain ⟨a, ha, b, hb, hab, e⟩ := ihr hwr hh
      have hal : a ∉ l.tips := fun h => Finset.disjoint_left.1 hd h ha
      exact ⟨a, Finset.mem_union_right _ ha, b, Finset.mem_union_right _ hb, hab, by
        simp [toGen, ha, hb, hal, e]⟩

/-- Moving the tips below every node keeps a tree well formed. -/
theorem wellFormed_setLeaves {o : OrientedTimeTree ι} (hw : o.WellFormed)
    (hd : ∀ i ∈ o.tips, ∀ h ∈ o.nodeHeights, d i < h) : (setLeaves d o).WellFormed := by
  induction o with
  | leaf i t => trivial
  | node h l r ihl ihr =>
    obtain ⟨hdis, hlh, hrh, hwl, hwr⟩ := hw
    have hhn : h ∈ (node h l r).nodeHeights := by simp [nodeHeights]
    have hsub : ∀ c : OrientedTimeTree ι, c.tips ⊆ (node h l r).tips →
        c.nodeHeights ⊆ (node h l r).nodeHeights → c.height < h →
        (setLeaves d c).height < h := by
      intro c hct _ hch
      cases c with
      | leaf j t => exact hd j (hct (by simp)) h hhn
      | node h'' _ _ => exact hch
    refine ⟨by simpa using hdis, hsub l Finset.subset_union_left (by
        intro x hx; simp [nodeHeights, hx]) hlh,
      hsub r Finset.subset_union_right (by intro x hx; simp [nodeHeights, hx]) hrh,
      ihl hwl fun i hi x hx => hd i (Finset.mem_union_left _ hi) x (by simp [nodeHeights, hx]),
      ihr hwr fun i hi x hx => hd i (Finset.mem_union_right _ hi) x (by simp [nodeHeights, hx])⟩

end OrientedTimeTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem genOf_ne {d d' : ι → ℝ} (r : RankedTree ι) (x : Fin (Fintype.card ι - 1) → ℝ) {a b : ι}
    (hab : a ≠ b) : genOf d r x a b = genOf d' r x a b := by
  simp [genOf, hab]

theorem clusterHeight_congr {G G' : Gen ι} (h : ∀ a b, a ≠ b → G a b = G' a b) (B : Finset ι) :
    clusterHeight G B = clusterHeight G' B := by
  unfold clusterHeight
  split_ifs with hB
  · exact Finset.sup'_congr hB rfl fun p hp => h _ _ (Finset.mem_offDiag.1 hp).2.2
  · rfl

/-- **Heights valid for tips at `0` and above every `s i` are valid for the sampling times
`s`.** -/
theorem mem_validHeights_of_zero {s : ι → ℝ} {r : RankedTree ι}
    {x : Fin (Fintype.card ι - 1) → ℝ} (hx : x ∈ validHeights (fun _ => 0) r)
    (hs : ∀ i j, s i < x j) : x ∈ validHeights s r := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨u, hd, hu, huG, hur⟩ := rankedOfGen_eq_some_iff.1 h1
  set o := TimeTree.rep u
  have ho : o.WellFormed := TimeTree.rep_wellFormed u
  have hot : o.tips = Finset.univ := (TimeTree.tips_rep u).trans hu
  have hoG : o.toGen = genOf (fun _ => 0) r x := by
    rw [← huG]; conv_rhs => rw [← TimeTree.mk_rep u]
    rfl
  have hod : o.DistinctHeights := by
    have := hd; rw [← TimeTree.mk_rep u] at this; exact this
  -- every node is above every `s i`
  have hnode : ∀ i ∈ o.tips, ∀ h ∈ o.nodeHeights, s i < h := by
    intro i _ h hh
    obtain ⟨a, -, b, -, hab, e⟩ := OrientedTimeTree.exists_toGen_eq ho hh
    obtain ⟨c, -, hc⟩ := OrientedTimeTree.exists_toGen_self_lt ho hh
    rw [hoG] at e hc
    simp only [genOf, ite_true] at hc
    simp only [genOf, hab, ite_false] at e
    split_ifs at e with hk
    · rw [← e]; exact hs i _
    · rw [← e] at hc; exact absurd hc (lt_irrefl 0)
  set o' := OrientedTimeTree.setLeaves s o
  have ho' : o'.WellFormed := OrientedTimeTree.wellFormed_setLeaves s ho hnode
  set u' := TimeTree.mk o' ho'
  have hu' : u'.tips = Finset.univ := by simp [u', o', hot]
  have hG' : u'.toGen = genOf s r x := by
    funext a b
    show o'.toGen a b = _
    by_cases hab : a = b
    · subst hab
      rw [OrientedTimeTree.toGen_setLeaves_self s o (by rw [hot]; exact Finset.mem_univ a)]
      simp [genOf]
    · rw [OrientedTimeTree.toGen_setLeaves_ne s o hab, hoG, genOf_ne r x hab]
  have hd' : u'.DistinctHeights := (OrientedTimeTree.distinctHeights_setLeaves s o).2 hod
  have hr' : u'.toRanked hd' = r := by
    rw [← hur]
    have key : ∀ (t' : TimeTree ι) (h' : t'.DistinctHeights), t' = u →
        t'.toRanked h' = u.toRanked hd := by rintro t' h' rfl; rfl
    rw [← key (TimeTree.mk o ho) hod (TimeTree.mk_rep u), TimeTree.toRanked_mk]
    refine (TimeTree.toRanked_mk o' ho' hd').trans ?_
    congr 1
    exact OrientedTimeTree.toRanked_setLeaves s o
  have hrk : rankedOfGen (genOf s r x) = some r := by
    have := rankedOfGen_eq u' hu' hG' hd'
    rwa [hr'] at this
  refine ⟨hrk, ?_⟩
  conv_rhs => rw [← h2]
  funext j
  unfold rankHeights
  rw [rankedClustersOfGen_of_rankedOfGen hrk, rankedClustersOfGen_of_rankedOfGen h1]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [clusterHeight_congr (G := genOf s r x) (G' := genOf (fun _ => 0) r x)
    (fun a b hab => genOf_ne r x hab) B]

variable {lam mu psi rho T : ℝ}

/-- **The total mass of the birth-death-sampling model is positive**, for sampling times in
`[0, T)` that all have a positive factor. -/
theorem bdsMeasure_univ_ne_zero (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hsT : ∀ i, s i < T)
    (htip : ∀ i, 0 < bdsTip lam mu psi rho (s i)) :
    bdsMeasure lam mu psi rho T s Set.univ ≠ 0 := by
  classical
  set k := Fintype.card ι - 1
  obtain ⟨r0⟩ := (nonempty_rankedTrees : Nonempty (RankedTrees ι))
  set c := Finset.univ.sup' Finset.univ_nonempty s
  have hcs : ∀ i, s i ≤ c := fun i => Finset.le_sup' s (Finset.mem_univ i)
  have hc0 : 0 ≤ c := (hs0 (Classical.arbitrary ι)).trans (hcs _)
  have hcT : c < T := (Finset.sup'_lt_iff _).2 fun i _ => hsT i
  -- an open set of increasing heights above every tip and below `T`
  set U := {x : Fin k → ℝ | (∀ i j, i < j → x i < x j) ∧ ∀ j, c < x j ∧ x j < T}
  have hUo : IsOpen U := by
    have e : U = (⋂ i, ⋂ j, {x : Fin k → ℝ | i < j → x i < x j}) ∩
        ⋂ j, ({x : Fin k → ℝ | c < x j} ∩ {x | x j < T}) := by
      ext x; simp [U, Set.mem_iInter]
    rw [e]
    refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_).inter
      (isOpen_iInter_of_finite fun j =>
        (isOpen_lt continuous_const (continuous_apply j)).inter
          (isOpen_lt (continuous_apply j) continuous_const))
    by_cases h : i < j
    · simpa [h] using isOpen_lt (continuous_apply i) (continuous_apply j)
    · simp [h]
  have hUne : U.Nonempty := by
    refine ⟨fun j => c + ((j : ℝ) + 1) * ((T - c) / (k + 1)), ?_, fun j => ⟨?_, ?_⟩⟩
    · intro i j hij
      have : (i : ℝ) < j := by exact_mod_cast hij
      have : 0 < (T - c) / (k + 1) := div_pos (by linarith) (by positivity)
      simp only; nlinarith
    · have : 0 < (T - c) / (k + 1) := div_pos (by linarith) (by positivity)
      simp only; nlinarith
    · have hj : (j : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
      have hk : (0 : ℝ) < k + 1 := by positivity
      have : ((j : ℝ) + 1) * ((T - c) / (k + 1)) < T - c := by
        rw [mul_div_assoc', div_lt_iff₀ hk]; nlinarith
      simp only; linarith
  have hUpos : 0 < volume U := hUo.measure_pos volume hUne
  have hUP : U ⊆ posIncr k := fun x hx =>
    ⟨fun i j hij => hx.1 i j hij, fun j => hc0.trans_lt (hx.2 j).1⟩
  -- almost all of it is valid for tips at `0`, hence for the sampling times `s`
  set W := U ∩ validHeights (fun _ : ι => (0 : ℝ)) r0.1
  have hWm : MeasurableSet W := hUo.measurableSet.inter (measurableSet_validHeights _ _)
  have hWpos : 0 < volume W := by
    have h1 : volume (U \ W) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (volume_posIncr_diff_validHeights r0)
      exact ⟨hUP hx.1, fun hv => hx.2 ⟨hx.1, hv⟩⟩
    have h2 := measure_le_inter_add_sdiff volume U W
    rw [Set.inter_eq_right.2 Set.inter_subset_left, h1, add_zero] at h2
    exact hUpos.trans_le h2
  have hWs : W ⊆ validHeights s r0.1 := fun x hx =>
    mem_validHeights_of_zero hx.2 fun i j => (hcs i).trans_lt (hx.1.2 j).1
  -- the density is positive there
  set h := fun x : Fin k → ℝ => (∏ i, ENNReal.ofReal (bdsTip lam mu psi rho (s i))) *
    bdsHeights lam mu psi rho T k x
  have hh : Measurable h := measurable_const.mul (measurable_bdsHeights _)
  have hhpos : ∀ x ∈ W, h x ≠ 0 := by
    intro x hx
    have hxP : x ∈ {x : Fin k → ℝ | ∀ j, x j < T} ∩ posIncr k :=
      ⟨fun j => (hx.1.2 j).2, hUP hx.1⟩
    simp only [h, bdsHeights, indicator_of_mem hxP]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ =>
      (ENNReal.ofReal_pos.2 (htip i)).ne') (mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun j _ => ?_))
    · exact (ENNReal.ofReal_pos.2 (bdsG_pos hc1 hc2 (hc0.trans hcT.le))).ne'
    · exact (ENNReal.ofReal_pos.2 (mul_pos hl (bdsG_pos hc1 hc2 (hxP.2.2 j).le))).ne'
  have hint : ∫⁻ x in W, h x ≠ 0 := by
    intro h0
    have := (setLIntegral_eq_zero_iff hWm hh).1 h0
    have hnull : volume W = 0 := by
      rw [ae_iff] at this
      refine measure_mono_null (fun x hx => ?_) this
      simp only [Set.mem_ofPred_eq, not_imp]
      exact ⟨hx, hhpos x hx⟩
    exact hWpos.ne' hnull
  unfold bdsMeasure bdsDens
  rw [withDensity_rankTreeDens_apply (g := fun _ x => h x) (fun _ => hh) s MeasurableSet.univ]
  refine fun hz => hint (le_antisymm ?_ bot_le)
  rw [← hz]
  calc ∫⁻ x in W, h x ≤ ∫⁻ x in validHeights s r0.1 ∩ treeOfHeights s r0.1 ⁻¹' Set.univ, h x :=
        lintegral_mono_set (by rw [Set.preimage_univ, Set.inter_univ]; exact hWs)
    _ ≤ _ := Finset.single_le_sum (f := fun r : RankedTrees ι =>
        ∫⁻ x in validHeights s r.1 ∩ treeOfHeights s r.1 ⁻¹' Set.univ, h x)
        (fun _ _ => bot_le) (Finset.mem_univ r0)

/-- **The law of the tree given its sampling times is a probability measure.** -/
theorem isProbabilityMeasure_bdsPrior' (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hsT : ∀ i, s i < T)
    (htip : ∀ i, 0 < bdsTip lam mu psi rho (s i)) :
    IsProbabilityMeasure (bdsPrior lam mu psi rho T s) :=
  isProbabilityMeasure_bdsPrior hl hc1 hc2 s (bdsMeasure_univ_ne_zero hl hc1 hc2 hs0 hsT htip)

/-- A tip has a positive factor when it is at the present and `ρ > 0`, or before and `ψ > 0`. -/
theorem bdsTip_pos (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {y : ℝ}
    (hy : 0 ≤ y) (hr : y = 0 → 0 < rho) (hp : 0 < y → 0 < psi) : 0 < bdsTip lam mu psi rho y := by
  unfold bdsTip
  split_ifs with h
  · linarith [hr h]
  · exact div_pos (hp (lt_of_le_of_ne hy (Ne.symm h))) (bdsG_pos hc1 hc2 hy)

end PhyloLean
