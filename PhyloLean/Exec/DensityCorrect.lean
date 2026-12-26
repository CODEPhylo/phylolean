import PhyloLean.Exec.TreeCorrect
import PhyloLean.Exec.Density
import PhyloLean.BirthDeath.YuleTaxa
import PhyloLean.BirthDeath.RootAge
import PhyloLean.Substitution.Models
import PhyloLean.Substitution.TN93
import PhyloLean.Spec.Bindings
import PhyloLean.BirthDeath.Forward.Orient

/-!
# The programs of `Exec/Density.lean` compute the library's densities

Over `ℝ`, on a well-formed tree on all the tips with distinct node heights, each program of
`Exec/Density.lean` is the logarithm of a density of the library. The same code runs over `Float` in
`lake exe phylospec-ref`; rounding is not covered.

**The bridge** (`sortedHeights_eq_ofFn`): the node heights of the tree in increasing order are the
heights in order of rank, `rankHeights`, through which the library's densities on tree space read a
tree (`rankTreeDens_toTime`).

| Theorem | Statement |
|---|---|
| `sortedHeights_eq_ofFn` | the sorted node heights are the heights in order of rank |
| `yuleTaxaDens_eq` | `yuleTaxaDens b` is `exp (logYule b t)` (`Yule(birthRate, taxa)`) |
| `treeDens_eq` | `treeDens θ 0 0` is `exp (logCoalescent θ t)` (`Coalescent(populationSize, taxa)`) |
| `rootDens_bdDepth_eq` | the density of the heights below the root in `bdRootPrior b d ρ R`, `R` the root height, is `exp (logBDRoot b d ρ t)` (`BirthDeath(…, rootAge)`) |
| `partialLik_eq`, `likelihood_eq` | pruning with `P = transition Q` is the library's pruning and likelihood |
| `likelihood_f81_eq` | with the F81 rate matrix and `P = f81P`, the likelihood at a site |
| `likelihood_hky_eq` | with the HKY rate matrix scaled to mean rate `1` and `P = hkyP`, the likelihood at a site |
-/

open Finset MeasureTheory
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

noncomputable instance : ExpLog ℝ where
  exp := Real.exp
  log := Real.log
  ofNat := Nat.cast
  ble a b := decide (a ≤ b)
  beq a b := decide (a = b)

namespace HTree

variable {ι : Type} [DecidableEq ι]

/-! ### Node heights -/

theorem leafCount_pos (t : HTree ℝ ι) : 0 < leafCount t := by
  induction t with
  | leaf => simp [leafCount]
  | node h l r ihl ihr => simp only [leafCount]; omega

theorem toFinset_nodeHeights (t : HTree ℝ ι) :
    (nodeHeights t).toFinset = (toOriented t).nodeHeights := by
  induction t with
  | leaf => rfl
  | node h l r ihl ihr =>
    simp [nodeHeights, toOriented, OrientedTimeTree.nodeHeights, ihl, ihr]

theorem length_nodeHeights (t : HTree ℝ ι) : (nodeHeights t).length = leafCount t - 1 := by
  induction t with
  | leaf => rfl
  | node h l r ihl ihr =>
    have := leafCount_pos l
    have := leafCount_pos r
    simp only [nodeHeights, List.length_cons, List.length_append, ihl, ihr, leafCount]
    omega

theorem nodup_nodeHeights {t : HTree ℝ ι} (hd : (toOriented t).DistinctHeights) :
    (nodeHeights t).Nodup := by
  have hc := (OrientedTimeTree.distinctHeights_iff_card _).1 hd
  rw [leafCount_toOriented, ← toFinset_nodeHeights, ← length_nodeHeights] at hc
  exact Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 hc)

/-! ### Sorting -/

theorem sortedHeights_perm (t : HTree ℝ ι) : (sortedHeights t).Perm (nodeHeights t) :=
  List.mergeSort_perm _ _

theorem sortedHeights_le (t : HTree ℝ ι) : (sortedHeights t).Pairwise (· ≤ ·) := by
  have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
    (fun a b => by simpa using le_total a b) (nodeHeights t)
  simp only [decide_eq_true_eq] at this
  exact this

theorem sortedHeights_lt {t : HTree ℝ ι} (hd : (toOriented t).DistinctHeights) :
    (sortedHeights t).Pairwise (· < ·) := by
  have hn : (sortedHeights t).Nodup := (sortedHeights_perm t).nodup_iff.2 (nodup_nodeHeights hd)
  exact ((sortedHeights_le t).and hn).imp fun h => lt_of_le_of_ne h.1 h.2

theorem toFinset_sortedHeights (t : HTree ℝ ι) :
    (sortedHeights t).toFinset = (toOriented t).nodeHeights := by
  rw [List.toFinset_eq_of_perm _ _ (sortedHeights_perm t), toFinset_nodeHeights]

/-- The tree as a time-tree of the library. -/
noncomputable def toTime (t : HTree ℝ ι) (hw : WF t) : TimeTree ι := TimeTree.mk (toOriented t) hw

/-! ### The bridge: sorted heights are the heights in order of rank -/

section Rank

variable [Fintype ι]

theorem card_nodeHeights {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) :
    (toOriented t).nodeHeights.card = Fintype.card ι - 1 := by
  rw [(OrientedTimeTree.distinctHeights_iff_card _).1 hd, ← OrientedTimeTree.card_tips hw]
  rw [show (toOriented t).tips = tipSet t from rfl, ht, Finset.card_univ]

/-- The node of height `h` has rank `rankIn S h`, and the heights in order of rank have `h` there. -/
theorem rankHeights_rankIn {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) {h : ℝ} (hh : h ∈ (toOriented t).nodeHeights) :
    ∃ hj : rankIn (toOriented t).nodeHeights h < Fintype.card ι - 1,
      rankHeights (gen t) (Fintype.card ι - 1) ⟨_, hj⟩ = h := by
  set o := toOriented t
  have hj : rankIn o.nodeHeights h < Fintype.card ι - 1 :=
    card_nodeHeights hw ht hd ▸ rankIn_lt_card hh
  refine ⟨hj, ?_⟩
  rw [OrientedTimeTree.nodeHeights_eq_image] at hh
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hh
  have hR := OrientedTimeTree.rankedClustersOfGen_toGen hw ht hd
  have hmem : (p.1, rankIn o.nodeHeights p.2) ∈ rankedClustersOfGen (OrientedTimeTree.toGen o) := by
    rw [hR]; exact Finset.mem_image_of_mem _ hp
  have hdist : DistinctClusterHeights (OrientedTimeTree.toGen o) :=
    (TimeTree.distinctClusterHeights_toGen_iff (TimeTree.mk o hw) ht).2 hd
  rw [show gen t = OrientedTimeTree.toGen o from rfl, rankHeights_apply_of_mem hdist hj hmem]
  exact OrientedTimeTree.clusterHeight_toGen hw hp

/-- **The node heights in increasing order are the heights in order of rank.** -/
theorem sortedHeights_eq_ofFn {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) :
    sortedHeights t = List.ofFn (rankHeights (gen t) (Fintype.card ι - 1)) := by
  set S := (toOriented t).nodeHeights
  set x := rankHeights (gen t) (Fintype.card ι - 1)
  have hx : ∀ j : Fin (Fintype.card ι - 1), ∃ h ∈ S, rankIn S h = j ∧ x j = h := by
    intro j
    have hjr : (j : ℕ) ∈ S.image (rankIn S) := by
      rw [image_rankIn, Finset.mem_range, card_nodeHeights hw ht hd]; exact j.2
    obtain ⟨h, hh, hr⟩ := Finset.mem_image.1 hjr
    obtain ⟨hj, e⟩ := rankHeights_rankIn hw ht hd hh
    refine ⟨h, hh, hr, ?_⟩
    rw [← e]; congr 1; exact Fin.ext hr.symm
  have hmono : StrictMono x := by
    intro j j' hjj
    obtain ⟨h, hh, hr, e⟩ := hx j
    obtain ⟨h', hh', hr', e'⟩ := hx j'
    rw [e, e']
    by_contra hle
    have := rankIn_mono S (not_lt.1 hle)
    omega
  have hof : (List.ofFn x).Pairwise (· < ·) := List.pairwise_ofFn.2 fun i j hij => hmono hij
  have hfin : (List.ofFn x).toFinset = S := by
    ext h
    simp only [List.mem_toFinset, List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨h, hh, -, e⟩ := hx j
      exact e ▸ hh
    · intro hh
      obtain ⟨hj, e⟩ := rankHeights_rankIn hw ht hd hh
      exact ⟨_, e⟩
  have hperm : (sortedHeights t).Perm (List.ofFn x) :=
    List.perm_of_nodup_nodup_toFinset_eq ((sortedHeights_lt hd).imp ne_of_lt)
      (hof.imp ne_of_lt) (by rw [toFinset_sortedHeights, hfin])
  exact List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (sortedHeights_le t)
    (hof.imp le_of_lt) hperm

theorem distinct_toTime {t : HTree ℝ ι} (hw : WF t) (hd : (toOriented t).DistinctHeights) :
    (toTime t hw).DistinctHeights := hd

/-- **A density on tree space that reads the ranked tree and the heights in order of rank**, at the
tree `t`. -/
theorem rankTreeDens_toTime (g : RankedTree ι → (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞)
    {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) :
    rankTreeDens g (toTime t hw)
      = g ((toTime t hw).toRanked (distinct_toTime hw hd)) (rankHeights (gen t) (Fintype.card ι - 1)) := by
  classical
  set T := toTime t hw
  have hT : T.tips = Finset.univ := ht
  have hr : (T.toRanked (distinct_toTime hw hd)).tips = Finset.univ := by
    rw [TimeTree.tips_toRanked]; exact hT
  have he := rankedOfGen_eq T hT rfl (distinct_toTime hw hd)
  unfold rankTreeDens
  rw [Finset.sum_eq_single ⟨_, hr⟩]
  · rw [if_pos he]; rfl
  · intro r _ hne
    rw [if_neg]
    rw [he]
    intro h
    exact hne (Subtype.ext (Option.some_inj.1 h).symm)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem leafCount_eq_card {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ) :
    leafCount t = Fintype.card ι := by
  rw [← leafCount_toOriented, ← OrientedTimeTree.card_tips hw]
  rw [show (toOriented t).tips = tipSet t from rfl, ht, Finset.card_univ]

theorem strictMono_rankHeights {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) :
    StrictMono (rankHeights (gen t) (Fintype.card ι - 1)) := by
  have h := sortedHeights_lt hd
  rw [sortedHeights_eq_ofFn hw ht hd] at h
  exact fun i j hij => List.pairwise_ofFn.1 h hij

theorem rankHeights_mem {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (j : Fin (Fintype.card ι - 1)) :
    rankHeights (gen t) (Fintype.card ι - 1) j ∈ nodeHeights t := by
  rw [← (sortedHeights_perm t).mem_iff, sortedHeights_eq_ofFn hw ht hd]
  exact List.mem_ofFn.2 ⟨j, rfl⟩

end Rank

/-! ### Arithmetic -/

theorem sumL_eq (xs : List ℝ) : sumL xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sumL, List.foldr] at *; exact ih

theorem logFact_eq (k : ℕ) : (logFact k : ℝ) = Real.log (k ! : ℝ) := by
  induction k with
  | zero => simp [logFact, sumL]
  | succ k ih =>
    unfold logFact at *
    rw [sumL_eq] at *
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    show _ + Real.log ((k + 1 : ℕ) : ℝ) = _
    ring

theorem sumL_map_ofFn {k : ℕ} (x : Fin k → ℝ) (f : ℝ → ℝ) :
    sumL ((List.ofFn x).map f) = ∑ j, f (x j) := by
  rw [sumL_eq, List.map_ofFn, List.sum_ofFn]; rfl

theorem getLastD_ofFn {k : ℕ} (x : Fin k → ℝ) (hk : 0 < k) :
    (List.ofFn x).getLastD 0 = x ⟨k - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [List.ofFn_succ', List.concat_eq_append, List.getLastD_eq_getLast?, List.getLast?_append]
  simp [Fin.last]

/-- `n!/R = 2^{n-1}/(n-1)!`, with `R` the number of ranked trees on `n` tips. -/
theorem fact_div_card_rankedTrees [Fintype ι] (hn : 1 ≤ Fintype.card ι) :
    ((Fintype.card ι)! : ℝ≥0∞) / Fintype.card (RankedTrees ι)
      = ENNReal.ofReal (2 ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1)! : ℝ)) := by
  have hc : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
  have hmul := OrientedRankedTree.card_rankedTrees_mul (ι := ι) hc
  have hR : (0 : ℝ) < Fintype.card (RankedTrees ι) := by
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
    exact_mod_cast Fintype.card_pos
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card (RankedTrees ι)),
    ← ENNReal.ofReal_div_of_pos hR]
  congr 1
  have hm : ((2 ^ (Fintype.card ι - 1) * Fintype.card (RankedTrees ι) : ℕ) : ℝ)
      = (((Fintype.card ι - 1 + 1)! * (Fintype.card ι - 1)! : ℕ) : ℝ) := by rw [hmul]
  push_cast at hm
  rw [← hc] at hm
  rw [div_eq_div_iff hR.ne' (by positivity)]
  linarith

/-! ### Yule -/

section Yule

variable [Fintype ι]

/-- **`logYule` is the log-density of PhyloSpec's `Yule(birthRate, taxa)`**: on a well-formed tree
on all the tips with distinct positive node heights, `yuleTaxaDens b` is `exp (logYule b t)`. -/
theorem yuleTaxaDens_eq (hn : 2 ≤ Fintype.card ι) {b : ℝ} (hb : 0 < b) {t : HTree ℝ ι}
    (hw : WF t) (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hpos : ∀ h ∈ nodeHeights t, 0 < h) :
    yuleTaxaDens b (toTime t hw) = ENNReal.ofReal (Real.exp (logYule b t)) := by
  set x := rankHeights (gen t) (Fintype.card ι - 1) with hxdef
  have hL := sortedHeights_eq_ofFn hw ht hd
  have hx : x ∈ posIncr (Fintype.card ι - 1) :=
    ⟨strictMono_rankHeights hw ht hd, fun j => hpos _ (rankHeights_mem hw ht hd j)⟩
  rw [yuleTaxaDens, rankTreeDens_toTime _ hw ht hd]
  simp only [yuleTaxaG]
  rw [← hxdef, Set.indicator_of_mem hx, yuleConst, fact_div_card_rankedTrees (by omega)]
  have htop : topHeight x = x ⟨Fintype.card ι - 2, by omega⟩ := by
    unfold topHeight; rw [dif_pos (by omega)]
  unfold logYule
  simp only
  rw [hL, ← hxdef, leafCount_eq_card hw ht, getLastD_ofFn x (by omega), sumL_map_ofFn, logFact_eq,
    htop]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => (mul_pos hb (Real.exp_pos _)).le),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 : Fintype.card ι - 1 - 1 = Fintype.card ι - 2 := by omega
  simp only [e1]
  rw [Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_sum]
  have h2 : Real.exp ((ExpLog.ofNat (Fintype.card ι - 1) : ℝ) * Real.log (ExpLog.ofNat 2))
      = 2 ^ (Fintype.card ι - 1) := by
    show Real.exp (((Fintype.card ι - 1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ)) = _
    rw [← Real.log_pow, Real.exp_log (by positivity)]; norm_num
  have hf : Real.exp (Real.log ((Fintype.card ι - 1)! : ℝ)) = ((Fintype.card ι - 1)! : ℝ) :=
    Real.exp_log (by positivity)
  have hj : ∀ j, Real.exp (Real.log b - b * x j) = b * Real.exp (-(b * x j)) := fun j => by
    rw [Real.exp_sub, Real.exp_log hb, Real.exp_neg]; ring
  simp only [ExpLog.log] at h2 ⊢
  rw [h2, hf, Finset.prod_congr rfl fun j _ => hj j, Real.exp_neg]
  field_simp

end Yule

/-! ### The coalescent -/

theorem contDens_eq {θ : ℝ} (hθ : 0 < θ) : ∀ (L : List ℝ) (τ : ℝ) (k : ℕ) (x : Fin k → ℝ)
    (hk : k = L.length) (_hx : ∀ j : Fin k, x j = L[j.1]'(hk ▸ j.2)), L.Pairwise (· < ·) →
    (∀ a ∈ L, τ < a) → contDens θ k τ x = ENNReal.ofReal (Real.exp (contLog θ τ L))
  | [], τ, k, x, hk, _, _, _ => by
    subst hk; simp [contDens, contLog]
  | a :: L, τ, k, x, hk, hx, hL, hτ => by
    subst hk
    have hx0 : x 0 = a := hx 0
    have hτa : τ < a := hτ a List.mem_cons_self
    obtain ⟨ha, hL'⟩ := List.pairwise_cons.1 hL
    have ih := contDens_eq hθ L a L.length (fun i => x i.succ) rfl (fun j => hx j.succ) hL' ha
    show (if τ < x 0 then _ else 0) * contDens θ L.length (x 0) (fun i => x i.succ) = _
    rw [hx0, if_pos hτa, ih, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [contLog, Real.exp_add]
    have hc : (((L.length + 1 + 1).choose 2 : ℕ) : ℝ)
        = (ExpLog.ofNat ((L.length + 2) * (L.length + 1) / 2) : ℝ) := by
      show _ = (((L.length + 2) * (L.length + 1) / 2 : ℕ) : ℝ)
      rw [Nat.choose_two_right]; rfl
    rw [hc]
    simp only [ExpLog.log]
    rw [Real.exp_neg, Real.exp_log hθ]

section Coalescent

variable [Fintype ι] [Nonempty ι]

/-- **`logCoalescent` is the log-density of PhyloSpec's `Coalescent(populationSize = θ, taxa)`**
with the tips at the present: on a well-formed tree on all the tips with distinct positive node
heights, `treeDens θ 0 0` is `exp (logCoalescent θ t)`. -/
theorem treeDens_eq {θ : ℝ} (hθ : 0 < θ) {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hpos : ∀ h ∈ nodeHeights t, 0 < h) :
    treeDens θ (fun _ => 0) 0 (toTime t hw) = ENNReal.ofReal (Real.exp (logCoalescent θ t)) := by
  have hL := sortedHeights_eq_ofFn hw ht hd
  have hr : ((toTime t hw).toRanked (distinct_toTime hw hd)).tips = Finset.univ := by
    rw [TimeTree.tips_toRanked]; exact ht
  rw [treeDens_eq_rankTreeDens, rankTreeDens_toTime _ hw ht hd, rankDens_zero_eq_contDens θ _ hr]
  unfold logCoalescent
  refine contDens_eq hθ _ 0 _ _ (by rw [hL, List.length_ofFn]) (fun j => by simp [hL])
    (sortedHeights_lt hd) fun a ha => hpos a ((sortedHeights_perm t).mem_iff.1 ha)

end Coalescent

/-! ### Birth-death conditioned on the root age -/

theorem bdFx_eq (b d ρ u : ℝ) : (bdFx b d ρ u : ℝ) = bdF b d ρ u := by
  unfold bdFx
  by_cases h : b = d
  · subst h
    simp [ExpLog.beq, bdF]
  · have : ExpLog.beq b d = false := by simp [ExpLog.beq, h]
    rw [this, bdF_eq h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl

theorem dropLast_ofFn {k : ℕ} (x : Fin k → ℝ) :
    (List.ofFn x).dropLast = List.ofFn fun j : Fin (k - 1) => x ⟨j, by omega⟩ := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_dropLast]

section BDRoot

variable [Fintype ι]

/-- `(n - 2)!/R = (n - 2)! 2^{n-1} / (n! (n - 1)!)`, with `R` the number of ranked trees. -/
theorem rootConst_eq (hn : 1 ≤ Fintype.card ι) :
    rootConst ι = ENNReal.ofReal (((Fintype.card ι - 2)! : ℝ) * 2 ^ (Fintype.card ι - 1)
      / ((Fintype.card ι)! * (Fintype.card ι - 1)!)) := by
  have hc : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
  have hmul := OrientedRankedTree.card_rankedTrees_mul (ι := ι) hc
  have hR : (0 : ℝ) < Fintype.card (RankedTrees ι) := by
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
    exact_mod_cast Fintype.card_pos
  unfold rootConst
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card (RankedTrees ι)),
    ← ENNReal.ofReal_div_of_pos hR]
  congr 1
  have hm : ((2 ^ (Fintype.card ι - 1) * Fintype.card (RankedTrees ι) : ℕ) : ℝ)
      = (((Fintype.card ι - 1 + 1)! * (Fintype.card ι - 1)! : ℕ) : ℝ) := by rw [hmul]
  push_cast at hm
  rw [← hc] at hm
  rw [div_eq_div_iff hR.ne' (by positivity)]
  rw [mul_assoc, hm]

/-- **`logBDRoot` is the log-density of the heights below the root under PhyloSpec's
`BirthDeath(birthRate, deathRate, samplingProbability, rootAge)`**, the root age the root height:
on a well-formed tree on all the tips with distinct positive node heights, the density `rootDens` of
`bdRootPrior b d ρ R` (`R` the root height) at the heights below the root is
`exp (logBDRoot b d ρ t)`. -/
theorem rootDens_bdDepth_eq (hn : 2 ≤ Fintype.card ι) {b d ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hpos : ∀ h ∈ nodeHeights t, 0 < h) :
    rootDens (ι := ι) (bdDepth b d ρ (height t)) (lowerHeights (rankHeights (gen t) (Fintype.card ι - 1)))
      = ENNReal.ofReal (Real.exp (logBDRoot b d ρ t)) := by
  set x := rankHeights (gen t) (Fintype.card ι - 1) with hxdef
  set R := height t
  have hL := sortedHeights_eq_ofFn hw ht hd
  have hmono := strictMono_rankHeights hw ht hd
  have hxpos : ∀ j, 0 < x j := fun j => hpos _ (rankHeights_mem hw ht hd j)
  have hxR : ∀ j, x j ≤ R := by
    intro j
    have hm := rankHeights_mem hw ht hd j
    rw [← List.mem_toFinset, toFinset_nodeHeights] at hm
    change rankHeights _ _ j ≤ height t
    rw [← height_toOriented]
    exact OrientedTimeTree.nodeHeights_le_height hw hm
  set top : Fin (Fintype.card ι - 1) := ⟨Fintype.card ι - 2, by omega⟩
  have hyR : ∀ j : Fin (Fintype.card ι - 2), lowerHeights x j < R := fun j =>
    (hmono (show (⟨j, by omega⟩ : Fin (Fintype.card ι - 1)) < top from
      Fin.mk_lt_mk.2 j.2)).trans_le (hxR top)
  have hR0 : 0 < R := (hxpos top).trans_le (hxR top)
  have hρb : 0 < ρ * b := mul_pos hρ hb
  have hy : lowerHeights x ∈ posIncr (Fintype.card ι - 2) :=
    ⟨fun i j hij => hmono (Fin.mk_lt_mk.2 hij), fun j => hxpos _⟩
  have hFR : 1 < bdF b d ρ R := one_lt_bdF hρb hR0
  have hF : ∀ u, 0 ≤ u → 0 < bdF b d ρ u := fun u hu => one_pos.trans_le (one_le_bdF hρb hu)
  unfold rootDens
  rw [Set.indicator_of_mem hy, rootConst_eq (by omega)]
  have hdep : ∀ j, bdDepth b d ρ R (lowerHeights x j)
      = ENNReal.ofReal (bdF' b d ρ (lowerHeights x j) / bdF b d ρ (lowerHeights x j) ^ 2
          / (1 - 1 / bdF b d ρ R)) := fun j => by
    unfold bdDepth
    exact Set.indicator_of_mem (show lowerHeights x j ∈ Set.Ioo 0 R from ⟨hxpos _, hyR j⟩) _
  simp_rw [hdep]
  have hden : 0 < 1 - 1 / bdF b d ρ R := by
    rw [sub_pos, div_lt_one (one_pos.trans hFR)]; exact hFR
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => div_nonneg (div_nonneg
      (by unfold bdF'; positivity) (sq_nonneg _)) hden.le),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold logBDRoot
  simp only
  rw [hL, ← hxdef, dropLast_ofFn, leafCount_eq_card hw ht, sumL_map_ofFn, logFact_eq, logFact_eq,
    logFact_eq]
  simp only [bdFx_eq]
  rw [Real.exp_add, Real.exp_sum]
  have hj : ∀ j : Fin (Fintype.card ι - 1 - 1),
      Real.exp (ExpLog.log (ρ * b * ExpLog.exp ((b - d) * x ⟨j, by omega⟩))
        - (ExpLog.log (bdF b d ρ (x ⟨j, by omega⟩)) + ExpLog.log (bdF b d ρ (x ⟨j, by omega⟩)))
        - ExpLog.log (1 - 1 / bdF b d ρ R))
      = bdF' b d ρ (x ⟨j, by omega⟩) / bdF b d ρ (x ⟨j, by omega⟩) ^ 2 / (1 - 1 / bdF b d ρ R) := by
    intro j
    have hFj := hF _ (hxpos ⟨j, by omega⟩).le
    simp only [ExpLog.log, ExpLog.exp]
    rw [Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_log (by positivity),
      Real.exp_log hFj, Real.exp_log hden, bdF']
    ring
  rw [Finset.prod_congr rfl fun j _ => hj j]
  have e2 : Fintype.card ι - 1 - 1 = Fintype.card ι - 2 := by omega
  have hc : Real.exp (Real.log ((Fintype.card ι - 2)! : ℝ)
      + (ExpLog.ofNat (Fintype.card ι - 1) : ℝ) * ExpLog.log (ExpLog.ofNat 2)
      - Real.log ((Fintype.card ι)! : ℝ) - Real.log ((Fintype.card ι - 1)! : ℝ))
      = ((Fintype.card ι - 2)! : ℝ) * 2 ^ (Fintype.card ι - 1)
        / ((Fintype.card ι)! * (Fintype.card ι - 1)!) := by
    show Real.exp (_ + ((Fintype.card ι - 1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) - _ - _) = _
    rw [← Real.log_pow, Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_log (by positivity),
      Real.exp_log (by positivity), Real.exp_log (by positivity), Real.exp_log (by positivity)]
    push_cast
    field_simp
  rw [hc]
  congr 1

end BDRoot

/-! ### Birth-death conditioned on the number of taxa -/

section BDTaxa

variable [Fintype ι]

theorem bdWInfx_eq (b d ρ : ℝ) (hρb : 0 < ρ * b) : (bdWInfx b d ρ : ℝ) = bdWInf b d ρ := by
  unfold bdWInfx bdWInf
  by_cases h : d ≤ b
  · have : ExpLog.ble d b = true := by simp [ExpLog.ble, h]
    rw [this, max_eq_right (by linarith), add_zero, div_self hρb.ne']
    simp
  · have : ExpLog.ble d b = false := by simp [ExpLog.ble, h]
    rw [this, max_eq_left (by linarith)]
    simp

/-- `W(t) < W∞` at every `t ≥ 0`. -/
theorem bdW_lt_bdWInf {b d ρ : ℝ} (hρb : 0 < ρ * b) {u : ℝ} (hu : 0 ≤ u) :
    bdW b d ρ u < bdWInf b d ρ := by
  have hF := bdF_pos (d := d) hρb hu
  rcases le_or_gt d b with h | h
  · have hW : bdWInf b d ρ = 1 := by
      rw [bdWInf, max_eq_right (by linarith), add_zero, div_self hρb.ne']
    rw [hW, bdW]
    have : 0 < 1 / bdF b d ρ u := by positivity
    linarith
  · have hdb : 0 < d - b := by linarith
    have hlt : bdF b d ρ u < 1 + ρ * b / (d - b) := by
      rw [bdF_eq h.ne]
      have he : 0 < Real.exp ((b - d) * u) := Real.exp_pos _
      have e : (Real.exp ((b - d) * u) - 1) / (b - d) = (1 - Real.exp ((b - d) * u)) / (d - b) := by
        rw [div_eq_div_iff (by linarith) hdb.ne']; ring
      have : (1 - Real.exp ((b - d) * u)) / (d - b) < 1 / (d - b) :=
        div_lt_div_of_pos_right (by linarith) hdb
      rw [e]
      have h2 : ρ * b * ((1 - Real.exp ((b - d) * u)) / (d - b)) < ρ * b * (1 / (d - b)) :=
        mul_lt_mul_of_pos_left this hρb
      rw [mul_one_div] at h2
      linarith
    rw [bdW, bdWInf, max_eq_left hdb.le]
    have e : ρ * b / (ρ * b + (d - b)) = 1 - 1 / (1 + ρ * b / (d - b)) := by
      field_simp
      ring
    rw [e]
    have : 1 / (1 + ρ * b / (d - b)) < 1 / bdF b d ρ u := one_div_lt_one_div_of_lt hF hlt
    linarith

/-- **`logBDTaxa` is the log-density of PhyloSpec's `BirthDeath(birthRate, deathRate,
samplingProbability, taxa)`**: on a well-formed tree on all the tips with distinct positive node
heights, `bdTaxaDens b d ρ` is `exp (logBDTaxa b d ρ t)`. -/
theorem bdTaxaDens_eq (hn : 2 ≤ Fintype.card ι) {b d ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hpos : ∀ h ∈ nodeHeights t, 0 < h) :
    bdTaxaDens b d ρ (toTime t hw) = ENNReal.ofReal (Real.exp (logBDTaxa b d ρ t)) := by
  set x := rankHeights (gen t) (Fintype.card ι - 1) with hxdef
  have hL := sortedHeights_eq_ofFn hw ht hd
  have hxpos : ∀ j, 0 < x j := fun j => hpos _ (rankHeights_mem hw ht hd j)
  have hx : x ∈ posIncr (Fintype.card ι - 1) := ⟨strictMono_rankHeights hw ht hd, hxpos⟩
  have hρb : 0 < ρ * b := mul_pos hρ hb
  have hF : ∀ u, 0 ≤ u → 0 < bdF b d ρ u := fun u hu => bdF_pos hρb hu
  have hI := bdWInf_pos (d := d) hρb
  rw [bdTaxaDens, rankTreeDens_toTime _ hw ht hd]
  simp only [bdTaxaG]
  rw [← hxdef, Set.indicator_of_mem hx, yuleConst, fact_div_card_rankedTrees (by omega)]
  have htop : topHeight x = x ⟨Fintype.card ι - 2, by omega⟩ := by
    unfold topHeight; rw [dif_pos (by omega)]
  set R := x ⟨Fintype.card ι - 2, by omega⟩ with hRdef
  have hgap : 0 < bdWInf b d ρ - bdW b d ρ R := sub_pos.2 (bdW_lt_bdWInf hρb (hxpos _).le)
  unfold logBDTaxa
  simp only
  rw [hL, ← hxdef, leafCount_eq_card hw ht, getLastD_ofFn x (by omega), sumL_map_ofFn, logFact_eq,
    htop]
  simp only [bdFx_eq, bdWInfx_eq b d ρ hρb]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => div_nonneg (by unfold bdF'; positivity)
      (sq_nonneg _)),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 : Fintype.card ι - 1 - 1 = Fintype.card ι - 2 := by omega
  simp only [e1]
  rw [← hRdef, Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_sum]
  have h2 : Real.exp ((ExpLog.ofNat (Fintype.card ι - 1) : ℝ) * ExpLog.log (ExpLog.ofNat 2))
      = 2 ^ (Fintype.card ι - 1) := by
    show Real.exp (((Fintype.card ι - 1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ)) = _
    rw [← Real.log_pow, Real.exp_log (by positivity)]; norm_num
  have hf : Real.exp (Real.log ((Fintype.card ι - 1)! : ℝ)) = ((Fintype.card ι - 1)! : ℝ) :=
    Real.exp_log (by positivity)
  have hg : Real.exp (ExpLog.log (bdWInf b d ρ - (1 - 1 / bdF b d ρ R)))
      = bdWInf b d ρ - bdW b d ρ R := Real.exp_log hgap
  have hp : Real.exp ((ExpLog.ofNat (Fintype.card ι) : ℝ) * ExpLog.log (bdWInf b d ρ))
      = bdWInf b d ρ ^ Fintype.card ι := by
    show Real.exp (((Fintype.card ι : ℕ) : ℝ) * Real.log (bdWInf b d ρ)) = _
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hj : ∀ j, Real.exp (ExpLog.log (ρ * b * ExpLog.exp ((b - d) * x j))
        - (ExpLog.log (bdF b d ρ (x j)) + ExpLog.log (bdF b d ρ (x j))))
      = bdF' b d ρ (x j) / bdF b d ρ (x j) ^ 2 := by
    intro j
    have hFj := hF _ (hxpos j).le
    simp only [ExpLog.log, ExpLog.exp]
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hFj, bdF']
    ring
  rw [h2, hf, hg, hp, Finset.prod_congr rfl fun j _ => hj j]
  ring

end BDTaxa

/-! ### Felsenstein's likelihood -/

section Lik

variable {k : ℕ}

theorem sumFin_eq (f : Fin k → ℝ) : sumFin k f = ∑ i, f i := by
  rw [sumFin, sumL_eq, Fin.sum_univ_def]

/-- **Pruning with `P = transition Q` is the library's pruning.** -/
theorem partialLik_eq (Q : Matrix (Fin k) (Fin k) ℝ) (y : ι → Fin k → ℝ) (t : HTree ℝ ι) :
    partialLik (fun u a b => transition Q u a b) y t
      = OrientedTimeTree.partialLik Q y (toOriented t) := by
  induction t with
  | leaf i u => rfl
  | node h l r ihl ihr =>
    funext a
    simp only [partialLik, OrientedTimeTree.partialLik, toOriented, sumFin_eq,
      Array.getElem_ofFn, ihl, ihr, height_toOriented]

/-- **The likelihood at a site**, as the library's likelihood of the time-tree. -/
theorem likelihood_eq [Fintype ι] (Q : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ)
    (y : ι → Fin k → ℝ) {t : HTree ℝ ι} (hw : WF t) :
    TimeTree.likelihood Q π y (toTime t hw) = lik (fun u a b => transition Q u a b) π y t := by
  rw [toTime, TimeTree.likelihood_mk, lik, sumFin_eq, partialLik_eq]
  rfl

/-- **With the equal-input (F81) rate matrix `μ (Π - I)`**, frequencies `π` summing to `1`, the
likelihood at a site is `lik (f81P μ π) π y t`. -/
theorem likelihood_f81_eq [Fintype ι] (μ : ℝ) {π : Fin k → ℝ} (hπ : ∑ a, π a = 1)
    (y : ι → Fin k → ℝ) {t : HTree ℝ ι} (hw : WF t) :
    TimeTree.likelihood (f81 μ π) π y (toTime t hw) = lik (f81P μ π) π y t := by
  rw [likelihood_eq]
  congr 1
  funext u a b
  rw [transition_f81 μ hπ]
  rfl

/-- **With PhyloSpec's `hky(kappa, baseFrequencies)`**, the HKY matrix scaled to mean rate `1`,
frequencies `π` summing to `1` with purines and pyrimidines both present, the likelihood at a site
is `lik (hkyP κ π) π y t`. With uniform frequencies this is `k80(kappa)`, and with `κ = 1` besides
`jc69()`. -/
theorem likelihood_hky_eq [Fintype ι] (κ : ℝ) {π : Fin 4 → ℝ} (hπ : ∑ a, π a = 1)
    (hR : π 0 + π 2 ≠ 0) (hY : π 1 + π 3 ≠ 0) (y : ι → Fin 4 → ℝ) {t : HTree ℝ ι} (hw : WF t) :
    TimeTree.likelihood (normalize π (hky κ π)) π y (toTime t hw) = lik (hkyP κ π) π y t := by
  rw [likelihood_eq]
  congr 1
  funext u a b
  rw [transition_normalize_hky κ hπ hR hY]
  have hβ : hkyRate κ π = hkyBeta κ π := by
    simp only [hkyRate, hkyBeta]; ring
  simp only [hkyP, tn93P, tn93Prob, hβ, one_div, ExpLog.exp]

end Lik

/-! ### The PhyloSpec bindings -/

section Bindings

variable [Fintype ι]

/-- **The density of the binding of `Yule(birthRate = b, taxa)`** at the tree `t` is
`exp (logYule b t)`. -/
theorem yule_dens_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (b : Spec.PositiveReal) {t : HTree ℝ ι}
    (hw : WF t) (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hpos : ∀ h ∈ nodeHeights t, 0 < h) :
    (Spec.yule hn).dens b (toTime t hw) = ENNReal.ofReal (Real.exp (logYule b.1 t)) :=
  yuleTaxaDens_eq hn b.2 hw ht hd hpos

/-- **The density of the binding of `Coalescent(populationSize = θ, taxa)`**, the taxa at the
present, at the tree `t` is `exp (logCoalescent θ t)`. -/
theorem coalescent_dens_eq [Nonempty ι] (θ : Spec.PositiveReal) {t : HTree ℝ ι} (hw : WF t)
    (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hpos : ∀ h ∈ nodeHeights t, 0 < h) :
    (Spec.coalescent fun _ : ι => (⟨0, le_rfl⟩ : Spec.NonNegativeReal)).dens θ (toTime t hw)
      = ENNReal.ofReal (Real.exp (logCoalescent θ.1 t)) :=
  treeDens_eq θ.2 hw ht hd hpos

/-- **The density of the binding of `BirthDeath(birthRate = b, deathRate = d, samplingProbability =
ρ, taxa)`** at the tree `t` is `exp (logBDTaxa b d ρ t)`. -/
theorem birthDeathTaxa_dens_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (b : Spec.PositiveReal)
    (d : Spec.NonNegativeReal) (ρ : Spec.PosProbability) {t : HTree ℝ ι}
    (hw : WF t) (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hpos : ∀ h ∈ nodeHeights t, 0 < h) :
    (Spec.birthDeathTaxa hn).dens (b, d, ρ) (toTime t hw)
      = ENNReal.ofReal (Real.exp (logBDTaxa b.1 d.1 ρ.1 t)) :=
  bdTaxaDens_eq hn b.2 ρ.2.1 hw ht hd hpos

end Bindings

end HTree

end PhyloLean
