import PhyloLean.Exec.EpochFBDStableCorrect

/-!
# The stable fossilized birth-death programs with rates by epoch are the densities of the laws

Over `ℝ` the programs of `Exec/EpochFBDStable` are the log-densities of the fossilized birth-death
laws with rates constant within epochs given the taxa and their ages, at the tree they are given,
with respect to `saRef d`, or to `saRootRef d R` given the root age `R`. They are the programs for
trees of any size, and the only ones for the laws whose sampling rate is `0` in some epochs
(`BirthDeath/Forward/EpochNonnegLaws`).

The normalisers are those of `Exec/EpochFBDStableCorrect`. The density at the tree is that of
`Exec/EpochFBDTreeCorrect` for functions of age (`saDensOf_eq_ite`, `saRootTreeDensOf_eq`), at the
functions of `BirthDeath/EpochsNonneg`.

| Theorem | Statement |
|---|---|
| `epochRegFbdOriginAgesS_eq` | **`logEpochFBDOriginAgesS` is the log-density given the origin**, sampling rates `≥ 0` |
| `epochRegFbdRootAgesS_eq` | **`logEpochFBDRootAgesS`, given the root age** |
| `epochRegFbdAgesS_eq` | **`logEpochFBDAgesS`, the origin integrated out** |
| `epochRegFbdOriginAgesS_density`, `epochRegFbdRootAgesS_density`, `epochRegFbdAgesS_density` | these are the densities of `epochRegSaPrior`, `epochRegSaRootPrior`, `epochRegFbdAgesLaw` |
| `epochFbdOriginAgesS_eq`, `epochFbdRootAgesS_eq`, `epochFbdAgesS_eq` | the same for positive rates: the densities of `epochSaPrior`, `epochSaRootPrior`, `epochFbdAgesLaw` |
| `logEpochFBDOriginAgesS_eq`, `logEpochFBDRootAgesS_eq`, `logEpochFBDAgesS_eq` | the values of the programs kept by coefficients |

Hypotheses for sampling rates `≥ 0`: `EpochRatesNonneg`, taxa that can be sampled as tips
(`EpochTaxaSampled`: among them a positive sampling rate at the age of each fossil), distinct node
heights, distinct fossil ages, a sample at the present, and the tree below the origin, or two or
more taxa. For positive rates they are those of `epochFbdOriginAges_eq`, `epochFbdRootAges_eq` and
`epochFbdAges_eq`.
-/

open MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

open OrientedTimeTree (SAForm)

/-- The ages of the sampled ancestors are ages of taxa, and positive. -/
theorem ancestorAges_mem {ι : Type} [DecidableEq ι] {d : ι → ℝ} {y : ℝ} {s : HTree ℝ ι}
    (hs : SAForm (toOriented s)) (hage : ∀ p ∈ leafPairs s, d p.1 = p.2)
    (hy : y ∈ ancestorAges s) : 0 < y ∧ ∃ i, d i = y := by
  induction s with
  | leaf i u => simp [ancestorAges] at hy
  | node h l r ihl ihr =>
    obtain ⟨-, -, hsl, hsr⟩ := sAForm_node hs
    have hh : 0 < h := nodeHeights_pos hs h (by simp [nodeHeights])
    rw [ancestorAges_node] at hy
    split_ifs at hy with hzl hzr
    · rcases List.mem_cons.1 hy with rfl | hy
      · obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hzl
        exact ⟨hh, i, hage (i, y) (List.mem_append_left _ (List.mem_singleton.2 rfl))⟩
      · exact ihr hsr (leafPairs_right hage) hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hzr
        exact ⟨hh, i, hage (i, y) (List.mem_append_right _ (List.mem_singleton.2 rfl))⟩
      · exact ihl hsl (leafPairs_left hage) hy
    · rcases List.mem_append.1 hy with hy | hy
      · exact ihl hsl (leafPairs_left hage) hy
      · exact ihr hsr (leafPairs_right hage) hy

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {k : ℕ} {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho T : ℝ}

/-! ### The densities of the library at the tree -/

/-- The product of the factors of the taxa and of the branchings `B`. -/
noncomputable def regFactors (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ)
    (t : HTree ℝ ι) (B : List ℝ) : ℝ :=
  ((ancestorAges t).map fun y => epochPsi psi c y / 2).prod
    * ((tipAges t).map (saTipOf (epochPsi psi c) (epochRegP0 lam mu psi c rho)
        (epochRegG lam mu psi c rho) rho 0)).prod
    * (B.map fun h => epochLam lam c h * epochRegG lam mu psi c rho h).prod

/-- **The density given the origin at the program's tree**, sampling rates `0` or more: the product
of the factors of the tree times `g(T)` when the nodes are below the origin, and `0` otherwise. -/
theorem epochRegSaDens_eq_ite (h : EpochRatesNonneg lam mu psi c rho) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hT0 : 0 ≤ T) :
    epochRegSaDens lam mu psi c rho 0 T d (OrientedSATree.forget ⟨toOriented t, hl⟩)
      = if ∀ h ∈ nodeHeights t, h < T then ENNReal.ofReal (epochRegG lam mu psi c rho T
          * regFactors lam mu psi c rho t (branchHeights t)) else 0 := by
  rw [epochRegSaDens, saDensOf_eq_ite (lamF := epochLam lam c) (psiF := epochPsi psi c)
    (p0 := epochRegP0 lam mu psi c rho) (g := epochRegG lam mu psi c rho) hl hdist hage
    (fun i => by linarith [show 0 ≤ epochPsi psi c (d i) from h.psi_nonneg _])
    (fun i => epochRegSaTip_nonneg h le_rfl zero_le_one (hd0 i)) (epochRegG_pos h hT0).le
    (fun x hx => (mul_pos (h.lam_pos _) (epochRegG_pos h hx.le)).le), epochPsi_half]
  congr 2
  unfold regFactors
  ring

/-- **The density given the root age at the program's tree**, sampling rates `0` or more: the
product over the taxa and the branchings below the root. -/
theorem epochRegSaRootTreeDens_eq (h : EpochRatesNonneg lam mu psi c rho) (hn : 2 ≤ Fintype.card ι)
    {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < height t) :
    epochRegSaRootTreeDens lam mu psi c rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
      = ENNReal.ofReal (regFactors lam mu psi c rho t (branchHeights t).tail) := by
  rw [epochRegSaRootTreeDens, saRootTreeDensOf_eq (lamF := epochLam lam c) (psiF := epochPsi psi c)
    (p0 := epochRegP0 lam mu psi c rho) (g := epochRegG lam mu psi c rho) hn hl hdist hage hdR
    (fun i => by linarith [show 0 ≤ epochPsi psi c (d i) from h.psi_nonneg _])
    (fun i => epochRegSaTip_nonneg h le_rfl zero_le_one (hd0 i))
    (fun x hx => (mul_pos (h.lam_pos _) (epochRegG_pos h hx.le)).le), epochPsi_half]
  rfl

/-- **The density with the origin integrated out at the program's tree**, sampling rates `0` or
more: the product of the factors of the tree times `∫_R^∞ g`, `R` the height of the tree. -/
theorem epochRegFbdAgesDens_eq (h : EpochRatesNonneg lam mu psi c rho) (hsm : EpochSampled psi rho)
    (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i ≤ height t) :
    epochRegFbdAgesDens lam mu psi c rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
      = ENNReal.ofReal (epochRegGTail lam mu psi c rho (height t)
          * regFactors lam mu psi c rho t (branchHeights t)) := by
  have hRmem := height_mem_nodeHeights hn hl
  have hR0 : 0 < height t := nodeHeights_pos hl.2 _ hRmem
  have hcond : ∀ T, (∀ h ∈ nodeHeights t, h < T) ↔ height t < T := fun T =>
    ⟨fun h => h _ hRmem, fun h x hx => (nodeHeights_le_height hl.2 x hx).trans_lt h⟩
  set K := regFactors lam mu psi c rho t (branchHeights t)
  have hint : ∀ T ∈ Set.Ioi (0 : ℝ), (originsAbove d).indicator
        (fun T => epochRegSaDens lam mu psi c rho 0 T d
          (OrientedSATree.forget ⟨toOriented t, hl⟩)) T
      = (Set.Ioi (height t)).indicator
        (fun T => ENNReal.ofReal (epochRegG lam mu psi c rho T) * ENNReal.ofReal K) T := by
    intro T hT0
    have hT0' := (Set.mem_Ioi.1 hT0).le
    by_cases hT : height t < T
    · have hmem : T ∈ originsAbove d := by
        simp only [originsAbove, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
          forall_true_left]
        exact fun i => ⟨hd0 i, ((hdR i).trans_lt hT).le⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ioi.2 hT),
        epochRegSaDens_eq_ite h hl hdist hage hd0 hT0', ite_eq_left ((hcond T).2 hT),
        ENNReal.ofReal_mul (epochRegG_pos h hT0').le]
    · rw [Set.indicator_of_notMem (s := Set.Ioi (height t)) (fun h => hT (Set.mem_Ioi.1 h))]
      by_cases hmem : T ∈ originsAbove d
      · rw [Set.indicator_of_mem hmem, epochRegSaDens_eq_ite h hl hdist hage hd0 hT0',
          ite_eq_right (mt (hcond T).1 hT)]
      · rw [Set.indicator_of_notMem hmem]
  have hsub : Set.Ioi (height t) ∩ Set.Ioi 0 = Set.Ioi (height t) :=
    Set.inter_eq_left.2 fun T hT => Set.mem_Ioi.2 (hR0.trans (Set.mem_Ioi.1 hT))
  have hmeas : Measurable fun T => ENNReal.ofReal (epochRegG lam mu psi c rho T) :=
    ENNReal.measurable_ofReal.comp (measurable_epochRegG lam mu psi c rho)
  change ∫⁻ T in Set.Ioi 0, (originsAbove d).indicator (fun T => epochRegSaDens lam mu psi c rho 0
    T d (OrientedSATree.forget ⟨toOriented t, hl⟩)) T = _
  rw [setLIntegral_congr_fun measurableSet_Ioi hint, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, hsub, lintegral_mul_const _ hmeas,
    lintegral_epochRegG_Ioi h hsm hR0.le, ← ENNReal.ofReal_mul (epochRegGTail_pos h hsm hR0.le).le]

/-! ### The sums of the programs -/

/-- The exponential of the program's sums over the taxa and over some of the branchings, `B`. -/
theorem exp_logEpochFBDTaxaS (h : EpochRatesNonneg lam mu psi c rho) {t : HTree ℝ ι} {d : ι → ℝ}
    (hd : EpochTaxaSampled mu psi c rho 0 d) (hs : SAForm (toOriented t))
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) {B : List ℝ} (hB : ∀ h ∈ B, h ∈ branchHeights t) :
    Real.exp (logEpochFBDTaxaS (tablesOf lam mu psi c rho) rho t
        + sumL (B.map (logBDBranch (tablesOf lam mu psi c rho).bd))
        - ((leafCount t - 1 : ℕ) : ℝ) * Real.log 2)
      = regFactors lam mu psi c rho t B := by
  have hB0 : ∀ x ∈ B, 0 < x := fun x hx => branchHeights_pos hs x (hB x hx)
  have htip : ∀ u ∈ tipAges t, 0 ≤ u ∧ 0 < saTipOf (epochPsi psi c) (epochRegP0 lam mu psi c rho)
      (epochRegG lam mu psi c rho) rho 0 u := fun u hu => by
    obtain ⟨p, hp, rfl⟩ := tipAges_mem hu
    exact hage p hp ▸ ⟨hd.nonneg p.1, hd.tip_pos h le_rfl p.1⟩
  have e1 : (tipAges t).map (logEpochTip (tablesOf lam mu psi c rho) rho)
      = (tipAges t).map fun u => Real.log (saTipOf (epochPsi psi c) (epochRegP0 lam mu psi c rho)
        (epochRegG lam mu psi c rho) rho 0 u) :=
    List.map_congr_left fun u hu => logEpochTip_eq h (htip u hu).1 (htip u hu).2
  have e2 : B.map (logBDBranch (tablesOf lam mu psi c rho).bd)
      = B.map fun x => Real.log (epochLam lam c x * epochRegG lam mu psi c rho x) :=
    List.map_congr_left fun x hx => logBDBranch_eq h (hB0 x hx).le
  unfold regFactors
  rw [← exp_sumL_three (v := fun y => epochPsi psi c y / 2)
    (w := saTipOf (epochPsi psi c) (epochRegP0 lam mu psi c rho) (epochRegG lam mu psi c rho) rho 0)
    (F := fun h => epochLam lam c h * epochRegG lam mu psi c rho h)
    (fun y hy => by
      obtain ⟨hy0, i, rfl⟩ := ancestorAges_mem hs hage hy
      exact half_pos (hd.psi_pos i hy0))
    (fun u hu => (htip u hu).2)
    (fun x hx => mul_pos (h.lam_pos _) (epochRegG_pos h (hB0 x hx).le))]
  congr 1
  unfold logEpochFBDTaxaS
  rw [e1, e2]
  simp only [epochSampPsi_eq h, expLog_log, expLog_ofNat, Nat.cast_ofNat]
  ring

/-! ### The densities, sampling rates `≥ 0` -/

/-- Taxa that can be sampled, one of them at the present: `ρ > 0`. -/
theorem rho_pos_of_extant {d : ι → ℝ} (hd : EpochTaxaSampled mu psi c rho 0 d)
    (hm : 1 ≤ extantNum d) : 0 < rho := by
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hm
  exact hd.rho_pos i (Finset.mem_filter.1 hi).2

/-- **The stable program given the origin is the log-density of the law**, the sampling rates `0`
or more: for a legal tree with sampled ancestors as zero-length leaves, distinct node heights, root
below the origin `T`, and leaf ages the ages `d` of taxa that can be sampled,
`exp (logEpochFBDOriginAgesS … T t)` is `epochRegSaDens` at the sampled-ancestor tree it forgets to,
divided by the mass `epochRegSaMeasure … univ`. -/
theorem epochRegFbdOriginAgesS_eq [Nonempty ι] (h : EpochRatesNonneg lam mu psi c rho)
    {t : HTree ℝ ι} {d : ι → ℝ} (hd : EpochTaxaSampled mu psi c rho 0 d)
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hdT : ∀ i, d i < T) (hT : height t < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDOriginAgesS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho T t))
      = epochRegSaDens lam mu psi c rho 0 T d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / epochRegSaMeasure lam mu psi c rho 0 T d Set.univ := by
  have ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d := by
    rw [leafHeights_eq_map_tips hl.2 hage, hl.1]
  have hT0 : 0 ≤ T := (hd.nonneg (Classical.arbitrary ι)).trans (hdT _).le
  have hrho := rho_pos_of_extant hd hm
  have hg := epochRegG_pos h hT0
  rw [epochRegSaDens_eq_ite h hl hdist hage hd.nonneg hT0,
    ite_eq_left fun x hx => (nodeHeights_le_height hl.2 x hx).trans_lt hT,
    ← epochRegFbdOriginNormS_eq h hrho ht hd.nonneg hd.psi_pos hdT hinj hm,
    ← exp_logEpochFBDTaxaS h hd hl.2 hage fun _ h => h]
  nth_rewrite 1 [← Real.exp_log hg]
  rw [← Real.exp_add, ofReal_exp_div _ (logEpochFBDOriginNormS (List.ofFn lam) (List.ofFn mu)
    (List.ofFn psi) (List.ofFn c) rho T t)]
  congr 3
  unfold logEpochFBDOriginAgesS logEpochFBDOriginNormS
  simp only [logBDG_eq h hT0, expLog_log, expLog_ofNat, Nat.cast_ofNat]
  ring

/-- **The stable program given the root age is the log-density of the law**, the sampling rates `0`
or more, for two or more taxa, every age below the root; the root age is the height of the tree. -/
theorem epochRegFbdRootAgesS_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (h : EpochRatesNonneg lam mu psi c rho) {t : HTree ℝ ι} {d : ι → ℝ}
    (hd : EpochTaxaSampled mu psi c rho 0 d) (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hdR : ∀ i, d i < height t) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDRootAgesS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho t))
      = epochRegSaRootTreeDens lam mu psi c rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / epochRegSaRootMeasure lam mu psi c rho 0 d (height t) Set.univ := by
  have ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d := by
    rw [leafHeights_eq_map_tips hl.2 hage, hl.1]
  have hrho := rho_pos_of_extant hd hm
  rw [epochRegSaRootTreeDens_eq h hn hl hdist hage hd.nonneg hdR,
    ← epochRegFbdRootNormS_eq h hrho hn ht hd.nonneg hd.psi_pos hdR hinj hm (Or.inr hd),
    ← exp_logEpochFBDTaxaS h hd hl.2 hage fun _ h => List.mem_of_mem_tail h,
    ofReal_exp_div _ (logEpochFBDRootNormS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
      (List.ofFn c) rho t)]
  congr 3
  unfold logEpochFBDRootAgesS logEpochFBDRootNormS
  simp only [expLog_log, expLog_ofNat, Nat.cast_ofNat]
  ring

/-- **The stable program with the origin integrated out is the log-density of the law**, the
sampling rates `0` or more, for two or more taxa. -/
theorem epochRegFbdAgesS_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (h : EpochRatesNonneg lam mu psi c rho) {t : HTree ℝ ι} {d : ι → ℝ}
    (hd : EpochTaxaSampled mu psi c rho 0 d) (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hdR : ∀ i, d i ≤ height t) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDAgesS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho t))
      = epochRegFbdAgesDens lam mu psi c rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / epochRegFbdAgesNorm lam mu psi c rho 0 d := by
  have ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d := by
    rw [leafHeights_eq_map_tips hl.2 hage, hl.1]
  have hR0 : 0 ≤ height t := (nodeHeights_pos hl.2 _ (height_mem_nodeHeights hn hl)).le
  have hrho := rho_pos_of_extant hd hm
  have hG := epochRegGTail_pos h hd.sampled hR0
  have htail : logBDTail (tablesOf lam mu psi c rho).bd (height t)
      = Real.log (epochRegGTail lam mu psi c rho (height t)) := logBDTail_eq h hd.sampled hR0
  rw [epochRegFbdAgesDens_eq h hd.sampled hn hl hdist hage hd.nonneg hdR,
    ← epochRegFbdAgesNormS_eq h hrho ht hd.nonneg hd.psi_pos hinj hm,
    ← exp_logEpochFBDTaxaS h hd hl.2 hage fun _ h => h]
  nth_rewrite 1 [← Real.exp_log hG]
  rw [← Real.exp_add, ofReal_exp_div _ (logEpochFBDAgesNormS (List.ofFn lam) (List.ofFn mu)
    (List.ofFn psi) (List.ofFn c) rho t), ← htail]
  congr 3
  unfold logEpochFBDAgesS logEpochFBDAgesNormS
  simp only [expLog_log, expLog_ofNat, Nat.cast_ofNat]
  ring

/-- **The stable program's value is the density of `epochRegSaPrior`** with respect to `saRef d`, at
the program's tree. -/
theorem epochRegFbdOriginAgesS_density [Nonempty ι] (h : EpochRatesNonneg lam mu psi c rho)
    {d : ι → ℝ} (hd : EpochTaxaSampled mu psi c rho 0 d) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ∃ D : SATree ι → ℝ≥0∞, epochRegSaPrior lam mu psi c rho 0 T d = (saRef d).withDensity D ∧
      ∀ (t : HTree ℝ ι) (hl : Legal (toOriented t)), (toOriented t).DistinctHeights →
        (∀ p ∈ leafPairs t, d p.1 = p.2) → height t < T →
        D (OrientedSATree.forget ⟨toOriented t, hl⟩)
          = ENNReal.ofReal (Real.exp (logEpochFBDOriginAgesS (List.ofFn lam) (List.ofFn mu)
              (List.ofFn psi) (List.ofFn c) rho T t)) :=
  ⟨_, epochRegSaPrior_eq_withDensity lam mu psi c rho 0 T d, fun _ hl hdist hage hT =>
    (epochRegFbdOriginAgesS_eq h hd hl hdist hage hdT hT hinj hm).symm⟩

/-- **The stable program's value is the density of `epochRegSaRootPrior`** with respect to
`saRootRef d R`, at the program's tree, for the trees of height `R`. -/
theorem epochRegFbdRootAgesS_density [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (h : EpochRatesNonneg lam mu psi c rho) {d : ι → ℝ} (hd : EpochTaxaSampled mu psi c rho 0 d)
    {R : ℝ} (hdR : ∀ i, d i < R) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) :
    ∃ D : SATree ι → ℝ≥0∞,
      epochRegSaRootPrior lam mu psi c rho 0 d R = (saRootRef d R).withDensity D ∧
      ∀ (t : HTree ℝ ι) (hl : Legal (toOriented t)), (toOriented t).DistinctHeights →
        (∀ p ∈ leafPairs t, d p.1 = p.2) → height t = R →
        D (OrientedSATree.forget ⟨toOriented t, hl⟩)
          = ENNReal.ofReal (Real.exp (logEpochFBDRootAgesS (List.ofFn lam) (List.ofFn mu)
              (List.ofFn psi) (List.ofFn c) rho t)) :=
  ⟨_, epochRegSaRootPrior_eq_withDensity lam mu psi c rho 0 d R, fun _ hl hdist hage hR => by
    subst hR
    exact (epochRegFbdRootAgesS_eq hn h hd hl hdist hage hdR hinj hm).symm⟩

/-- **The stable program's value is the density of `epochRegFbdAgesLaw`** with respect to
`saRef d`, at the program's tree. -/
theorem epochRegFbdAgesS_density [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (h : EpochRatesNonneg lam mu psi c rho) {d : ι → ℝ} (hd : EpochTaxaSampled mu psi c rho 0 d)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ∃ D : SATree ι → ℝ≥0∞, epochRegFbdAgesLaw lam mu psi c rho 0 d = (saRef d).withDensity D ∧
      ∀ (t : HTree ℝ ι) (hl : Legal (toOriented t)), (toOriented t).DistinctHeights →
        (∀ p ∈ leafPairs t, d p.1 = p.2) → (∀ i, d i ≤ height t) →
        D (OrientedSATree.forget ⟨toOriented t, hl⟩)
          = ENNReal.ofReal (Real.exp (logEpochFBDAgesS (List.ofFn lam) (List.ofFn mu)
              (List.ofFn psi) (List.ofFn c) rho t)) :=
  ⟨_, epochRegFbdAgesLaw_eq_withDensity lam mu psi c rho 0 d, fun t hl hdist hage hdR => by
    rw [epochRegFbdAgesS_eq hn h hd hl hdist hage hdR hinj hm, Pi.smul_apply, smul_eq_mul,
      ENNReal.div_eq_inv_mul]⟩

/-! ### The densities, positive rates -/

/-- **The stable program given the origin, with rates by epoch, is the density of `epochSaPrior`**
(`epochFbdOriginAges_eq`, the same hypotheses). -/
theorem epochFbdOriginAgesS_eq [Nonempty ι] (h : EpochRates lam mu psi c rho) (hrho : 0 < rho)
    {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T) (hT : height t < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDOriginAgesS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho T t))
      = epochSaDens lam mu psi c rho 0 T d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / epochSaMeasure lam mu psi c rho 0 T d Set.univ := by
  rw [epochRegFbdOriginAgesS_eq h.toNonneg (epochTaxaSampled_of_pos h hrho hd0) hl hdist hage hdT hT
    hinj hm, epochRegSaMeasure_eq h, epochRegSaDens, epochRegP0_eq_epochP0 h,
    epochRegG_eq_epochG h]
  rfl

/-- **The stable program given the root age, with rates by epoch, is the density of
`epochSaRootPrior`** (`epochFbdRootAges_eq`, the same hypotheses). -/
theorem epochFbdRootAgesS_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < height t)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDRootAgesS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho t))
      = epochSaRootTreeDens lam mu psi c rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / epochSaRootMeasure lam mu psi c rho 0 d (height t) Set.univ := by
  rw [epochRegFbdRootAgesS_eq hn h.toNonneg (epochTaxaSampled_of_pos h hrho hd0) hl hdist hage hdR
    hinj hm, epochRegSaRootMeasure_eq h, epochRegSaRootTreeDens, epochRegP0_eq_epochP0 h,
    epochRegG_eq_epochG h]
  rfl

/-- **The stable program with rates by epoch and the origin integrated out is the density of
`epochFbdAgesLaw`** (`epochFbdAges_eq`, the same hypotheses). -/
theorem epochFbdAgesS_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (h : EpochRates lam mu psi c rho)
    (hrho : 0 < rho) {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i ≤ height t)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDAgesS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho t))
      = epochFbdAgesDens lam mu psi c rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / epochFbdAgesNorm lam mu psi c rho 0 d := by
  rw [epochRegFbdAgesS_eq hn h.toNonneg (epochTaxaSampled_of_pos h hrho hd0) hl hdist hage hdR
    hinj hm, epochRegFbdAgesNorm_eq h, epochRegFbdAgesDens, epochRegP0_eq_epochP0 h,
    epochRegG_eq_epochG h]
  rfl

/-! ### The programs kept by coefficients -/

/-- **The stable log-density given the origin is that of `Exec/EpochFBD`.** -/
theorem logEpochFBDOriginAgesS_eq [Nonempty ι] (h : EpochRates lam mu psi c rho) (hrho : 0 < rho)
    {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T) (hT : height t < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    logEpochFBDOriginAgesS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho T t
      = logEpochFBDOriginAges (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c)
        rho T t :=
  eq_of_ofReal_exp_eq ((epochFbdOriginAgesS_eq h hrho hl hdist hage hd0 hdT hT hinj hm).trans
    (epochFbdOriginAges_eq h hrho hl hdist hage hd0 hdT hT hinj hm).symm)

/-- **The stable log-density given the root age is that of `Exec/EpochFBD`.** -/
theorem logEpochFBDRootAgesS_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < height t)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    logEpochFBDRootAgesS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho t
      = logEpochFBDRootAges (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho t :=
  eq_of_ofReal_exp_eq ((epochFbdRootAgesS_eq hn h hrho hl hdist hage hd0 hdR hinj hm).trans
    (epochFbdRootAges_eq hn h hrho hl hdist hage hd0 hdR hinj hm).symm)

/-- **The stable log-density with the origin integrated out is that of `Exec/EpochFBDAges`.** -/
theorem logEpochFBDAgesS_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i ≤ height t)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    logEpochFBDAgesS (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho t
      = logEpochFBDAges (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho t :=
  eq_of_ofReal_exp_eq ((epochFbdAgesS_eq hn h hrho hl hdist hage hd0 hdR hinj hm).trans
    (epochFbdAges_eq hn h hrho hl hdist hage hd0 hdR hinj hm).symm)

end HTree

end PhyloLean
