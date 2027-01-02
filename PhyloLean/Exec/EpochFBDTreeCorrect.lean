import PhyloLean.Exec.EpochFBDCorrect
import PhyloLean.Exec.FBDTreeCorrect

/-!
# The fossilized birth-death programs with rates by epoch: the density at the tree

`Exec/EpochFBDCorrect` proves that the functions and the normalisers computed by the programs of
`Exec/EpochFBD` are the library's. Here the rest of the density is proved, as `Exec/FBDTreeCorrect`
does for constant rates: over the real numbers the program's value is the density of the law with
respect to the reference measure `saRef d` on labelled unoriented sampled-ancestor trees, or
`saRootRef d R` on those with the root at `R`.

**The tree.** `t` is the program's tree, a legal tree with sampled ancestors as leaves on branches
of length zero, and `forget ⟨toOriented t, _⟩` the sampled-ancestor tree of the library it stands
for. What relates the two contains no rates and is used from `Exec/FBDTreeCorrect`: the ranked tree
and the heights in order of rank (`exists_ranked_forget`), the ranks of the parents of the ancestors
(`mem_image_parentRank_iff`), and the root on top (`rootHeights_of_perm`).

**Functions of age.** The density at the tree is proved for arbitrary functions of age `λ`, `ψ`,
`p₀`, `g` and any removal probability (`saDensOf_eq_ite`, `saRootTreeDensOf_eq`), from the
nonnegativity of the factors only. With rates that depend on the age the factor of a sampled
ancestor is read at its own age, so the product over the ancestors is one over the list
`ancestorAges` (`prod_taxaOf`), where the constant-rate proof has a power.

| Theorem | Statement |
|---|---|
| `prod_taxaOf` | the product over the taxa: `v(age)` for each ancestor, `w(age)` for each tip |
| `saTaxaOf_eq` | the library's factor of the taxa at the program's tree |
| `saDensOf_eq_ite` | `saDensOf` at the tree: its factors below the origin, `0` otherwise |
| `saRootTreeDensOf_eq` | `saRootTreeDensOf` at the tree, the branchings those below the root |
| `epochSaDens_eq`, `epochSaRootTreeDens_eq` | **the two with rates by epoch, without removal** |
| `exp_logEpochFBDOrigin`, `exp_logEpochFBDRoot` | density times normaliser is that product |
| `epochFbdOriginAges_eq` | **the program's density given the origin is the library's** |
| `epochFbdRootAges_eq` | **the program's density given the root age is the library's** |
| `epochFbdOriginAges_density` | that is the density of `epochSaPrior` against `saRef d` |
| `epochFbdRootAges_density` | that is the density of `epochSaRootPrior` against `saRootRef d R` |

Hypotheses of the main theorems: `EpochRates`, `0 < ρ`, distinct node heights, ages `≥ 0`, distinct
fossil ages, a sample at the present, and the root below the origin, or given the root age two or
more taxa with every age below the root.
-/

open MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

variable {ι : Type} [DecidableEq ι]

open OrientedTimeTree (SAForm ancestors)

/-! ### The factor of the taxa -/

theorem ancestorAges_node (h : ℝ) (l r : HTree ℝ ι) :
    ancestorAges (node h l r) = if isZeroLeaf h l = true then h :: ancestorAges r
      else if isZeroLeaf h r = true then h :: ancestorAges l
      else ancestorAges l ++ ancestorAges r := rfl

/-- **The product over the taxa**: `v` of the age for each sampled ancestor and `w` of the age for
each tip. -/
theorem prod_taxaOf (v w : ℝ → ℝ) {d : ι → ℝ} (A : Finset ι) {s : HTree ℝ ι}
    (hs : SAForm (toOriented s)) (hage : ∀ p ∈ leafPairs s, d p.1 = p.2)
    (hA : ∀ i ∈ (toOriented s).tips, i ∈ A ↔ i ∈ ancestors (toOriented s)) :
    ∏ i ∈ (toOriented s).tips, (if i ∈ A then v (d i) else w (d i))
      = ((ancestorAges s).map v).prod * ((tipAges s).map w).prod := by
  induction s with
  | leaf i u =>
    have hi : i ∉ A := fun h => by simpa [ancestors_leaf] using (hA i (by simp [tips_leaf])).1 h
    have hd : d i = u := hage (i, u) (List.mem_singleton.2 rfl)
    rw [tips_leaf, Finset.prod_singleton, ite_eq_right hi, hd]
    simp [ancestorAges, tipAges]
  | node h l r ihl ihr =>
    obtain ⟨hdis, hnz, hsl, hsr⟩ := sAForm_node hs
    show ∏ i ∈ (toOriented l).tips ∪ (toOriented r).tips, _ = _
    rw [Finset.prod_union hdis, ancestorAges_node, tipAges_node]
    have hAl : ¬isZeroLeaf h l = true → ∀ i ∈ (toOriented l).tips,
        i ∈ A ↔ i ∈ ancestors (toOriented l) := fun hz i hi =>
      (hA i (Finset.mem_union_left _ hi)).trans (mem_ancestors_left hdis hz hi)
    have hAr : ¬isZeroLeaf h r = true → ∀ i ∈ (toOriented r).tips,
        i ∈ A ↔ i ∈ ancestors (toOriented r) := fun hz i hi =>
      (hA i (Finset.mem_union_right _ hi)).trans (mem_ancestors_right hdis hz hi)
    by_cases hzl : isZeroLeaf h l = true
    · have hzr : ¬isZeroLeaf h r = true := fun h' => hnz ⟨hzl, h'⟩
      simp only [hzl, ↓reduceIte]
      rw [ihr hsr (leafPairs_right hage) (hAr hzr)]
      obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hzl
      have hi : i ∈ A := (hA i (Finset.mem_union_left _ (by simp [tips_leaf]))).2
        (mem_ancestors_node.2 (Or.inl ⟨hzl, by simp [tips_leaf]⟩))
      have hd : d i = h := hage (i, h) (List.mem_append_left _ (List.mem_singleton.2 rfl))
      rw [tips_leaf, Finset.prod_singleton, ite_eq_left hi, hd, List.map_cons, List.prod_cons]
      ring
    · simp only [hzl, Bool.false_eq_true, ↓reduceIte]
      rw [ihl hsl (leafPairs_left hage) (hAl hzl)]
      by_cases hzr : isZeroLeaf h r = true
      · simp only [hzr, ↓reduceIte]
        obtain ⟨i, rfl⟩ := isZeroLeaf_iff.1 hzr
        have hi : i ∈ A := (hA i (Finset.mem_union_right _ (by simp [tips_leaf]))).2
          (mem_ancestors_node.2 (Or.inr (Or.inl ⟨hzr, by simp [tips_leaf]⟩)))
        have hd : d i = h := hage (i, h) (List.mem_append_right _ (List.mem_singleton.2 rfl))
        rw [tips_leaf, Finset.prod_singleton, ite_eq_left hi, hd, List.map_cons, List.prod_cons]
        ring
      · simp only [hzr, Bool.false_eq_true, ↓reduceIte]
        rw [ihr hsr (leafPairs_right hage) (hAr hzr), List.map_append, List.prod_append,
          List.map_append, List.prod_append]
        ring

/-- A product over heights that are those of `Z` and those of `B`, with the factor `1` on `Z`, for
`f ≥ 0` on `B`. -/
theorem prod_map_ite_zero_of_mem {f : ℝ → ℝ} {L Z B : List ℝ} (hf : ∀ h ∈ B, 0 ≤ f h)
    (hperm : L.Perm (Z ++ B)) (hnd : L.Nodup) :
    (L.map fun h => if h ∈ Z then (1 : ℝ≥0∞) else ENNReal.ofReal (f h)).prod
      = ENNReal.ofReal ((B.map f).prod) := by
  have hdis := List.disjoint_of_nodup_append (hperm.nodup_iff.1 hnd)
  rw [(hperm.map _).prod_eq, List.map_append, List.prod_append, List.prod_eq_one, one_mul,
    ← prod_map_ofReal f B hf]
  · exact congrArg _ (List.map_congr_left fun h hh => ite_eq_right fun hz => hdis hz hh)
  · intro y hy
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hy
    exact ite_eq_left hh

/-- The heights of the branchings are positive. -/
theorem branchHeights_pos {s : HTree ℝ ι} (hs : SAForm (toOriented s)) :
    ∀ h ∈ branchHeights s, 0 < h := fun h hh =>
  nodeHeights_pos hs h ((nodeHeights_perm s).mem_iff.2 (List.mem_append_right _ hh))

/-- The exponential of the sums of the logs over the ancestors, the tips and the branchings. -/
theorem exp_sumL_three {v w F : ℝ → ℝ} {S P B : List ℝ} (hv : ∀ x ∈ S, 0 < v x)
    (hw : ∀ x ∈ P, 0 < w x) (hF : ∀ x ∈ B, 0 < F x) :
    Real.exp (sumL (S.map fun x => Real.log (v x)) + sumL (P.map fun x => Real.log (w x))
        + sumL (B.map fun x => Real.log (F x)))
      = (S.map v).prod * (P.map w).prod * (B.map F).prod := by
  rw [Real.exp_add, Real.exp_add, exp_sumL_log v S hv, exp_sumL_log w P hw, exp_sumL_log F B hF]

/-! ### The density at the tree, for functions of age -/

section Main

variable [Fintype ι]

section Generic

variable {lamF psiF p0 g : ℝ → ℝ} {rho rem T : ℝ}

/-- The factor of the taxa is nonnegative. -/
theorem taxaFactorOf_nonneg {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hv : ∀ i, 0 ≤ psiF (d i) * (1 - rem) / 2)
    (hw : ∀ i, 0 ≤ saTipOf psiF p0 g rho rem (d i)) :
    0 ≤ ((ancestorAges t).map fun y => psiF y * (1 - rem) / 2).prod
      * ((tipAges t).map (saTipOf psiF p0 g rho rem)).prod := by
  rw [← prod_taxaOf (fun y => psiF y * (1 - rem) / 2) _ (ancestors (toOriented t)) hl.2 hage
    fun _ _ => Iff.rfl]
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs
  exacts [hv i, hw i]

/-- **The library's factor of the taxa at the program's tree**: `ψ(d_a) (1 - r) / 2` for each
sampled ancestor and `saTipOf` of the age for each tip. -/
theorem saTaxaOf_eq {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hv : ∀ i, 0 ≤ psiF (d i) * (1 - rem) / 2)
    (hw : ∀ i, 0 ≤ saTipOf psiF p0 g rho rem (d i)) :
    saTaxaOf psiF p0 g rho rem d (ancestors (toOriented t))
      = ENNReal.ofReal (((ancestorAges t).map fun y => psiF y * (1 - rem) / 2).prod
        * ((tipAges t).map (saTipOf psiF p0 g rho rem)).prod) := by
  rw [← prod_taxaOf (fun y => psiF y * (1 - rem) / 2) _ (ancestors (toOriented t)) hl.2 hage
    fun _ _ => Iff.rfl, hl.1, ENNReal.ofReal_prod_of_nonneg fun i _ => by
      split_ifs
      exacts [hv i, hw i]]
  unfold saTaxaOf
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> rfl

/-- **The library's density at the program's tree, for functions of age**: for a legal tree with
sampled ancestors as zero-length leaves, distinct node heights, and leaf ages `d`, `saDensOf` at the
sampled-ancestor tree it forgets to is
`∏_{ancestors} ψ(d_a) (1 - r) / 2 · ∏_{tips} w(d_i) · g(T) ∏_{branchings} λ(x_j) g(x_j)` when the
nodes are below the origin `T`, and `0` otherwise. -/
theorem saDensOf_eq_ite {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hv : ∀ i, 0 ≤ psiF (d i) * (1 - rem) / 2) (hw : ∀ i, 0 ≤ saTipOf psiF p0 g rho rem (d i))
    (hg : 0 ≤ g T) (hF : ∀ x, 0 < x → 0 ≤ lamF x * g x) :
    saDensOf lamF psiF p0 g rho rem T d (OrientedSATree.forget ⟨toOriented t, hl⟩)
      = if ∀ h ∈ nodeHeights t, h < T then
          ENNReal.ofReal (((ancestorAges t).map fun y => psiF y * (1 - rem) / 2).prod
            * ((tipAges t).map (saTipOf psiF p0 g rho rem)).prod
            * (g T * ((branchHeights t).map fun h => lamF h * g h).prod)) else 0 := by
  classical
  obtain ⟨hd, -, hmono, hperm, hpar, hdens⟩ := exists_ranked_forget hl hdist hage
  have hpos := nodeHeights_pos hl.2
  show rankTreeDens (fun τ x => saTaxaOf psiF p0 g rho rem d (ancestors (toOriented t))
    * saHeightsOf lamF g T (ancestors (toOriented t)) τ x)
    (OrientedSATree.forget ⟨toOriented t, hl⟩).2 = _
  rw [hdens, saTaxaOf_eq hl hage hv hw]
  set x := rankHeights (OrientedSATree.forget ⟨toOriented t, hl⟩).2.toGen (Fintype.card ι - 1)
  have hxmem : ∀ j, x j ∈ nodeHeights t := fun j => hperm.mem_iff.1 (List.mem_ofFn.2 ⟨j, rfl⟩)
  have hprod := prod_map_ite_zero_of_mem (f := fun h => lamF h * g h)
    (fun h hh => hF h (branchHeights_pos hl.2 h hh)) (hperm.trans (nodeHeights_perm t))
    (hperm.nodup_iff.2 (nodup_nodeHeights hdist))
  rw [List.map_ofFn, List.prod_ofFn] at hprod
  unfold saHeightsOf
  by_cases hT : ∀ h ∈ nodeHeights t, h < T
  · have hx : x ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _ :=
      ⟨fun j => hT _ (hxmem j), hmono, fun j => hpos _ (hxmem j)⟩
    rw [ite_eq_left hT, Set.indicator_of_mem hx,
      ENNReal.ofReal_mul (taxaFactorOf_nonneg hl hage hv hw), ENNReal.ofReal_mul hg, ← hprod]
    simp only [mem_image_parentRank_iff hage hmono hpar, Function.comp_apply]
  · have hx : x ∉ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _ := fun h =>
      hT fun y hy => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (hperm.mem_iff.2 hy)
        exact h.1 j
    rw [ite_eq_right hT, Set.indicator_of_notMem hx, mul_zero]

/-- **The library's density given the root age at the program's tree, for functions of age**: for a
legal tree on two or more taxa, every age below the root, `saRootTreeDensOf` at the sampled-ancestor
tree it forgets to is `∏_{ancestors} ψ(d_a) (1 - r) / 2 · ∏_{tips} w(d_i) · ∏ λ(x_j) g(x_j)`, the
last product over the branchings below the root. -/
theorem saRootTreeDensOf_eq (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hdR : ∀ i, d i < height t)
    (hv : ∀ i, 0 ≤ psiF (d i) * (1 - rem) / 2) (hw : ∀ i, 0 ≤ saTipOf psiF p0 g rho rem (d i))
    (hF : ∀ x, 0 < x → 0 ≤ lamF x * g x) :
    saRootTreeDensOf lamF psiF p0 g rho rem d (OrientedSATree.forget ⟨toOriented t, hl⟩)
      = ENNReal.ofReal (((ancestorAges t).map fun y => psiF y * (1 - rem) / 2).prod
          * ((tipAges t).map (saTipOf psiF p0 g rho rem)).prod
          * (((branchHeights t).tail).map fun h => lamF h * g h).prod) := by
  classical
  obtain ⟨hd, -, hmono, hperm, hpar, hdens⟩ := exists_ranked_forget hl hdist hage
  show rankTreeDens (fun τ x => saTaxaOf psiF p0 g rho rem d (ancestors (toOriented t))
    * saRootHOf lamF g (ancestors (toOriented t)) τ x)
    (OrientedSATree.forget ⟨toOriented t, hl⟩).2 = _
  rw [hdens, saTaxaOf_eq hl hage hv hw]
  set x := rankHeights (OrientedSATree.forget ⟨toOriented t, hl⟩).2.toGen (Fintype.card ι - 1)
  have hx : x ∈ posIncr (Fintype.card ι - 1) := ⟨hmono, fun j =>
    nodeHeights_pos hl.2 _ (hperm.mem_iff.1 (List.mem_ofFn.2 ⟨j, rfl⟩))⟩
  have hlow : StrictMono (lowerHeights x) := fun i j hij => hmono hij
  have hprod := prod_map_ite_zero_of_mem (f := fun h => lamF h * g h)
    (fun h hh => hF h (branchHeights_pos hl.2 h (List.mem_of_mem_tail hh)))
    (rootHeights_of_perm hn hl hage hdR hmono hperm).2 (List.nodup_ofFn.2 hlow.injective)
  rw [List.map_ofFn, List.prod_ofFn] at hprod
  unfold saRootHOf
  rw [Set.indicator_of_mem hx, ENNReal.ofReal_mul (taxaFactorOf_nonneg hl hage hv hw), ← hprod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj := mem_image_parentRank_iff hage hmono hpar ⟨j, by omega⟩
  simp only at hj
  simp only [hj, Function.comp_apply]
  rfl

end Generic

/-! ### Rates by epoch -/

variable {k : ℕ} {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho T : ℝ}

theorem epochPsi_half : (fun y => epochPsi psi c y * (1 - 0) / 2) = fun y => epochPsi psi c y / 2 :=
  funext fun y => by ring

/-- **The library's density with rates by epoch at the program's tree is the product of the tree's
factors**, the nodes below the origin `T`:
`∏_{ancestors} ψ(d_a) / 2 · ∏_{tips} w(d_i) · g(T) ∏_{branchings} λ(x_j) g(x_j)`. -/
theorem epochSaDens_eq (h : EpochRates lam mu psi c rho) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hT0 : 0 ≤ T)
    (hT : ∀ h ∈ nodeHeights t, h < T) :
    epochSaDens lam mu psi c rho 0 T d (OrientedSATree.forget ⟨toOriented t, hl⟩)
      = ENNReal.ofReal (((ancestorAges t).map fun y => epochPsi psi c y / 2).prod
          * ((tipAges t).map (saTipOf (epochPsi psi c) (epochP0 lam mu psi c rho)
              (epochG lam mu psi c rho) rho 0)).prod
          * (epochG lam mu psi c rho T
            * ((branchHeights t).map fun h =>
                epochLam lam c h * epochG lam mu psi c rho h).prod)) := by
  rw [epochSaDens, saDensOf_eq_ite (lamF := epochLam lam c) (psiF := epochPsi psi c)
    (p0 := epochP0 lam mu psi c rho) (g := epochG lam mu psi c rho) hl hdist hage
    (fun i => by linarith [show 0 < epochPsi psi c (d i) from h.psi_pos _])
    (fun i => epochSaTip_nonneg h le_rfl (hd0 i)) (epochG_pos h hT0).le
    (fun x hx => (mul_pos (h.lam_pos _) (epochG_pos h hx.le)).le), ite_eq_left hT, epochPsi_half]

/-- **The library's density with rates by epoch given the root age, at the program's tree**:
`∏_{ancestors} ψ(d_a) / 2 · ∏_{tips} w(d_i) · ∏ λ(x_j) g(x_j)`, the last product over the branchings
below the root. -/
theorem epochSaRootTreeDens_eq (h : EpochRates lam mu psi c rho) (hn : 2 ≤ Fintype.card ι)
    {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < height t) :
    epochSaRootTreeDens lam mu psi c rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
      = ENNReal.ofReal (((ancestorAges t).map fun y => epochPsi psi c y / 2).prod
          * ((tipAges t).map (saTipOf (epochPsi psi c) (epochP0 lam mu psi c rho)
              (epochG lam mu psi c rho) rho 0)).prod
          * (((branchHeights t).tail).map fun h =>
              epochLam lam c h * epochG lam mu psi c rho h).prod) := by
  rw [epochSaRootTreeDens, saRootTreeDensOf_eq (lamF := epochLam lam c) (psiF := epochPsi psi c)
    (p0 := epochP0 lam mu psi c rho) (g := epochG lam mu psi c rho)
    hn hl hdist hage hdR
    (fun i => by linarith [show 0 < epochPsi psi c (d i) from h.psi_pos _])
    (fun i => epochSaTip_nonneg h le_rfl (hd0 i))
    (fun x hx => (mul_pos (h.lam_pos _) (epochG_pos h hx.le)).le), epochPsi_half]

/-- The exponential of the program's sums over the taxa and over some of the branchings, `B`. -/
theorem exp_epochTaxa_heights (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {t : HTree ℝ ι}
    {d : ι → ℝ} (hs : SAForm (toOriented t)) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) {B : List ℝ} (hB : ∀ h ∈ B, h ∈ branchHeights t) :
    Real.exp (logEpochFBDTaxa
          (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) rho t
        + logEpochBranchings
          (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) B
        - ((leafCount t - 1 : ℕ) : ℝ) * Real.log 2)
      = ((ancestorAges t).map fun y => epochPsi psi c y / 2).prod
          * ((tipAges t).map (saTipOf (epochPsi psi c) (epochP0 lam mu psi c rho)
              (epochG lam mu psi c rho) rho 0)).prod
          * (B.map fun h => epochLam lam c h * epochG lam mu psi c rho h).prod := by
  rw [← exp_sumL_three (v := fun y => epochPsi psi c y / 2)
    (w := saTipOf (epochPsi psi c) (epochP0 lam mu psi c rho) (epochG lam mu psi c rho) rho 0)
    (F := fun h => epochLam lam c h * epochG lam mu psi c rho h)
    (fun x _ => half_pos (h.psi_pos _)) (fun u hu => by
      obtain ⟨p, hp, rfl⟩ := tipAges_mem hu
      exact epochSaTip_pos h le_rfl (hage p hp ▸ hd0 p.1) fun e => absurd e hrho.ne')
    (fun x hx => mul_pos (h.lam_pos _) (epochG_pos h (branchHeights_pos hs x (hB x hx)).le))]
  congr 1
  unfold logEpochFBDTaxa logEpochBranchings
  simp only [epochFbdPsi_eq h, epochFbdTip_eq h, epochFbdLam_eq h, epochFbdG_eq h, Nat.cast_ofNat,
    show ∀ x : ℝ, ExpLog.log x = Real.log x from fun _ => rfl,
    show ∀ n : ℕ, (ExpLog.ofNat n : ℝ) = (n : ℝ) from fun _ => rfl]
  ring

/-- **The exponential of the program's sum is the product of the tree's factors**: the log-density
given the origin plus the log of its normaliser. -/
theorem exp_logEpochFBDOrigin (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {t : HTree ℝ ι}
    {d : ι → ℝ} (hs : SAForm (toOriented t)) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hT0 : 0 ≤ T) :
    Real.exp (logEpochFBDOriginAges (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c)
          rho T t
        + logEpochFBDOriginNorm (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c)
          rho T t)
      = ((ancestorAges t).map fun y => epochPsi psi c y / 2).prod
          * ((tipAges t).map (saTipOf (epochPsi psi c) (epochP0 lam mu psi c rho)
              (epochG lam mu psi c rho) rho 0)).prod
          * (epochG lam mu psi c rho T
            * ((branchHeights t).map fun h =>
                epochLam lam c h * epochG lam mu psi c rho h).prod) := by
  have hg := epochG_pos h hT0
  rw [mul_left_comm, ← exp_epochTaxa_heights h hrho hs hage hd0 fun _ h => h]
  nth_rewrite 1 [← Real.exp_log hg]
  rw [← Real.exp_add]
  congr 1
  unfold logEpochFBDOriginAges logEpochFBDOriginNorm
  simp only [epochFbdG_eq h, Nat.cast_ofNat,
    show ∀ x : ℝ, ExpLog.log x = Real.log x from fun _ => rfl,
    show ∀ n : ℕ, (ExpLog.ofNat n : ℝ) = (n : ℝ) from fun _ => rfl]
  ring

/-- The log-density given the root age plus the log of its normaliser is the log of the product of
the tree's factors, the branchings those below the root. -/
theorem exp_logEpochFBDRoot (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {t : HTree ℝ ι}
    {d : ι → ℝ} (hs : SAForm (toOriented t)) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) :
    Real.exp (logEpochFBDRootAges (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho t
        + logEpochFBDRootNorm (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho t)
      = ((ancestorAges t).map fun y => epochPsi psi c y / 2).prod
          * ((tipAges t).map (saTipOf (epochPsi psi c) (epochP0 lam mu psi c rho)
              (epochG lam mu psi c rho) rho 0)).prod
          * (((branchHeights t).tail).map fun h =>
              epochLam lam c h * epochG lam mu psi c rho h).prod := by
  rw [← exp_epochTaxa_heights h hrho hs hage hd0 fun _ h => List.mem_of_mem_tail h]
  congr 1
  unfold logEpochFBDRootAges logEpochFBDRootNorm
  simp only [Nat.cast_ofNat, show ∀ n : ℕ, (ExpLog.ofNat n : ℝ) = (n : ℝ) from fun _ => rfl,
    show ∀ x : ℝ, ExpLog.log x = Real.log x from fun _ => rfl]
  ring

/-! ### The programs' densities -/

/-- **The program's density given the origin, with rates by epoch, is the library's**: for a legal
tree with sampled ancestors as zero-length leaves, distinct node heights, root below the origin `T`,
and leaf ages the ages `d` of the taxa, `exp (logEpochFBDOriginAges … T t)` is `epochSaDens` at the
sampled-ancestor tree it forgets to, divided by the mass `epochSaMeasure … univ`. -/
theorem epochFbdOriginAges_eq [Nonempty ι] (h : EpochRates lam mu psi c rho) (hrho : 0 < rho)
    {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T) (hT : height t < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDOriginAges (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho T t))
      = epochSaDens lam mu psi c rho 0 T d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / epochSaMeasure lam mu psi c rho 0 T d Set.univ := by
  have ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d := by
    rw [leafHeights_eq_map_tips hl.2 hage, hl.1]
  have hT0 : 0 ≤ T := (hd0 (Classical.arbitrary ι)).trans (hdT _).le
  rw [epochSaDens_eq h hl hdist hage hd0 hT0
      (fun x hx => (nodeHeights_le_height hl.2 x hx).trans_lt hT),
    ← epochFbdOriginNorm_eq h hrho ht hd0 hdT hinj hm,
    ← exp_logEpochFBDOrigin h hrho hl.2 hage hd0 hT0]
  exact ofReal_exp_div _ _

/-- **The program's density given the root age, with rates by epoch, is the library's**: for a legal
tree on two or more taxa with sampled ancestors as zero-length leaves, distinct node heights, leaf
ages the ages `d` of the taxa, all below the root, `exp (logEpochFBDRootAges … t)` is
`epochSaRootTreeDens` at the sampled-ancestor tree it forgets to, divided by the mass
`epochSaRootMeasure … univ`, the root age the height of the tree. -/
theorem epochFbdRootAges_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < height t)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDRootAges (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho t))
      = epochSaRootTreeDens lam mu psi c rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / epochSaRootMeasure lam mu psi c rho 0 d (height t) Set.univ := by
  have ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d := by
    rw [leafHeights_eq_map_tips hl.2 hage, hl.1]
  rw [epochSaRootTreeDens_eq h hn hl hdist hage hd0 hdR,
    ← epochFbdRootNorm_eq h hrho hn ht hd0 hdR hinj hm,
    ← exp_logEpochFBDRoot h hrho hl.2 hage hd0]
  exact ofReal_exp_div _ _

/-- **The program's value is the density of `epochSaPrior`** with respect to `saRef d`, at the
program's tree: the prior has the density `D = epochSaDens / epochSaMeasure univ`, and the program
gives `D` at the sampled-ancestor tree that `t` forgets to. -/
theorem epochFbdOriginAges_density [Nonempty ι] (h : EpochRates lam mu psi c rho) (hrho : 0 < rho)
    {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ∃ D : SATree ι → ℝ≥0∞, epochSaPrior lam mu psi c rho 0 T d = (saRef d).withDensity D ∧
      ∀ (t : HTree ℝ ι) (hl : Legal (toOriented t)), (toOriented t).DistinctHeights →
        (∀ p ∈ leafPairs t, d p.1 = p.2) → height t < T →
        D (OrientedSATree.forget ⟨toOriented t, hl⟩)
          = ENNReal.ofReal (Real.exp (logEpochFBDOriginAges (List.ofFn lam) (List.ofFn mu)
              (List.ofFn psi) (List.ofFn c) rho T t)) :=
  ⟨_, epochSaPrior_eq_withDensity lam mu psi c rho 0 T d, fun _ hl hdist hage hT =>
    (epochFbdOriginAges_eq h hrho hl hdist hage hd0 hdT hT hinj hm).symm⟩

/-- **The program's value is the density of `epochSaRootPrior`** with respect to `saRootRef d R`, at
the program's tree, for the trees of height `R`. -/
theorem epochFbdRootAges_density [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {d : ι → ℝ} {R : ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < R) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ∃ D : SATree ι → ℝ≥0∞, epochSaRootPrior lam mu psi c rho 0 d R = (saRootRef d R).withDensity D ∧
      ∀ (t : HTree ℝ ι) (hl : Legal (toOriented t)), (toOriented t).DistinctHeights →
        (∀ p ∈ leafPairs t, d p.1 = p.2) → height t = R →
        D (OrientedSATree.forget ⟨toOriented t, hl⟩)
          = ENNReal.ofReal (Real.exp (logEpochFBDRootAges (List.ofFn lam) (List.ofFn mu)
              (List.ofFn psi) (List.ofFn c) rho t)) :=
  ⟨_, epochSaRootPrior_eq_withDensity lam mu psi c rho 0 d R, fun _ hl hdist hage hR => by
    subst hR
    exact (epochFbdRootAges_eq hn h hrho hl hdist hage hd0 hdR hinj hm).symm⟩

end Main

end HTree

end PhyloLean
