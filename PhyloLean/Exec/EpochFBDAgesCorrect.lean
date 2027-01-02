import PhyloLean.Exec.EpochFBDAges
import PhyloLean.Exec.EpochFBDTreeCorrect
import PhyloLean.BirthDeath.Forward.EpochFBDAgesNorm

/-!
# The program for the fossilized birth-death density with rates by epoch and no origin is correct

Over the real numbers `logEpochFBDAges` (`Exec/EpochFBDAges`) is the log-density of
`epochFbdAgesLaw`, the fossilized birth-death law with rates constant within epochs given the taxa
and the ages, the origin integrated out, with respect to `saRef d`; and `logEpochFBDAgesNorm` is the
log of its normaliser. As in `Exec/EpochFBDCorrect` the program takes the lists of the library's
vectors, and rounding is not covered.

**The normaliser.** The program's recursion over the table of the epochs is the sum over the epochs
`epochAgesSum` (`epochFbdSum_eq`), its polynomial is the library's (`polyOf_epochTreePoly`) and its
age `a` is the oldest age, so the value is that of `epochFbdAgesNorm_eq_rec`.

**The density.** At the program's tree `epochSaDens T d` is the product of the factors of the tree
times `g(T)` for an origin `T` above the tree, and `0` for one below it (`saDensOf_eq_ite`). So its
integral over the origin is the product times `∫_R^∞ g = epochGTail R`, `R` the height of the tree
(`epochFbdAgesDens_eq`), and the program computes this tail integral (`epochFbdGTail_eq`).

| Theorem | Statement |
|---|---|
| `epochFbdGTail_eq` | the program's tail integral is `epochGTail` |
| `epochFbdSum_eq` | the program's sum over the epochs is `epochAgesSum` |
| `epochFbdAgesNorm_eq` | **`exp (logEpochFBDAgesNorm … t)` is the normaliser `epochFbdAgesNorm … d`** |
| `epochFbdAgesDens_eq` | the library's density at the tree, before normalising |
| `exp_logEpochFBDAges` | density times normaliser is that product |
| `epochFbdAges_eq` | **the program's density is the library's** |
| `epochFbdAges_density` | that is the density of `epochFbdAgesLaw` against `saRef d` |

Hypotheses of the main theorems: `EpochRates` (positive rates, positive increasing change times,
`0 ≤ ρ ≤ 1`), `0 < ρ`, two or more taxa, distinct node heights, ages `≥ 0`, distinct fossil ages and
a sample at the present.
-/

open MeasureTheory Polynomial
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

/-! ### The tail integral and the sum over the epochs -/

section Table

variable {k : ℕ} {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho : ℝ}

theorem maxA_eq (a b : ℝ) : maxA a b = max a b := by
  show (if decide (a ≤ b) = true then b else a) = max a b
  by_cases h : a ≤ b
  · rw [ite_eq_left (decide_eq_true h), max_eq_right h]
  · rw [ite_eq_right (by simpa using h), max_eq_left (not_le.1 h).le]

theorem rowGTail_eq (h : EpochRates lam mu psi c rho) (j : Fin (k + 1)) (s : ℝ) :
    rowGTail (epochRowOf lam mu psi c rho j) s = epochWt lam mu psi c rho j *
      bdsGTail (lam j) (mu j) (psi j) (epochRho lam mu psi c rho j) s :=
  congrArg (_ * ·) (fbdGTail_eq (h.lam_pos _) (h.psi_pos _) _)

/-- The program's `q_j` is the library's. -/
theorem epochRest_drop (h : EpochRates lam mu psi c rho) : ∀ (n j : ℕ) (hj : j + n = k),
    epochRest (epochRowOf lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn (epochRowOf lam mu psi c rho)).drop (j + 1))
      = epochGRest lam mu psi c rho ⟨j, by omega⟩
  | 0, j, hj => by
    rw [drop_ofFn_nil (by omega)]
    have e : (⟨j, by omega⟩ : Fin (k + 1)) = Fin.last k :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    rw [e, epochGRest_last]
    rfl
  | n + 1, j, hj => by
    have hk' : j < k := by omega
    have ih := epochRest_drop h n (j + 1) (by omega)
    have e := epochGRest_castSucc lam mu psi c rho ⟨j, hk'⟩
    rw [drop_ofFn_cons (by omega : j + 1 < k + 1)]
    show epochRest _ _ + rowGTail _ 0 - rowGTail _ _ = _
    rw [ih, rowGTail_eq h, rowGTail_eq h]
    exact e.symm

/-- From a row at or before the epoch of `t`, the program computes the tail integral at `t`. -/
theorem epochTailAt_drop (h : EpochRates lam mu psi c rho) (t : ℝ) : ∀ (n j : ℕ) (hj : j + n = k),
    j ≤ (epoch c t : ℕ) →
    epochTailAt t (epochRowOf lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn (epochRowOf lam mu psi c rho)).drop (j + 1))
      = epochGTail lam mu psi c rho t
  | 0, j, hj, hle => by
    have h2 := (epoch c t).2
    have e : epoch c t = ⟨j, by omega⟩ := Fin.ext (by simp only; omega)
    have h3 := epochRest_drop h 0 j hj
    rw [drop_ofFn_nil (by omega)] at h3 ⊢
    show rowGTail _ _ + epochRest _ [] = _
    rw [h3, rowGTail_eq h, epochGTail, e]
    rfl
  | n + 1, j, hj, hle => by
    have hk' : j < k := by omega
    have hiff := le_iff_lt_epoch (t := t) h.strictMono ⟨j, hk'⟩
    have h3 := epochRest_drop h (n + 1) j hj
    rw [drop_ofFn_cons (by omega : j + 1 < k + 1)] at h3 ⊢
    show (if decide (c ⟨j, hk'⟩ ≤ t) = true then _ else _) = _
    by_cases hc : c ⟨j, hk'⟩ ≤ t
    · rw [ite_eq_left (decide_eq_true hc)]
      exact epochTailAt_drop h t n (j + 1) (by omega) (hiff.1 hc)
    · rw [ite_eq_right (by simpa using hc)]
      have h1 : ¬ j < (epoch c t : ℕ) := fun h' => hc (hiff.2 h')
      have e : epoch c t = ⟨j, by omega⟩ := Fin.ext (by simp only; omega)
      rw [h3, rowGTail_eq h, epochGTail, e]
      rfl

theorem ofFn_epochRowOf_eq_cons : List.ofFn (epochRowOf lam mu psi c rho)
    = epochRowOf lam mu psi c rho ⟨0, by omega⟩
      :: (List.ofFn (epochRowOf lam mu psi c rho)).drop (0 + 1) := by
  rw [← drop_ofFn_cons, List.drop_zero]

/-- **The program's tail integral is the library's**, at every age. -/
theorem epochFbdGTail_eq (h : EpochRates lam mu psi c rho) (t : ℝ) :
    epochFbdGTail (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) t
      = epochGTail lam mu psi c rho t := by
  rw [epochRows_ofFn h, ofFn_epochRowOf_eq_cons]
  exact epochTailAt_drop h t k 0 (by omega) (Nat.zero_le _)

/-- The term of the epoch `i` in the sum over the epochs, `0` from the oldest epoch on. -/
noncomputable def pieceTerm (lam : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (u : ℝ → ℝ) (P : ℝ[X]) (a : ℝ)
    (i : ℕ) : ℝ :=
  if hi : i < k then (P.eval (u (max a (c ⟨i, hi⟩)))
    - P.eval (u (max a (epochStart c (Fin.castSucc ⟨i, hi⟩))))) / lam (Fin.castSucc ⟨i, hi⟩) else 0

/-- The program's sum from the epoch `j` backwards. -/
theorem epochPieces_drop (h : EpochRates lam mu psi c rho) (u : ℝ → ℝ) (p : List ℝ) (a : ℝ) :
    ∀ (n j : ℕ) (hj : j + n = k),
    epochPieces u p a (epochRowOf lam mu psi c rho ⟨j, by omega⟩)
        ((List.ofFn (epochRowOf lam mu psi c rho)).drop (j + 1))
      = ∑ i ∈ Finset.Ico j k, pieceTerm lam c u (polyOf p) a i
        + ((polyOf p).eval (epochUInf lam mu psi c rho)
          - (polyOf p).eval (u (max a (epochStart c (Fin.last k))))) / lam (Fin.last k)
  | 0, j, hj => by
    have e : (⟨j, by omega⟩ : Fin (k + 1)) = Fin.last k :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    rw [drop_ofFn_nil (by omega), e, Finset.Ico_eq_empty (by omega), Finset.sum_empty, zero_add,
      eval_polyOf, eval_polyOf, ← maxA_eq, epochUInf,
      ← fbdGTail_eq (h.lam_pos (Fin.last k)) (h.psi_pos (Fin.last k))]
    rfl
  | n + 1, j, hj => by
    have hk' : j < k := by omega
    have ih := epochPieces_drop h u p a n (j + 1) (by omega)
    have hp : pieceTerm lam c u (polyOf p) a j
        = (polyEval (u (maxA a (c ⟨j, hk'⟩))) p
          - polyEval (u (maxA a (epochStart c (Fin.castSucc ⟨j, hk'⟩)))) p)
            / lam (Fin.castSucc ⟨j, hk'⟩) := by
      rw [pieceTerm, dite_eq_left hk', eval_polyOf, eval_polyOf, maxA_eq, maxA_eq]
    rw [drop_ofFn_cons (by omega : j + 1 < k + 1), Finset.sum_eq_sum_Ico_succ_bot hk',
      add_assoc (pieceTerm lam c u (polyOf p) a j), ← ih, hp]
    rfl

/-- **The program's sum over the epochs is the library's.** -/
theorem epochFbdSum_eq (h : EpochRates lam mu psi c rho) (a : ℝ) (p : List ℝ) :
    epochFbdSum (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) a p
      = epochAgesSum lam mu psi c rho a (polyOf p) := by
  have hu : epochFbdU (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho)
      = epochU lam mu psi c rho := funext (epochFbdU_eq h)
  have h1 : epochFbdSum
      (epochRows (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho) a p
      = epochPieces (epochU lam mu psi c rho) p a (epochRowOf lam mu psi c rho ⟨0, by omega⟩)
        ((List.ofFn (epochRowOf lam mu psi c rho)).drop (0 + 1)) := by
    rw [← hu, epochRows_ofFn h]
    nth_rewrite 1 [ofFn_epochRowOf_eq_cons]
    rw [epochFbdSum, ← ofFn_epochRowOf_eq_cons]
  rw [h1, epochPieces_drop h _ p a k 0 (by omega), ← Finset.range_eq_Ico, Finset.sum_range,
    epochAgesSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pieceTerm, dite_eq_left i.2]

end Table

/-! ### The normaliser -/

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {k : ℕ} {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho : ℝ}

/-- **The program's normaliser is the library's**: for a tree whose leaf ages are the ages `d` of
the taxa, `exp (logEpochFBDAgesNorm … t)` is the mass `epochFbdAgesNorm … d` of
`epochFbdAgesMeasure … d`. -/
theorem epochFbdAgesNorm_eq [Nonempty ι] (h : EpochRates lam mu psi c rho) (hrho : 0 < rho)
    {t : HTree ℝ ι} {d : ι → ℝ} (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d)
    (hd0 : ∀ i, 0 ≤ d i) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDAgesNorm (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho t))
      = epochFbdAgesNorm lam mu psi c rho 0 d := by
  have hrec := epochFbdAgesNorm_eq_rec h le_rfl zero_le_one hd0 hinj hm
  have hpos := epochFbdAgesNorm_pos h le_rfl hd0 fun e => absurd e hrho.ne'
  rw [hrec, ENNReal.ofReal_pos] at hpos
  rw [hrec]
  congr 1
  unfold epochFbdAgesRec at hpos ⊢
  set E := epochAgesSum lam mu psi c rho ((fossilAges d).getLastD 0)
    (agesPolyOf (epochPsi psi c) (epochP0 lam mu psi c rho) (epochG lam mu psi c rho)
      (epochU lam mu psi c rho) rho 0 (extantNum d) (fossilAges d)) with hE
  have hEpos : 0 < E := by
    by_contra h'
    have : E / 2 ^ (Fintype.card ι - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.1 h') (by positivity)
    linarith
  unfold logEpochFBDAgesNorm epochTreeSum oldestAge
  simp only
  rw [epochFbdSum_eq h, polyOf_epochTreePoly h ht, fossilAgesL_eq ht, ← hE,
    leafCount_eq_card_of_ages ht, expLog_ofNat_two]
  show Real.exp (Real.log _ - ((Fintype.card ι - 1 : ℕ) : ℝ) * Real.log 2) = _
  rw [Real.exp_sub, Real.exp_log hEpos, Real.exp_nat_mul, Real.exp_log two_pos]

/-! ### The density at the tree -/

/-- **The library's density with the origin integrated out, at the program's tree**:
`∏_{ancestors} ψ(d_a) / 2 · ∏_{tips} w(d_i) · ∏_{branchings} λ(x_j) g(x_j) · Ḡ(R)`, `R` the height
of the tree. -/
theorem epochFbdAgesDens_eq (h : EpochRates lam mu psi c rho) (hn : 2 ≤ Fintype.card ι)
    {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i ≤ height t) :
    epochFbdAgesDens lam mu psi c rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
      = ENNReal.ofReal (((ancestorAges t).map fun y => epochPsi psi c y / 2).prod
          * ((tipAges t).map (saTipOf (epochPsi psi c) (epochP0 lam mu psi c rho)
              (epochG lam mu psi c rho) rho 0)).prod
          * ((branchHeights t).map fun h => epochLam lam c h * epochG lam mu psi c rho h).prod
          * epochGTail lam mu psi c rho (height t)) := by
  have hRmem := height_mem_nodeHeights hn hl
  have hR0 : 0 < height t := nodeHeights_pos hl.2 _ hRmem
  have hcond : ∀ T, (∀ h ∈ nodeHeights t, h < T) ↔ height t < T := fun T =>
    ⟨fun h => h _ hRmem, fun h x hx => (nodeHeights_le_height hl.2 x hx).trans_lt h⟩
  set K := ((ancestorAges t).map fun y => epochPsi psi c y / 2).prod
      * ((tipAges t).map (saTipOf (epochPsi psi c) (epochP0 lam mu psi c rho)
          (epochG lam mu psi c rho) rho 0)).prod
      * ((branchHeights t).map fun h => epochLam lam c h * epochG lam mu psi c rho h).prod with hK
  have hint : ∀ T ∈ Set.Ioi (0 : ℝ), (originsAbove d).indicator
        (fun T => epochSaDens lam mu psi c rho 0 T d
          (OrientedSATree.forget ⟨toOriented t, hl⟩)) T
      = (Set.Ioi (height t)).indicator
        (fun T => ENNReal.ofReal (epochG lam mu psi c rho T) * ENNReal.ofReal K) T := by
    intro T hT0
    have hg := epochG_pos h (Set.mem_Ioi.1 hT0).le
    by_cases hT : height t < T
    · have hmem : T ∈ originsAbove d := by
        simp only [originsAbove, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
          forall_true_left]
        exact fun i => ⟨hd0 i, ((hdR i).trans_lt hT).le⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ioi.2 hT),
        epochSaDens_eq h hl hdist hage hd0 (Set.mem_Ioi.1 hT0).le ((hcond T).2 hT),
        ← ENNReal.ofReal_mul hg.le]
      congr 1
      rw [hK]; ring
    · rw [Set.indicator_of_notMem (s := Set.Ioi (height t)) (fun h => hT (Set.mem_Ioi.1 h))]
      by_cases hmem : T ∈ originsAbove d
      · rw [Set.indicator_of_mem hmem, epochSaDens, saDensOf_eq_ite (lamF := epochLam lam c)
          (psiF := epochPsi psi c) (p0 := epochP0 lam mu psi c rho)
          (g := epochG lam mu psi c rho) hl hdist hage
          (fun i => by linarith [show 0 < epochPsi psi c (d i) from h.psi_pos _])
          (fun i => epochSaTip_nonneg h le_rfl (hd0 i)) hg.le
          (fun x hx => (mul_pos (h.lam_pos _) (epochG_pos h hx.le)).le),
          ite_eq_right (mt (hcond T).1 hT)]
      · rw [Set.indicator_of_notMem hmem]
  have hsub : Set.Ioi (height t) ∩ Set.Ioi 0 = Set.Ioi (height t) :=
    Set.inter_eq_left.2 fun T hT => Set.mem_Ioi.2 (hR0.trans (Set.mem_Ioi.1 hT))
  have hmeas : Measurable fun T => ENNReal.ofReal (epochG lam mu psi c rho T) :=
    ENNReal.measurable_ofReal.comp (measurable_epochG lam mu psi c rho)
  rw [epochFbdAgesDens_apply, setLIntegral_congr_fun measurableSet_Ioi hint,
    lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hsub,
    lintegral_mul_const _ hmeas, lintegral_epochG_Ioi h hR0.le,
    ← ENNReal.ofReal_mul (epochGTail_pos h hR0.le).le, mul_comm]

/-- **The exponential of the program's sum is the product of the tree's factors**: the log-density
plus the log of its normaliser. -/
theorem exp_logEpochFBDAges (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {t : HTree ℝ ι}
    {d : ι → ℝ} (hs : OrientedTimeTree.SAForm (toOriented t))
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hR0 : 0 ≤ height t) :
    Real.exp (logEpochFBDAges (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho t
        + logEpochFBDAgesNorm (List.ofFn lam) (List.ofFn mu) (List.ofFn psi) (List.ofFn c) rho t)
      = ((ancestorAges t).map fun y => epochPsi psi c y / 2).prod
          * ((tipAges t).map (saTipOf (epochPsi psi c) (epochP0 lam mu psi c rho)
              (epochG lam mu psi c rho) rho 0)).prod
          * ((branchHeights t).map fun h => epochLam lam c h * epochG lam mu psi c rho h).prod
          * epochGTail lam mu psi c rho (height t) := by
  have hG := epochGTail_pos h hR0
  rw [← exp_epochTaxa_heights h hrho hs hage hd0 fun _ h => h]
  nth_rewrite 1 [← Real.exp_log hG]
  rw [← Real.exp_add]
  congr 1
  unfold logEpochFBDAges logEpochFBDAgesNorm
  simp only [epochFbdGTail_eq h, Nat.cast_ofNat,
    show ∀ x : ℝ, ExpLog.log x = Real.log x from fun _ => rfl,
    show ∀ n : ℕ, (ExpLog.ofNat n : ℝ) = (n : ℝ) from fun _ => rfl]
  ring

/-- **The program's density with rates by epoch and the origin integrated out is the library's**:
for a legal tree on two or more taxa with sampled ancestors as zero-length leaves, distinct node
heights, and leaf ages the ages `d` of the taxa, `exp (logEpochFBDAges … t)` is `epochFbdAgesDens`
at the sampled-ancestor tree it forgets to, divided by the normaliser `epochFbdAgesNorm … d`. -/
theorem epochFbdAges_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (h : EpochRates lam mu psi c rho)
    (hrho : 0 < rho) {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i ≤ height t)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logEpochFBDAges (List.ofFn lam) (List.ofFn mu) (List.ofFn psi)
        (List.ofFn c) rho t))
      = epochFbdAgesDens lam mu psi c rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / epochFbdAgesNorm lam mu psi c rho 0 d := by
  have ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d := by
    rw [leafHeights_eq_map_tips hl.2 hage, hl.1]
  have hR0 : 0 ≤ height t := (nodeHeights_pos hl.2 _ (height_mem_nodeHeights hn hl)).le
  rw [epochFbdAgesDens_eq h hn hl hdist hage hd0 hdR, ← epochFbdAgesNorm_eq h hrho ht hd0 hinj hm,
    ← exp_logEpochFBDAges h hrho hl.2 hage hd0 hR0]
  exact ofReal_exp_div _ _

/-- **The program's value is the density of `epochFbdAgesLaw`** with respect to `saRef d`, at the
program's tree: the law has the density `D = epochFbdAgesDens / epochFbdAgesNorm`, and the program
gives `D` at the sampled-ancestor tree that `t` forgets to. -/
theorem epochFbdAges_density [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (h : EpochRates lam mu psi c rho) (hrho : 0 < rho) {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ∃ D : SATree ι → ℝ≥0∞, epochFbdAgesLaw lam mu psi c rho 0 d = (saRef d).withDensity D ∧
      ∀ (t : HTree ℝ ι) (hl : Legal (toOriented t)), (toOriented t).DistinctHeights →
        (∀ p ∈ leafPairs t, d p.1 = p.2) → (∀ i, d i ≤ height t) →
        D (OrientedSATree.forget ⟨toOriented t, hl⟩)
          = ENNReal.ofReal (Real.exp (logEpochFBDAges (List.ofFn lam) (List.ofFn mu)
              (List.ofFn psi) (List.ofFn c) rho t)) :=
  ⟨_, epochFbdAgesLaw_eq_withDensity lam mu psi c rho 0 d, fun t hl hdist hage hdR => by
    rw [epochFbdAges_eq hn h hrho hl hdist hage hd0 hdR hinj hm, Pi.smul_apply, smul_eq_mul,
      ENNReal.div_eq_inv_mul]⟩

end HTree

end PhyloLean
