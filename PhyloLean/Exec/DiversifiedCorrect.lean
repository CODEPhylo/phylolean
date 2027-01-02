import PhyloLean.Exec.Diversified
import PhyloLean.Exec.BDStableCorrect
import PhyloLean.Exec.EpochBDCorrect
import PhyloLean.BirthDeath.Diversified

/-!
# The programs of `Exec/Diversified.lean` compute the densities under diversified sampling

Over `ℝ`, for the birth-death priors under diversified sampling `bdDivPrior`, `bdDivRootPrior` and
`bdDivTaxaPrior` of `BirthDeath/Diversified.lean`. The same code runs over `Float`; rounding is not
covered.

| Theorem | Statement |
|---|---|
| `divConst_eq` | the constant `a! / ((m - n)! R)` |
| `bdDivDens_eq` | **`logBDDivOriginS` is the log-density given the origin** |
| `bdDivRootDens_eq` | **`logBDDivRootS`: the heights below the root, given the root age** |
| `bdDivTaxaDens_eq` | **`logBDDivTaxaS` is the log-density given the numbers of species and of taxa** |

Hypotheses: a positive birth rate and any death rate; `2 ≤ n ≤ m`; a well-formed tree on all the
taxa with distinct positive node heights, below the origin when it is given. The programs do not
check them.
-/

open MeasureTheory
open scoped ENNReal Nat

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

namespace HTree

theorem logFactFrom_eq (q k : ℕ) :
    (logFactFrom q k : ℝ) = Real.log (((q + k)! : ℝ) / (q ! : ℝ)) := by
  induction k with
  | zero =>
    have : (q ! : ℝ) ≠ 0 := by positivity
    simp [logFactFrom, sumL, div_self this]
  | succ k ih =>
    unfold logFactFrom at *
    rw [sumL_eq] at *
    rw [List.range_succ, List.map_append, List.sum_append, ih, ← add_assoc, Nat.factorial_succ,
      Nat.cast_mul, mul_div_assoc, Real.log_mul (by positivity) (by positivity)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    show _ + Real.log ((q + k + 1 : ℕ) : ℝ) = _
    ring

theorem exp_logDivConst (n q k : ℕ) :
    Real.exp (logDivConst n q k)
      = ((q + k)! : ℝ) / (q ! : ℝ) * (2 ^ (n - 1) / ((n ! : ℝ) * ((n - 1)! : ℝ))) := by
  rw [logDivConst, logFactFrom_eq, logFact_eq, logFact_eq, expLog_ofNat_two, expLog_log,
    expLog_ofNat, ← Real.log_pow, Real.exp_sub, Real.exp_sub, Real.exp_add,
    Real.exp_log (by positivity), Real.exp_log (by positivity), Real.exp_log (by positivity),
    Real.exp_log (by positivity)]
  field_simp

section Dens

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b d : ℝ} {m : ℕ} {t : HTree ℝ ι}

/-- The constant of the three laws: `a! / ((m - n)! R) = a!/(m - n)! · 2^(n-1) / (n! (n - 1)!)`. -/
theorem divConst_eq (hn : 1 ≤ Fintype.card ι) {a k : ℕ} (ha : a = m - Fintype.card ι + k) :
    divConst ι a m
      = ENNReal.ofReal (Real.exp (logDivConst (Fintype.card ι) (m - Fintype.card ι) k)) := by
  have hc : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
  have hmul := OrientedRankedTree.card_rankedTrees_mul (ι := ι) hc
  have hR : (0 : ℝ) < Fintype.card (RankedTrees ι) := by
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
    exact_mod_cast Fintype.card_pos
  rw [← hc] at hmul
  have hmul' : (2 : ℝ) ^ (Fintype.card ι - 1) * Fintype.card (RankedTrees ι)
      = (Fintype.card ι)! * (Fintype.card ι - 1)! := by exact_mod_cast hmul
  rw [exp_logDivConst, ← ha, ← hmul', divConst, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast (m - Fintype.card ι)!,
    ← ENNReal.ofReal_natCast (Fintype.card (RankedTrees ι)),
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_div_of_pos hR]
  congr 1
  field_simp

private theorem hρ (hb : 0 < b) : 0 < 1 * b := by simpa using hb

private theorem dW_pos (hb : 0 < b) {h : ℝ} (hh : 0 ≤ h) :
    0 < bdF' b d 1 h / bdF b d 1 h ^ 2 := by
  have := bdF_pos (d := d) (hρ hb) hh
  unfold bdF'
  positivity

private theorem exp_dW (hb : 0 < b) {h : ℝ} (hh : 0 ≤ h) :
    Real.exp (logBDdWS b d 1 h) = bdF' b d 1 h / bdF b d 1 h ^ 2 := by
  have hF := bdF_pos (d := d) (hρ hb) hh
  rw [logBDdWS_eq (hρ hb) hh, Real.exp_sub, Real.exp_add, Real.exp_log hF,
    Real.exp_log (by positivity), bdF', sq]

private theorem headD_ofFn {k : ℕ} (x : Fin k → ℝ) (R : ℝ) :
    (List.ofFn x).headD R = lowHeight R x := by
  unfold lowHeight
  cases k with
  | zero => simp
  | succ k => simp [List.ofFn_succ]

private theorem exp_pow_quot {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (q : ℕ) :
    Real.exp ((ExpLog.ofNat q : ℝ) * (Real.log u - Real.log v)) = (u / v) ^ q := by
  rw [expLog_ofNat, ← Real.log_div hu.ne' hv.ne', ← Real.log_pow, Real.exp_log (by positivity)]

/-- The factors of the nodes and of the species not sampled, with a height `B` above them all. -/
private theorem exp_nodes (hb : 0 < b) {k : ℕ} {x : Fin k → ℝ} (hx : ∀ j, 0 < x j) {B : ℝ}
    (hB : 0 < B) (q : ℕ) :
    Real.exp (∑ j, (logBDdWS b d 1 (x j) - Real.log (bdWS b d 1 B))
        + (ExpLog.ofNat q : ℝ) * (Real.log (bdWS b d 1 (lowHeight B x)) - Real.log (bdWS b d 1 B)))
      = (∏ j, bdF' b d 1 (x j) / bdF b d 1 (x j) ^ 2 / (1 - 1 / bdF b d 1 B)) *
          (bdW b d 1 (lowHeight B x) / bdW b d 1 B) ^ q := by
  have hl : 0 < lowHeight B x := by unfold lowHeight; split_ifs; exacts [hx _, hB]
  have hW := bdW_pos (d := d) (hρ hb) hB
  rw [bdWS_eq (hρ hb) hl.le, bdWS_eq (hρ hb) hB.le]
  change Real.exp (∑ j, (_ - Real.log (bdW b d 1 B)) + _ * (Real.log (bdW b d 1 (lowHeight B x))
    - Real.log (bdW b d 1 B))) = (∏ j, _ / bdW b d 1 B) * _
  rw [Real.exp_add, exp_pow_quot (bdW_pos (hρ hb) hl) hW, Real.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [Real.exp_sub, exp_dW hb (hx j).le, Real.exp_log hW]

/-- **`logBDDivOriginS` is the log-density of the birth-death prior under diversified sampling given
the origin `T`**, `m` species at the present, `m` at least the number of taxa. -/
theorem bdDivDens_eq (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ m) (hb : 0 < b) (hw : WF t)
    (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hpos : ∀ h ∈ nodeHeights t, 0 < h) {T : ℝ} (hT : 0 < T) (htT : ∀ h ∈ nodeHeights t, h < T) :
    bdDivDens (ι := ι) b d m T (toTime t hw)
      = ENNReal.ofReal (Real.exp (logBDDivOriginS b d m T t)) := by
  set x := rankHeights (gen t) (Fintype.card ι - 1) with hxdef
  have hL := sortedHeights_eq_ofFn hw ht hd
  have hxpos : ∀ j, 0 < x j := fun j => hpos _ (rankHeights_mem hw ht hd j)
  have hxT : ∀ j, x j < T := fun j => htT _ (rankHeights_mem hw ht hd j)
  have hx : x ∈ posIncr (Fintype.card ι - 1) := ⟨strictMono_rankHeights hw ht hd, hxpos⟩
  have hW := bdW_pos (d := d) (hρ hb) hT
  have hl : 0 < lowHeight T x := by unfold lowHeight; split_ifs; exacts [hxpos _, hT]
  have hWl := bdW_pos (d := d) (hρ hb) hl
  have hdep : ∀ j, bdDepth b d 1 T (x j)
      = ENNReal.ofReal (bdF' b d 1 (x j) / bdF b d 1 (x j) ^ 2 / (1 - 1 / bdF b d 1 T)) := fun j =>
    Set.indicator_of_mem (show x j ∈ Set.Ioo 0 T from ⟨hxpos j, hxT j⟩) _
  have hnn : ∀ j ∈ Finset.univ,
      0 ≤ bdF' b d 1 (x j) / bdF b d 1 (x j) ^ 2 / (1 - 1 / bdF b d 1 T) := fun j _ =>
    (div_pos (dW_pos hb (hxpos j).le) hW).le
  rw [bdDivDens, rankTreeDens_toTime _ hw ht hd, ← hxdef, Set.indicator_of_mem hx, bdDivG,
    divConst_eq (k := Fintype.card ι - 1) (by omega) (by omega)]
  simp_rw [hdep]
  rw [← ENNReal.ofReal_prod_of_nonneg hnn, ← ENNReal.ofReal_pow (div_pos hWl hW).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg hnn))]
  congr 1
  unfold logBDDivOriginS
  simp only
  rw [hL, ← hxdef, leafCount_eq_card hw ht, sumL_map_ofFn, headD_ofFn, add_assoc, Real.exp_add,
    mul_assoc]
  congr 1
  exact (exp_nodes hb hxpos hT _).symm

/-- **`logBDDivRootS` is the log-density of the heights below the root of the birth-death prior
under diversified sampling given the root age**, the root age the height of the tree. -/
theorem bdDivRootDens_eq (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ m) (hb : 0 < b)
    (hw : WF t) (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hpos : ∀ h ∈ nodeHeights t, 0 < h) :
    bdDivRootDens (ι := ι) b d m (height t)
        (lowerHeights (rankHeights (gen t) (Fintype.card ι - 1)))
      = ENNReal.ofReal (Real.exp (logBDDivRootS b d m t)) := by
  set x := rankHeights (gen t) (Fintype.card ι - 1) with hxdef
  set R := height t with hRdef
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
  have hypos : ∀ j : Fin (Fintype.card ι - 2), 0 < lowerHeights x j := fun j => hxpos _
  have hy : lowerHeights x ∈ posIncr (Fintype.card ι - 2) :=
    ⟨fun i j hij => hmono (Fin.mk_lt_mk.2 hij), hypos⟩
  have hW := bdW_pos (d := d) (hρ hb) hR0
  have hl : 0 < lowHeight R (lowerHeights x) := by
    unfold lowHeight; split_ifs; exacts [hypos _, hR0]
  have hWl := bdW_pos (d := d) (hρ hb) hl
  have hdep : ∀ j, bdDepth b d 1 R (lowerHeights x j)
      = ENNReal.ofReal (bdF' b d 1 (lowerHeights x j) / bdF b d 1 (lowerHeights x j) ^ 2 /
          (1 - 1 / bdF b d 1 R)) := fun j =>
    Set.indicator_of_mem (show lowerHeights x j ∈ Set.Ioo 0 R from ⟨hypos j, hyR j⟩) _
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ bdF' b d 1 (lowerHeights x j) /
      bdF b d 1 (lowerHeights x j) ^ 2 / (1 - 1 / bdF b d 1 R) := fun j _ =>
    (div_pos (dW_pos hb (hypos j).le) hW).le
  rw [bdDivRootDens, Set.indicator_of_mem hy,
    divConst_eq (k := Fintype.card ι - 2) (by omega) (by omega)]
  simp_rw [hdep]
  rw [← ENNReal.ofReal_prod_of_nonneg hnn, ← ENNReal.ofReal_pow (div_pos hWl hW).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg hnn))]
  congr 1
  unfold logBDDivRootS
  simp only
  have hdrop : (List.ofFn x).dropLast = List.ofFn (lowerHeights x) := dropLast_ofFn x
  rw [hL, ← hxdef, hdrop, leafCount_eq_card hw ht, sumL_map_ofFn, headD_ofFn, add_assoc,
    Real.exp_add, mul_assoc, ← hRdef]
  congr 1
  exact (exp_nodes hb hypos hR0 _).symm

private theorem getLastD_eq_topHeight' (x : Fin (Fintype.card ι - 1) → ℝ)
    (hn : 2 ≤ Fintype.card ι) : (List.ofFn x).getLastD 0 = topHeight x := by
  have hk : Fintype.card ι - 2 < Fintype.card ι - 1 := by omega
  rw [topHeight, dif_pos hk, getLastD_ofFn x (by omega)]
  congr 1

/-- **`logBDDivTaxaS` is the log-density of the birth-death prior under diversified sampling given
the numbers of species `m` and of taxa only.** -/
theorem bdDivTaxaDens_eq (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ m) (hb : 0 < b)
    (hw : WF t) (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hpos : ∀ h ∈ nodeHeights t, 0 < h) :
    bdDivTaxaDens (ι := ι) b d m (toTime t hw)
      = ENNReal.ofReal (Real.exp (logBDDivTaxaS b d m t)) := by
  set x := rankHeights (gen t) (Fintype.card ι - 1) with hxdef
  have hL := sortedHeights_eq_ofFn hw ht hd
  have hxpos : ∀ j, 0 < x j := fun j => hpos _ (rankHeights_mem hw ht hd j)
  have hx : x ∈ posIncr (Fintype.card ι - 1) := ⟨strictMono_rankHeights hw ht hd, hxpos⟩
  have hl : 0 < lowHeight 0 x := by
    rw [lowHeight, dif_pos (by omega)]; exact hxpos _
  have hWl := bdW_pos (d := d) (hρ hb) hl
  have hI := bdWInf_pos (d := d) (hρ hb)
  have htop : 0 ≤ topHeight x := by
    rw [topHeight, dif_pos (by omega)]; exact (hxpos _).le
  have hgap : 0 < bdWInf b d 1 - bdW b d 1 (topHeight x) :=
    sub_pos.2 (bdW_lt_bdWInf (hρ hb) htop)
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ bdF' b d 1 (x j) / bdF b d 1 (x j) ^ 2 := fun j _ =>
    (dW_pos hb (hxpos j).le).le
  rw [bdDivTaxaDens, rankTreeDens_toTime _ hw ht hd, ← hxdef, Set.indicator_of_mem hx, bdDivTaxaG,
    divConst_eq (k := Fintype.card ι) (by omega) (by omega),
    ← ENNReal.ofReal_prod_of_nonneg hnn, ← ENNReal.ofReal_pow hWl.le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (by positivity)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
      (Finset.prod_nonneg hnn))]
  congr 1
  unfold logBDDivTaxaS
  simp only
  rw [hL, ← hxdef, leafCount_eq_card hw ht, sumL_map_ofFn, headD_ofFn, getLastD_eq_topHeight' x hn,
    logBDGapS_eq (hρ hb) htop, bdWInfS_eq (hρ hb), bdWS_eq (hρ hb) hl.le]
  change _ = Real.exp (_ + Real.log (bdWInf b d 1 - bdW b d 1 (topHeight x))
    - _ * Real.log _ + _ + _ * Real.log (bdW b d 1 (lowHeight 0 x)))
  rw [expLog_ofNat, expLog_ofNat, ← Real.log_pow, ← Real.log_pow, Real.exp_add, Real.exp_add,
    Real.exp_sub, Real.exp_add, Real.exp_log hgap, Real.exp_log (pow_pos hI _),
    Real.exp_log (pow_pos hWl _), Real.exp_sum, Finset.prod_congr rfl fun j _ =>
      exp_dW hb (hxpos j).le, mul_div_assoc]

end Dens

end HTree

end PhyloLean
