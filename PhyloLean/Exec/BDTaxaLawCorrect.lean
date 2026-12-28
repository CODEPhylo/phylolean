import PhyloLean.Exec.DensityCorrect
import PhyloLean.Exec.BDTaxaLaw
import PhyloLean.BirthDeath.Forward.BDTaxaRoot

/-!
# The programs for the birth-death prior given the origin and for its taxa are correct

Over `ℝ`:

| Theorem | Statement |
|---|---|
| `iidConst_eq` | `(n - 1)!/R = 2^{n-1}/n!`, `R` the number of ranked trees |
| `bdOriginDens_eq`, `birthDeathOrigin_dens_eq` | `exp (logBDOrigin b d ρ T t)` is the density of `bdPrior b d ρ T`, of the binding `Spec.birthDeathOrigin`, at a tree with node heights in `(0, T)` |
| `bdTaxaOrigin_eq` | `exp (logBDTaxaOrigin b d ρ T t) = W'(T) W(T)^{n-1} / b / (1 - p₀(T))` |
| `bdTaxaOriginLaw_singleton` | **which is the mass of `bdTaxaOriginLaw` at the number of taxa of the tree** |
| `bdTaxaRoot_eq` | `exp (logBDTaxaRoot b d ρ R t) = (n - 1) (W'(R)/b)² W(R)^{n-2} / (1 - p₀(R))²`, which is the mass of `bdTaxaRootAgeLaw` at the number of taxa of the tree (`bdTaxaRootAgeLaw_singleton`) |

Rounding is not covered.
-/

open MeasureTheory
open scoped Nat ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- `(n - 1)!/R = 2^{n-1}/n!`, with `R` the number of ranked trees on `n` tips. -/
theorem iidConst_eq (hn : 1 ≤ Fintype.card ι) :
    iidConst ι = ENNReal.ofReal (2 ^ (Fintype.card ι - 1) / ((Fintype.card ι)! : ℝ)) := by
  have hc : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
  have hmul := OrientedRankedTree.card_rankedTrees_mul (ι := ι) hc
  have hR : (0 : ℝ) < Fintype.card (RankedTrees ι) := by
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have : Nonempty (RankedTrees ι) := nonempty_rankedTrees
    exact_mod_cast Fintype.card_pos
  rw [iidConst, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card (RankedTrees ι)),
    ← ENNReal.ofReal_div_of_pos hR]
  congr 1
  have hm : ((2 ^ (Fintype.card ι - 1) * Fintype.card (RankedTrees ι) : ℕ) : ℝ)
      = (((Fintype.card ι - 1 + 1)! * (Fintype.card ι - 1)! : ℕ) : ℝ) := by rw [hmul]
  push_cast at hm
  rw [← hc] at hm
  rw [div_eq_div_iff hR.ne' (by positivity)]
  linarith

/-- **`logBDOrigin` is the log-density of the birth-death prior given the origin**: on a
well-formed tree on all the tips with distinct node heights in `(0, T)`, the density of
`bdPrior b d ρ T` is `exp (logBDOrigin b d ρ T t)`. -/
theorem bdOriginDens_eq (hn : 2 ≤ Fintype.card ι) {b d ρ T : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    (hT : 0 < T) {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hpos : ∀ h ∈ nodeHeights t, 0 < h)
    (hlt : ∀ h ∈ nodeHeights t, h < T) :
    iidDens (bdDepth b d ρ T) (toTime t hw) = ENNReal.ofReal (Real.exp (logBDOrigin b d ρ T t)) := by
  set x := rankHeights (gen t) (Fintype.card ι - 1) with hxdef
  have hL := sortedHeights_eq_ofFn hw ht hd
  have hxpos : ∀ j, 0 < x j := fun j => hpos _ (rankHeights_mem hw ht hd j)
  have hxT : ∀ j, x j < T := fun j => hlt _ (rankHeights_mem hw ht hd j)
  have hx : x ∈ posIncr (Fintype.card ι - 1) := ⟨strictMono_rankHeights hw ht hd, hxpos⟩
  have hρb : 0 < ρ * b := mul_pos hρ hb
  have hF : ∀ u, 0 ≤ u → 0 < bdF b d ρ u := fun u hu => bdF_pos hρb hu
  have hW : 0 < 1 - 1 / bdF b d ρ T := bdW_pos (d := d) hρb hT
  have hdep : ∀ j, bdDepth b d ρ T (x j)
      = ENNReal.ofReal (bdF' b d ρ (x j) / bdF b d ρ (x j) ^ 2 / (1 - 1 / bdF b d ρ T)) := fun j => by
    rw [bdDepth, Set.indicator_of_mem (show x j ∈ Set.Ioo 0 T from ⟨hxpos j, hxT j⟩)]
  rw [iidDens, rankTreeDens_toTime _ hw ht hd]
  rw [← hxdef, Set.indicator_of_mem hx, iidConst_eq (by omega),
    Finset.prod_congr rfl fun j _ => hdep j,
    ← ENNReal.ofReal_prod_of_nonneg (fun j _ => div_nonneg (div_nonneg (by unfold bdF'; positivity)
      (sq_nonneg _)) hW.le), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold logBDOrigin
  simp only
  rw [hL, ← hxdef, leafCount_eq_card hw ht, sumL_map_ofFn, logFact_eq]
  simp only [bdFx_eq]
  rw [Real.exp_add, Real.exp_sub, Real.exp_sum]
  have h2 : Real.exp ((ExpLog.ofNat (Fintype.card ι - 1) : ℝ) * ExpLog.log (ExpLog.ofNat 2))
      = 2 ^ (Fintype.card ι - 1) := by
    show Real.exp (((Fintype.card ι - 1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ)) = _
    rw [← Real.log_pow, Real.exp_log (by positivity)]; norm_num
  have hf : Real.exp (Real.log ((Fintype.card ι)! : ℝ)) = ((Fintype.card ι)! : ℝ) :=
    Real.exp_log (by positivity)
  have hj : ∀ j, Real.exp (ExpLog.log (ρ * b * ExpLog.exp ((b - d) * x j))
        - (ExpLog.log (bdF b d ρ (x j)) + ExpLog.log (bdF b d ρ (x j)))
        - ExpLog.log (1 - 1 / bdF b d ρ T))
      = bdF' b d ρ (x j) / bdF b d ρ (x j) ^ 2 / (1 - 1 / bdF b d ρ T) := by
    intro j
    have hFj := hF _ (hxpos j).le
    simp only [ExpLog.log, ExpLog.exp]
    rw [Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hFj,
      Real.exp_log hW, bdF']
    ring
  rw [h2, hf, Finset.prod_congr rfl fun j _ => hj j]

/-- **The density of the binding of the birth-death prior given the origin** at the tree `t` is
`exp (logBDOrigin b d ρ T t)`. -/
theorem birthDeathOrigin_dens_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (b : Spec.PositiveReal)
    (d : Spec.NonNegativeReal) (ρ : Spec.PosProbability) (T : Spec.PositiveReal) {t : HTree ℝ ι}
    (hw : WF t) (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hpos : ∀ h ∈ nodeHeights t, 0 < h) (hlt : ∀ h ∈ nodeHeights t, h < T.1) :
    (Spec.birthDeathOrigin (ι := ι)).dens (b, d, ρ, T) (toTime t hw)
      = ENNReal.ofReal (Real.exp (logBDOrigin b.1 d.1 ρ.1 T.1 t)) :=
  bdOriginDens_eq hn b.2 ρ.2.1 T.2 hw ht hd hpos hlt

/-- **The program for the number of taxa given the origin**:
`exp (logBDTaxaOrigin b d ρ T t) = W'(T) W(T)^{n-1} / b / (1 - p₀(T))`. -/
theorem bdTaxaOrigin_eq {b d ρ T : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (hT : 0 < T) (t : HTree ℝ ι) :
    Real.exp (logBDTaxaOrigin b d ρ T t)
      = bdCountW b d ρ T (leafCount t - 1) / (1 - bdP0 b d ρ T) := by
  have hρb : 0 < ρ * b := mul_pos hρ hb
  have hF : 0 < bdF b d ρ T := bdF_pos hρb hT.le
  have hW : 0 < 1 - 1 / bdF b d ρ T := bdW_pos (d := d) hρb hT
  unfold logBDTaxaOrigin
  simp only [bdFx_eq]
  show Real.exp (Real.log (ρ * b * Real.exp ((b - d) * T))
      - (Real.log (bdF b d ρ T) + Real.log (bdF b d ρ T))
      + ((leafCount t - 1 : ℕ) : ℝ) * Real.log (1 - 1 / bdF b d ρ T) - Real.log b
      - Real.log (ρ * Real.exp ((b - d) * T) / bdF b d ρ T)) = _
  rw [Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_add,
    Real.exp_log (by positivity), Real.exp_log hF, Real.exp_log hb, Real.exp_log (by positivity),
    ← Real.log_pow, Real.exp_log (by positivity), bdCountW, bdF', bdW, bdP0]
  have he := (Real.exp_pos ((b - d) * T)).ne'
  field_simp
  ring

/-- **The program for the number of taxa given the root age**:
`exp (logBDTaxaRoot b d ρ R t) = (n - 1) (W'(R)/b)² W(R)^{n-2} / (1 - p₀(R))²`, the mass of
`bdTaxaRootAgeLaw` at `n - 2` (`bdTaxaRootAgeLaw_singleton`). -/
theorem bdTaxaRoot_eq {b d ρ R : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (hR : 0 < R) (t : HTree ℝ ι)
    (hn : 2 ≤ leafCount t) :
    Real.exp (logBDTaxaRoot b d ρ R t)
      = ((leafCount t - 2 : ℕ) + 1) * bdCountW b d ρ R 0 ^ 2 * bdW b d ρ R ^ (leafCount t - 2) /
          (1 - bdP0 b d ρ R) ^ 2 := by
  have hρb : 0 < ρ * b := mul_pos hρ hb
  have hF : 0 < bdF b d ρ R := bdF_pos hρb hR.le
  have hW : 0 < 1 - 1 / bdF b d ρ R := bdW_pos (d := d) hρb hR
  have hn1 : (0 : ℝ) < ((leafCount t - 1 : ℕ) : ℝ) := by
    have : 0 < leafCount t - 1 := by omega
    exact_mod_cast this
  have hcast : (((leafCount t - 2 : ℕ) : ℝ) + 1) = ((leafCount t - 1 : ℕ) : ℝ) := by
    have : leafCount t - 2 + 1 = leafCount t - 1 := by omega
    exact_mod_cast this
  unfold logBDTaxaRoot
  simp only [bdFx_eq]
  show Real.exp (Real.log ((leafCount t - 1 : ℕ) : ℝ)
      + ((Real.log (ρ * b * Real.exp ((b - d) * R))
          - (Real.log (bdF b d ρ R) + Real.log (bdF b d ρ R)) - Real.log b)
        + (Real.log (ρ * b * Real.exp ((b - d) * R))
          - (Real.log (bdF b d ρ R) + Real.log (bdF b d ρ R)) - Real.log b))
      + ((leafCount t - 2 : ℕ) : ℝ) * Real.log (1 - 1 / bdF b d ρ R)
      - (Real.log (ρ * Real.exp ((b - d) * R) / bdF b d ρ R)
        + Real.log (ρ * Real.exp ((b - d) * R) / bdF b d ρ R))) = _
  rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_sub,
    Real.exp_sub, Real.exp_add, Real.exp_log hn1, Real.exp_log (by positivity), Real.exp_log hF,
    Real.exp_log hb, Real.exp_log (by positivity), ← Real.log_pow, Real.exp_log (by positivity),
    hcast, bdCountW, bdF', bdW, bdP0]
  have he := (Real.exp_pos ((b - d) * R)).ne'
  field_simp
  ring

end HTree

/-- **The mass of the taxa law at `k + 1` taxa** is `W'(T) W(T)^k / λ / (1 - p₀(T))`. -/
theorem bdTaxaOriginLaw_singleton {lam mu rho : ℝ} (hp : BdsParams lam mu 0 rho) (hl : 0 < lam)
    (hr : 0 < rho) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    bdTaxaOriginLaw hp T {k}
      = ENNReal.ofReal (bdCountW lam mu rho T k / (1 - bdP0 lam mu rho T)) := by
  have h1 : 0 < 1 - bdP0 lam mu rho T := by
    have hF := bdF_pos (d := mu) (mul_pos hr hl) hT.le
    rw [bdP0]; simp only [sub_sub_cancel]; positivity
  have h0 : 0 ≤ bdP0 lam mu rho T := by
    rw [← bdsExt_psi_zero hp hl hr hT.le]; exact bdsExt_nonneg hp T
  rw [bdTaxaOriginLaw, smul_apply, smul_eq_mul, bdTaxaOriginMeasure_apply_singleton,
    bdTaxaOriginMeasure_univ_eq hp hl hr hT.le, bdsLaw_count_psi_zero hp hl hT.le,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0, ← ENNReal.ofReal_inv_of_pos h1,
    ← ENNReal.ofReal_mul (inv_nonneg.2 h1.le)]
  congr 1
  rw [div_eq_mul_inv, mul_comm]

end PhyloLean
