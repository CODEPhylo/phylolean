import PhyloLean.Exec.BDStable
import PhyloLean.Exec.EpochBDCorrect

/-!
# The birth-death programs with no cancellation are correct

Over `ℝ` the programs of `Exec/BDStable.lean` are equal to those of `Exec/Density.lean` and
`Exec/BDTaxaLaw.lean`, for `0 < b`, `0 < ρ`, every `d`, and heights `≥ 0`. So each is the log of the
same density, with the hypotheses of the theorem for the other program and no more:

| Equality | Theorem | The same statement for the other program |
|---|---|---|
| `logBDTaxaS_eq` | `birthDeathTaxaS_dens_eq` | `birthDeathTaxa_dens_eq` |
| `logBDRootS_eq` | `rootDens_bdDepthS_eq` | `rootDens_bdDepth_eq` |
| `logBDOriginS_eq` | `birthDeathOriginS_dens_eq` | `birthDeathOrigin_dens_eq` |
| `logBDTaxaOriginS_eq` | `bdTaxaOriginS_eq` | `bdTaxaOrigin_eq` |
| `logBDTaxaRootS_eq` | `bdTaxaRootS_eq` | `bdTaxaRoot_eq` |

Rounding is not covered.
-/

open MeasureTheory
open scoped Nat ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

/-! ### The functions of the model -/

section Functions

variable {b d ρ : ℝ}

theorem bdCS_of_le (h : d ≤ b) : (bdCS b d : ℝ) = b - d :=
  ite_eq_left (decide_eq_true h)

theorem bdCS_of_lt (h : b < d) : (bdCS b d : ℝ) = d - b :=
  ite_eq_right (by simpa [ExpLog.ble] using h)

theorem bdAS_of_le (h : d ≤ b) : (bdAS b d ρ : ℝ) = 2 * (ρ * b) := by
  rw [bdAS, expLog_ofNat_two]; exact ite_eq_left (decide_eq_true h)

theorem bdAS_of_lt (h : b < d) : (bdAS b d ρ : ℝ) = 2 * (ρ * b + (d - b)) := by
  rw [bdAS, expLog_ofNat_two]; exact ite_eq_right (by simpa [ExpLog.ble] using h)

/-- `2 c S = 1 - e^{-c t}`. -/
theorem two_mul_regSx (c t : ℝ) : 2 * c * (regSx c t : ℝ) = 1 - Real.exp (-(c * t)) := by
  have e1 : Real.exp (-(c * t)) = Real.exp (-(c * t / 2)) * Real.exp (-(c * t / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(c * t / 2)) * Real.exp (c * t / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have e3 := mul_regS c t
  rw [Real.sinh_eq] at e3
  rw [regSx_eq, e1]
  linear_combination 2 * Real.exp (-(c * t / 2)) * e3 + e2

/-- `F e^{-(b - d) t} = β` for `d ≤ b`. -/
theorem bdF_of_le (h : d ≤ b) (t : ℝ) :
    bdF b d ρ t = Real.exp ((b - d) * t) * bdBetaS b d ρ t := by
  have hS := two_mul_regSx (b - d) t
  have hE : Real.exp ((b - d) * t) * Real.exp (-((b - d) * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [bdBetaS, bdCS_of_le h, bdAS_of_le h, regBetax, expLog_exp]
  rcases h.eq_or_lt with h' | h'
  · subst h'
    rw [bdF_self, regSx_eq]
    simp [regS]
    ring
  · have hc : b - d ≠ 0 := (sub_pos.2 h').ne'
    rw [bdF_eq h'.ne']
    field_simp
    linear_combination (-(b - d) + ρ * b) * hE - ρ * b * Real.exp ((b - d) * t) * hS

/-- `F = β` for `d > b`. -/
theorem bdF_of_lt (h : b < d) (t : ℝ) : bdF b d ρ t = bdBetaS b d ρ t := by
  have hS := two_mul_regSx (d - b) t
  have hc : b - d ≠ 0 := (sub_neg.2 h).ne
  rw [bdBetaS, bdCS_of_lt h, bdAS_of_lt h, regBetax, expLog_exp, bdF_eq h.ne]
  rw [show -((d - b) * t) = (b - d) * t by ring] at hS ⊢
  field_simp
  linear_combination (-(b - d) + ρ * b) * hS

variable (hρb : 0 < ρ * b) {t : ℝ} (ht : 0 ≤ t)
include hρb

theorem bdAS_pos : 0 < (bdAS b d ρ : ℝ) := by
  rcases le_or_gt d b with h | h
  · rw [bdAS_of_le h]; positivity
  · rw [bdAS_of_lt h]; have := sub_pos.2 h; positivity

/-- **`bdWInfS` is `W∞`.** -/
theorem bdWInfS_eq : (bdWInfS b d ρ : ℝ) = bdWInf b d ρ := by
  rw [bdWInfS, bdWInf, expLog_ofNat_two]
  rcases le_or_gt d b with h | h
  · rw [bdAS_of_le h, max_eq_right (by linarith), add_zero, div_self (by positivity),
      div_self hρb.ne']
  · rw [bdAS_of_lt h, max_eq_left (by linarith), mul_div_mul_left _ _ two_ne_zero]

include ht

theorem bdBetaS_pos : 0 < (bdBetaS b d ρ t : ℝ) := by
  have hF := bdF_pos (d := d) hρb ht
  rcases le_or_gt d b with h | h
  · rw [bdF_of_le h] at hF
    exact pos_of_mul_pos_right hF (Real.exp_pos _).le
  · rwa [bdF_of_lt h] at hF

/-- **`logBDFS` is `log F`.** -/
theorem logBDFS_eq : (logBDFS b d ρ t : ℝ) = Real.log (bdF b d ρ t) := by
  have hβ := bdBetaS_pos (d := d) hρb ht
  unfold logBDFS
  rcases le_or_gt d b with h | h
  · rw [show (ExpLog.ble d b) = true from decide_eq_true h, bdF_of_le h,
      Real.log_mul (Real.exp_pos _).ne' hβ.ne', Real.log_exp, bdCS_of_le h]
    rfl
  · rw [show (ExpLog.ble d b) = false from decide_eq_false h.not_ge, bdF_of_lt h]
    rfl

/-- **`logBDdWS` is `log F' - 2 log F`**, as the other programs write it. -/
theorem logBDdWS_eq : (logBDdWS b d ρ t : ℝ)
    = Real.log (ρ * b * Real.exp ((b - d) * t))
      - (Real.log (bdF b d ρ t) + Real.log (bdF b d ρ t)) := by
  have hβ := bdBetaS_pos (d := d) hρb ht
  rw [Real.log_mul hρb.ne' (Real.exp_pos _).ne', Real.log_exp, logBDdWS, expLog_ofNat_two,
    expLog_log, expLog_log]
  rcases le_or_gt d b with h | h
  · rw [bdF_of_le h, Real.log_mul (Real.exp_pos _).ne' hβ.ne', Real.log_exp, bdCS_of_le h]
    ring
  · rw [bdF_of_lt h, bdCS_of_lt h]
    ring

/-- **`bdWS` is `W = 1 - 1/F`.** -/
theorem bdWS_eq : (bdWS b d ρ t : ℝ) = 1 - 1 / bdF b d ρ t := by
  have hβ := (bdBetaS_pos (d := d) hρb ht).ne'
  rw [bdWS, expLog_ofNat_two, div_eq_iff hβ]
  rcases le_or_gt d b with h | h
  · have hE : Real.exp ((b - d) * t) * Real.exp (-((b - d) * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e : 1 / bdF b d ρ t * bdBetaS b d ρ t = Real.exp (-((b - d) * t)) := by
      rw [bdF_of_le h, Real.exp_neg]
      field_simp
    rw [sub_mul, e, one_mul, bdBetaS, regBetax, bdCS_of_le h, bdAS_of_le h, expLog_exp]
    ring
  · have hS := two_mul_regSx (d - b) t
    have e : 1 / bdF b d ρ t * bdBetaS b d ρ t = 1 := by
      rw [bdF_of_lt h, one_div_mul_cancel hβ]
    rw [sub_mul, e, one_mul, bdBetaS, regBetax, bdCS_of_lt h, bdAS_of_lt h, expLog_exp]
    linear_combination -hS

/-- **`logBDGapS` is `log (W∞ - W)`.** -/
theorem logBDGapS_eq :
    (logBDGapS b d ρ t : ℝ) = Real.log (bdWInf b d ρ - (1 - 1 / bdF b d ρ t)) := by
  have hβ := bdBetaS_pos (d := d) hρb ht
  have hA := bdAS_pos (d := d) hρb
  have h2 : 0 < 2 * (ρ * b) := by positivity
  have key : bdWInf b d ρ - (1 - 1 / bdF b d ρ t)
      = 2 * (ρ * b) * Real.exp (-(bdCS b d * t)) / (bdAS b d ρ * bdBetaS b d ρ t) := by
    rw [← bdWInfS_eq hρb, ← bdWS_eq hρb ht, bdWInfS, bdWS, expLog_ofNat_two, eq_div_iff
      (mul_pos hA hβ).ne']
    have e : (bdBetaS b d ρ t : ℝ)
        = Real.exp (-(bdCS b d * t)) + bdAS b d ρ * regSx (bdCS b d) t := rfl
    field_simp
    rw [e]
    ring
  rw [key, Real.log_div (mul_pos h2 (Real.exp_pos _)).ne' (mul_pos hA hβ).ne',
    Real.log_mul h2.ne' (Real.exp_pos _).ne', Real.log_exp, logBDGapS, expLog_ofNat_two]
  simp only [expLog_log]
  ring

end Functions

/-! ### The programs are equal -/

section Programs

variable {ι : Type} {b d ρ : ℝ}

theorem mem_sortedHeights {t : HTree ℝ ι} {h : ℝ} : h ∈ sortedHeights t ↔ h ∈ nodeHeights t :=
  List.mem_mergeSort

/-- **`logBDTaxaS = logBDTaxa`** over `ℝ`. -/
theorem logBDTaxaS_eq (hb : 0 < b) (hρ : 0 < ρ) {t : HTree ℝ ι}
    (hpos : ∀ h ∈ nodeHeights t, 0 ≤ h) : logBDTaxaS b d ρ t = logBDTaxa b d ρ t := by
  have hρb : 0 < ρ * b := mul_pos hρ hb
  have hlast : 0 ≤ (sortedHeights t).getLastD 0 := by
    rcases List.eq_nil_or_concat (sortedHeights t) with h | ⟨l, a, h⟩
    · simp [h]
    · have ha : a ∈ sortedHeights t := by simp [h]
      rw [h]
      simpa using hpos a (mem_sortedHeights.1 ha)
  have hmap : (sortedHeights t).map (logBDdWS b d ρ)
      = (sortedHeights t).map fun h => ExpLog.log (ρ * b * ExpLog.exp ((b - d) * h))
        - (ExpLog.log (bdFx b d ρ h) + ExpLog.log (bdFx b d ρ h)) :=
    List.map_congr_left fun h hh => by
      rw [logBDdWS_eq hρb (hpos h (mem_sortedHeights.1 hh)), bdFx_eq]; rfl
  unfold logBDTaxaS logBDTaxa
  simp only
  rw [hmap, logBDGapS_eq hρb hlast, bdWInfS_eq hρb, bdWInfx_eq b d ρ hρb, bdFx_eq]
  rfl

/-- **`logBDRootS = logBDRoot`** over `ℝ`. -/
theorem logBDRootS_eq (hb : 0 < b) (hρ : 0 < ρ) {t : HTree ℝ ι} (hR : 0 ≤ height t)
    (hpos : ∀ h ∈ nodeHeights t, 0 ≤ h) : logBDRootS b d ρ t = logBDRoot b d ρ t := by
  have hρb : 0 < ρ * b := mul_pos hρ hb
  unfold logBDRootS logBDRoot
  simp only
  congr 2
  refine List.map_congr_left fun h hh => ?_
  rw [logBDdWS_eq hρb (hpos h (mem_sortedHeights.1 (List.mem_of_mem_dropLast hh))),
    bdWS_eq hρb hR, bdFx_eq, bdFx_eq]
  rfl

/-- **`logBDOriginS = logBDOrigin`** over `ℝ`. -/
theorem logBDOriginS_eq (hb : 0 < b) (hρ : 0 < ρ) {T : ℝ} (hT : 0 ≤ T) {t : HTree ℝ ι}
    (hpos : ∀ h ∈ nodeHeights t, 0 ≤ h) : logBDOriginS b d ρ T t = logBDOrigin b d ρ T t := by
  have hρb : 0 < ρ * b := mul_pos hρ hb
  unfold logBDOriginS logBDOrigin
  simp only
  congr 2
  refine List.map_congr_left fun h hh => ?_
  rw [logBDdWS_eq hρb (hpos h (mem_sortedHeights.1 hh)), bdWS_eq hρb hT, bdFx_eq, bdFx_eq]
  rfl

/-- `log (F' / F²) - log b - log (1 - p₀) = -log F`, in the terms of the programs. -/
private theorem log_count_eq (hb : 0 < b) (hρ : 0 < ρ) {T : ℝ} (hT : 0 ≤ T) :
    Real.log (ρ * b * Real.exp ((b - d) * T))
        - (Real.log (bdF b d ρ T) + Real.log (bdF b d ρ T)) - Real.log b
        - Real.log (ρ * Real.exp ((b - d) * T) / bdF b d ρ T)
      = -Real.log (bdF b d ρ T) := by
  have hF := bdF_pos (d := d) (mul_pos hρ hb) hT
  have hE := Real.exp_pos ((b - d) * T)
  rw [Real.log_div (by positivity) hF.ne', Real.log_mul (by positivity) hE.ne',
    Real.log_mul hρ.ne' hb.ne', Real.log_mul hρ.ne' hE.ne']
  ring

/-- **`logBDTaxaOriginS = logBDTaxaOrigin`** over `ℝ`. -/
theorem logBDTaxaOriginS_eq (hb : 0 < b) (hρ : 0 < ρ) {T : ℝ} (hT : 0 ≤ T) (t : HTree ℝ ι) :
    logBDTaxaOriginS b d ρ T t = logBDTaxaOrigin b d ρ T t := by
  have hρb : 0 < ρ * b := mul_pos hρ hb
  unfold logBDTaxaOriginS logBDTaxaOrigin
  simp only [bdFx_eq]
  rw [logBDFS_eq hρb hT, bdWS_eq hρb hT]
  simp only [expLog_log, expLog_exp]
  linear_combination -log_count_eq (d := d) hb hρ hT

/-- **`logBDTaxaRootS = logBDTaxaRoot`** over `ℝ`. -/
theorem logBDTaxaRootS_eq (hb : 0 < b) (hρ : 0 < ρ) {R : ℝ} (hR : 0 ≤ R) (t : HTree ℝ ι) :
    logBDTaxaRootS b d ρ R t = logBDTaxaRoot b d ρ R t := by
  have hρb : 0 < ρ * b := mul_pos hρ hb
  unfold logBDTaxaRootS logBDTaxaRoot
  simp only [bdFx_eq]
  rw [logBDFS_eq hρb hR, bdWS_eq hρb hR]
  simp only [expLog_log, expLog_exp, expLog_ofNat_two]
  linear_combination -2 * log_count_eq (d := d) hb hρ hR

end Programs

/-! ### The densities and the probabilities -/

section Laws

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- **The density of the binding of `BirthDeath(birthRate = b, deathRate = d, samplingProbability =
ρ, taxa)`** at the tree `t` is `exp (logBDTaxaS b d ρ t)`. -/
theorem birthDeathTaxaS_dens_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (b : Spec.PositiveReal)
    (d : Spec.NonNegativeReal) (ρ : Spec.PosProbability) {t : HTree ℝ ι}
    (hw : WF t) (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hpos : ∀ h ∈ nodeHeights t, 0 < h) :
    (Spec.birthDeathTaxa hn).dens (b, d, ρ) (toTime t hw)
      = ENNReal.ofReal (Real.exp (logBDTaxaS b.1 d.1 ρ.1 t)) := by
  rw [logBDTaxaS_eq b.2 ρ.2.1 fun h hh => (hpos h hh).le]
  exact birthDeathTaxa_dens_eq hn b d ρ hw ht hd hpos

/-- **`logBDRootS` is the log-density of the heights below the root under PhyloSpec's
`BirthDeath(birthRate, deathRate, samplingProbability, rootAge)`**, the root age the root height:
on a well-formed tree on all the tips with distinct positive node heights, the density `rootDens` of
`bdRootPrior b d ρ R` (`R` the root height) at the heights below the root is
`exp (logBDRootS b d ρ t)`. -/
theorem rootDens_bdDepthS_eq (hn : 2 ≤ Fintype.card ι) {b d ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) (hpos : ∀ h ∈ nodeHeights t, 0 < h) :
    rootDens (ι := ι) (bdDepth b d ρ (height t))
        (lowerHeights (rankHeights (gen t) (Fintype.card ι - 1)))
      = ENNReal.ofReal (Real.exp (logBDRootS b d ρ t)) := by
  have hR : 0 ≤ height t := by
    cases t with
    | leaf i u =>
      have h1 := leafCount_eq_card hw ht
      simp only [leafCount] at h1
      omega
    | node h l r => exact (hpos h (by simp [nodeHeights])).le
  rw [logBDRootS_eq hb hρ hR fun h hh => (hpos h hh).le]
  exact rootDens_bdDepth_eq hn hb hρ hw ht hd hpos

/-- **The density of the binding of the birth-death prior given the origin** at the tree `t` is
`exp (logBDOriginS b d ρ T t)`. -/
theorem birthDeathOriginS_dens_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (b : Spec.PositiveReal)
    (d : Spec.NonNegativeReal) (ρ : Spec.PosProbability) (T : Spec.PositiveReal) {t : HTree ℝ ι}
    (hw : WF t) (ht : tipSet t = Finset.univ) (hd : (toOriented t).DistinctHeights)
    (hpos : ∀ h ∈ nodeHeights t, 0 < h) (hlt : ∀ h ∈ nodeHeights t, h < T.1) :
    (Spec.birthDeathOrigin (ι := ι)).dens (b, d, ρ, T) (toTime t hw)
      = ENNReal.ofReal (Real.exp (logBDOriginS b.1 d.1 ρ.1 T.1 t)) := by
  rw [logBDOriginS_eq b.2 ρ.2.1 (le_of_lt T.2) fun h hh => (hpos h hh).le]
  exact birthDeathOrigin_dens_eq hn b d ρ T hw ht hd hpos hlt

/-- **The program for the number of taxa given the origin**:
`exp (logBDTaxaOriginS b d ρ T t) = W'(T) W(T)^{n-1} / b / (1 - p₀(T))`, the mass of
`bdTaxaOriginLaw` at `n` taxa (`bdTaxaOriginLaw_singleton`). -/
theorem bdTaxaOriginS_eq {b d ρ T : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (hT : 0 < T) (t : HTree ℝ ι) :
    Real.exp (logBDTaxaOriginS b d ρ T t)
      = bdCountW b d ρ T (leafCount t - 1) / (1 - bdP0 b d ρ T) := by
  rw [logBDTaxaOriginS_eq hb hρ hT.le]
  exact bdTaxaOrigin_eq hb hρ hT t

/-- **The program for the number of taxa given the root age**:
`exp (logBDTaxaRootS b d ρ R t) = (n - 1) (W'(R)/b)² W(R)^{n-2} / (1 - p₀(R))²`, the mass of
`bdTaxaRootAgeLaw` at `n - 2` (`bdTaxaRootAgeLaw_singleton`). -/
theorem bdTaxaRootS_eq {b d ρ R : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (hR : 0 < R) (t : HTree ℝ ι)
    (hn : 2 ≤ leafCount t) :
    Real.exp (logBDTaxaRootS b d ρ R t)
      = ((leafCount t - 2 : ℕ) + 1) * bdCountW b d ρ R 0 ^ 2 * bdW b d ρ R ^ (leafCount t - 2) /
          (1 - bdP0 b d ρ R) ^ 2 := by
  rw [logBDTaxaRootS_eq hb hρ hR.le]
  exact bdTaxaRoot_eq hb hρ hR t hn

end Laws

end HTree

end PhyloLean
