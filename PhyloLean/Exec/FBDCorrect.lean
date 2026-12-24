import PhyloLean.Exec.FBD
import PhyloLean.Exec.DensityCorrect
import PhyloLean.BirthDeath.Forward.FBDAgesCorner

/-!
# The programs of `Exec/FBD.lean` compute the library's normalisers

Over `ℝ`, the normalisers of the fossilized birth-death programs are the library's: the masses of
the labelled unoriented sampled-ancestor trees with the sampling ages of the tree's leaves. The
same code runs over `Float` in `lake exe phylospec-ref`; rounding is not covered.

**The bridge.** The functions of the process are the library's (`fbdC1_eq`, …, `fbdTip_eq`; the
square root is `exp (log · / 2)`). A list of coefficients is a polynomial (`polyOf`), and the
operations on lists are those on polynomials (`polyOf_polyDeriv`, `polyOf_polyMulLin`), so the
program's `Ψ` is the library's `agesPoly` (`polyOf_agesPolyL`). The programs read the tree only
through its leaf ages, the number of leaves and its height: for a tree whose leaf ages are the
ages `d` of the taxa, as a multiset, they are the recursion's values, which are the normalisers
(`fbdOriginAgesNorm_eq_rec`, `fbdRootAgesNorm_eq_rec`, `fbdAgesNorm_eq_rec`).

| Theorem | Statement |
|---|---|
| `fbdOriginNorm_eq` | `exp (logFBDOriginNorm λ μ ψ ρ T t)` is `saMeasure … T d univ`, the normaliser of `saPrior` |
| `fbdRootNorm_eq` | `exp (logFBDRootNorm λ μ ψ ρ t)` is `saRootMeasure … d R univ`, `R` the height of `t`, the normaliser of `saRootPrior` (`fbdGivenAges`) |
| `fbdAgesNorm_eq` | `exp (logFBDAgesNorm λ μ ψ ρ t)` is `fbdAgesMeasure … d univ`, the normaliser of `fbdAgesLaw` |

Hypotheses: `λ, ψ > 0`, `μ ≥ 0`, `0 < ρ ≤ 1`, ages `≥ 0` below the origin (or the root age) with
the fossil ages distinct, and a sample at the present. Given the root age also `ρ < 1`, `μ > 0`, or
two samples at the present: otherwise the normaliser is `0` (`fbdRootAgesNorm_pos_iff`) and has no
log.

Not proved here: that the rest of each log-density, the sum of the logs of the tree's factors
(`logFBDTaxa`, `logBranchings`), is the log of the library's density `saDens` at the tree.
-/

open Polynomial MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace HTree

variable {lam mu psi rho : ℝ}

/-! ### The functions of the process -/

theorem fbdC1_eq (hl : 0 < lam) (hpsi : 0 < psi) : fbdC1 lam mu psi = bdsC1 lam mu psi := by
  have hx : 0 < (lam - mu - psi) ^ 2 + 4 * lam * psi := by
    nlinarith [sq_nonneg (lam - mu - psi), mul_pos hl hpsi]
  have e : (lam - mu - psi) * (lam - mu - psi) + ((4 : ℕ) : ℝ) * lam * psi
      = (lam - mu - psi) ^ 2 + 4 * lam * psi := by push_cast; ring
  show Real.exp (Real.log ((lam - mu - psi) * (lam - mu - psi) + ((4 : ℕ) : ℝ) * lam * psi)
    / ((2 : ℕ) : ℝ)) = _
  rw [e, bdsC1, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  congr 1
  push_cast
  ring

theorem fbdC2_eq (hl : 0 < lam) (hpsi : 0 < psi) :
    fbdC2 lam mu psi rho = bdsC2 lam mu psi rho := by
  show -(lam - mu - ((2 : ℕ) : ℝ) * lam * rho - psi) / fbdC1 lam mu psi = _
  rw [fbdC1_eq hl hpsi, bdsC2]
  push_cast
  rfl

theorem fbdB_eq (hl : 0 < lam) (hpsi : 0 < psi) (t : ℝ) :
    fbdB lam mu psi rho t = bdsB lam mu psi rho t := by
  show Real.exp (-(fbdC1 lam mu psi * t / ((2 : ℕ) : ℝ))) * (1 - fbdC2 lam mu psi rho)
    + Real.exp (fbdC1 lam mu psi * t / ((2 : ℕ) : ℝ)) * (1 + fbdC2 lam mu psi rho) = _
  rw [fbdC1_eq hl hpsi, fbdC2_eq hl hpsi, bdsB]
  push_cast
  rfl

theorem fbdB'_eq (hl : 0 < lam) (hpsi : 0 < psi) (t : ℝ) :
    fbdB' lam mu psi rho t = bdsB' lam mu psi rho t := by
  show fbdC1 lam mu psi / ((2 : ℕ) : ℝ)
    * (Real.exp (fbdC1 lam mu psi * t / ((2 : ℕ) : ℝ)) * (1 + fbdC2 lam mu psi rho)
      - Real.exp (-(fbdC1 lam mu psi * t / ((2 : ℕ) : ℝ))) * (1 - fbdC2 lam mu psi rho)) = _
  rw [fbdC1_eq hl hpsi, fbdC2_eq hl hpsi, bdsB']
  push_cast
  rfl

theorem fbdG_eq (hl : 0 < lam) (hpsi : 0 < psi) (t : ℝ) :
    fbdG lam mu psi rho t = bdsG lam mu psi rho t := by
  unfold fbdG
  rw [fbdB_eq hl hpsi, bdsG, sq]

theorem fbdP0_eq (hl : 0 < lam) (hpsi : 0 < psi) (t : ℝ) :
    fbdP0 lam mu psi rho t = bdsP0 lam mu psi rho t := by
  show (lam + mu + psi - ((2 : ℕ) : ℝ) * (fbdB' lam mu psi rho t / fbdB lam mu psi rho t))
    / (((2 : ℕ) : ℝ) * lam) = _
  rw [fbdB'_eq hl hpsi, fbdB_eq hl hpsi, bdsP0]
  push_cast
  rfl

theorem fbdGTail_eq (hl : 0 < lam) (hpsi : 0 < psi) (h : ℝ) :
    fbdGTail lam mu psi rho h = bdsGTail lam mu psi rho h := by
  show 1 / (fbdC1 lam mu psi * (1 + fbdC2 lam mu psi rho) *
    ((1 - fbdC2 lam mu psi rho) + (1 + fbdC2 lam mu psi rho) * Real.exp (fbdC1 lam mu psi * h)))
      = _
  rw [fbdC1_eq hl hpsi, fbdC2_eq hl hpsi, bdsGTail]

theorem fbdU_eq (hl : 0 < lam) (hpsi : 0 < psi) (t : ℝ) :
    fbdU lam mu psi rho t = agesU lam mu psi rho t := by
  unfold fbdU
  rw [fbdGTail_eq hl hpsi, fbdGTail_eq hl hpsi, agesU]

theorem fbdTip_eq (hl : 0 < lam) (hpsi : 0 < psi) (y : ℝ) :
    fbdTip lam mu psi rho y = saTip lam mu psi rho 0 y := by
  unfold fbdTip saTip
  by_cases h : y = 0
  · have hb : ExpLog.beq y (0 : ℝ) = true := by simp [ExpLog.beq, h]
    rw [hb, if_pos rfl, if_pos h]
    show ((4 : ℕ) : ℝ) * rho = _
    push_cast
    rfl
  · have hb : ExpLog.beq y (0 : ℝ) = false := by simp [ExpLog.beq, h]
    rw [hb, if_neg (by simp), if_neg h, fbdP0_eq hl hpsi, fbdG_eq hl hpsi]
    ring

/-! ### Lists of coefficients as polynomials -/

/-- The polynomial with the coefficients `p`, lowest degree first. -/
noncomputable def polyOf : List ℝ → ℝ[X]
  | [] => 0
  | a :: p => C a + X * polyOf p

theorem eval_polyOf (x : ℝ) : ∀ p : List ℝ, (polyOf p).eval x = polyEval x p
  | [] => by simp [polyOf, polyEval]
  | a :: p => by simp [polyOf, polyEval, eval_polyOf x p]

theorem polyOf_polyDerivFrom : ∀ (k : ℕ) (p : List ℝ),
    polyOf (polyDerivFrom k p) = C (k : ℝ) * polyOf p + X * derivative (polyOf p)
  | k, [] => by simp [polyOf, polyDerivFrom]
  | k, a :: p => by
    have h : polyDerivFrom k (a :: p) = ((k : ℝ) * a) :: polyDerivFrom (k + 1) p := rfl
    rw [h, polyOf, polyOf_polyDerivFrom (k + 1) p, polyOf]
    simp only [map_mul, map_add, map_natCast, derivative_add, derivative_C, derivative_mul,
      derivative_X, Nat.cast_add, Nat.cast_one, map_one]
    ring

theorem polyOf_polyDeriv : ∀ p : List ℝ, polyOf (polyDeriv p) = derivative (polyOf p)
  | [] => by simp [polyOf, polyDeriv]
  | a :: p => by
    have h : polyDeriv (a :: p) = polyDerivFrom 1 p := rfl
    rw [h, polyOf_polyDerivFrom, polyOf]
    simp only [Nat.cast_one, map_one, derivative_add, derivative_C, derivative_mul, derivative_X]
    ring

theorem polyOf_polyAdd : ∀ p q : List ℝ, polyOf (polyAdd p q) = polyOf p + polyOf q
  | [], q => by simp [polyAdd, polyOf]
  | a :: p, [] => by simp [polyAdd, polyOf]
  | a :: p, b :: q => by
    have h : polyAdd (a :: p) (b :: q) = (a + b) :: polyAdd p q := rfl
    rw [h, polyOf, polyOf_polyAdd p q, polyOf, polyOf, map_add]
    ring

theorem polyOf_map_mul (c : ℝ) : ∀ p : List ℝ, polyOf (p.map (c * ·)) = C c * polyOf p
  | [] => by simp [polyOf]
  | a :: p => by
    rw [List.map_cons, polyOf, polyOf_map_mul c p, polyOf, map_mul]
    ring

theorem polyOf_polyMulLin (a b : ℝ) (p : List ℝ) :
    polyOf (polyMulLin a b p) = (C a + C b * X) * polyOf p := by
  unfold polyMulLin
  rw [polyOf_polyAdd, polyOf_map_mul, polyOf, polyOf_map_mul, map_zero]
  ring

theorem polyOf_replicate_append (m : ℕ) (l : List ℝ) :
    polyOf (List.replicate m 0 ++ l) = X ^ m * polyOf l := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, polyOf, ih, map_zero]
    ring

theorem powN_eq (x : ℝ) : ∀ k : ℕ, powN x k = x ^ k
  | 0 => by simp [powN]
  | k + 1 => by rw [powN, powN_eq x k, pow_succ]; ring

theorem factN_eq : ∀ k : ℕ, factN k = k.factorial
  | 0 => rfl
  | k + 1 => by rw [factN, factN_eq k, Nat.factorial_succ]

theorem polyOf_agesStepL (hl : 0 < lam) (hpsi : 0 < psi) (s : ℝ) (p : List ℝ) :
    polyOf (agesStepL lam mu psi rho s p) = agesStep lam mu psi rho 0 s (polyOf p) := by
  unfold agesStepL agesStep
  rw [polyOf_polyMulLin, polyOf_polyMulLin, polyOf_polyDeriv, fbdU_eq hl hpsi, fbdTip_eq hl hpsi]
  simp only [map_neg, map_one, map_sub, map_mul, sub_zero, mul_one]
  ring

theorem polyOf_foldl_agesStepL (hl : 0 < lam) (hpsi : 0 < psi) : ∀ (L : List ℝ) (p : List ℝ),
    polyOf (L.foldl (fun p s => agesStepL lam mu psi rho s p) p)
      = L.foldl (fun P s => agesStep lam mu psi rho 0 s P) (polyOf p)
  | [], p => rfl
  | s :: L, p => by
    rw [List.foldl_cons, List.foldl_cons, polyOf_foldl_agesStepL hl hpsi L,
      polyOf_agesStepL hl hpsi]

/-- **The program's `Ψ` is the library's.** -/
theorem polyOf_agesPolyL (hl : 0 < lam) (hpsi : 0 < psi) (m : ℕ) (L : List ℝ) :
    polyOf (agesPolyL lam mu psi rho m L) = agesPoly lam mu psi rho 0 m L := by
  unfold agesPolyL agesPoly
  rw [polyOf_foldl_agesStepL hl hpsi, polyOf_replicate_append]
  congr 1
  have h : (ExpLog.ofNat (factN (m - 1)) : ℝ) * powN (ExpLog.ofNat 4 * rho) m
      = ((m - 1).factorial : ℝ) * (4 * rho) ^ m := by
    show ((factN (m - 1) : ℕ) : ℝ) * powN (((4 : ℕ) : ℝ) * rho) m = _
    rw [powN_eq, factN_eq]
    push_cast
    rfl
  rw [h, polyOf, polyOf, mul_zero, add_zero]
  ring

/-! ### The tree's ages -/

variable {ι : Type}

theorem length_leafHeights (t : HTree ℝ ι) : (leafHeights t).length = leafCount t := by
  induction t with
  | leaf => rfl
  | node h l r ihl ihr => simp [leafHeights, leafCount, ihl, ihr]

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A tree whose leaf ages are the ages `d` of the taxa has as many leaves as taxa. -/
theorem leafCount_eq_card_of_ages {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) :
    leafCount t = Fintype.card ι := by
  have := congrArg Multiset.card ht
  rw [Multiset.coe_card, length_leafHeights, Multiset.card_map] at this
  exact this

/-- The number of leaves at the present is the number of taxa at the present. -/
theorem extantCount_eq {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) :
    extantCount t = extantNum d := by
  have h1 : extantCount t = Multiset.card ((leafHeights t : Multiset ℝ).filter (· = 0)) := by
    unfold extantCount
    rw [Multiset.filter_coe, Multiset.coe_card]
    congr 2
  rw [h1, ht, Multiset.filter_map, Multiset.card_map, extantNum, Finset.card_def,
    Finset.filter_val]
  rfl

/-- The fossil ages of the tree, sorted, are those of the taxa. -/
theorem fossilAgesL_eq {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) :
    fossilAgesL t = fossilAges d := by
  set F := (leafHeights t).filter fun x => !ExpLog.beq x (0 : ℝ) with hF
  have hM : (F.mergeSort ExpLog.ble).Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
      (fun a b => by simpa using le_total a b) F
    simp only [decide_eq_true_eq] at this
    exact this
  have hS : (fossilAges d).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hperm : (F.mergeSort ExpLog.ble).Perm (fossilAges d) := by
    rw [← Multiset.coe_eq_coe]
    have h1 : ((F.mergeSort ExpLog.ble : List ℝ) : Multiset ℝ) = (F : Multiset ℝ) :=
      Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _)
    have h2 : (F : Multiset ℝ) = (leafHeights t : Multiset ℝ).filter (· ≠ 0) := by
      rw [hF, Multiset.filter_coe]
      congr 2
    rw [h1, h2, ht, Multiset.filter_map, fossilAges, Multiset.sort_eq, Finset.filter_val]
    rfl
  exact List.Perm.eq_of_pairwise' (r := (· ≤ ·)) hM hS hperm

/-! ### The normalisers -/

/-- **The program's normaliser given the origin is the library's**: for a tree whose leaf ages are
the ages `d` of the taxa, `exp (logFBDOriginNorm λ μ ψ ρ T t)` is the mass `saMeasure … T d univ`
of the labelled unoriented sampled-ancestor trees with those ages. -/
theorem fbdOriginNorm_eq (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {T : ℝ} {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i, d i < T) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logFBDOriginNorm lam mu psi rho T t))
      = fbdOriginAgesNorm lam mu psi rho 0 T d := by
  have hp := bdsrParams_zero hl hmu hpsi hrho.le hrho1
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hrho.le
  have hT : 0 ≤ T := (hd0 (Classical.arbitrary ι)).trans (hdT _).le
  have hg := bdsG_pos hc1 hc2 hT
  have hrec := fbdOriginAgesNorm_eq_rec hp hl hpsi hd0 hdT hinj hm
  have hpos := fbdOriginAgesNorm_pos_of_extant hp hl hpsi hrho hd0 hdT hinj hm
  rw [hrec, ENNReal.ofReal_pos] at hpos
  rw [hrec]
  congr 1
  unfold fbdOriginAgesRec at hpos ⊢
  set E := (derivative (agesPoly lam mu psi rho 0 (extantNum d) (fossilAges d))).eval
    (agesU lam mu psi rho T) with hE
  have hEpos : 0 < E := by
    by_contra h
    have : bdsG lam mu psi rho T * E / 2 ^ (Fintype.card ι - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hg.le (not_lt.1 h))
        (by positivity)
    linarith
  have hval : polyEval (fbdU lam mu psi rho T) (polyDeriv (treePoly lam mu psi rho t)) = E := by
    rw [← eval_polyOf, polyOf_polyDeriv, treePoly, polyOf_agesPolyL hl hpsi, extantCount_eq ht,
      fossilAgesL_eq ht, fbdU_eq hl hpsi]
  show Real.exp (Real.log (fbdG lam mu psi rho T)
      + Real.log (polyEval (fbdU lam mu psi rho T) (polyDeriv (treePoly lam mu psi rho t)))
      - ((leafCount t - 1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ)) = _
  rw [hval, fbdG_eq hl hpsi, leafCount_eq_card_of_ages ht, Real.exp_sub, Real.exp_add, Real.exp_log hg,
    Real.exp_log hEpos, mul_comm (_ : ℝ) (Real.log _), Real.exp_mul,
    Real.exp_log (by norm_num), Real.rpow_natCast]
  push_cast
  rfl

/-- **The program's normaliser given the root age is the library's**: for a tree on `n ≥ 2` taxa
whose leaf ages are the ages `d`, `exp (logFBDRootNorm λ μ ψ ρ t)` is the mass
`saRootMeasure … d R univ`, `R` the height of the tree. -/
theorem fbdRootNorm_eq (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) (hn : 2 ≤ Fintype.card ι) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < height t) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) (hc : (rho < 1 ∨ 0 < mu) ∨ 2 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logFBDRootNorm lam mu psi rho t))
      = fbdRootAgesNorm lam mu psi rho 0 (height t) d := by
  have hp := bdsrParams_zero hl hmu hpsi hrho.le hrho1
  have hrec := fbdRootAgesNorm_eq_rec hp hl hpsi hn hd0 hdR hinj hm
  have hpos := (fbdRootAgesNorm_pos_iff hp hl hpsi hrho hn hd0 hdR hinj).2 (by simpa using hc)
  rw [hrec, ENNReal.ofReal_pos] at hpos
  rw [hrec]
  congr 1
  unfold fbdRootAgesRec at hpos ⊢
  set E := (derivative (derivative (agesPoly lam mu psi rho 0 (extantNum d) (fossilAges d)))).eval
    (agesU lam mu psi rho (height t)) with hE
  have hEpos : 0 < E := by
    by_contra h
    have : E / 2 ^ (Fintype.card ι - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
    linarith
  have hval : polyEval (fbdU lam mu psi rho (height t))
      (polyDeriv (polyDeriv (treePoly lam mu psi rho t))) = E := by
    rw [← eval_polyOf, polyOf_polyDeriv, polyOf_polyDeriv, treePoly, polyOf_agesPolyL hl hpsi,
      extantCount_eq ht, fossilAgesL_eq ht, fbdU_eq hl hpsi]
  show Real.exp (Real.log (polyEval (fbdU lam mu psi rho (height t))
        (polyDeriv (polyDeriv (treePoly lam mu psi rho t))))
      - ((leafCount t - 1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ)) = _
  rw [hval, leafCount_eq_card_of_ages ht, Real.exp_sub, Real.exp_log hEpos,
    mul_comm (_ : ℝ) (Real.log _), Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  push_cast
  rfl

/-- **The program's normaliser with the origin integrated out is the library's**: for a tree whose
leaf ages are the ages `d` of the taxa, `exp (logFBDAgesNorm λ μ ψ ρ t)` is the mass
`fbdAgesMeasure … d univ`. -/
theorem fbdAgesNorm_eq (hl : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ}
    (ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d) (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logFBDAgesNorm lam mu psi rho t))
      = fbdAgesNorm lam mu psi rho 0 d := by
  have hp := bdsrParams_zero hl hmu hpsi hrho.le hrho1
  have hrec := fbdAgesNorm_eq_rec hp hl hpsi hd0 hinj hm
  have hpos := fbdAgesNorm_pos_of_extant hp hl hpsi hrho hd0 hinj hm
  rw [hrec, ENNReal.ofReal_pos] at hpos
  rw [hrec]
  congr 1
  unfold fbdAgesRec at hpos ⊢
  set E := (agesPoly lam mu psi rho 0 (extantNum d) (fossilAges d)).eval
    (lam * bdsGTail lam mu psi rho 0) with hE
  have hEpos : 0 < E := by
    by_contra h
    have : E / (lam * 2 ^ (Fintype.card ι - 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
    linarith
  have hval : polyEval (lam * fbdGTail lam mu psi rho 0) (treePoly lam mu psi rho t) = E := by
    rw [← eval_polyOf, treePoly, polyOf_agesPolyL hl hpsi, extantCount_eq ht, fossilAgesL_eq ht,
      fbdGTail_eq hl hpsi]
  show Real.exp (Real.log (polyEval (lam * fbdGTail lam mu psi rho 0) (treePoly lam mu psi rho t))
      - Real.log lam - ((leafCount t - 1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ)) = _
  rw [hval, leafCount_eq_card_of_ages ht, Real.exp_sub, Real.exp_sub, Real.exp_log hEpos,
    Real.exp_log hl, mul_comm (_ : ℝ) (Real.log _), Real.exp_mul, Real.exp_log (by norm_num),
    Real.rpow_natCast]
  push_cast
  rw [div_div]

end HTree

end PhyloLean
