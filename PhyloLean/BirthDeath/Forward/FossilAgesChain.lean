import PhyloLean.BirthDeath.Forward.FossilAgesCPP

/-!
# The tree given the taxa and their ages: the chain of the number of lineages

A simulator of the law of the fossilized birth-death tree given the origin, the taxa and their ages
(`fbdOriginAgesLaw`, `FBDGivenAges`) walks back from the present the number of lineages (#105). In
the time `u` of `FossilAgesRec` a bifurcation contributes `du` and nothing else, so `j` lineages
become `l` over a time `δ` with the weight

  `W(j, l, δ) = (∏_{i=l+1}^{j} i (i - 1)) δ^{j-l} / (j - l)! = j! C(j - 1, l - 1) δ^{j-l} / l!`

(`agesW`), a pair bifurcating with weight `2 du`; at the age `s` of a fossil it is a tip, one
lineage more, with weight `w(s) = saTip s`, or a sampled ancestor on one of the lineages, with
weight `ψ (1 - r)` each. `G` (`agesBack`) is the total weight of the ways from `j` lineages at a
time to one lineage at the origin: with no fossil left, `W(j, 1, u(T) - x)`, and with the fossil
ages `s :: L` left, youngest first,

  `G_{s :: L}(x, j) = Σ_{l=1}^{j} W(j, l, u(s) - x) (w(s) G_L(u(s), l + 1) + ψ (1 - r) l G_L(u(s), l))`.

The simulator draws each choice in proportion to its weight times the `G` of the state it leads
to.

**The table is the recursion of the normaliser.** The polynomial `E_j^x = (j - 1)! (y - x)^j`
(`agesE`) is the state of `j` lineages at the time `x`: one fossil sends it to
`Σ_l W(j, l, u(s) - x) (w(s) E_{l+1}^{u(s)} + ψ (1 - r) l E_l^{u(s)})` (`agesStep_agesE`), so `G` is
the recursion of `FossilAgesRec` started from it (`agesBack_eq`), and from the `m` lineages of the
present `Ψ'(u(T)) = (4 ρ)^m G(0, m)` (`derivative_agesPoly_eval_eq_agesBack`): the normaliser
given the origin is `Z_T(d) = g(T) (4 ρ)^m G(0, m) / 2^{n-1}` (`fbdOriginAgesNorm_eq_agesBack`).

| Object | Meaning |
|---|---|
| `agesW j l δ` | the weight of `j` lineages becoming `l` over the time `δ` |
| `agesBack … uT L x j` | `G`: the weight of the ways from `j` lineages at the time `x`, the fossil ages `L` left, to one lineage at `uT` |
| `agesE x j` | `(j - 1)! (y - x)^j`, the state of `j` lineages at the time `x` |
| `agesFold … L P` | the recursion of `FossilAgesRec` over the fossil ages `L` from `P` |

| Theorem | Statement |
|---|---|
| `agesStep_agesE` | one fossil, on the state of `j` lineages |
| `agesBack_eq` | **`G_L(x, j) = (Ψ_L[E_j^x])'(uT)`** |
| `derivative_agesPoly_eval_eq_agesBack` | **`Ψ'(u(T)) = (4 ρ)^m G(0, m)`** |
| `fbdOriginAgesNorm_eq_agesBack` | **`Z_T(d) = g(T) (4 ρ)^m G(0, m) / 2^{n-1}`** |
| `agesBack_nonneg` | **the weights are nonnegative**, the fossil ages left in increasing order below the origin |
| `sum_agesBack_count_div` | **the probabilities of the number of lineages just younger than the next fossil sum to one** |
| `agesBack_present_pos` | **the weight at the present is positive**, for `ρ < 1` or `μ + r ψ > 0` |

**The choices are probabilities.** The weights are nonnegative, the weight at the present is
positive, and each choice is drawn in proportion to its weight times the `G` of the state it leads
to, which sum to the `G` of the current state by the definition of `G`. That the tree drawn has
the law `fbdOriginAgesLaw` is not proved here.
-/

open MeasureTheory Polynomial
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-- The weight of `j` lineages becoming `l` over the time `δ`: `j! C(j - 1, l - 1) δ^{j-l} / l!`. -/
noncomputable def agesW (j l : ℕ) (δ : ℝ) : ℝ :=
  j.factorial * (j - 1).choose (l - 1) / l.factorial * δ ^ (j - l)

variable (lam mu psi rho r) in
/-- `G`: the total weight of the ways from `j` lineages at the time `x`, with the fossil ages `L`
left, youngest first, to one lineage at the time `uT` of the origin. The sum is over `l = i + 1`
lineages just younger than the fossil. -/
noncomputable def agesBack (uT : ℝ) : List ℝ → ℝ → ℕ → ℝ
  | [], x, j => agesW j 1 (uT - x)
  | s :: L, x, j =>
      ∑ i ∈ Finset.range j, agesW j (i + 1) (agesU lam mu psi rho s - x) *
        (saTip lam mu psi rho r s * agesBack uT L (agesU lam mu psi rho s) (i + 2)
          + psi * (1 - r) * (i + 1 : ℕ) * agesBack uT L (agesU lam mu psi rho s) (i + 1))

/-- `(j - 1)! (y - x)^j`: the state of `j` lineages at the time `x`. -/
noncomputable def agesE (x : ℝ) (j : ℕ) : ℝ[X] := C ((j - 1).factorial : ℝ) * (X - C x) ^ j

variable (lam mu psi rho r) in
/-- The recursion of `FossilAgesRec` over the fossil ages `L`, youngest first, from `P`. -/
noncomputable def agesFold (L : List ℝ) (P : ℝ[X]) : ℝ[X] :=
  L.foldl (fun P s => agesStep lam mu psi rho r s P) P

theorem agesStep_add (s : ℝ) (P Q : ℝ[X]) :
    agesStep lam mu psi rho r s (P + Q)
      = agesStep lam mu psi rho r s P + agesStep lam mu psi rho r s Q := by
  simp only [agesStep, derivative_add]; ring

theorem agesStep_C_mul (s c : ℝ) (P : ℝ[X]) :
    agesStep lam mu psi rho r s (C c * P) = C c * agesStep lam mu psi rho r s P := by
  simp only [agesStep, derivative_C_mul]; ring

theorem agesFold_add (L : List ℝ) (P Q : ℝ[X]) :
    agesFold lam mu psi rho r L (P + Q)
      = agesFold lam mu psi rho r L P + agesFold lam mu psi rho r L Q := by
  induction L generalizing P Q with
  | nil => rfl
  | cons s L ih => simp only [agesFold, List.foldl_cons] at ih ⊢; rw [agesStep_add, ih]

theorem agesFold_C_mul (L : List ℝ) (c : ℝ) (P : ℝ[X]) :
    agesFold lam mu psi rho r L (C c * P) = C c * agesFold lam mu psi rho r L P := by
  induction L generalizing P with
  | nil => rfl
  | cons s L ih => simp only [agesFold, List.foldl_cons] at ih ⊢; rw [agesStep_C_mul, ih]

theorem agesFold_zero (L : List ℝ) : agesFold lam mu psi rho r L 0 = 0 := by
  have h := agesFold_C_mul (lam := lam) (mu := mu) (psi := psi) (rho := rho) (r := r) L 0 0
  simpa using h

theorem agesFold_sum {α : Type*} (L : List ℝ) (S : Finset α) (f : α → ℝ[X]) :
    agesFold lam mu psi rho r L (∑ a ∈ S, f a) = ∑ a ∈ S, agesFold lam mu psi rho r L (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [agesFold_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, agesFold_add, ih]

/-- **One fossil, on the state of `j` lineages**: with `δ = u(s) - x`,
`Σ_l W(j, l, δ) (w(s) E_{l+1}^{u(s)} + ψ (1 - r) l E_l^{u(s)})`, `l = i + 1`. -/
theorem agesStep_agesE (s x : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    agesStep lam mu psi rho r s (agesE x j)
      = ∑ i ∈ Finset.range j, C (agesW j (i + 1) (agesU lam mu psi rho s - x)) *
          (C (saTip lam mu psi rho r s) * agesE (agesU lam mu psi rho s) (i + 2)
            + C (psi * (1 - r) * (i + 1 : ℕ)) * agesE (agesU lam mu psi rho s) (i + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  unfold agesStep
  set u := agesU lam mu psi rho s with hu
  set a := psi * (1 - r) with ha
  set w := saTip lam mu psi rho r s with hw
  have hX : (X - C x : ℝ[X]) = (X - C u) + C (u - x) := by rw [C_sub]; ring
  have hd : derivative (agesE x (n + 1))
      = C ((n + 1).factorial : ℝ) * ∑ i ∈ Finset.range (n + 1),
          (X - C u) ^ i * C (u - x) ^ (n - i) * C ((n.choose i : ℕ) : ℝ) := by
    simp only [agesE, derivative_C_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel]
    rw [hX, add_pow, Nat.factorial_succ]
    simp only [Nat.cast_mul, map_mul, map_natCast, Nat.cast_add, Nat.cast_one]
    ring
  rw [hd, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : ((i + 1).factorial : ℝ) ≠ 0 := by positivity
  have h0 : (i.factorial : ℝ) ≠ 0 := by positivity
  have h3 : n + 1 - (i + 1) = n - i := by omega
  set K : ℝ := (n + 1).factorial * (n.choose i : ℕ) * (u - x) ^ (n - i) with hK
  have hK1 : agesW (n + 1) (i + 1) (u - x) * ((i + 1).factorial : ℝ) = K := by
    simp only [agesW, Nat.add_sub_cancel, h3, hK]
    field_simp
  have hK2 : agesW (n + 1) (i + 1) (u - x) * (a * ((i + 1 : ℕ) : ℝ)) * (i.factorial : ℝ) = a * K := by
    rw [← hK1, Nat.factorial_succ]
    push_cast
    ring
  have hR : C (agesW (n + 1) (i + 1) (u - x)) *
        (C w * agesE u (i + 2) + C (a * ((i + 1 : ℕ) : ℝ)) * agesE u (i + 1))
      = C (agesW (n + 1) (i + 1) (u - x) * ((i + 1).factorial : ℝ)) * C w * (X - C u) ^ (i + 2)
        + C (agesW (n + 1) (i + 1) (u - x) * (a * ((i + 1 : ℕ) : ℝ)) * (i.factorial : ℝ))
          * (X - C u) ^ (i + 1) := by
    have e2 : i + 2 - 1 = i + 1 := by omega
    simp only [agesE, e2, Nat.add_sub_cancel, map_mul]
    ring
  rw [hR, hK1, hK2, hK]
  simp only [map_mul, map_pow]
  ring

/-- **`G` is the recursion started from the state of `j` lineages**:
`G_L(x, j) = (Ψ_L[E_j^x])'(uT)`. -/
theorem agesBack_eq (uT : ℝ) (L : List ℝ) (x : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    agesBack lam mu psi rho r uT L x j
      = (derivative (agesFold lam mu psi rho r L (agesE x j))).eval uT := by
  induction L generalizing x j with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    simp [agesBack, agesFold, agesE, agesW, derivative_X_sub_C_pow, Nat.factorial_succ]
    ring
  | cons s L ih =>
    have hfold : agesFold lam mu psi rho r (s :: L) (agesE x j)
        = agesFold lam mu psi rho r L (agesStep lam mu psi rho r s (agesE x j)) := rfl
    rw [hfold, agesStep_agesE s x hj, agesFold_sum, derivative_sum, eval_finsetSum]
    simp only [agesBack]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [agesFold_C_mul, agesFold_add, agesFold_C_mul, agesFold_C_mul, ih _ (by omega),
      ih _ (by omega)]
    simp only [derivative_C_mul, derivative_add, eval_mul, eval_add, eval_C]

/-- **The table at the present is the derivative of `Ψ` at the origin**:
`Ψ'(uT) = (4 ρ)^m G(0, m)`, for `m ≥ 1` extant taxa. -/
theorem derivative_agesPoly_eval_eq_agesBack (uT : ℝ) (L : List ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (derivative (agesPoly lam mu psi rho r m L)).eval uT
      = (4 * rho) ^ m * agesBack lam mu psi rho r uT L 0 m := by
  have h0 : (C (((m - 1).factorial : ℝ) * (4 * rho) ^ m) * X ^ m : ℝ[X])
      = C ((4 * rho) ^ m) * agesE 0 m := by
    simp only [agesE, C_0, sub_zero, map_mul]; ring
  rw [agesBack_eq uT L 0 hm]
  unfold agesPoly
  rw [h0]
  change (derivative (agesFold lam mu psi rho r L (C ((4 * rho) ^ m) * agesE 0 m))).eval uT = _
  rw [agesFold_C_mul, derivative_C_mul, eval_mul, eval_C]

section Labelled

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The normaliser given the origin is the table at the present**:
`Z_T(d) = g(T) (4 ρ)^m G(0, m) / 2^{n-1}`, for `BdsrParams`, `λ, ψ > 0`, ages in `[0, T)` with the
nonzero (fossil) ages distinct, and at least one sample at the present. -/
theorem fbdOriginAgesNorm_eq_agesBack (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    fbdOriginAgesNorm lam mu psi rho r T d
      = ENNReal.ofReal (bdsG lam mu psi rho T * ((4 * rho) ^ extantNum d *
          agesBack lam mu psi rho r (agesU lam mu psi rho T) (fossilAges d) 0 (extantNum d))
          / 2 ^ (Fintype.card ι - 1)) := by
  rw [fbdOriginAgesNorm_eq_rec hp hl hpsi hd0 hdT hinj hm, fbdOriginAgesRec,
    derivative_agesPoly_eval_eq_agesBack _ _ hm]

end Labelled

/-! ### The choices of the simulator are probabilities -/

theorem agesW_nonneg (j l : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ agesW j l δ := by
  unfold agesW; positivity

/-- The fossil ages `L` left are in increasing order from the age `a`, and at most `T`. -/
def AgesOrdered (T : ℝ) : List ℝ → ℝ → Prop
  | [], a => a ≤ T
  | s :: L, a => a ≤ s ∧ AgesOrdered T L s

theorem agesBack_cons (uT s : ℝ) (L : List ℝ) (x : ℝ) (j : ℕ) :
    agesBack lam mu psi rho r uT (s :: L) x j
      = ∑ i ∈ Finset.range j, agesW j (i + 1) (agesU lam mu psi rho s - x) *
          (saTip lam mu psi rho r s * agesBack lam mu psi rho r uT L (agesU lam mu psi rho s) (i + 2)
            + psi * (1 - r) * (i + 1 : ℕ)
              * agesBack lam mu psi rho r uT L (agesU lam mu psi rho s) (i + 1)) := rfl

/-- **The weights are nonnegative**: from an age `a ≥ 0`, with the fossil ages left in increasing
order below the origin. -/
theorem agesBack_nonneg (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    {T : ℝ} (L : List ℝ) {a : ℝ} (ha : 0 ≤ a) (h : AgesOrdered T L a) (j : ℕ) :
    0 ≤ agesBack lam mu psi rho r (agesU lam mu psi rho T) L (agesU lam mu psi rho a) j := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  induction L generalizing a j with
  | nil =>
    exact agesW_nonneg _ _ (sub_nonneg.2 (agesU_mono hl hc1 hc2 ha h))
  | cons s L ih =>
    obtain ⟨has, hL⟩ := h
    have hs : 0 ≤ s := ha.trans has
    rw [agesBack_cons]
    refine Finset.sum_nonneg fun i _ => mul_nonneg
      (agesW_nonneg _ _ (sub_nonneg.2 (agesU_mono hl hc1 hc2 ha has))) (add_nonneg ?_ ?_)
    · exact mul_nonneg (saTip_nonneg hp hl hpsi hs) (ih hs hL _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg hpsi.le (sub_nonneg.2 hp.r_le_one))
        (Nat.cast_nonneg _)) (ih hs hL _)

/-- **The numbers of lineages just younger than the next fossil have probabilities that sum to
one**: each `l = i + 1` in proportion to `W(j, l, δ)` times the weight of what follows. -/
theorem sum_agesBack_count_div (uT s : ℝ) (L : List ℝ) (x : ℝ) (j : ℕ)
    (h : agesBack lam mu psi rho r uT (s :: L) x j ≠ 0) :
    ∑ i ∈ Finset.range j, agesW j (i + 1) (agesU lam mu psi rho s - x) *
        (saTip lam mu psi rho r s * agesBack lam mu psi rho r uT L (agesU lam mu psi rho s) (i + 2)
          + psi * (1 - r) * (i + 1 : ℕ)
            * agesBack lam mu psi rho r uT L (agesU lam mu psi rho s) (i + 1))
        / agesBack lam mu psi rho r uT (s :: L) x j = 1 := by
  rw [← Finset.sum_div, ← agesBack_cons, div_self h]

section Labelled

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The weight at the present is positive**, for `λ, ψ, ρ > 0` with `ρ < 1` or `μ + r ψ > 0`,
ages in `[0, T)` with the nonzero (fossil) ages distinct, and at least one sample at the present:
the simulator has a tree to draw. -/
theorem agesBack_present_pos (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {T : ℝ} {d : ι → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    0 < agesBack lam mu psi rho r (agesU lam mu psi rho T) (fossilAges d) 0 (extantNum d) := by
  have hpos := fbdOriginAgesNorm_pos hp hl hpsi hrho hc hd0 hdT
  rw [fbdOriginAgesNorm_eq_agesBack hp hl hpsi hd0 hdT hinj hm, ENNReal.ofReal_pos] at hpos
  by_contra hneg
  rw [not_lt] at hneg
  have hT : 0 ≤ T := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hd0 i).trans (hdT i).le
  have hg : 0 ≤ bdsG lam mu psi rho T :=
    (bdsG_pos (bdsC1_pos (mu := mu) hl hpsi) (bdsC2_gt (mu := mu) hl hpsi hrho.le) hT).le
  have h4 : 0 ≤ (4 * rho) ^ extantNum d := by positivity
  have : bdsG lam mu psi rho T * ((4 * rho) ^ extantNum d *
      agesBack lam mu psi rho r (agesU lam mu psi rho T) (fossilAges d) 0 (extantNum d))
      / 2 ^ (Fintype.card ι - 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hg (mul_nonpos_of_nonneg_of_nonpos h4 hneg)) (by positivity)
  linarith

end Labelled

end PhyloLean
