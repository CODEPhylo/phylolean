import PhyloLean.BirthDeath.Forward.FossilAgesCPP
import PhyloLean.BirthDeath.Forward.FBDAgesCorner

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
| `agesW_mul_factorial` | `W(j, l, δ) (j - l)! = δ^{j-l} 2^{j-l} ∏ C(c, 2)`: the times in increasing order and the sequences of pairs |
| `agesBack_pos` | the weights are positive from at least one lineage, the fossil ages in strictly increasing order |
| `agesPathProb_eq_weight` | **the probability density of a path of the simulator is the weight of the tree it builds over `G`** |
| `agesPathWeight_eq` | the weight of a path is `2^b (ψ (1 - r))^{|A|} ∏ w(s)`, `b` bifurcations, sampled ancestors `A`, the product over the fossil tips |
| `fbdOriginAgesLaw_ancestors_apply` | **the law, ancestor set by ancestor set and ranked tree by ranked tree, has the density `W_A / (g(T) G(0, m))` times `g(T) ∏ λ g(x)`** over the bifurcations |

**The choices are probabilities.** The weights are nonnegative, the weight at the present is
positive, and each choice is drawn in proportion to its weight times the `G` of the state it leads
to, which sum to the `G` of the current state by the definition of `G`.

**The density of a path is the density of its tree.** A path of the simulator (`agesPathProb`)
lists for each fossil the number of lineages just younger than it and whether it is a sampled
ancestor, with the bifurcations at given times in increasing order and of given pairs, and the
lineage of each sampled ancestor. The probabilities of its choices telescope to `2^b (ψ (1 -
r))^{|A|} ∏ w(s) / G(0, m)` in the time `u` (`agesPathProb_eq_weight`, `agesPathWeight_eq`). The
law has, on the ranked trees that carry the sampled ancestors `A`, the density `W_A / (g(T) G(0,
m)) · g(T) ∏ λ g(x)` in the heights `x` of the bifurcations (`fbdOriginAgesLaw_ancestors_apply`),
with `W_A = 2^{n-1-|A|} (ψ (1 - r))^{|A|} ∏ w(s)` and `du = λ g(x) dx`: the same.

Not proved here: that the paths of the simulator and the trees correspond one to one, a path being
the ranked tree with its heights of the tree it builds, so that the two densities are densities
of the same measure. With it the tree drawn has the law `fbdOriginAgesLaw`.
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

/-! ### The probability of a path of the simulator -/

/-- The number of sequences of pairs that take `j` lineages to `l`: `∏ C(c, 2)` over the numbers
`c` of lineages from `l + 1` to `j`. -/
noncomputable def agesPairs (j l : ℕ) : ℝ := ∏ c ∈ Finset.Ioc l j, ((c : ℝ) * (c - 1) / 2)

theorem agesPairs_pos {j l : ℕ} (hl : 1 ≤ l) : 0 < agesPairs j l := by
  refine Finset.prod_pos fun c hc => ?_
  have hc2 : (2 : ℝ) ≤ c := by
    have : 2 ≤ c := by have := (Finset.mem_Ioc.1 hc).1; omega
    exact_mod_cast this
  have : (0 : ℝ) < c - 1 := by linarith
  positivity

theorem agesW_self (l : ℕ) (δ : ℝ) : agesW (l + 1) (l + 1) δ = 1 := by
  unfold agesW
  have : ((l + 1).factorial : ℝ) ≠ 0 := by positivity
  simp [this]

theorem agesW_succ (i k : ℕ) (δ : ℝ) :
    agesW (i + 1 + (k + 1)) (i + 1) δ * (k + 1 : ℕ)
      = agesW (i + 1 + k) (i + 1) δ * δ * (((i + k + 2 : ℕ) : ℝ) * ((i + k + 2 : ℕ) - 1)) := by
  unfold agesW
  have e1 : i + 1 + (k + 1) - 1 = i + k + 1 := by omega
  have e2 : i + 1 + k - 1 = i + k := by omega
  have e3 : i + 1 + (k + 1) - (i + 1) = k + 1 := by omega
  have e4 : i + 1 + k - (i + 1) = k := by omega
  have e5 : i + 1 + (k + 1) = (i + k + 1) + 1 := by omega
  have e6 : i + 1 + k = i + k + 1 := by omega
  have hch : (((i + k + 1).choose i : ℕ) : ℝ) * (k + 1 : ℕ) = ((i + k).choose i : ℕ) * (i + k + 1 : ℕ) := by
    have h := Nat.choose_mul_succ_eq (i + k) i
    have e : i + k + 1 - i = k + 1 := by omega
    rw [e] at h
    exact_mod_cast h.symm
  have hfac : (((i + k + 1 + 1).factorial : ℕ) : ℝ) = ((i : ℝ) + k + 2) * (i + k + 1).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [e1, e2, e3, e4, e5, e6, hfac, pow_succ]
  push_cast at hch ⊢
  linear_combination
    (((i : ℝ) + k + 2) * ((i + k + 1).factorial : ℝ) / ((i + 1).factorial : ℝ) * δ ^ k * δ) * hch

/-- **`W` is the sorted times and the sequences of pairs**: `W(j, l, δ) (j - l)! = δ^{j-l} ∏
c (c - 1)` over the numbers of lineages `c` from `l + 1` to `j`: the volume `δ^{j-l} / (j - l)!` of
the times in increasing order, and the weight `2` of each of the `C(c, 2)` pairs. -/
theorem agesW_mul_factorial (i : ℕ) (δ : ℝ) : ∀ k : ℕ,
    agesW (i + 1 + k) (i + 1) δ * k.factorial = δ ^ k * 2 ^ k * agesPairs (i + 1 + k) (i + 1)
  | 0 => by simp [agesW_self, agesPairs]
  | k + 1 => by
    have ih := agesW_mul_factorial i δ k
    have hp : agesPairs (i + 1 + (k + 1)) (i + 1)
        = agesPairs (i + 1 + k) (i + 1) * (((i + k + 2 : ℕ) : ℝ) * ((i + k + 2 : ℕ) - 1) / 2) := by
      unfold agesPairs
      rw [← add_assoc, Finset.prod_Ioc_succ_top (by omega)]
      have e : i + 1 + k + 1 = i + k + 2 := by omega
      rw [e]
    rw [Nat.factorial_succ, hp]
    have h := agesW_succ i k δ
    push_cast at h ih ⊢
    linear_combination (k.factorial : ℝ) * h + δ * (((i : ℝ) + k + 2) * (i + k + 2 - 1)) * ih

variable (lam mu psi rho r) in
/-- The weight of what follows the fossil at the age `s` reached with `i + 1` lineages: a tip, to
`i + 2` lineages, or a sampled ancestor on one of the `i + 1`. -/
noncomputable def agesNext (uT s : ℝ) (L : List ℝ) (i : ℕ) : ℝ :=
  saTip lam mu psi rho r s * agesBack lam mu psi rho r uT L (agesU lam mu psi rho s) (i + 2)
    + psi * (1 - r) * (i + 1 : ℕ)
      * agesBack lam mu psi rho r uT L (agesU lam mu psi rho s) (i + 1)

variable (lam mu psi rho r) in
/-- **The probability density of a path of the simulator**, from `j` lineages at the time `x`. A
path lists, for each fossil in order of age, its age `s`, the number `i + 1` of lineages just
younger than it, and whether it is a sampled ancestor. Its density, in the time `u` of the
bifurcations, is the product of the probabilities of the choices:

* `i + 1` lineages, with probability `W(j, i + 1, δ) next / G`;
* the `j - i - 1` bifurcations at given times in increasing order, uniform on the interval, with
  density `(j - i - 1)! / δ^{j-i-1}`, each of a given pair, uniform, with probability `1 / C(c, 2)`;
* the fossil a tip, with probability `w(s) G(i + 2) / next`, or a sampled ancestor, with
  probability `ψ (1 - r) (i + 1) G(i + 1) / next`, on a given lineage, uniform;

and after the last fossil the `j - 1` bifurcations to the origin. -/
noncomputable def agesPathProb (uT : ℝ) : List (ℝ × ℕ × Bool) → ℝ → ℕ → ℝ
  | [], x, j => (j - 1).factorial / (uT - x) ^ (j - 1) / agesPairs j 1
  | (s, i, b) :: P, x, j =>
      agesW j (i + 1) (agesU lam mu psi rho s - x)
          * agesNext lam mu psi rho r uT s (P.map Prod.fst) i
          / agesBack lam mu psi rho r uT (s :: P.map Prod.fst) x j
        * ((j - (i + 1)).factorial / (agesU lam mu psi rho s - x) ^ (j - (i + 1))
            / agesPairs j (i + 1))
        * (if b then
            psi * (1 - r) * (i + 1 : ℕ)
                * agesBack lam mu psi rho r uT (P.map Prod.fst) (agesU lam mu psi rho s) (i + 1)
                / agesNext lam mu psi rho r uT s (P.map Prod.fst) i * (1 / (i + 1 : ℕ))
          else
            saTip lam mu psi rho r s
                * agesBack lam mu psi rho r uT (P.map Prod.fst) (agesU lam mu psi rho s) (i + 2)
                / agesNext lam mu psi rho r uT s (P.map Prod.fst) i)
        * agesPathProb uT P (agesU lam mu psi rho s) (if b then i + 1 else i + 2)

variable (lam mu psi rho r) in
/-- **The weight of the tree a path builds**: `2` for each bifurcation, `ψ (1 - r)` for each
sampled ancestor and `w(s)` for each fossil tip. -/
noncomputable def agesPathWeight : List (ℝ × ℕ × Bool) → ℕ → ℝ
  | [], j => 2 ^ (j - 1)
  | (s, i, b) :: P, j =>
      2 ^ (j - (i + 1)) * (if b then psi * (1 - r) else saTip lam mu psi rho r s)
        * agesPathWeight P (if b then i + 1 else i + 2)

variable (lam mu psi rho r) in
/-- A path the simulator can take from `j` lineages at the time `x`: no more lineages after the
bifurcations than before, the times of the fossils apart, and the weights it divides by not zero. -/
def AgesPathOK (uT : ℝ) : List (ℝ × ℕ × Bool) → ℝ → ℕ → Prop
  | [], x, j => 1 ≤ j ∧ uT - x ≠ 0
  | (s, i, b) :: P, x, j =>
      i < j ∧ agesU lam mu psi rho s - x ≠ 0
        ∧ agesNext lam mu psi rho r uT s (P.map Prod.fst) i ≠ 0
        ∧ agesBack lam mu psi rho r uT (P.map Prod.fst) (agesU lam mu psi rho s)
            (if b then i + 1 else i + 2) ≠ 0
        ∧ AgesPathOK uT P (agesU lam mu psi rho s) (if b then i + 1 else i + 2)

/-- **The probability density of a path is the weight of its tree over `G`**: the probabilities
of the choices telescope. -/
theorem agesPathProb_eq (uT : ℝ) : ∀ (P : List (ℝ × ℕ × Bool)) (x : ℝ) (j : ℕ),
    AgesPathOK lam mu psi rho r uT P x j →
    agesPathProb lam mu psi rho r uT P x j
      = agesPathWeight lam mu psi rho r P j
        / agesBack lam mu psi rho r uT (P.map Prod.fst) x j
  | [], x, j, h => by
    obtain ⟨hj, hδ⟩ := h
    obtain ⟨k, rfl⟩ : ∃ k, j = 0 + 1 + k := ⟨j - 1, by omega⟩
    have hW := agesW_mul_factorial 0 (uT - x) k
    have hpp := agesPairs_pos (j := 0 + 1 + k) (l := 0 + 1) le_rfl
    have hk : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have e : 0 + 1 + k - 1 = k := by omega
    simp only [agesPathProb, agesPathWeight, List.map_nil, agesBack, e]
    have hWv : agesW (0 + 1 + k) (0 + 1) (uT - x)
        = (uT - x) ^ k * 2 ^ k * agesPairs (0 + 1 + k) (0 + 1) / k.factorial := by
      rw [eq_div_iff hk]; exact hW
    rw [show agesW (0 + 1 + k) 1 (uT - x) = agesW (0 + 1 + k) (0 + 1) (uT - x) from rfl, hWv]
    have hδk : (uT - x) ^ k ≠ 0 := pow_ne_zero _ hδ
    rw [show agesPairs (0 + 1 + k) 1 = agesPairs (0 + 1 + k) (0 + 1) from rfl]
    field_simp
  | (s, i, b) :: P, x, j, h => by
    obtain ⟨hij, hδ, hN, hG', hP⟩ := h
    obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - (i + 1), by omega⟩
    have ih := agesPathProb_eq uT P (agesU lam mu psi rho s) (if b then i + 1 else i + 2) hP
    have hW := agesW_mul_factorial i (agesU lam mu psi rho s - x) k
    have hpp := agesPairs_pos (j := i + 1 + k) (l := i + 1) (by omega)
    have e : i + 1 + k - (i + 1) = k := by omega
    have hδk : (agesU lam mu psi rho s - x) ^ k ≠ 0 := pow_ne_zero _ hδ
    have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [agesPathProb, agesPathWeight, List.map_cons, e]
    rw [ih]
    set W := agesW (i + 1 + k) (i + 1) (agesU lam mu psi rho s - x)
    set N := agesNext lam mu psi rho r uT s (P.map Prod.fst) i
    set Gc := agesBack lam mu psi rho r uT (s :: P.map Prod.fst) x (i + 1 + k)
    set wt := agesPathWeight lam mu psi rho r P (if b then i + 1 else i + 2)
    set pr := agesPairs (i + 1 + k) (i + 1)
    set δ := agesU lam mu psi rho s - x
    have hW2 : W * ((k.factorial : ℝ) / δ ^ k / pr) = 2 ^ k := by
      have : W * (k.factorial : ℝ) = δ ^ k * 2 ^ k * pr := hW
      field_simp
      linarith
    by_cases hGc : Gc = 0
    · simp [hGc]
    · cases b with
      | true =>
        simp only [ite_true] at hG' ⊢
        set G1 := agesBack lam mu psi rho r uT (P.map Prod.fst) (agesU lam mu psi rho s) (i + 1)
        have : W * N / Gc * ((k.factorial : ℝ) / δ ^ k / pr)
              * (psi * (1 - r) * ((i + 1 : ℕ) : ℝ) * G1 / N * (1 / ((i + 1 : ℕ) : ℝ))) * (wt / G1)
            = W * ((k.factorial : ℝ) / δ ^ k / pr) * (psi * (1 - r)) * wt / Gc := by
          field_simp
        rw [this, hW2]
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hG' ⊢
        set G2 := agesBack lam mu psi rho r uT (P.map Prod.fst) (agesU lam mu psi rho s) (i + 2)
        have : W * N / Gc * ((k.factorial : ℝ) / δ ^ k / pr)
              * (saTip lam mu psi rho r s * G2 / N) * (wt / G2)
            = W * ((k.factorial : ℝ) / δ ^ k / pr) * saTip lam mu psi rho r s * wt / Gc := by
          field_simp
        rw [this, hW2]

/-- The fossil ages `L` left are in strictly increasing order from the age `a`, and below `T`. -/
def AgesStrict (T : ℝ) : List ℝ → ℝ → Prop
  | [], a => a < T
  | s :: L, a => a < s ∧ AgesStrict T L s

/-- **The weights are positive** from at least one lineage, for `λ, ψ, ρ > 0` with `ρ < 1` or
`μ + r ψ > 0`, the fossil ages left in strictly increasing order below the origin. -/
theorem agesBack_pos (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {T : ℝ} (L : List ℝ) {a : ℝ}
    (ha : 0 ≤ a) (h : AgesStrict T L a) {j : ℕ} (hj : 1 ≤ j) :
    0 < agesBack lam mu psi rho r (agesU lam mu psi rho T) L (agesU lam mu psi rho a) j := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  induction L generalizing a j with
  | nil =>
    have hδ : 0 < agesU lam mu psi rho T - agesU lam mu psi rho a :=
      sub_pos.2 (agesU_lt hl hc1 hc2 ha h)
    have hch : (0 : ℝ) < ((j - 1).choose (1 - 1) : ℕ) := by simp
    show 0 < agesW j 1 _
    unfold agesW
    exact mul_pos (div_pos (mul_pos (by positivity) hch) (by positivity)) (pow_pos hδ _)
  | cons s L ih =>
    obtain ⟨has, hL⟩ := h
    have hs : 0 ≤ s := ha.trans has.le
    have hδ : 0 ≤ agesU lam mu psi rho s - agesU lam mu psi rho a :=
      sub_nonneg.2 (agesU_lt hl hc1 hc2 ha has).le
    have hw : 0 < saTip lam mu psi rho r s := saTip_pos_of_corner hp hl hpsi hrho hc hs
    have ha' : 0 ≤ psi * (1 - r) := mul_nonneg hpsi.le (sub_nonneg.2 hp.r_le_one)
    have hterm : ∀ i : ℕ, 0 < saTip lam mu psi rho r s
          * agesBack lam mu psi rho r (agesU lam mu psi rho T) L (agesU lam mu psi rho s) (i + 2)
        + psi * (1 - r) * (i + 1 : ℕ)
          * agesBack lam mu psi rho r (agesU lam mu psi rho T) L (agesU lam mu psi rho s) (i + 1) :=
      fun i => add_pos_of_pos_of_nonneg (mul_pos hw (ih hs hL (by omega)))
        (mul_nonneg (mul_nonneg ha' (Nat.cast_nonneg _)) (ih hs hL (by omega)).le)
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [agesBack_cons]
    refine Finset.sum_pos' (fun i _ => mul_nonneg (agesW_nonneg _ _ hδ) (hterm i).le)
      ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), ?_⟩
    rw [agesW_self, one_mul]
    exact hterm n

/-- The numbers of lineages of a path fit: after the bifurcations there are no more lineages than
before, and at least one. -/
def AgesPathFits : List (ℝ × ℕ × Bool) → ℕ → Prop
  | [], j => 1 ≤ j
  | (_, i, b) :: P, j => i < j ∧ AgesPathFits P (if b then i + 1 else i + 2)

theorem agesPathOK_of (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {T : ℝ} :
    ∀ (P : List (ℝ × ℕ × Bool)) {a : ℝ} {j : ℕ}, 0 ≤ a → AgesStrict T (P.map Prod.fst) a →
      AgesPathFits P j →
      AgesPathOK lam mu psi rho r (agesU lam mu psi rho T) P (agesU lam mu psi rho a) j
  | [], a, j, ha, h, hf =>
    ⟨hf, (sub_pos.2 (agesU_lt hl (bdsC1_pos (mu := mu) hl hpsi)
      (bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg) ha h)).ne'⟩
  | (s, i, b) :: P, a, j, ha, h, hf => by
    obtain ⟨has, hL⟩ := h
    obtain ⟨hij, hfP⟩ := hf
    have hs : 0 ≤ s := ha.trans has.le
    have hw : 0 < saTip lam mu psi rho r s := saTip_pos_of_corner hp hl hpsi hrho hc hs
    have ha' : 0 ≤ psi * (1 - r) := mul_nonneg hpsi.le (sub_nonneg.2 hp.r_le_one)
    have hG : ∀ n : ℕ, 1 ≤ n → 0 < agesBack lam mu psi rho r (agesU lam mu psi rho T)
        (P.map Prod.fst) (agesU lam mu psi rho s) n :=
      fun n hn => agesBack_pos hp hl hpsi hrho hc _ hs hL hn
    refine ⟨hij, (sub_pos.2 (agesU_lt hl (bdsC1_pos (mu := mu) hl hpsi)
      (bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg) ha has)).ne', ?_, ?_,
      agesPathOK_of hp hl hpsi hrho hc P hs hL hfP⟩
    · exact (add_pos_of_pos_of_nonneg (mul_pos hw (hG _ (by omega)))
        (mul_nonneg (mul_nonneg ha' (Nat.cast_nonneg _)) (hG _ (by omega)).le)).ne'
    · exact (hG _ (by split_ifs <;> omega)).ne'

/-- **The probability density of a path of the simulator is the weight of the tree it builds over
`G`**, for `λ, ψ, ρ > 0` with `ρ < 1` or `μ + r ψ > 0`, from the age `a ≥ 0`, the fossil ages in
strictly increasing order below the origin: from the present, `2^b (ψ (1 - r))^{|A|} ∏ w(s) /
G(0, m)` with `b` bifurcations, the sampled ancestors `A` and the product over the fossil tips. -/
theorem agesPathProb_eq_weight (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {T : ℝ} (P : List (ℝ × ℕ × Bool))
    {a : ℝ} {j : ℕ} (ha : 0 ≤ a) (h : AgesStrict T (P.map Prod.fst) a) (hf : AgesPathFits P j) :
    agesPathProb lam mu psi rho r (agesU lam mu psi rho T) P (agesU lam mu psi rho a) j
      = agesPathWeight lam mu psi rho r P j
        / agesBack lam mu psi rho r (agesU lam mu psi rho T) (P.map Prod.fst)
            (agesU lam mu psi rho a) j :=
  agesPathProb_eq _ P _ j (agesPathOK_of hp hl hpsi hrho hc P ha h hf)

/-- **The weight of a path in its numbers of bifurcations, sampled ancestors and fossil tips**:
`2^{j + t - 1} (ψ (1 - r))^{|A|} ∏ w(s)`, from `j` lineages with `t` fossil tips: the tree has
`j + t` tips and `|A|` sampled ancestors, so `j + t - 1` bifurcations. -/
theorem agesPathWeight_eq : ∀ (P : List (ℝ × ℕ × Bool)) (j : ℕ), AgesPathFits P j →
    agesPathWeight lam mu psi rho r P j
      = 2 ^ (j + P.countP (fun e => !e.2.2) - 1) * (psi * (1 - r)) ^ P.countP (fun e => e.2.2)
        * ((P.filter fun e => !e.2.2).map fun e => saTip lam mu psi rho r e.1).prod
  | [], j, _ => by simp [agesPathWeight]
  | (s, i, b) :: P, j, hf => by
    obtain ⟨hij, hfP⟩ := hf
    have ih := agesPathWeight_eq P _ hfP
    cases b with
    | true =>
      simp only [ite_true] at ih hfP
      simp only [agesPathWeight, ite_true, ih, List.countP_cons, Bool.not_true,
        Bool.false_eq_true, ite_false, add_zero, List.filter_cons]
      rw [show j + P.countP (fun e => !e.2.2) - 1
          = (j - (i + 1)) + (i + 1 + P.countP (fun e => !e.2.2) - 1) by omega, pow_add, pow_succ]
      ring
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ih hfP
      simp only [agesPathWeight, Bool.false_eq_true, ite_false, ih, List.countP_cons,
        Bool.not_false, ite_true, add_zero, List.filter_cons, List.map_cons, List.prod_cons]
      rw [show j + (P.countP (fun e => !e.2.2) + 1) - 1
          = (j - (i + 1)) + (i + 2 + P.countP (fun e => !e.2.2) - 1) by omega, pow_add]
      ring

/-! ### The law in the weights of the simulator -/

section Law

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable (lam mu psi rho r) in
/-- The weight of the taxa of a tree with the sampled ancestors `A`, as the simulator counts it:
`2^{n-1-|A|} (ψ (1 - r))^{|A|} ∏ w(d i)` over the fossil tips, a bifurcation counted `2`; written
as `2^{n-1}` times `ψ (1 - r) / 2` for each sampled ancestor and `saTip (d i)` for each fossil
tip. -/
noncomputable def agesTaxaWeight (d : ι → ℝ) (A : Finset ι) : ℝ :=
  2 ^ (Fintype.card ι - 1) * ∏ i, if i ∈ A then psi * (1 - r) / 2
    else if d i = 0 then 1 else saTip lam mu psi rho r (d i)

/-- The factor of the taxa of `saDens`, with the sampled ancestors among the fossils: the extant
taxa give `(4 ρ)^m`, and the rest is the weight of the simulator over `2^{n-1}`. -/
theorem saTaxa_eq_agesTaxaWeight (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) {A : Finset ι} (hA : ∀ a ∈ A, d a ≠ 0) :
    saTaxa lam mu psi rho r d A
      = ENNReal.ofReal ((4 * rho) ^ extantNum d / 2 ^ (Fintype.card ι - 1)
          * agesTaxaWeight lam mu psi rho r d A) := by
  have ha : 0 ≤ psi * (1 - r) / 2 :=
    div_nonneg (mul_nonneg hpsi.le (sub_nonneg.2 hp.r_le_one)) (by norm_num)
  have hf : ∀ i, (if i ∈ A then ENNReal.ofReal (psi * (1 - r) / 2)
        else ENNReal.ofReal (saTip lam mu psi rho r (d i)))
      = ENNReal.ofReal (if i ∈ A then psi * (1 - r) / 2 else saTip lam mu psi rho r (d i)) := by
    intro i; split_ifs <;> rfl
  have hprod : (∏ i, if i ∈ A then psi * (1 - r) / 2 else saTip lam mu psi rho r (d i))
      = (4 * rho) ^ extantNum d * ∏ i, if i ∈ A then psi * (1 - r) / 2
          else if d i = 0 then 1 else saTip lam mu psi rho r (d i) := by
    have hc : (4 * rho) ^ extantNum d = ∏ i, if d i = 0 then 4 * rho else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, extantNum]
    rw [hc, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A
    · simp [hi, hA i hi]
    · by_cases h0 : d i = 0
      · simp [hi, h0, saTip_zero]
      · simp [hi, h0]
  unfold saTaxa
  simp only [hf]
  rw [← ENNReal.ofReal_prod_of_nonneg, hprod, agesTaxaWeight]
  · congr 1
    field_simp
  · intro i _
    split_ifs
    · exact ha
    · exact saTip_nonneg hp hl hpsi (hd0 i)

open Classical in
/-- **The law, ancestor set by ancestor set and ranked tree by ranked tree, in the weights of the
simulator.** The trees with the sampled ancestors `A`, among the fossils, and their time-tree in
`S` have the probability

  `Σ_τ ∫ (W_A / (g(T) G(0, m))) · saHeights`

over the ranked trees `τ` that carry `A` and their valid heights: `saHeights` is `g(T)` times
`λ g(x)` for each bifurcation at the height `x`, so in the time `u` the density of a tree is
`2 du` for each bifurcation, `ψ (1 - r)` for each sampled ancestor and `w(s)` for each fossil tip,
over `G(0, m)`: the product of the weights of the choices of the simulator that build it. -/
theorem fbdOriginAgesLaw_ancestors_apply (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {T : ℝ} {d : ι → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d)
    {A : Finset ι} (hA : ∀ a ∈ A, d a ≠ 0) {S : Set (TimeTree ι)} (hS : MeasurableSet S) :
    fbdOriginAgesLaw lam mu psi rho r T d (Prod.mk A '' S)
      = ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ∫⁻ x in validHeights (saTimes d A) τ.1 ∩ treeOfHeights (saTimes d A) τ.1 ⁻¹' S,
            ENNReal.ofReal (agesTaxaWeight lam mu psi rho r d A
                / (bdsG lam mu psi rho T
                  * agesBack lam mu psi rho r (agesU lam mu psi rho T) (fossilAges d) 0
                      (extantNum d)))
              * saHeights lam mu psi rho T A τ.1 x
            ∂saHeightMeasure d A τ.1
        else 0 := by
  have hT : 0 ≤ T := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hd0 i).trans (hdT i).le
  have hg : 0 < bdsG lam mu psi rho T :=
    bdsG_pos (bdsC1_pos (mu := mu) hl hpsi) (bdsC2_gt (mu := mu) hl hpsi hrho.le) hT
  have hG := agesBack_present_pos hp hl hpsi hrho hc hd0 hdT hinj hm
  set G := agesBack lam mu psi rho r (agesU lam mu psi rho T) (fossilAges d) 0 (extantNum d)
  have hset : MeasurableSet (Prod.mk A '' S : Set (SATree ι)) := by
    have e : (Prod.mk A '' S : Set (SATree ι)) = Prod.fst ⁻¹' {A} ∩ Prod.snd ⁻¹' S := by
      ext ⟨B, t⟩
      simp only [Set.mem_image, Prod.mk.injEq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨t', ht', rfl, rfl⟩; exact ⟨rfl, ht'⟩
      · rintro ⟨rfl, ht⟩; exact ⟨t, ht, rfl, rfl⟩
    rw [e]
    exact (measurable_fst (MeasurableSet.of_discrete)).inter (measurable_snd hS)
  have hpreA : (Prod.mk A ⁻¹' (Prod.mk A '' S) : Set (TimeTree ι)) = S := by
    ext t; simp
  have hpreB : ∀ B : Finset ι, B ≠ A →
      (Prod.mk B ⁻¹' (Prod.mk A '' S) : Set (TimeTree ι)) = ∅ := by
    intro B hB
    ext t
    simp only [Set.mem_empty_iff_false, iff_false, Set.mem_preimage, Set.mem_image,
      Prod.mk.injEq, not_exists, not_and]
    intro t' _ h; exact fun _ => hB h.symm
  have hZ : saMeasure lam mu psi rho r T d Set.univ
      = ENNReal.ofReal (bdsG lam mu psi rho T * ((4 * rho) ^ extantNum d * G)
          / 2 ^ (Fintype.card ι - 1)) :=
    fbdOriginAgesNorm_eq_agesBack hp hl hpsi hd0 hdT hinj hm
  rw [fbdOriginAgesLaw, saPrior, smul_apply, smul_eq_mul, hZ, saMeasure_eq_sum,
    Measure.sum_apply _ hset, tsum_eq_single A]
  · rw [Measure.map_apply measurable_prodMk_left hset, hpreA, saFiber_apply d A hS,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with hτ
    · have hZpos : 0 < bdsG lam mu psi rho T * ((4 * rho) ^ extantNum d * G)
          / 2 ^ (Fintype.card ι - 1) := by positivity
      rw [← lintegral_const_mul _ (measurable_saHeights A τ.1 |>.const_mul _)]
      refine lintegral_congr fun x => ?_
      rw [← mul_assoc, saTaxa_eq_agesTaxaWeight hp hl hpsi hd0 hA,
        ← ENNReal.ofReal_inv_of_pos hZpos, ← ENNReal.ofReal_mul (inv_nonneg.2 hZpos.le)]
      congr 2
      have h4 : (4 * rho) ^ extantNum d ≠ 0 := by positivity
      field_simp
    · rw [mul_zero]
  · intro B hB
    rw [Measure.map_apply measurable_prodMk_left hset, hpreB B hB, measure_empty]

end Law

end PhyloLean
