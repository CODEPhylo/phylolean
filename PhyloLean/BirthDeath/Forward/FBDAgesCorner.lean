import PhyloLean.BirthDeath.Forward.FossilAgesCPP
import PhyloLean.BirthDeath.Forward.RootAgesKernelSA

/-!
# When the normaliser given the taxa and the ages is positive

`FBDGivenAges` proves the normalisers `Z_T(d)`, `Z_R(d)`, `Z_∞(d)` of the fossilized birth-death law
given the taxa and their ages positive when `ρ < 1` or `μ + r ψ > 0`: every fossil tip then has a
positive factor. At the corner `r = 0`, `μ = 0`, `ρ = 1` a lineage leaves a sample with probability
`1` (`p₀ = 0`), a fossil tip has factor `0` (`saTip_eq_zero_of_corner`), and only the trees in which
every fossil is a sampled ancestor remain (#42). Here the normalisers are proved positive with
enough samples at the present, at every parameter, the corner included, and `0` at the corner
without them.

**The condition.** Let `m` be the number of samples at the present, the fossil ages distinct.

* Given the origin, and with the origin integrated out: positive when `m ≥ 1`. At the corner with
  `m = 0` the youngest fossil has no sampled descendant, and the normaliser is `0`.
* Given the root age: positive when `m ≥ 2`. The root has a sample on each side, and at the corner
  each side has a sample at the present; with `m ≤ 1` the normaliser is `0`, and there is no law.

So the normaliser is positive exactly when `ρ < 1`, or `μ + r ψ > 0`, or `m ≥ 1` (`m ≥ 2` given the
root age): `fbdOriginAgesNorm_pos_iff`, `fbdAgesNorm_pos_iff`, `fbdRootAgesNorm_pos_iff`.

**The argument.** The normalisers are values of `Ψ`, `Ψ'`, `Ψ''` at a point `c` above `u(s)` for
every fossil age `s` (`fbdOriginAgesNorm_eq_rec` and the others, which hold at the corner). In
powers of `y - c` a fossil multiplies `Ψ'` by `y - c + δ` and by `ψ (1 - r) + w δ + w (y - c)`,
`δ = c - u(s) > 0`, `w ≥ 0`: the coefficients stay nonnegative, and those of order up to `m`
positive (`PosUpTo`, `posUpTo_agesPoly`). At the corner `w = 0` and the degree stays `m`, so for
`m = 1`, `Ψ'' = 0` (`derivative_derivative_agesPoly_one`). With no sample at the present a tree has
a fossil tip, since the ancestors have distinct parents among the `n - 1` interior vertices
(`saTaxa_eq_zero_of_corner`).

| Theorem | Statement |
|---|---|
| `fbdOriginAgesNorm_pos_of_extant`, `fbdAgesNorm_pos_of_extant` | **`Z_T(d), Z_∞(d) > 0`** for distinct fossil ages and `m ≥ 1` |
| `fbdRootAgesNorm_pos_of_extant` | **`Z_R(d) > 0`** for distinct fossil ages and `m ≥ 2` |
| `isProbabilityMeasure_fbdOriginAgesLaw_of_extant`, `…Root…`, `isProbabilityMeasure_fbdAgesLaw_of_extant` | the laws are then probability measures |
| `fbdOriginAgesNorm_eq_zero_of_corner`, `fbdAgesNorm_eq_zero_of_corner` | at the corner, `0` for `m = 0` |
| `fbdRootAgesNorm_eq_zero_of_corner` | at the corner, `0` for `m ≤ 1` |
| `fbdOriginAgesNorm_pos_iff`, `fbdRootAgesNorm_pos_iff`, `fbdAgesNorm_pos_iff` | **exactly when the normalisers are positive** |
-/

open MeasureTheory Set Polynomial Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-! ### Polynomials with positive coefficients up to an order -/

/-- The coefficients of `A` are nonnegative, and those of order at most `m` positive. -/
def PosUpTo (m : ℕ) (A : ℝ[X]) : Prop := (∀ j, 0 ≤ A.coeff j) ∧ ∀ j ≤ m, 0 < A.coeff j

theorem PosUpTo.derivative {m : ℕ} {A : ℝ[X]} (h : PosUpTo (m + 1) A) :
    PosUpTo m (derivative A) := by
  refine ⟨fun j => ?_, fun j hj => ?_⟩ <;> rw [coeff_derivative]
  · exact mul_nonneg (h.1 _) (by positivity)
  · exact mul_pos (h.2 _ (by omega)) (by positivity)

theorem PosUpTo.mul_lin {m : ℕ} {A : ℝ[X]} (h : PosUpTo m A) {a b : ℝ} (hb : 0 < b)
    (ha : 0 ≤ a) : PosUpTo m ((C b + C a * X) * A) := by
  have key : ∀ j, (C b * A).coeff j ≤ ((C b + C a * X) * A).coeff j := by
    intro j
    rw [add_mul, coeff_add, mul_assoc, coeff_C_mul (p := X * A)]
    refine le_add_of_nonneg_right (mul_nonneg ha ?_)
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul]; exact h.1 j
  refine ⟨fun j => le_trans ?_ (key j), fun j hj => lt_of_lt_of_le ?_ (key j)⟩ <;>
    rw [coeff_C_mul]
  · exact mul_nonneg hb.le (h.1 j)
  · exact mul_pos hb (h.2 j hj)

theorem PosUpTo.mul_X_add {m : ℕ} {A : ℝ[X]} (h : PosUpTo m A) {δ : ℝ} (hδ : 0 < δ) :
    PosUpTo (m + 1) ((X + C δ) * A) := by
  have e : (X + C δ) * A = (C δ + C 1 * X) * A := by rw [C_1]; ring
  have h1 : PosUpTo m ((X + C δ) * A) := e ▸ h.mul_lin hδ zero_le_one
  refine ⟨h1.1, fun j hj => ?_⟩
  rcases Nat.lt_or_ge m j with hj' | hj'
  · obtain rfl : j = m + 1 := by omega
    rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
    exact add_pos_of_pos_of_nonneg (h.2 m le_rfl) (mul_nonneg hδ.le (h.1 _))
  · exact h1.2 j hj'

theorem PosUpTo.eval_zero {m : ℕ} {A : ℝ[X]} (h : PosUpTo m A) : 0 < A.eval 0 := by
  rw [← coeff_zero_eq_eval_zero]; exact h.2 0 (Nat.zero_le _)

/-! ### `Ψ` about a point above the fossil ages -/

/-- `u` is strictly increasing. -/
theorem agesU_lt (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : agesU lam mu psi rho a < agesU lam mu psi rho b := by
  have hb : 0 < 1 + bdsC2 lam mu psi rho := by linarith
  have he : exp (bdsC1 lam mu psi * a) < exp (bdsC1 lam mu psi * b) :=
    Real.exp_lt_exp.2 (by nlinarith)
  have hpos := bdsGTail_den_pos hc1 hc2 ha
  have h : bdsGTail lam mu psi rho b < bdsGTail lam mu psi rho a := by
    unfold bdsGTail
    refine one_div_lt_one_div_of_lt (mul_pos (mul_pos hc1 hb) hpos) ?_
    exact mul_lt_mul_of_pos_left (by nlinarith) (mul_pos hc1 hb)
  unfold agesU
  nlinarith

/-- One fossil keeps the coefficients about `c` positive up to the order `m`, for `c > u(s)`. -/
theorem PosUpTo.agesStep (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) {m : ℕ} {P : ℝ[X]} {c s : ℝ} (hs : 0 ≤ s) (hc : agesU lam mu psi rho s < c)
    (h : PosUpTo (m + 1) (P.comp (X + C c))) :
    PosUpTo (m + 1) ((agesStep lam mu psi rho r s P).comp (X + C c)) := by
  set δ := c - agesU lam mu psi rho s with hδ
  set w := saTip lam mu psi rho r s with hw
  have hδ0 : 0 < δ := sub_pos.2 hc
  have hw0 : 0 ≤ w := saTip_nonneg hp hl hpsi hs
  have hb : 0 < psi * (1 - r) + w * δ := by
    rcases lt_or_eq_of_le hp.r_le_one with hr | hr
    · exact add_pos_of_pos_of_nonneg (mul_pos hpsi (by linarith)) (mul_nonneg hw0 hδ0.le)
    · have : 0 < w := saTip_pos_of_corner hp hl hpsi hrho
        (Or.inr (by rw [hr]; linarith [hp.mu_nonneg])) hs
      rw [hr, sub_self, mul_zero, zero_add]
      exact mul_pos this hδ0
  have e : (PhyloLean.agesStep lam mu psi rho r s P).comp (X + C c)
      = (X + C δ) * ((C (psi * (1 - r) + w * δ) + C w * X) *
          Polynomial.derivative (P.comp (X + C c))) := by
    have hD : Polynomial.derivative (P.comp (X + C c))
        = (Polynomial.derivative P).comp (X + C c) := by simp [derivative_comp]
    rw [hD, PhyloLean.agesStep, ← hw, hδ]
    simp only [mul_comp, add_comp, sub_comp, C_comp, X_comp, map_sub, map_add, map_mul]
    ring
  rw [e]
  exact (h.derivative.mul_lin hb hw0).mul_X_add hδ0

/-- **The coefficients of `Ψ` about `c` of order up to `m` are positive**, for `m ≥ 1` samples at
the present and `c > 0` above `u` of the fossil ages. -/
theorem posUpTo_agesPoly (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) {m : ℕ} {c : ℝ} (hc : 0 < c) (L : List ℝ) (hL0 : ∀ s ∈ L, 0 ≤ s)
    (hL : ∀ s ∈ L, agesU lam mu psi rho s < c) :
    PosUpTo (m + 1) ((agesPoly lam mu psi rho r (m + 1) L).comp (X + C c)) := by
  induction L using List.reverseRecOn with
  | nil =>
    have hK : 0 < ((m + 1 - 1).factorial : ℝ) * (4 * rho) ^ (m + 1) := by positivity
    simp only [agesPoly, List.foldl_nil, mul_comp, C_comp, X_pow_comp]
    refine ⟨fun j => ?_, fun j hj => ?_⟩ <;> rw [coeff_C_mul, coeff_X_add_C_pow]
    · positivity
    · have : 0 < (m + 1).choose j := Nat.choose_pos hj
      positivity
  | append_singleton L s ih =>
    rw [agesPoly_append]
    exact (ih (fun x hx => hL0 x (by simp [hx])) fun x hx => hL x (by simp [hx])).agesStep hp hl
      hpsi hrho (hL0 s (by simp)) (hL s (by simp))

/-! ### Positive with enough samples at the present -/

section Pos

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem exists_of_mem_fossilAges {d : ι → ℝ} {s : ℝ} (hs : s ∈ fossilAges d) :
    ∃ i, d i = s ∧ d i ≠ 0 := by
  rw [fossilAges, Multiset.mem_sort, Multiset.mem_map] at hs
  obtain ⟨i, hi, he⟩ := hs
  exact ⟨i, he, by simpa using hi⟩

/-- `posUpTo_agesPoly` for the ages of the taxa, `c = u(X)`, the ages in `[0, X)`. -/
theorem posUpTo_agesPoly_ages (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hm : 1 ≤ extantNum d) :
    PosUpTo (extantNum d) ((agesPoly lam mu psi rho r (extantNum d) (fossilAges d)).comp
      (X + C (agesU lam mu psi rho T))) := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hrho.le
  have h0 : 0 < agesU lam mu psi rho T := by
    have := agesU_lt hl hc1 hc2 le_rfl ((hd0 (Classical.arbitrary ι)).trans_lt (hdT _))
    rwa [agesU_zero] at this
  obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le' hm
  rw [hm']
  refine posUpTo_agesPoly hp hl hpsi hrho h0 _ (fossilAges_nonneg hd0) fun s hs => ?_
  obtain ⟨i, rfl, -⟩ := exists_of_mem_fossilAges hs
  exact agesU_lt hl hc1 hc2 (hd0 i) (hdT i)

/-- **The normaliser given the origin is positive with a sample at the present**, for ages in
`[0, T)` with the fossil ages distinct, `λ, ψ, ρ > 0`: the corner `r = 0, μ = 0, ρ = 1`
included. -/
theorem fbdOriginAgesNorm_pos_of_extant (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 < rho) {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i, d i < T) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    0 < fbdOriginAgesNorm lam mu psi rho r T d := by
  have hT : 0 ≤ T := (hd0 (Classical.arbitrary ι)).trans (hdT _).le
  have hg := bdsG_pos (bdsC1_pos (mu := mu) hl hpsi) (bdsC2_gt (mu := mu) hl hpsi hrho.le) hT
  have h := posUpTo_agesPoly_ages hp hl hpsi hrho hd0 hdT hm
  obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le' hm
  rw [hm'] at h
  have h1 := h.derivative.eval_zero
  simp only [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
    eval_comp, eval_add, eval_X, eval_C, zero_add] at h1
  rw [fbdOriginAgesNorm_eq_rec hp hl hpsi hd0 hdT hinj hm, ENNReal.ofReal_pos, fbdOriginAgesRec,
    hm']
  positivity

/-- **The normaliser given the root age is positive with two samples at the present**, for ages in
`[0, R)` with the fossil ages distinct, `λ, ψ, ρ > 0`: the corner `r = 0, μ = 0, ρ = 1`
included. -/
theorem fbdRootAgesNorm_pos_of_extant (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 < rho) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < R) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 2 ≤ extantNum d) :
    0 < fbdRootAgesNorm lam mu psi rho r R d := by
  have hn : 2 ≤ Fintype.card ι := hm.trans (Finset.card_le_univ _)
  have h := posUpTo_agesPoly_ages hp hl hpsi hrho hd0 hdR (by omega)
  obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le' hm
  rw [hm'] at h
  have h1 := (PosUpTo.derivative (m := m) (PosUpTo.derivative (m := m + 1) h)).eval_zero
  simp only [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
    eval_comp, eval_add, eval_X, eval_C, zero_add] at h1
  rw [fbdRootAgesNorm_eq_rec hp hl hpsi hn hd0 hdR hinj (by omega), ENNReal.ofReal_pos,
    fbdRootAgesRec, hm']
  positivity

/-- **The normaliser with the origin integrated out is positive with a sample at the present**, for
nonnegative ages with the fossil ages distinct, `λ, ψ, ρ > 0`: the corner `r = 0, μ = 0, ρ = 1`
included. -/
theorem fbdAgesNorm_pos_of_extant (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 < rho) {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    0 < fbdAgesNorm lam mu psi rho r d := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hrho.le
  have hG {a : ℝ} (ha : 0 ≤ a) : 0 < lam * bdsGTail lam mu psi rho a :=
    mul_pos hl (bdsGTail_pos hc1 hc2 ha)
  obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le' hm
  have h1 := (posUpTo_agesPoly (m := m) hp hl hpsi hrho (hG le_rfl) (fossilAges d)
    (fossilAges_nonneg hd0) fun s hs => by
      have := hG (fossilAges_nonneg hd0 s hs)
      unfold agesU
      linarith).eval_zero
  simp only [eval_comp, eval_add, eval_X, eval_C, zero_add] at h1
  rw [fbdAgesNorm_eq_rec hp hl hpsi hd0 hinj hm, ENNReal.ofReal_pos, fbdAgesRec, hm']
  positivity

/-- The law given the origin, the taxa and the ages is a probability measure with a sample at the
present and distinct fossil ages. -/
theorem isProbabilityMeasure_fbdOriginAgesLaw_of_extant (hp : BdsrParams lam mu psi rho r)
    (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i, d i < T) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    IsProbabilityMeasure (fbdOriginAgesLaw lam mu psi rho r T d) :=
  isProbabilityMeasure_fbdOriginAgesLaw hl hpsi hrho.le
    (fbdOriginAgesNorm_pos_of_extant hp hl hpsi hrho hd0 hdT hinj hm)

/-- The law given the root age, the taxa and the ages is a probability measure with two samples at
the present and distinct fossil ages. -/
theorem isProbabilityMeasure_fbdRootAgesLaw_of_extant (hp : BdsrParams lam mu psi rho r)
    (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < R) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 2 ≤ extantNum d) :
    IsProbabilityMeasure (fbdRootAgesLaw lam mu psi rho r R d) :=
  isProbabilityMeasure_fbdRootAgesLaw (hm.trans (Finset.card_le_univ _)) hl hpsi hrho.le
    (fbdRootAgesNorm_pos_of_extant hp hl hpsi hrho hd0 hdR hinj hm)

/-- The law given the taxa and the ages, the origin integrated out, is a probability measure with a
sample at the present and distinct fossil ages. -/
theorem isProbabilityMeasure_fbdAgesLaw_of_extant (hp : BdsrParams lam mu psi rho r)
    (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    IsProbabilityMeasure (fbdAgesLaw lam mu psi rho r d) :=
  isProbabilityMeasure_fbdAgesLaw hl hpsi hrho.le
    (fbdAgesNorm_pos_of_extant hp hl hpsi hrho hd0 hinj hm)

end Pos

/-! ### The corner -/

/-- Outside `ρ < 1` and `μ + r ψ > 0`: the corner. -/
theorem corner_of_not (hp : BdsrParams lam mu psi rho r) (hpsi : 0 < psi)
    (hc : ¬(rho < 1 ∨ 0 < mu + r * psi)) : mu = 0 ∧ rho = 1 ∧ r = 0 := by
  obtain ⟨h1, h2⟩ := not_or.1 hc
  have hm := hp.mu_nonneg
  have hr := mul_nonneg hp.r_nonneg hpsi.le
  refine ⟨by linarith, le_antisymm hp.rho_le_one (not_lt.1 h1), ?_⟩
  exact (mul_eq_zero.1 (by linarith : r * psi = 0)).resolve_right hpsi.ne'

/-- **At the corner every lineage leaves a sample**: `p₀ = 0` for `μ = 0`, `ρ = 1`. -/
theorem bdsP0_eq_zero_of_corner (hl : 0 < lam) (hpsi : 0 < psi) (t : ℝ) :
    bdsP0 lam 0 psi 1 t = 0 := by
  have hs : 0 < lam + psi := by linarith
  have h1 : bdsC1 lam 0 psi = lam + psi := by
    rw [bdsC1, show (lam - 0 - psi) ^ 2 + 4 * lam * psi = (lam + psi) ^ 2 by ring,
      Real.sqrt_sq hs.le]
  have h2 : bdsC2 lam 0 psi 1 = 1 := by
    rw [bdsC2, h1, div_eq_one_iff_eq hs.ne']; ring
  have hE := Real.exp_pos ((lam + psi) * t / 2)
  unfold bdsP0 bdsB' bdsB
  rw [h1, h2]
  field_simp
  ring

/-- **At the corner a fossil tip has factor `0`.** -/
theorem saTip_eq_zero_of_corner (hl : 0 < lam) (hpsi : 0 < psi) {s : ℝ} (hs : s ≠ 0) :
    saTip lam 0 psi 1 0 s = 0 := by
  simp [saTip, hs, bdsP0_eq_zero_of_corner hl hpsi]

/-- At the corner, with one sample at the present, `Ψ` keeps degree `1`: `Ψ'' = 0`. -/
theorem derivative_derivative_agesPoly_one (hl : 0 < lam) (hpsi : 0 < psi) (L : List ℝ)
    (hL : ∀ s ∈ L, s ≠ 0) :
    derivative (derivative (agesPoly lam 0 psi 1 0 1 L)) = 0 := by
  induction L using List.reverseRecOn with
  | nil => simp [agesPoly]
  | append_singleton L s ih =>
    have h := ih fun x hx => hL x (by simp [hx])
    rw [agesPoly_append, agesStep, saTip_eq_zero_of_corner hl hpsi (hL s (by simp))]
    simp [derivative_mul, h]

section Corner

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The ancestors have distinct parents among the `n - 1` interior vertices, so some sample is a
tip. -/
theorem FitsAncestors.exists_notMem {τ : RankedTree ι} {A : Finset ι} (h : FitsAncestors τ A) :
    ∃ i, i ∉ A := by
  by_contra hA
  have hle : A.card ≤ (Finset.range (Fintype.card ι - 1)).card :=
    Finset.card_le_card_of_injOn (parentRank τ)
      (fun a ha => Finset.mem_coe.2 (Finset.mem_range.2 (h.1 a ha))) h.2
  have hu : A = Finset.univ := Finset.eq_univ_iff_forall.2 (by simpa using hA)
  have := Fintype.card_pos (α := ι)
  rw [hu, Finset.card_univ, Finset.card_range] at hle
  omega

/-- At the corner, with no sample at the present, every tree has a fossil tip, and factor `0`. -/
theorem saTaxa_eq_zero_of_corner (hl : 0 < lam) (hpsi : 0 < psi) {d : ι → ℝ} (hd : ∀ i, d i ≠ 0)
    {τ : RankedTree ι} {A : Finset ι} (h : FitsAncestors τ A) : saTaxa lam 0 psi 1 0 d A = 0 := by
  obtain ⟨i, hi⟩ := h.exists_notMem
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [ite_eq_right hi, saTip_eq_zero_of_corner hl hpsi (hd i), ENNReal.ofReal_zero]

theorem ne_zero_of_extantNum_eq_zero {d : ι → ℝ} (hm : extantNum d = 0) (i : ι) : d i ≠ 0 :=
  fun h => by
    rw [extantNum, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm
    exact hm (Finset.mem_univ i) h

/-- **At the corner `r = 0, μ = 0, ρ = 1` the normaliser given the origin is `0`** with no sample at
the present. -/
theorem fbdOriginAgesNorm_eq_zero_of_corner (hl : 0 < lam) (hpsi : 0 < psi) (T : ℝ) {d : ι → ℝ}
    (hm : extantNum d = 0) : fbdOriginAgesNorm lam 0 psi 1 0 T d = 0 := by
  classical
  rw [fbdOriginAgesNorm, ← lintegral_one, lintegral_saMeasure T d measurable_const]
  refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun τ _ => ?_
  split_ifs with h
  · simp [saTaxa_eq_zero_of_corner hl hpsi (ne_zero_of_extantNum_eq_zero hm) h]
  · rfl

/-- **At the corner `r = 0, μ = 0, ρ = 1` the normaliser with the origin integrated out is `0`**
with no sample at the present. -/
theorem fbdAgesNorm_eq_zero_of_corner (hl : 0 < lam) (hpsi : 0 < psi) {d : ι → ℝ}
    (hm : extantNum d = 0) : fbdAgesNorm lam 0 psi 1 0 d = 0 := by
  rw [fbdAgesNorm_eq]
  simp [fbdOriginAgesNorm_eq_zero_of_corner hl hpsi _ hm]

/-- **At the corner `r = 0, μ = 0, ρ = 1` the normaliser given the root age is `0`** with fewer than
two samples at the present, for ages in `[0, R)` with the fossil ages distinct: there is no law
given the root age. -/
theorem fbdRootAgesNorm_eq_zero_of_corner (hl : 0 < lam) (hpsi : 0 < psi)
    (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < R)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : extantNum d ≤ 1) :
    fbdRootAgesNorm lam 0 psi 1 0 R d = 0 := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with h0 | h1
  · rw [fbdRootAgesNorm, ← lintegral_one, lintegral_saRootMeasure d R measurable_const]
    refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun τ _ => ?_
    split_ifs with h
    · simp [saRootDens, saTaxa_eq_zero_of_corner hl hpsi (ne_zero_of_extantNum_eq_zero h0) h.1]
    · rfl
  · have hp : BdsrParams lam 0 psi 1 0 := bdsrParams_zero hl le_rfl hpsi zero_le_one le_rfl
    rw [fbdRootAgesNorm_eq_rec hp hl hpsi hn hd0 hdR hinj h1.ge, fbdRootAgesRec, h1,
      derivative_derivative_agesPoly_one hl hpsi _ fun s hs => by
        obtain ⟨i, rfl, hi⟩ := exists_of_mem_fossilAges hs
        exact hi]
    simp

/-! ### Exactly when the normalisers are positive -/

/-- **The normaliser given the origin is positive exactly when `ρ < 1`, or `μ + r ψ > 0`, or there
is a sample at the present**, for ages in `[0, T)` with the fossil ages distinct and
`λ, ψ, ρ > 0`. -/
theorem fbdOriginAgesNorm_pos_iff (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 < rho) {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i, d i < T) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) :
    0 < fbdOriginAgesNorm lam mu psi rho r T d
      ↔ (rho < 1 ∨ 0 < mu + r * psi) ∨ 1 ≤ extantNum d := by
  refine ⟨fun h => ?_, fun h => h.elim (fun hc => fbdOriginAgesNorm_pos hp hl hpsi hrho hc hd0 hdT)
    (fbdOriginAgesNorm_pos_of_extant hp hl hpsi hrho hd0 hdT hinj)⟩
  by_contra hn
  obtain ⟨hc, hm⟩ := not_or.1 hn
  obtain ⟨rfl, rfl, rfl⟩ := corner_of_not hp hpsi hc
  exact h.ne' (fbdOriginAgesNorm_eq_zero_of_corner hl hpsi T (by omega))

/-- **The normaliser given the root age is positive exactly when `ρ < 1`, or `μ + r ψ > 0`, or there
are two samples at the present**, for `n ≥ 2` ages in `[0, R)` with the fossil ages distinct and
`λ, ψ, ρ > 0`. -/
theorem fbdRootAgesNorm_pos_iff (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 < rho) (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < R) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) :
    0 < fbdRootAgesNorm lam mu psi rho r R d
      ↔ (rho < 1 ∨ 0 < mu + r * psi) ∨ 2 ≤ extantNum d := by
  refine ⟨fun h => ?_, fun h => h.elim (fun hc => fbdRootAgesNorm_pos hp hl hpsi hrho hc hd0 hdR)
    (fbdRootAgesNorm_pos_of_extant hp hl hpsi hrho hd0 hdR hinj)⟩
  by_contra hn'
  obtain ⟨hc, hm⟩ := not_or.1 hn'
  obtain ⟨rfl, rfl, rfl⟩ := corner_of_not hp hpsi hc
  exact h.ne' (fbdRootAgesNorm_eq_zero_of_corner hl hpsi hn hd0 hdR hinj (by omega))

/-- **The normaliser with the origin integrated out is positive exactly when `ρ < 1`, or
`μ + r ψ > 0`, or there is a sample at the present**, for nonnegative ages with the fossil ages
distinct and `λ, ψ, ρ > 0`. -/
theorem fbdAgesNorm_pos_iff (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) :
    0 < fbdAgesNorm lam mu psi rho r d
      ↔ (rho < 1 ∨ 0 < mu + r * psi) ∨ 1 ≤ extantNum d := by
  refine ⟨fun h => ?_, fun h => h.elim (fun hc => fbdAgesNorm_pos hp hl hpsi hrho hc hd0)
    (fbdAgesNorm_pos_of_extant hp hl hpsi hrho hd0 hinj)⟩
  by_contra hn
  obtain ⟨hc, hm⟩ := not_or.1 hn
  obtain ⟨rfl, rfl, rfl⟩ := corner_of_not hp hpsi hc
  exact h.ne' (fbdAgesNorm_eq_zero_of_corner hl hpsi (by omega))

end Corner

end PhyloLean
