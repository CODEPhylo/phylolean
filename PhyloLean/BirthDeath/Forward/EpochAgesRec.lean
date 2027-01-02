import PhyloLean.BirthDeath.EpochSampledAncestors
import PhyloLean.BirthDeath.Forward.FossilAgesCount

/-!
# The recursion over the fossil ages for rates that depend on the age

The polynomial recursion of `FossilAgesRec`, and its form as a sum over the planar orderings of the
samples of `FossilAgesCount`, for a sampling rate `ψ`, functions `p₀`, `g` and a time change `u`
that are arbitrary functions of the age. `FossilAgesCPP` uses `u(t) = λ ∫₀ᵗ g` with constant rates;
`EpochAgesCPP` uses `u(t) = ∫₀ᵗ λ g`, and shows that the recursion is the total mass of the
fossilized birth-death measure.

**The recursion.** With `m` samples at the present start from `Ψ₀(y) = (m - 1)! (4 ρ)^m y^m`, and
for each fossil age `s`, youngest first,

  `Ψ ↦ (y - u(s)) (ψ(s) (1 - r) + w(s) (y - u(s))) Ψ'`, `w(s) = ψ(s) (r + (1 - r) p₀(s)) / g(s)`

(`agesStepOf`, `agesPolyOf`; `w = saTipOf`). The sampling rate is read at the age of the fossil.

**The sum over the orderings.** The only property of the functions used here is `u(0) = 0`. The sum
`cppSumOf` over the labellings of the positions and the kinds (tip or sampled ancestor) of the
samples, of the weight of the ordering, is `Ψ'`
(`cppSumOf_eq_derivative_agesPolyOf_fossilAges`). The proof inserts the oldest sample at every
position, as in `FossilAgesCount`, whose lemmas on insertions and labellings are used.

| Object | Meaning |
|---|---|
| `agesStepOf … s Ψ`, `agesPolyOf … m L` | one fossil of age `s`; `Ψ` after the fossil ages `L` |
| `originAgesRecOf … T d` | `g(T) Ψ'(u(T)) / 2^{n-1}` |
| `rootAgesRecOf … R d` | `Ψ''(u(R)) / 2^{n-1}` |
| `cppItemOf x`, `cppGapOf x y` | the factor of a sample; of the gap between two neighbours |
| `cppWOf c`, `cppSumOf n d` | the weight of an ordering; the sum over the orderings |
| `cppInsSumOf s c` | the sum over the insertions of a sample of age `s` |
| `cppROf s`, `cppQOf s` | `ψ(s) (1 - r) + w(s) (y - u(s))`, and this times `y - u(s)` |

| Theorem | Statement |
|---|---|
| `agesStepOf_const`, `agesPolyOf_const` | constant rates: `agesStep`, `agesPoly` |
| `originAgesRecOf_const`, `rootAgesRecOf_const` | `fbdOriginAgesRec`, `fbdRootAgesRec` |
| `cppInsSumOf_eq` | **inserting the oldest sample: `∑ W(c with s) = (Q W(c))'`** |
| `cppSumOf_option` | adding the oldest sample to the labels |
| `cppSumOf_zero` | every sample at the present: `Ψ₀'` |
| `cppSumOf_eq_derivative_agesPolyOf_fossilAges` | **`cppSumOf d = Ψ'`** |
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {psiF p0 g u : ℝ → ℝ} {rho rem : ℝ}

/-! ### The recursion -/

variable (psiF p0 g u rho rem) in
/-- One fossil of age `s`: `Ψ ↦ (y - u(s)) (ψ(s) (1 - r) + w(s) (y - u(s))) Ψ'`, `w = saTipOf`. -/
noncomputable def agesStepOf (s : ℝ) (P : ℝ[X]) : ℝ[X] :=
  (X - C (u s)) * (C (psiF s * (1 - rem)) + C (saTipOf psiF p0 g rho rem s) * (X - C (u s))) *
    derivative P

variable (psiF p0 g u rho rem) in
/-- `Ψ` after the fossil ages `L`, youngest first, from `Ψ₀ = (m - 1)! (4 ρ)^m y^m`. -/
noncomputable def agesPolyOf (m : ℕ) (L : List ℝ) : ℝ[X] :=
  L.foldl (fun P s => agesStepOf psiF p0 g u rho rem s P)
    (C ((m - 1).factorial * (4 * rho) ^ m) * X ^ m)

theorem agesPolyOf_append (m : ℕ) (L : List ℝ) (s : ℝ) :
    agesPolyOf psiF p0 g u rho rem m (L ++ [s])
      = agesStepOf psiF p0 g u rho rem s (agesPolyOf psiF p0 g u rho rem m L) := by
  simp [agesPolyOf, List.foldl_append]

section Values

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (psiF p0 g u rho rem) in
/-- The recursion's value of the total mass given the origin: `g(T) Ψ'(u(T)) / 2^{n-1}`. -/
noncomputable def originAgesRecOf (T : ℝ) (d : ι → ℝ) : ℝ :=
  g T * (derivative (agesPolyOf psiF p0 g u rho rem (extantNum d) (fossilAges d))).eval (u T) /
    2 ^ (Fintype.card ι - 1)

variable (psiF p0 g u rho rem) in
/-- The recursion's value of the total mass given the root age: `Ψ''(u(R)) / 2^{n-1}`. -/
noncomputable def rootAgesRecOf (R : ℝ) (d : ι → ℝ) : ℝ :=
  (derivative (derivative (agesPolyOf psiF p0 g u rho rem (extantNum d) (fossilAges d)))).eval
    (u R) / 2 ^ (Fintype.card ι - 1)

end Values

/-! ### Constant rates -/

section Constant

variable (lam mu psi rho rem : ℝ)

/-- **With constant rates the step is `agesStep`.** -/
theorem agesStepOf_const : agesStepOf (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho)
    (agesU lam mu psi rho) rho rem = agesStep lam mu psi rho rem := rfl

/-- **With constant rates the polynomial is `agesPoly`.** -/
theorem agesPolyOf_const : agesPolyOf (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho)
    (agesU lam mu psi rho) rho rem = agesPoly lam mu psi rho rem := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **With constant rates the value given the origin is `fbdOriginAgesRec`.** -/
theorem originAgesRecOf_const (T : ℝ) (d : ι → ℝ) :
    originAgesRecOf (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho)
      (agesU lam mu psi rho) rho rem T d = fbdOriginAgesRec lam mu psi rho rem T d := rfl

/-- **With constant rates the value given the root age is `fbdRootAgesRec`.** -/
theorem rootAgesRecOf_const (R : ℝ) (d : ι → ℝ) :
    rootAgesRecOf (fun _ => psi) (bdsP0 lam mu psi rho) (bdsG lam mu psi rho)
      (agesU lam mu psi rho) rho rem R d = fbdRootAgesRec lam mu psi rho rem R d := rfl

end Constant

/-! ### The weight of a planar ordering -/

variable (psiF p0 g u rho rem) in
/-- The factor of a sample `(a, b)` at age `a`: a sampled ancestor (`b`) has `ψ(a) (1 - r)`, a
tip `saTipOf a`. -/
noncomputable def cppItemOf (x : ℝ × Bool) : ℝ :=
  if x.2 then psiF x.1 * (1 - rem) else saTipOf psiF p0 g rho rem x.1

variable (u) in
/-- The factor of the gap between the neighbours `x` (left) and `y` (right): pinned at the age of
`x` when `x` is a sampled ancestor, which needs `x` in the past and `y` younger; free otherwise,
`y - u(max)`. -/
noncomputable def cppGapOf (x y : ℝ × Bool) : ℝ[X] :=
  if x.2 then (if y.1 < x.1 ∧ 0 < x.1 then 1 else 0)
  else X - C (u (max x.1 y.1))

variable (psiF p0 g u rho rem) in
/-- The weight of a planar ordering of the samples, as a polynomial in the `u`-time of the origin:
the factors of the samples and of the gaps; the last sample has no gap on its right and is not a
sampled ancestor. -/
noncomputable def cppWOf : List (ℝ × Bool) → ℝ[X]
  | [] => 1
  | [x] => if x.2 then 0 else C (cppItemOf psiF p0 g rho rem x)
  | x :: y :: l => C (cppItemOf psiF p0 g rho rem x) * cppGapOf u x y * cppWOf (y :: l)

theorem cppWOf_cons_cons (x y : ℝ × Bool) (l : List (ℝ × Bool)) :
    cppWOf psiF p0 g u rho rem (x :: y :: l)
      = C (cppItemOf psiF p0 g rho rem x) * cppGapOf u x y * cppWOf psiF p0 g u rho rem (y :: l) :=
  rfl

variable (psiF p0 g u rho rem) in
/-- `R = ψ(s) (1 - r) + w(s) (y - u(s))`. -/
noncomputable def cppROf (s : ℝ) : ℝ[X] :=
  C (psiF s * (1 - rem)) + C (saTipOf psiF p0 g rho rem s) * (X - C (u s))

variable (psiF p0 g u rho rem) in
/-- `Q = (y - u(s)) R`: `agesStepOf s Ψ = Q Ψ'`. -/
noncomputable def cppQOf (s : ℝ) : ℝ[X] := (X - C (u s)) * cppROf psiF p0 g u rho rem s

theorem agesStepOf_eq_cppQOf (s : ℝ) (P : ℝ[X]) :
    agesStepOf psiF p0 g u rho rem s P = cppQOf psiF p0 g u rho rem s * derivative P := by
  simp [agesStepOf, cppQOf, cppROf, mul_assoc]

/-- The oldest sample put first. -/
theorem cppWOf_head {s : ℝ} (hs : 0 < s) {y : ℝ × Bool} (hy : y.1 < s) (l : List (ℝ × Bool)) :
    cppWOf psiF p0 g u rho rem ((s, false) :: y :: l) +
        cppWOf psiF p0 g u rho rem ((s, true) :: y :: l)
      = cppROf psiF p0 g u rho rem s * cppWOf psiF p0 g u rho rem (y :: l) := by
  rw [cppWOf_cons_cons, cppWOf_cons_cons]
  simp [cppItemOf, cppGapOf, max_eq_left hy.le, hy, hs, cppROf]
  ring

variable (psiF p0 g u rho rem) in
/-- The sum over the positions and the two kinds of an inserted sample at age `s`. -/
noncomputable def cppInsSumOf (s : ℝ) (c : List (ℝ × Bool)) : ℝ[X] :=
  ∑ i ∈ Finset.range (c.length + 1),
    (cppWOf psiF p0 g u rho rem (cppIns (s, false) i c) +
      cppWOf psiF p0 g u rho rem (cppIns (s, true) i c))

/-- **Inserting the oldest sample**: over its positions and its two kinds (a tip, a sampled
ancestor), `∑ W(c with s inserted) = (Q W(c))'`, for a nonempty ordering `c` of younger samples.
The time-weighted form of eq. (2) of Gavryushkina, Welch & Drummond (2013) with one sample at the
oldest time. -/
theorem cppInsSumOf_eq {s : ℝ} (hs : 0 < s) :
    ∀ c : List (ℝ × Bool), c ≠ [] → (∀ x ∈ c, x.1 < s) →
      cppInsSumOf psiF p0 g u rho rem s c
        = derivative (cppQOf psiF p0 g u rho rem s * cppWOf psiF p0 g u rho rem c)
  | [], h, _ => absurd rfl h
  | [x], _, hc => by
    have hx : x.1 < s := hc x (by simp)
    obtain ⟨a, b⟩ := x
    simp only at hx
    rw [cppInsSumOf]
    simp only [List.length_singleton, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      cppIns_zero, cppIns_succ_cons]
    rw [cppWOf_cons_cons, cppWOf_cons_cons, cppWOf_cons_cons, cppWOf_cons_cons]
    cases b
    · simp only [cppWOf, cppItemOf, cppGapOf, cppQOf, cppROf, max_eq_left hx.le, max_eq_right hx.le,
        hx, hs, Bool.false_eq_true, ↓reduceIte, and_self]
      simp only [derivative_mul, derivative_add, derivative_C, derivative_sub, derivative_X]
      ring
    · simp only [cppWOf, cppItemOf, cppGapOf, cppQOf, cppROf, hx, hs, ↓reduceIte, not_lt.2 hx.le,
        mul_zero, add_zero, derivative_zero, false_and]
      simp
  | x :: y :: l, _, hc => by
    have hx : x.1 < s := hc x (by simp)
    have hc' : ∀ z ∈ y :: l, z.1 < s := fun z hz => hc z (List.mem_cons_of_mem _ hz)
    have ih := cppInsSumOf_eq hs (y :: l) (List.cons_ne_nil _ _) hc'
    have hy : y.1 < s := hc' y (by simp)
    -- the pieces
    set P := cppWOf psiF p0 g u rho rem (y :: l) with hP
    set ix := C (cppItemOf psiF p0 g rho rem x) with hix
    set γ := cppGapOf u x y with hγ
    set R := cppROf psiF p0 g u rho rem s with hR
    set Q := cppQOf psiF p0 g u rho rem s with hQ
    have hG0 : cppWOf psiF p0 g u rho rem ((s, false) :: y :: l) +
        cppWOf psiF p0 g u rho rem ((s, true) :: y :: l) = R * P := cppWOf_head hs hy l
    have hfirst : cppWOf psiF p0 g u rho rem ((s, false) :: x :: y :: l) +
        cppWOf psiF p0 g u rho rem ((s, true) :: x :: y :: l) = R * (ix * γ * P) := by
      rw [cppWOf_head hs hx, cppWOf_cons_cons]
    -- the sum of the insertions into `y :: l`, without the first position
    have hrest : ∑ i ∈ Finset.range (l.length + 1),
        (cppWOf psiF p0 g u rho rem (cppIns (s, false) (i + 1) (y :: l)) +
          cppWOf psiF p0 g u rho rem (cppIns (s, true) (i + 1) (y :: l)))
        = derivative (Q * P) - R * P := by
      rw [← ih, cppInsSumOf, List.length_cons, Finset.sum_range_succ' _ (l.length + 1)]
      simp only [cppIns_zero]
      rw [hG0]; ring
    have hF0 : cppWOf psiF p0 g u rho rem (x :: (s, false) :: y :: l) +
        cppWOf psiF p0 g u rho rem (x :: (s, true) :: y :: l)
        = ix * derivative γ * (Q * P) := by
      rw [cppWOf_cons_cons x (s, false), cppWOf_cons_cons x (s, true), ← hix]
      obtain ⟨a, b⟩ := x
      simp only at hx
      cases b
      · have e1 : cppGapOf u (a, false) (s, false) = X - C (u s) := by
          simp [cppGapOf, max_eq_right hx.le]
        have e2 : cppGapOf u (a, false) (s, true) = X - C (u s) := by
          simp [cppGapOf, max_eq_right hx.le]
        have e3 : derivative γ = 1 := by
          simp [hγ, cppGapOf]
        rw [e1, e2, e3, hQ, cppQOf, ← hR]
        linear_combination (ix * (X - C (u s))) * hG0
      · have e1 : ∀ b', cppGapOf u (a, true) (s, b') = 0 := fun b' => by
          simp [cppGapOf, not_lt.2 hx.le]
        have e3 : derivative γ = 0 := by
          rw [hγ, cppGapOf]; simp only [↓reduceIte]; split_ifs <;> simp
        rw [e1, e1, e3]; ring
    have hmid : ∀ i, cppWOf psiF p0 g u rho rem (x :: cppIns (s, false) (i + 1) (y :: l)) +
        cppWOf psiF p0 g u rho rem (x :: cppIns (s, true) (i + 1) (y :: l))
        = ix * γ * (cppWOf psiF p0 g u rho rem (cppIns (s, false) (i + 1) (y :: l)) +
          cppWOf psiF p0 g u rho rem (cppIns (s, true) (i + 1) (y :: l))) := fun i => by
      simp only [cppIns_succ_cons, cppWOf_cons_cons x y]
      ring
    rw [cppInsSumOf, List.length_cons, List.length_cons,
      Finset.sum_range_succ' _ (l.length + 1 + 1)]
    simp only [cppIns_succ_cons, cppIns_zero]
    rw [Finset.sum_range_succ' _ (l.length + 1), cppIns_zero, cppIns_zero]
    rw [show (∑ i ∈ Finset.range (l.length + 1),
        (cppWOf psiF p0 g u rho rem (x :: cppIns (s, false) (i + 1) (y :: l)) +
          cppWOf psiF p0 g u rho rem (x :: cppIns (s, true) (i + 1) (y :: l))))
        = ix * γ * (derivative (Q * P) - R * P) by
      rw [← hrest, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hmid i]
    rw [hF0, hfirst, cppWOf_cons_cons, ← hix, ← hγ, ← hP]
    rw [show Q * (ix * γ * P) = ix * (γ * (Q * P)) by ring, hix, derivative_C_mul, ← hix]
    simp only [derivative_mul]
    ring

/-! ### Sums over the labellings -/

section Sum

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (psiF p0 g u rho rem) in
/-- **The sum over the planar orderings**: over the labellings `e` of the positions and the kinds
`b` (sampled ancestor or tip) of the samples, of the weight of the ordering. -/
noncomputable def cppSumOf (n : ℕ) (d : κ → ℝ) : ℝ[X] :=
  ∑ e : Fin n ≃ κ, ∑ b : Fin n → Bool,
    cppWOf psiF p0 g u rho rem (List.ofFn fun k => (d (e k), b k))

/-- `cppSumOf` does not depend on the names of the samples. -/
theorem cppSumOf_comp_equiv {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (σ : κ' ≃ κ) (n : ℕ)
    (d : κ → ℝ) : cppSumOf psiF p0 g u rho rem n (d ∘ σ) = cppSumOf psiF p0 g u rho rem n d := by
  unfold cppSumOf
  exact Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) σ) _ _ fun e => rfl

/-- **Adding the oldest sample to the labels**: with the labels `Option κ`, `none` at age `s`
older than every other, `cppSumOf (n + 1) = (Q cppSumOf n)'`, `n ≥ 1`. -/
theorem cppSumOf_option {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) (d : κ → ℝ) (hd : ∀ x, d x < s) :
    cppSumOf psiF p0 g u rho rem (n + 1) (fun o : Option κ => o.elim s d)
      = derivative (cppQOf psiF p0 g u rho rem s * cppSumOf psiF p0 g u rho rem n d) := by
  unfold cppSumOf
  rw [← Fintype.sum_bijective _ bijective_cppOptEquiv
      (fun p => ∑ b : Fin (n + 1) → Bool, cppWOf psiF p0 g u rho rem
        (List.ofFn fun k => ((cppOptEquiv p k).elim s d, b k))) _ fun p => rfl,
    Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum, derivative_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum, derivative_sum]
  have hins : ∀ (i : Fin (n + 1)) (β : Bool) (b' : Fin n → Bool),
      (List.ofFn fun k => ((cppOptEquiv (i, e) k).elim s d, Fin.insertNth i β b' k))
        = cppIns (s, β) (i : ℕ) (List.ofFn fun j => (d (e j), b' j)) := by
    intro i β b'
    rw [ofFn_eq_cppIns _ i]
    simp only [cppOptEquiv_self, cppOptEquiv_succAbove, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, Option.elim_none, Option.elim_some]
  calc ∑ i : Fin (n + 1), ∑ b : Fin (n + 1) → Bool, cppWOf psiF p0 g u rho rem
          (List.ofFn fun k => ((cppOptEquiv (i, e) k).elim s d, b k))
      = ∑ i : Fin (n + 1), ∑ β : Bool, ∑ b' : Fin n → Bool, cppWOf psiF p0 g u rho rem
          (cppIns (s, β) (i : ℕ) (List.ofFn fun j => (d (e j), b' j))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Bool) i), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun b' _ => ?_
        rw [Fin.insertNthEquiv_apply, hins]
    _ = ∑ b' : Fin n → Bool,
          cppInsSumOf psiF p0 g u rho rem s (List.ofFn fun j => (d (e j), b' j)) := by
        refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [cppInsSumOf, List.length_ofFn, ← Fin.sum_univ_eq_sum_range
          (fun i => cppWOf psiF p0 g u rho rem
              (cppIns (s, false) i (List.ofFn fun j => (d (e j), b' j)))
            + cppWOf psiF p0 g u rho rem (cppIns (s, true) i (List.ofFn fun j => (d (e j), b' j))))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_bool, add_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun b' _ => cppInsSumOf_eq hs _ ?_ ?_
        · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          simp [List.ofFn_succ]
        · intro x hx
          obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
          exact hd _

/-! ### No fossil -/

/-- With every sample at the present, an ordering has weight `(4 ρ)^n y^{n-1}` when no sample is
a sampled ancestor, and `0` otherwise. -/
theorem cppWOf_zero (hu0 : u 0 = 0) : ∀ c : List (ℝ × Bool), c ≠ [] → (∀ x ∈ c, x.1 = 0) →
    cppWOf psiF p0 g u rho rem c
      = if ∀ x ∈ c, x.2 = false then C ((4 * rho) ^ c.length) * X ^ (c.length - 1) else 0
  | [], h, _ => absurd rfl h
  | [x], _, hc => by
    obtain ⟨a, b⟩ := x
    have ha : a = 0 := hc (a, b) (by simp)
    subst ha
    cases b <;> simp [cppWOf, cppItemOf, saTipOf]
  | x :: y :: l, _, hc => by
    have ih := cppWOf_zero hu0 (y :: l) (List.cons_ne_nil _ _)
      fun z hz => hc z (List.mem_cons_of_mem _ hz)
    obtain ⟨a, b⟩ := x
    have ha : a = 0 := hc (a, b) (by simp)
    have hy : y.1 = 0 := hc y (by simp)
    subst ha
    rw [cppWOf_cons_cons, ih]
    cases b
    · have hg : cppGapOf u ((0 : ℝ), false) y = X := by
        simp [cppGapOf, hy, hu0]
      rw [hg]
      simp only [cppItemOf, saTipOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        forall_eq_or_imp, true_and, List.length_cons]
      split_ifs
      · rw [show l.length + 1 + 1 - 1 = (l.length + 1 - 1) + 1 by omega]
        simp only [map_mul, map_pow]
        ring
      · simp
    · simp [cppGapOf, hy]

theorem sum_ofFn_zeroOf (hu0 : u 0 = 0) (n : ℕ) (hn : 1 ≤ n) (e : Fin n ≃ κ) :
    ∑ b : Fin n → Bool,
        cppWOf psiF p0 g u rho rem (List.ofFn fun k => ((fun _ : κ => (0 : ℝ)) (e k), b k))
      = C ((4 * rho) ^ n) * X ^ (n - 1) := by
  have hne : ∀ b : Fin n → Bool, (List.ofFn fun k => ((0 : ℝ), b k)) ≠ [] := fun b => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [List.ofFn_succ]
  simp only
  rw [Finset.sum_congr rfl fun b _ => cppWOf_zero hu0 _ (hne b) fun x hx => by
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx; rfl]
  simp only [List.length_ofFn]
  have hiff : ∀ b : Fin n → Bool, (∀ x ∈ List.ofFn fun k => ((0 : ℝ), b k), x.2 = false) ↔
      b = fun _ => false := fun b => by
    constructor
    · intro h; funext k; exact h _ ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)
    · rintro rfl x hx
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx; rfl
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' Finset.univ (fun _ => false),
    ite_eq_left_iff.2 fun h => absurd (Finset.mem_univ _) h]

/-- **No fossil**: `cppSumOf = n! (4 ρ)^n y^{n-1} = Ψ₀'`. -/
theorem cppSumOf_zero (hu0 : u 0 = 0) {n : ℕ} (hn : 1 ≤ n) (hκ : Fintype.card κ = n) :
    cppSumOf psiF p0 g u rho rem n (fun _ : κ => (0 : ℝ))
      = derivative (agesPolyOf psiF p0 g u rho rem n []) := by
  unfold cppSumOf
  rw [Finset.sum_congr rfl fun e _ => sum_ofFn_zeroOf hu0 n hn e, Finset.sum_const,
    Finset.card_univ, Fintype.card_equiv (Fintype.equivFinOfCardEq hκ).symm, Fintype.card_fin,
    agesPolyOf, List.foldl_nil, derivative_C_mul_X_pow, nsmul_eq_mul]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [← C_eq_natCast, ← mul_assoc, ← C_mul]
  congr 2
  simp only [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  ring

end Sum

/-! ### The recursion as a sum over the orderings -/

section Main

/-- **The sum over the planar orderings is `Ψ'`**, for the samples at the present (`m ≥ 1`) and
fossils at the distinct positive ages `L`, in increasing order (stated through the multiset of the
nonzero ages). -/
theorem cppSumOf_eq_derivative_agesPolyOf (hu0 : u 0 = 0) (L : List ℝ) (hL : L.Pairwise (· < ·))
    (hL0 : ∀ x ∈ L, 0 < x) {κ : Type*} [Fintype κ] [DecidableEq κ] (d : κ → ℝ)
    (hd : ((Finset.univ : Finset κ).val.map d).filter (· ≠ 0) = ↑L) (hm : 1 ≤ extantNum d) :
    cppSumOf psiF p0 g u rho rem (Fintype.card κ) d
      = derivative (agesPolyOf psiF p0 g u rho rem (extantNum d) L) := by
  induction L using List.reverseRecOn generalizing κ with
  | nil =>
    have h0 : d = fun _ => 0 := by
      funext i
      by_contra hi
      have : d i ∈ ((Finset.univ : Finset κ).val.map d).filter (· ≠ 0) :=
        Multiset.mem_filter.2 ⟨Multiset.mem_map_of_mem _ (Finset.mem_univ_val i), hi⟩
      rw [hd] at this; simp at this
    subst h0
    have he : extantNum (fun _ : κ => (0 : ℝ)) = Fintype.card κ := by simp [extantNum]
    rw [he] at hm ⊢
    exact cppSumOf_zero hu0 hm rfl
  | append_singleton L s ih =>
    rw [List.pairwise_append] at hL
    obtain ⟨hL1, -, hLs⟩ := hL
    have hLs' : ∀ x ∈ L, x < s := fun x hx => hLs x hx s (by simp)
    have hs0 : 0 < s := hL0 s (by simp)
    -- the oldest fossil
    have hsmem : s ∈ ((Finset.univ : Finset κ).val.map d).filter (· ≠ 0) := by rw [hd]; simp
    obtain ⟨hsm, -⟩ := Multiset.mem_filter.1 hsmem
    obtain ⟨f, -, hf⟩ := Multiset.mem_map.1 hsm
    set κ' := {x // x ≠ f}
    set d' : κ' → ℝ := fun x => d x with hd'
    have hval := univ_val_map_subtypeNe f d
    have hd'L : ((Finset.univ : Finset κ').val.map d').filter (· ≠ 0) = ↑L := by
      have := hd
      rw [hval, Multiset.filter_cons_of_pos _ (by rw [hf]; exact hs0.ne'), hf,
        show ((L ++ [s] : List ℝ) : Multiset ℝ) = s ::ₘ (L : Multiset ℝ) by simp] at this
      exact (Multiset.cons_inj_right s).1 this
    have hext : extantNum d' = extantNum d := by
      rw [extantNum_eq_card, extantNum_eq_card, hval,
        Multiset.filter_cons_of_neg _ (by rw [hf]; exact hs0.ne')]
    have hcard : Fintype.card κ = Fintype.card κ' + 1 := by
      rw [← Fintype.card_option, Fintype.card_congr (Equiv.optionSubtypeNe f)]
    have hm' : 1 ≤ Fintype.card κ' := by
      rw [← hext] at hm
      exact hm.trans (Finset.card_le_univ _)
    have hlt : ∀ x, d' x < s := fun x => by
      by_cases hx : d' x = 0
      · rw [hx]; exact hs0
      · have : d' x ∈ ((Finset.univ : Finset κ').val.map d').filter (· ≠ 0) :=
          Multiset.mem_filter.2 ⟨Multiset.mem_map_of_mem _ (Finset.mem_univ_val x), hx⟩
        rw [hd'L] at this
        exact hLs' _ (by simpa using this)
    have hcomp : d ∘ Equiv.optionSubtypeNe f = fun o : Option κ' => o.elim s d' := by
      funext o; cases o with
      | none => simp [hf]
      | some x => rfl
    rw [← cppSumOf_comp_equiv (Equiv.optionSubtypeNe f), hcomp, hcard,
      cppSumOf_option hs0 hm' d' hlt,
      ih hL1 (fun x hx => hL0 x (by simp [hx])) d' hd'L (hext ▸ hm), hext, agesPolyOf_append,
      agesStepOf_eq_cppQOf]

/-- **The sum over the planar orderings is `Ψ'`** at the ages `d`: nonnegative, the nonzero ones
distinct, at least one at the present. -/
theorem cppSumOf_eq_derivative_agesPolyOf_fossilAges (hu0 : u 0 = 0) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) :
    cppSumOf psiF p0 g u rho rem (Fintype.card ι) d
      = derivative (agesPolyOf psiF p0 g u rho rem (extantNum d) (fossilAges d)) := by
  have hcoe : ((fossilAges d : List ℝ) : Multiset ℝ)
      = ((Finset.univ : Finset ι).val.map d).filter (· ≠ 0) := by
    rw [fossilAges, Multiset.sort_eq, Multiset.filter_map]
    rfl
  have hnd : (fossilAges d).Nodup := by
    rw [← Multiset.coe_nodup, fossilAges, Multiset.sort_eq]
    refine Multiset.Nodup.map_on (fun i hi j hj hij => ?_) (Finset.nodup _)
    exact hinj i j hij (Finset.mem_filter.1 hi).2
  have hsorted : (fossilAges d).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  refine cppSumOf_eq_derivative_agesPolyOf hu0 _
    ((hsorted.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2)
    (fun x hx => ?_) d hcoe.symm hm
  rw [fossilAges, Multiset.mem_sort, Multiset.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact lt_of_le_of_ne (hd0 i) (Finset.mem_filter.1 hi).2.symm

end Main

end PhyloLean
