import PhyloLean.BirthDeath.Forward.FossilAgesRec

/-!
# The recursion as a sum over the planar orderings of the samples

The polynomial `Ψ` of `FossilAgesRec` (#40) counts, with weights, the planar trees with the given
sampling ages. A planar tree with its tips in left-to-right order is determined by the tips and the
heights of the gaps between neighbours (the coalescent point process). Integrating the density of
`saMeasure` over the free gap heights in the time `u` (`agesU`), in which a branching contributes
`du`, every free gap between the neighbours `x`, `y` gives `y_T - u(max(age x, age y))`; a sampled
ancestor is a tip tied to the gap on its right, which is pinned at its age, needs its right
neighbour younger, and carries `ψ (1 - r)` (the `1/2` of an ancestor in `saTaxa` is the one
orientation of the two that puts it on the left). `cppW` is that weight of one ordering, a
polynomial in the `u`-time `y` of the origin, and `cppSum` sums it over the labellings and the
kinds (tip or sampled ancestor) of the samples.

**The insertion step** (`cppInsSum_eq`). Insert the oldest sample `s` into an ordering `c` of the
younger ones, at each position and of each kind: into a free gap `y - v` as a tip it gives
`w(s) (y - u(s))²`, as a sampled ancestor `ψ (1 - r) (y - u(s))`; next to a pinned gap or at the
right end as a sampled ancestor, `0`; at the left end `ψ (1 - r)` or `w(s) (y - u(s))`, at the right
end as a tip `w(s) (y - u(s))`. With `Q = (y - u(s)) (ψ (1 - r) + w(s) (y - u(s)))` the sum is
`Q' W(c) + Q W(c)'`, since `W(c)'` is the sum over the free gaps of `W(c)` without that gap:

  `∑_{positions, kinds} W(c with s) = (Q W(c))'`.

This is the time-weighted form of eq. (2) of Gavryushkina, Welch & Drummond, *Recursive algorithms
for phylogenetic tree counting*, Algorithms Mol. Biol. 8:26 (2013), with one sample at the oldest
sampling time: there the `j` lineages present at a sampling time each take the sample as a sampled
ancestor, or it starts a new lineage; here the lineages present are the free gaps, and the time
between events is carried by the factors `y - u`.

**The recursion** (`cppSum_eq_derivative_agesPoly`). With no fossil every ordering has weight
`(4 ρ)^m y^{m-1}` and `cppSum = m! (4 ρ)^m y^{m-1} = Ψ₀'` (`cppSum_zero`); adding the oldest fossil
to the labels (`cppSum_option`) is `agesStep` on `Ψ` (`agesStep_eq_cppQ`), so

  `cppSum(d) = Ψ'`, `Ψ = agesPoly m (fossilAges d)`,

for nonnegative ages whose nonzero values are distinct and with `m ≥ 1` samples at the present
(`cppSum_eq_derivative_agesPoly_fossilAges`). `FossilAgesCPP` identifies `cppSum` with the
normaliser.

| Object | Meaning |
|---|---|
| `cppItem x`, `cppGap x y` | the factor of a sample (`ψ (1 - r)` for a sampled ancestor, `saTip` for a tip); of the gap between neighbours (pinned or `y - u(max)`) |
| `cppW c` | the weight of the ordering `c` of the samples (age, sampled ancestor) |
| `cppIns a i l`, `cppInsSum s c` | insertion at position `i`; the sum over the insertions of a sample at age `s` |
| `cppR s`, `cppQ s` | `ψ (1 - r) + w(s) (y - u(s))` and `Q = (y - u(s)) R`, so that `agesStep s Ψ = Q Ψ'` |
| `cppSum n d` | **the sum over the labellings `Fin n ≃ κ` and the kinds of the weights of the orderings** |

| Theorem | Statement |
|---|---|
| `cppInsSum_eq` | **inserting the oldest sample: `∑ W(c with s) = (Q W(c))'`** (time-weighted eq. (2) of Gavryushkina et al. 2013) |
| `ofFn_eq_cppIns`, `bijective_cppOptEquiv` | a labelling of `n + 1` positions by `Option κ` is the position of `none` and a labelling by `κ` |
| `cppSum_option` | **adding the oldest sample to the labels: `cppSum (n + 1) = (Q cppSum n)'`** |
| `cppW_zero`, `cppSum_zero` | every sample at the present: `cppSum = m! (4 ρ)^m y^{m-1} = Ψ₀'` |
| `cppSum_eq_derivative_agesPoly` | **`cppSum = Ψ'`** for fossils at distinct positive ages, given by their multiset |
| `cppSum_eq_derivative_agesPoly_fossilAges` | **`cppSum(d) = (agesPoly m (fossilAges d))'`** |
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-! ### The weight of a planar ordering -/

variable (lam mu psi rho r) in
/-- The factor of a sample `(a, b)` at age `a`: a sampled ancestor (`b`) has `ψ (1 - r)`, a tip
`saTip a`. -/
noncomputable def cppItem (x : ℝ × Bool) : ℝ :=
  if x.2 then psi * (1 - r) else saTip lam mu psi rho r x.1

variable (lam mu psi rho) in
/-- The factor of the gap between the neighbours `x` (left) and `y` (right): pinned at the age of
`x` when `x` is a sampled ancestor, which needs `x` in the past and `y` younger; free otherwise,
`y - u(max)`. -/
noncomputable def cppGap (x y : ℝ × Bool) : ℝ[X] :=
  if x.2 then (if y.1 < x.1 ∧ 0 < x.1 then 1 else 0)
  else X - C (agesU lam mu psi rho (max x.1 y.1))

variable (lam mu psi rho r) in
/-- The weight of a planar ordering of the samples, as a polynomial in the `u`-time of the origin:
the factors of the samples and of the gaps; the last sample has no gap on its right and is not a
sampled ancestor. -/
noncomputable def cppW : List (ℝ × Bool) → ℝ[X]
  | [] => 1
  | [x] => if x.2 then 0 else C (cppItem lam mu psi rho r x)
  | x :: y :: l => C (cppItem lam mu psi rho r x) * cppGap lam mu psi rho x y * cppW (y :: l)

/-- Insert `a` at position `i`. -/
def cppIns {α : Type*} (a : α) : ℕ → List α → List α
  | 0, l => a :: l
  | _ + 1, [] => [a]
  | i + 1, x :: l => x :: cppIns a i l

@[simp] theorem cppIns_zero {α : Type*} (a : α) (l : List α) : cppIns a 0 l = a :: l := rfl

@[simp] theorem cppIns_succ_cons {α : Type*} (a x : α) (i : ℕ) (l : List α) :
    cppIns a (i + 1) (x :: l) = x :: cppIns a i l := rfl

theorem cppW_cons_cons (x y : ℝ × Bool) (l : List (ℝ × Bool)) :
    cppW lam mu psi rho r (x :: y :: l)
      = C (cppItem lam mu psi rho r x) * cppGap lam mu psi rho x y * cppW lam mu psi rho r (y :: l) :=
  rfl

variable (lam mu psi rho r) in
/-- `R = ψ (1 - r) + w(s) (y - u(s))`. -/
noncomputable def cppR (s : ℝ) : ℝ[X] :=
  C (psi * (1 - r)) + C (saTip lam mu psi rho r s) * (X - C (agesU lam mu psi rho s))

variable (lam mu psi rho r) in
/-- `Q = (y - u(s)) R`: `agesStep s Ψ = Q Ψ'`. -/
noncomputable def cppQ (s : ℝ) : ℝ[X] := (X - C (agesU lam mu psi rho s)) * cppR lam mu psi rho r s

theorem agesStep_eq_cppQ (s : ℝ) (P : ℝ[X]) :
    agesStep lam mu psi rho r s P = cppQ lam mu psi rho r s * derivative P := by
  simp [agesStep, cppQ, cppR, mul_assoc]

/-- The oldest sample put first. -/
theorem cppW_head {s : ℝ} (hs : 0 < s) {y : ℝ × Bool} (hy : y.1 < s) (l : List (ℝ × Bool)) :
    cppW lam mu psi rho r ((s, false) :: y :: l) + cppW lam mu psi rho r ((s, true) :: y :: l)
      = cppR lam mu psi rho r s * cppW lam mu psi rho r (y :: l) := by
  rw [cppW_cons_cons, cppW_cons_cons]
  simp [cppItem, cppGap, max_eq_left hy.le, hy, hs, cppR]
  ring

variable (lam mu psi rho r) in
/-- The sum over the positions and the two kinds of an inserted sample at age `s`. -/
noncomputable def cppInsSum (s : ℝ) (c : List (ℝ × Bool)) : ℝ[X] :=
  ∑ i ∈ Finset.range (c.length + 1),
    (cppW lam mu psi rho r (cppIns (s, false) i c) + cppW lam mu psi rho r (cppIns (s, true) i c))

/-- **Inserting the oldest sample**: over its positions and its two kinds (a tip, a sampled
ancestor), `∑ W(c with s inserted) = (Q W(c))'`, for a nonempty ordering `c` of younger samples.
The time-weighted form of eq. (2) of Gavryushkina, Welch & Drummond (2013) with one sample at the
oldest time. -/
theorem cppInsSum_eq {s : ℝ} (hs : 0 < s) :
    ∀ c : List (ℝ × Bool), c ≠ [] → (∀ x ∈ c, x.1 < s) →
      cppInsSum lam mu psi rho r s c = derivative (cppQ lam mu psi rho r s * cppW lam mu psi rho r c)
  | [], h, _ => absurd rfl h
  | [x], _, hc => by
    have hx : x.1 < s := hc x (by simp)
    obtain ⟨a, b⟩ := x
    simp only at hx
    rw [cppInsSum]
    simp only [List.length_singleton, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      cppIns_zero, cppIns_succ_cons]
    rw [cppW_cons_cons, cppW_cons_cons, cppW_cons_cons, cppW_cons_cons]
    cases b
    · simp only [cppW, cppItem, cppGap, cppQ, cppR, max_eq_left hx.le, max_eq_right hx.le, hx,
        hs, Bool.false_eq_true, ↓reduceIte, and_self]
      simp only [derivative_mul, derivative_add, derivative_C, derivative_sub, derivative_X]
      ring
    · simp only [cppW, cppItem, cppGap, cppQ, cppR, hx, hs, ↓reduceIte, not_lt.2 hx.le,
        mul_zero, add_zero, derivative_zero, false_and]
      simp
  | x :: y :: l, _, hc => by
    have hx : x.1 < s := hc x (by simp)
    have hc' : ∀ z ∈ y :: l, z.1 < s := fun z hz => hc z (List.mem_cons_of_mem _ hz)
    have ih := cppInsSum_eq hs (y :: l) (List.cons_ne_nil _ _) hc'
    have hy : y.1 < s := hc' y (by simp)
    -- the pieces
    set P := cppW lam mu psi rho r (y :: l) with hP
    set ix := C (cppItem lam mu psi rho r x) with hix
    set γ := cppGap lam mu psi rho x y with hγ
    set R := cppR lam mu psi rho r s with hR
    set Q := cppQ lam mu psi rho r s with hQ
    have hG0 : cppW lam mu psi rho r ((s, false) :: y :: l) +
        cppW lam mu psi rho r ((s, true) :: y :: l) = R * P := cppW_head hs hy l
    have hfirst : cppW lam mu psi rho r ((s, false) :: x :: y :: l) +
        cppW lam mu psi rho r ((s, true) :: x :: y :: l) = R * (ix * γ * P) := by
      rw [cppW_head hs hx, cppW_cons_cons]
    -- the sum of the insertions into `y :: l`, without the first position
    have hrest : ∑ i ∈ Finset.range (l.length + 1),
        (cppW lam mu psi rho r (cppIns (s, false) (i + 1) (y :: l)) +
          cppW lam mu psi rho r (cppIns (s, true) (i + 1) (y :: l)))
        = derivative (Q * P) - R * P := by
      rw [← ih, cppInsSum, List.length_cons, Finset.sum_range_succ' _ (l.length + 1)]
      simp only [cppIns_zero]
      rw [hG0]; ring
    have hF0 : cppW lam mu psi rho r (x :: (s, false) :: y :: l) +
        cppW lam mu psi rho r (x :: (s, true) :: y :: l)
        = ix * derivative γ * (Q * P) := by
      rw [cppW_cons_cons x (s, false), cppW_cons_cons x (s, true), ← hix]
      obtain ⟨a, b⟩ := x
      simp only at hx
      cases b
      · have e1 : cppGap lam mu psi rho (a, false) (s, false) = X - C (agesU lam mu psi rho s) := by
          simp [cppGap, max_eq_right hx.le]
        have e2 : cppGap lam mu psi rho (a, false) (s, true) = X - C (agesU lam mu psi rho s) := by
          simp [cppGap, max_eq_right hx.le]
        have e3 : derivative γ = 1 := by
          simp [hγ, cppGap]
        rw [e1, e2, e3, hQ, cppQ, ← hR]
        linear_combination (ix * (X - C (agesU lam mu psi rho s))) * hG0
      · have e1 : ∀ b', cppGap lam mu psi rho (a, true) (s, b') = 0 := fun b' => by
          simp [cppGap, not_lt.2 hx.le]
        have e3 : derivative γ = 0 := by
          rw [hγ, cppGap]; simp only [↓reduceIte]; split_ifs <;> simp
        rw [e1, e1, e3]; ring
    have hmid : ∀ i, cppW lam mu psi rho r (x :: cppIns (s, false) (i + 1) (y :: l)) +
        cppW lam mu psi rho r (x :: cppIns (s, true) (i + 1) (y :: l))
        = ix * γ * (cppW lam mu psi rho r (cppIns (s, false) (i + 1) (y :: l)) +
          cppW lam mu psi rho r (cppIns (s, true) (i + 1) (y :: l))) := fun i => by
      simp only [cppIns_succ_cons, cppW_cons_cons x y]
      ring
    rw [cppInsSum, List.length_cons, List.length_cons, Finset.sum_range_succ' _ (l.length + 1 + 1)]
    simp only [cppIns_succ_cons, cppIns_zero]
    rw [Finset.sum_range_succ' _ (l.length + 1), cppIns_zero, cppIns_zero]
    rw [show (∑ i ∈ Finset.range (l.length + 1),
        (cppW lam mu psi rho r (x :: cppIns (s, false) (i + 1) (y :: l)) +
          cppW lam mu psi rho r (x :: cppIns (s, true) (i + 1) (y :: l))))
        = ix * γ * (derivative (Q * P) - R * P) by
      rw [← hrest, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hmid i]
    rw [hF0, hfirst, cppW_cons_cons, ← hix, ← hγ, ← hP]
    rw [show Q * (ix * γ * P) = ix * (γ * (Q * P)) by ring, hix, derivative_C_mul, ← hix]
    simp only [derivative_mul]
    ring

/-! ### Sums over the labellings -/

/-- A list of values of `G` is the list without the value at `i`, with it inserted at `i`. -/
theorem ofFn_eq_cppIns {α : Type*} {n : ℕ} (G : Fin (n + 1) → α) (i : Fin (n + 1)) :
    List.ofFn G = cppIns (G i) (i : ℕ) (List.ofFn fun j => G (i.succAbove j)) := by
  induction n with
  | zero =>
    have : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    subst this
    simp [List.ofFn_succ]
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      rw [List.ofFn_succ, List.ofFn_succ (f := fun k => G (j.succ.succAbove k))]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.val_succ, cppIns_succ_cons]
      congr 1
      exact ih (fun k => G k.succ) j

section Sum

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (lam mu psi rho r) in
/-- **The sum over the planar orderings**: over the labellings `e` of the positions and the kinds
`b` (sampled ancestor or tip) of the samples, of the weight of the ordering. -/
noncomputable def cppSum (n : ℕ) (d : κ → ℝ) : ℝ[X] :=
  ∑ e : Fin n ≃ κ, ∑ b : Fin n → Bool, cppW lam mu psi rho r (List.ofFn fun k => (d (e k), b k))

/-- `cppSum` does not depend on the names of the samples. -/
theorem cppSum_comp_equiv {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (σ : κ' ≃ κ) (n : ℕ)
    (d : κ → ℝ) : cppSum lam mu psi rho r n (d ∘ σ) = cppSum lam mu psi rho r n d := by
  unfold cppSum
  exact Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) σ) _ _ fun e => rfl

/-- The labellings of `n + 1` positions by `Option κ`: the position `i` of `none`, and a labelling
of the other positions by `κ`. -/
def cppOptEquiv {n : ℕ} (p : Fin (n + 1) × (Fin n ≃ κ)) : Fin (n + 1) ≃ Option κ :=
  (finSuccEquiv' p.1).trans p.2.optionCongr

@[simp] theorem cppOptEquiv_self {n : ℕ} (i : Fin (n + 1)) (e : Fin n ≃ κ) :
    cppOptEquiv (i, e) i = none := by
  simp [cppOptEquiv]

@[simp] theorem cppOptEquiv_succAbove {n : ℕ} (i : Fin (n + 1)) (e : Fin n ≃ κ) (j : Fin n) :
    cppOptEquiv (i, e) (i.succAbove j) = some (e j) := by
  simp [cppOptEquiv]

theorem bijective_cppOptEquiv {n : ℕ} :
    Function.Bijective (cppOptEquiv (κ := κ) (n := n)) := by
  constructor
  · rintro ⟨i, e⟩ ⟨j, e'⟩ h
    have hij : i = j := by
      have h1 := congrArg (fun E : Fin (n + 1) ≃ Option κ => E.symm none) h
      rw [(Equiv.symm_apply_eq _).2 (cppOptEquiv_self i e).symm,
        (Equiv.symm_apply_eq _).2 (cppOptEquiv_self j e').symm] at h1
      exact h1
    subst hij
    have h2 : e.optionCongr = e'.optionCongr := by
      ext x : 1
      have := congrArg (fun E : Fin (n + 1) ≃ Option κ => E ((finSuccEquiv' i).symm x)) h
      simpa [cppOptEquiv] using this
    rw [Equiv.optionCongr_injective h2]
  · intro E
    set i := E.symm none
    set E' : Option (Fin n) ≃ Option κ := (finSuccEquiv' i).symm.trans E
    have hE' : E' none = none := by
      simp only [E', Equiv.trans_apply, finSuccEquiv'_symm_none, i, Equiv.apply_symm_apply]
    refine ⟨(i, Equiv.removeNone E'), ?_⟩
    have hc : (Equiv.removeNone E').optionCongr = E' := by
      ext x : 1
      cases x with
      | none => simp [hE']
      | some x =>
        have hne : E' (some x) ≠ none := fun h => by
          rw [← hE'] at h; exact absurd (E'.injective h) (by simp)
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
        rw [Equiv.optionCongr_apply, Option.map_some, Equiv.removeNone_some _ ⟨y, hy⟩]
    ext k : 1
    simp only [cppOptEquiv, Equiv.trans_apply, hc, E', Equiv.symm_apply_apply]

/-- **Adding the oldest sample to the labels**: with the labels `Option κ`, `none` at age `s`
older than every other, `cppSum (n + 1) = (Q cppSum n)'`, `n ≥ 1`. -/
theorem cppSum_option {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) (d : κ → ℝ) (hd : ∀ x, d x < s) :
    cppSum lam mu psi rho r (n + 1) (fun o : Option κ => o.elim s d)
      = derivative (cppQ lam mu psi rho r s * cppSum lam mu psi rho r n d) := by
  unfold cppSum
  rw [← Fintype.sum_bijective _ bijective_cppOptEquiv
      (fun p => ∑ b : Fin (n + 1) → Bool, cppW lam mu psi rho r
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
  calc ∑ i : Fin (n + 1), ∑ b : Fin (n + 1) → Bool, cppW lam mu psi rho r
          (List.ofFn fun k => ((cppOptEquiv (i, e) k).elim s d, b k))
      = ∑ i : Fin (n + 1), ∑ β : Bool, ∑ b' : Fin n → Bool, cppW lam mu psi rho r
          (cppIns (s, β) (i : ℕ) (List.ofFn fun j => (d (e j), b' j))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Bool) i), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun b' _ => ?_
        rw [Fin.insertNthEquiv_apply, hins]
    _ = ∑ b' : Fin n → Bool, cppInsSum lam mu psi rho r s (List.ofFn fun j => (d (e j), b' j)) := by
        refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [cppInsSum, List.length_ofFn, ← Fin.sum_univ_eq_sum_range
          (fun i => cppW lam mu psi rho r (cppIns (s, false) i (List.ofFn fun j => (d (e j), b' j)))
            + cppW lam mu psi rho r (cppIns (s, true) i (List.ofFn fun j => (d (e j), b' j))))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_bool, add_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun b' _ => cppInsSum_eq hs _ ?_ ?_
        · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          simp [List.ofFn_succ]
        · intro x hx
          obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
          exact hd _

/-! ### No fossil -/

/-- With every sample at the present, an ordering has weight `(4 ρ)^n y^{n-1}` when no sample is
a sampled ancestor, and `0` otherwise. -/
theorem cppW_zero : ∀ c : List (ℝ × Bool), c ≠ [] → (∀ x ∈ c, x.1 = 0) →
    cppW lam mu psi rho r c
      = if ∀ x ∈ c, x.2 = false then C ((4 * rho) ^ c.length) * X ^ (c.length - 1) else 0
  | [], h, _ => absurd rfl h
  | [x], _, hc => by
    obtain ⟨a, b⟩ := x
    have ha : a = 0 := hc (a, b) (by simp)
    subst ha
    cases b <;> simp [cppW, cppItem, saTip]
  | x :: y :: l, _, hc => by
    have ih := cppW_zero (y :: l) (List.cons_ne_nil _ _) fun z hz => hc z (List.mem_cons_of_mem _ hz)
    obtain ⟨a, b⟩ := x
    have ha : a = 0 := hc (a, b) (by simp)
    have hy : y.1 = 0 := hc y (by simp)
    subst ha
    rw [cppW_cons_cons, ih]
    cases b
    · have hg : cppGap lam mu psi rho ((0 : ℝ), false) y = X := by
        simp [cppGap, hy, agesU_zero]
      rw [hg]
      simp only [cppItem, saTip, Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp,
        true_and, List.length_cons]
      split_ifs
      · rw [show l.length + 1 + 1 - 1 = (l.length + 1 - 1) + 1 by omega]
        simp only [map_mul, map_pow]
        ring
      · simp
    · simp [cppGap, hy]

theorem sum_ofFn_zero (n : ℕ) (hn : 1 ≤ n) (e : Fin n ≃ κ) :
    ∑ b : Fin n → Bool, cppW lam mu psi rho r (List.ofFn fun k => ((fun _ : κ => (0 : ℝ)) (e k), b k))
      = C ((4 * rho) ^ n) * X ^ (n - 1) := by
  have hne : ∀ b : Fin n → Bool, (List.ofFn fun k => ((0 : ℝ), b k)) ≠ [] := fun b => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [List.ofFn_succ]
  simp only
  rw [Finset.sum_congr rfl fun b _ => cppW_zero _ (hne b) fun x hx => by
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx; rfl]
  simp only [List.length_ofFn]
  have hiff : ∀ b : Fin n → Bool, (∀ x ∈ List.ofFn fun k => ((0 : ℝ), b k), x.2 = false) ↔
      b = fun _ => false := fun b => by
    constructor
    · intro h; funext k; exact h _ ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)
    · rintro rfl x hx
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx; rfl
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' Finset.univ (fun _ => false), ite_eq_left_iff.2 fun h => absurd (Finset.mem_univ _) h]

/-- **No fossil**: `cppSum = n! (4 ρ)^n y^{n-1} = Ψ₀'`. -/
theorem cppSum_zero {n : ℕ} (hn : 1 ≤ n) (hκ : Fintype.card κ = n) :
    cppSum lam mu psi rho r n (fun _ : κ => (0 : ℝ))
      = derivative (agesPoly lam mu psi rho r n []) := by
  unfold cppSum
  rw [Finset.sum_congr rfl fun e _ => sum_ofFn_zero n hn e, Finset.sum_const, Finset.card_univ,
    Fintype.card_equiv (Fintype.equivFinOfCardEq hκ).symm, Fintype.card_fin, agesPoly,
    List.foldl_nil, derivative_C_mul_X_pow, nsmul_eq_mul]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [← C_eq_natCast, ← mul_assoc, ← C_mul]
  congr 2
  simp only [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  ring

end Sum

/-! ### The recursion as a sum over the orderings -/

section Main

theorem univ_val_map_subtypeNe {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ) (d : κ → ℝ) :
    (Finset.univ : Finset κ).val.map d
      = d f ::ₘ (Finset.univ : Finset {x // x ≠ f}).val.map fun x : {x // x ≠ f} => d x := by
  rw [← Multiset.map_univ_val_equiv (Equiv.optionSubtypeNe f), Multiset.map_map]
  change Multiset.map (d ∘ Equiv.optionSubtypeNe f) (none ::ₘ Finset.univ.val.map some) = _
  rw [Multiset.map_cons, Multiset.map_map]
  rfl

/-- The number of samples at the present, from the values. -/
theorem extantNum_eq_card {κ : Type*} [Fintype κ] [DecidableEq κ] (d : κ → ℝ) :
    extantNum d = Multiset.card (((Finset.univ : Finset κ).val.map d).filter (· = 0)) := by
  rw [extantNum, Multiset.filter_map, Multiset.card_map]
  rfl

/-- **The sum over the planar orderings is `Ψ'`**, for the samples at the present (`m ≥ 1`) and
fossils at the distinct positive ages `L`, in increasing order (stated through the multiset of the
nonzero ages). -/
theorem cppSum_eq_derivative_agesPoly (L : List ℝ) (hL : L.Pairwise (· < ·))
    (hL0 : ∀ x ∈ L, 0 < x) {κ : Type*} [Fintype κ] [DecidableEq κ] (d : κ → ℝ)
    (hd : ((Finset.univ : Finset κ).val.map d).filter (· ≠ 0) = ↑L) (hm : 1 ≤ extantNum d) :
    cppSum lam mu psi rho r (Fintype.card κ) d
      = derivative (agesPoly lam mu psi rho r (extantNum d) L) := by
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
    exact cppSum_zero hm rfl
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
    rw [← cppSum_comp_equiv (Equiv.optionSubtypeNe f), hcomp, hcard,
      cppSum_option hs0 hm' d' hlt,
      ih hL1 (fun x hx => hL0 x (by simp [hx])) d' hd'L (hext ▸ hm), hext, agesPoly_append,
      agesStep_eq_cppQ]

/-- **The sum over the planar orderings is `Ψ'`** at the ages `d`: nonnegative, the nonzero ones
distinct, at least one at the present. -/
theorem cppSum_eq_derivative_agesPoly_fossilAges {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) :
    cppSum lam mu psi rho r (Fintype.card ι) d
      = derivative (agesPoly lam mu psi rho r (extantNum d) (fossilAges d)) := by
  have hcoe : ((fossilAges d : List ℝ) : Multiset ℝ)
      = ((Finset.univ : Finset ι).val.map d).filter (· ≠ 0) := by
    rw [fossilAges, Multiset.sort_eq, Multiset.filter_map]
    rfl
  have hnd : (fossilAges d).Nodup := by
    rw [← Multiset.coe_nodup, fossilAges, Multiset.sort_eq]
    refine Multiset.Nodup.map_on (fun i hi j hj hij => ?_) (Finset.nodup _)
    exact hinj i j hij (Finset.mem_filter.1 hi).2
  have hsorted : (fossilAges d).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  refine cppSum_eq_derivative_agesPoly _ ((hsorted.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2)
    (fun x hx => ?_) d hcoe.symm hm
  rw [fossilAges, Multiset.mem_sort, Multiset.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact lt_of_le_of_ne (hd0 i) (Finset.mem_filter.1 hi).2.symm

end Main

end PhyloLean
