import PhyloLean.Cites
import PhyloLean.TreeTopology.Diameter
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The NNI distance is at most `n ⌈log₂ n⌉ + O(n)`

Two rooted topologies on the same `n` tips are joined by at most `n ⌈log₂ n⌉ + 3n` rooted nearest
neighbour interchanges. The leading term is that of Li, Tromp and Zhang (1996) for unrooted trees,
`n log₂ n + O(n)`; with the lower bound of order `n log n` from counting, the rooted NNI diameter
is of order `n log n`.

The moves are rotations `((A, B), C) ↦ (A, (B, C))` of shapes, which are NNIs of the topologies;
swaps of children are free, since they do not change the topology. The proof sorts the tips.

1. **Caterpillars.** `cat x l` is the caterpillar with the tips `x :: l` read down its spine. Any
   shape reaches the caterpillar of its leaves read from left to right (`leavesL`) in at most
   `n - 1` rotations (`sWithin_toCat`): each rotation puts one more interior vertex on the right
   spine. Undoing the rotations, such a caterpillar reaches the shape in as many.
2. **Merging.** `node (cat x a) (cat y b)` reaches the caterpillar of any interleaving of `x :: a`
   and `y :: b` in `|a| + |b| + 1` rotations (`sWithin_merge`): one rotation brings the next tip of
   the interleaving to the top, after a swap if it comes from the right.
3. **Merge sort.** On the balanced shape `bal d π` with the tips `π` (halves, recursively), sorting
   each half into the target order and merging costs `M(n) ≤ M(⌊n/2⌋) + M(⌈n/2⌉) + n - 1`, at most
   `n ⌈log₂ n⌉` (`sWithin_sort`).
4. A shape `s` reaches the caterpillar of its leaves, then the balanced shape with those leaves,
   then the caterpillar of the leaves of `s'` in their order, then `s'`.

| Object | Meaning |
|---|---|
| `Shape.cat x l` | the caterpillar with the tips `x :: l` from the root down |
| `Shape.leavesL s` | the leaves of a shape from left to right |
| `Shape.bal d π` | the balanced shape with the leaves `π` |
| `Shape.Interleave a b m` | `m` interleaves `a` and `b`, keeping the order within each |

| Theorem | Statement |
|---|---|
| `Shape.sWithin_toCat` | a shape reaches the caterpillar of its leaves in `n - 1` rotations |
| `Shape.sWithin_merge` | merging two caterpillars costs one rotation per tip, less one |
| `Shape.sWithin_sort` | merge sort on the balanced shape costs `n ⌈log₂ n⌉` rotations |
| `nni_diameter_log` | **two rooted topologies on the same `n` tips are joined by at most `n ⌈log₂ n⌉ + 3n` NNIs** |
| `nni_diameter_logb` | the same with `log₂` real: at most `n log₂ n + 4n` |
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [DecidableEq ι]

namespace Shape

/-! ### Caterpillars and leaves in order -/

/-- The caterpillar with the tips `x :: l` read down its spine from the root. -/
def cat : ι → List ι → Shape ι
  | x, [] => leaf x
  | x, y :: l => node (leaf x) (cat y l)

/-- The leaves of a shape, read from left to right. -/
def leavesL : Shape ι → List ι
  | leaf i => [i]
  | node l r => leavesL l ++ leavesL r

theorem leavesL_ne_nil : ∀ s : Shape ι, leavesL s ≠ []
  | leaf _ => List.cons_ne_nil _ _
  | node l _ => by
    simp only [leavesL, ne_eq, List.append_eq_nil_iff, not_and]
    exact fun h => absurd h (leavesL_ne_nil l)

theorem exists_leavesL (s : Shape ι) : ∃ a rest, leavesL s = a :: rest := by
  obtain ⟨a, rest, h⟩ := List.exists_cons_of_ne_nil (leavesL_ne_nil s)
  exact ⟨a, rest, h⟩

theorem length_leavesL : ∀ s : Shape ι, (leavesL s).length = leafCount s
  | leaf _ => rfl
  | node l r => by simp only [leavesL, List.length_append, length_leavesL l, length_leavesL r,
      leafCount]

theorem mem_leavesL : ∀ (s : Shape ι) (i : ι), i ∈ leavesL s ↔ i ∈ tips s
  | leaf j, i => by simp [leavesL, tips]
  | node l r, i => by simp [leavesL, tips, mem_leavesL l, mem_leavesL r]

theorem nodup_leavesL : ∀ {s : Shape ι}, WellFormed s → (leavesL s).Nodup
  | leaf _, _ => List.nodup_singleton _
  | node l r, ⟨hd, hl, hr⟩ => by
    rw [leavesL, List.nodup_append]
    refine ⟨nodup_leavesL hl, nodup_leavesL hr, fun a ha b hb hab => ?_⟩
    subst hab
    exact disjoint_left.1 hd ((mem_leavesL l a).1 ha) ((mem_leavesL r a).1 hb)

theorem leavesL_cat : ∀ (x : ι) (l : List ι), leavesL (cat x l) = x :: l
  | _, [] => rfl
  | x, y :: l => by simp only [cat, leavesL, leavesL_cat y l, List.singleton_append]

theorem leafCount_cat (x : ι) (l : List ι) : leafCount (cat x l) = l.length + 1 := by
  rw [← length_leavesL, leavesL_cat, List.length_cons]

/-! ### Any shape to a caterpillar -/

/-- A shape hanging as the left child of a caterpillar folds into the spine, one rotation per
interior vertex. -/
theorem sWithin_fold : ∀ (A : Shape ι) (x : ι) (l : List ι) (a : ι) (rest : List ι),
    leavesL A = a :: rest →
    SWithin RotStep (leafCount A - 1) (node A (cat x l)) (cat a (rest ++ x :: l))
  | leaf i, x, l, a, rest, h => by
    simp only [leavesL, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl _ _
  | node A₁ A₂, x, l, a, rest, h => by
    obtain ⟨a₁, r₁, h₁⟩ := exists_leavesL A₁
    obtain ⟨a₂, r₂, h₂⟩ := exists_leavesL A₂
    rw [leavesL, h₁, h₂, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have t₂ := (sWithin_fold A₂ x l a₂ r₂ h₂).node_right A₁
    have t₁ := sWithin_fold A₁ a₂ (r₂ ++ x :: l) a₁ r₁ h₁
    have e : r₁ ++ a₂ :: (r₂ ++ x :: l) = (r₁ ++ a₂ :: r₂) ++ x :: l := by simp
    rw [e] at t₁
    have p₁ := leafCount_pos A₁
    have p₂ := leafCount_pos A₂
    refine (SWithin.step (.rotate A₁ A₂ (cat x l)) (t₂.trans t₁)).mono ?_
    simp only [leafCount]
    omega

/-- **Any shape reaches the caterpillar of its leaves** in at most `n - 1` rotations. -/
theorem sWithin_toCat : ∀ (s : Shape ι) (a : ι) (rest : List ι), leavesL s = a :: rest →
    SWithin RotStep (leafCount s - 1) s (cat a rest)
  | leaf i, a, rest, h => by
    simp only [leavesL, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl _ _
  | node A B, a, rest, h => by
    obtain ⟨a₁, r₁, h₁⟩ := exists_leavesL A
    obtain ⟨b, rb, hb⟩ := exists_leavesL B
    rw [leavesL, h₁, hb, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have tB := (sWithin_toCat B b rb hb).node_right A
    have tA := sWithin_fold A b rb a₁ r₁ h₁
    refine (tB.trans tA).mono ?_
    have := leafCount_pos A
    have := leafCount_pos B
    simp only [leafCount]
    omega

/-! ### Merging two caterpillars -/

/-- `m` interleaves `a` and `b`: it is a merge of the two lists keeping the order within each. -/
inductive Interleave : List ι → List ι → List ι → Prop
  | nil : Interleave [] [] []
  | left {a b m : List ι} (x : ι) : Interleave a b m → Interleave (x :: a) b (x :: m)
  | right {a b m : List ι} (y : ι) : Interleave a b m → Interleave a (y :: b) (y :: m)

theorem Interleave.symm {a b m : List ι} (h : Interleave a b m) : Interleave b a m := by
  induction h with
  | nil => exact .nil
  | left x _ ih => exact .right x ih
  | right y _ ih => exact .left y ih

theorem Interleave.eq_of_nil_left : ∀ {b m : List ι}, Interleave [] b m → m = b
  | _, _, .nil => rfl
  | _, _, .right y h => by rw [h.eq_of_nil_left]

theorem Interleave.length_eq {a b m : List ι} (h : Interleave a b m) :
    m.length = a.length + b.length := by
  induction h with
  | nil => rfl
  | left x _ ih => simp only [List.length_cons, ih]; omega
  | right y _ ih => simp only [List.length_cons, ih]; omega

/-- The case where the interleaving starts with the head of the left caterpillar. -/
theorem sWithin_merge_left {N : ℕ}
    (ih : ∀ (x : ι) (a : List ι) (y : ι) (b : List ι) (z : ι) (m : List ι),
      a.length + b.length < N → Interleave (x :: a) (y :: b) (z :: m) →
      SWithin RotStep (a.length + b.length + 1) (node (cat x a) (cat y b)) (cat z m))
    (x : ι) (a : List ι) (y : ι) (b m : List ι) (hN : a.length + b.length ≤ N)
    (h : Interleave a (y :: b) m) :
    SWithin RotStep (a.length + b.length + 1) (node (cat x a) (cat y b)) (cat x m) := by
  cases a with
  | nil =>
    rw [h.eq_of_nil_left]
    exact .refl _ _
  | cons x₂ a' =>
    obtain ⟨z₂, m', rfl⟩ : ∃ z₂ m', m = z₂ :: m' := by
      have := h.length_eq
      obtain _ | ⟨z₂, m'⟩ := m
      · simp at this
      · exact ⟨z₂, m', rfl⟩
    have t := (ih x₂ a' y b z₂ m' (by simp at hN; omega) h).node_right (leaf x)
    refine (SWithin.step (.rotate (leaf x) (cat x₂ a') (cat y b)) t).mono ?_
    simp

/-- **Merging two caterpillars**: `node (cat x a) (cat y b)` reaches the caterpillar of any
interleaving of `x :: a` and `y :: b` in `|a| + |b| + 1` rotations. -/
theorem sWithin_merge : ∀ (N : ℕ) (x : ι) (a : List ι) (y : ι) (b : List ι) (z : ι) (m : List ι),
    a.length + b.length ≤ N → Interleave (x :: a) (y :: b) (z :: m) →
    SWithin RotStep (a.length + b.length + 1) (node (cat x a) (cat y b)) (cat z m) := by
  intro N
  induction N with
  | zero =>
    intro x a y b z m hN h
    have ih : ∀ (x : ι) (a : List ι) (y : ι) (b : List ι) (z : ι) (m : List ι),
        a.length + b.length < 0 → Interleave (x :: a) (y :: b) (z :: m) →
        SWithin RotStep (a.length + b.length + 1) (node (cat x a) (cat y b)) (cat z m) :=
      fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    cases h with
    | left _ h => exact sWithin_merge_left ih x a y b m hN h
    | right _ h =>
      have t := sWithin_merge_left ih y b x a m (by omega) h.symm
      rw [Nat.add_comm b.length] at t
      exact .swap (.swap _ _) t
  | succ n ihn =>
    intro x a y b z m hN h
    have ih : ∀ (x : ι) (a : List ι) (y : ι) (b : List ι) (z : ι) (m : List ι),
        a.length + b.length < n + 1 → Interleave (x :: a) (y :: b) (z :: m) →
        SWithin RotStep (a.length + b.length + 1) (node (cat x a) (cat y b)) (cat z m) :=
      fun x a y b z m hl h => ihn x a y b z m (by omega) h
    cases h with
    | left _ h => exact sWithin_merge_left ih x a y b m hN h
    | right _ h =>
      have t := sWithin_merge_left ih y b x a m (by omega) h.symm
      rw [Nat.add_comm b.length] at t
      exact .swap (.swap _ _) t

/-! ### Merge sort on a balanced shape -/

/-- The balanced shape with the leaves `l` from left to right: the two halves, recursively (`d`
is used only for the empty list). -/
def bal (d : ι) (l : List ι) : Shape ι :=
  if h : 2 ≤ l.length then
    node (bal d (l.take (l.length / 2))) (bal d (l.drop (l.length / 2)))
  else
    match l with
    | x :: _ => leaf x
    | [] => leaf d
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

theorem bal_of_two_le (d : ι) {l : List ι} (h : 2 ≤ l.length) :
    bal d l = node (bal d (l.take (l.length / 2))) (bal d (l.drop (l.length / 2))) := by
  rw [bal, dif_pos h]

theorem bal_singleton (d x : ι) : bal d [x] = leaf x := by
  rw [bal, dif_neg (by simp)]

theorem leavesL_bal (d : ι) : ∀ (n : ℕ) (l : List ι), l.length = n → l ≠ [] → leavesL (bal d l) = l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hne
    by_cases h2 : 2 ≤ l.length
    · rw [bal_of_two_le d h2, leavesL,
        ih (l.take (l.length / 2)).length (by simp only [List.length_take]; omega) _ rfl
          (List.ne_nil_of_length_pos (by simp only [List.length_take]; omega)),
        ih (l.drop (l.length / 2)).length (by simp only [List.length_drop]; omega) _ rfl
          (List.ne_nil_of_length_pos (by simp only [List.length_drop]; omega)),
        List.take_append_drop]
    · obtain ⟨x, rfl⟩ : ∃ x, l = [x] := by
        obtain _ | ⟨x, _ | ⟨y, l⟩⟩ := l
        · exact absurd rfl hne
        · exact ⟨x, rfl⟩
        · simp at h2
      rw [bal_singleton]
      rfl

theorem leafCount_bal (d : ι) {l : List ι} (hne : l ≠ []) : leafCount (bal d l) = l.length := by
  rw [← length_leavesL, leavesL_bal d _ l rfl hne]

/-- The tips of `σ` that lie in `π`, in the order of `σ`. -/
def sel (σ π : List ι) : List ι := σ.filter fun i => decide (i ∈ π)

theorem interleave_sel (σ π₁ π₂ : List ι) (hd : ∀ i ∈ π₁, i ∉ π₂) :
    Interleave (sel σ π₁) (sel σ π₂) (sel σ (π₁ ++ π₂)) := by
  induction σ with
  | nil => exact .nil
  | cons x σ ih =>
    by_cases h₁ : x ∈ π₁
    · have h₂ : x ∉ π₂ := hd x h₁
      have : sel (x :: σ) (π₁ ++ π₂) = x :: sel σ (π₁ ++ π₂) := by
        simp [sel, h₁]
      rw [this, show sel (x :: σ) π₁ = x :: sel σ π₁ by simp [sel, h₁],
        show sel (x :: σ) π₂ = sel σ π₂ by simp [sel, h₂]]
      exact .left x ih
    · by_cases h₂ : x ∈ π₂
      · rw [show sel (x :: σ) (π₁ ++ π₂) = x :: sel σ (π₁ ++ π₂) by
            simp [sel, h₂],
          show sel (x :: σ) π₁ = sel σ π₁ by simp [sel, h₁],
          show sel (x :: σ) π₂ = x :: sel σ π₂ by simp [sel, h₂]]
        exact .right x ih
      · rw [show sel (x :: σ) (π₁ ++ π₂) = sel σ (π₁ ++ π₂) by
            simp [sel, h₁, h₂],
          show sel (x :: σ) π₁ = sel σ π₁ by simp [sel, h₁],
          show sel (x :: σ) π₂ = sel σ π₂ by simp [sel, h₂]]
        exact ih

theorem sel_perm {σ π : List ι} (hσ : σ.Nodup) (hπ : π.Nodup) (hsub : ∀ i ∈ π, i ∈ σ) :
    (sel σ π).Perm π :=
  (List.perm_ext_iff_of_nodup (hσ.filter _) hπ).2 fun i => by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub i h, h⟩⟩

/-- The cost bound of merge sort. -/
theorem msort_bound {n : ℕ} (hn : 2 ≤ n) :
    n / 2 * Nat.clog 2 (n / 2) + (n - n / 2) * Nat.clog 2 (n - n / 2) + (n - 1)
      ≤ n * Nat.clog 2 n := by
  have hc : Nat.clog 2 n = Nat.clog 2 ((n + 2 - 1) / 2) + 1 := Nat.clog_of_two_le (by norm_num) hn
  have e : (n + 2 - 1) / 2 = n - n / 2 := by omega
  rw [e] at hc
  have h₁ : Nat.clog 2 (n / 2) ≤ Nat.clog 2 (n - n / 2) := Nat.clog_mono_right 2 (by omega)
  set c := Nat.clog 2 (n - n / 2)
  rw [hc]
  calc n / 2 * Nat.clog 2 (n / 2) + (n - n / 2) * c + (n - 1)
      ≤ n / 2 * c + (n - n / 2) * c + n := by
        have := Nat.mul_le_mul_left (n / 2) h₁
        omega
    _ = n * (c + 1) := by
        rw [← Nat.add_mul]
        rw [show n / 2 + (n - n / 2) = n by omega]
        ring

/-- **Merge sort on the balanced shape**: the balanced shape with the leaves `π` reaches the
caterpillar of the tips of `π` in the order of `σ` in at most `n ⌈log₂ n⌉` rotations. -/
theorem sWithin_sort (σ : List ι) (hσ : σ.Nodup) (d : ι) :
    ∀ (n : ℕ) (π : List ι), π.length = n → π ≠ [] → π.Nodup → (∀ i ∈ π, i ∈ σ) →
      ∃ z m, sel σ π = z :: m ∧ SWithin RotStep (n * Nat.clog 2 n) (bal d π) (cat z m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro π hl hne hπ hsub
    have hlen : (sel σ π).length = π.length := (sel_perm hσ hπ hsub).length_eq
    by_cases h2 : 2 ≤ π.length
    · set h := π.length / 2
      set π₁ := π.take h
      set π₂ := π.drop h
      have hl₁ : π₁.length = h := by simp only [π₁, List.length_take]; omega
      have hl₂ : π₂.length = n - h := by simp only [π₂, List.length_drop]; omega
      have hne₁ : π₁ ≠ [] := by intro e; rw [e] at hl₁; simp at hl₁; omega
      have hne₂ : π₂ ≠ [] := by intro e; rw [e] at hl₂; simp at hl₂; omega
      have happ : π₁ ++ π₂ = π := List.take_append_drop _ _
      have hnd : (π₁ ++ π₂).Nodup := happ ▸ hπ
      have hd : ∀ i ∈ π₁, i ∉ π₂ := fun i h₁ h₂ =>
        (List.nodup_append.1 hnd).2.2 i h₁ i h₂ rfl
      obtain ⟨z₁, m₁, e₁, t₁⟩ := ih h (by omega) π₁ hl₁ hne₁ (List.nodup_append.1 hnd).1
        (fun i hi => hsub i (happ ▸ List.mem_append_left _ hi))
      obtain ⟨z₂, m₂, e₂, t₂⟩ := ih (n - h) (by omega) π₂ hl₂ hne₂ (List.nodup_append.1 hnd).2.1
        (fun i hi => hsub i (happ ▸ List.mem_append_right _ hi))
      have hm₁ : m₁.length + 1 = h := by
        rw [← hl₁, ← (sel_perm hσ (List.nodup_append.1 hnd).1
          (fun i hi => hsub i (happ ▸ List.mem_append_left _ hi))).length_eq, e₁]; rfl
      have hm₂ : m₂.length + 1 = n - h := by
        rw [← hl₂, ← (sel_perm hσ (List.nodup_append.1 hnd).2.1
          (fun i hi => hsub i (happ ▸ List.mem_append_right _ hi))).length_eq, e₂]; rfl
      have hI := interleave_sel σ π₁ π₂ hd
      rw [happ, e₁, e₂] at hI
      obtain ⟨z, m, e⟩ : ∃ z m, sel σ π = z :: m :=
        List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by rw [hlen]; omega))
      rw [e] at hI
      have t₃ := sWithin_merge _ z₁ m₁ z₂ m₂ z m le_rfl hI
      refine ⟨z, m, e, ?_⟩
      rw [bal_of_two_le d h2]
      refine ((t₁.node_left _).trans ((t₂.node_right _).trans t₃)).mono ?_
      have hb := msort_bound (show 2 ≤ n by omega)
      have hh : n / 2 = h := by simp only [h, hl]
      rw [hh] at hb
      omega
    · obtain ⟨x, rfl⟩ : ∃ x, π = [x] := by
        obtain _ | ⟨x, _ | ⟨y, l⟩⟩ := π
        · exact absurd rfl hne
        · exact ⟨x, rfl⟩
        · simp at h2
      obtain ⟨z, m, e⟩ : ∃ z m, sel σ [x] = z :: m :=
        List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by rw [hlen]; simp))
      have hm : m = [] := by
        rw [e] at hlen; simpa using hlen
      subst hm
      have hz : z = x := by
        have : z ∈ sel σ [x] := by rw [e]; exact List.mem_singleton_self z
        simp [sel] at this
        exact this.2
      subst hz
      refine ⟨z, [], e, ?_⟩
      rw [bal_singleton]
      exact .refl _ _

/-! ### Assembling -/

/-- **Any two well-formed shapes with the same `n` tips are joined by at most `n ⌈log₂ n⌉ + 3n`
rotations**, with swaps of children free. -/
theorem sWithin_rot_log {s s' : Shape ι} (hs : WellFormed s) (hs' : WellFormed s')
    (h : tips s = tips s') :
    SWithin RotStep (leafCount s * Nat.clog 2 (leafCount s) + 3 * leafCount s) s s' := by
  obtain ⟨a, rest, hπ⟩ := exists_leavesL s
  obtain ⟨a', rest', hσ⟩ := exists_leavesL s'
  set n := leafCount s
  have hn' : leafCount s' = n := by
    rw [← card_tips hs', ← h, card_tips hs]
  have hπn : (a :: rest).length = n := by rw [← hπ, length_leavesL]
  have hndπ : (a :: rest).Nodup := hπ ▸ nodup_leavesL hs
  have hndσ : (a' :: rest').Nodup := hσ ▸ nodup_leavesL hs'
  have hmem : ∀ i, i ∈ a :: rest ↔ i ∈ a' :: rest' := fun i => by
    rw [← hπ, ← hσ, mem_leavesL, mem_leavesL, h]
  -- `s` to the caterpillar of its leaves
  have t₁ := sWithin_toCat s a rest hπ
  -- that caterpillar to the balanced shape with the same leaves
  have t₂ := (sWithin_toCat (bal a (a :: rest)) a rest
    (leavesL_bal a _ _ rfl (List.cons_ne_nil _ _))).symm_rot
  rw [leafCount_bal a (List.cons_ne_nil _ _), hπn] at t₂
  -- merge sort into the order of the leaves of `s'`
  obtain ⟨z, m, e, t₃⟩ := sWithin_sort (a' :: rest') hndσ a n (a :: rest) hπn
    (List.cons_ne_nil _ _) hndπ (fun i hi => (hmem i).1 hi)
  have hsel : sel (a' :: rest') (a :: rest) = a' :: rest' := by
    unfold sel
    exact List.filter_eq_self.2 fun i hi => by simpa using (hmem i).2 hi
  rw [hsel, List.cons.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  -- `t₃` now ends at the caterpillar of the leaves of `s'`
  -- the caterpillar to `s'`
  have t₄ := (sWithin_toCat s' _ _ hσ).symm_rot
  rw [hn'] at t₄
  exact (t₁.trans (t₂.trans (t₃.trans t₄))).mono (by omega)

end Shape

/-! ### Topologies -/

open TreeTopology

/-- **Two rooted topologies on the same `n` tips are joined by at most `n ⌈log₂ n⌉ + 3n` nearest
neighbour interchanges.** -/
@[cites li1996
  "two rooted topologies on `n` tips are at NNI distance at most `n ⌈log₂ n⌉ + 3n`"
  "their `n log₂ n + O(n)` is for unrooted trees; here rooted, by a balanced tree and merge sort \
  of caterpillars; only the upper bound"]
theorem nni_diameter_log {T T' : TreeTopology ι} (h : T.tips = T'.tips) :
    Within NNI (T.tips.card * Nat.clog 2 T.tips.card + 3 * T.tips.card) T T' := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  obtain ⟨s', hs', rfl⟩ := exists_shape T'
  rw [tips_ofShape, tips_ofShape] at h
  rw [tips_ofShape, Shape.card_tips hs]
  exact (Shape.sWithin_rot_log hs hs' h).toTopology
    (fun hs h => ⟨(Shape.wellFormed_iff_of_rot h).1 hs, _, hs, _, _, rfl, rfl, h⟩) hs hs'

/-- `⌈log₂ n⌉ ≤ log₂ n + 1` for `n ≥ 1`. -/
theorem clog_two_le_logb_add_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simp
  · have hlt := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
    have hpos := Nat.clog_pos (by norm_num : 1 < 2) (show 1 < n by omega)
    have hlt' : ((2 : ℝ) ^ (Nat.clog 2 n - 1 : ℕ)) < n := by exact_mod_cast hlt
    have hlog : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 n := by
      have := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlt'
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    have : (Nat.clog 2 n : ℝ) = ((Nat.clog 2 n - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; ring
    linarith

/-- **The same with the real logarithm**: at most `n log₂ n + 4n` nearest neighbour
interchanges. -/
theorem nni_diameter_logb {T T' : TreeTopology ι} (h : T.tips = T'.tips) :
    ∃ k : ℕ, (k : ℝ) ≤ T.tips.card * Real.logb 2 T.tips.card + 4 * T.tips.card ∧
      Within NNI k T T' := by
  refine ⟨_, ?_, nni_diameter_log h⟩
  set n := T.tips.card
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; simp
  · have := clog_two_le_logb_add_one (show 1 ≤ n by omega)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    nlinarith

end PhyloLean
