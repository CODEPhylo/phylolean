import PhyloLean.Coalescent.LineageCount
import PhyloLean.Coalescent.PopulationRecursion

/-!
# The coalescent density as a sum over the intervals between events

The density of a coalescence (`stepDens`, `popStepDens`) has the exponent
`∑_q (I σ - I (start q))⁺` over the pairs `q` of blocks present, `I` the intensity (`I t = t / θ`
for a constant size). The textbook form of the density of a tree with dated tips is over the
intervals between consecutive events instead: with `τ_0 < τ_1 < … < τ_m` the points `0`, the
sampling ages and the coalescence heights, without repeats, and `k_i` the number of lineages in
`(τ_i, τ_{i+1})`,

  `∑ over the coalescences of the exponents = ∑_{i=0}^{m-1} C(k_i, 2) (I τ_{i+1} - I τ_i)`.

There are `n` sampling ages and `n - 1` coalescences, so `m ≤ 2n - 1`: the sum is over all the
intervals, those that end at a sampling age included, while the product of the rates `1/N` has one
factor for each of the `n - 1` coalescences. With every tip at the present, `m = n - 1`.

This file proves the identity along any history on which the density is not zero, for any monotone
`I`, and reads the two densities through it.

| Object | Meaning |
|---|---|
| `eventPoints s x` | the set of `0`, the sampling ages `s` and the heights `x` |
| `eventTime s x i` | `τ_i`, the `i`-th smallest of them (`0` past the last) |
| `eventCount s x` | `m`, their number less one: the number of intervals |
| `lineagesAfter s x u` | the tips sampled by `u` less the coalescences by `u` |
| `intervalLineages s x i` | `k_i = lineagesAfter s x τ_i`, the number of lineages in `(τ_i, τ_{i+1})` |
| `histOK` | along the history, each pair merges after its start: where the density is not zero |
| `histExp I` | the sum over the coalescences of `∑_q (I σ - I (start q))⁺` |

| Theorem | Statement |
|---|---|
| `max_sub_eq_sum_steps` | for sorted points, `(I τ_q - I τ_p)⁺` is the sum of the steps of `I` between them |
| `histCount_eq` | at each height, the pairs of lineages present at the coalescence that covers it are `C(k, 2)` |
| `histExp_eq_sum_intervals` | **`histExp I = ∑_{i<m} C(k_i, 2) (I τ_{i+1} - I τ_i)`** |
| `histDens_eq_histExp`, `histExp_eq_sum_intervals` | **`histDens θ = θ^{-(n-1)} exp(-(1/θ) ∑_{i<m} C(k_i, 2) (τ_{i+1} - τ_i))`** where it is not zero |
| `histDensOf_popStepDens_eq_histExp`, `histExp_eq_sum_intervals` | **`∏_j N(x_j)⁻¹ · exp(-∑_{i<m} C(k_i, 2) (I τ_{i+1} - I τ_i))`** for a size |
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The events and the intervals between them -/

/-- The points `0`, the sampling ages `s` and the heights `x`. -/
noncomputable def eventPoints {k : ℕ} (s : ι → ℝ) (x : Fin k → ℝ) : Finset ℝ :=
  insert 0 (Finset.univ.image s ∪ Finset.univ.image x)

/-- `τ_i`: the `i`-th smallest of `0`, the sampling ages and the heights, without repeats, counted
from `τ_0`; `0` past the last. -/
noncomputable def eventTime {k : ℕ} (s : ι → ℝ) (x : Fin k → ℝ) (i : ℕ) : ℝ :=
  ((eventPoints s x).sort (· ≤ ·)).getD i 0

/-- `m`: the number of intervals between consecutive events. -/
noncomputable def eventCount {k : ℕ} (s : ι → ℝ) (x : Fin k → ℝ) : ℕ :=
  (eventPoints s x).card - 1

/-- The number of lineages just after the height `u`: the tips sampled by `u`, less the
coalescences by `u`. -/
noncomputable def lineagesAfter {k : ℕ} (s : ι → ℝ) (x : Fin k → ℝ) (u : ℝ) : ℕ :=
  (Finset.univ.filter fun a => s a ≤ u).card - (Finset.univ.filter fun j => x j ≤ u).card

/-- `k_i`: the number of lineages in the interval `(τ_i, τ_{i+1})`. -/
noncomputable def intervalLineages {k : ℕ} (s : ι → ℝ) (x : Fin k → ℝ) (i : ℕ) : ℕ :=
  lineagesAfter s x (eventTime s x i)

section Events

variable {k : ℕ} (s : ι → ℝ) (x : Fin k → ℝ)

theorem length_sort_eventPoints :
    ((eventPoints s x).sort (· ≤ ·)).length = eventCount s x + 1 := by
  rw [Finset.length_sort, eventCount]
  have : 0 < (eventPoints s x).card := Finset.card_pos.2 ⟨0, Finset.mem_insert_self _ _⟩
  omega

theorem eventTime_eq_getElem {i : ℕ} (hi : i ≤ eventCount s x) :
    eventTime s x i = ((eventPoints s x).sort (· ≤ ·))[i]'(by
      rw [length_sort_eventPoints]; omega) := by
  unfold eventTime
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_sort_eventPoints]; omega)]
  rfl

/-- The event times increase. -/
theorem eventTime_lt {i j : ℕ} (hij : i < j) (hj : j ≤ eventCount s x) :
    eventTime s x i < eventTime s x j := by
  rw [eventTime_eq_getElem s x (by omega), eventTime_eq_getElem s x hj]
  have hs : ((eventPoints s x).sort (· ≤ ·)).Pairwise (· < ·) :=
    ((Finset.pairwise_sort (eventPoints s x) (· ≤ ·)).and
      (Finset.sort_nodup (eventPoints s x) (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  exact List.pairwise_iff_getElem.1 hs i j _ _ hij

/-- Every event is an event time. -/
theorem exists_eventTime {v : ℝ} (hv : v ∈ eventPoints s x) :
    ∃ p, p ≤ eventCount s x ∧ eventTime s x p = v := by
  have hm : v ∈ (eventPoints s x).sort (· ≤ ·) := (Finset.mem_sort _).2 hv
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hm
  have hp' : p ≤ eventCount s x := by rw [length_sort_eventPoints] at hp; omega
  exact ⟨p, hp', eventTime_eq_getElem s x hp'⟩

theorem zero_mem_eventPoints : (0 : ℝ) ∈ eventPoints s x := Finset.mem_insert_self _ _

theorem age_mem_eventPoints (a : ι) : s a ∈ eventPoints s x :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))

theorem height_mem_eventPoints (j : Fin k) : x j ∈ eventPoints s x :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

end Events

/-! ### A telescoping sum over sorted points -/

theorem sum_Ico_steps (F : ℕ → ℝ) {p q : ℕ} (hpq : p ≤ q) :
    ∑ i ∈ Finset.Ico p q, (F (i + 1) - F i) = F q - F p := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hq ih => rw [Finset.sum_Ico_succ_top hq, ih]; ring

/-- **For increasing points, `(I τ_q - I τ_p)⁺` is the sum of the steps of `I` over the intervals
from `τ_p` up to `τ_q`.** -/
theorem max_sub_eq_sum_steps {τ : ℕ → ℝ} {m : ℕ} (hτ : ∀ i j, i < j → j ≤ m → τ i < τ j)
    {I : ℝ → ℝ} (hI : Monotone I) {p q : ℕ} (hp : p ≤ m) (hq : q ≤ m) :
    max (I (τ q) - I (τ p)) 0
      = ∑ i ∈ Finset.range m, if τ p ≤ τ i ∧ τ i < τ q then I (τ (i + 1)) - I (τ i) else 0 := by
  have hle : ∀ i, i < m → (τ p ≤ τ i ↔ p ≤ i) := fun i hi => by
    constructor
    · intro h
      by_contra hc
      exact absurd (hτ i p (by omega) hp) (not_lt.2 h)
    · intro h
      rcases Nat.eq_or_lt_of_le h with rfl | h'
      · exact le_rfl
      · exact (hτ p i h' (by omega)).le
  have hlt : ∀ i, i < m → (τ i < τ q ↔ i < q) := fun i hi => by
    constructor
    · intro h
      by_contra hc
      rcases Nat.eq_or_lt_of_le (not_lt.1 hc) with rfl | h'
      · exact lt_irrefl _ h
      · exact absurd (hτ q i h' (by omega)) (not_lt.2 h.le)
    · intro h
      exact hτ i q h hq
  have e : ∑ i ∈ Finset.range m, (if τ p ≤ τ i ∧ τ i < τ q then I (τ (i + 1)) - I (τ i) else 0)
      = ∑ i ∈ Finset.Ico p q, (I (τ (i + 1)) - I (τ i)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi, h1, h2⟩
      exact ⟨(hle i hi).1 h1, (hlt i hi).1 h2⟩
    · rintro ⟨h1, h2⟩
      have hi : i < m := by omega
      exact ⟨hi, (hle i hi).2 h1, (hlt i hi).2 h2⟩
  rw [e]
  by_cases hpq : p ≤ q
  · rw [sum_Ico_steps (fun i => I (τ i)) hpq]
    refine max_eq_left (sub_nonneg.2 (hI ?_))
    rcases Nat.eq_or_lt_of_le hpq with rfl | h'
    · exact le_rfl
    · exact (hτ p q h' hq).le
  · have hqp : q < p := not_le.1 hpq
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact max_eq_right (sub_nonpos.2 (hI (hτ q p hqp hp).le))

/-! ### Along a history -/

/-- Along the history `L` with the heights `x`, each pair merges after its start: where the density
along the history is not zero. -/
def histOK : (k : ℕ) → Finset (Finset ι) → Gen ι → ℝ →
    List (Sym2 (Finset ι)) → (Fin k → ℝ) → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, _, _, [], _ => False
  | k + 1, 𝒜, T, t₀, p :: L, x =>
    pairStart T t₀ p < x 0 ∧
      histOK k (mergePair 𝒜 p) (mergeState 𝒜 T (x 0) p).2.1 (x 0) L fun i => x i.succ

/-- The sum over the coalescences of the history of the exponents `∑_q (I σ - I (start q))⁺`, each
from the state reached. -/
noncomputable def histExp (I : ℝ → ℝ) : (k : ℕ) → Finset (Finset ι) → Gen ι → ℝ →
    List (Sym2 (Finset ι)) → (Fin k → ℝ) → ℝ
  | 0, _, _, _, _, _ => 0
  | _ + 1, _, _, _, [], _ => 0
  | k + 1, 𝒜, T, t₀, p :: L, x =>
    (∑ q ∈ pairsOf 𝒜, max (I (x 0) - I (pairStart T t₀ q)) 0) +
      histExp I k (mergePair 𝒜 p) (mergeState 𝒜 T (x 0) p).2.1 (x 0) L fun i => x i.succ

/-- At the height `u`: the number of pairs of lineages present at `u` in the state from which the
coalescence above `u` is made, summed over the coalescences above `u`. -/
noncomputable def histCount (u : ℝ) : (k : ℕ) → Finset (Finset ι) → Gen ι → ℝ →
    List (Sym2 (Finset ι)) → (Fin k → ℝ) → ℕ
  | 0, _, _, _, _, _ => 0
  | _ + 1, _, _, _, [], _ => 0
  | k + 1, 𝒜, T, t₀, p :: L, x =>
    (if u < x 0 then (lineages 𝒜 T t₀ u).choose 2 else 0) +
      histCount u k (mergePair 𝒜 p) (mergeState 𝒜 T (x 0) p).2.1 (x 0) L fun i => x i.succ

/-- Where the density along a history is not zero, each pair merges after its start. -/
theorem histOK_of_histDensOf_ne_zero
    {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hD : ∀ 𝒜 T t₀ p σ, D 𝒜 T t₀ p σ ≠ 0 → pairStart T t₀ p < σ) :
    ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (L : List (Sym2 (Finset ι)))
      (x : Fin k → ℝ), histDensOf D k 𝒜 T t₀ L x ≠ 0 → histOK k 𝒜 T t₀ L x
  | 0, _, _, _, _, _ => fun _ => trivial
  | _ + 1, _, _, _, [], _ => fun h => h rfl
  | k + 1, 𝒜, T, t₀, p :: L, x => fun h => by
    simp only [histDensOf] at h
    rw [mul_ne_zero_iff] at h
    exact ⟨hD _ _ _ _ _ h.1, histOK_of_histDensOf_ne_zero hD k _ _ _ L _ h.2⟩

/-- Along a history on which each pair merges after its start, the heights are after the time of
the state. -/
theorem histOK_lt : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (L : List (Sym2 (Finset ι))) (x : Fin k → ℝ), histOK k 𝒜 T t₀ L x → ∀ j, t₀ < x j
  | 0, _, _, _, _, _ => fun _ j => j.elim0
  | _ + 1, _, _, _, [], _ => fun h => h.elim
  | k + 1, 𝒜, T, t₀, p :: L, x => fun h j => by
    have h0 : t₀ < x 0 := (le_pairStart T t₀ p).trans_lt h.1
    refine Fin.cases h0 (fun i => ?_) j
    exact h0.trans (histOK_lt k _ _ _ L _ h.2 i)

/-- Before the time of the state no lineage is present. -/
theorem lineages_of_lt (𝒜 : Finset (Finset ι)) (T : Gen ι) {t₀ u : ℝ} (hu : u < t₀) :
    lineages 𝒜 T t₀ u = 0 := by
  unfold lineages
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro Z _ h
  exact absurd ((le_birth T Z t₀).trans h) (not_le.2 hu)

theorem histCount_of_lt {u : ℝ} : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (L : List (Sym2 (Finset ι))) (x : Fin k → ℝ), histOK k 𝒜 T t₀ L x → u < t₀ →
    histCount u k 𝒜 T t₀ L x = 0
  | 0, _, _, _, _, _ => fun _ _ => rfl
  | _ + 1, _, _, _, [], _ => fun _ _ => rfl
  | k + 1, 𝒜, T, t₀, p :: L, x => fun h hu => by
    have h0 : t₀ < x 0 := (le_pairStart T t₀ p).trans_lt h.1
    simp only [histCount]
    rw [lineages_of_lt 𝒜 T hu, histCount_of_lt k _ _ _ L _ h.2 (hu.trans h0)]
    simp

/-! ### The entries of the matrix are events -/

theorem fold_max_mem {α : Type*} {P : ℝ → Prop} (hmax : ∀ a b, P a → P b → P (max a b))
    (f : α → ℝ) (t : ℝ) (ht : P t) (S : Finset α) (hf : ∀ a ∈ S, P (f a)) :
    P (S.fold max t f) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ht
  | insert a S ha ih =>
    rw [Finset.fold_insert ha]
    exact hmax _ _ (hf a (Finset.mem_insert_self _ _))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem pairStart_mem {P : ℝ → Prop} (hmax : ∀ a b, P a → P b → P (max a b)) {T : Gen ι} {t₀ : ℝ}
    (hT : ∀ i j, P (T i j)) (ht : P t₀) (q : Sym2 (Finset ι)) : P (pairStart T t₀ q) := by
  induction q using Sym2.ind with
  | _ X Y =>
    rw [pairStart_mk]
    exact hmax _ _ (fold_max_mem hmax _ _ ht _ fun _ _ => hT _ _)
      (fold_max_mem hmax _ _ ht _ fun _ _ => hT _ _)

theorem mergeState_gen_mem {P : ℝ → Prop} {T : Gen ι} {σ : ℝ} (hT : ∀ i j, P (T i j)) (hσ : P σ)
    (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)) (i j : ι) :
    P ((mergeState 𝒜 T σ p).2.1 i j) := by
  induction p using Sym2.ind with
  | _ X Y =>
    rw [mergeState_mk]
    show P (mergeGen T σ X Y i j)
    unfold mergeGen
    split_ifs
    exacts [hσ, hT i j]

/-! ### The exponent as a sum over intervals, with the pairs counted -/

/-- **The exponent of the history is the sum, over the intervals between the points `τ`, of the
step of `I` times the number of pairs of lineages present**, when the entries of the matrix, the
time of the state and the heights are among the increasing points `τ_0, …, τ_m`. -/
theorem histExp_eq_sum_histCount {τ : ℕ → ℝ} {m : ℕ} (hτ : ∀ i j, i < j → j ≤ m → τ i < τ j)
    {I : ℝ → ℝ} (hI : Monotone I) :
    ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (L : List (Sym2 (Finset ι)))
      (x : Fin k → ℝ), (∀ i j, ∃ p, p ≤ m ∧ τ p = T i j) → (∃ p, p ≤ m ∧ τ p = t₀) →
      (∀ j, ∃ p, p ≤ m ∧ τ p = x j) →
      histExp I k 𝒜 T t₀ L x
        = ∑ i ∈ Finset.range m, (I (τ (i + 1)) - I (τ i)) * (histCount (τ i) k 𝒜 T t₀ L x : ℝ)
  | 0, _, _, _, _, _ => fun _ _ _ => by simp [histExp, histCount]
  | _ + 1, _, _, _, [], _ => fun _ _ _ => by simp [histExp, histCount]
  | k + 1, 𝒜, T, t₀, p :: L, x => fun hT ht hx => by
    have hP : ∀ a b : ℝ, (∃ p, p ≤ m ∧ τ p = a) → (∃ p, p ≤ m ∧ τ p = b) →
        ∃ p, p ≤ m ∧ τ p = max a b := fun a b ha hb => by
      rcases le_total a b with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    have ih := histExp_eq_sum_histCount hτ hI k (mergePair 𝒜 p) (mergeState 𝒜 T (x 0) p).2.1 (x 0)
      L (fun i => x i.succ) (fun i j => mergeState_gen_mem (P := fun v => ∃ p, p ≤ m ∧ τ p = v)
        hT (hx 0) 𝒜 p i j) (hx 0) fun j => hx j.succ
    simp only [histExp, histCount]
    rw [ih]
    have hstep : ∑ q ∈ pairsOf 𝒜, max (I (x 0) - I (pairStart T t₀ q)) 0
        = ∑ i ∈ Finset.range m, (I (τ (i + 1)) - I (τ i)) *
            ((if τ i < x 0 then (lineages 𝒜 T t₀ (τ i)).choose 2 else 0 : ℕ) : ℝ) := by
      obtain ⟨q0, hq0, hxq⟩ := hx 0
      have h1 : ∀ q ∈ pairsOf 𝒜, max (I (x 0) - I (pairStart T t₀ q)) 0
          = ∑ i ∈ Finset.range m, if pairStart T t₀ q ≤ τ i ∧ τ i < x 0 then
              I (τ (i + 1)) - I (τ i) else 0 := by
        intro q _
        obtain ⟨pq, hpq, hpe⟩ := pairStart_mem (P := fun v => ∃ p, p ≤ m ∧ τ p = v) hP hT ht q
        rw [← hpe, ← hxq]
        exact max_sub_eq_sum_steps hτ hI hpq hq0
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : τ i < x 0
      · rw [if_pos hi, choose_lineages_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : pairStart T t₀ q ≤ τ i
        · rw [if_pos ⟨hq, hi⟩, Set.indicator_of_mem (Set.mem_Ici.2 hq), mul_one]
        · rw [if_neg (fun h => hq h.1), Set.indicator_of_notMem (fun h => hq (Set.mem_Ici.1 h)),
            mul_zero]
      · rw [if_neg hi, Nat.cast_zero, mul_zero]
        exact Finset.sum_eq_zero fun q _ => if_neg fun h => hi h.2
    rw [hstep, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring

/-! ### The pairs counted are the pairs of the lineages present -/

section Merge

variable {𝒜 : Finset (Finset ι)} {T : Gen ι} {X Y : Finset ι} {t₀ σ : ℝ}

/-- The lineage made by a merge at `σ` after the births of its two parts is born at `σ`. -/
theorem birth_mergeGen_union_of_lt (hbX : birth T X t₀ < σ) (hbY : birth T Y t₀ < σ) :
    birth (mergeGen T σ X Y) (X ∪ Y) σ = σ := by
  refine le_antisymm ?_ (le_birth _ _ _)
  rw [birth_le_iff]
  refine ⟨le_rfl, fun i hi j hj => ?_⟩
  unfold mergeGen
  split_ifs with h
  · exact le_rfl
  · rcases Finset.mem_union.1 hi with hiX | hiY
    · rcases Finset.mem_union.1 hj with hjX | hjY
      · exact (le_birth_of_mem T t₀ hiX hjX).trans hbX.le
      · exact absurd (Or.inl ⟨hiX, hjY⟩) h
    · rcases Finset.mem_union.1 hj with hjX | hjY
      · exact absurd (Or.inr ⟨hiY, hjX⟩) h
      · exact (le_birth_of_mem T t₀ hiY hjY).trans hbY.le

/-- **A merge takes one from the number of lineages present at any later height.** -/
theorem lineages_mergeBlocks (hV : Valid 𝒜) (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (hXY : X ≠ Y)
    (hbX : birth T X t₀ < σ) (hbY : birth T Y t₀ < σ) {u : ℝ} (hu : σ ≤ u) :
    lineages (mergeBlocks 𝒜 X Y) (mergeGen T σ X Y) σ u + 1 = lineages 𝒜 T t₀ u := by
  have hσ : t₀ < σ := (le_birth T X t₀).trans_lt hbX
  have e : (mergeBlocks 𝒜 X Y).filter (fun W => birth (mergeGen T σ X Y) W σ ≤ u)
      = mergeBlocks (𝒜.filter fun W => birth T W t₀ ≤ u) X Y := by
    ext Z
    simp only [Finset.mem_filter, mem_mergeBlocks]
    constructor
    · rintro ⟨rfl | ⟨hZ, hZX, hZY⟩, h⟩
      · exact Or.inl rfl
      · rw [birth_mergeGen_of_mem hV hX hY hXY hσ hZ, max_le_iff] at h
        exact Or.inr ⟨⟨hZ, h.1⟩, hZX, hZY⟩
    · rintro (rfl | ⟨⟨hZ, h⟩, hZX, hZY⟩)
      · exact ⟨Or.inl rfl, (birth_mergeGen_union_of_lt hbX hbY).le.trans hu⟩
      · refine ⟨Or.inr ⟨hZ, hZX, hZY⟩, ?_⟩
        rw [birth_mergeGen_of_mem hV hX hY hXY hσ hZ]
        exact max_le h hu
  unfold lineages
  rw [e]
  exact card_mergeBlocks_of_notMem (Finset.mem_filter.2 ⟨hX, hbX.le.trans hu⟩)
    (Finset.mem_filter.2 ⟨hY, hbY.le.trans hu⟩) hXY
    (fun h => union_notMem_blocks hV hX hY hXY (Finset.mem_of_mem_filter _ h))

end Merge

/-- **At each height from the time of the state on, the pairs counted along the history are the
pairs of the lineages present, less the coalescences so far.** -/
theorem histCount_eq : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (L : List (Sym2 (Finset ι))) (x : Fin k → ℝ), Valid 𝒜 → 𝒜.card = k + 1 → IsHistory 𝒜 L →
    histOK k 𝒜 T t₀ L x → ∀ u, t₀ ≤ u →
    histCount u k 𝒜 T t₀ L x
      = (lineages 𝒜 T t₀ u - (Finset.univ.filter fun j => x j ≤ u).card).choose 2
  | 0, 𝒜, T, t₀, _, _ => fun _ hc _ _ u _ => by
    have h1 : lineages 𝒜 T t₀ u ≤ 1 := by
      unfold lineages
      exact (Finset.card_filter_le _ _).trans hc.le
    simp only [histCount]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | _ + 1, _, _, _, [], _ => fun _ _ _ h => h.elim
  | k + 1, 𝒜, T, t₀, p :: L, x => fun hV hc hL hOK u hu => by
    obtain ⟨hp, hL'⟩ := hL
    obtain ⟨hσ, hOK'⟩ := hOK
    induction p using Sym2.ind with
    | _ X Y =>
      obtain ⟨hXY, hX, hY⟩ := isPair_mk_iff.1 hp
      rw [pairStart_mk, max_lt_iff] at hσ
      have hcard := card_mergeBlocks hV hX hY hXY
      have htail : ∀ i : Fin k, x 0 < x i.succ := histOK_lt k _ _ _ L _ hOK'
      simp only [histCount]
      by_cases hux : u < x 0
      · rw [if_pos hux, histCount_of_lt k _ _ _ L _ hOK' hux, add_zero]
        have h0 : (Finset.univ.filter fun j => x j ≤ u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _ hj
          refine Fin.cases (fun h => absurd h (not_le.2 hux)) (fun i h => ?_) j hj
          exact absurd (h.trans_lt hux) (not_lt.2 (htail i).le)
        rw [h0, Finset.card_empty, Nat.sub_zero]
      · have hxu : x 0 ≤ u := not_lt.1 hux
        rw [if_neg hux, zero_add]
        have ih := histCount_eq k (mergePair 𝒜 s(X, Y)) (mergeState 𝒜 T (x 0) s(X, Y)).2.1 (x 0)
          L (fun i => x i.succ) (hV.mergeBlocks hX hY hXY) (by rw [mergePair_mk]; omega) hL' hOK'
          u hxu
        rw [ih]
        have hlin := lineages_mergeBlocks (T := T) (t₀ := t₀) hV hX hY hXY hσ.1 hσ.2 hxu
        have hcnt : (Finset.univ.filter fun j : Fin (k + 1) => x j ≤ u).card
            = (Finset.univ.filter fun i : Fin k => x i.succ ≤ u).card + 1 := by
          rw [Fin.card_filter_univ_succ, if_pos hxu]
        rw [hcnt, mergePair_mk, mergeState_mk]
        show (lineages (mergeBlocks 𝒜 X Y) (mergeGen T (x 0) X Y) (x 0) u - _).choose 2 = _
        rw [← hlin]
        congr 1
        omega

/-! ### The exponent as a sum over the intervals between events -/

variable [Nonempty ι]

/-- **The exponent of the coalescent density is a sum over the intervals between events**: along a
history from the single tips at time `0` on which each pair merges after its start, with sampling
ages `s ≥ 0` and heights `x`, and for a monotone `I`,
`∑ over the coalescences ∑_q (I σ - I (start q))⁺ = ∑_{i<m} C(k_i, 2) (I τ_{i+1} - I τ_i)`. -/
theorem histExp_eq_sum_intervals {I : ℝ → ℝ} (hI : Monotone I) {s : ι → ℝ} (hs : ∀ a, 0 ≤ s a)
    {L : List (Sym2 (Finset ι))} (hL : IsHistory (singletons ι) L)
    {x : Fin (Fintype.card ι - 1) → ℝ}
    (hOK : histOK (Fintype.card ι - 1) (singletons ι) (startGen s) 0 L x) :
    histExp I (Fintype.card ι - 1) (singletons ι) (startGen s) 0 L x
      = ∑ i ∈ Finset.range (eventCount s x),
          ((intervalLineages s x i).choose 2 : ℝ) *
            (I (eventTime s x (i + 1)) - I (eventTime s x i)) := by
  have hc : (singletons ι).card = Fintype.card ι - 1 + 1 := by
    rw [card_singletons_eq]
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    omega
  rw [histExp_eq_sum_histCount (τ := eventTime s x) (m := eventCount s x)
    (fun i j hij hj => eventTime_lt s x hij hj) hI _ _ _ _ L x
    (fun i j => exists_eventTime s x (by
      unfold startGen
      split_ifs
      exacts [age_mem_eventPoints s x _, zero_mem_eventPoints s x]))
    (exists_eventTime s x (zero_mem_eventPoints s x))
    fun j => exists_eventTime s x (height_mem_eventPoints s x j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi0 : 0 ≤ eventTime s x i := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · obtain ⟨p, hp, hp0⟩ := exists_eventTime s x (zero_mem_eventPoints s x)
      rcases Nat.eq_zero_or_pos p with rfl | hp'
      · exact hp0.ge
      · have := eventTime_lt s x hp' hp
        rw [hp0] at this
        -- `τ_0 < 0` is impossible: `τ_0` is an event, and the events are nonnegative
        obtain ⟨q, hq, hqe⟩ : ∃ q, q ≤ eventCount s x ∧ eventTime s x q = eventTime s x 0 :=
          ⟨0, Nat.zero_le _, rfl⟩
        have hmem : eventTime s x 0 ∈ eventPoints s x := by
          rw [eventTime_eq_getElem s x (Nat.zero_le _)]
          exact (Finset.mem_sort _).1 (List.getElem_mem _)
        unfold eventPoints at hmem
        rcases Finset.mem_insert.1 hmem with h0 | h0
        · exact h0.ge
        · rcases Finset.mem_union.1 h0 with h1 | h1
          · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h1
            rw [← ha]; exact hs a
          · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h1
            rw [← hj]; exact (histOK_lt _ _ _ _ L x hOK j).le
    · obtain ⟨p, hp, hp0⟩ := exists_eventTime s x (zero_mem_eventPoints s x)
      have him : i ≤ eventCount s x := (Finset.mem_range.1 hi).le
      rcases Nat.lt_or_ge p i with h | h
      · have := eventTime_lt s x h him
        rw [hp0] at this; exact this.le
      · rcases Nat.eq_or_lt_of_le h with rfl | h'
        · exact hp0.ge
        · -- `τ_i < τ_p = 0` with `τ_i` an event: impossible as above
          have hmem : eventTime s x i ∈ eventPoints s x := by
            rw [eventTime_eq_getElem s x him]
            exact (Finset.mem_sort _).1 (List.getElem_mem _)
          unfold eventPoints at hmem
          rcases Finset.mem_insert.1 hmem with h0 | h0
          · exact h0.ge
          · rcases Finset.mem_union.1 h0 with h1 | h1
            · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h1
              rw [← ha]; exact hs a
            · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h1
              rw [← hj]; exact (histOK_lt _ _ _ _ L x hOK j).le
  rw [histCount_eq _ _ _ _ L x valid_singletons hc hL hOK _ hi0, mul_comm]
  congr 3
  unfold intervalLineages lineagesAfter lineages
  congr 1
  rw [singletons, Finset.filter_image, Finset.card_image_of_injective _ Finset.singleton_injective]
  congr 1
  refine Finset.filter_congr fun a _ => ?_
  rw [birth_startGen_singleton_eq, max_le_iff]
  exact ⟨fun h => h.2, fun h => ⟨hi0, h⟩⟩

/-! ### The two densities -/

/-- Along a history on which each pair merges after its start, the density for a constant size is
`θ^{-k} exp(-(histExp id) / θ)`. -/
theorem histDens_eq_histExp {θ : ℝ} (hθ : 0 < θ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t₀ : ℝ) (L : List (Sym2 (Finset ι))) (x : Fin k → ℝ), histOK k 𝒜 T t₀ L x →
    histDens θ k 𝒜 T t₀ L x
      = ENNReal.ofReal (1 / θ ^ k * Real.exp (-(1 / θ * histExp (fun u => u) k 𝒜 T t₀ L x)))
  | 0, _, _, _, _, _ => fun _ => by simp [histDens, histExp]
  | _ + 1, _, _, _, [], _ => fun h => h.elim
  | k + 1, 𝒜, T, t₀, p :: L, x => fun h => by
    simp only [histDens, histExp]
    rw [histDens_eq_histExp hθ k _ _ _ L _ h.2, stepDens, firstRingDens, if_pos h.1,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 1
    · rw [pow_succ]; field_simp
    · congr 1; ring

/-- Along a history on which each pair merges after its start, from a nonnegative time, the density
for the size `f` is `∏_j N(x_j)⁻¹ exp(-histExp I)`, `I` the intensity. -/
theorem histDensOf_popStepDens_eq_histExp (f : SizeFun) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι))
    (T : Gen ι) (t₀ : ℝ) (L : List (Sym2 (Finset ι))) (x : Fin k → ℝ), 0 ≤ t₀ →
    histOK k 𝒜 T t₀ L x →
    histDensOf (popStepDens f) k 𝒜 T t₀ L x
      = ENNReal.ofReal ((∏ j, (f.N (x j))⁻¹) * Real.exp (-histExp f.intensity k 𝒜 T t₀ L x))
  | 0, _, _, _, _, _ => fun _ _ => by simp [histDensOf, histExp]
  | _ + 1, _, _, _, [], _ => fun _ h => h.elim
  | k + 1, 𝒜, T, t₀, p :: L, x => fun ht h => by
    have h0 : t₀ < x 0 := (le_pairStart T t₀ p).trans_lt h.1
    have hx0 : 0 < x 0 := ht.trans_lt h0
    have hpos : ∀ j, 0 < x j := fun j => ht.trans_lt (histOK_lt _ _ _ _ _ _ h j)
    simp only [histDensOf, histExp]
    rw [histDensOf_popStepDens_eq_histExp f k _ _ _ L _ hx0.le h.2, popStepDens_eq, if_pos h.1,
      max_eq_left hx0.le,
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 (f.N_pos hx0.le).le) (Real.exp_pos _).le)]
    congr 1
    rw [Fin.prod_univ_succ, mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    ring

end PhyloLean
