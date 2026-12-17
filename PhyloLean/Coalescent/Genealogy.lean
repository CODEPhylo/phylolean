import PhyloLean.Probability.Clocks

/-!
# Genealogies, the coalescent step and the reattachment, as functions of clocks

Everything in this file is deterministic: the randomness (independent exponential clocks) is added
in `Model.lean`.

A genealogy on the tips `ι` is stored as the matrix of coalescence heights: `T i j` is the height of
the most recent common ancestor of `i` and `j`, and `T i i` is the sampling time of `i`.

| Object | Meaning |
|---|---|
| `birth T X t` | the height at which the lineage with tip set `X` is complete, and at least `t` |
| `firstAlarm` | the first of a list of clocks to ring, among those that are allowed to |
| `step` | one coalescence: every pair of lineages present has a clock, the first to ring merges |
| `run` | `k` coalescences |
| `attachAlarm` | where a detached subtree joins: every lineage of the rest has a clock |
| `graft` | the genealogy with the subtree `B` attached at height `h` to the lineage `C` |
| `reattach` | the heat-bath move for the subtree `B` |
| `IsCluster` | `B` is the tip set of a subtree |
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A genealogy: `T i j` is the coalescence height of tips `i ≠ j`, `T i i` the sampling time. -/
abbrev Gen (ι : Type*) := ι → ι → ℝ

/-- The height from which the lineage with tip set `X` exists, when looked at from time `t` on:
the largest of `t`, the sampling times in `X` and the coalescence heights within `X`. -/
def birth (T : Gen ι) (X : Finset ι) (t : ℝ) : ℝ :=
  (X ×ˢ X).fold max t fun p => T p.1 p.2

theorem le_birth (T : Gen ι) (X : Finset ι) (t : ℝ) : t ≤ birth T X t :=
  (Finset.le_fold_max t).2 (Or.inl le_rfl)

theorem le_birth_of_mem (T : Gen ι) {X : Finset ι} (t : ℝ) {i j : ι} (hi : i ∈ X) (hj : j ∈ X) :
    T i j ≤ birth T X t :=
  (Finset.le_fold_max _).2 (Or.inr ⟨(i, j), by simp [hi, hj], le_rfl⟩)

theorem birth_le_iff (T : Gen ι) (X : Finset ι) (t c : ℝ) :
    birth T X t ≤ c ↔ t ≤ c ∧ ∀ i ∈ X, ∀ j ∈ X, T i j ≤ c := by
  unfold birth
  rw [Finset.fold_max_le]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, fun i hi j hj => h' (i, j) (by simp [hi, hj])⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, fun p hp => ?_⟩
    rw [Finset.mem_product] at hp
    exact h' _ hp.1 _ hp.2

/-- Looking from a later time only raises the birth to that time. -/
theorem birth_max (T : Gen ι) (X : Finset ι) (t h : ℝ) :
    birth T X (max t h) = max (birth T X t) h := by
  apply le_antisymm
  · rw [birth_le_iff]
    refine ⟨max_le_max (le_birth T X t) le_rfl, fun i hi j hj => ?_⟩
    exact (le_birth_of_mem T t hi hj).trans (le_max_left _ _)
  · apply max_le
    · rw [birth_le_iff]
      exact ⟨(le_max_left _ _).trans (le_birth T X _), fun i hi j hj => le_birth_of_mem T _ hi hj⟩
    · exact (le_max_right _ _).trans (le_birth T X _)

/-- The birth depends only on the entries within `X`. -/
theorem birth_congr {T T' : Gen ι} {X : Finset ι} (t : ℝ)
    (h : ∀ i ∈ X, ∀ j ∈ X, T i j = T' i j) : birth T X t = birth T' X t := by
  unfold birth
  apply Finset.fold_congr
  intro p hp
  rw [Finset.mem_product] at hp
  exact h _ hp.1 _ hp.2

/-! ### The first clock to ring -/

section FirstAlarm

variable {K : Type*}

open Classical in
/-- The first alarm, as (time, key): among the keys of the list `l` that satisfy `ok`, the one whose
time `τ` is smallest (the last such in the list when there are ties). If no key of the list
satisfies `ok` the result is `(0, k₀)`; `k₀` is meant not to satisfy `ok`. -/
noncomputable def firstAlarm (ok : K → Prop) (τ : K → ℝ) (l : List K) (k₀ : K) : ℝ × K :=
  l.foldr (fun C acc => if ok C ∧ (ok acc.2 → τ C < acc.1) then (τ C, C) else acc) (0, k₀)

@[simp] theorem firstAlarm_nil (ok : K → Prop) (τ : K → ℝ) (k₀ : K) :
    firstAlarm ok τ [] k₀ = (0, k₀) := rfl

open Classical in
theorem firstAlarm_cons (ok : K → Prop) (τ : K → ℝ) (C : K) (l : List K) (k₀ : K) :
    firstAlarm ok τ (C :: l) k₀ =
      if ok C ∧ (ok (firstAlarm ok τ l k₀).2 → τ C < (firstAlarm ok τ l k₀).1) then (τ C, C)
      else firstAlarm ok τ l k₀ := rfl

/-- The result is either the default, or an allowed key of the list with its own time, which is
minimal among the allowed keys of the list. -/
theorem firstAlarm_spec (ok : K → Prop) (τ : K → ℝ) (l : List K) (k₀ : K) (hk₀ : ¬ ok k₀) :
    (ok (firstAlarm ok τ l k₀).2 ↔ ∃ C ∈ l, ok C) ∧
    (ok (firstAlarm ok τ l k₀).2 →
      (firstAlarm ok τ l k₀).2 ∈ l ∧ (firstAlarm ok τ l k₀).1 = τ (firstAlarm ok τ l k₀).2 ∧
      ∀ C ∈ l, ok C → (firstAlarm ok τ l k₀).1 ≤ τ C) ∧
    (¬ ok (firstAlarm ok τ l k₀).2 → firstAlarm ok τ l k₀ = (0, k₀)) := by
  induction l with
  | nil => simp [hk₀]
  | cons C l ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    rw [firstAlarm_cons]
    by_cases hC : ok C ∧ (ok (firstAlarm ok τ l k₀).2 → τ C < (firstAlarm ok τ l k₀).1)
    · rw [if_pos hC]
      refine ⟨⟨fun _ => ⟨C, by simp, hC.1⟩, fun _ => hC.1⟩, fun _ => ⟨by simp, rfl, ?_⟩,
        fun h => absurd hC.1 h⟩
      intro C' hC' hok'
      rcases List.mem_cons.1 hC' with rfl | hmem
      · exact le_rfl
      · have hok : ok (firstAlarm ok τ l k₀).2 := ih1.2 ⟨C', hmem, hok'⟩
        exact (hC.2 hok).le.trans ((ih2 hok).2.2 C' hmem hok')
    · rw [if_neg hC]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ⟨?_, (ih2 h).2.1, ?_⟩, ih3⟩
      · obtain ⟨C', hC', hok'⟩ := ih1.1 h
        exact ⟨C', List.mem_cons_of_mem _ hC', hok'⟩
      · obtain ⟨C', hC', hok'⟩ := h
        rcases List.mem_cons.1 hC' with rfl | hmem
        · by_contra hnot
          exact hC ⟨hok', fun h' => absurd h' hnot⟩
        · exact ih1.2 ⟨C', hmem, hok'⟩
      · exact List.mem_cons_of_mem _ (ih2 h).1
      · intro C' hC' hok'
        rcases List.mem_cons.1 hC' with rfl | hmem
        · by_contra hlt
          exact hC ⟨hok', fun _ => not_le.1 hlt⟩
        · exact (ih2 h).2.2 C' hmem hok'

/-- If one allowed key of the list rings strictly before every other allowed key, it is the result. -/
theorem firstAlarm_eq_of_unique (ok : K → Prop) (τ : K → ℝ) (l : List K) (k₀ : K) (hk₀ : ¬ ok k₀)
    {C : K} (hC : C ∈ l) (hok : ok C) (hmin : ∀ C' ∈ l, ok C' → C' ≠ C → τ C < τ C') :
    firstAlarm ok τ l k₀ = (τ C, C) := by
  obtain ⟨h1, h2, -⟩ := firstAlarm_spec ok τ l k₀ hk₀
  have hok' := h1.2 ⟨C, hC, hok⟩
  obtain ⟨hmem, hτ, hle⟩ := h2 hok'
  have hkey : (firstAlarm ok τ l k₀).2 = C := by
    by_contra hne
    have := hmin _ hmem hok' hne
    have := hle C hC hok
    linarith
  ext
  · rw [hτ, hkey]
  · exact hkey

end FirstAlarm

/-! ### One coalescence -/

/-- The tips of a set of blocks. -/
def tips (𝒜 : Finset (Finset ι)) : Finset ι := 𝒜.biUnion id

/-- The time from which the pair of lineages `X`, `Y` can merge, looking from time `t₀`. -/
def pairStart (T : Gen ι) (t₀ : ℝ) : Sym2 (Finset ι) → ℝ :=
  Sym2.lift ⟨fun X Y => max (birth T X t₀) (birth T Y t₀), fun _ _ => max_comm _ _⟩

@[simp] theorem pairStart_mk (T : Gen ι) (t₀ : ℝ) (X Y : Finset ι) :
    pairStart T t₀ s(X, Y) = max (birth T X t₀) (birth T Y t₀) := rfl

/-- The pairs of distinct blocks of `𝒜`. -/
def IsPair (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)) : Prop :=
  ¬ p.IsDiag ∧ ∀ X ∈ p, X ∈ 𝒜

/-- The time at which the clock of the pair `p` rings: started at the start of the pair, driven by
a mean-one exponential variable, with time measured by `Λ`. This is "each pair of lineages present
merges at rate `1/N(t)`", where `Λ t = ∫ du / N(u)` and `N` is the population size. -/
def pairRing (Λ : ℝ ≃o ℝ) (T : Gen ι) (t₀ : ℝ) (E : Sym2 (Finset ι) → ℝ) (p : Sym2 (Finset ι)) : ℝ :=
  ring Λ (pairStart T t₀ p) (E p)

/-- The first coalescence from the state `(𝒜, T, t₀)`: its height and the pair that merges. The
pair is diagonal when there is nothing to merge. -/
noncomputable def firstPair (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Sym2 (Finset ι) → ℝ) : ℝ × Sym2 (Finset ι) :=
  firstAlarm (IsPair 𝒜) (pairRing Λ T t₀ E) Finset.univ.toList s(∅, ∅)

/-- The genealogy after the blocks `X` and `Y` merge at height `σ`. -/
def mergeGen (T : Gen ι) (σ : ℝ) (X Y : Finset ι) : Gen ι := fun i j =>
  if (i ∈ X ∧ j ∈ Y) ∨ (i ∈ Y ∧ j ∈ X) then σ else T i j

theorem mergeGen_comm (T : Gen ι) (σ : ℝ) (X Y : Finset ι) :
    mergeGen T σ X Y = mergeGen T σ Y X := by
  funext i j
  simp only [mergeGen, or_comm]

/-- The blocks after `X` and `Y` merge. -/
def mergeBlocks (𝒜 : Finset (Finset ι)) (X Y : Finset ι) : Finset (Finset ι) :=
  insert (X ∪ Y) ((𝒜.erase X).erase Y)

theorem mergeBlocks_comm (𝒜 : Finset (Finset ι)) (X Y : Finset ι) :
    mergeBlocks 𝒜 X Y = mergeBlocks 𝒜 Y X := by
  simp only [mergeBlocks, Finset.union_comm X Y, Finset.erase_right_comm (a := X) (b := Y)]

/-- The state after the pair `p` merges at height `σ`. -/
def mergeState (𝒜 : Finset (Finset ι)) (T : Gen ι) (σ : ℝ) :
    Sym2 (Finset ι) → Finset (Finset ι) × Gen ι × ℝ :=
  Sym2.lift ⟨fun X Y => (mergeBlocks 𝒜 X Y, mergeGen T σ X Y, σ), fun X Y => by
    simp only [mergeBlocks_comm 𝒜 X Y, mergeGen_comm T σ X Y]⟩

@[simp] theorem mergeState_mk (𝒜 : Finset (Finset ι)) (T : Gen ι) (σ : ℝ) (X Y : Finset ι) :
    mergeState 𝒜 T σ s(X, Y) = (mergeBlocks 𝒜 X Y, mergeGen T σ X Y, σ) := rfl

open Classical in
/-- One coalescence from the state `(𝒜, T, t₀)`, driven by the clocks `E`; nothing happens when
fewer than two blocks are left. -/
noncomputable def step (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Sym2 (Finset ι) → ℝ) : Finset (Finset ι) × Gen ι × ℝ :=
  if IsPair 𝒜 (firstPair Λ 𝒜 T t₀ E).2 then
    mergeState 𝒜 T (firstPair Λ 𝒜 T t₀ E).1 (firstPair Λ 𝒜 T t₀ E).2
  else (𝒜, T, t₀)

/-- `k` coalescences from the state `(𝒜, T, t₀)`, each with its own family of clocks. -/
noncomputable def run (Λ : ℝ ≃o ℝ) : (k : ℕ) → Finset (Finset ι) → Gen ι → ℝ →
    (Fin k → Sym2 (Finset ι) → ℝ) → Gen ι
  | 0, _, T, _, _ => T
  | k + 1, 𝒜, T, t₀, E =>
    run Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1 (step Λ 𝒜 T t₀ (E 0)).2.2
      fun i => E i.succ

/-- The blocks at the start: every tip on its own. -/
def singletons (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (Finset ι) :=
  Finset.univ.image fun i => {i}

/-- The genealogy at the start: only the sampling times `s` are known. -/
def startGen (s : ι → ℝ) : Gen ι := fun i j => if i = j then s i else 0

/-! ### Reattaching a subtree -/

/-- The genealogy in which the subtree with tip set `B` hangs from the lineage with tip set `C`,
joined at height `h`. The entries within `B` and outside `B` are kept. The height at which a tip
of `B` meets a tip `j` outside is `h` if `j` is in `C`, and otherwise the height at which `C` meets
`j`, both of which are `max h (T r j)` for any `r` in `C` when `C` is a lineage at height `h`. -/
def graft (B : Finset ι) (T : Gen ι) (h : ℝ) (C : Finset ι) : Gen ι := fun i j =>
  if i ∈ B ∧ j ∉ B then C.fold max h fun r => T r j
  else if i ∉ B ∧ j ∈ B then C.fold max h fun r => T r i
  else T i j

/-- The lineage with tip set `C`, among the tips `U`, is still unmerged at height `x`. -/
def Unmerged (U : Finset ι) (R : Gen ι) (C : Finset ι) (x : ℝ) : Prop :=
  ∀ i ∈ C, ∀ j ∈ U \ C, x < R i j

/-- The time at which the clock of the lineage `C` rings, for a subtree looking for a new parent
from height `t` on. -/
def lineageRing (Λ : ℝ ≃o ℝ) (R : Gen ι) (t : ℝ) (E : Finset ι → ℝ) (C : Finset ι) : ℝ :=
  ring Λ (birth R C t) (E C)

/-- `C` is a lineage of the genealogy `R` on the tips `U` at the time its clock rings. -/
def LineageOk (Λ : ℝ ≃o ℝ) (U : Finset ι) (R : Gen ι) (t : ℝ) (E : Finset ι → ℝ) (C : Finset ι) : Prop :=
  C ⊆ U ∧ C.Nonempty ∧ Unmerged U R C (lineageRing Λ R t E C)

/-- Where a subtree joins the genealogy `R` on the tips `U`, looking from height `t` on: every
lineage of `R` has its own clock while it exists, and the first to ring is joined. This is "at rate
(number of lineages present)`/N(t)` it joins a uniformly chosen one". The result is the height and the
tip set of the lineage joined. -/
noncomputable def attachAlarm (Λ : ℝ ≃o ℝ) (U : Finset ι) (R : Gen ι) (t : ℝ) (E : Finset ι → ℝ) :
    ℝ × Finset ι :=
  firstAlarm (LineageOk Λ U R t E) (lineageRing Λ R t E) Finset.univ.toList ∅

/-- The heat-bath move for the subtree with tip set `B` in a genealogy on the tips `U`: detach it
and attach it again from the height `t` on. -/
noncomputable def reattach (Λ : ℝ ≃o ℝ) (U B : Finset ι) (T : Gen ι) (t : ℝ) (E : Finset ι → ℝ) :
    Gen ι :=
  graft B T (attachAlarm Λ (U \ B) T t E).1 (attachAlarm Λ (U \ B) T t E).2

/-- `B` is the tip set of a subtree of the genealogy `T` on the tips `U`: the sampling times and
coalescence heights within `B` are below the heights at which `B` meets the other tips. -/
def IsCluster (U : Finset ι) (T : Gen ι) (B : Finset ι) : Prop :=
  ∀ i ∈ B, ∀ i' ∈ B, ∀ k ∈ B, ∀ j ∈ U \ B, T i i' < T k j

end PhyloLean
