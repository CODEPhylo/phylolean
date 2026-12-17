import PhyloLean.Coalescent.Invariants

/-!
# The start of the coalescent: every tip on its own

| Statement | Meaning |
|---|---|
| `mem_singletons_iff` | the blocks at the start are the single tips |
| `valid_singletons` | they form a valid state |
| `card_singletons_eq` | there are as many as tips |
-/

open Finset

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The blocks at the start are the single tips. -/
theorem mem_singletons_iff {Z : Finset ι} : Z ∈ singletons ι ↔ ∃ i, Z = {i} := by
  simp [singletons, eq_comm]

/-- The single tips form a valid state. -/
theorem valid_singletons : Valid (singletons ι) := by
  refine ⟨fun Z hZ => ?_, fun Z hZ Z' hZ' hne => ?_, fun i => ⟨{i}, mem_singletons_iff.2 ⟨i, rfl⟩,
    Finset.mem_singleton_self i⟩⟩
  · obtain ⟨i, rfl⟩ := mem_singletons_iff.1 hZ
    exact Finset.singleton_nonempty i
  · obtain ⟨i, rfl⟩ := mem_singletons_iff.1 hZ
    obtain ⟨j, rfl⟩ := mem_singletons_iff.1 hZ'
    rw [Finset.disjoint_singleton]
    rintro rfl
    exact hne rfl

/-- There are as many blocks at the start as tips. -/
theorem card_singletons_eq : (singletons ι).card = Fintype.card ι := by
  unfold singletons
  rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

end PhyloLean
