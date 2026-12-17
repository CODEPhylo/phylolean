import PhyloLean.Coalescent.Genealogy

/-!
# The history of a run of the coalescent

The sequence of pairs of lineages merged, in order. Deterministic: a function of the clocks.

| Object | Meaning |
|---|---|
| `mergePair 𝒜 p` | the blocks after the pair `p` of blocks of `𝒜` merges |
| `pairUnion p` | the tip set of the lineage made by merging the pair `p` |
| `history Λ k 𝒜 T t₀ E` | the pairs merged in the `k` coalescences of `run Λ k 𝒜 T t₀ E`, in order |
| `IsHistory 𝒜 L` | `L` is a possible history from the blocks `𝒜`: each entry is a pair of blocks present |
-/

open Finset

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The blocks after the pair `p` merges. -/
def mergePair (𝒜 : Finset (Finset ι)) : Sym2 (Finset ι) → Finset (Finset ι) :=
  Sym2.lift ⟨fun X Y => mergeBlocks 𝒜 X Y, fun X Y => mergeBlocks_comm 𝒜 X Y⟩

@[simp] theorem mergePair_mk (𝒜 : Finset (Finset ι)) (X Y : Finset ι) :
    mergePair 𝒜 s(X, Y) = mergeBlocks 𝒜 X Y := rfl

/-- The tip set of the lineage made by merging the pair `p`. -/
def pairUnion : Sym2 (Finset ι) → Finset ι :=
  Sym2.lift ⟨fun X Y => X ∪ Y, fun X Y => Finset.union_comm X Y⟩

@[simp] theorem pairUnion_mk (X Y : Finset ι) : pairUnion s(X, Y) = X ∪ Y := rfl

theorem mergeState_fst (𝒜 : Finset (Finset ι)) (T : Gen ι) (σ : ℝ) (p : Sym2 (Finset ι)) :
    (mergeState 𝒜 T σ p).1 = mergePair 𝒜 p := by
  induction p using Sym2.ind with
  | _ X Y => rfl

/-- The pairs merged in the `k` coalescences of `run Λ k 𝒜 T t₀ E`, in order. -/
noncomputable def history (Λ : ℝ ≃o ℝ) : (k : ℕ) → Finset (Finset ι) → Gen ι → ℝ →
    (Fin k → Sym2 (Finset ι) → ℝ) → List (Sym2 (Finset ι))
  | 0, _, _, _, _ => []
  | k + 1, 𝒜, T, t₀, E =>
    (firstPair Λ 𝒜 T t₀ (E 0)).2 ::
      history Λ k (step Λ 𝒜 T t₀ (E 0)).1 (step Λ 𝒜 T t₀ (E 0)).2.1 (step Λ 𝒜 T t₀ (E 0)).2.2
        fun i => E i.succ

/-- `L` is a possible history from the blocks `𝒜`: each entry is a pair of distinct blocks
present when its turn comes. -/
def IsHistory : Finset (Finset ι) → List (Sym2 (Finset ι)) → Prop
  | _, [] => True
  | 𝒜, p :: L => IsPair 𝒜 p ∧ IsHistory (mergePair 𝒜 p) L

@[simp] theorem isHistory_nil (𝒜 : Finset (Finset ι)) : IsHistory 𝒜 [] := trivial

@[simp] theorem isHistory_cons (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι))
    (L : List (Sym2 (Finset ι))) :
    IsHistory 𝒜 (p :: L) ↔ IsPair 𝒜 p ∧ IsHistory (mergePair 𝒜 p) L := Iff.rfl

end PhyloLean
