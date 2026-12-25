/-!
# Time-trees as data

A rooted binary tree with heights, generic in the type `α` of numbers, written with the core
library only so that it compiles to a program. Over `α = Float` it is run; over `α = ℝ` it is the
`OrientedTimeTree` of the library (`Exec/TreeCorrect.lean`).

| Object | Meaning |
|---|---|
| `HTree α ι` | a leaf with its tip and sampling time, or a node with its height and two children |
| `tips t` | the tips, left to right |
| `height t` | the height of the root |
| `verts q t` | every vertex of `t`: its tips, its height, and the height of its parent (`q` for the root) |
-/

namespace PhyloLean

/-- A rooted binary tree with heights of type `α` and tips of type `ι`. -/
inductive HTree (α : Type) (ι : Type) where
  | leaf (i : ι) (t : α)
  | node (h : α) (l r : HTree α ι)
  deriving Repr, Inhabited

namespace HTree

variable {α ι : Type}

/-- The tips, left to right. -/
def tips : HTree α ι → List ι
  | leaf i _ => [i]
  | node _ l r => tips l ++ tips r

/-- The height of the root: the sampling time of a leaf, the height of a node. -/
def height : HTree α ι → α
  | leaf _ t => t
  | node h _ _ => h

/-- The number of leaves. -/
def leafCount : HTree α ι → Nat
  | leaf _ _ => 1
  | node _ l r => leafCount l + leafCount r

/-- Every vertex of the tree, as (tips, height, height of the parent); the parent of the root is
`q`, which is `none` when the tree is not hanging from anything. -/
def verts : Option α → HTree α ι → List (List ι × α × Option α)
  | q, leaf i t => [([i], t, q)]
  | q, node h l r => (tips (node h l r), h, q) :: (verts (some h) l ++ verts (some h) r)

end HTree

end PhyloLean
