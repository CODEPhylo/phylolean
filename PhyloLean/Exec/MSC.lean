import PhyloLean.Exec.Density

/-!
# The multispecies coalescent, as a program

The log-density of a gene tree in a species tree with a constant population size on each branch,
written with the core library only and generic in the numbers, as the programs of
`Exec/Density.lean` are.

A branch of the species tree is the stretch above a vertex of it, from the height of the vertex to
the height of its parent, and without end above the root. A lineage of the gene tree is the stretch
above a vertex of the gene tree. A lineage is in a branch at the height `u` when its tips are all of
species below the branch and `u` is a height of both. Two lineages in one branch coalesce at the rate
`1 / N`, `N` the population size of the branch, so the density of the gene tree is the product over
the branches of

    N^{-c} exp(-(1/N) ∫ C(k(u), 2) du),

`c` the coalescences in the branch and `k(u)` its lineages at `u`, and `0` when a coalescence is in no
branch: when two lineages join below the speciation that first puts them in one population (Rannala
& Yang 2003). The integral is computed as the sum, over the pairs of lineages, of the time the two
are in the branch together.

| Object | Meaning |
|---|---|
| `STree α ι` | a species tree: a species with its gene tips, its age and the population size of its branch, or a speciation with its height, the population size of the branch above it and two daughters |
| `STree.branches` | the branches: the gene tips below, the bottom, the top (`none` above the root) and the population size |
| `coalIn`, `pairTime` | the coalescences in a branch, and `∫ C(k(u), 2) du` over it |
| `mscFits S g` | every coalescence of `g` is in a branch of `S` |
| `logMSC S g` | **the log-density of the gene tree `g` in the species tree `S`**, when it fits |
-/

namespace PhyloLean

/-- A species tree with numbers `α` and gene tips `ι`. A species carries the gene tips sampled from
it, its age and the population size of its branch; a speciation has its height, the population size
of the branch above it and its two daughters. -/
inductive STree (α : Type) (ι : Type) where
  | leaf (tips : List ι) (age : α) (size : α)
  | node (h : α) (size : α) (l r : STree α ι)
  deriving Repr, Inhabited

namespace STree

variable {α ι : Type}

/-- The gene tips of the species of the tree. -/
def tips : STree α ι → List ι
  | leaf A _ _ => A
  | node _ _ l r => tips l ++ tips r

/-- The height of the bottom of the branch above the tree. -/
def bottom : STree α ι → α
  | leaf _ b _ => b
  | node h _ _ _ => h

/-- The population size of the branch above the tree. -/
def size : STree α ι → α
  | leaf _ _ N => N
  | node _ N _ _ => N

/-- The branches of the tree hanging from the height `top` (`none`: from nothing): for each, the
gene tips below it, its bottom, its top and its population size. -/
def branches : Option α → STree α ι → List (List ι × α × Option α × α)
  | top, leaf A b N => [(A, b, top, N)]
  | top, node h N l r => (tips (node h N l r), h, top, N) :: (branches (some h) l ++ branches (some h) r)

end STree

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]
  [BEq ι]

/-- The larger of two numbers. -/
def maxN (a b : α) : α := if ble a b then b else a

/-- The smaller of two numbers. -/
def minN (a b : α) : α := if ble a b then a else b

/-- The smaller of a number and a height that may be missing. -/
def minO (a : α) : Option α → α
  | none => a
  | some b => minN a b

/-- `a < b`, as a test. -/
def blt (a b : α) : Bool := !ble b a

/-- Every tip of `A` is in `C`. -/
def subList (A C : List ι) : Bool := A.all fun i => C.contains i

/-- The height `u` is in the branch from `β` to `top`: `β < u ≤ top`. -/
def inBranch (β : α) (top : Option α) (u : α) : Bool :=
  blt β u && match top with
    | none => true
    | some τ => ble u τ

/-- The coalescences of the gene tree with vertices `V` in the branch `(C, β, top)`: the interior
vertices with their tips in `C` and their height in the branch. -/
def coalIn (V : List (List ι × α × Option α)) (C : List ι) (β : α) (top : Option α) : Nat :=
  (V.filter fun v => decide (2 ≤ v.1.length) && subList v.1 C && inBranch β top v.2.1).length

/-- The time two lineages are together in the branch from `β` to `top`: the lineages are there from
the heights `a` and `b` of their vertices to the heights `p` and `q` of their parents. -/
def overlap (β : α) (top : Option α) (a : α) (p : Option α) (b : α) (q : Option α) : α :=
  let lo := maxN β (maxN a b)
  match p, q with
  | none, none => 0
  | some p, none => let hi := minO p top; if ble hi lo then 0 else hi - lo
  | none, some q => let hi := minO q top; if ble hi lo then 0 else hi - lo
  | some p, some q => let hi := minO (minN p q) top; if ble hi lo then 0 else hi - lo

/-- `∫ C(k(u), 2) du` over the branch, `k(u)` the lineages in it at `u`: the sum over the pairs of
lineages with their tips in `C` of the time the two are in the branch together. -/
def pairTime (β : α) (top : Option α) : List (List ι × α × Option α) → α
  | [] => 0
  | v :: V => sumL (V.map fun w => overlap β top v.2.1 v.2.2 w.2.1 w.2.2) + pairTime β top V

/-- The lineages of the gene tree with their tips in `C`. -/
def lineagesIn (V : List (List ι × α × Option α)) (C : List ι) : List (List ι × α × Option α) :=
  V.filter fun v => subList v.1 C

/-- Every coalescence of the gene tree `g` is in a branch of the species tree `S`. -/
def mscFits (S : STree α ι) (g : HTree α ι) : Bool :=
  let V := verts none g
  ((S.branches none).map fun b => coalIn V b.1 b.2.1 b.2.2.1).foldr (· + ·) 0 == leafCount g - 1

/-- **The log-density of the gene tree `g` in the species tree `S`** under the multispecies
coalescent, when every coalescence of `g` is in a branch of `S` (`mscFits`): the sum over the
branches of `-c log N - (1/N) ∫ C(k(u), 2) du`. -/
def logMSC (S : STree α ι) (g : HTree α ι) : α :=
  let V := verts none g
  sumL ((S.branches none).map fun b =>
    -(ofNat (coalIn V b.1 b.2.1 b.2.2.1) * log b.2.2.2)
      + -(pairTime b.2.1 b.2.2.1 (lineagesIn V b.1) / b.2.2.2))

end HTree

end PhyloLean
