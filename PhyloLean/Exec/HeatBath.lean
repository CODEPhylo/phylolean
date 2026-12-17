import PhyloLean.Exec.Tree

/-!
# Heat-bath subtree prune and regraft, as a program

The move of `Coalescent/Genealogy.lean` (`attachAlarm`, `graft`, `reattach`) written as ordinary
code on `HTree α ι`, generic in the numbers `α`. The random numbers are an argument: one `Exp(1)`
clock for each lineage of the tree that is left when the subtree is removed.

| Object | Meaning |
|---|---|
| `prune inB t` | remove the subtree whose tips are those with `inB`, with its parent; gives the rest and the subtree |
| `candidates θ t clock ρ` | the lineages of `ρ` whose clock rings while they exist, with their ring times |
| `argmin` | the candidate with the smallest ring time (the later one in the list on a tie) |
| `insertAt C h' sub ρ` | a new node at height `h'` above the vertex of `ρ` with tips `C`, with `sub` as its other child |
| `attach θ t clock ρ sub` | join `sub` to the first lineage of `ρ` whose clock rings |
| `heatBathMove θ t₀ inB clock tree` | the move: prune, then attach from the height of the subtree's root |

The ring time of a lineage with root height `h` is `max t h + θ * e` with `e` its clock. It counts
only if it is below the height of the lineage's parent; the root lineage has no parent and always
counts.
-/

namespace PhyloLean

namespace HTree

variable {α ι : Type}

/-- Remove the subtree whose tips are exactly those satisfying `inB`, together with its parent;
its sibling takes the parent's place. The result is (rest, subtree). When the tips satisfying
`inB` are not the tips of a subtree below the root the result is meaningless or `none`;
`heatBathMove` checks it. -/
def prune (inB : ι → Bool) : HTree α ι → Option (HTree α ι × HTree α ι)
  | leaf _ _ => none
  | node h l r =>
    if (tips l).all inB then some (r, l)
    else if (tips r).all inB then some (l, r)
    else if (tips l).any inB then (prune inB l).map fun p => (node h p.1 r, p.2)
    else (prune inB r).map fun p => (node h l p.1, p.2)

section Numbers

variable [Add α] [Mul α] [Max α] [LT α] [DecidableLT α]

/-- The lineages whose clock rings while they exist, as (ring time, tips). -/
def candidates (θ t : α) (clock : List ι → α) (ρ : HTree α ι) : List (α × List ι) :=
  (verts none ρ).filterMap fun v =>
    let x := max t v.2.1 + θ * clock v.1
    match v.2.2 with
    | none => some (x, v.1)
    | some p => if x < p then some (x, v.1) else none

/-- The entry with the smallest first component; on a tie, the later entry. -/
def argmin : List (α × List ι) → Option (α × List ι)
  | [] => none
  | c :: cs =>
    match argmin cs with
    | none => some c
    | some d => if c.1 < d.1 then some c else some d

end Numbers

/-- Put a new node at height `h'` above the vertex with tips `C`, with `sub` as its other
child. Nothing changes when no vertex has tips `C`. -/
def insertAt [DecidableEq ι] (C : List ι) (h' : α) (sub : HTree α ι) : HTree α ι → HTree α ι
  | leaf i t => if [i] = C then node h' (leaf i t) sub else leaf i t
  | node h l r =>
    if tips (node h l r) = C then node h' (node h l r) sub
    else node h (insertAt C h' sub l) (insertAt C h' sub r)

variable [Add α] [Mul α] [Max α] [LT α] [DecidableLT α] [DecidableEq ι]

/-- Join `sub` to the tree `ρ`, looking from height `t` on: each lineage of `ρ` has the clock
`clock (its tips)`, and the first to ring while it exists is joined at its ring time. -/
def attach (θ t : α) (clock : List ι → α) (ρ sub : HTree α ι) : Option (HTree α ι) :=
  (argmin (candidates θ t clock ρ)).map fun c => insertAt c.2 c.1 sub ρ

/-- Heat-bath subtree prune and regraft: remove the subtree with the tips satisfying `inB` and
join it again from the height of its root (or from `t₀` if that is later). `none` when those tips
are not the tips of a subtree below the root. -/
def heatBathMove (θ t₀ : α) (inB : ι → Bool) (clock : List ι → α) (tree : HTree α ι) :
    Option (HTree α ι) :=
  match prune inB tree with
  | none => none
  | some (ρ, sub) =>
    if (tips ρ).any inB then none
    else attach θ (max t₀ (height sub)) clock ρ sub

end HTree

end PhyloLean
