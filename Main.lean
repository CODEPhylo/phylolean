import PhyloLean.Exec.HeatBath
import PhyloLean.Exec.Newick

/-!
# `heatbath`: run heat-bath subtree prune and regraft on a Newick tree

    lake exe heatbath <newick> <theta> <seed> <replicates>
    lake exe heatbath --self-test [steps] [seed]

Not verified: this file (the Newick reader and printer, the random numbers, the summary
statistics) and floating point rounding. Verified, over the real numbers: the move itself,
`PhyloLean.HTree.heatBathMove` (see `PhyloLean/Exec/Correct.lean`).
-/

open PhyloLean HTree

abbrev Tree := HTree Float String


/-- The tree shape with labels, children in alphabetical order, no lengths. -/
def topo : Tree → String
  | .leaf i _ => i
  | .node _ l r =>
    let a := topo l
    let b := topo r
    if a < b then "(" ++ a ++ "," ++ b ++ ")" else "(" ++ b ++ "," ++ a ++ ")"

/-! ### Random numbers: Lean's `StdGen` -/

/-- A uniform number in `(0, 1)`. -/
def uniform (g : StdGen) : Float × StdGen :=
  let (n, g) := randNat g 1 9007199254740991
  (n.toFloat / 9007199254740992.0, g)

/-- An exponential number with mean one, as `-log U`. -/
def expo (g : StdGen) : Float × StdGen :=
  let (u, g) := uniform g
  (-(Float.log u), g)

def drawClocks : List (List String) → StdGen → List (List String × Float) × StdGen
  | [], g => ([], g)
  | L :: Ls, g =>
    let (e, g) := expo g
    let (rest, g) := drawClocks Ls g
    ((L, e) :: rest, g)

/-! ### One step of the chain -/

/-- Choose one of the `2n - 2` vertices below the root uniformly, draw a clock for every lineage
of the rest, and apply the move. Returns the new tree and the tips of the subtree moved. -/
def stepChain (θ : Float) (tree : Tree) (g : StdGen) : Tree × List String × StdGen :=
  let vs := (verts none tree).drop 1
  if vs.isEmpty then (tree, [], g) else
  let (k, g) := randNat g 0 (vs.length - 1)
  let B := (vs.getD k ([], 0, none)).1
  let inB : String → Bool := fun i => B.contains i
  match prune inB tree with
  | none => (tree, B, g)
  | some (ρ, _) =>
    let (cl, g) := drawClocks ((verts none ρ).map (·.1)) g
    let clock : List String → Float := fun L =>
      match cl.find? (fun p => p.1 == L) with
      | some p => p.2
      | none => 0
    match heatBathMove θ 0 inB clock tree with
    | some t' => (t', B, g)
    | none => (tree, B, g)

/-! ### Checks on the output (for the self-test) -/

def wellFormed : Tree → Bool
  | .leaf _ _ => true
  | .node h l r => height l < h && height r < h && wellFormed l && wellFormed r

def sortedTips (t : Tree) : List String := (tips t).toArray.qsort (· < ·) |>.toList

def eqTree : Tree → Tree → Bool
  | .leaf i s, .leaf j t => i == j && s == t
  | .node h l r, .node h' l' r' => h == h' && eqTree l l' && eqTree r r'
  | _, _ => false

/-- The subtree with the tips `B`, if there is one. -/
def subtreeWith (B : List String) : Tree → Option Tree
  | .leaf i t => if B == [i] then some (.leaf i t) else none
  | .node h l r =>
    if (tips (HTree.node h l r)).toArray.qsort (· < ·) == B.toArray.qsort (· < ·) then
      some (.node h l r)
    else match subtreeWith B l with
      | some s => some s
      | none => subtreeWith B r

/-- The output is a tree on the same tips, heights increase towards the root, and the subtree
moved is unchanged. -/
def okStep (before after : Tree) (B : List String) : Bool :=
  wellFormed after && sortedTips before == sortedTips after &&
    match subtreeWith B before, subtreeWith B after with
    | some s, some s' => eqTree s s'
    | _, _ => B.isEmpty

def bump (k : String) : List (String × Nat) → List (String × Nat)
  | [] => [(k, 1)]
  | (k', n) :: r => if k == k' then (k', n + 1) :: r else (k', n) :: bump k r

def selfTest (label : String) (s : String) (θ : Float) (steps : Nat) (seed : Nat) : IO Unit := do
  match parseNewick s with
  | none => IO.println s!"cannot parse {s}"
  | some t0 =>
    let mut t := t0
    let mut g := mkStdGen seed
    let mut sumRoot : Float := 0
    let mut bad : Nat := 0
    let mut counts : List (String × Nat) := []
    for _ in [0:steps] do
      let (t', B, g') := stepChain θ t g
      if !(okStep t t' B) then bad := bad + 1
      t := t'
      g := g'
      sumRoot := sumRoot + height t
      counts := bump (topo t) counts
    IO.println s!"{label}"
    IO.println s!"  start {newick t0}, theta {θ}, steps {steps}, seed {seed}"
    IO.println s!"  invalid outputs: {bad}"
    IO.println s!"  mean root height: {sumRoot / steps.toFloat}"
    let sorted := counts.toArray.qsort (fun a b => a.1 < b.1) |>.toList
    for (k, n) in sorted do
      IO.println s!"  {k}  {n.toFloat / steps.toFloat}"

def usage : String :=
  "usage: heatbath <newick> <theta> <seed> <replicates>\n       heatbath --self-test [steps] [seed]"

def main (args : List String) : IO UInt32 := do
  match args with
  | "--self-test" :: rest =>
    let steps := (rest.head?.bind String.toNat?).getD 200000
    let seed := ((rest.drop 1).head?.bind String.toNat?).getD 1
    selfTest "Four tips sampled together. Expected: mean root height 1.5; each of the 12 \
      caterpillars 1/18 = 0.0556, each of the 3 balanced trees 1/9 = 0.1111."
      "((A:1,B:1):1,(C:1,D:1):1);" 1.0 steps seed
    selfTest "Four tips with different sampling times (no closed form given here)."
      "((A:1,B:0.5):1,(C:0.3,D:1.5):0.5);" 1.0 steps seed
    pure 0
  | [s, th, seed, reps] =>
    match parseNewick s, strToFloat th.toList, seed.toNat?, reps.toNat? with
    | some t, some θ, some seed, some reps =>
      let mut g := mkStdGen seed
      for _ in [0:reps] do
        let (t', _, g') := stepChain θ t g
        g := g'
        IO.println (newick t')
      pure 0
    | _, _, _, _ =>
      IO.eprintln usage
      pure 1
  | _ =>
    IO.eprintln usage
    pure 1
