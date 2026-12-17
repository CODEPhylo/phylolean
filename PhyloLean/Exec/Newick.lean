import PhyloLean.Exec.Tree

/-!
# Reading and writing Newick

A rooted binary Newick tree with branch lengths, read as an `HTree Float String` with heights: the
most recent tip at height `0`. Not verified.
-/

namespace PhyloLean

open HTree


/-- A parsed Newick tree: each child comes with the length of the branch above it. -/
inductive NTree where
  | leaf (name : String)
  | node (l : NTree) (ll : Float) (r : NTree) (rl : Float)
  deriving Inhabited

def isStop (c : Char) : Bool := c == ':' || c == ',' || c == ')' || c == '(' || c == ';'

def skipWs : List Char → List Char
  | c :: cs => if c.isWhitespace then skipWs cs else c :: cs
  | [] => []

def digitsToNat (cs : List Char) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- Read a decimal number such as `12`, `0.5`, `-3.2e-4`. -/
def strToFloat (cs : List Char) : Option Float :=
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let ip := cs.takeWhile Char.isDigit
  let r1 := cs.dropWhile Char.isDigit
  let (fp, r2) := match r1 with
    | '.' :: r => (r.takeWhile Char.isDigit, r.dropWhile Char.isDigit)
    | r => ([], r)
  let ex : Option Int := match r2 with
    | [] => some 0
    | c :: r =>
      if c == 'e' || c == 'E' then
        let (eneg, r) := match r with
          | '-' :: r' => (true, r')
          | '+' :: r' => (false, r')
          | r' => (false, r')
        if r.all Char.isDigit && !r.isEmpty then
          some (if eneg then -(digitsToNat r : Int) else (digitsToNat r : Int))
        else none
      else none
  if ip.isEmpty && fp.isEmpty then none else
  match ex with
  | none => none
  | some e =>
    let m := digitsToNat (ip ++ fp)
    let e10 : Int := e - (fp.length : Int)
    let x : Float := if e10 < 0 then Float.ofScientific m true e10.natAbs
      else Float.ofScientific m false e10.natAbs
    some (if neg then -x else x)

/-- An optional `:length`; the length is `0` when absent. -/
def parseLen (cs : List Char) : Option (Float × List Char) :=
  match skipWs cs with
  | ':' :: r =>
    let r := skipWs r
    let tok := r.takeWhile fun c => !(isStop c) && !c.isWhitespace
    (strToFloat tok).map fun x => (x, r.drop tok.length)
  | r => some (0, r)

partial def parseSub (cs : List Char) : Option (NTree × Float × List Char) := do
  match skipWs cs with
  | '(' :: r =>
    let (l, ll, r) ← parseSub r
    match skipWs r with
    | ',' :: r =>
      let (rt, rl, r) ← parseSub r
      match skipWs r with
      | ')' :: r =>
        let r := r.dropWhile fun c => !(isStop c)
        let (len, r) ← parseLen r
        pure (NTree.node l ll rt rl, len, r)
      | _ => none
    | _ => none
  | r =>
    let name := r.takeWhile fun c => !(isStop c) && !c.isWhitespace
    if name.isEmpty then none else
    let (len, r) ← parseLen (r.drop name.length)
    pure (NTree.leaf (String.ofList name), len, r)

def NTree.maxDepth : NTree → Float
  | .leaf _ => 0
  | .node l ll r rl =>
    let a := ll + l.maxDepth
    let b := rl + r.maxDepth
    if a < b then b else a

/-- Heights are root depth minus depth, so the most recent tip has height `0`. -/
def NTree.toH (D : Float) : NTree → Float → HTree Float String
  | .leaf name, d => HTree.leaf name (D - d)
  | .node l ll r rl, d => HTree.node (D - d) (l.toH D (d + ll)) (r.toH D (d + rl))

def parseNewick (s : String) : Option (HTree Float String) := do
  let (t, _, _) ← parseSub s.toList
  pure (t.toH t.maxDepth 0)

def newickBody : (HTree Float String) → String
  | .leaf i _ => i
  | .node h l r =>
    "(" ++ newickBody l ++ ":" ++ toString (h - height l) ++ "," ++
      newickBody r ++ ":" ++ toString (h - height r) ++ ")"

def newick (t : HTree Float String) : String := newickBody t ++ ";"

end PhyloLean
