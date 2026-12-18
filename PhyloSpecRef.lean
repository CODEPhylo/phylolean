import PhyloLean.Exec.Density
import PhyloLean.Exec.Newick

/-!
# `phylospec-ref`: reference log-densities for engine tests

    lake exe phylospec-ref                       -- the fixed suite, as JSON
    lake exe phylospec-ref yule <b> <newick>
    lake exe phylospec-ref coalescent <θ> <newick>
    lake exe phylospec-ref birthDeathRootAge <b> <d> <ρ> <newick>
    lake exe phylospec-ref f81 <μ> <π_A,π_C,π_G,π_T> <newick> <seqs>   -- seqs: A=ACGT,B=ACGA,...

The programs of `PhyloLean/Exec/Density.lean` over `Float`. Over `ℝ` they are proved equal to the
logarithms of the library's densities (`PhyloLean/Exec/DensityCorrect.lean`), on a well-formed tree
on all the taxa with distinct positive node heights:

Each entry names the PhyloSpec distribution and the Lean definition (`binding`) whose density it is.

| Program | Theorem | PhyloSpec |
|---|---|---|
| `logYule` | `yule_dens_eq` | `Yule(birthRate, taxa)`, the density on tree space |
| `logCoalescent` | `coalescent_dens_eq` | `Coalescent(populationSize, taxa)`, taxa at the present |
| `logBDRoot` | `rootDens_bdDepth_eq` | `BirthDeath(birthRate, deathRate, samplingProbability, rootAge)`: the density of the heights below the root, the root age the root height |
| `lik` with `f81P` | `likelihood_f81_eq` | `PhyloCTMC(tree, qMatrix)` with the rate matrix `μ (Π - I)`, one site; the log-likelihood is the sum over sites |

Not verified: this file (the Newick reader, the parsing of numbers and sequences, the sum of the
logs over sites) and floating point rounding. `μ (Π - I)` is the library's equal-input matrix,
not normalised: Jukes–Cantor at one expected substitution per unit time is `μ = 4/3`, `π` uniform.
-/

open PhyloLean HTree

/-- The exact decimal value of a finite double `x`: `x = m 2^p` with `m < 2^53`. -/
def exactDecimal (x : Float) : String :=
  let a := x.abs
  let (f, e) := a.frExp
  let m := (f.scaleB 53).toUInt64.toNat
  let p : Int := e - 53
  let body :=
    if p ≥ 0 then toString (m * 2 ^ p.toNat) ++ ".0"
    else
      let q := (-p).toNat
      let ds := toString (m * 5 ^ q)
      let ds := String.ofList (List.replicate (q + 1 - ds.length) '0') ++ ds
      let k := ds.length - q
      String.ofList (ds.toList.take k) ++ "." ++ String.ofList (ds.toList.drop k)
  (if x < 0 then "-" else "") ++ body

/-- Keep the first `n` significant digits of a decimal string, dropping later fractional digits. -/
def cutSig (n : Nat) (s : String) : String :=
  let rec go : List Char → Nat → Bool → Bool → List Char
    | [], _, _, _ => []
    | c :: r, k, started, frac =>
      if c == '.' then c :: go r k started true
      else if c == '-' then c :: go r k started frac
      else if !started && c == '0' then c :: go r k false frac
      else if k < n then c :: go r (k + 1) true frac
      else if frac then []
      else '0' :: go r k true frac
  let out := String.ofList (go s.toList 0 false false)
  if out.endsWith "." then out ++ "0" else out

/-- A JSON number: the exact decimal value of the double, cut to 20 significant digits, which reads
back as the same double. -/
def num (x : Float) : String :=
  if x.isNaN || x.isInf then "null" else if x == 0 then "0.0" else cutSig 20 (exactDecimal x)

def jstr (s : String) : String := "\"" ++ s ++ "\""

def nucIndex : Char → Option (Fin 4)
  | 'A' => some 0 | 'C' => some 1 | 'G' => some 2 | 'T' => some 3
  | _ => none

/-- The tip likelihoods at a site: `1` at the observed state, all `1` for a gap or ambiguity. -/
def tipVec (seqs : List (String × String)) (k : Nat) (i : String) (a : Fin 4) : Float :=
  match seqs.lookup i with
  | none => 1
  | some s => match nucIndex (s.toList.getD k 'N') with
    | none => 1
    | some b => if a = b then 1 else 0

def numSites (seqs : List (String × String)) : Nat :=
  (seqs.map fun p => p.2.length).foldr max 0

def logF81 (μ : Float) (π : Fin 4 → Float) (seqs : List (String × String))
    (t : HTree Float String) : Float :=
  ((List.range (numSites seqs)).map fun k => Float.log (lik (f81P μ π) π (tipVec seqs k) t)).foldr
    (· + ·) 0

def piVec (p : List Float) : Fin 4 → Float := fun a => p.getD a.1 0

/-! ### The fixed suite -/

def trees : List (String × String) := [
  ("three", "((A:1.0,B:1.0):0.5,C:1.5);"),
  ("four", "((A:0.3,B:0.3):0.9,(C:0.7,D:0.7):0.5);"),
  ("five", "(((A:0.2,B:0.2):0.3,C:0.5):0.6,(D:0.4,E:0.4):0.7);")]

def alignments : List (String × List (String × String)) := [
  ("three", [("A", "ACGTAC"), ("B", "ACGTTC"), ("C", "AGGTAA")]),
  ("four", [("A", "ACGTAC"), ("B", "ACGTTC"), ("C", "AGGTAA"), ("D", "TGGTAA")]),
  ("five", [("A", "ACGTAC"), ("B", "ACGTTC"), ("C", "AGGTAA"), ("D", "TGGTAA"), ("E", "TGCTAA")])]

def entry (dist binding : String) (args : List (String × String)) (treeName newick : String)
    (theorem_ : String) (v : Float) : String :=
  "  {\"distribution\": " ++ jstr dist ++ ", \"binding\": " ++ jstr binding ++
    ", \"arguments\": {" ++
    ", ".intercalate (args.map fun (k, x) => jstr k ++ ": " ++ x) ++ "}, \"tree\": " ++
    jstr treeName ++ ", \"newick\": " ++ jstr newick ++ ", \"theorem\": " ++ jstr theorem_ ++
    ", \"logDensity\": " ++ num v ++ "}"

def suite : List String := Id.run do
  let mut out := []
  for (name, nw) in trees do
    let some t := parseNewick nw | continue
    for b in [0.5, 2.0] do
      out := out ++ [entry "phylospec.distributions.tree.Yule" "PhyloLean.Spec.yule"
        [("birthRate", num b)] name nw
        "PhyloLean.HTree.yule_dens_eq" (logYule b t)]
    for θ in [0.7, 1.5] do
      out := out ++ [entry "phylospec.distributions.tree.Coalescent" "PhyloLean.Spec.coalescent"
        [("populationSize", num θ)] name nw "PhyloLean.HTree.coalescent_dens_eq" (logCoalescent θ t)]
    for (b, d, ρ) in [(2.0, 0.5, 0.5), (1.5, 1.5, 1.0), (1.0, 0.0, 1.0)] do
      out := out ++ [entry "phylospec.distributions.tree.BirthDeath"
        "PhyloLean.Spec.birthDeathRootAge"
        [("birthRate", num b), ("deathRate", num d), ("samplingProbability", num ρ),
          ("rootAge", num (height t))]
        name nw "PhyloLean.HTree.rootDens_bdDepth_eq" (logBDRoot b d ρ t)]
    let seqs := (alignments.lookup name).getD []
    for (μ, p) in [((4.0 / 3.0 : Float), [0.25, 0.25, 0.25, 0.25]),
        (1.0 / (1.0 - (0.01 + 0.04 + 0.09 + 0.16)), [0.1, 0.2, 0.3, 0.4])] do
      out := out ++ [entry "phylospec.distributions.sequence.PhyloCTMC"
        "PhyloLean.Spec.phyloCTMC"
        [("qMatrix", jstr ("f81(mu=" ++ num μ ++ ", pi=" ++ toString p ++ ")")),
          ("alignment", jstr (toString seqs))]
        name nw "PhyloLean.HTree.likelihood_f81_eq" (logF81 μ (piVec p) seqs t)]
  return out


def main (args : List String) : IO UInt32 := do
  let fl (s : String) : Float := (strToFloat s.toList).getD (0.0 / 0.0)
  match args with
  | [] =>
    IO.println ("[\n" ++ ",\n".intercalate suite ++ "\n]")
    return 0
  | ["yule", b, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    IO.println (num (logYule (fl b) t)); return 0
  | ["coalescent", θ, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    IO.println (num (logCoalescent (fl θ) t)); return 0
  | ["birthDeathRootAge", b, d, ρ, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    IO.println (num (logBDRoot (fl b) (fl d) (fl ρ) t)); return 0
  | ["f81", μ, p, nw, s] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    let seqs := (s.splitOn ",").filterMap fun kv => match kv.splitOn "=" with
      | [k, v] => some (k, v)
      | _ => none
    IO.println (num (logF81 (fl μ) (piVec ((p.splitOn ",").map fl)) seqs t)); return 0
  | _ =>
    IO.eprintln "usage: phylospec-ref [yule b newick | coalescent θ newick | birthDeathRootAge b d ρ newick | f81 μ πA,πC,πG,πT newick A=ACGT,B=...]"
    return 1
