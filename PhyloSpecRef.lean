import PhyloLean.Exec.Density
import PhyloLean.Exec.CompletionStable
import PhyloLean.Exec.FBD
import PhyloLean.Exec.FBDStable
import PhyloLean.Exec.FBDTaxaLaw
import PhyloLean.Exec.BDTaxaLaw
import PhyloLean.Exec.BDStable
import PhyloLean.Exec.ArrivalsTaxa
import PhyloLean.Exec.PoissonTaxa
import PhyloLean.Exec.FBDTaxaCount
import PhyloLean.Exec.Newick
import PhyloLean.Exec.MSC
import PhyloLean.Exec.EpochFBD
import PhyloLean.Exec.EpochFBDAges
import PhyloLean.Exec.EpochFBDStable
import PhyloLean.Exec.EpochBD
import PhyloLean.Exec.EpochTaxaLaw
import PhyloLean.Exec.Diversified

/-!
# `phylospec-ref`: reference log-densities for engine tests

    lake exe phylospec-ref                       -- the fixed suite, as JSON
    lake exe phylospec-ref yule <b> <newick>
    lake exe phylospec-ref coalescent <θ> <newick>              -- the tip ages read off the tree
    lake exe phylospec-ref exponentialCoalescent <N₀> <g> <newick>
    lake exe phylospec-ref expansionCoalescent <N₀> <g> <N_A> <newick>
    lake exe phylospec-ref logisticCoalescent <t₅₀> <K> <g> <newick>
    lake exe phylospec-ref exponentialPlateauCoalescent <N_C> <g> <x> [<N_A>] <newick>
    lake exe phylospec-ref classicSkylineCoalescent <θ0,θ1,…> <g0,g1,…> <newick>
    lake exe phylospec-ref skylineCoalescent <θ0,θ1,…> <c0,…> <newick>
    lake exe phylospec-ref multispeciesCoalescent <N0,N1,…> <species newick> <tip=species,…> <newick>  -- the sizes in the order of the clades of the species tree, the root last
    lake exe phylospec-ref birthDeath <b> <d> <ρ> <newick>
    lake exe phylospec-ref birthDeathRootAge <b> <d> <ρ> <newick>
    lake exe phylospec-ref birthDeathDiversified <b> <d> <m> <newick>                      -- m species at the present, the taxa one from each clade that the oldest branchings cut; birthDeathDiversifiedRootAge likewise
    lake exe phylospec-ref birthDeathDiversifiedOrigin <b> <d> <m> <T> <newick>            -- the same given the origin
    lake exe phylospec-ref fbdOriginAges <λ> <μ> <ψ> <ρ> <T> <newick>  -- a sampled ancestor: a leaf on a branch of length 0
    lake exe phylospec-ref fbdRootAges <λ> <μ> <ψ> <ρ> <newick>        -- PhyloSpec's FossilizedBirthDeath, the root age the height
    lake exe phylospec-ref epochFbdOriginAges <λ0,λ1,…> <μ0,…> <ψ0,…> <c1,…|-> <ρ> <T> <newick>  -- rates by epoch, from the present backwards; the change times; a sampling rate may be 0 in an epoch with no fossil
    lake exe phylospec-ref epochFbdRootAges <λ0,λ1,…> <μ0,…> <ψ0,…> <c1,…|-> <ρ> <newick>
    lake exe phylospec-ref epochFbdAges <λ0,λ1,…> <μ0,…> <ψ0,…> <c1,…|-> <ρ> <newick>      -- the same with the origin integrated out
    lake exe phylospec-ref epochBirthDeath <λ0,λ1,…> <μ0,…> <c1,…|-> <ρ> <newick>          -- the birth-death prior with rates by epoch, the taxa at the present; epochBirthDeathRootAge likewise
    lake exe phylospec-ref fbdAges <λ> <μ> <ψ> <ρ> <newick>            -- PhyloSpec's FossilizedBirthDeath without a root age
    lake exe phylospec-ref fbdTaxa <λ> <μ> <ψ> <ρ> <newick>            -- the numbers of extant and fossil taxa given, the fossil ages random; the origin integrated out
    lake exe phylospec-ref fbdTaxaNorm <λ> <μ> <ψ> <ρ> <r> <k> <m>     -- log Z_{k,m}, k fossils, m extant samples, removal probability r
    lake exe phylospec-ref f81 <μ> <π_A,π_C,π_G,π_T> <newick> <seqs>   -- seqs: A=ACGT,B=ACGA,...
    lake exe phylospec-ref hky <κ> <π_A,π_C,π_G,π_T> <newick> <seqs>   -- PhyloSpec's hky(kappa, baseFrequencies); k80(kappa) at equal frequencies, jc69() at κ = 1 besides

The programs of `PhyloLean/Exec/Density.lean` over `Float`. Over `ℝ` they are proved equal to the
logarithms of the library's densities (`PhyloLean/Exec/DensityCorrect.lean`), or to enclose them (the
coalescent at a negative growth rate), on a well-formed tree on all the taxa with distinct positive
node heights:

Each entry names the PhyloSpec distribution and the Lean definition (`binding`) whose density it is.
The trees of the suite have 3, 4, 5, 10, 30 and 100 taxa, the last three sizes grown by a fixed rule
(`grownTree`).

**The space.** `logDensity` is the reference log-density: the log of the density on labelled
unoriented time-trees, the space of the binding, the one a tree prior is stated on and has mass one
on. For the tree priors that have an oriented form (`Spec/Oriented.lean`), `logDensityOriented` is
the log-density of the same law carried to labelled oriented trees with its orientation drawn
uniformly, the form in which it is compared with a model that is oriented in itself:
`logDensity - (n - 1) log 2` (`PSDistribution.oriented_dens`), the density of `orientedBinding`
(for `birthDeathRootAge`, the theorem that writes the oriented law out,
`orientLaw_birthDeathRootAge`: the density of the heights below the root on each oriented ranked
tree). Single cases of the tree priors print both. `PhyloCTMC` is a law on alignments, with no tree
space.

| Program | Theorem | PhyloSpec |
|---|---|---|
| `logYule` | `yule_dens_eq` | `Yule(birthRate, taxa)`, the density on tree space |
| `logCoalescent` | `coalescent_dens_eq` | `Coalescent(populationSize, taxa)`, taxa at the present |
| `logCoalescentDated` | `coalescent_dated_dens_eq` (`Exec/DatedCorrect.lean`) | `Coalescent(populationSize, taxa)`, the sampling ages of the taxa the heights of the leaves |
| `logExponentialCoalescent` | `exponentialCoalescent_dens_eq` (`Exec/PopCorrect.lean`) | `Coalescent(exponentialPopulationFunction(populationSize, growthRate), taxa)` at a growth rate `≥ 0`, dated tips included |
| `logExponentialCoalescentNegS` (`Exec/CompletionStable.lean`) | `exponentialCoalescent_dens_mem_of_neg` (`Exec/CompletionStableCorrect.lean`) | the same at a growth rate `< 0`, where the coalescent need not complete: the density divided by the probability `Z` that it does (`completionProb`, `popNorm_eq_completionProb`). **Trees of any size.** What is proved is an enclosure, not an equality: the program returns `v` and `δ`, and the log-density is in `[v - e^δ, v]`; `e^δ` is below `1e-15` unless the command says otherwise. `Z` is computed by uniformisation, on the logs of nonnegative numbers (against exact arithmetic `log Z` agrees to `2e-13` with up to 1000 taxa at the present) |
| `logExpansionCoalescent` | `exponentialAsymCoalescent_dens_eq` (`Exec/PopCorrect.lean`) | Expansion, exponential growth from an ancestral size as in GENIE and BEAST X: `Coalescent(exponentialPopulationFunction(populationSize, growthRate, ancestralPopulationSize), taxa)` at a growth rate `≥ 0`, dated tips included |
| `logLogisticCoalescent` | `logisticCoalescent_dens_eq` (`Exec/PopCorrect.lean`) | `Coalescent(logisticPopulationFunction(inflectionAge, carryingCapacity, growthRate), taxa)`, every growth rate, dated tips included |
| `logExponentialPlateauCoalescent`, `logExponentialPlateauAsymCoalescent` | `exponentialPlateauCoalescent_dens_eq`, `exponentialPlateauAsymCoalescent_dens_eq` (`Exec/PopCorrect.lean`) | PhyloSpec's `Coalescent(expansionPopulationFunction(populationSize, growthRate, transitionAge[, ancestralPopulationSize]), taxa)`, exponential growth and then a plateau, at a growth rate `≥ 0`, dated tips included |
| `logClassicSkylineCoalescent` | `classicSkylineCoalescent_dens_eq` (`Exec/PopCorrect.lean`) | `SkylineCoalescent(populationSizes, groupSizes, taxa)`, the classic skyline, dated tips included |
| `logSkylineCoalescent` | `skylineCoalescent_dens_eq` (`Exec/PopCorrect.lean`) | `SkylineCoalescent(populationSizes, changeTimes, taxa)`, dated tips included |
| `logMSC` (`Exec/MSC.lean`) | `mscDens_eq` (`Exec/MSCCorrect.lean`), `mscTree_eq_withDensity`, `multispeciesCoalescent_dens_toSTree` (`Spec/MultispeciesCoalescent.lean`) | not a PhyloSpec distribution (`phylolean.MultispeciesCoalescent`): the multispecies coalescent, the law of a gene tree in a species tree with a constant population size on each branch (`mscTree`), dated tips included; the population sizes are read in the order of the clades of the species tree, by size and then by number, the root last; `-Infinity` for a gene tree with a coalescence below the speciation that first puts its lineages in one population |
| `logBDTaxaS` (`Exec/BDStable.lean`) | `birthDeathTaxaS_dens_eq` (`Exec/BDStableCorrect.lean`) | `BirthDeath(birthRate, deathRate, samplingProbability, taxa)`, conditioned on the number of taxa only, for every rate (`d ≥ b` included). It is `logBDTaxa` (`Exec/Density.lean`, `birthDeathTaxa_dens_eq`) written with no cancellation, so that it keeps its digits at a death rate near the birth rate; over `ℝ` the two are equal (`logBDTaxaS_eq`) |
| `logBDRootS` (`Exec/BDStable.lean`) | `rootDens_bdDepthS_eq` (`Exec/BDStableCorrect.lean`) | `BirthDeath(birthRate, deathRate, samplingProbability, rootAge)`: the density of the heights below the root, the root age the root height |
| `lik` with `f81P` | `likelihood_f81_eq` | `PhyloCTMC(tree, qMatrix)` with the rate matrix `μ (Π - I)`, one site; the log-likelihood is the sum over sites |
| `lik` with `hkyP` | `likelihood_hky_eq` | `PhyloCTMC(tree, hky(kappa, baseFrequencies))`, the HKY matrix scaled to one expected substitution per unit of time, for frequencies with purines and pyrimidines both present; `PhyloCTMC(tree, k80(kappa))` is the case of equal frequencies and `PhyloCTMC(tree, jc69())` that of `κ = 1` besides; one site |
| `logEpochBDTaxa`, `logEpochBDRoot`, `logEpochBDOrigin` (`Exec/EpochBD.lean`) | `epochBdTaxaDens_eq`, `epochBdRootPrior_dens_eq`, `epochBdPrior_dens_eq` (`Exec/EpochBDCorrect.lean`) | the birth-death prior with rates constant within epochs, the taxa all at the present and no sampling through time, given the taxa alone, the root age, and the origin (`epochBdTaxaPrior`, `epochBdRootPrior`, `epochBdPrior`); no PhyloSpec component |
| `logEpochFBDOriginAgesS`, `logEpochFBDRootAgesS`, `logEpochFBDAgesS` (`Exec/EpochFBDStable.lean`) | `epochFbdOriginAgesS_eq`, `epochFbdRootAgesS_eq`, `epochFbdAgesS_eq`; with a sampling rate of 0 in some epochs `epochRegFbdOriginAgesS_eq`, `epochRegFbdRootAgesS_eq`, `epochRegFbdAgesS_eq` (`Exec/EpochFBDStableTreeCorrect.lean`) | the fossilized birth-death prior with rates constant within epochs, given the taxa and their ages: with an origin (`epochSaPrior`), with a root age (`epochSaRootPrior`), and with the origin integrated out (`epochFbdAgesLaw`), the normaliser a sum over the epochs; with a sampling rate of 0 in some epochs, positive in the epoch of each fossil, `epochRegSaPrior`, `epochRegSaRootPrior`, `epochRegFbdAgesLaw`; no PhyloSpec component. Trees of any size: nothing is subtracted in the normalisers, as for `logFBDAgesS`. `logEpochFBDOriginAges`, `logEpochFBDRootAges` and `logEpochFBDAges` (`Exec/EpochFBD.lean`, `Exec/EpochFBDAges.lean`) have the same values over the real numbers and are for small trees |
| `logFBDOriginAgesS`, `logFBDRootAgesS`, `logFBDAgesS` (`Exec/FBDStable.lean`) | `fbdOriginAgesS_eq`, `fbdRootAgesS_eq`, `fbdAgesS_eq`, `fbdGivenAgesTaxa_dens_eq` (`Exec/FBDStableTreeCorrect.lean`) | PhyloSpec's `FossilizedBirthDeath(…, rootAge, taxa)` and `FossilizedBirthDeath(…, taxa)`: the fossilized birth-death prior on sampled-ancestor trees given the taxa and their sampling ages, without removal: given the origin (`saPrior`), given the root age (`saRootPrior`, the binding `fbdGivenAges`), the origin integrated out (`fbdAgesLaw`, the binding `fbdGivenAgesTaxa`). Given the origin it is not a PhyloSpec distribution (`phylolean.FossilizedBirthDeathGivenOrigin`). **The value is proved** to be the density of the law against its reference measure on labelled unoriented sampled-ancestor trees (`saRef d`; given the root age `saRootRef d R`, the trees with the root at `R`), for positive rates, `0 < ρ ≤ 1`, distinct node heights, distinct fossil ages and a sample at the present; every case is also checked numerically (`scripts/fbd_ages_check.py`). **Trees of any size**: the normaliser is a value of a polynomial of the ages, computed from the logs of its coefficients about the point where it is wanted, all positive, so nothing cancels or overflows (`Exec/FBDStable.lean`; against 60-digit arithmetic it agrees to `1e-10` at 2000 taxa) |
| `logFBDTaxaOrigin`, `logFBDTaxaRoot` (`Exec/FBDTaxaLaw.lean`) | `fbdTaxaOrigin_eq`, `fbdTaxaRoot_eq` (`Exec/FBDTaxaLawCorrect.lean`) | not a PhyloSpec distribution (CODEPhylo/phylospec#207 proposes it as `FossilizedBirthDeathTaxa`): the density of the taxa, their number and ages, given the origin and a sample, or given the root age and a sample on each side of the root (`fbdTaxaOriginLaw`, `fbdTaxaRootLaw`); the field `logTaxaDensity` of a fossilized birth-death case given the origin or the root age |
| `logEpochFBDTaxaOrigin`, `logEpochFBDTaxaRoot` (`Exec/EpochTaxaLaw.lean`) | `epochFbdTaxaOrigin_eq`, `epochFbdTaxaRoot_eq` (`Exec/EpochTaxaLawCorrect.lean`) | the density of the taxa with rates by epoch, given the origin and a sample, or given the root age and a sample on each side of the root (`epochFbdTaxaOriginLaw`, `epochFbdTaxaRootLaw`); the field `logTaxaDensity` of a fossilized birth-death case with rates by epoch |
| `logEpochBDTaxaOrigin`, `logEpochBDTaxaRoot` (`Exec/EpochTaxaLaw.lean`) | `epochBdTaxaOrigin_eq`, `epochBdTaxaRoot_eq` (`Exec/EpochTaxaLawCorrect.lean`) | the probability of the number of taxa with rates by epoch, the taxa all at the present, given the origin and a sampled tip, or given the root age and a sampled tip on each side of the root (`epochBdTaxaOriginLaw`, `epochBdTaxaRootAgeLaw`); the field `logTaxaDensity` of a birth-death case with rates by epoch |
| `logBDOriginS`, `logBDTaxaOriginS`, `logBDTaxaRootS` (`Exec/BDStable.lean`) | `birthDeathOriginS_dens_eq`, `bdTaxaOriginS_eq`, `bdTaxaRootS_eq` (`Exec/BDStableCorrect.lean`), `bdTaxaOriginLaw_singleton`, `bdTaxaRootAgeLaw_singleton` | not a PhyloSpec distribution (`phylolean.BirthDeathGivenOrigin`): the birth-death prior given the origin and the number of taxa, and as `logTaxaDensity` the probability of that number given the origin and a sampled tip |
| `logBDDivTaxaS`, `logBDDivRootS`, `logBDDivOriginS` (`Exec/Diversified.lean`) | `bdDivTaxaDens_eq`, `bdDivRootDens_eq`, `bdDivDens_eq` (`Exec/DiversifiedCorrect.lean`) | not a PhyloSpec distribution (`phylolean.BirthDeathDiversified`, `…GivenRootAge`, `…GivenOrigin`): the birth-death prior under diversified sampling, `extantSpecies` species at the present of which the taxa are one from each of the clades that the oldest branchings cut, given that number and the taxa alone, the root age, and the origin (`bdDivTaxaPrior`, `bdDivRootPrior`, `bdDivPrior`), for every rate; with as many species as taxa the birth-death prior at sampling probability 1 |
| `logArrivalsTaxa`, `logPreferentialArrivals` (`Exec/ArrivalsTaxa.lean`) | `arrivalsTaxa_eq`, `preferentialArrivals_eq` (`Exec/ArrivalsTaxaCorrect.lean`) | not a PhyloSpec distribution (`phylolean.PreferentialArrivalsTaxa`): the arrivals taxa law (`arrivalsTaxaLaw`), a law of the ages of the taxa and not of the tree, with the preferential-sampling intensity `e^{β₀} N(t)^{β₁}` on a skyline; `logDensity` is the log-density of the ages of the tips |
| `logPoissonTaxa`, `logPreferentialPoisson` (`Exec/PoissonTaxa.lean`) | `poissonTaxa_eq`, `preferentialPoisson_eq`, `sampMass_rate` (`Exec/PoissonTaxaCorrect.lean`) | not a PhyloSpec distribution (`phylolean.PreferentialPoissonTaxa`): the Poisson taxa law (`poissonTaxaLaw`) on the window `[0, window]`, a law of the number of taxa and their ages and not of the tree, with the preferential-sampling intensity on a skyline; on the trees with dated taxa, at the window that ends at the oldest taxon and at one half longer |
| `logPoissonOriginTaxa`, `logPreferentialPoissonOrigin` (`Exec/PoissonTaxa.lean`) | `poissonOriginTaxa_eq`, `preferentialPoissonOrigin_eq` (`Exec/PoissonTaxaCorrect.lean`) | not a PhyloSpec distribution (`phylolean.PreferentialPoissonOriginTaxa`): the Poisson taxa law given a taxon at the origin (`poissonOriginLaw`) on the window `[0, window]`, the youngest taxon at the age 0 and the others a Poisson process; at the window that ends at the oldest taxon its density is that of the arrivals taxa law |
| `logFBDTaxaDens`, `logFossNorm` (`Exec/FBDTaxaCount.lean`) | `fbdTaxaDens_eq` (`Exec/FBDTaxaCountTreeCorrect.lean`), `logFossNorm_eq` (`Exec/FBDTaxaCountCorrect.lean`) | not a PhyloSpec distribution (`phylolean.FossilizedBirthDeathGivenTaxa`): the fossilized birth-death law given the extant and the fossil taxa, the fossil ages random and the origin integrated out (`fbdGivenTaxaLaw`), without removal, a density in the tree and the fossil ages jointly. **The value is proved** to be that density, for positive rates, `0 < ρ ≤ 1`, two or more taxa, distinct node heights and a sample at the present; its normaliser, for any removal probability, to be `Z_{k,m} = ∫₀^∞ P_T(k fossils, m extant samples) dT`. The normaliser is a coefficient of a power series, computed by recurrences on the logs of nonnegative numbers, at the cost `O(k²)` |

Not verified: this file (the Newick reader, the parsing of numbers and sequences, the sum of the
logs over sites) and floating point rounding. The heights are read from the branch lengths with the
tip farthest from the root at `0`. Single cases check that the tree meets the theorems' hypotheses
(`checkTree`: distinct tips, each child strictly below its parent, distinct node heights, and, for
the coalescent, tip ages `≥ 0`) and refuse it otherwise. `μ (Π - I)` is the library's equal-input matrix,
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

def numList (xs : List Float) : String := "[" ++ ", ".intercalate (xs.map num) ++ "]"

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

def logHKY (κ : Float) (π : Fin 4 → Float) (seqs : List (String × String))
    (t : HTree Float String) : Float :=
  ((List.range (numSites seqs)).map fun k => Float.log (lik (hkyP κ π) π (tipVec seqs k) t)).foldr
    (· + ·) 0

/-- Why the tree does not meet the hypotheses of the theorems, if it does not: the tips are
distinct, each child is strictly below its parent, and the node heights are distinct. -/
def checkTree (t : HTree Float String) : Option String :=
  let rec below : HTree Float String → Option String
    | .leaf _ _ => none
    | .node h l r =>
      if !(l.height < h && r.height < h) then
        some s!"a child is not strictly below its parent at height {h}"
      else (below l).orElse fun _ => below r
  let tips := t.tips
  if tips.eraseDups.length != tips.length then some "a tip occurs twice"
  else match below t with
    | some e => some e
    | none =>
      let hs := nodeHeights t
      if (hs.eraseDups).length != hs.length then some "two nodes have the same height"
      else none

/-- Why the tree is refused by a program whose theorem has every tip at the present, if it is:
`checkTree`, or a tip above `10⁻⁹` of the root height (the reader puts the farthest tip at `0`). -/
def checkContemporaneous (t : HTree Float String) : Option String :=
  (checkTree t).orElse fun _ =>
    if (leafHeights t).any (· > 1e-9 * t.height) then
      some "the tips are not all at the present (the tree is not ultrametric); this program has \
        no dated tips"
    else none

/-- The tips within `10⁻¹²` of the root height from `0` put at `0`: the reader gets the heights
from sums of branch lengths, and a sample at the present must have the age `0` exactly. -/
def snapTips (t : HTree Float String) : HTree Float String :=
  let ε := 1e-12 * t.height
  let rec go : HTree Float String → HTree Float String
    | .leaf i u => .leaf i (if u.abs < ε then 0 else u)
    | .node h l r => .node h (go l) (go r)
  go t

/-- Why the sampled-ancestor tree does not meet the hypotheses of the fossilized birth-death
programs, if it does not: the tips are distinct; an internal child is strictly below its parent and
a leaf at or below it; at most one child of a node is a leaf on a branch of length zero (a sampled
ancestor); the node heights are distinct; the ages are `≥ 0`, the fossil ages distinct, and a
sample is at the present. With `root`, the root is a branching. -/
def checkSATree (root : Bool) (t : HTree Float String) : Option String :=
  let isLeaf : HTree Float String → Bool
    | .leaf _ _ => true
    | .node _ _ _ => false
  let rec legal : HTree Float String → Option String
    | .leaf _ _ => none
    | .node h l r =>
      if !(l.height ≤ h && r.height ≤ h) then some s!"a child is above its parent at height {h}"
      else if (!isLeaf l && l.height == h) || (!isLeaf r && r.height == h) then
        some s!"an internal branch has length zero at height {h}"
      else if l.height == h && r.height == h then
        some s!"both children of the node at height {h} are on branches of length zero"
      else (legal l).orElse fun _ => legal r
  let tips := t.tips
  let ages := leafHeights t
  let fossils := ages.filter (· != 0)
  let hs := nodeHeights t
  if tips.eraseDups.length != tips.length then some "a tip occurs twice"
  else if let some e := legal t then some e
  else if hs.eraseDups.length != hs.length then some "two nodes have the same height"
  else if ages.any (· < 0) then some "a sampling age is negative"
  else if fossils.eraseDups.length != fossils.length then some "two fossils have the same age"
  else if !(ages.any (· == 0)) then some "no sample is at the present"
  else if root && ancestorCount t != 0 && (branchHeights t).head? != some t.height then
    some "the root is a sampled ancestor; given the root age it is a branching"
  else if root && isLeaf t then some "the tree is a single tip"
  else none

/-- The sampling ages of the tips, as `A=0.5, B=0.0, …`. -/
def agesString (t : HTree Float String) : String :=
  let rec go : HTree Float String → List String
    | .leaf i u => [i ++ "=" ++ num u]
    | .node _ l r => go l ++ go r
  ", ".intercalate (go t)

/-! ### The fixed suite -/

def trees : List (String × String) := [
  ("three", "((A:1.0,B:1.0):0.5,C:1.5);"),
  ("four", "((A:0.3,B:0.3):0.9,(C:0.7,D:0.7):0.5);"),
  ("five", "(((A:0.2,B:0.2):0.3,C:0.5):0.6,(D:0.4,E:0.4):0.7);"),
  ("two", "(A:0.8,B:0.8);"),
  ("ladder6", "(((((A:0.1,B:0.1):0.2,C:0.3):0.3,D:0.6):0.4,E:1.0):0.5,F:1.5);"),
  ("balanced8", "(((A:0.2,B:0.2):0.5,(C:0.4,D:0.4):0.3):0.6,((E:0.1,F:0.1):0.8,(G:0.6,H:0.6):0.3):0.4);")]

/-- Trees with serially sampled tips: the issue's case (ages `0, 0.5, 0.5`), trees on four and
five taxa with tips sampled after unrelated coalescences, two taxa, and six taxa of which three
have the same age `0.375` (`tied6`, its lengths multiples of `1/8` so that the ages are equal
exactly). -/
def datedTrees : List (String × String) := [
  ("dated3", "((A:1.0,B:0.5):0.5,C:1.0);"),
  ("dated4", "((A:0.4,B:0.9):0.6,(C:0.3,D:0.5):0.4);"),
  ("dated5", "(((A:0.2,B:0.5):0.3,C:0.4):0.6,(D:0.3,E:1.4):0.2);"),
  ("dated2", "(A:1.0,B:0.4);"),
  ("tied6", "(((A:0.25,B:0.25):0.5,(C:0.25,D:0.25):0.125):0.625,(E:0.875,F:0.375):0.125);")]

/-- Sampled-ancestor trees, a sampled ancestor a leaf on a branch of length zero: a fossil tip
(`fossil3`, `fossil4`, `fossil5`); a sampled ancestor on a tip's lineage (`sa3`); one sample at the present with a
sampled ancestor and two fossil tips (`sa4`); two sampled ancestors, one above a branching
(`sa5`); and the root a sampled ancestor (`saRoot3`, for the laws given the origin only). -/
def saTrees : List (String × String) := [
  ("fossil3", "((A:1.0,B:0.4):0.5,C:1.5);"),
  ("fossil4", "(((A:0.5,B:0.3):0.4,C:0.9):0.6,D:0.7);"),
  ("fossil5", "(((A:0.3,B:0.3):0.4,C:0.2):0.5,(D:0.6,E:0.4):0.2);"),
  ("sa3", "((A:0.6,B:0.0):0.9,C:1.5);"),
  ("sa4", "(((A:0.5,B:0.0):0.4,C:0.2):0.6,D:0.3);"),
  ("sa5", "(((A:0.3,B:0.3):0.4,C:0.0):0.5,(D:0.5,E:0.0):0.2);"),
  ("saRoot3", "((A:0.7,B:0.7):0.5,C:0.0);")]

def alignments : List (String × List (String × String)) := [
  ("three", [("A", "ACGTAC"), ("B", "ACGTTC"), ("C", "AGGTAA")]),
  ("four", [("A", "ACGTAC"), ("B", "ACGTTC"), ("C", "AGGTAA"), ("D", "TGGTAA")]),
  ("five", [("A", "ACGTAC"), ("B", "ACGTTC"), ("C", "AGGTAA"), ("D", "TGGTAA"), ("E", "TGCTAA")])]

/-- The log-density on oriented trees from the reference, the one on unoriented trees: each of the
`2 ^ (n - 1)` orientations of a tree on `n` taxa gets the same share (`PSDistribution.oriented_dens`, and
`orientLaw_rootIidPrior` for the laws conditioned on the root age). -/
def orientedLog (t : HTree Float String) (v : Float) : Float :=
  v - (leafCount t - 1).toFloat * Float.log 2

/-- An entry of the suite. `v` is the reference log-density, on unoriented trees. `oriented`, for a
tree prior with an oriented form: the log-density of the law carried to oriented trees and the Lean
definition whose density it is. `norm`, for a fossilized birth-death law:
the log of its normaliser, the mass of the labelled unoriented trees with the given ages, or with the
fossil ages integrated out; for the coalescent with exponential growth at a negative rate, the log of
the probability `Z` that the coalescent completes, by which the density is divided. `taxaLaw`, for a
birth-death or fossilized birth-death law given the origin or the root age, with constant rates or
rates by epoch: the log-density of the taxa of the tree, their number and ages, under the law of the
taxa given a sample (on each side of the root, given the root age), the Lean definition of that law
and the theorem for the value; `logDensity` plus it is the log-density of the tree and the taxa
jointly. -/
def entry (dist binding : String) (args : List (String × String)) (treeName newick : String)
    (theorem_ : String) (v : Float) (oriented : Option (Float × String) := none)
    (norm : Option Float := none) (taxaLaw : Option (Float × String × String) := none) : String :=
  "  {\"distribution\": " ++ jstr dist ++ ", \"binding\": " ++ jstr binding ++
    ", \"arguments\": {" ++
    ", ".intercalate (args.map fun (k, x) => jstr k ++ ": " ++ x) ++ "}, \"tree\": " ++
    jstr treeName ++ ", \"newick\": " ++ jstr newick ++ ", \"theorem\": " ++ jstr theorem_ ++
    ", \"logDensity\": " ++ num v ++
    (match oriented with
      | some (w, b) => ", \"logDensityOriented\": " ++ num w ++ ", \"orientedBinding\": " ++ jstr b
      | none => "") ++
    (match norm with
      | some z => ", \"logNormaliser\": " ++ num z
      | none => "") ++
    (match taxaLaw with
      | some (z, b, th) => ", \"logTaxaDensity\": " ++ num z ++ ", \"taxaBinding\": " ++ jstr b ++
          ", \"taxaTheorem\": " ++ jstr th
      | none => "") ++ "}"

/-- A tree of the suite. `dated`: its sampling ages are an argument (`taxa`) of the coalescent cases. -/
structure SuiteTree where
  name : String
  newick : String
  t : HTree Float String
  dated : Bool := false

namespace SuiteTree

def read (dated : Bool) (x : String × String) : Option SuiteTree :=
  (parseNewick x.2).map fun t => ⟨x.1, x.2, t, dated⟩

/-- A sampled-ancestor tree: the samples at the present put at age `0` exactly. -/
def readSA (x : String × String) : Option SuiteTree :=
  (parseNewick x.2).map fun t => ⟨x.1, x.2, snapTips t, true⟩

variable (s : SuiteTree)

def taxa : List (String × String) := if s.dated then [("taxa", jstr (agesString s.t))] else []

def yule (b : Float) : String :=
  let v := logYule b s.t
  entry "phylospec.distributions.tree.Yule" "PhyloLean.Spec.yule" [("birthRate", num b)] s.name
    s.newick "PhyloLean.HTree.yule_dens_eq" v (some (orientedLog s.t v, "PhyloLean.Spec.yuleOriented"))

def coalescent (θ : Float) : String :=
  let v := if s.dated then logCoalescentDated θ s.t else logCoalescent θ s.t
  entry "phylospec.distributions.tree.Coalescent" "PhyloLean.Spec.coalescent"
    ([("populationSize", num θ)] ++ s.taxa) s.name s.newick
    (if s.dated then "PhyloLean.HTree.coalescent_dated_dens_eq" else "PhyloLean.HTree.coalescent_dens_eq")
    v (some (orientedLog s.t v, "PhyloLean.Spec.coalescentOriented"))

def birthDeathTaxa : Float × Float × Float → String := fun (b, d, ρ) =>
  let v := logBDTaxaS b d ρ s.t
  entry "phylospec.distributions.tree.BirthDeath" "PhyloLean.Spec.birthDeathTaxa"
    [("birthRate", num b), ("deathRate", num d), ("samplingProbability", num ρ)] s.name s.newick
    "PhyloLean.HTree.birthDeathTaxaS_dens_eq" v
    (some (orientedLog s.t v, "PhyloLean.Spec.birthDeathTaxaOriented"))

def birthDeathRootAge : Float × Float × Float → String := fun (b, d, ρ) =>
  let v := logBDRootS b d ρ s.t
  entry "phylospec.distributions.tree.BirthDeath" "PhyloLean.Spec.birthDeathRootAge"
    [("birthRate", num b), ("deathRate", num d), ("samplingProbability", num ρ),
      ("rootAge", num (height s.t))] s.name s.newick
    "PhyloLean.HTree.rootDens_bdDepthS_eq" v
    (some (orientedLog s.t v, "PhyloLean.Spec.orientLaw_birthDeathRootAge"))
    none
    (some (logBDTaxaRootS b d ρ (height s.t) s.t, "PhyloLean.bdTaxaRootAgeLaw",
      "PhyloLean.HTree.bdTaxaRootS_eq"))

/-- The birth-death prior given the origin and the number of taxa, the origin `1.5` times the
height of the tree, with the probability of that number of taxa given the origin and a sampled
tip. Not a PhyloSpec distribution: PhyloSpec's `BirthDeath` is given the taxa alone or the root
age. -/
def birthDeathOrigin : Float × Float × Float → String := fun (b, d, ρ) =>
  let T := 1.5 * height s.t
  let v := logBDOriginS b d ρ T s.t
  entry "phylolean.BirthDeathGivenOrigin" "PhyloLean.Spec.birthDeathOrigin"
    [("birthRate", num b), ("deathRate", num d), ("samplingProbability", num ρ),
      ("origin", num T)] s.name s.newick
    "PhyloLean.HTree.birthDeathOriginS_dens_eq" v
    (some (orientedLog s.t v, "PhyloLean.Spec.birthDeathOriginOriented"))
    none
    (some (logBDTaxaOriginS b d ρ T s.t, "PhyloLean.bdTaxaOriginLaw",
      "PhyloLean.HTree.bdTaxaOriginS_eq"))

/-- The birth-death priors with rates by epoch, the taxa all at the present and no sampling through
time: given the taxa alone (the origin integrated out), the root age, and the origin, `1.5` times
the height of the tree. The rates are from the present backwards, and a change time belongs to the
older epoch. Not PhyloSpec distributions. -/
def epochBirthDeath : List Float × List Float × List Float × Float → List String :=
  fun (ls, ms, cs, ρ) =>
  let ps := ls.map fun _ => (0.0 : Float)
  let rates := [("speciationRates", numList ls), ("extinctionRates", numList ms),
    ("changeTimes", numList cs), ("samplingProbability", num ρ)]
  let T := 1.5 * height s.t
  let v := logEpochBDTaxa ls ms ps cs ρ s.t
  let w := logEpochBDRoot ls ms ps cs ρ s.t
  let x := logEpochBDOrigin ls ms ps cs ρ T s.t
  [entry "phylolean.BirthDeathEpochs" "PhyloLean.epochBdTaxaPrior" rates s.name s.newick
      "PhyloLean.HTree.epochBdTaxaDens_eq" v
      (some (orientedLog s.t v, "PhyloLean.OrientedSATree.orientLaw_epochBdTaxaPrior")),
    entry "phylolean.BirthDeathEpochsGivenRootAge" "PhyloLean.epochBdRootPrior"
      (rates ++ [("rootAge", num (height s.t))]) s.name s.newick
      "PhyloLean.HTree.epochBdRootPrior_dens_eq" w
      (some (orientedLog s.t w, "PhyloLean.OrientedSATree.map_forget_orientLaw_epochBdRootPrior"))
      none
      (some (logEpochBDTaxaRoot ls ms cs ρ s.t, "PhyloLean.epochBdTaxaRootAgeLaw",
        "PhyloLean.HTree.epochBdTaxaRoot_eq")),
    entry "phylolean.BirthDeathEpochsGivenOrigin" "PhyloLean.epochBdPrior"
      (rates ++ [("origin", num T)]) s.name s.newick
      "PhyloLean.HTree.epochBdPrior_dens_eq" x
      (some (orientedLog s.t x, "PhyloLean.OrientedSATree.orientLaw_epochBdPrior"))
      none
      (some (logEpochBDTaxaOrigin ls ms cs ρ T s.t, "PhyloLean.epochBdTaxaOriginLaw",
        "PhyloLean.HTree.epochBdTaxaOrigin_eq"))]

/-- The birth-death priors under diversified sampling, `m` species at the present: given `m` and the
taxa alone (the origin integrated out), the root age, and the origin, `1.5` times the height of the
tree. Not PhyloSpec distributions. -/
def diversified : Nat × Float × Float → List String := fun (m, b, d) =>
  let args := [("birthRate", num b), ("deathRate", num d), ("extantSpecies", toString m)]
  let T := 1.5 * height s.t
  let v := logBDDivTaxaS b d m s.t
  let w := logBDDivRootS b d m s.t
  let x := logBDDivOriginS b d m T s.t
  [entry "phylolean.BirthDeathDiversified" "PhyloLean.bdDivTaxaPrior" args s.name s.newick
      "PhyloLean.HTree.bdDivTaxaDens_eq" v
      (some (orientedLog s.t v, "PhyloLean.OrientedSATree.orientLaw_bdDivTaxaPrior")),
    entry "phylolean.BirthDeathDiversifiedGivenRootAge" "PhyloLean.bdDivRootPrior"
      (args ++ [("rootAge", num (height s.t))]) s.name s.newick
      "PhyloLean.HTree.bdDivRootDens_eq" w
      (some (orientedLog s.t w, "PhyloLean.OrientedSATree.orientLaw_bdDivRootPrior")),
    entry "phylolean.BirthDeathDiversifiedGivenOrigin" "PhyloLean.bdDivPrior"
      (args ++ [("origin", num T)]) s.name s.newick
      "PhyloLean.HTree.bdDivDens_eq" x
      (some (orientedLog s.t x, "PhyloLean.OrientedSATree.orientLaw_bdDivPrior"))]

def phyloCTMC (seqs : List (String × String)) : Float × List Float → String := fun (μ, p) =>
  entry "phylospec.distributions.sequence.PhyloCTMC" "PhyloLean.Spec.phyloCTMC"
    [("qMatrix", jstr ("f81(mu=" ++ num μ ++ ", pi=" ++ toString p ++ ")")),
      ("alignment", jstr (toString seqs))]
    s.name s.newick "PhyloLean.HTree.likelihood_f81_eq" (logF81 μ (piVec p) seqs s.t)

/-- `PhyloCTMC` with PhyloSpec's `hky(kappa, baseFrequencies)`, written as `k80(kappa)` at equal
frequencies and as `jc69()` at `κ = 1` besides. -/
def phyloCTMCHKY (seqs : List (String × String)) : Float × List Float → String := fun (κ, p) =>
  let (q, binding) := if p == [0.25, 0.25, 0.25, 0.25] then
      (if κ == 1.0 then ("jc69()", "PhyloLean.Spec.phyloCTMCJC69")
        else ("k80(kappa=" ++ num κ ++ ")", "PhyloLean.Spec.phyloCTMCK80"))
    else ("hky(kappa=" ++ num κ ++ ", pi=" ++ toString p ++ ")", "PhyloLean.Spec.phyloCTMCHKY")
  entry "phylospec.distributions.sequence.PhyloCTMC" binding
    [("qMatrix", jstr q), ("alignment", jstr (toString seqs))]
    s.name s.newick "PhyloLean.HTree.likelihood_hky_eq" (logHKY κ (piVec p) seqs s.t)

/-- The coalescent with a population function: its name and arguments, the binding, the theorem. -/
def pop (function : String) (args : List (String × Float)) (binding theorem_ : String)
    (v : Float) (norm : Option Float := none) : String :=
  entry "phylospec.distributions.tree.Coalescent" ("PhyloLean.Spec." ++ binding)
    ([("populationSize", jstr (function ++ "(" ++
      ", ".intercalate (args.map fun (k, x) => k ++ "=" ++ num x) ++ ")"))] ++ s.taxa)
    s.name s.newick ("PhyloLean.HTree." ++ theorem_) v
    (some (orientedLog s.t v, "PhyloLean.Spec.popCoalescentOriented")) norm

def exponential : Float × Float → String := fun (N₀, g) =>
  let args := [("populationSize", N₀), ("growthRate", g)]
  if g < 0 then
    s.pop "exponentialPopulationFunction" args "exponentialCoalescent"
      "exponentialCoalescent_dens_mem_of_neg"
      (((logExponentialCoalescentNegS N₀ g s.t).map (·.1)).getD (0.0 / 0.0))
      ((logCompletionNeg N₀ g s.t).map (·.1))
  else
    s.pop "exponentialPopulationFunction" args "exponentialCoalescent" "exponentialCoalescent_dens_eq"
      (logExponentialCoalescent N₀ g s.t)

def expansion : Float × Float × Float → String := fun (N₀, g, N_A) =>
  s.pop "exponentialPopulationFunction"
    [("populationSize", N₀), ("growthRate", g), ("ancestralPopulationSize", N_A)]
    "exponentialAsymCoalescent" "exponentialAsymCoalescent_dens_eq" (logExpansionCoalescent N₀ g N_A s.t)

def logistic : Float × Float × Float → String := fun (t₅₀, K, g) =>
  s.pop "logisticPopulationFunction"
    [("inflectionAge", t₅₀), ("carryingCapacity", K), ("growthRate", g)]
    "logisticCoalescent" "logisticCoalescent_dens_eq" (logLogisticCoalescent t₅₀ K g s.t)

def plateau : Float × Float × Float → String := fun (N_C, g, x) =>
  s.pop "expansionPopulationFunction"
    [("populationSize", N_C), ("growthRate", g), ("transitionAge", x)]
    "exponentialPlateauCoalescent" "exponentialPlateauCoalescent_dens_eq"
    (logExponentialPlateauCoalescent N_C g x s.t)

def plateauAsym : Float × Float × Float × Float → String := fun (N_C, g, x, N_A) =>
  s.pop "expansionPopulationFunction"
    [("populationSize", N_C), ("growthRate", g), ("transitionAge", x), ("ancestralPopulationSize", N_A)]
    "exponentialPlateauAsymCoalescent" "exponentialPlateauAsymCoalescent_dens_eq"
    (logExponentialPlateauAsymCoalescent N_C g x N_A s.t)

def classicSkyline : List Float × List Nat → String := fun (θs, gs) =>
  let v := logClassicSkylineCoalescent θs gs s.t
  entry "phylospec.distributions.tree.SkylineCoalescent" "PhyloLean.Spec.classicSkylineCoalescent"
    ([("populationSizes", numList θs),
      ("groupSizes", "[" ++ ", ".intercalate (gs.map toString) ++ "]")] ++ s.taxa) s.name s.newick
    "PhyloLean.HTree.classicSkylineCoalescent_dens_eq" v
    (some (orientedLog s.t v, "PhyloLean.Spec.classicSkylineCoalescentOriented"))

def skyline : List Float × List Float → String := fun (θs, cs) =>
  let v := logSkylineCoalescent θs cs s.t
  entry "phylospec.distributions.tree.SkylineCoalescent" "PhyloLean.Spec.skylineCoalescent"
    ([("populationSizes", numList θs), ("changeTimes", numList cs)] ++ s.taxa) s.name s.newick
    "PhyloLean.HTree.skylineCoalescent_dens_eq" v
    (some (orientedLog s.t v, "PhyloLean.Spec.popCoalescentOriented"))

/-- The arrivals taxa law with preferential sampling on a skyline: the density of the ages of the
taxa of the tree, a law of the taxa and not of the tree, the intensity `e^{β₀} N(t)^{β₁}`. Not a
PhyloSpec distribution. -/
def preferentialArrivals : Float × Float × List Float × List Float → String :=
  fun (β₀, β₁, θs, cs) =>
  entry "phylolean.PreferentialArrivalsTaxa" "PhyloLean.arrivalsTaxaLaw"
    [("beta0", num β₀), ("beta1", num β₁), ("populationSizes", numList θs),
      ("changeTimes", numList cs), ("taxa", jstr (agesString s.t))] s.name s.newick
    "PhyloLean.HTree.preferentialArrivals_eq" (logPreferentialArrivals β₀ β₁ θs cs s.t)

/-- The Poisson taxa law with preferential sampling on a skyline, on the window `[0, w T]`, `T` the
age of the oldest taxon: the density of the number of taxa of the tree and their ages. At `w = 1`
the window is the span of the taxa. Not a PhyloSpec distribution. -/
def preferentialPoisson (w : Float) : Float × Float × List Float × List Float → String :=
  fun (β₀, β₁, θs, cs) =>
  let T := w * oldestL (leafHeights s.t)
  entry "phylolean.PreferentialPoissonTaxa" "PhyloLean.poissonTaxaLaw"
    [("beta0", num β₀), ("beta1", num β₁), ("populationSizes", numList θs),
      ("changeTimes", numList cs), ("window", num T), ("taxa", jstr (agesString s.t))] s.name s.newick
    "PhyloLean.HTree.preferentialPoisson_eq" (logPreferentialPoisson β₀ β₁ θs cs T s.t)

/-- The Poisson taxa law given a taxon at the origin, with preferential sampling on a skyline, on
the window `[0, T]`: the density of the number of taxa of the tree and their ages, the youngest
given. Not a PhyloSpec distribution. -/
def preferentialPoissonOrigin (T : Float) : Float × Float × List Float × List Float → String :=
  fun (β₀, β₁, θs, cs) =>
  entry "phylolean.PreferentialPoissonOriginTaxa" "PhyloLean.poissonOriginLaw"
    [("beta0", num β₀), ("beta1", num β₁), ("populationSizes", numList θs),
      ("changeTimes", numList cs), ("window", num T), ("taxa", jstr (agesString s.t))] s.name s.newick
    "PhyloLean.HTree.preferentialPoissonOrigin_eq" (logPreferentialPoissonOrigin β₀ β₁ θs cs T s.t)

/-- The fossilized birth-death laws with rates by epoch, given the taxa and their ages: given the
origin, with it integrated out, and, when the root is a branching, given the root age. The rates are
from the present backwards, one for each epoch, and a change time belongs to the older epoch. With a
sampling rate of `0` in an epoch, one with no fossil of the tree, the laws and the theorems are
those for nonnegative sampling rates. -/
def epochFbdAges (origin : Float) :
    List Float × List Float × List Float × List Float × Float → List String :=
  fun (ls, ms, ps, cs, ρ) => Id.run do
  let t := s.t
  let rates := [("speciationRates", numList ls), ("extinctionRates", numList ms),
    ("serialSamplingRates", numList ps), ("changeTimes", numList cs),
    ("samplingProbability", num ρ)]
  let pos := ps.all (· > 0)
  let name (positive nonneg : String) : String := if pos then positive else nonneg
  let mut out := []
  if (checkSATree false t).isNone then
    let v := logEpochFBDOriginAgesS ls ms ps cs ρ origin t
    out := out ++ [entry "phylolean.FossilizedBirthDeathEpochsGivenOrigin"
      (name "PhyloLean.epochSaPrior" "PhyloLean.epochRegSaPrior")
      (rates ++ [("origin", num origin)] ++ s.taxa) s.name s.newick
      (name "PhyloLean.HTree.epochFbdOriginAgesS_eq" "PhyloLean.HTree.epochRegFbdOriginAgesS_eq") v
      (some (orientedLog t v, name "PhyloLean.OrientedSATree.orientLaw_epochSaPrior"
        "PhyloLean.OrientedSATree.orientLaw_epochRegSaPrior"))
      (some (logEpochFBDOriginNormS ls ms ps cs ρ origin t))
      (some (logEpochFBDTaxaOrigin ls ms ps cs ρ origin t, "PhyloLean.epochFbdTaxaOriginLaw",
        "PhyloLean.HTree.epochFbdTaxaOrigin_eq"))]
    let v := logEpochFBDAgesS ls ms ps cs ρ t
    out := out ++ [entry "phylolean.FossilizedBirthDeathEpochs"
      (name "PhyloLean.epochFbdAgesLaw" "PhyloLean.epochRegFbdAgesLaw")
      (rates ++ s.taxa) s.name s.newick
      (name "PhyloLean.HTree.epochFbdAgesS_eq" "PhyloLean.HTree.epochRegFbdAgesS_eq") v
      (some (orientedLog t v, name "PhyloLean.OrientedSATree.orientLaw_epochFbdAgesLaw"
        "PhyloLean.OrientedSATree.orientLaw_epochRegFbdAgesLaw"))
      (some (logEpochFBDAgesNormS ls ms ps cs ρ t))]
  if (checkSATree true t).isNone then
    let v := logEpochFBDRootAgesS ls ms ps cs ρ t
    out := out ++ [entry "phylolean.FossilizedBirthDeathEpochsGivenRootAge"
      (name "PhyloLean.epochSaRootPrior" "PhyloLean.epochRegSaRootPrior")
      (rates ++ [("rootAge", num t.height)] ++ s.taxa) s.name s.newick
      (name "PhyloLean.HTree.epochFbdRootAgesS_eq" "PhyloLean.HTree.epochRegFbdRootAgesS_eq") v
      (some (orientedLog t v, name "PhyloLean.OrientedSATree.map_forget_orientLaw_epochSaRootPrior"
        "PhyloLean.OrientedSATree.map_forget_orientLaw_epochRegSaRootPrior"))
      (some (logEpochFBDRootNormS ls ms ps cs ρ t))
      (some (logEpochFBDTaxaRoot ls ms ps cs ρ t, "PhyloLean.epochFbdTaxaRootLaw",
        "PhyloLean.HTree.epochFbdTaxaRoot_eq"))]
  return out

/-- The widest interval between two successive fossil ages of the tree. -/
def widestFossilGap : Float × Float :=
  let a := fossilAgesL s.t
  (a.zip a.tail).foldl (fun b x => if x.2 - x.1 > b.2 - b.1 then x else b) (0, 0)

/-- The fossilized birth-death laws given the taxa and their ages: given the origin, with it
integrated out, and, when the root is a branching, given the root age. -/
def fbdAges (origin : Float) : Float × Float × Float × Float → List String := fun (l, m, p, ρ) => Id.run do
  let t := s.t
  let rates := [("speciationRate", num l), ("extinctionRate", num m),
    ("serialSamplingRate", num p), ("samplingProbability", num ρ)]
  let spec := "phylospec.distributions.tree.FossilizedBirthDeath"
  let mut out := []
  if (checkSATree false t).isNone then
    let v := logFBDOriginAgesS l m p ρ origin t
    out := out ++ [entry "phylolean.FossilizedBirthDeathGivenOrigin" "PhyloLean.saPrior"
      (rates ++ [("origin", num origin)] ++ s.taxa) s.name s.newick
      "PhyloLean.HTree.fbdOriginAgesS_eq" v
      (some (orientedLog t v, "PhyloLean.OrientedSATree.orientLaw_saPrior"))
      (some (logFBDOriginNormS l m p ρ origin t))
      (some (logFBDTaxaOrigin l m p ρ origin t, "PhyloLean.fbdTaxaOriginLaw",
        "PhyloLean.HTree.fbdTaxaOrigin_eq"))]
    let v := logFBDAgesS l m p ρ t
    out := out ++ [entry spec "PhyloLean.Spec.fbdGivenAgesTaxa" (rates ++ s.taxa) s.name s.newick
      "PhyloLean.HTree.fbdGivenAgesTaxa_dens_eq" v
      (some (orientedLog t v, "PhyloLean.OrientedSATree.orientLaw_fbdAgesLaw"))
      (some (logFBDAgesNormS l m p ρ t))]
  if (checkSATree true t).isNone then
    let v := logFBDRootAgesS l m p ρ t
    out := out ++ [entry spec "PhyloLean.Spec.fbdGivenAges"
      (rates ++ [("rootAge", num t.height)] ++ s.taxa) s.name s.newick
      "PhyloLean.HTree.fbdRootAgesS_eq" v
      (some (orientedLog t v, "PhyloLean.OrientedSATree.map_forget_orientLaw_saRootPrior"))
      (some (logFBDRootNormS l m p ρ t))
      (some (logFBDTaxaRoot l m p ρ t, "PhyloLean.fbdTaxaRootLaw",
        "PhyloLean.HTree.fbdTaxaRoot_eq"))]
  return out

/-- The fossilized birth-death law given the numbers of extant and fossil taxa, the fossil ages random. -/
def fbdTaxa : Float × Float × Float × Float → List String := fun (l, m, p, ρ) =>
  if (checkSATree false s.t).isSome then [] else
  let labels := (s.t.tips.zip (leafHeights s.t)).partition fun x => x.2 == 0
  let list (xs : List (String × Float)) := jstr (", ".intercalate (xs.map (·.1)))
  let v := logFBDTaxaDens l m p ρ s.t
  [entry "phylolean.FossilizedBirthDeathGivenTaxa" "PhyloLean.fbdGivenTaxaLaw"
    [("speciationRate", num l), ("extinctionRate", num m), ("serialSamplingRate", num p),
      ("samplingProbability", num ρ), ("extantTaxa", list labels.1), ("fossilTaxa", list labels.2)]
    s.name s.newick "PhyloLean.HTree.fbdTaxaDens_eq" v
    (some (orientedLog s.t v, "PhyloLean.OrientedSATree.lintegral_orientJoint_fbdGivenTaxaLaw"))
    (some (logFBDTaxaNorm l m p ρ s.t))]

end SuiteTree

/-- The species of a species tree, ranked by name: by Unicode code point, a name before the names
it is a prefix of. -/
def rankedNames (t : HTree Float String) : List String :=
  (HTree.tips t).mergeSort fun a b => decide (a ≤ b)

/-- The key of a clade of the species tree in the order of the clades: its size, and its number,
the sum of `2 ^ rank` over its species. -/
def cladeKeyOf (names : List String) (clade : List String) : Nat × Nat :=
  (clade.length, (clade.map fun x => 2 ^ names.idxOf x).foldr (· + ·) 0)

/-- The keys of the clades of a tree. -/
def cladeKeys (names : List String) : HTree Float String → List (Nat × Nat)
  | .leaf i _ => [cladeKeyOf names [i]]
  | .node h l r => cladeKeyOf names (HTree.tips (.node h l r)) :: (cladeKeys names l ++ cladeKeys names r)

/-- The position of a clade among the clades of the tree, by size and then by number: the order in
which a vector with an entry for each clade is read (`cladeIndex`). The root clade is last. -/
def cladePos (keys : List (Nat × Nat)) (k : Nat × Nat) : Nat :=
  (keys.filter fun k' => k'.1 < k.1 || (k'.1 == k.1 && k'.2 < k.2)).length

/-- The species tree with the gene tips of each species and the population size of each branch,
the sizes read in the order of the clades. -/
def speciesTree (names : List String) (keys : List (Nat × Nat)) (sizes : List Float)
    (speciesOf : List (String × String)) : HTree Float String → STree Float String
  | .leaf i u =>
    .leaf ((speciesOf.filter fun x => x.2 == i).map (·.1)) u
      (sizes.getD (cladePos keys (cladeKeyOf names [i])) (0.0 / 0.0))
  | .node h l r =>
    .node h (sizes.getD (cladePos keys (cladeKeyOf names (HTree.tips (.node h l r)))) (0.0 / 0.0))
      (speciesTree names keys sizes speciesOf l) (speciesTree names keys sizes speciesOf r)

/-- The cases of the multispecies coalescent: a name, the species tree, the species of each tip
of the gene tree, and the gene tree. One individual for each species, with the gene tree as the
species tree (`msc3`) and not (`msc3deep`); several individuals (`msc3two`, `msc4eight`); a species
with no individual (`msc4empty`); dated tips, in a species that is itself older than the present
(`msc3dated`). -/
def mscCases : List (String × String × String × String) := [
  ("msc3", "((A:1,B:1):1.5,C:2.5);", "a=A,b=B,c=C", "((a:1.5,b:1.5):1.5,c:3);"),
  ("msc3deep", "((A:1,B:1):1.5,C:2.5);", "a=A,b=B,c=C", "((a:2.75,c:2.75):0.25,b:3);"),
  ("msc3two", "((A:1,B:1):1.5,C:2.5);", "a1=A,a2=A,b1=B,b2=B,c=C",
    "(((a1:0.4,a2:0.4):1.1,b1:1.5):1.5,(b2:2.7,c:2.7):0.3);"),
  ("msc4empty", "((A:1,B:1):1,(C:0.5,D:0.5):1.5);", "a=A,b=B,c1=C,c2=C",
    "((a:1.2,b:1.2):1.3,(c1:0.3,c2:0.3):2.2);"),
  ("msc3dated", "((A:1,B:0.5):1.5,C:2.5);", "a=A,b1=B,b2=B,c=C",
    "((a:1.5,(b1:0.4,b2:0.1):0.6):1.5,c:3);"),
  ("msc4eight", "(((A:0.5,B:0.5):0.5,C:1):1,D:2);", "a1=A,a2=A,b1=B,b2=B,c1=C,c2=C,d1=D,d2=D",
    "((((a1:0.2,a2:0.2):0.5,b1:0.7):0.6,(c1:0.4,c2:0.4):0.9):1.1,((b2:2.1,d1:2.1):0.1,d2:2.2):0.2);")]

/-- The multispecies coalescent: the log-density of the gene tree in the species tree, the
population sizes in the order of the clades of the species tree, the root last. Not a PhyloSpec
distribution. -/
def mscEntry (sizes : List Float) : String × String × String × String → Option String :=
  fun (name, snw, m, nw) => do
    let st ← parseNewick snw
    let t ← parseNewick nw
    let names := rankedNames st
    let sz := sizes.take (2 * names.length - 1)
    let speciesOf := (m.splitOn ",").filterMap fun x =>
      match x.splitOn "=" with
      | [a, b] => some (a, b)
      | _ => none
    let S := speciesTree names (cladeKeys names st) sz speciesOf st
    if !HTree.mscFits S t then none
    let v := HTree.logMSC S t
    pure (entry "phylolean.MultispeciesCoalescent" "PhyloLean.Spec.multispeciesCoalescent"
      [("speciesTree", jstr snw), ("populationSizes", numList sz), ("taxa", jstr m)] name nw
      "PhyloLean.Spec.multispeciesCoalescent_dens_toSTree" v
      (some (orientedLog t v, "PhyloLean.Spec.multispeciesCoalescentOriented")))

/-- The cases on two to eight taxa. The values of the arguments are ordinary ones and ones near the
boundaries of the domains or where a formula may lose accuracy: rates near zero and large, a death
rate near the birth rate and far above it, a small sampling probability, growth rates near zero on
both sides and large, sizes in a skyline that differ by a factor of thousands. -/
def smallSuite : List String := Id.run do
  let mut out := []
  let present := trees.filterMap (SuiteTree.read false)
  let dated := datedTrees.filterMap (SuiteTree.read true)
  for s in present do
    out := out ++ [0.5, 2.0, 0.01, 50.0].map s.yule ++ [0.7, 1.5, 0.01, 100.0].map s.coalescent
    for r in [(2.0, 0.5, 0.5), (1.5, 1.5, 1.0), (1.0, 0.0, 1.0), (0.5, 2.0, 0.5),
        (1.0, 0.999, 1.0), (3.0, 0.1, 0.01), (0.2, 3.0, 0.3), (1.0, 0.0, 0.2), (1.0, 1.0, 0.5),
        -- a death rate so near the birth rate that `e^{(b - d) t} - 1` has few digits or none
        (1.0, 0.9999999999999, 0.7), (1.0, 1.000000001, 0.7), (2.0, 1.9999, 0.5)] do
      out := out ++ [s.birthDeathTaxa r, s.birthDeathRootAge r, s.birthDeathOrigin r]
    -- rates by epoch: the same rates in two epochs; a death rate above the birth rate in the older
    -- epoch; three epochs, the birth and death rates equal in the youngest; no death; a change time
    -- above every tree
    for r in [([2.0, 2.0], [0.5, 0.5], [0.4], 0.5), ([2.0, 0.8], [0.5, 1.2], [0.4], 0.5),
        ([1.0, 1.5, 0.6], [1.0, 0.2, 0.9], [0.3, 0.9], 0.7), ([1.0, 2.0], [0.0, 0.0], [0.5], 1.0),
        ([2.0, 0.8], [0.5, 1.2], [100.0], 0.5)] do
      out := out ++ s.epochBirthDeath r
    if let some seqs := alignments.lookup s.name then
      out := out ++ [((4.0 / 3.0 : Float), [0.25, 0.25, 0.25, 0.25]),
        (1.0 / (1.0 - (0.01 + 0.04 + 0.09 + 0.16)), [0.1, 0.2, 0.3, 0.4])].map (s.phyloCTMC seqs)
      out := out ++ [((1.0 : Float), [0.25, 0.25, 0.25, 0.25]), (2.0, [0.25, 0.25, 0.25, 0.25]),
        (0.5, [0.25, 0.25, 0.25, 0.25]), (2.0, [0.1, 0.2, 0.3, 0.4]), (0.3, [0.4, 0.1, 0.2, 0.3]),
        (8.0, [0.05, 0.6, 0.05, 0.3])].map (s.phyloCTMCHKY seqs)
  for s in present ++ dated do
    let n := leafCount s.t
    out := out ++ [(1.3, 0.4), (0.8, 0.0), (1.3, -0.5),
        (1.3, 0.0001), (1.3, -0.0001), (0.05, 6.0), (2.0, -3.0)].map s.exponential
      ++ [(1.3, 0.4, 0.2), (0.8, 1.2, 2.0), (1.0, 0.0001, 0.5), (1.0, 5.0, 0.01)].map s.expansion
      ++ [(0.6, 1.7, 0.9), (0.3, 1.2, -0.5), (0.6, 1.7, 0.001), (0.1, 0.5, 8.0)].map s.logistic
      ++ [(1.1, 0.7, 0.5), (1.1, 4.0, 0.1), (1.1, 0.001, 0.5)].map s.plateau
      ++ [(1.1, 0.7, 0.5, 0.3), (1.1, 4.0, 0.1, 0.9)].map s.plateauAsym
      ++ (if n == 2 then [([1.5], [1]), ([0.02], [1])]
          else if n == 5 then [([0.9, 0.4, 1.6], [1, 2, 1]), ([1.5], [n - 1]), ([0.02, 30.0], [2, 2])]
          else [([0.9, 0.4], [1, n - 2]), ([1.5], [n - 1]), ([0.02, 30.0], [n - 2, 1])]).map
        s.classicSkyline
      ++ [([0.9, 0.4, 1.6], [0.35, 1.1]), ([1.5], []), ([0.01, 50.0, 1.0], [0.15, 0.95]),
        ([0.9, 0.4], [5.0])].map s.skyline
      ++ [(0.3, 0.7, [2.0, 5.0], [0.5]), (-1.0, 1.0, [1.5], []),
        (0.0, 0.0, [0.9, 0.4, 1.6], [0.35, 1.1]), (-0.5, 2.0, [0.9, 0.4], [5.0]),
        (0.5, 1.0, [0.7], [])].map
        s.preferentialArrivals
  for s in dated do
    out := out ++ [0.7, 1.5, 0.01, 100.0].map s.coalescent
    for w in [1.0, 1.5] do
      out := out ++ [(0.3, 0.7, [2.0, 5.0], [0.5]), (-1.0, 1.0, [1.5], []),
        (0.0, 0.0, [0.9, 0.4, 1.6], [0.35, 1.1]), (-0.5, 2.0, [0.9, 0.4], [5.0]),
        (0.5, 1.0, [0.7], [])].map (s.preferentialPoisson w)
      out := out ++ [(0.3, 0.7, [2.0, 5.0], [0.5]), (-1.0, 1.0, [1.5], []),
        (-0.5, 2.0, [0.9, 0.4], [5.0])].map
        (s.preferentialPoissonOrigin (w * oldestL (leafHeights s.t)))
  for s in present do
    out := out ++ [(0.3, 0.7, [2.0, 5.0], [0.5]), (-1.0, 1.0, [1.5], [])].map
      (s.preferentialPoissonOrigin 1.0)
  let rates := [(1.5, 0.5, 0.4, 0.7), (0.8, 1.1, 0.6, 1.0),
    (1.0, 0.7, 0.3, 0.5), (2.0, 0.1, 0.05, 1.0), (0.5, 1.5, 0.8, 0.2)]
  let sa := saTrees.filterMap SuiteTree.readSA
  out := out ++ sa.flatMap fun s => rates.flatMap (s.fbdAges 2.5)
  -- rates by epoch: the same rates in two epochs; a death rate above the birth rate in the older
  -- epoch; three epochs; a change time at the height of a branching of fossil3, with ρ = 1; a
  -- change time above the origin; a change time between the root and the origin, with rates that
  -- differ and with the same rates
  let epochRates : List (List Float × List Float × List Float × List Float × Float) := [
    ([1.3, 1.3], [0.4, 0.4], [0.5, 0.5], [0.8], 0.7),
    ([1.3, 0.6], [0.4, 0.9], [0.5, 0.1], [0.8], 0.7),
    ([1.3, 0.6, 2.0], [0.4, 0.9, 0.2], [0.5, 0.1, 0.8], [0.5, 1.1], 0.7),
    ([1.0, 2.0], [0.5, 0.3], [0.2, 0.6], [1.0], 1.0),
    ([1.3, 0.6], [0.4, 0.9], [0.5, 0.1], [10.0], 0.7),
    ([1.3, 0.6], [0.4, 0.9], [0.5, 0.1], [2.0], 0.7),
    ([1.3, 1.3], [0.4, 0.4], [0.5, 0.5], [2.0], 0.7)]
  out := out ++ sa.flatMap fun s => epochRates.flatMap (s.epochFbdAges 2.5)
  -- the numbers of extant and fossil taxa given, the fossil ages random
  out := out ++ sa.flatMap fun s => rates.flatMap s.fbdTaxa
  -- the multispecies coalescent, at one population size and at a size for each branch
  return out ++ [[1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0], [0.3, 1.7, 0.9, 2.5, 0.6, 1.1, 4.0],
    [0.02, 30.0, 1.0, 0.5, 5.0, 0.1, 2.0]].flatMap fun sizes => mscCases.filterMap (mscEntry sizes)

/-! ### Trees of 10, 30 and 100 taxa, by a fixed rule -/

/-- A length of `k / 1024`, exactly: at most ten decimals, and a sum of such lengths is exact in
floating point, so every reader gets the same heights and the samples at the present at `0`. -/
def dyadic (k : Nat) : String :=
  let f := toString (k % 1024 * 9765625)
  let f := String.ofList (List.replicate (10 - f.length) '0') ++ f
  let ds := (f.toList.reverse.dropWhile (· == '0')).reverse
  toString (k / 1024) ++ "." ++ (if ds.isEmpty then "0" else String.ofList ds)

/-- A tree grown from the present back in time, every choice a term of the sequence
`x ↦ 48271 x mod (2³¹ - 1)` from `seed`. It starts with `extant` lineages at height `0`, and `later`
samples remain to be placed. With `k` lineages the next event is `1 + (x mod ⌊2048 / k⌋)` units of
`1 / 1024` further back, so that no two events have the same height. With `r` samples remaining it is a
sample with chance `r / (r + k - 1)`: a new tip, or, with `ancestors` and `k > 1`, for an even term a
sampled ancestor of one of the lineages; otherwise two of the lineages join. With `rootAncestor` one
more sample is an ancestor of the whole tree. -/
def grownTree (seed extant later : Nat) (ancestors rootAncestor : Bool := false) : String := Id.run do
  let mut x := seed
  let mut h := 0
  let mut left := later
  let mut live := (Array.range extant).map fun i => (s!"t{i + 1}", 0)
  let up (h : Nat) (c : String × Nat) : String := c.1 ++ ":" ++ dyadic (h - c.2)
  let step (x : Nat) : Nat := 48271 * x % 2147483647
  let label (left : Nat) : String := s!"t{extant + later - left + 1}"
  for _ in [0 : 2 * (extant + later)] do
    let k := live.size
    if left == 0 && k == 1 then break
    x := step x
    h := h + 1 + x % (2048 / k)
    x := step x
    if x % (left + k - 1) < left then
      x := step x
      if ancestors && k > 1 && x % 2 == 0 then
        x := step x
        live := live.modify (x % k) fun c => (s!"({up h c},{label left}:0.0)", h)
      else live := live.push (label left, h)
      left := left - 1
    else
      x := step x
      let i := x % k
      let a := live.getD i ("", 0)
      live := live.eraseIdxIfInBounds i
      x := step x
      live := live.modify (x % (k - 1)) fun c => (s!"({up h a},{up h c})", h)
  let c := live.getD 0 ("", 0)
  if rootAncestor then return s!"({up (c.2 + 512) c},t{extant + later + 1}:0.0);"
  return c.1 ++ ";"

/-- The cases on 10, 30 and 100 taxa: `n…`, the tips at the present; `dated…`, half of them sampled
later, each with a second tree from another seed (`n…b`, `dated…b`); `fossil…`, three in ten fossil tips; `sa…`, four in ten fossils, tips and sampled ancestors;
`saRoot…`, the same with the root a sampled ancestor. The population sizes and the rates are such that
the trees, with about `1 / k` between the events at `k` lineages, are not far from typical. -/
def largeSuite : List String := Id.run do
  let sizes := [10, 30, 100]
  let present := sizes.filterMap (fun n => SuiteTree.read false (s!"n{n}", grownTree n n 0))
    ++ sizes.filterMap fun n => SuiteTree.read false (s!"n{n}b", grownTree (n + 11) n 0)
  let dated := sizes.filterMap (fun n =>
      SuiteTree.read true (s!"dated{n}", grownTree (n + 1) (n / 2) (n / 2)))
    ++ sizes.filterMap fun n =>
      SuiteTree.read true (s!"dated{n}b", grownTree (n + 12) (n / 3) (n - n / 3))
  let mut out := []
  for s in present do
    out := out ++ [0.8, 1.5].map s.yule ++ [20.0, 8.0].map s.coalescent
      ++ [(1.5, 0.5, 0.7), (0.8, 1.2, 0.5)].map s.birthDeathTaxa
      ++ [(1.5, 0.5, 1.0), (0.8, 1.2, 0.5)].map s.birthDeathRootAge
      ++ [(1.5, 0.5, 0.7), (0.8, 1.2, 0.5)].map s.birthDeathOrigin
  for s in present ++ dated do
    let g := leafCount s.t / 3
    out := out ++ [(20.0, 0.3), (20.0, -0.1)].map s.exponential
      ++ [s.expansion (20.0, 0.3, 5.0)]
      ++ [(1.5, 25.0, 0.9), (0.6, 20.0, -0.5)].map s.logistic
      ++ [s.plateau (20.0, 0.4, 0.8), s.plateauAsym (20.0, 0.4, 0.8, 6.0)]
      ++ [s.classicSkyline ([25.0, 15.0, 8.0], [g, g, leafCount s.t - 1 - 2 * g]),
        s.skyline ([25.0, 15.0, 8.0], [0.35, 1.1]),
        s.preferentialArrivals (-2.0, 0.7, [25.0, 15.0, 8.0], [0.35, 1.1])]
  for s in dated do
    out := out ++ [20.0, 8.0].map s.coalescent
      ++ [1.0, 1.5].map (fun w => s.preferentialPoisson w (-2.0, 0.7, [25.0, 15.0, 8.0], [0.35, 1.1]))
      ++ [1.0, 1.5].map fun w => s.preferentialPoissonOrigin (w * oldestL (leafHeights s.t))
        (-2.0, 0.7, [25.0, 15.0, 8.0], [0.35, 1.1])
  let sa := sizes.flatMap fun n => [
    (s!"fossil{n}", grownTree (n + 2) (n - 3 * (n / 10)) (3 * (n / 10))),
    (s!"sa{n}", grownTree (n + 3) (n - 4 * (n / 10)) (4 * (n / 10)) true),
    (s!"saRoot{n}", grownTree (n + 4) (n - 4 * (n / 10)) (4 * (n / 10) - 1) true true)]
  let sa := sa.filterMap SuiteTree.readSA
  let rates := (1.3, 0.4, 0.5, 0.7)
  out := out ++ sa.flatMap fun s => s.fbdAges (s.t.height + 1) rates
  -- rates by epoch, every change time below the root: two epochs, a death rate above the birth rate
  -- in the older; three epochs; three epochs, ρ = 1 and λ = μ in the oldest; three epochs, the
  -- sampling rate 0 in the middle one, which is inside the widest interval between two fossil ages
  let epochRates (s : SuiteTree) :
      List (List Float × List Float × List Float × List Float × Float) :=
    let (a, b) := s.widestFossilGap
    [([1.3, 0.6], [0.4, 0.9], [0.5, 0.1], [0.8], 0.7),
      ([1.3, 0.6, 2.0], [0.4, 0.9, 0.2], [0.5, 0.1, 0.8], [0.5, 1.1], 0.7),
      ([1.0, 2.0, 0.7], [0.5, 0.3, 0.7], [0.2, 0.6, 0.3], [1.0, 2.0], 1.0),
      ([1.3, 0.6, 2.0], [0.4, 0.9, 0.2], [0.5, 0.0, 0.8],
        [a + (b - a) / 4, a + 3 * (b - a) / 4], 0.7)]
  out := out ++ sa.flatMap fun s => (epochRates s).flatMap (s.epochFbdAges (s.t.height + 1))
  return out ++ sa.flatMap fun s => s.fbdTaxa rates

/-- The cases under diversified sampling, on the trees with two to eight, 10, 30 and 100 taxa at the
present: as many species as taxa, one more, and two and ten times as many, with a death rate below
and above the birth rate; and two and ten times as many with no death, with the two rates equal, and
with a death rate near the birth rate. -/
def diversifiedSuite : List String :=
  let present := trees.filterMap (SuiteTree.read false)
    ++ [10, 30, 100].filterMap fun n => SuiteTree.read false (s!"n{n}", grownTree n n 0)
  present.flatMap fun s =>
    let n := leafCount s.t
    ([n, n + 1, 2 * n, 10 * n].flatMap (fun m => [(m, 1.5, 0.5), (m, 0.8, 1.2)])
      ++ [2 * n, 10 * n].flatMap fun m => [(m, 1.5, 0.0), (m, 1.0, 1.0), (m, 2.0, 1.9999)]).flatMap
        s.diversified

def suite : List String := smallSuite ++ largeSuite ++ diversifiedSuite


/-- Print a tree prior's reference log-density, on unoriented trees, the stated space, and its
log-density carried to oriented trees. -/
def both (t : HTree Float String) (v : Float) : IO Unit := do
  IO.println ("unoriented " ++ num v)
  IO.println ("oriented   " ++ num (orientedLog t v))

/-- The conditions on rates by epoch for the tree: one rate of each kind for each epoch, the birth
and death rates positive, the sampling rates nonnegative and positive in the epoch of each fossil,
the change times positive and increasing, one fewer than the epochs, and the sampling probability
in (0, 1]. -/
def checkEpochs (ls ms ps cs : List Float) (ρ : Float) (t : HTree Float String) : Option String :=
  if ls.isEmpty || ls.length != ms.length || ls.length != ps.length then
    some "one birth, death and sampling rate for each epoch"
  else if cs.length + 1 != ls.length then some "one change time fewer than the epochs"
  else if !((ls ++ ms).all (· > 0)) then some "the birth and death rates are positive"
  else if !(ps.all (· ≥ 0)) then some "the sampling rates are nonnegative"
  else if !((0.0 :: cs).zip cs).all (fun x => x.1 < x.2) then
    some "the change times are positive and increasing"
  else if !(ρ > 0 && ρ ≤ 1) then some "the sampling probability is in (0, 1]"
  else if !((fossilAgesL t).all fun d => epochSampPsi (epochTables ls ms ps cs ρ) d > 0) then
    some "the sampling rate is positive in the epoch of each fossil"
  else none

/-- The commands `epochBirthDeath` and `epochBirthDeathRootAge`. -/
def epochBirthDeathCmd (fl : String → Float) (root : Bool) (l m c ρ nw : String) : IO UInt32 := do
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    if let some e := checkContemporaneous t then IO.eprintln s!"refused: {e}"; return 1
    let (ls, ms) := ((l.splitOn ",").map fl, (m.splitOn ",").map fl)
    let cs := if c == "-" then [] else (c.splitOn ",").map fl
    let ps := ls.map fun _ => (0.0 : Float)
    if ls.isEmpty || ls.length != ms.length || cs.length + 1 != ls.length
        || !(ls.all (· > 0)) || !(ms.all (· ≥ 0)) || !((0.0 :: cs).zip cs).all (fun x => x.1 < x.2)
        || !(fl ρ > 0 && fl ρ ≤ 1) then
      IO.eprintln "refused: a positive birth rate and a nonnegative death rate for each epoch, one change time fewer, positive and increasing, and a sampling probability in (0, 1]"
      return 1
    if !root then both t (logEpochBDTaxa ls ms ps cs (fl ρ) t)
    else both t (logEpochBDRoot ls ms ps cs (fl ρ) t)
    return 0

/-- The commands `birthDeathDiversified`, `…RootAge` and, with an origin, `…Origin`. -/
def diversifiedCmd (fl : String → Float) (root : Bool) (b d m nw : String)
    (T : Option String := none) : IO UInt32 := do
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    if let some e := checkContemporaneous t then IO.eprintln s!"refused: {e}"; return 1
    let some m := m.toNat? | IO.eprintln "refused: the number of species is not a natural number"; return 1
    if leafCount t < 2 then IO.eprintln "refused: the tree is a single tip"; return 1
    if m < leafCount t then IO.eprintln "refused: fewer species than taxa"; return 1
    if !(fl b > 0 && fl d ≥ 0) then
      IO.eprintln "refused: the birth rate is positive and the death rate nonnegative"; return 1
    match T with
    | some T =>
      if !(fl T > t.height) then IO.eprintln "refused: the origin is not above the tree"; return 1
      both t (logBDDivOriginS (fl b) (fl d) m (fl T) t)
    | none => both t (if root then logBDDivRootS (fl b) (fl d) m t else logBDDivTaxaS (fl b) (fl d) m t)
    return 0

def main (args : List String) : IO UInt32 := do
  let fl (s : String) : Float := (strToFloat s.toList).getD (0.0 / 0.0)
  match args with
  | [] =>
    IO.println ("[\n" ++ ",\n".intercalate suite ++ "\n]")
    return 0
  | ["yule", b, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    if let some e := checkContemporaneous t then IO.eprintln s!"refused: {e}"; return 1
    both t (logYule (fl b) t); return 0
  | ["coalescent", θ, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    if let some e := checkTree t then IO.eprintln s!"refused: {e}"; return 1
    if (leafHeights t).any (· < 0) then IO.eprintln "a tip age is negative"; return 1
    both t (logCoalescentDated (fl θ) t); return 0
  | ["exponentialCoalescent", N₀, g, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    if let some e := checkTree t then IO.eprintln s!"refused: {e}"; return 1
    if (leafHeights t).any (· < 0) then IO.eprintln "a tip age is negative"; return 1
    if !(fl N₀ > 0) then IO.eprintln "refused: the population size is not positive"; return 1
    if fl g < 0 then
      -- the coalescent need not complete: the density is divided by the probability Z that it does
      if !((leafHeights t).all fun u => expIntensityLeft (fl N₀) (fl g) u > 0) then
        IO.eprintln "refused: at the age of a tip the intensity left is 0 in floating point"
        return 1
      let some (l, e) := logCompletionNeg (fl N₀) (fl g) t |
        IO.eprintln "refused: no lower bound on the probability of completion was found"; return 1
      IO.eprintln s!"probability of completion Z: {num l} ≤ log Z ≤ {num l} + e^({e - l}) \
        (proved over the real numbers; rounding not included)"
      -- the first component of `logExponentialCoalescentNegS`
      let v := logPopCoalescent (expSize (fl N₀) (fl g)) (expIntensity (fl N₀) (fl g)) t - l
      both t v; return 0
    if !(fl g ≥ 0) then IO.eprintln "refused: the growth rate is not a number"; return 1
    both t (logExponentialCoalescent (fl N₀) (fl g) t); return 0
  | ["expansionCoalescent", N₀, g, N_A, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    if let some e := checkTree t then IO.eprintln s!"refused: {e}"; return 1
    if (leafHeights t).any (· < 0) then IO.eprintln "a tip age is negative"; return 1
    if !(fl N₀ > 0 && fl N_A > 0) then IO.eprintln "refused: a population size is not positive"; return 1
    if !(fl g ≥ 0) then
      IO.eprintln "refused: Expansion has a growth rate ≥ 0; with a negative rate the coalescent \
        need not complete and this program is not the log of the density"
      return 1
    both t (logExpansionCoalescent (fl N₀) (fl g) (fl N_A) t); return 0
  | ["logisticCoalescent", t₅₀, K, g, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    if let some e := checkTree t then IO.eprintln s!"refused: {e}"; return 1
    if (leafHeights t).any (· < 0) then IO.eprintln "a tip age is negative"; return 1
    if !(fl K > 0) then IO.eprintln "refused: the carrying capacity is not positive"; return 1
    if !(fl t₅₀ ≥ 0) then IO.eprintln "refused: the inflection age is negative"; return 1
    both t (logLogisticCoalescent (fl t₅₀) (fl K) (fl g) t); return 0
  | ["exponentialPlateauCoalescent", N_C, g, x, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    if let some e := checkTree t then IO.eprintln s!"refused: {e}"; return 1
    if (leafHeights t).any (· < 0) then IO.eprintln "a tip age is negative"; return 1
    if !(fl N_C > 0 && fl x ≥ 0) then
      IO.eprintln "refused: the size is not positive or the transition age is negative"; return 1
    if !(fl g ≥ 0) then
      IO.eprintln "refused: with a negative growth rate the coalescent need not complete and this \
        program is not the log of the density"
      return 1
    both t (logExponentialPlateauCoalescent (fl N_C) (fl g) (fl x) t); return 0
  | ["exponentialPlateauCoalescent", N_C, g, x, N_A, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    if let some e := checkTree t then IO.eprintln s!"refused: {e}"; return 1
    if (leafHeights t).any (· < 0) then IO.eprintln "a tip age is negative"; return 1
    if !(fl N_C > 0 && fl N_A > 0 && fl x ≥ 0) then
      IO.eprintln "refused: a size is not positive or the transition age is negative"; return 1
    if !(fl g ≥ 0) then
      IO.eprintln "refused: with an ancestral size the growth rate is ≥ 0"; return 1
    both t (logExponentialPlateauAsymCoalescent (fl N_C) (fl g) (fl x) (fl N_A) t); return 0
  | ["classicSkylineCoalescent", θ, g, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    if let some e := checkTree t then IO.eprintln s!"refused: {e}"; return 1
    if (leafHeights t).any (· < 0) then IO.eprintln "a tip age is negative"; return 1
    let θs := (θ.splitOn ",").map fl
    let gs := (g.splitOn ",").map fun x => x.toNat?.getD 0
    if θs.length != gs.length then
      IO.eprintln "refused: there must be one population size for each group"; return 1
    if !(θs.all (· > 0)) then IO.eprintln "refused: a population size is not positive"; return 1
    if !(gs.all (· > 0)) then IO.eprintln "refused: a group size is not a positive integer"; return 1
    if gs.sum != leafCount t - 1 then
      IO.eprintln "refused: the group sizes do not sum to the number of coalescences"; return 1
    both t (logClassicSkylineCoalescent θs gs t); return 0
  | ["skylineCoalescent", θ, c, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    if let some e := checkTree t then IO.eprintln s!"refused: {e}"; return 1
    if (leafHeights t).any (· < 0) then IO.eprintln "a tip age is negative"; return 1
    let θs := (θ.splitOn ",").map fl
    let cs := if c == "-" then [] else (c.splitOn ",").map fl
    if θs.length != cs.length + 1 then
      IO.eprintln "refused: there must be one more population size than change times"; return 1
    if !(θs.all (· > 0)) then IO.eprintln "refused: a population size is not positive"; return 1
    if !((0.0 :: cs).zip cs).all (fun (a, b) => a < b) then
      IO.eprintln "refused: the change times are not positive and increasing"; return 1
    both t (logSkylineCoalescent θs cs t); return 0
  | ["multispeciesCoalescent", N, snw, m, nw] =>
    let some st := parseNewick snw | IO.eprintln "cannot read the species tree"; return 1
    let some t := parseNewick nw | IO.eprintln "cannot read the gene tree"; return 1
    if let some e := checkTree t then IO.eprintln s!"refused: {e}"; return 1
    let sizes := (N.splitOn ",").map fl
    let names := rankedNames st
    if sizes.length != 2 * names.length - 1 then
      IO.eprintln "refused: there must be a population size for each branch of the species tree and one for the root"
      return 1
    if !(sizes.all (· > 0)) then IO.eprintln "refused: a population size is not positive"; return 1
    let speciesOf := (m.splitOn ",").filterMap fun x =>
      match x.splitOn "=" with
      | [a, b] => some (a, b)
      | _ => none
    if !((HTree.tips t).all fun i => speciesOf.any fun x => x.1 == i && names.contains x.2) then
      IO.eprintln "refused: a tip of the gene tree has no species of the species tree"; return 1
    let S := speciesTree names (cladeKeys names st) sizes speciesOf st
    if !HTree.mscFits S t then IO.println "unoriented -Infinity"; return 0
    both t (HTree.logMSC S t); return 0
  | ["birthDeath", b, d, ρ, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    if let some e := checkContemporaneous t then IO.eprintln s!"refused: {e}"; return 1
    both t (logBDTaxaS (fl b) (fl d) (fl ρ) t); return 0
  | ["epochBirthDeath", l, m, c, ρ, nw] => epochBirthDeathCmd fl false l m c ρ nw
  | ["epochBirthDeathRootAge", l, m, c, ρ, nw] => epochBirthDeathCmd fl true l m c ρ nw
  | ["birthDeathDiversified", b, d, m, nw] => diversifiedCmd fl false b d m nw
  | ["birthDeathDiversifiedRootAge", b, d, m, nw] => diversifiedCmd fl true b d m nw
  | ["birthDeathDiversifiedOrigin", b, d, m, T, nw] => diversifiedCmd fl false b d m nw (some T)
  | ["birthDeathRootAge", b, d, ρ, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    if let some e := checkContemporaneous t then IO.eprintln s!"refused: {e}"; return 1
    both t (logBDRootS (fl b) (fl d) (fl ρ) t); return 0
  | ["fbdOriginAges", l, m, p, ρ, T, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    let t := snapTips t
    if let some e := checkSATree false t then IO.eprintln s!"refused: {e}"; return 1
    if !(fl l > 0 && fl m > 0 && fl p > 0 && fl ρ > 0 && fl ρ ≤ 1) then
      IO.eprintln "refused: the rates are positive and the sampling probability in (0, 1]"; return 1
    if !(fl T > t.height) then IO.eprintln "refused: the origin is not above the tree"; return 1
    both t (logFBDOriginAgesS (fl l) (fl m) (fl p) (fl ρ) (fl T) t); return 0
  | ["fbdRootAges", l, m, p, ρ, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    let t := snapTips t
    if let some e := checkSATree true t then IO.eprintln s!"refused: {e}"; return 1
    if !(fl l > 0 && fl m > 0 && fl p > 0 && fl ρ > 0 && fl ρ ≤ 1) then
      IO.eprintln "refused: the rates are positive and the sampling probability in (0, 1]"; return 1
    both t (logFBDRootAgesS (fl l) (fl m) (fl p) (fl ρ) t); return 0
  | ["epochFbdOriginAges", l, m, p, c, ρ, T, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    let t := snapTips t
    if let some e := checkSATree false t then IO.eprintln s!"refused: {e}"; return 1
    let (ls, ms, ps) := ((l.splitOn ",").map fl, (m.splitOn ",").map fl, (p.splitOn ",").map fl)
    let cs := if c == "-" then [] else (c.splitOn ",").map fl
    if let some e := checkEpochs ls ms ps cs (fl ρ) t then IO.eprintln s!"refused: {e}"; return 1
    if !(fl T > t.height) then IO.eprintln "refused: the origin is not above the tree"; return 1
    both t (logEpochFBDOriginAgesS ls ms ps cs (fl ρ) (fl T) t); return 0
  | ["epochFbdAges", l, m, p, c, ρ, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    let t := snapTips t
    if let some e := checkSATree false t then IO.eprintln s!"refused: {e}"; return 1
    let (ls, ms, ps) := ((l.splitOn ",").map fl, (m.splitOn ",").map fl, (p.splitOn ",").map fl)
    let cs := if c == "-" then [] else (c.splitOn ",").map fl
    if let some e := checkEpochs ls ms ps cs (fl ρ) t then IO.eprintln s!"refused: {e}"; return 1
    both t (logEpochFBDAgesS ls ms ps cs (fl ρ) t); return 0
  | ["epochFbdRootAges", l, m, p, c, ρ, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    let t := snapTips t
    if let some e := checkSATree true t then IO.eprintln s!"refused: {e}"; return 1
    let (ls, ms, ps) := ((l.splitOn ",").map fl, (m.splitOn ",").map fl, (p.splitOn ",").map fl)
    let cs := if c == "-" then [] else (c.splitOn ",").map fl
    if let some e := checkEpochs ls ms ps cs (fl ρ) t then IO.eprintln s!"refused: {e}"; return 1
    both t (logEpochFBDRootAgesS ls ms ps cs (fl ρ) t); return 0
  | ["fbdAges", l, m, p, ρ, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    let t := snapTips t
    if let some e := checkSATree false t then IO.eprintln s!"refused: {e}"; return 1
    if !(fl l > 0 && fl m > 0 && fl p > 0 && fl ρ > 0 && fl ρ ≤ 1) then
      IO.eprintln "refused: the rates are positive and the sampling probability in (0, 1]"; return 1
    both t (logFBDAgesS (fl l) (fl m) (fl p) (fl ρ) t); return 0
  | ["fbdTaxa", l, m, p, ρ, nw] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    let t := snapTips t
    if let some e := checkSATree false t then IO.eprintln s!"refused: {e}"; return 1
    if leafCount t < 2 then IO.eprintln "refused: the tree is a single tip"; return 1
    if !(fl l > 0 && fl m > 0 && fl p > 0 && fl ρ > 0 && fl ρ ≤ 1) then
      IO.eprintln "refused: the rates are positive and the sampling probability in (0, 1]"; return 1
    both t (logFBDTaxaDens (fl l) (fl m) (fl p) (fl ρ) t); return 0
  | ["fbdTaxaNorm", l, m, p, ρ, r, k, n] =>
    if !(fl l > 0 && fl m ≥ 0 && fl p > 0 && fl ρ > 0 && fl ρ ≤ 1 && fl r ≥ 0 && fl r ≤ 1) then
      IO.eprintln "refused: λ, ψ > 0, μ ≥ 0, ρ in (0, 1] and r in [0, 1]"; return 1
    let some k := k.toNat? | IO.eprintln "refused: the number of fossils is not a natural number"; return 1
    let some n := n.toNat? | IO.eprintln "refused: the number of extant samples is not a natural number"; return 1
    if n == 0 then IO.eprintln "refused: no sample is at the present"; return 1
    IO.println (num (logFossNorm (fl l) (fl m) (fl p) (fl ρ) (fl r) k n)); return 0
  | ["f81", μ, p, nw, s] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    let seqs := (s.splitOn ",").filterMap fun kv => match kv.splitOn "=" with
      | [k, v] => some (k, v)
      | _ => none
    IO.println (num (logF81 (fl μ) (piVec ((p.splitOn ",").map fl)) seqs t)); return 0
  | ["hky", κ, p, nw, s] =>
    let some t := parseNewick nw | IO.eprintln "cannot read the tree"; return 1
    let seqs := (s.splitOn ",").filterMap fun kv => match kv.splitOn "=" with
      | [k, v] => some (k, v)
      | _ => none
    let π := (p.splitOn ",").map fl
    if !(fl κ > 0 && π.all (· ≥ 0) && π.getD 0 0 + π.getD 2 0 > 0 && π.getD 1 0 + π.getD 3 0 > 0) then
      IO.eprintln "refused: κ > 0 and frequencies ≥ 0 with purines and pyrimidines both present"; return 1
    IO.println (num (logHKY (fl κ) (piVec π) seqs t)); return 0
  | _ =>
    IO.eprintln "usage: phylospec-ref [fbdOriginAges λ μ ψ ρ T newick | fbdRootAges λ μ ψ ρ newick | fbdAges λ μ ψ ρ newick | fbdTaxa λ μ ψ ρ newick | fbdTaxaNorm λ μ ψ ρ r k m | yule b newick | coalescent θ newick | exponentialCoalescent N₀ g newick | expansionCoalescent N₀ g N_A newick | logisticCoalescent t₅₀ K g newick | exponentialPlateauCoalescent N_C g x [N_A] newick | classicSkylineCoalescent θ0,… g0,… newick | skylineCoalescent θ0,θ1,… c0,… newick (- for no change time) | birthDeath b d ρ newick | birthDeathRootAge b d ρ newick | birthDeathDiversified b d m newick | birthDeathDiversifiedRootAge b d m newick | birthDeathDiversifiedOrigin b d m T newick | f81 μ πA,πC,πG,πT newick A=ACGT,B=... | hky κ πA,πC,πG,πT newick A=ACGT,B=...]"
    return 1
