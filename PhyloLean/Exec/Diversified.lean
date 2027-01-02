import PhyloLean.Exec.BDStable

/-!
# The birth-death programs under diversified sampling

The log-densities of the birth-death tree priors under diversified sampling
(`BirthDeath/Diversified.lean`): `m` species at the present, of which `n` taxa are chosen, one from
each of the clades that the `n - 1` oldest branchings cut. They are on labelled time-trees that do
not tell left from right, with every constant. With `q = m - n`, `W = 1 - 1/F` and `F` at sampling
probability `1`, `R` the number of ranked trees on `n` tips and `x₀` the lowest node height:

| Program | Given | Value |
|---|---|---|
| `logBDDivOriginS b d m T t` | the origin `T` | `log ((m-1)!/(q! R)) + ∑_j (log W'(x_j) - log W(T)) + q (log W(x₀) - log W(T))` |
| `logBDDivRootS b d m t` | the root age, that of the tree | the same over the heights below the root `A`, with `(m-2)!` and `W(A)` |
| `logBDDivTaxaS b d m t` | `m` and the taxa only | `log (m!/(q! R)) + log (W∞ - W(root)) - m log W∞ + ∑_j log W'(x_j) + q log W(x₀)` |

The factor of the species not sampled is a power `q` and is kept by its logarithm. The quotient of
factorials is the product of its `n - 1`, `n - 2` or `n` factors, so the value does not go through
`log m!`. `W`, `W'`, `W∞ - W` are the programs of `Exec/BDStable.lean`, which keep their digits when
the two rates are near and take any death rate. `m < n` is not checked here.

`Exec/DiversifiedCorrect.lean` proves that over the real numbers they are the log-densities. Core
library only.
-/

namespace PhyloLean

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-- `log ((q + k)! / q!)`, the sum of `k` logarithms. -/
def logFactFrom (q k : Nat) : α := sumL ((List.range k).map fun i => log (ofNat (q + i + 1)))

/-- `log ((q + k)! / (q! R))`, `R = n! (n - 1)! / 2^(n-1)` the number of ranked trees. -/
def logDivConst (n q k : Nat) : α :=
  logFactFrom q k + ofNat (n - 1) * log (ofNat 2) - logFact n - logFact (n - 1)

/-- **`log` of the birth-death prior under diversified sampling given the origin `T`**, `m` species
at the present. -/
def logBDDivOriginS (b d : α) (m : Nat) (T : α) (t : HTree α ι) : α :=
  let n := leafCount t
  let x := sortedHeights t
  let w := log (bdWS b d 1 T)
  logDivConst n (m - n) (n - 1) + sumL (x.map fun h => logBDdWS b d 1 h - w)
    + ofNat (m - n) * (log (bdWS b d 1 (x.headD T)) - w)

/-- **`log` of the density of the heights below the root under the birth-death prior with
diversified sampling given the root age**, the root age the height of the tree and `m` species at
the present. -/
def logBDDivRootS (b d : α) (m : Nat) (t : HTree α ι) : α :=
  let n := leafCount t
  let x := (sortedHeights t).dropLast
  let w := log (bdWS b d 1 (height t))
  logDivConst n (m - n) (n - 2) + sumL (x.map fun h => logBDdWS b d 1 h - w)
    + ofNat (m - n) * (log (bdWS b d 1 (x.headD (height t))) - w)

/-- **`log` of the birth-death prior under diversified sampling given the numbers of species `m`
and of taxa only**, the time of origin integrated out. -/
def logBDDivTaxaS (b d : α) (m : Nat) (t : HTree α ι) : α :=
  let n := leafCount t
  let x := sortedHeights t
  logDivConst n (m - n) n + logBDGapS b d 1 (x.getLastD 0) - ofNat m * log (bdWInfS b d 1)
    + sumL (x.map (logBDdWS b d 1)) + ofNat (m - n) * log (bdWS b d 1 (x.headD 0))

end HTree

end PhyloLean
