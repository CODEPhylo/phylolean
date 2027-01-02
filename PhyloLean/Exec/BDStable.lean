import PhyloLean.Exec.BDTaxaLaw
import PhyloLean.Exec.EpochBD

/-!
# The constant-rate birth-death programs with no cancellation

`logBDTaxa`, `logBDRoot`, `logBDOrigin`, `logBDTaxaOrigin` and `logBDTaxaRoot` (`Exec/Density.lean`,
`Exec/BDTaxaLaw.lean`) compute `F(t) = 1 + ρ b (e^{(b - d) t} - 1) / (b - d)`. In floating point
`e^{(b - d) t} - 1` loses the digits of `(b - d) t` below the rounding of `1`, so the value is wrong
when `d` is near `b` and not equal to it; `1 - 1/F` loses digits where `F` is near `1`, and
`W∞ - (1 - 1/F)` where `F` is near its limit; and `e^{(b - d) t}` overflows for large `(b - d) t`.
The programs here are the same functions written with no difference of near numbers.

**The form.** As in `Exec/EpochBD.lean` with one epoch and no serial sampling. With `c = |b - d|`,
`E = e^{-c t}`, `S = (1 - E) / (2 c)` (`t / 2` at `c = 0`; `regSx`, which is accurate for small
`c t`), `a = 2 ρ b` for `d ≤ b` and `2 (ρ b + (d - b))` for `d > b`, and `β = E + a S`:

| Program | Function | Value |
|---|---|---|
| `logBDFS` | `log F` | `c t + log β` for `d ≤ b`, `log β` for `d > b` |
| `logBDdWS` | `log (F' / F²)` | `log (ρ b) - c t - 2 log β` |
| `bdWS` | `W = 1 - 1/F` | `2 ρ b S / β` |
| `bdWInfS` | `W∞` | `2 ρ b / a` |
| `logBDGapS` | `log (W∞ - W)` | `log (2 ρ b) - c t - log (a β)` |

The differences taken are that of the two rates and the `1 - E` of `S`, which `regSx` computes
through `(1 - E) / (-log E)` for small `c t`. Every other term is nonnegative. Where `F` is near
`1`, `log F` is accurate to the rounding of `1` and not of itself.

| Program | Same function as |
|---|---|
| `logBDTaxaS b d ρ t` | `logBDTaxa b d ρ t` |
| `logBDRootS b d ρ t` | `logBDRoot b d ρ t` |
| `logBDOriginS b d ρ T t` | `logBDOrigin b d ρ T t` |
| `logBDTaxaOriginS b d ρ T t` | `logBDTaxaOrigin b d ρ T t`, in the form `log (W(T)^{n-1} / F(T))` |
| `logBDTaxaRootS b d ρ R t` | `logBDTaxaRoot b d ρ R t`, in the form `log ((n - 1) W(R)^{n-2} / F(R)²)` |

`Exec/BDStableCorrect.lean` proves over the real numbers that they are, and so that they are the
log-densities and the log-probabilities the others are proved to be. Core library only.
-/

namespace PhyloLean

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-! ### The functions of the model -/

/-- `c = |b - d|`. -/
def bdCS (b d : α) : α := if ble d b then b - d else d - b

/-- `a = c + 2 ρ b - (b - d)`: `2 ρ b` for `d ≤ b` and `2 (ρ b + (d - b))` for `d > b`. -/
def bdAS (b d ρ : α) : α :=
  if ble d b then ofNat 2 * (ρ * b) else ofNat 2 * (ρ * b + (d - b))

/-- `β = E + a S`: `F e^{-(b - d) t}` for `d ≤ b` and `F` for `d > b`. -/
def bdBetaS (b d ρ t : α) : α := regBetax (bdCS b d) (bdAS b d ρ) t

/-- `log F`. -/
def logBDFS (b d ρ t : α) : α :=
  if ble d b then bdCS b d * t + log (bdBetaS b d ρ t) else log (bdBetaS b d ρ t)

/-- `log (F' / F²)`. -/
def logBDdWS (b d ρ t : α) : α :=
  log (ρ * b) - bdCS b d * t - ofNat 2 * log (bdBetaS b d ρ t)

/-- `W = 1 - 1/F`. -/
def bdWS (b d ρ t : α) : α := ofNat 2 * (ρ * b) * regSx (bdCS b d) t / bdBetaS b d ρ t

/-- `W∞`, the limit of `W`. -/
def bdWInfS (b d ρ : α) : α := ofNat 2 * (ρ * b) / bdAS b d ρ

/-- `log (W∞ - W)`. -/
def logBDGapS (b d ρ t : α) : α :=
  log (ofNat 2 * (ρ * b)) - bdCS b d * t - log (bdAS b d ρ * bdBetaS b d ρ t)

/-! ### The densities -/

/-- **`log` of PhyloSpec's `BirthDeath(birthRate, deathRate, samplingProbability, taxa)`**,
conditioned on the number of taxa only: `logBDTaxa` with no cancellation. -/
def logBDTaxaS (b d ρ : α) (t : HTree α ι) : α :=
  let x := sortedHeights t
  let n := leafCount t
  ofNat (n - 1) * log (ofNat 2) - logFact (n - 1)
    + logBDGapS b d ρ (x.getLastD 0) - ofNat n * log (bdWInfS b d ρ)
    + sumL (x.map (logBDdWS b d ρ))

/-- **`log` of the density of the heights below the root under PhyloSpec's `BirthDeath(birthRate,
deathRate, samplingProbability, rootAge)`**, the root age the root height: `logBDRoot` with no
cancellation. -/
def logBDRootS (b d ρ : α) (t : HTree α ι) : α :=
  let n := leafCount t
  let w := log (bdWS b d ρ (height t))
  logFact (n - 2) + ofNat (n - 1) * log (ofNat 2) - logFact n - logFact (n - 1)
    + sumL ((sortedHeights t).dropLast.map fun h => logBDdWS b d ρ h - w)

/-- **`log` of the birth-death prior given the origin `T` and the number of taxa**, all the tips at
the present: `logBDOrigin` with no cancellation. -/
def logBDOriginS (b d ρ T : α) (t : HTree α ι) : α :=
  let n := leafCount t
  let w := log (bdWS b d ρ T)
  ofNat (n - 1) * log (ofNat 2) - logFact n
    + sumL ((sortedHeights t).map fun h => logBDdWS b d ρ h - w)

/-! ### The number of taxa -/

/-- **`log` of the probability of the number of taxa of the tree given the origin `T` and a sampled
tip**: `W(T)^{n-1} / F(T)`, as `W' / b / (1 - p₀) = 1 / F`. -/
def logBDTaxaOriginS (b d ρ T : α) (t : HTree α ι) : α :=
  ofNat (leafCount t - 1) * log (bdWS b d ρ T) - logBDFS b d ρ T

/-- **`log` of the probability of the number of taxa of the tree given the root age `R` and a
sampled tip on each side of the root**: `(n - 1) W(R)^{n-2} / F(R)²`. -/
def logBDTaxaRootS (b d ρ R : α) (t : HTree α ι) : α :=
  let n := leafCount t
  log (ofNat (n - 1)) + ofNat (n - 2) * log (bdWS b d ρ R) - ofNat 2 * logBDFS b d ρ R

end HTree

end PhyloLean
