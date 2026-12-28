import PhyloLean.Exec.Density

/-!
# The birth-death prior given the origin and the density of its taxa, as programs

The birth-death density of the tree and its number of tips jointly, given the origin and a sampled
tip, is the birth-death prior given the origin and the number of taxa times the law of the number
of taxa (`BirthDeath/Forward/BDTaxaLaw`, #103). These programs compute the logs of the two:

| Program | Value |
|---|---|
| `logBDOrigin b d ρ T t` | the log-density of the birth-death prior given the origin `T` and the number of taxa: `log (2^{n-1}/n!) + ∑_j log (F'(x_j) / F(x_j)² / W(T))`, `W = 1 - 1/F` |
| `logBDTaxaOrigin b d ρ T t` | `log (W'(T) W(T)^{n-1} / b / (1 - p₀(T)))`: the probability of the `n` taxa of the tree given the origin and a sampled tip |

| `logBDTaxaRoot b d ρ R t` | `log ((n - 1) (W'(R)/b)² W(R)^{n-2} / (1 - p₀(R))²)`: the probability of the `n` taxa of the tree given the root age and a sampled tip on each side of the root |

`Exec/BDTaxaLawCorrect` proves that over the real numbers these are the density of `bdPrior` and
the mass of `bdTaxaOriginLaw`.
-/

namespace PhyloLean

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-- **`log` of the birth-death prior given the origin `T` and the number of taxa**, all the tips at
the present. -/
def logBDOrigin (b d ρ T : α) (t : HTree α ι) : α :=
  let n := leafCount t
  ofNat (n - 1) * log (ofNat 2) - logFact n
    + sumL ((sortedHeights t).map fun h =>
        log (ρ * b * exp ((b - d) * h)) - (log (bdFx b d ρ h) + log (bdFx b d ρ h))
          - log (1 - 1 / bdFx b d ρ T))

/-- **`log` of the probability of the number of taxa of the tree given the origin `T` and a sampled
tip**: `W'(T) W(T)^{n-1} / b` over `1 - p₀(T) = ρ e^{(b - d) T} / F(T)`. -/
def logBDTaxaOrigin (b d ρ T : α) (t : HTree α ι) : α :=
  log (ρ * b * exp ((b - d) * T)) - (log (bdFx b d ρ T) + log (bdFx b d ρ T))
    + ofNat (leafCount t - 1) * log (1 - 1 / bdFx b d ρ T) - log b
    - log (ρ * exp ((b - d) * T) / bdFx b d ρ T)

/-- **`log` of the probability of the number of taxa of the tree given the root age `R` and a
sampled tip on each side of the root**: `(n - 1) (W'(R)/b)² W(R)^{n-2}` over `(1 - p₀(R))²`,
with `1 - p₀(R) = ρ e^{(b - d) R} / F(R)`. -/
def logBDTaxaRoot (b d ρ R : α) (t : HTree α ι) : α :=
  let n := leafCount t
  let c := log (ρ * b * exp ((b - d) * R)) - (log (bdFx b d ρ R) + log (bdFx b d ρ R)) - log b
  let s := log (ρ * exp ((b - d) * R) / bdFx b d ρ R)
  log (ofNat (n - 1)) + (c + c) + ofNat (n - 2) * log (1 - 1 / bdFx b d ρ R) - (s + s)

end HTree

end PhyloLean
