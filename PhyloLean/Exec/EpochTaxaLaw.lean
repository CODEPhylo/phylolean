import PhyloLean.Exec.EpochFBDStable

/-!
# The density of the taxa with rates by epoch, as programs

The density of the tree and its taxa jointly is the tree prior given the taxa times the law of the
taxa. With rates constant within epochs the tree priors are `logEpochBDOrigin`, `logEpochBDRoot`
(`Exec/EpochBD`, all the taxa at the present), `logEpochFBDOriginAgesS` and `logEpochFBDRootAgesS`
(`Exec/EpochFBDStable`). These programs compute the log of the density of the taxa of a tree
(`BirthDeath/Forward/EpochTaxaLaw`, `EpochBDTaxaLaw`, #112):

| Program | Value |
|---|---|
| `logEpochSampled` | `log (1 - p₀(t))` |
| `logEpochBDTaxaOrigin` | `log ((4ρ)ⁿ g(T) u(T)^{n-1} / (1 - p₀(T)))`: the number of taxa given the origin and a sampled tip |
| `logEpochBDTaxaRoot` | `log ((n - 1) (4ρ)ⁿ g(R)² u(R)^{n-2} / (1 - p₀(R))²)`, `R` the height of the tree: given the root age and a sampled tip on each side of the root |
| `logEpochFBDTaxaOrigin` | `log (2^{n-1}/n! · Z_T(d) / (1 - p₀(T)))`: the number of taxa and their ages `d`, given the origin and a sample |
| `logEpochFBDTaxaRoot` | `log (2^{n-1}/n! · g(R)² · Z_R(d) / (1 - p₀(R))²)`: the same given the root age and a sample on each side of the root |

They use the closed forms of `Exec/EpochBD`, which hold for a sampling rate of `0` and for `λ = μ`,
and the normalisers of `Exec/EpochFBDStable`, so they are for trees of any size. `1 - p₀` is
computed as it is, not by subtracting `p₀`. The rates are from the present backwards, one for each
epoch, and a change time belongs to the older epoch. `Exec/EpochTaxaLawCorrect` proves that over the
real numbers they are the densities of the laws.
-/

namespace PhyloLean
namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-- `log (1 - p₀(t))`. -/
def logEpochSampled (E : EpochTables α) (t : α) : α :=
  let r := sampAt E.samp t
  log (regSampledx r.lam r.mu r.psi r.rho (t - r.start))

/-- The log of the probability of the number of taxa of the tree, given the origin `T` and a sampled
tip, rates by epoch, no sampling through time. -/
def logEpochBDTaxaOrigin (lam mu c : List α) (rho T : α) (t : HTree α ι) : α :=
  let E := epochTables lam mu (lam.map fun _ => 0) c rho
  let n := leafCount t
  ofNat n * log (ofNat 4 * rho) + logBDG E.bd T + ofNat (n - 1) * log (epochBDU E.bd T)
    - logEpochSampled E T

/-- The log of the probability of the number of taxa of the tree, given the root age, the height of
the tree, and a sampled tip on each side of the root, rates by epoch, no sampling through time. -/
def logEpochBDTaxaRoot (lam mu c : List α) (rho : α) (t : HTree α ι) : α :=
  let E := epochTables lam mu (lam.map fun _ => 0) c rho
  let n := leafCount t
  let R := height t
  log (ofNat (n - 1)) + ofNat n * log (ofNat 4 * rho) + (logBDG E.bd R + logBDG E.bd R)
    + ofNat (n - 2) * log (epochBDU E.bd R) - (logEpochSampled E R + logEpochSampled E R)

/-- The log of the density of the taxa given the origin `T` and a sample, rates by epoch. -/
def logEpochFBDTaxaOrigin (lam mu psi c : List α) (rho T : α) (t : HTree α ι) : α :=
  ofNat (leafCount t - 1) * log (ofNat 2) - logFact (leafCount t)
    + logEpochFBDOriginNormS lam mu psi c rho T t
    - logEpochSampled (epochTables lam mu psi c rho) T

/-- The log of the density of the taxa given the root age, the height of the tree, and a sample on
each side of the root, rates by epoch. -/
def logEpochFBDTaxaRoot (lam mu psi c : List α) (rho : α) (t : HTree α ι) : α :=
  let E := epochTables lam mu psi c rho
  let R := height t
  ofNat (leafCount t - 1) * log (ofNat 2) - logFact (leafCount t) + (logBDG E.bd R + logBDG E.bd R)
    + logEpochFBDRootNormS lam mu psi c rho t - (logEpochSampled E R + logEpochSampled E R)

end HTree
end PhyloLean
