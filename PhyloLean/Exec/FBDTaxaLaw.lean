import PhyloLean.Exec.FBDStable

/-!
# The density of the taxa of the fossilized birth-death process, as programs

The density of the tree and its sampling ages jointly is the tree prior given the taxa and their
ages times the law of the taxa (`BirthDeath/Forward/FBDTaxaOrigin`, `FBDTaxaRoot`, #103). These
programs compute the log of the density of the taxa of a tree, the taxa labelled:

| Program | Value |
|---|---|
| `logFBDTaxaOrigin λ μ ψ ρ T t` | `log (2^{n-1}/n! · Z_T(d) / (1 - p₀(T)))`: the law given the origin and a sample |
| `logFBDTaxaRoot λ μ ψ ρ t` | `log (2^{n-1}/n! · g(R)² · Z_R(d) / (1 - p₀(R))²)`, `R` the height of the tree: the law given the root age and a sample on each side of the root |

`Exec/FBDTaxaLawCorrect` proves that over the real numbers these are the densities of
`fbdTaxaOriginLaw` and `fbdTaxaRootLaw`.
-/

namespace PhyloLean

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-- The log of the density of the taxa given the origin `T` and a sample. -/
def logFBDTaxaOrigin (lam mu psi rho T : α) (t : HTree α ι) : α :=
  ofNat (leafCount t - 1) * log (ofNat 2) - logFact (leafCount t)
    + logFBDOriginNormS lam mu psi rho T t - log (1 - fbdP0 lam mu psi rho T)

/-- The log of the density of the taxa given the root age, the height of the tree, and a sample on
each side of the root. -/
def logFBDTaxaRoot (lam mu psi rho : α) (t : HTree α ι) : α :=
  ofNat (leafCount t - 1) * log (ofNat 2) - logFact (leafCount t)
    + (log (fbdG lam mu psi rho (height t)) + log (fbdG lam mu psi rho (height t)))
    + logFBDRootNormS lam mu psi rho t
    - (log (1 - fbdP0 lam mu psi rho (height t)) + log (1 - fbdP0 lam mu psi rho (height t)))

end HTree

end PhyloLean
