import PhyloLean.Exec.FBD

/-!
# The fossilized birth-death laws given the number of taxa, as programs

The number of taxa is given and the tree and the sampling ages are random. `Exec/FBD` has the laws
given the ages, which PhyloSpec's `FossilizedBirthDeath` is bound to; here are the two laws given the
number of taxa (`Spec/Bindings`, not PhyloSpec bindings), without removal, on a tree with sampled
ancestors written as leaves on branches of length zero:

* `logFBDRootCount λ μ ψ ρ t`: given the root age `R`, the height of the tree, and the number
  `n` of taxa, a sample on each side of the root (`fossilizedBirthDeath`, `fbdTreeLaw`):
  `2^{n-1}/n! · g(R)² (ψ/2)^k ∏ w(d_i) ∏_{j below the root} λ g(x_j) / Z_n(R)`,
  `Z_n(R) = ∑_{i=1}^{n-1} q_i q_{n-i}`, `q_i = [zⁱ] p₀(R; λ, μ, ψ(1-z), ρ(1-z))`
  (`fbdNorm_eq_sum`);
* `logFBDTaxaCount λ μ ψ ρ t`: given the number `n` of taxa, a sample at the present, the origin
  integrated out under the improper uniform prior (`fossilizedBirthDeathTaxa`, `fbdTaxaLaw`):
  `2^{n-1}/n! · Ḡ(M) (ψ/2)^k ∏ w(d_i) ∏_j λ g(x_j) / Z_n`, `M` the height of the tree,
  `Z_n = [zⁿ] log((1 + c₂(ψ(1-z), ρ)) / (1 + c₂(ψ(1-z), ρ(1-z)))) / λ`.

The densities are those of the tree and the ages jointly, on labelled unoriented sampled-ancestor
trees. The normalisers are coefficients of power series in `z`: the closed forms are evaluated in
truncated power series (`sMul`, `sInv`, `sSqrt`, `sExp`, `sLog`, by the usual recurrences).

**Not proved**: that these programs compute the densities of the laws. They are checked
numerically against the densities displayed for the laws (`@[law_display]`, proved), with
the coefficients by a discrete Fourier transform (`scripts/fbd_count_check.py`).

**Small trees only**: the recurrences are quadratic in `n` on lists and subtract; in floating
point they lose accuracy as `n` grows.
-/

namespace PhyloLean

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-! ### Truncated power series, a list of coefficients of fixed length -/

/-- The coefficient of `zⁱ`. -/
def sGet (a : List α) (i : Nat) : α := a.getD i 0

/-- The constant `c`, to order `N`. -/
def sConst (N : Nat) (c : α) : List α := c :: List.replicate N 0

/-- `c₀ + c₁ z`, to order `N`. -/
def sLin (N : Nat) (c0 c1 : α) : List α := (c0 :: c1 :: List.replicate N 0).take (N + 1)

def sAdd (a b : List α) : List α := List.zipWith (· + ·) a b

def sSub (a b : List α) : List α := List.zipWith (· - ·) a b

def sNeg (a : List α) : List α := a.map fun x => -x

def sScale (c : α) (a : List α) : List α := a.map fun x => c * x

/-- The product, truncated. -/
def sMul (a b : List α) : List α :=
  (List.range a.length).map fun k =>
    sumL ((List.range (k + 1)).map fun i => sGet a i * sGet b (k - i))

/-- A series built coefficient by coefficient from those before. -/
def sRec (len : Nat) (step : List α → Nat → α) : List α :=
  (List.range len).foldl (fun b k => b ++ [step b k]) []

/-- `1 / a`: `b₀ = 1/a₀`, `b_k = -(∑_{i=1}^k a_i b_{k-i}) / a₀`. -/
def sInv (a : List α) : List α :=
  sRec a.length fun b k =>
    match k with
    | 0 => 1 / sGet a 0
    | k + 1 => -(sumL ((List.range (k + 1)).map fun j => sGet a (j + 1) * sGet b (k - j)))
        / sGet a 0

/-- `√a`: `b₀ = √a₀`, `b_k = (a_k - ∑_{i=1}^{k-1} b_i b_{k-i}) / (2 b₀)`. -/
def sSqrt (a : List α) : List α :=
  sRec a.length fun b k =>
    match k with
    | 0 => exp (log (sGet a 0) / ofNat 2)
    | k + 1 => (sGet a (k + 1)
        - sumL ((List.range k).map fun j => sGet b (j + 1) * sGet b (k - j)))
        / (ofNat 2 * sGet b 0)

/-- `exp a`: `b₀ = exp a₀`, `k b_k = ∑_{i=1}^k i a_i b_{k-i}`. -/
def sExp (a : List α) : List α :=
  sRec a.length fun b k =>
    match k with
    | 0 => exp (sGet a 0)
    | k + 1 => sumL ((List.range (k + 1)).map fun j =>
        ofNat (j + 1) * sGet a (j + 1) * sGet b (k - j)) / ofNat (k + 1)

/-- `log a`: `b₀ = log a₀`, `b_k = (a_k - (∑_{i=1}^{k-1} i b_i a_{k-i}) / k) / a₀`. -/
def sLog (a : List α) : List α :=
  sRec a.length fun b k =>
    match k with
    | 0 => log (sGet a 0)
    | k + 1 => (sGet a (k + 1) - sumL ((List.range k).map fun j =>
        ofNat (j + 1) * sGet b (j + 1) * sGet a (k - j)) / ofNat (k + 1)) / sGet a 0

/-! ### The normalisers -/

/-- `λ - μ - ψ(1 - z)` and `c₁` at the sampling rate `ψ(1 - z)`, to order `N`. -/
def fbdC1Series (lam mu psi : α) (N : Nat) : List α × List α :=
  let psiz := sLin N psi (-psi)
  let a := sSub (sConst N (lam - mu)) psiz
  (a, sSqrt (sAdd (sMul a a) (sScale (ofNat 4 * lam) psiz)))

/-- `p₀(R; λ, μ, ψ(1 - z), ρ(1 - z))` as a power series in `z`, to order `N`: the generating
function of the number of samples of a lineage of age `R`. -/
def fbdP0Series (lam mu psi rho R : α) (N : Nat) : List α :=
  let psiz := sLin N psi (-psi)
  let rhoz := sLin N rho (-rho)
  let (a, c1) := fbdC1Series lam mu psi N
  let c2 := sNeg (sMul (sSub a (sScale (ofNat 2 * lam) rhoz)) (sInv c1))
  let e := sExp (sScale (-R) c1)
  let one := sConst N (1 : α)
  let lo := sMul e (sSub one c2)
  let num := sSub (sAdd one c2) lo
  let den := sAdd (sAdd one c2) lo
  sScale (1 / (ofNat 2 * lam))
    (sSub (sAdd (sConst N (lam + mu)) psiz) (sMul c1 (sMul num (sInv den))))

/-- **`Z_n(R) = ∑_{i=1}^{n-1} q_i q_{n-i}`**: the probability of `n` samples with a sample on each
side of a root of age `R`. -/
def fbdRootCountNorm (lam mu psi rho R : α) (n : Nat) : α :=
  let q := fbdP0Series lam mu psi rho R n
  sumL ((List.range (n - 1)).map fun j => sGet q (j + 1) * sGet q (n - 1 - j))

/-- **`Z_n = [zⁿ] log((1 + c₂(ψ(1-z), ρ)) / (1 + c₂(ψ(1-z), ρ(1-z)))) / λ`**: the mass of the trees
with `n` samples, one at the present, the origin integrated out. -/
def fbdTaxaCountNorm (lam mu psi rho : α) (n : Nat) : α :=
  let rhoz := sLin n rho (-rho)
  let (a, c1) := fbdC1Series lam mu psi n
  let inv := sInv c1
  let one := sConst n (1 : α)
  let c2a := sNeg (sMul (sSub a (sConst n (ofNat 2 * lam * rho))) inv)
  let c2b := sNeg (sMul (sSub a (sScale (ofNat 2 * lam) rhoz)) inv)
  sGet (sLog (sMul (sAdd one c2a) (sInv (sAdd one c2b)))) n / lam

/-! ### The densities -/

/-- **`log` of the fossilized birth-death density given the root age and the number of taxa**
(`fossilizedBirthDeath`),
the root age the height of the root, a branching: the density of the tree and the sampling ages on
labelled unoriented sampled-ancestor trees. -/
def logFBDRootCount (lam mu psi rho : α) (t : HTree α ι) : α :=
  logFBDTaxa lam mu psi rho t + logBranchings lam mu psi rho (branchHeights t).tail
    + ofNat 2 * log (fbdG lam mu psi rho (height t)) - logFact (leafCount t)
    - log (fbdRootCountNorm lam mu psi rho (height t) (leafCount t))

/-- **`log` of the fossilized birth-death density given the number of taxa** (`fossilizedBirthDeathTaxa`),
the origin integrated out: the density of the tree and the sampling ages on labelled unoriented
sampled-ancestor trees. -/
def logFBDTaxaCount (lam mu psi rho : α) (t : HTree α ι) : α :=
  logFBDTaxa lam mu psi rho t + logBranchings lam mu psi rho (branchHeights t)
    + log (fbdGTail lam mu psi rho (height t)) - logFact (leafCount t)
    - log (fbdTaxaCountNorm lam mu psi rho (leafCount t))

end HTree

end PhyloLean
