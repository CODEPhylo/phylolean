import PhyloLean.Exec.Density

/-!
# Reference log-densities of the fossilized birth-death priors, as programs

The fossilized birth-death prior on a sampled-ancestor tree, **given the taxa and their sampling
ages**: the law a sampler targets when the dated taxa are fixed and it moves the topology, the
branching times and which fossils are sampled ancestors. PhyloSpec's `FossilizedBirthDeath` is bound
to the forms given the root age (`fbdGivenAges`) and with the origin integrated out
(`fbdGivenAgesTaxa`). Written with the core library only and
generic in the numbers `α`, as `Exec/Density.lean`, so that it runs over `Float`.

**The tree.** An `HTree α ι` in the form of the universal tree space (`BirthDeath/OrientedSA`): a
sampled ancestor is a leaf on a branch of length zero, its age the height of its parent; that
parent is not a branching (`isAncestorNode`).

**The density.** On labelled unoriented sampled-ancestor trees with `n` samples, `k` of them
sampled ancestors, sampling without removal (`r = 0`):

    2^{n-1} · (ψ/2)^k · ∏_{tips i} w(d_i) · ∏_{branchings j} λ g(x_j) · (origin factor) / Ψ-value

`w(0) = 4ρ`, `w(s) = ψ p₀(s) / g(s)`, `g = 1/B²`. The normaliser is a value of the polynomial
`Ψ` of the ages (`agesPolyL`, the library's `agesPoly`): from `Ψ₀ = (m-1)! (4ρ)^m y^m`, `m` the
number of samples at the present, each fossil age `s`, youngest first, maps
`Ψ ↦ (y - u(s)) (ψ + w(s) (y - u(s))) Ψ'`, with `u(t) = λ ∫₀ᵗ g`.

| Program | Law | Origin factor / Ψ-value |
|---|---|---|
| `logFBDOriginAges` | `saPrior`, given the origin `T` | `1 / Ψ'(u(T))` |
| `logFBDRootAges` | `saRootPrior` (`fbdGivenAges`), given the root age `R`, the root a branching, not counted among the `j` | `1 / Ψ''(u(R))` |
| `logFBDAges` | `fbdAgesLaw` (`fbdGivenAgesTaxa`), the origin integrated out | `λ Ḡ(x_top) / Ψ(λ Ḡ(0))`, `Ḡ(h) = ∫_h^∞ g` |

`logFBDOriginNorm`, `logFBDRootNorm` and `logFBDAgesNorm` are the logs of the normalisers
themselves, the masses `Z_T(d)`, `Z_R(d)`, `Z_∞(d)` of the labelled unoriented trees with the ages
`d`: a log-density plus its normaliser is the log of the product of the tree's factors, which is
what a density of the tree and the ages jointly is made of.

The normalisers are those of `fbdOriginAgesNorm_eq_rec`, `fbdRootAgesNorm_eq_rec` and
`fbdAgesNorm_eq_rec` (`BirthDeath/Forward/FossilAgesCPP.lean`), which hold for nonnegative ages
with distinct nonzero values and at least one sample at the present.

**Small trees only.** `Ψ` is kept by its coefficients in `y`, and its value is a sum of terms of
alternating sign; in floating point every digit is lost beyond about twenty taxa. These programs
are the ones the proofs are about; `Exec/FBDStable` computes the same values without cancellation,
for trees of any size, and is what `phylospec-ref` runs.
-/

namespace PhyloLean

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-! ### The functions of the birth-death-sampling process -/

/-- `c₁ = √((λ - μ - ψ)² + 4λψ)`, the square root as `exp (log · / 2)`. -/
def fbdC1 (lam mu psi : α) : α :=
  exp (log ((lam - mu - psi) * (lam - mu - psi) + ofNat 4 * lam * psi) / ofNat 2)

/-- `c₂ = -(λ - μ - 2λρ - ψ) / c₁`. -/
def fbdC2 (lam mu psi rho : α) : α :=
  -(lam - mu - ofNat 2 * lam * rho - psi) / fbdC1 lam mu psi

/-- `B(t) = e^{-c₁ t/2} (1 - c₂) + e^{c₁ t/2} (1 + c₂)`. -/
def fbdB (lam mu psi rho t : α) : α :=
  exp (-(fbdC1 lam mu psi * t / ofNat 2)) * (1 - fbdC2 lam mu psi rho)
    + exp (fbdC1 lam mu psi * t / ofNat 2) * (1 + fbdC2 lam mu psi rho)

/-- `B'(t)`. -/
def fbdB' (lam mu psi rho t : α) : α :=
  fbdC1 lam mu psi / ofNat 2 * (exp (fbdC1 lam mu psi * t / ofNat 2) * (1 + fbdC2 lam mu psi rho)
    - exp (-(fbdC1 lam mu psi * t / ofNat 2)) * (1 - fbdC2 lam mu psi rho))

/-- `g = 1 / B²`. -/
def fbdG (lam mu psi rho t : α) : α := 1 / (fbdB lam mu psi rho t * fbdB lam mu psi rho t)

/-- `p₀ = (λ + μ + ψ - 2 B'/B) / (2λ)`: the probability that a lineage at the height `t` leaves no
sample. -/
def fbdP0 (lam mu psi rho t : α) : α :=
  (lam + mu + psi - ofNat 2 * (fbdB' lam mu psi rho t / fbdB lam mu psi rho t)) / (ofNat 2 * lam)

/-- `Ḡ(h) = ∫_h^∞ g = 1 / (c₁ (1 + c₂) ((1 - c₂) + (1 + c₂) e^{c₁ h}))`. -/
def fbdGTail (lam mu psi rho h : α) : α :=
  1 / (fbdC1 lam mu psi * (1 + fbdC2 lam mu psi rho) *
    ((1 - fbdC2 lam mu psi rho) + (1 + fbdC2 lam mu psi rho) * exp (fbdC1 lam mu psi * h)))

/-- `u(t) = λ (Ḡ(0) - Ḡ(t)) = λ ∫₀ᵗ g`. -/
def fbdU (lam mu psi rho t : α) : α :=
  lam * (fbdGTail lam mu psi rho 0 - fbdGTail lam mu psi rho t)

/-- The factor of a tip sampled at the height `y`, without removal: `4ρ` at the present,
`ψ p₀(y) / g(y)` for a fossil. -/
def fbdTip (lam mu psi rho y : α) : α :=
  if beq y 0 then ofNat 4 * rho else psi * fbdP0 lam mu psi rho y / fbdG lam mu psi rho y

/-! ### Polynomials by their coefficients, lowest degree first -/

/-- The value at `x`. -/
def polyEval (x : α) : List α → α
  | [] => 0
  | a :: p => a + x * polyEval x p

/-- `k a_0, (k + 1) a_1, …`. -/
def polyDerivFrom : Nat → List α → List α
  | _, [] => []
  | k, a :: p => ofNat k * a :: polyDerivFrom (k + 1) p

/-- The derivative. -/
def polyDeriv : List α → List α
  | [] => []
  | _ :: p => polyDerivFrom 1 p

/-- The sum. -/
def polyAdd : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- `(a + b y) P`. -/
def polyMulLin (a b : α) (p : List α) : List α :=
  polyAdd (p.map (a * ·)) (0 :: p.map (b * ·))

/-- `x^k`. -/
def powN (x : α) : Nat → α
  | 0 => 1
  | k + 1 => x * powN x k

/-- `k!` as a natural number. -/
def factN : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factN k

/-- One fossil at the age `s`: `Ψ ↦ (y - u(s)) (ψ + w(s) (y - u(s))) Ψ'` (`agesStep` at `r = 0`). -/
def agesStepL (lam mu psi rho s : α) (p : List α) : List α :=
  polyMulLin (-(fbdU lam mu psi rho s)) 1
    (polyMulLin (psi - fbdTip lam mu psi rho s * fbdU lam mu psi rho s) (fbdTip lam mu psi rho s)
      (polyDeriv p))

/-- `Ψ` after the fossil ages `L`, youngest first, from `Ψ₀ = (m - 1)! (4ρ)^m y^m` (`agesPoly`). -/
def agesPolyL (lam mu psi rho : α) (m : Nat) (L : List α) : List α :=
  L.foldl (fun p s => agesStepL lam mu psi rho s p)
    (List.replicate m 0 ++ [ofNat (factN (m - 1)) * powN (ofNat 4 * rho) m])

/-! ### The sampled-ancestor tree -/

/-- A leaf at the height `h`: below a node at `h`, a sampled ancestor. -/
def isZeroLeaf (h : α) : HTree α ι → Bool
  | leaf _ t => beq t h
  | node _ _ _ => false

/-- The number of sampled ancestors: the nodes with a zero-length leaf. -/
def ancestorCount : HTree α ι → Nat
  | leaf _ _ => 0
  | node h l r =>
    if isZeroLeaf h l then 1 + ancestorCount r
    else if isZeroLeaf h r then 1 + ancestorCount l
    else ancestorCount l + ancestorCount r

/-- The sampling ages of the tips that are not sampled ancestors. -/
def tipAges : HTree α ι → List α
  | leaf _ t => [t]
  | node h l r =>
    if isZeroLeaf h l then tipAges r
    else if isZeroLeaf h r then tipAges l
    else tipAges l ++ tipAges r

/-- The heights of the branchings: the nodes with no zero-length leaf, the root's first. -/
def branchHeights : HTree α ι → List α
  | leaf _ _ => []
  | node h l r =>
    if isZeroLeaf h l then branchHeights r
    else if isZeroLeaf h r then branchHeights l
    else h :: (branchHeights l ++ branchHeights r)

/-- The fossil ages, the nonzero sampling ages, in increasing order. -/
def fossilAgesL (t : HTree α ι) : List α :=
  ((leafHeights t).filter fun d => !beq d 0).mergeSort ble

/-- The number of samples at the present. -/
def extantCount (t : HTree α ι) : Nat := ((leafHeights t).filter fun d => beq d 0).length

/-- `Ψ` of the tree's ages. -/
def treePoly (lam mu psi rho : α) (t : HTree α ι) : List α :=
  agesPolyL lam mu psi rho (extantCount t) (fossilAgesL t)

/-- The part of the log-density common to the three laws: `(n - 1) log 2 + k log (ψ/2) +
∑_{tips} log w(d_i)`. -/
def logFBDTaxa (lam mu psi rho : α) (t : HTree α ι) : α :=
  ofNat (leafCount t - 1) * log (ofNat 2) + ofNat (ancestorCount t) * log (psi / ofNat 2)
    + sumL ((tipAges t).map fun d => log (fbdTip lam mu psi rho d))

/-- `∑ log (λ g(x))` over the heights `x`. -/
def logBranchings (lam mu psi rho : α) (x : List α) : α :=
  sumL (x.map fun h => log (lam * fbdG lam mu psi rho h))

/-- **`log` of the normaliser given the origin `T`**, `Z_T(d) = g(T) Ψ'(u(T)) / 2^{n-1}`: the mass
of the labelled unoriented sampled-ancestor trees with the sampling ages `d` (`saMeasure`,
`fbdOriginAgesNorm_eq_rec`). -/
def logFBDOriginNorm (lam mu psi rho T : α) (t : HTree α ι) : α :=
  log (fbdG lam mu psi rho T)
    + log (polyEval (fbdU lam mu psi rho T) (polyDeriv (treePoly lam mu psi rho t)))
    - ofNat (leafCount t - 1) * log (ofNat 2)

/-- **`log` of the normaliser given the root age**, the height `R` of the root:
`Z_R(d) = Ψ''(u(R)) / 2^{n-1}` (`saRootMeasure`, `fbdRootAgesNorm_eq_rec`). -/
def logFBDRootNorm (lam mu psi rho : α) (t : HTree α ι) : α :=
  log (polyEval (fbdU lam mu psi rho (height t))
      (polyDeriv (polyDeriv (treePoly lam mu psi rho t))))
    - ofNat (leafCount t - 1) * log (ofNat 2)

/-- **`log` of the normaliser with the origin integrated out**,
`Z_∞(d) = Ψ(λ Ḡ(0)) / (λ 2^{n-1})` (`fbdAgesMeasure`, `fbdAgesNorm_eq_rec`). -/
def logFBDAgesNorm (lam mu psi rho : α) (t : HTree α ι) : α :=
  log (polyEval (lam * fbdGTail lam mu psi rho 0) (treePoly lam mu psi rho t))
    - log lam - ofNat (leafCount t - 1) * log (ofNat 2)

/-- **`log` of the fossilized birth-death density given the taxa, their ages and the origin `T`**
(`saPrior`), on labelled unoriented sampled-ancestor trees:
`2^{n-1} (ψ/2)^k ∏ w(d_i) ∏_j λ g(x_j) / Ψ'(u(T))`. -/
def logFBDOriginAges (lam mu psi rho T : α) (t : HTree α ι) : α :=
  logFBDTaxa lam mu psi rho t + logBranchings lam mu psi rho (branchHeights t)
    - log (polyEval (fbdU lam mu psi rho T) (polyDeriv (treePoly lam mu psi rho t)))

/-- **`log` of the fossilized birth-death density given the taxa, their ages and the root age**
(`saRootPrior`, the kernel `fbdGivenAges`), the root age the height `R` of the root, a branching:
`2^{n-1} (ψ/2)^k ∏ w(d_i) ∏_{j below the root} λ g(x_j) / Ψ''(u(R))`. -/
def logFBDRootAges (lam mu psi rho : α) (t : HTree α ι) : α :=
  logFBDTaxa lam mu psi rho t + logBranchings lam mu psi rho (branchHeights t).tail
    - log (polyEval (fbdU lam mu psi rho (height t))
        (polyDeriv (polyDeriv (treePoly lam mu psi rho t))))

/-- **`log` of the fossilized birth-death density given the taxa and their ages, the origin
integrated out** under the improper uniform prior (`fbdAgesLaw`):
`2^{n-1} (ψ/2)^k ∏ w(d_i) ∏_j λ g(x_j) · λ Ḡ(x_top) / Ψ(λ Ḡ(0))`. -/
def logFBDAges (lam mu psi rho : α) (t : HTree α ι) : α :=
  logFBDTaxa lam mu psi rho t + logBranchings lam mu psi rho (branchHeights t)
    + log (lam * fbdGTail lam mu psi rho (height t))
    - log (polyEval (lam * fbdGTail lam mu psi rho 0) (treePoly lam mu psi rho t))

end HTree

end PhyloLean
