import PhyloLean.Exec.Density

/-!
# The probability that the coalescent completes, as a program

With a population size whose intensity `I(t) = ∫₀ᵗ du / N(u)` has a finite limit `I∞` (a population
that was ever larger back in time, such as exponential growth at a negative rate), the coalescent
need not reach a common ancestor: it does with probability `Z < 1`, and the tree prior is the
coalescent conditioned on completing, with density `popDens / Z`.

`completionProb c us` is `Z` for the horizon `c = I∞` and the intensities `us` of the sampling ages,
computed forward in intensity time on the vector of probabilities of the number of lineages
(`Coalescent/PopulationForward.lean`): between sampling times the number of lineages is the
pure-death chain in which `k` lineages become `k - 1` at rate `C(k, 2)`, with transition
probabilities a sum of exponentials (`deathP`, with the coefficients `deathCoefRow`); at a sampling
time the new tips are added. It is generic in the numbers, runs over `Float` and is proved over `ℝ`
(`Exec/CompletionCorrect.lean`).

| Program | Meaning |
|---|---|
| `deathCoefRow j k` | the coefficients `a_{k,0}, …, a_{k,k}` of `P(k → j over Δ) = Σᵢ a_{k,i} e^{-C(i,2) Δ}` |
| `deathP k j Δ` | the probability of going from `k` lineages to `j` over the intensity `Δ` |
| `advanceX Δ m v` | the vector `v`, carried over `Δ`, with `m` new tips |
| `completionProb c us` | **the probability of completing before the intensity `c`**, the tips at the intensities `us` |
| `logExponentialCoalescentNeg N₀ g t` | `log` of PhyloSpec's `Coalescent(exponentialPopulationFunction(N₀, g), taxa)` at `g < 0` |

**For small trees only**; `Exec/CompletionStable` encloses `Z` for trees of any size, and is what
`phylospec-ref` runs. Over the real numbers the program is `Z` exactly. Over `Float` it is not
an engine's algorithm: the coefficients alternate in sign, so the sums cancel and `Z` comes with an
absolute error below `1e-14` (measured against exact arithmetic with up to 150 tips at the present;
with dated tips it is checked only on the small trees of the reference suite), whatever its size.
Its relative error is therefore about `1e-14 / Z`, and `Z` is small when the horizon `c` is short
against the number of tips: at `c = 0.05`, `Z ≈ 6e-9` with 10 tips (7 digits right),
`4e-14` with 20 (4 digits) and `1e-17` with 30 (none).
The cost is `O(n⁴)` operations for `n` tips as written.
-/

namespace PhyloLean

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-- `C(k, 2)` as a number. -/
def chooseTwo (k : Nat) : α := ofNat (k * (k - 1) / 2)

/-- The row for `k + 1` lineages below its last entry, from the row for `k`:
`C(k+1, 2) / (C(k+1, 2) - C(i, 2)) · a_{k,i}` for `i ≤ k`. -/
def scaleRow (k : Nat) (prev : List α) : List α :=
  (List.range (k + 1)).map fun i =>
    chooseTwo (k + 1) / (chooseTwo (k + 1) - chooseTwo i) * prev.getD i 0

/-- A row with its last entry, minus the sum of the others. -/
def closeRow (s : List α) : List α := s ++ [-(sumL s)]

/-- The coefficients `a_{k,0}, …, a_{k,k}` of the probability of going from `k` lineages to `j`:
`a_{j,i} = [i = j]`, and for `k > j`, with `r = C(k, 2)`, `a_{k,i} = r / (r - C(i,2)) · a_{k-1,i}`
for `i < k` and `a_{k,k} = -Σ_{i<k} a_{k,i}`. -/
def deathCoefRow (j : Nat) : Nat → List α
  | 0 => [if j = 0 then 1 else 0]
  | k + 1 =>
    if k + 1 < j then List.replicate (k + 2) 0
    else if k + 1 = j then (List.range (k + 2)).map fun i => if i = j then 1 else 0
    else closeRow (scaleRow k (deathCoefRow j k))

/-- `Σ_{i ≤ k} a_i e^{-C(i,2) Δ}` for a row of coefficients. -/
def rowSum (row : List α) (k : Nat) (Δ : α) : α :=
  sumL ((List.range (k + 1)).map fun i => row.getD i 0 * exp (-(chooseTwo i) * Δ))

/-- **The probability of going from `k` lineages to `j` over the intensity `Δ`**, pairs merging at
rate `1`: `Σ_{i ≤ k} a_{k,i} e^{-C(i,2) Δ}` for `1 ≤ j ≤ k`. -/
def deathP (k j : Nat) (Δ : α) : α :=
  if j = 0 then (if k = 0 then 1 else 0)
  else if k < j then 0
  else rowSum (deathCoefRow j k) k Δ

/-- The vector `v` of probabilities of the number of lineages, carried over the intensity `Δ` by the
pure-death chain, with `m` new tips at the end. -/
def advanceX (Δ : α) (m : Nat) (v : List α) : List α :=
  (List.range (v.length + m)).map fun j =>
    if m ≤ j then sumL ((List.range v.length).map fun k => v.getD k 0 * deathP k (j - m) Δ) else 0

/-- The least of `a` and the entries of a list. -/
def minL : α → List α → α
  | a, [] => a
  | a, b :: l => minL (if ble a b then a else b) l

/-- The number of tips at the intensity `u`. -/
def tipsAt (u : α) (xs : List α) : Nat := (xs.filter fun x => beq x u).length

/-- The tips after the intensity `u`. -/
def tipsAfter (u : α) (xs : List α) : List α := xs.filter fun x => !(ble x u)

/-- The vector with probability `1` on `k₀` lineages. -/
def unitVec (k₀ : Nat) : List α := (List.range (k₀ + 1)).map fun k => if k = k₀ then 1 else 0

/-- The forward computation from the vector `v` at the intensity `t`, with the tips to come at the
intensities in the list; the first argument bounds the number of sampling times left. -/
def completionFrom (c : α) : Nat → α → List α → List α → α
  | _, t, v, [] =>
    sumL ((List.range v.length).map fun k => v.getD k 0 * if k = 0 then 1 else deathP k 1 (c - t))
  | 0, _, _, _ :: _ => 0
  | fuel + 1, t, v, a :: l =>
    if ble c (minL a l) then
      sumL ((List.range v.length).map fun k => v.getD k 0 * if k + (l.length + 1) ≤ 1 then 1 else 0)
    else
      completionFrom c fuel (minL a l)
        (advanceX (minL a l - t) (tipsAt (minL a l) (a :: l)) v) (tipsAfter (minL a l) (a :: l))

/-- **The probability that the coalescent completes before the intensity `c`**, the tips at the
intensities `us` of their sampling ages: started from the tips of intensity `≤ 0`, the others to
come. -/
def completionProb (c : α) (us : List α) : α :=
  completionFrom c (tipsAfter 0 us).length 0 (unitVec (us.filter fun x => ble x 0).length)
    (tipsAfter 0 us)

/-- **`log` of PhyloSpec's `Coalescent(exponentialPopulationFunction(populationSize = N₀, growthRate
= g), taxa)` at a growth rate `g < 0`**: the intensity has the limit `1 / (-g N₀)`, and the density
is that of the coalescent divided by the probability that it completes. -/
def logExponentialCoalescentNeg (N₀ g : α) (t : HTree α ι) : α :=
  logPopCoalescent (expSize N₀ g) (expIntensity N₀ g) t
    - log (completionProb (1 / (-g * N₀)) ((leafHeights t).map (expIntensity N₀ g)))

end HTree

end PhyloLean
