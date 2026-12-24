import PhyloLean.Exec.Completion
import PhyloLean.Exec.FBDStable

/-!
# The probability that the coalescent completes, for trees of any size

`Exec/Completion` takes the probability of completion `Z` from a closed form whose coefficients
alternate in sign, which floating point loses to cancellation when `Z` is small. Here `Z` is enclosed
between two numbers, both computed by sums of nonnegative terms kept by their logs, so nothing
cancels or underflows.

The law of the number of lineages is carried forward in intensity time by **uniformisation**. While
no tip is added it is the pure-death chain in which `k` lineages become `k - 1` at the rate
`C(k, 2)`, with the generator `Q`; with `K` the largest number of lineages kept,
`Λ = C(K, 2) + 1` and `A = Q + Λ`, a matrix of nonnegative entries,

  `v(t + d) = e^{-Λ d} ∑_m (d^m / m!) v(t) A^m`.

The sum up to `m` is evaluated by Horner's rule, `y ↦ v + (d / j) y A` for `j = m, …, 1`. Steps have
`Λ d ≤ X` and stop at the sampling times, where the vector is shifted by one for each new tip. Three
things are left out: the terms after the `m`-th, whose mass is at most that of `v` times the tail of
the Poisson weights (`logPoisTail`), and the numbers of lineages at each end of the vector whose
masses are negligible (`trim`). A bound on all that is added up in `gap`. What is left out would have
completed with probability at most `1`: at the horizon the entry of one lineage is a lower bound on
`Z`, and with `e^{gap}` added an upper bound. When the gap is not small against the lower bound the
run is repeated with a smaller budget (`completionBounds`).

How many terms and entries are kept is decided by the numbers (`poisTerms`, `dropCount`) and
nothing is proved of these choices: whatever they are, what is left out is in the gap.

The tips are given by the intensities left between their sampling ages and the horizon, which under
exponential growth are `e^{g u} / (-g N₀)` with no difference taken (`expIntensityLeft`).

| Program | Meaning |
|---|---|
| `LineageWindow` | the logs of the probabilities of `top, top - 1, …` lineages, and the log of a bound on the mass left out |
| `uniStep`, `uniHorner` | a step of Horner's rule, and the sum |
| `logPoisTail x m` | the log of a bound on `∑_{i > m} e^{-x} x^i / i!` |
| `dropTop`, `dropBottom`, `trim` | the ends of the window left out, their mass to the gap |
| `uniformise`, `carry`, `carryTips` | one step, an interval without sampling times, and all the tips |
| `completionRun`, `completionBounds` | **`(l, e)` with `e^l ≤ Z ≤ e^l + e^e`**, for one budget, and with the budget lowered until `e - l ≤ tol` |
| `logCompletionNeg N₀ g t` | the same under exponential growth at a rate `g < 0` |
| `logExponentialCoalescentNegS N₀ g t` | `(v, δ)`: `logExponentialCoalescentNeg N₀ g t` is in `[v - e^δ, v]` |

`Exec/CompletionStableCorrect` proves the enclosures over the real numbers, for every budget, `X > 0`
and number of repeats, the tips at any ages. It does not prove that the gap reaches the tolerance, or
that a value is returned (`none` when one lineage is left out of the window): the value returned says
so. Rounding is not covered: against exact arithmetic the lower bound over `Float` agrees with
`log Z` to `2e-13`, with up to 1000 tips at the present and up to 60 dated tips, `log Z` from `-0.3`
to `-390`.
-/

namespace PhyloLean

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-- `log (e^a + e^b)`. -/
@[inline] def logAdd (a b : α) : α :=
  if ble a b then b + log (1 + exp (a - b)) else a + log (1 + exp (b - a))

/-- `C(k, 2)` as a natural number. -/
def pairsOf (k : Nat) : Nat := k * (k - 1) / 2

/-- Part of the law of the number of lineages: `log v_k` for `k = top, top - 1, …`, in this order,
and `gap`, the log of a bound on the mass left out so far. -/
structure LineageWindow (α : Type) where
  /-- The largest number of lineages kept. -/
  top : Nat
  /-- The logs of the probabilities of `top, top - 1, …` lineages. -/
  logs : Array α
  /-- The log of a bound on the mass left out. -/
  gap : α

/-- The entry `i` of a table of the values of `f`, or `f i` past its end. -/
@[inline] def lookUp (tab : Array α) (f : Nat → α) (i : Nat) : α :=
  if h : i < tab.size then tab[i] else f i

/-- `log (Λ - C(K - i, 2))`, `Λ = C(K, 2) + 1`. -/
def logStay (K i : Nat) : α := log (ofNat (pairsOf K + 1 - pairsOf (K - i)))

/-- `log C(K - i, 2)`. -/
def logMove (K i : Nat) : α := log (ofNat (pairsOf (K - i)))

/-- `w + e^{lq} y A` by its logs, `A = Q + Λ` the matrix that takes `k` lineages to `k - 1` with
weight `C(k, 2)` and to `k` with weight `Λ - C(k, 2)`; the window grows by one at the bottom, down to
one lineage. -/
@[specialize] def uniStep (K : Nat) (st mv : Array α) (lq : α) (w y : Array α) : Array α :=
  Array.ofFn (n := min K (y.size + 1)) fun i =>
    if i.1 < y.size then
      let s := lq + lookUp st (logStay K) i.1 + y.getD i.1 0
      let s := if 1 ≤ i.1 then logAdd s (lq + lookUp mv (logMove K) (i.1 - 1) + y.getD (i.1 - 1) 0)
        else s
      if i.1 < w.size then logAdd s (w.getD i.1 0) else s
    else lq + lookUp mv (logMove K) (i.1 - 1) + y.getD (i.1 - 1) 0

/-- Horner's rule: from `y`, `m` times `y ↦ w + (d / j) y A` for `j = m, …, 1`; from `y = w` it is
`∑_{i ≤ m} (d^i / i!) w A^i`. -/
@[specialize] def uniHorner (K : Nat) (st mv : Array α) (ld : α) (w : Array α) :
    Nat → Array α → Array α
  | 0, y => y
  | m + 1, y => uniHorner K st mv ld w m (uniStep K st mv (ld - log (ofNat (m + 1))) w y)

/-- The log of a bound on `∑_{i > m} e^{-x} x^i / i!`: the first term over `1 - x / (m + 2)`, or
`1` when `m + 2 ≤ x`. -/
def logPoisTail (x : α) (m : Nat) : α :=
  if ble (ofNat (m + 2)) x then 0
  else ofNat (m + 1) * log x - x - logFact (m + 1) - log (1 - x / ofNat (m + 2))

/-- The number of terms: the first `m` at which the bound on the tail is at most `e^{le}`, `lp` the
log of the Poisson weight of `m`. Nothing is proved of it: any number is sound. -/
@[specialize] def poisTerms (x lx le : α) : Nat → Nat → α → Nat
  | 0, m, _ => m
  | fuel + 1, m, lp =>
    let lp' := lp + lx - log (ofNat (m + 1))
    if ble (ofNat (m + 2)) x then poisTerms x lx le fuel (m + 1) lp'
    else if ble (lp' - log (1 - x / ofNat (m + 2))) le then m
    else poisTerms x lx le fuel (m + 1) lp'

/-- How many entries `get 0, get 1, …` have a sum of exponentials at most `e^{le}`. Nothing is
proved of it: any number is sound. -/
@[specialize] def dropCount (le : α) (get : Nat → α) : Nat → Nat → α → Nat
  | 0, j, _ => j
  | fuel + 1, j, acc =>
    let s := if j = 0 then get 0 else logAdd acc (get j)
    if ble s le then dropCount le get fuel (j + 1) s else j

/-- Leave out the `j` largest numbers of lineages (all but one at most), their mass to the gap. -/
def dropTop (j : Nat) (s : LineageWindow α) : LineageWindow α :=
  let j := min j (s.logs.size - 1)
  if j = 0 then s
  else ⟨s.top - j, s.logs.extract j s.logs.size,
    logAdd s.gap (logSumExp (s.logs.extract 0 j).toList)⟩

/-- Leave out the `j` smallest numbers of lineages (all but one at most), their mass to the gap. -/
def dropBottom (j : Nat) (s : LineageWindow α) : LineageWindow α :=
  let j := min j (s.logs.size - 1)
  if j = 0 then s
  else ⟨s.top, s.logs.extract 0 (s.logs.size - j),
    logAdd s.gap (logSumExp (s.logs.extract (s.logs.size - j) s.logs.size).toList)⟩

/-- Leave out the entries at both ends whose masses are at most `e^{le}`. -/
def trim (le : α) (s : LineageWindow α) : LineageWindow α :=
  let s := dropTop (dropCount le (fun i => s.logs.getD i 0) (s.logs.size - 1) 0 0) s
  dropBottom (dropCount le (fun i => s.logs.getD (s.logs.size - 1 - i) 0) (s.logs.size - 1) 0 0) s

/-- One step of uniformisation, over the intensity `d > 0`. -/
@[specialize] def uniformise (le : α) (s : LineageWindow α) (d : α) : LineageWindow α :=
  let K := s.top
  let x := ofNat (pairsOf K + 1) * d
  let mass := logSumExp s.logs.toList
  let m := poisTerms x (log x) (le - mass) 1000000 0 (-x)
  let size := min K (s.logs.size + m)
  let st : Array α := Array.ofFn (n := size) fun i => logStay K i.1
  let mv : Array α := Array.ofFn (n := size) fun i => logMove K i.1
  let y := uniHorner K st mv (log d) s.logs m s.logs
  trim le ⟨K, y.map fun z => z - x, logAdd s.gap (logPoisTail x m + mass)⟩

/-- `uniformise`, or nothing when nothing moves. -/
def uniformiseAll (le : α) (s : LineageWindow α) (d : α) : LineageWindow α :=
  if s.top ≤ 1 ∨ ble d 0 = true then s else uniformise le s d

/-- The window carried over the intensity `d`, in steps with `Λ d ≤ X`; the fuel bounds the number
of steps, and what is left at the end is one step. -/
@[specialize] def carry (X le : α) : Nat → LineageWindow α → α → LineageWindow α
  | 0, s, d => uniformiseAll le s d
  | fuel + 1, s, d =>
    if s.top ≤ 1 ∨ ble (ofNat (pairsOf s.top + 1) * d) X = true then uniformiseAll le s d
    else
      let e := X / ofNat (pairsOf s.top + 1)
      carry X le fuel (uniformiseAll le s e) (d - e)

/-- The computation from the intensity `r` before the horizon, the tips to come at the intensities
in the list before the horizon, in decreasing order. -/
@[specialize] def carryTips (X le : α) : LineageWindow α → α → List α → LineageWindow α
  | s, r, [] => carry X le 1000000 s r
  | s, r, x :: xs =>
    let s := carry X le 1000000 s (r - x)
    carryTips X le ⟨s.top + 1, s.logs, s.gap⟩ x xs

/-- **An enclosure of the probability of completion**, by its logs: `(l, e)` with
`e^l ≤ Z ≤ e^l + e^e`, for the horizon `c` and the tips at the intensities `rs` before it, what is
left out at each place at most the share `e^{lb} / (4 (n + 100))` when `n` is the number of tips.
`none` when so much is left out that one lineage is not reached. -/
def completionRun (X lb c : α) (rs : List α) : Option (α × α) :=
  let le := lb - log (ofNat (4 * (rs.length + 100)))
  let s := carryTips X le ⟨(rs.filter fun x => ble c x).length, #[0], le⟩ c
    ((rs.filter fun x => !(ble c x)).mergeSort fun a b => ble b a)
  if s.top - 1 < s.logs.size then some (s.logs.getD (s.top - 1) 0, s.gap) else none

/-- The run repeated with a smaller budget until the gap is at most `e^{tol}` of the lower bound; the
fuel bounds the number of repeats, and the last enclosure is returned whatever its gap. -/
def completionBounds (X tol c : α) (rs : List α) : Nat → α → Option (α × α)
  | 0, lb => completionRun X lb c rs
  | fuel + 1, lb =>
    match completionRun X lb c rs with
    | none => completionBounds X tol c rs fuel (lb + lb)
    | some (l, e) =>
      if ble e (l + tol) then some (l, e)
      else completionBounds X tol c rs fuel (if ble lb (l + tol) then lb + lb else l + tol - 1)

/-- The intensity between the age `u` and the horizon, under exponential growth at the rate `g < 0`:
`e^{g u} / (-g N₀)`, with no difference taken. -/
def expIntensityLeft (N₀ g u : α) : α := exp (g * u) / (-g * N₀)

/-- The enclosure of the probability that the coalescent completes under
`exponentialPopulationFunction(N₀, g)`, `g < 0`, the sampling ages the heights of the leaves:
`Λ d ≤ 128`, the first budget `e^{-60}`, to the relative gap `10^{-15}`. -/
def logCompletionNeg (N₀ g : α) (t : HTree α ι) : Option (α × α) :=
  completionBounds (ofNat 128) (-(ofNat 15 * log (ofNat 10))) (1 / (-g * N₀))
    ((leafHeights t).map (expIntensityLeft N₀ g)) 12 (-(ofNat 60))

/-- **`log` of PhyloSpec's `Coalescent(exponentialPopulationFunction(populationSize = N₀, growthRate
= g), taxa)` at a growth rate `g < 0`**, for trees of any size, with a bound on its error: `(v, δ)`,
the log-density being in `[v - e^δ, v]`. -/
def logExponentialCoalescentNegS (N₀ g : α) (t : HTree α ι) : Option (α × α) :=
  (logCompletionNeg N₀ g t).map fun p =>
    (logPopCoalescent (expSize N₀ g) (expIntensity N₀ g) t - p.1, p.2 - p.1)

end HTree

end PhyloLean
