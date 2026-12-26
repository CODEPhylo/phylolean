import PhyloLean.Exec.Tree

/-!
# Reference log-densities, as programs

Tree-prior log-densities and Felsenstein's log-likelihood on `HTree α ι`, written with the core
library only and generic in the numbers `α`, so that they run over `Float` and are proved over `ℝ`
(`Exec/DensityCorrect.lean`) to be the logarithms of the densities that the PhyloSpec bindings use.
They are reference values for engine tests (`lake exe phylospec-ref`).

The tree priors read the node heights in increasing order (`sortedHeights`), as the library's
densities read the heights in order of rank.

| Program | Log of |
|---|---|
| `logYule b t` | `yuleTaxaDens b`, PhyloSpec's `Yule(birthRate, taxa)`: `n!/R · e^{-b x_top} · ∏ b e^{-b x_j}` |
| `logCoalescent θ t` | `treeDens θ 0 0`, PhyloSpec's `Coalescent(populationSize, taxa)` with the tips at the present |
| `logCoalescentDated θ t` | `treeDens θ s 0`, PhyloSpec's `Coalescent(populationSize, taxa)` with the sampling ages `s` the heights of the leaves |
| `logPopCoalescent N I t` | `popDens f s 0`, the coalescent with the population size `N` and intensity `I`, sampling ages the heights of the leaves; PhyloSpec's `Coalescent(populationSize = a population function, taxa)` when the intensity diverges |
| `logExponentialCoalescent N₀ g t` | PhyloSpec's `Coalescent(exponentialPopulationFunction(N₀, g), taxa)`, `g ≥ 0` |
| `logExpansionCoalescent N₀ g N_A t` | PhyloSpec's `Coalescent(exponentialPopulationFunction(N₀, g, ancestralPopulationSize = N_A), taxa)`, `g ≥ 0`: Expansion |
| `logLogisticCoalescent t₅₀ K g t` | PhyloSpec's `Coalescent(logisticPopulationFunction(t₅₀, K, g), taxa)`, every `g` |
| `logExponentialPlateauCoalescent N_C g x t`, `logExponentialPlateauAsymCoalescent N_C g x N_A t` | PhyloSpec's `Coalescent(expansionPopulationFunction(N_C, g, transitionAge = x[, ancestralPopulationSize = N_A]), taxa)`, `g ≥ 0`: exponential growth, then a plateau |
| `logSkylineCoalescent θ c t` | PhyloSpec's `SkylineCoalescent(populationSizes = θ, changeTimes = c, taxa)` |
| `logClassicSkylineCoalescent θ g t` | PhyloSpec's `SkylineCoalescent(populationSizes = θ, groupSizes = g, taxa)`, the classic skyline |
| `logBDTaxa b d ρ t` | `bdTaxaDens b d ρ`, PhyloSpec's `BirthDeath(birthRate, deathRate, samplingProbability, taxa)` |
| `logBDRoot b d ρ t` | the density of the heights below the root in `bdRootPrior b d ρ R`, `R` the root height: PhyloSpec's `BirthDeath(…, rootAge = R)` |
| `logLik P π y t` | Felsenstein's likelihood at one site with transition probabilities `P` |
| `f81P μ π` | the transition probabilities of the equal-input (F81) rate matrix `μ (Π - I)` |
| `tn93P c κR κY π`, `hkyP κ π` | the transition probabilities of the Tamura–Nei matrix on the clock `c u`, and of the HKY matrix scaled to mean rate `1` |
-/

namespace PhyloLean

/-- What the programs need of the numbers beyond the arithmetic of the core library. -/
class ExpLog (α : Type) where
  /-- The exponential. -/
  exp : α → α
  /-- The natural logarithm. -/
  log : α → α
  /-- A natural number as a number. -/
  ofNat : Nat → α
  /-- `≤`, as a test. -/
  ble : α → α → Bool
  /-- `=`, as a test. -/
  beq : α → α → Bool

instance : ExpLog Float where
  exp := Float.exp
  log := Float.log
  ofNat := Nat.toFloat
  ble a b := a ≤ b
  beq a b := a == b

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-- The heights of the interior nodes, root first. -/
def nodeHeights : HTree α ι → List α
  | leaf _ _ => []
  | node h l r => h :: (nodeHeights l ++ nodeHeights r)

/-- The heights of the interior nodes in increasing order. -/
def sortedHeights (t : HTree α ι) : List α := (nodeHeights t).mergeSort ble

/-- A sum over a list. -/
def sumL (xs : List α) : α := xs.foldr (· + ·) 0

/-- `log k!`. -/
def logFact (k : Nat) : α := sumL ((List.range k).map fun i => log (ofNat (i + 1)))

/-- **`log` of PhyloSpec's `Yule(birthRate, taxa)`**: `(n - 1) log 2 - log (n - 1)! - b x_top +
∑_j (log b - b x_j)`, the constant `n!/R = 2^{n-1}/(n-1)!`. -/
def logYule (b : α) (t : HTree α ι) : α :=
  let x := sortedHeights t
  ofNat (leafCount t - 1) * log (ofNat 2) - logFact (leafCount t - 1) - b * x.getLastD 0
    + sumL (x.map fun h => log b - b * h)

/-- The log-density of the coalescence heights `x` from `x.length + 1` lineages present from `τ`. -/
def contLog (θ : α) : α → List α → α
  | _, [] => 0
  | τ, x :: xs => (-log θ + -(ofNat ((xs.length + 2) * (xs.length + 1) / 2) * (x - τ)) / θ) + contLog θ x xs

/-- **`log` of PhyloSpec's `Coalescent(populationSize = θ, taxa)`** with the tips at the present:
`∑_j (-log θ - C(k_j, 2) (x_j - x_{j-1}) / θ)`, `k_j` the lineages below the `j`-th coalescence. -/
def logCoalescent (θ : α) (t : HTree α ι) : α := contLog θ 0 (sortedHeights t)

/-- The heights of the leaves, left to right: the sampling ages of the tips. -/
def leafHeights : HTree α ι → List α
  | leaf _ u => [u]
  | node _ l r => leafHeights l ++ leafHeights r

/-- Drop each entry equal to the one before it: on a sorted list, the distinct entries. -/
def dedupSorted : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: l => if beq a b then dedupSorted (b :: l) else a :: dedupSorted (b :: l)

/-- `τ_0 < τ_1 < … < τ_m`: `0`, the sampling ages and the coalescence heights, without repeats, in
increasing order. -/
def eventTimes (t : HTree α ι) : List α :=
  dedupSorted ((0 :: (leafHeights t ++ nodeHeights t)).mergeSort ble)

/-- The number of entries of `xs` at most `u`. -/
def countLe (u : α) (xs : List α) : Nat := (xs.filter fun x => ble x u).length

/-- The number of lineages just after the height `u`: the tips sampled by `u` less the coalescences
by `u`. -/
def lineagesAt (t : HTree α ι) (u : α) : Nat :=
  countLe u (leafHeights t) - countLe u (nodeHeights t)

/-- `∑_i C(k_i, 2) (τ_{i+1} - τ_i)` over consecutive entries `τ_i, τ_{i+1}` of the list, `k_i` the
lineages just after `τ_i`. -/
def intervalSum (t : HTree α ι) : List α → α
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    ofNat (lineagesAt t a * (lineagesAt t a - 1) / 2) * (b - a) + intervalSum t (b :: l)

/-- **`log` of PhyloSpec's `Coalescent(populationSize = θ, taxa)`** with the sampling ages the
heights of the leaves: `-(n - 1) log θ - (1/θ) ∑_{i<m} C(k_i, 2) (τ_{i+1} - τ_i)`, the sum over the
intervals between consecutive events (`0`, the sampling ages and the coalescences). -/
def logCoalescentDated (θ : α) (t : HTree α ι) : α :=
  -(ofNat (leafCount t - 1) * log θ) + -(intervalSum t (eventTimes t) / θ)

/-- `∑_i C(k_i, 2) (I(τ_{i+1}) - I(τ_i))` over consecutive entries `τ_i, τ_{i+1}` of the list, `k_i`
the lineages just after `τ_i`. -/
def intervalSumI (I : α → α) (t : HTree α ι) : List α → α
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    ofNat (lineagesAt t a * (lineagesAt t a - 1) / 2) * (I b - I a) + intervalSumI I t (b :: l)

/-- **`log` of the coalescent density with the population size `N` and the intensity
`I(u) = ∫₀ᵘ dv / N(v)`**, the sampling ages the heights of the leaves:
`-∑_j log N(x_j) - ∑_{i<m} C(k_i, 2) (I(τ_{i+1}) - I(τ_i))`. It is the log of PhyloSpec's
`Coalescent(populationSize = a population function, taxa)` when the intensity diverges, so that the
coalescent completes with probability 1. -/
def logPopCoalescent (N I : α → α) (t : HTree α ι) : α :=
  -(sumL ((sortedHeights t).map fun h => log (N h))) + -(intervalSumI I t (eventTimes t))

/-- The exponential population size `N₀ e^{-g u}` at the age `u`. -/
def expSize (N₀ g u : α) : α := N₀ * exp (-g * u)

/-- Its intensity: `u / N₀` at `g = 0`, `(e^{g u} - 1) / (g N₀)` otherwise. -/
def expIntensity (N₀ g u : α) : α :=
  if beq g 0 then u / N₀ else (exp (g * u) - 1) / (g * N₀)

/-- **`log` of PhyloSpec's `Coalescent(exponentialPopulationFunction(populationSize = N₀, growthRate
= g), taxa)`** for `g ≥ 0`. -/
def logExponentialCoalescent (N₀ g : α) (t : HTree α ι) : α :=
  logPopCoalescent (expSize N₀ g) (expIntensity N₀ g) t

/-- The Expansion population size `N_A + (N₀ - N_A) e^{-g u}` at the age `u`: exponential growth
from the ancestral size `N_A`. -/
def expansionSize (N₀ g N_A u : α) : α := N_A + (N₀ - N_A) * exp (-g * u)

/-- Its intensity: `u / N₀` at `g = 0`, `log ((N_A e^{g u} + N₀ - N_A) / N₀) / (g N_A)` otherwise. -/
def expansionIntensity (N₀ g N_A u : α) : α :=
  if beq g 0 then u / N₀ else log ((N_A * exp (g * u) + (N₀ - N_A)) / N₀) / (g * N_A)

/-- **`log` of PhyloSpec's `Coalescent(exponentialPopulationFunction(populationSize = N₀, growthRate
= g, ancestralPopulationSize = N_A), taxa)`** for `g ≥ 0`: Expansion, as in GENIE and BEAST X. -/
def logExpansionCoalescent (N₀ g N_A : α) (t : HTree α ι) : α :=
  logPopCoalescent (expansionSize N₀ g N_A) (expansionIntensity N₀ g N_A) t

/-- The logistic population size `K / (1 + e^{g (u - t₅₀)})` at the age `u`. -/
def logisticSize (t₅₀ K g u : α) : α := K / (1 + exp (g * (u - t₅₀)))

/-- Its intensity: `2 u / K` at `g = 0`, `(u + (e^{g (u - t₅₀)} - e^{-g t₅₀}) / g) / K` otherwise. -/
def logisticIntensity (t₅₀ K g u : α) : α :=
  if beq g 0 then (u + u) / K else (u + (exp (g * (u - t₅₀)) - exp (-g * t₅₀)) / g) / K

/-- **`log` of PhyloSpec's `Coalescent(logisticPopulationFunction(inflectionAge = t₅₀,
carryingCapacity = K, growthRate = g), taxa)`**, for every growth rate. -/
def logLogisticCoalescent (t₅₀ K g : α) (t : HTree α ι) : α :=
  logPopCoalescent (logisticSize t₅₀ K g) (logisticIntensity t₅₀ K g) t

/-- A size that grew along `N₁` and has been at its plateau `N₁ 0` since the age `x`: `N₁ 0` up to
the age `x`, then `N₁ (u - x)`. -/
def plateauSize (N₁ : α → α) (x u : α) : α := N₁ (if ble u x then 0 else u - x)

/-- Its intensity, from the intensity `I₁` of `N₁`: `u / N₁ 0` up to `x`, then
`x / N₁ 0 + I₁ (u - x)`. -/
def plateauIntensity (N₁ I₁ : α → α) (x u : α) : α :=
  if ble u x then u / N₁ 0 else x / N₁ 0 + I₁ (u - x)

/-- **`log` of PhyloSpec's `Coalescent(expansionPopulationFunction(populationSize = N_C, growthRate
= g, transitionAge = x), taxa)`** for `g ≥ 0`: the exponential plateau, exponential growth and then
the size `N_C` from the age `x` to the present. -/
def logExponentialPlateauCoalescent (N_C g x : α) (t : HTree α ι) : α :=
  logPopCoalescent (plateauSize (expSize N_C g) x)
    (plateauIntensity (expSize N_C g) (expIntensity N_C g) x) t

/-- **`log` of PhyloSpec's `Coalescent(expansionPopulationFunction(populationSize = N_C, growthRate
= g, transitionAge = x, ancestralPopulationSize = N_A), taxa)`** for `g ≥ 0`: growth from the
ancestral size `N_A`, then the size `N_C` from the age `x` to the present. -/
def logExponentialPlateauAsymCoalescent (N_C g x N_A : α) (t : HTree α ι) : α :=
  logPopCoalescent (plateauSize (expansionSize N_C g N_A) x)
    (plateauIntensity (expansionSize N_C g N_A) (expansionIntensity N_C g N_A) x) t

/-- The skyline size at the age `u`: `θ_i`, `i` the number of change times at or before `u`. -/
def skySizeAt (θ c : List α) (u : α) : α := θ.getD (countLe u c) 0

/-- `∫ dv / N(v)` from `lo` to `u` for the skyline whose current size is the head of the sizes and
whose remaining change times, all at or after `lo`, are the list. -/
def skyIntensityFrom : α → List α → List α → α → α
  | lo, θ :: θs, c :: cs, u =>
    if ble c u then (c - lo) / θ + skyIntensityFrom c θs cs u else (u - lo) / θ
  | lo, [θ], [], u => (u - lo) / θ
  | _, _, _, _ => 0

/-- The skyline intensity `I(u) = ∫₀ᵘ dv / N(v)`: piecewise linear. -/
def skyIntensity (θ c : List α) (u : α) : α := skyIntensityFrom 0 θ c u

/-- **`log` of PhyloSpec's `SkylineCoalescent(populationSizes = θ, changeTimes = c, taxa)`**: the
size is `θ_i` between the change times `c_{i-1}` and `c_i`. -/
def logSkylineCoalescent (θ c : List α) (t : HTree α ι) : α :=
  logPopCoalescent (skySizeAt θ c) (skyIntensity θ c) t

/-- `∑_i C(k_i, 2) (τ_{i+1} - τ_i) / Θ(c_i)` over consecutive entries `τ_i, τ_{i+1}` of the list,
`k_i` the lineages just after `τ_i` and `c_i` the number of coalescences by `τ_i`. -/
def intervalSumSky (Θ : Nat → α) (t : HTree α ι) : List α → α
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    ofNat (lineagesAt t a * (lineagesAt t a - 1) / 2) * ((b - a) / Θ (countLe a (nodeHeights t)))
      + intervalSumSky Θ t (b :: l)

/-- **`log` of the classic skyline density with the population size `Θ c` from the `c`-th
coalescence to the next** (`Θ 0` from the present), the sampling ages the heights of the leaves:
`-∑_{c<n-1} log Θ(c) - ∑_{i<m} C(k_i, 2) (τ_{i+1} - τ_i) / Θ(c_i)`. -/
def logClassicSkyline (Θ : Nat → α) (t : HTree α ι) : α :=
  -(sumL ((List.range (leafCount t - 1)).map fun c => log (Θ c)))
    + -(intervalSumSky Θ t (eventTimes t))

/-- The group of the coalescence `c`: the number of groups whose coalescences all come before it. -/
def skyGroupIdx (g : List Nat) (c : Nat) : Nat :=
  ((List.range g.length).filter fun i => decide ((g.take (i + 1)).sum ≤ c)).length

/-- The size at the coalescence `c`: the size of its group (`1` past the last group). -/
def classicSize (θ : List α) (g : List Nat) (c : Nat) : α := θ.getD (skyGroupIdx g c) 1

/-- **`log` of PhyloSpec's `SkylineCoalescent(populationSizes = θ, groupSizes = g, taxa)`**, the
classic skyline: the size changes at coalescences, `g_i` of them in the `i`-th group. -/
def logClassicSkylineCoalescent (θ : List α) (g : List Nat) (t : HTree α ι) : α :=
  logClassicSkyline (classicSize θ g) t

/-- `1 + ρ b ∫₀ᵗ e^{(b - d) s} ds`. -/
def bdFx (b d ρ t : α) : α :=
  if beq b d then 1 + ρ * b * t else 1 + ρ * b * ((exp ((b - d) * t) - 1) / (b - d))

/-- **`log` of the density of the heights below the root under PhyloSpec's `BirthDeath(birthRate,
deathRate, samplingProbability, rootAge)`**, the root age the root height `R`:
`log ((n - 2)!/R_n) + ∑_{j below the root} log (F'(y_j) / F(y_j)² / (1 - 1/F(R)))`, `R_n` the number of
ranked trees. -/
def logBDRoot (b d ρ : α) (t : HTree α ι) : α :=
  let n := leafCount t
  let R := height t
  let y := (sortedHeights t).dropLast
  logFact (n - 2) + ofNat (n - 1) * log (ofNat 2) - logFact n - logFact (n - 1)
    + sumL (y.map fun h => log (ρ * b * exp ((b - d) * h)) - (log (bdFx b d ρ h) + log (bdFx b d ρ h))
        - log (1 - 1 / bdFx b d ρ R))

/-- `W∞ = ρ b / (ρ b + (d - b)⁺)`, the limit of `1 - 1/F`. -/
def bdWInfx (b d ρ : α) : α :=
  if ble d b then 1 else ρ * b / (ρ * b + (d - b))

/-- **`log` of PhyloSpec's `BirthDeath(birthRate, deathRate, samplingProbability, taxa)`**,
conditioned on the number of taxa only: `(n - 1) log 2 - log (n - 1)! + log (W∞ - W(x_top)) - n log W∞ + ∑_j log (F'(x_j) / F(x_j)²)`,
`W = 1 - 1/F` and `x_top` the root height. -/
def logBDTaxa (b d ρ : α) (t : HTree α ι) : α :=
  let x := sortedHeights t
  let n := leafCount t
  ofNat (n - 1) * log (ofNat 2) - logFact (n - 1)
    + log (bdWInfx b d ρ - (1 - 1 / bdFx b d ρ (x.getLastD 0))) - ofNat n * log (bdWInfx b d ρ)
    + sumL (x.map fun h => log (ρ * b * exp ((b - d) * h)) - (log (bdFx b d ρ h) + log (bdFx b d ρ h)))

/-- A sum over `Fin k`. -/
def sumFin (k : Nat) (f : Fin k → α) : α := sumL ((List.finRange k).map f)

/-- **Felsenstein's pruning**: the partial likelihood of the tips below `t` given the state at the
root of `t`, `P u a b` the probability of `b` after time `u` from `a`, `y i` the tip likelihoods. -/
def partialLik {k : Nat} (P : α → Fin k → Fin k → α) (y : ι → Fin k → α) :
    HTree α ι → Fin k → α
  | leaf i _ => y i
  | node h l r =>
    let vl := Array.ofFn (partialLik P y l)
    let vr := Array.ofFn (partialLik P y r)
    fun a => sumFin k (fun b => P (h - height l) a b * vl[b.1]'(by simp [vl])) *
      sumFin k (fun b => P (h - height r) a b * vr[b.1]'(by simp [vr]))

/-- Felsenstein's likelihood at one site, `π` the frequencies at the root. -/
def lik {k : Nat} (P : α → Fin k → Fin k → α) (π : Fin k → α) (y : ι → Fin k → α)
    (t : HTree α ι) : α :=
  sumFin k fun a => π a * partialLik P y t a

/-- The transition probabilities of the equal-input rate matrix `μ (Π - I)`:
`e^{-μu} [a = b] + (1 - e^{-μu}) π b`. -/
def f81P {k : Nat} (μ : α) (π : Fin k → α) (u : α) (a b : Fin k) : α :=
  exp (-(μ * u)) * (if a = b then 1 else 0) + (1 - exp (-(μ * u))) * π b

/-- The transition probabilities of the Tamura–Nei rate matrix on the clock `c u`, the states
`A, C, G, T`: within the purines `{A, G}` or the pyrimidines `{C, T}`, `g` the frequency of the
group and `κ` its exchangeability,
`π_b + π_b (1/g - 1) e^{-cu} + ([a = b] - π_b / g) e^{-cu (1 + (κ - 1) g)}`, and between the groups
`π_b (1 - e^{-cu})`. -/
def tn93P (c κR κY : α) (π : Fin 4 → α) (u : α) (a b : Fin 4) : α :=
  if a.val % 2 = b.val % 2 then
    (if b.val % 2 = 0 then
      π b + π b * (1 / (π 0 + π 2) - 1) * exp (-(c * u))
        + ((if a = b then 1 else 0) - π b / (π 0 + π 2))
          * exp (-(c * u * (1 + (κR - 1) * (π 0 + π 2))))
    else
      π b + π b * (1 / (π 1 + π 3) - 1) * exp (-(c * u))
        + ((if a = b then 1 else 0) - π b / (π 1 + π 3))
          * exp (-(c * u * (1 + (κY - 1) * (π 1 + π 3)))))
  else π b * (1 - exp (-(c * u)))

/-- The mean rate of the HKY matrix: `2 κ (π_A π_G + π_C π_T) + 2 π_R π_Y`. -/
def hkyRate (κ : α) (π : Fin 4 → α) : α :=
  let s := κ * (π 0 * π 2 + π 1 * π 3) + (π 0 + π 2) * (π 1 + π 3)
  s + s

/-- The transition probabilities of PhyloSpec's `hky(kappa, baseFrequencies)`, the HKY matrix scaled
to one expected substitution per unit of time. -/
def hkyP (κ : α) (π : Fin 4 → α) : α → Fin 4 → Fin 4 → α := tn93P (1 / hkyRate κ π) κ κ π

end HTree

end PhyloLean
