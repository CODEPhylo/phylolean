import PhyloLean.Exec.Density

/-!
# The density of the arrivals taxa law, as a program

`logArrivalsTaxa N I t` is the log-density of the ages of the tips of `t` under the arrivals taxa
law (`arrivalsTaxaLaw`, in `PointProcess/ArrivalsTaxa`): the youngest taxon at its age, the others
the first arrivals after it of a Poisson process, the taxa labelled uniformly at random. The
sampling intensity is `1 / N` and `I` is its integral from `0`, so that the programs of the
population functions give the intensities: a constant `1 / θ`, a skyline of constants.

With `n` taxa, the youngest at `a` and the oldest at `b`, it is
`-log n! + ∑ log (1 / N(tᵢ)) over the taxa but the youngest - (I(b) - I(a))`.

| Program | Is the `log` of |
|---|---|
| `logArrivalsTaxa N I t` | the density of `arrivalsTaxaLaw` at the ages of the tips of `t`, intensity `1 / N` with integral `I` |
| `prefSize β₀ β₁ N` | the reciprocal of the preferential-sampling intensity `e^{β₀} N^{β₁}` |
| `logPreferentialArrivals β₀ β₁ θ c t` | the same with the intensity `e^{β₀} N(t)^{β₁}`, `N` the skyline with the sizes `θ` and the change times `c` |
-/

namespace PhyloLean

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-- The least of a list, `0` if it is empty. -/
def youngestL : List α → α
  | [] => 0
  | x :: xs => xs.foldl (fun m y => if ble y m then y else m) x

/-- The greatest of a list, `0` if it is empty. -/
def oldestL : List α → α
  | [] => 0
  | x :: xs => xs.foldl (fun m y => if ble m y then y else m) x

/-- **`log` of the density of the arrivals taxa law** at the ages of the tips of `t`, for the
sampling intensity `1 / N` with the integral `I`. -/
def logArrivalsTaxa (N I : α → α) (t : HTree α ι) : α :=
  let ages := leafHeights t
  let a := youngestL ages
  let b := oldestL ages
  log (N a) - logFact ages.length - sumL (ages.map fun u => log (N u)) - (I b - I a)

/-- The reciprocal of the preferential-sampling intensity `e^{β₀} N^{β₁}`. -/
def prefSize (β₀ β₁ N : α) : α := exp (-(β₀ + β₁ * log N))

/-- **`log` of the density of the arrivals taxa law with preferential sampling** on a skyline: the
intensity `e^{β₀} N(t)^{β₁}`, `N` the size `θ_i` between the change times `c_{i-1}` and `c_i`. -/
def logPreferentialArrivals (β₀ β₁ : α) (θ c : List α) (t : HTree α ι) : α :=
  logArrivalsTaxa (skySizeAt (θ.map (prefSize β₀ β₁)) c) (skyIntensity (θ.map (prefSize β₀ β₁)) c) t

end HTree

end PhyloLean
