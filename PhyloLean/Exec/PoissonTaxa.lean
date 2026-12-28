import PhyloLean.Exec.ArrivalsTaxa

/-!
# The density of the Poisson taxa law, as a program

`logPoissonTaxa N I T t` is the log-density of the ages of the tips of `t` under the Poisson taxa
law on the window `[0, T]` (`poissonTaxaLaw`, in `PointProcess/PoissonTaxa`): the number of taxa and
their ages a Poisson process on the window, the taxa labelled uniformly at random. The sampling
intensity is `1 / N` and `I` is its integral from `0`, as for `logArrivalsTaxa`.

With `n` taxa it is `-I(T) - log n! + ∑ log (1 / N(tᵢ))` over all the taxa.

| Program | Is the `log` of |
|---|---|
| `logPoissonTaxa N I T t` | the density of `poissonTaxaLaw` on `[0, T]` at the ages of the tips of `t`, intensity `1 / N` with integral `I` |
| `logPoissonOriginTaxa N I T t`, `logPreferentialPoissonOrigin β₀ β₁ θ c T t` | the density of `poissonOriginLaw`, the Poisson taxa law given a taxon at the origin: the same without the intensity at the youngest taxon |
| `logPreferentialPoisson β₀ β₁ θ c T t` | the same with the intensity `e^{β₀} N(t)^{β₁}`, `N` the skyline with the sizes `θ` and the change times `c` |
-/

namespace PhyloLean

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-- **`log` of the density of the Poisson taxa law** on the window `[0, T]` at the ages of the tips
of `t`, for the sampling intensity `1 / N` with the integral `I`. -/
def logPoissonTaxa (N I : α → α) (T : α) (t : HTree α ι) : α :=
  -(I T) - logFact (leafHeights t).length - sumL ((leafHeights t).map fun u => log (N u))

/-- **`log` of the density of the Poisson taxa law with preferential sampling** on a skyline: the
intensity `e^{β₀} N(t)^{β₁}` on the window `[0, T]`. -/
def logPreferentialPoisson (β₀ β₁ : α) (θ c : List α) (T : α) (t : HTree α ι) : α :=
  logPoissonTaxa (skySizeAt (θ.map (prefSize β₀ β₁)) c) (skyIntensity (θ.map (prefSize β₀ β₁)) c) T t

/-- **`log` of the density of the Poisson taxa law given a taxon at the origin** (`poissonOriginLaw`)
on the window `[0, T]`: the youngest taxon is given, and the density is that of the others,
`-I(T) - log n! + ∑ log (1 / N(tᵢ))` over the taxa but the youngest. -/
def logPoissonOriginTaxa (N I : α → α) (T : α) (t : HTree α ι) : α :=
  logPoissonTaxa N I T t + log (N (youngestL (leafHeights t)))

/-- **`log` of the density of the Poisson taxa law given a taxon at the origin, with preferential
sampling** on a skyline: the intensity `e^{β₀} N(t)^{β₁}` on the window `[0, T]`. -/
def logPreferentialPoissonOrigin (β₀ β₁ : α) (θ c : List α) (T : α) (t : HTree α ι) : α :=
  logPoissonOriginTaxa (skySizeAt (θ.map (prefSize β₀ β₁)) c) (skyIntensity (θ.map (prefSize β₀ β₁)) c)
    T t

end HTree

end PhyloLean
