import PhyloLean.Cites
import PhyloLean.Spec.Distribution
import PhyloLean.Spec.Attr
import PhyloLean.Coalescent.ParamKernel
import PhyloLean.BirthDeath.ParamKernel
import PhyloLean.BirthDeath.YuleTaxa
import PhyloLean.BirthDeath.BDTaxa
import PhyloLean.BirthDeath.SamplingRootAge
import PhyloLean.BirthDeath.SampledAncestorsRootAge
import PhyloLean.BirthDeath.Forward.RootAgesKernelSA
import PhyloLean.BirthDeath.Forward.FBDAgesWritten
import PhyloLean.Substitution.ParamLik

/-!
# The PhyloSpec distributions that phylolean already has

Each binding is a `PSDistribution` whose arguments have PhyloSpec's names and types (or stricter
ones where the JSON type allows values at which there is no probability law), and whose law is the
phylolean prior or likelihood it names.

| PhyloSpec | Binding | Law |
|---|---|---|
| `Coalescent(populationSize: PositiveReal, taxa)` | `coalescent s` | `treePrior (constRate θ) s 0` (`coalescent_law`) |
| `PhyloCTMC(tree, qMatrix)` | `phyloCTMC` | the alignment `x` has probability `seqLik Q π x t` (`phyloCTMC_law_singleton`) |
| `BirthDeath(birthRate, deathRate, samplingProbability, taxa)` | `birthDeathTaxa hn` | `bdTaxaPrior b d ρ` (`birthDeathTaxa_law`), conditioned on the number of taxa, the origin integrated out |
| none: birth-death conditioned on the time of origin | `birthDeathOrigin` (untagged) | `bdPrior b d ρ T` (`birthDeathOrigin_law`) |
| none: the same, by diversification rate and turnover | `birthDeathDivTurnover` (untagged) | `birthDeathOrigin` at `b = r / (1 - ε)`, `d = ε b` (`birthDeathDivTurnover_eq`) |
| `BirthDeath(birthRate, deathRate, samplingProbability, taxa, rootAge)` | `birthDeathRootAge` | `bdRootPrior b d ρ R` (`birthDeathRootAge_apply`) |
| `BirthDeath(diversificationRate, turnover, samplingProbability, rootAge, taxa)` | `birthDeathRootAgeDivTurnover` | `birthDeathRootAge` at `ofDivTurnover` |
| `Yule(birthRate, rootAge, taxa)` | `yuleRootAge` | `yuleRootPrior b R` (`yuleRootAge_apply`); `birthDeathRootAge` at `d = 0`, `ρ = 1` (`yuleRootAge_eq`) |
| `Yule(birthRate, taxa)` | `yule hn` | `yuleTaxaPrior b` (`yule_law`), density `n! / R · e^{-b R} · ∏_j b e^{-b x_j}`; `birthDeathTaxa` at `d = 0`, `ρ = 1` (`yule_law_eq_birthDeathTaxa`) |
| none: birth-death-sampling with removal, conditioned on the root age | `bdsRemovalRootAge a` (untagged) | `bdsRootPrior λ μ ψ ρ a R` (`bdsRemovalRootAge_apply`) |
| `FossilizedBirthDeath(speciationRate, extinctionRate, serialSamplingRate, samplingProbability, rootAge, taxa)` | `fbdGivenAges a` | `saRootPrior λ μ ψ ρ 0 a R` on sampled-ancestor trees, conditioned on the root age, the taxa and their ages `a` (`fbdGivenAges_apply`) |
| `FossilizedBirthDeath(diversificationRate, turnover, serialSamplingRate, samplingProbability, rootAge, taxa)` | `fbdGivenAgesDivTurnover a` | `fbdGivenAges` at `λ = r / (1 - ε)`, `μ = ε λ` |
| `FossilizedBirthDeath(speciationRate, extinctionRate, serialSamplingRate, samplingProbability, taxa)` | `fbdGivenAgesTaxa d h0` | `fbdAgesLaw λ μ ψ ρ 0 d` on sampled-ancestor trees, conditioned on the taxa and their ages `d`, one at least `0`, the origin integrated out (`fbdGivenAgesTaxa_law`) |
| `FossilizedBirthDeath(diversificationRate, turnover, serialSamplingRate, samplingProbability, taxa)` | `fbdGivenAgesTaxaDivTurnover d h0` | `fbdGivenAgesTaxa` at `λ = r / (1 - ε)`, `μ = ε λ` |

**Origin and root age.** `birthDeathOrigin` is conditioned on the time of origin `T`, the start of
the process above the root, as `bdPrior` is. PhyloSpec's `rootAge` is the age of the root node:
`birthDeathRootAge` and `yuleRootAge`, with the root at `R` almost surely (`ae_bdRootPrior`). With
the root height fixed these laws have no density on a reference measure that does not depend on
`R`, so they are Markov kernels rather than `PSDistribution`s. `Yule(birthRate, taxa)`, conditioned
on the number of taxa only, has a density and is a `PSDistribution` (`yule`), for two or more taxa.

**Birth-death-sampling with removal.** `bdsRemovalRootAge` is the birth-death-sampling model
(Stadler 2010; Stadler et al. 2012) with removal (a sampled lineage is removed, so every sample is a tip), conditioned on the root age:
a kernel whose argument type carries the constraint that the root age is above every taxon
(CODEPhylo/phylospec#203). PhyloSpec has no component for it, so it is not tagged.

**Fossilized birth-death: the laws.** Sampling without removal (removal probability `r = 0`, so
a sample can be a sampled ancestor) gives different laws, according to what is conditioned on
(CODEPhylo/phylospec#207, CODEPhylo/phylolean#15). PhyloSpec's `FossilizedBirthDeath` is bound to
the laws **conditioned on the taxa and their ages**, `0` for an extant taxon and positive for a
fossil, which `taxa` carries as in `Coalescent`:

- **with `rootAge`**: conditioned on the root age, the taxa and their ages: `fbdGivenAges`;
- **without `rootAge`**: conditioned on the taxa and their ages, at least one taxon extant, the
  origin integrated out under the improper uniform prior: `fbdGivenAgesTaxa`.

The other laws are in the library and are not PhyloSpec bindings:

- **conditioned on the numbers of extant and of fossil taxa, the fossil ages random**
  (`fbdGivenTaxaLaw` of `BirthDeath/Forward/FBDGivenTaxa`; given the root age, `FBDGivenTaxaRoot`):
  PhyloSpec has no signature for it;
- **conditioned on the root age alone**, the number and ages of the samples random, with a sample on
  each side of the root (BEAST's SA package; Gavryushkina et al. 2014, eq. (3)): `fbdRootLaw` of
  `BirthDeath/Forward/RootLawSA`; PhyloSpec's tree type fixes the number of taxa.

All are derived from the forward process without removal. `fbdGivenAges` is its conditional law
given the root age and the ages of the taxa, the taxa labelling the samples uniformly at random
(`lintegral_bdsrRootLabelled_eq_saRootPrior`), and `fbdGivenAgesTaxa` is the conditional law given
the ages with the origin integrated out (`lintegral_fbdGivenTaxaLaw_ages`).

`fbdGivenAges` is a Markov kernel: the root height is fixed. `fbdGivenAgesTaxa` is a
`PSDistribution`: its reference measure `saRef d` depends on the ages, which are data, and on no
argument, and its density is finite and measurable jointly in the parameters and the tree
(`BirthDeath/Forward/FBDAgesWritten`). Their normalisers are the masses `Z_R(d)` and `Z_∞(d)` over
the trees with those ages, by a polynomial recursion over the fossil ages (`fbdRootAgesNorm_eq_rec`,
`fbdAgesNorm_eq_rec`).

The laws are on sampled-ancestor trees `SATree ι`, not `TimeTree ι`: a sample can be a sampled
ancestor, a vertex of degree two. A sampled-ancestor tree is a tree on all the `n` taxa
(PhyloSpec's `Tree<numTaxa = n>`), with each sampled ancestor written as the parent of its own tip
(the zero-length-edge representation).

`fbdGivenAges` is `saRootPrior` at `r = 0` (`BirthDeath/SampledAncestorsRootAge`). Its
law differs from the removal model even on trees without sampled ancestors (a fossil tip has the
factor `ψ p₀(s)` rather than `ψ`), and at `r = 1` the same construction is `bdsRemovalRootAge`
(`fbdGivenAges_removal`). The extinction rate is positive: then `p₀ > 0` before the present
(`bdsP0_pos`), so every fossil tip has positive probability; at `μ = 0`, `ρ = 1` a fossil could
not be a tip. The turnover of the diversification overload is in `(0, 1)`.

**Argument types.** Where the mathematics allows it, an argument type is wider than PhyloSpec's:
`deathRate` is in `[0, ∞)` (at `0`, pure birth with sampling; the priors put no condition on the
death rate), and `turnover` in `[0, 1)` (at `ε = 0` the death rate `ε b` is `0`). Where it does
not, it is stricter: `turnover` is below `1` (at `ε ≥ 1` the birth rate `r / (1 - ε)` is not
positive), and `BirthDeath`'s `samplingProbability` is in `(0, 1]` rather than `[0, 1]` (with every
tip at the present, no tips are sampled at `0`; CODEPhylo/phylospec#206). In `bdsRemovalRootAge`
the extinction rate is in `[0, ∞)` and the sampling probability `ρ` in `[0, 1]`, with the
constraint, across the arguments and the data, that at `ρ = 0` every taxon has a positive age: then
every tip is a fossil, sampled at rate `ψ > 0`, and a tip at the present has probability `0`. The
tree argument of `PhyloCTMC` has all the taxa as tips, as PhyloSpec's `Tree<numTaxa = n>` does. Its
Q-matrix carries its stationary frequencies, which are the root frequencies.

**Bound elsewhere.** The Q-matrix generators (`jc69`, `k80`, `f81`, `hky`, `gtr`, `mk`) are in
`Spec/SubstitutionModels`, the site and branch rates of `PhyloCTMC` in `Spec/PhyloCTMCRates`,
`Spec/PhyloCTMCBranchRates` and `Spec/PhyloCTMCSiteQ`, and `RelaxedClock` in `Spec/Combinators`.
`StrictClock` is a point mass, with no density, and is not a binding.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

/-! ### The coalescent -/

section Coalescent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **PhyloSpec's `Coalescent(populationSize: PositiveReal, taxa)`**: the coalescent with constant
population size and the sampling ages `s` of the taxa, on `refMeasure s` with the density
`treeDens θ s 0`. The ages are nonnegative in PhyloSpec, so starting the process at `0` constrains
nothing. -/
@[phylospec "phylospec.distributions.tree.Coalescent" "populationSize" "taxa",
  cites kingman1982a kingman1982b rodrigo1999 drummond2002]
noncomputable def coalescent (s : ι → NonNegativeReal) : PSDistribution PositiveReal (TimeTree ι) where
  ref := refMeasure fun i => (s i : ℝ)
  dens θ := treeDens θ.1 (fun i => (s i : ℝ)) 0
  measurable_dens := measurable_treeDens_param measurable_subtype_coe _ 0
  dens_ne_top θ t := treeDens_ne_top θ.1 _ 0 t
  isProb θ := by
    rw [← treePrior_eq_withDensity θ.2 (isConstRate_constRate θ.1 θ.2)]
    infer_instance

/-- **The law of `Coalescent(populationSize = θ)` is the coalescent with constant size `θ`.** -/
@[phylospec_law coalescent
  r"$t$ is a time-tree on the $n$ taxa, sampled at the ages $s_a \ge 0$ (data, `taxa`): a labelled
    ranked tree and the coalescence heights $x_0 < x_1 < \dots < x_{n-2}$ in order of rank
    (`rankHeights`), each above the sampling ages of the tips below it; the formula holds at every
    such tree with distinct coalescence heights, where the density is positive (`SampledAt`,
    `Coalescent/Support.lean`). $\tau_0 < \tau_1 < \cdots < \tau_m$ are $0$, the sampling ages and the
    coalescence heights, without repeats, in increasing order (`eventTime`, `eventCount`), so
    $\tau_0 = 0$: at most $2n$ points ($0$, $n$ sampling ages, $n - 1$ coalescences), so $m \le 2n -
    1$, and $m = n - 1$ with every tip at the present. The sum is over all the $m$ intervals between
    consecutive events, those that end at a sampling age included; $k_i$ is the number of lineages
    in $(\tau_i, \tau_{i+1})$: the tips sampled by $\tau_i$ less the coalescences by $\tau_i$
    (`intervalLineages`). Every pair of lineages coalesces at rate $1/\theta$; the factor in front
    has one $1/\theta$ for each of the $n - 1$ coalescences. With every tip at the present,
    $\tau_{i+1} = x_i$ and $k_i = n - i$. Random: the ranked tree and the heights; given: $\theta$
    and the sampling ages. The density is defined coalescence by coalescence (`treeDens`,
    `stepDens`); `treeDens_eq_intervals` turns it into the sum over intervals."
  r"`refMeasure s`: the sum over the labelled ranked trees of Lebesgue measure $dx_0 \cdots
    dx_{n-2}$ on the heights in order of rank that are valid for the sampling ages, carried to tree
    space."
  r"None: the density is that of the coalescent `treePrior (constRate θ) s 0`, a probability measure
    (`treePrior_eq_withDensity`)."]
theorem coalescent_law (s : ι → NonNegativeReal) (θ : PositiveReal) :
    (coalescent s).law θ = treePrior (constRate θ.1 θ.2) (fun i => (s i : ℝ)) 0 :=
  (treePrior_eq_withDensity θ.2 (isConstRate_constRate θ.1 θ.2) _ 0).symm

end Coalescent

/-! ### Birth-death, conditioned on the origin -/

section BirthDeath

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Sampling probabilities at which tips are sampled: `(0, 1]`. -/
abbrev PosProbability : Type := {p : ℝ // 0 < p ∧ p ≤ 1}

/-- The arguments of `birthDeathOrigin`: birth rate, death rate (`0` allowed: pure birth with
sampling), sampling probability, origin. -/
abbrev BDArgs : Type := PositiveReal × NonNegativeReal × PosProbability × PositiveReal

theorem measurable_bdArgsDens :
    Measurable (Function.uncurry (bdDens (ι := ι) (fun a : BDArgs => a.1.1) (fun a => a.2.1.1)
      (fun a => a.2.2.1.1) (fun a => a.2.2.2.1))) :=
  measurable_bdDens (measurable_subtype_coe.comp measurable_fst)
    (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
    (measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    (measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

theorem withDensity_bdArgsDens (a : BDArgs) :
    (refMeasure fun _ : ι => (0 : ℝ)).withDensity (bdDens (ι := ι) (fun a : BDArgs => a.1.1)
      (fun a => a.2.1.1) (fun a => a.2.2.1.1) (fun a => a.2.2.2.1) a)
      = bdPrior a.1.1 a.2.1.1 a.2.2.1.1 a.2.2.2.1 :=
  (densKernel_apply measurable_bdArgsDens a).symm.trans
    (bdKernel_apply (ι := ι) (b := fun a : BDArgs => a.1.1) (d := fun a => a.2.1.1)
      (ρ := fun a => a.2.2.1.1) (T := fun a => a.2.2.2.1)
      (measurable_subtype_coe.comp measurable_fst)
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
      (measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      (measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))) a)

/-- The birth-death prior with birth rate `b`, death rate `d`, sampling probability `ρ` and time of
origin `T`, all the tips at the present, conditioned on the number of tips: `bdPrior`. Not the
`rootAge` overload of PhyloSpec, which is `birthDeathRootAge`. -/
noncomputable def birthDeathOrigin : PSDistribution BDArgs (TimeTree ι) where
  ref := refMeasure fun _ : ι => (0 : ℝ)
  dens := bdDens (fun a : BDArgs => a.1.1) (fun a => a.2.1.1) (fun a => a.2.2.1.1)
    (fun a => a.2.2.2.1)
  measurable_dens := measurable_bdArgsDens
  dens_ne_top := bdDens_ne_top
  isProb a := by
    rw [withDensity_bdArgsDens]
    exact isProbabilityMeasure_bdPrior (mul_pos a.2.2.1.2.1 a.1.2) a.2.2.2.2

/-- The law of `birthDeathOrigin` is the birth-death prior. -/
theorem birthDeathOrigin_law (a : BDArgs) :
    (birthDeathOrigin (ι := ι)).law a = bdPrior a.1.1 a.2.1.1 a.2.2.1.1 a.2.2.2.1 :=
  withDensity_bdArgsDens a

/-- Turnovers at which the birth rate `r / (1 - ε)` is positive and the death rate `ε b`
nonnegative: `[0, 1)`. -/
abbrev Turnover : Type := {ε : ℝ // 0 ≤ ε ∧ ε < 1}

/-- The birth and death rates of a diversification rate `r = b - d` and a turnover `ε = d / b`. -/
noncomputable def ofDivTurnover (a : PositiveReal × Turnover × PosProbability × PositiveReal) :
    BDArgs :=
  (⟨a.1.1 / (1 - a.2.1.1), div_pos a.1.2 (by linarith [a.2.1.2.2])⟩,
    ⟨a.2.1.1 * (a.1.1 / (1 - a.2.1.1)),
      mul_nonneg a.2.1.2.1 (div_pos a.1.2 (by linarith [a.2.1.2.2])).le⟩,
    a.2.2)

theorem measurable_ofDivTurnover : Measurable ofDivTurnover := by
  have hr : Measurable fun a : PositiveReal × Turnover × PosProbability × PositiveReal =>
      a.1.1 / (1 - a.2.1.1) :=
    (measurable_subtype_coe.comp measurable_fst).div
      (measurable_const.sub (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)))
  refine (hr.subtype_mk).prodMk ((((measurable_subtype_coe.comp
    (measurable_fst.comp measurable_snd)).mul hr).subtype_mk).prodMk
    (measurable_snd.comp measurable_snd))

/-- The rates of `ofDivTurnover` have the diversification rate and turnover asked for. -/
theorem ofDivTurnover_spec (a : PositiveReal × Turnover × PosProbability × PositiveReal) :
    (ofDivTurnover a).1.1 - (ofDivTurnover a).2.1.1 = a.1.1 ∧
      (ofDivTurnover a).2.1.1 / (ofDivTurnover a).1.1 = a.2.1.1 := by
  have h1 : 1 - a.2.1.1 ≠ 0 := by linarith [a.2.1.2.2]
  have ha : a.1.1 ≠ 0 := a.1.2.ne'
  simp only [ofDivTurnover]
  refine ⟨?_, ?_⟩
  · field_simp
  · field_simp

/-- `birthDeathOrigin` by diversification rate and turnover. PhyloSpec's
`BirthDeath(diversificationRate, turnover, ...)` without a root age is `birthDeathTaxaDivTurnover`. -/
noncomputable def birthDeathDivTurnover :
    PSDistribution (PositiveReal × Turnover × PosProbability × PositiveReal) (TimeTree ι) :=
  (birthDeathOrigin (ι := ι)).comap ofDivTurnover measurable_ofDivTurnover

/-- **The two overloads agree**: `BirthDeath(r, ε)` is `BirthDeath(b, d)` at `b = r / (1 - ε)` and
`d = ε b`. -/
theorem birthDeathDivTurnover_eq (a : PositiveReal × Turnover × PosProbability × PositiveReal) :
    (birthDeathDivTurnover (ι := ι)).law a = (birthDeathOrigin (ι := ι)).law (ofDivTurnover a) :=
  rfl

/-! ### Birth-death and Yule, conditioned on the root age -/

/-- **PhyloSpec's `BirthDeath(birthRate, deathRate, samplingProbability, taxa, rootAge)`**: the
birth-death prior conditioned on the age `R` of the root, as a Markov kernel in `(b, d, ρ, R)`. -/
@[phylospec "phylospec.distributions.tree.BirthDeath"
  "birthRate,deathRate,samplingProbability,rootAge" "taxa",
  cites kendall1948 nee1994 yang1997 gernhard2008 stadler2009]
noncomputable def birthDeathRootAge : Kernel BDArgs (TimeTree ι) :=
  bdRootKernel (measurable_subtype_coe.comp measurable_fst)
    (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
    (measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    (measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

@[phylospec_law birthDeathRootAge
  r"$t$ is a time-tree on the $n \ge 2$ taxa, all at the present: a labelled ranked tree, the root
    at the height $R$ almost surely (`ae_bdRootPrior`), and the heights $0 < y_0 < \dots < y_{n-3} <
    R$ of the other interior nodes in order of rank. The formula is the density of those heights,
    the same for each ranked tree. Random: the ranked tree, uniform (`bdRootPrior_ranked`), and the
    heights below the root, the order statistics of $n - 2$ independent node depths on $(0, R)$
    (`bdDepth`). Given: $b > 0$, $d \ge 0$, $\rho \in (0, 1]$, $R$ and $n$. $F$ has the closed form
    $1 + \rho b\,(e^{(b-d)t} - 1)/(b - d)$ for $b \ne d$ (`bdF_eq`) and $1 + \rho b\,t$ for $b = d$;
    $1/F(t)$ is the probability that a node depth of the coalescent point process exceeds $t$. The
    constant in front is $(n-2)!/|\mathcal R_n|$, with $|\mathcal R_n| = n!\,(n-1)!/2^{n-1}$ the
    number of labelled ranked trees on $n$ taxa (`rootConst_eq`)."
  r"Depends on $R$: the sum over the labelled ranked trees of Lebesgue measure $dy_0 \cdots
    dy_{n-3}$ on the heights below the root, with the root put at $R$, carried to tree space
    (`rootIidPrior`). With the root height fixed the law has no density on a reference measure that
    does not depend on $R$, such as `refMeasure 0`: the binding is a Markov kernel in its arguments,
    not a `PSDistribution`."
  r"None: the density of a node depth integrates to $1$ over $(0, R)$ (`lintegral_bdDepth`), so the
    law is a probability measure (`isProbabilityMeasure_bdRootPrior`). The constant is the uniform
    ranked tree, $1/|\mathcal R_n|$, times the $(n-2)!$ orderings of the depths."]
theorem birthDeathRootAge_apply (a : BDArgs) :
    birthDeathRootAge (ι := ι) a = bdRootPrior a.1.1 a.2.1.1 a.2.2.1.1 a.2.2.2.1 := rfl

instance : IsMarkovKernel (birthDeathRootAge (ι := ι)) :=
  isMarkovKernel_bdRootKernel _ _ _ _ (fun a => mul_pos a.2.2.1.2.1 a.1.2) fun a => a.2.2.2.2

/-- PhyloSpec's `BirthDeath(diversificationRate, turnover, samplingProbability, rootAge, taxa)`. -/
@[phylospec "phylospec.distributions.tree.BirthDeath"
  "diversificationRate,turnover,samplingProbability,rootAge" "taxa",
  cites kendall1948 nee1994 yang1997 gernhard2008 stadler2009]
noncomputable def birthDeathRootAgeDivTurnover :
    Kernel (PositiveReal × Turnover × PosProbability × PositiveReal) (TimeTree ι) :=
  (birthDeathRootAge (ι := ι)).comap ofDivTurnover measurable_ofDivTurnover

@[phylospec_law birthDeathRootAgeDivTurnover
  r"The law of `birthDeathRootAge` at the birth rate $b = r/(1 - \varepsilon)$ and the death rate $d
    = \varepsilon r/(1 - \varepsilon)$, those with the diversification rate $r = b - d > 0$ and the
    turnover $\varepsilon = d/b \in [0, 1)$ (`ofDivTurnover`, `ofDivTurnover_spec`). $t$ is a
    time-tree on the $n \ge 2$ taxa, all at the present: a labelled ranked tree, the root at the
    height $R$ almost surely (`ae_bdRootPrior`), and the heights $0 < y_0 < \dots < y_{n-3} < R$ of
    the other interior nodes in order of rank. The formula is the density of those heights, the same
    for each ranked tree. Random: the ranked tree, uniform (`bdRootPrior_ranked`), and the heights
    below the root, the order statistics of $n - 2$ independent node depths on $(0, R)$ (`bdDepth`).
    Given: $r$, $\varepsilon$, $\rho \in (0, 1]$, $R$ and $n$. The constant in front is
    $(n-2)!/|\mathcal R_n|$, with $|\mathcal R_n| = n!\,(n-1)!/2^{n-1}$ the number of labelled
    ranked trees on $n$ taxa (`rootConst_eq`)."
  r"Depends on $R$: the sum over the labelled ranked trees of Lebesgue measure $dy_0 \cdots
    dy_{n-3}$ on the heights below the root, with the root put at $R$, carried to tree space
    (`rootIidPrior`). With the root height fixed the law has no density on a reference measure that
    does not depend on $R$, such as `refMeasure 0`: the binding is a Markov kernel in its arguments,
    not a `PSDistribution`."
  r"None: the density of a node depth integrates to $1$ over $(0, R)$ (`lintegral_bdDepth`), so the
    law is a probability measure (`isProbabilityMeasure_bdRootPrior`). The constant is the uniform
    ranked tree, $1/|\mathcal R_n|$, times the $(n-2)!$ orderings of the depths."]
theorem birthDeathRootAgeDivTurnover_apply
    (a : PositiveReal × Turnover × PosProbability × PositiveReal) :
    birthDeathRootAgeDivTurnover (ι := ι) a = birthDeathRootAge (ofDivTurnover a) := rfl

instance : IsMarkovKernel (birthDeathRootAgeDivTurnover (ι := ι)) := by
  unfold birthDeathRootAgeDivTurnover; infer_instance

/-- **PhyloSpec's `Yule(birthRate, rootAge, taxa)`**: the Yule prior conditioned on the age `R` of
the root, as a Markov kernel in `(b, R)`. -/
@[phylospec "phylospec.distributions.tree.Yule" "birthRate,rootAge" "taxa",
  cites yule1925]
noncomputable def yuleRootAge : Kernel (PositiveReal × PositiveReal) (TimeTree ι) :=
  bdRootKernel (b := fun a : PositiveReal × PositiveReal => a.1.1) (d := fun _ => 0)
    (ρ := fun _ => 1) (R := fun a => a.2.1) (measurable_subtype_coe.comp measurable_fst)
    measurable_const measurable_const (measurable_subtype_coe.comp measurable_snd)

@[phylospec_law yuleRootAge
  r"The birth-death law of `birthDeathRootAge` at $d = 0$, $\rho = 1$ (`yuleRootPrior b R =
    bdRootPrior b 0 1 R`, `yuleDepth_eq`). $t$ is a time-tree on the $n \ge 2$ taxa, all at the
    present: a labelled ranked tree, the root at the height $R$ almost surely (`ae_bdRootPrior`),
    and the heights $0 < y_0 < \dots < y_{n-3} < R$ of the other interior nodes in order of rank.
    The formula is the density of those heights, the same for each ranked tree. Random: the ranked
    tree, uniform (`bdRootPrior_ranked`), and the heights below the root, the order statistics of $n
    - 2$ independent node depths on $(0, R)$ (`bdDepth`). Given: $b$, $R$ and $n$. The constant in
    front is $(n-2)!/|\mathcal R_n|$, with $|\mathcal R_n| = n!\,(n-1)!/2^{n-1}$ the number of
    labelled ranked trees on $n$ taxa (`rootConst_eq`)."
  r"Depends on $R$: the sum over the labelled ranked trees of Lebesgue measure $dy_0 \cdots
    dy_{n-3}$ on the heights below the root, with the root put at $R$, carried to tree space
    (`rootIidPrior`). With the root height fixed the law has no density on a reference measure that
    does not depend on $R$, such as `refMeasure 0`: the binding is a Markov kernel in its arguments,
    not a `PSDistribution`."
  r"None: the density of a node depth integrates to $1$ over $(0, R)$ (`lintegral_bdDepth`), so the
    law is a probability measure (`isProbabilityMeasure_bdRootPrior`). The constant is the uniform
    ranked tree, $1/|\mathcal R_n|$, times the $(n-2)!$ orderings of the depths."]
theorem yuleRootAge_apply (a : PositiveReal × PositiveReal) :
    yuleRootAge (ι := ι) a = yuleRootPrior a.1.1 a.2.1 := rfl

instance : IsMarkovKernel (yuleRootAge (ι := ι)) :=
  isMarkovKernel_bdRootKernel _ _ _ _ (fun a => by simpa using a.1.2) fun a => a.2.2

/-- **The two overloads agree**: `Yule(birthRate = b, rootAge = R, taxa)` is
`BirthDeath(birthRate = b, deathRate = 0, samplingProbability = 1, taxa, rootAge = R)`. PhyloSpec
currently types `deathRate` as `PositiveReal` (CODEPhylo/phylospec#196), so the spec does not yet
include the case `d = 0`; `BDArgs` here admits it. -/
theorem yuleRootAge_eq (a : PositiveReal × PositiveReal) :
    yuleRootAge (ι := ι) a = birthDeathRootAge (a.1, ⟨0, le_rfl⟩, ⟨1, one_pos, le_rfl⟩, a.2) :=
  rfl

theorem measurable_yuleDens :
    Measurable (Function.uncurry fun b : PositiveReal => yuleTaxaDens (ι := ι) b.1) := by
  have hp : Measurable fun z : PositiveReal × TimeTree ι => ((z.1 : ℝ), z.2) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have h := (measurable_yuleTaxaDens (ι := ι)).comp hp
  exact h

/-- **PhyloSpec's `Yule(birthRate, taxa)`**, conditioned on the number of taxa only, with two or more
taxa: the density `yuleTaxaDens b` on `refMeasure 0`. -/
@[phylospec "phylospec.distributions.tree.Yule" "birthRate" "taxa",
  cites yule1925 gernhard2008]
noncomputable def yule (hn : 2 ≤ Fintype.card ι) : PSDistribution PositiveReal (TimeTree ι) where
  ref := refMeasure fun _ : ι => (0 : ℝ)
  dens b := yuleTaxaDens b.1
  measurable_dens := measurable_yuleDens
  dens_ne_top b t := yuleTaxaDens_ne_top b.1 t
  isProb b := by
    rw [← yuleTaxaPrior_eq_withDensity hn b.2]
    exact isProbabilityMeasure_yuleTaxaPrior b.2

/-- The law of `Yule(birthRate = b, taxa)` is the Yule prior conditioned on the number of taxa. -/
@[phylospec_law yule
  r"$t$ is a time-tree on the $n \ge 2$ taxa, all at the present: a labelled ranked tree and the
    heights $0 < x_0 < \dots < x_{n-2}$ of its interior nodes in order of rank (`rankHeights`),
    $x_{n-2}$ the root; the formula holds at every such tree with distinct node heights, where the
    density is positive (`SampledAt`, `Coalescent/Support.lean`). Random: the ranked tree and
    all the heights, the root included; given: $b$ and $n$. The constant in front is $n!/|\mathcal
    R_n|$ (`yuleTaxaG`, `yuleConst_eq`), where $|\mathcal R_n| = n!\,(n-1)!/2^{n-1}$ is the number
    of labelled ranked trees on $n$ taxa. The law is the root height with its marginal density
    followed by the Yule prior conditioned on that root age (`yuleTaxaPrior`)."
  r"`refMeasure 0`: the sum over the labelled ranked trees of Lebesgue measure $dx_0 \cdots
    dx_{n-2}$ on the heights in order of rank, carried to tree space."
  r"None: the density integrates to $1$ (`yuleTaxaPrior_eq_withDensity`,
    `isProbabilityMeasure_yuleTaxaPrior`)."]
theorem yule_law (hn : 2 ≤ Fintype.card ι) (b : PositiveReal) :
    (yule (ι := ι) hn).law b = yuleTaxaPrior b.1 :=
  (yuleTaxaPrior_eq_withDensity hn b.2).symm

/-! ### Birth-death, conditioned on the number of taxa only -/

/-- The arguments of `birthDeathTaxa`: birth rate, death rate (`0` allowed) and sampling
probability. -/
abbrev BDTaxaArgs : Type := PositiveReal × NonNegativeReal × PosProbability

theorem measurable_bdTaxaArgsDens :
    Measurable (Function.uncurry fun a : BDTaxaArgs => bdTaxaDens (ι := ι) a.1.1 a.2.1.1 a.2.2.1) := by
  have hp : Measurable fun z : BDTaxaArgs × TimeTree ι =>
      (((z.1.1 : ℝ), (z.1.2.1 : ℝ), (z.1.2.2 : ℝ)), z.2) :=
    ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
        (measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))).prodMk
      measurable_snd
  have h := (measurable_bdTaxaDens (ι := ι)).comp hp
  exact h

/-- **PhyloSpec's `BirthDeath(birthRate, deathRate, samplingProbability, taxa)`**, without a root
age: conditioned on the number of taxa only, with two or more taxa, the time of origin integrated
out under the improper uniform prior (Gernhard 2008). The density `bdTaxaDens b d ρ` on
`refMeasure 0`, a probability law for every birth rate, death rate and sampling probability. -/
@[phylospec "phylospec.distributions.tree.BirthDeath"
  "birthRate,deathRate,samplingProbability" "taxa",
  cites gernhard2008
  "conditioned on the number of tips only: the origin integrated out under the improper uniform \
  prior, giving the density `n!/R · (W∞ - W(R))/W∞ⁿ · ∏_j F'(x_j)/F(x_j)²`, `W = 1 - 1/F` (for \
  Yule, `n!/R · e^{-bR} ∏_j b e^{-b x_j}`)"
  "Gernhard for the improper uniform prior on the origin; the closed form is derived here, as a \
  root height followed by the prior given the root age, for every `b > 0`, `d ≥ 0`, `ρ ∈ (0, \
  1]`, including `d > b`, where `1/F(∞) > 0` and `W∞ < 1`"
  with PhyloLean.yuleTaxaPrior PhyloLean.bdTaxaPrior PhyloLean.Spec.yule,
  cites kendall1948 nee1994 yang1997 aldous2005 gernhard2008 stadler2009]
noncomputable def birthDeathTaxa (hn : 2 ≤ Fintype.card ι) : PSDistribution BDTaxaArgs (TimeTree ι) where
  ref := refMeasure fun _ : ι => (0 : ℝ)
  dens a := bdTaxaDens a.1.1 a.2.1.1 a.2.2.1
  measurable_dens := measurable_bdTaxaArgsDens
  dens_ne_top a t := bdTaxaDens_ne_top _ _ _ t
  isProb a := by
    rw [← bdTaxaPrior_eq_withDensity hn (mul_pos a.2.2.2.1 a.1.2)]
    exact isProbabilityMeasure_bdTaxaPrior (mul_pos a.2.2.2.1 a.1.2)

/-- The law of `BirthDeath(birthRate = b, deathRate = d, samplingProbability = ρ, taxa)` is the
birth-death prior conditioned on the number of taxa. -/
@[phylospec_law birthDeathTaxa
  r"$t$ is a time-tree on the $n \ge 2$ taxa, all at the present: a labelled ranked tree and the
    heights $0 < x_0 < \dots < x_{n-2}$ of its interior nodes in order of rank (`rankHeights`),
    $x_{n-2}$ the root; the formula holds at every such tree with distinct node heights. Random:
    the ranked tree and all the heights, the root included; given: $b$, $d$, $\rho$ and $n$. The
    time of origin is integrated out under the improper uniform prior (Gernhard 2008): given the
    origin $T$ the reconstructed tree has the density $p_1(T) \prod_j b\,p_1(x_j)$ with $p_1 =
    F'/(b F^2)$, and $\int_R^\infty p_1(T)\,dT = (1/F(R) - 1/F(\infty))/b$ is finite for every
    $b > 0$, $d \ge 0$ and $\rho \in (0, 1]$. $W(t) = 1 - 1/F(t)$ increases to $W_\infty = \rho b
    / (\rho b + (d - b)^+)$, which is $1$ unless $d > b$. The constant in front is $n!/|\mathcal
    R_n|$, with $|\mathcal R_n| = n!\,(n-1)!/2^{n-1}$ the number of labelled ranked trees. The law
    is the root height with its marginal density followed by the birth-death prior conditioned on
    that root age (`bdTaxaPrior`); at $d = 0$, $\rho = 1$ it is `Yule(birthRate, taxa)`."
  r"`refMeasure 0`: the sum over the labelled ranked trees of Lebesgue measure $dx_0 \cdots
    dx_{n-2}$ on the heights in order of rank, carried to tree space."
  r"None: the density integrates to $1$ (`bdTaxaPrior_eq_withDensity`,
    `isProbabilityMeasure_bdTaxaPrior`)."]
theorem birthDeathTaxa_law (hn : 2 ≤ Fintype.card ι) (a : BDTaxaArgs) :
    (birthDeathTaxa (ι := ι) hn).law a = bdTaxaPrior a.1.1 a.2.1.1 a.2.2.1 :=
  (bdTaxaPrior_eq_withDensity hn (mul_pos a.2.2.2.1 a.1.2)).symm

/-- **The two overloads agree**: `Yule(birthRate = b, taxa)` is
`BirthDeath(birthRate = b, deathRate = 0, samplingProbability = 1, taxa)`, both conditioned on the
number of taxa only with the origin under the improper uniform prior (`bdTaxaPrior_yule`). PhyloSpec
currently types `deathRate` as `PositiveReal` (CODEPhylo/phylospec#196), so the spec does not yet
include the case `d = 0`; `BDTaxaArgs` here admits it. -/
theorem yule_law_eq_birthDeathTaxa (hn : 2 ≤ Fintype.card ι) (b : PositiveReal) :
    (yule (ι := ι) hn).law b = (birthDeathTaxa (ι := ι) hn).law (b, ⟨0, le_rfl⟩, ⟨1, one_pos, le_rfl⟩) := by
  rw [yule_law, birthDeathTaxa_law]
  exact (bdTaxaPrior_yule b.2).symm

/-- The birth and death rates, and the sampling probability, of a diversification rate and a
turnover: `ofDivTurnover` without the origin. -/
noncomputable def ofDivTurnoverTaxa (a : PositiveReal × Turnover × PosProbability) : BDTaxaArgs :=
  (⟨a.1.1 / (1 - a.2.1.1), div_pos a.1.2 (by linarith [a.2.1.2.2])⟩,
    ⟨a.2.1.1 * (a.1.1 / (1 - a.2.1.1)),
      mul_nonneg a.2.1.2.1 (div_pos a.1.2 (by linarith [a.2.1.2.2])).le⟩,
    a.2.2)

theorem measurable_ofDivTurnoverTaxa : Measurable ofDivTurnoverTaxa := by
  have hr : Measurable fun a : PositiveReal × Turnover × PosProbability =>
      a.1.1 / (1 - a.2.1.1) :=
    (measurable_subtype_coe.comp measurable_fst).div
      (measurable_const.sub (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)))
  exact (hr.subtype_mk).prodMk ((((measurable_subtype_coe.comp
    (measurable_fst.comp measurable_snd)).mul hr).subtype_mk).prodMk
    (measurable_snd.comp measurable_snd))

/-- **PhyloSpec's `BirthDeath(diversificationRate, turnover, samplingProbability, taxa)`**, without a
root age: the reparameterisation of `birthDeathTaxa`. -/
@[phylospec "phylospec.distributions.tree.BirthDeath"
  "diversificationRate,turnover,samplingProbability" "taxa",
  cites kendall1948 nee1994 yang1997 aldous2005 gernhard2008 stadler2009]
noncomputable def birthDeathTaxaDivTurnover (hn : 2 ≤ Fintype.card ι) :
    PSDistribution (PositiveReal × Turnover × PosProbability) (TimeTree ι) :=
  (birthDeathTaxa (ι := ι) hn).comap ofDivTurnoverTaxa measurable_ofDivTurnoverTaxa

@[phylospec_law birthDeathTaxaDivTurnover
  r"The law of `birthDeathTaxa` at the birth rate $b = r/(1 - \varepsilon)$ and the death rate $d
    = \varepsilon r/(1 - \varepsilon)$, those with the diversification rate $r = b - d > 0$ and the
    turnover $\varepsilon = d/b \in [0, 1)$ (`ofDivTurnoverTaxa`). Since $d < b$, $W_\infty = 1$."
  r"`refMeasure 0`, as for `birthDeathTaxa`."
  r"None, as for `birthDeathTaxa`."]
theorem birthDeathTaxaDivTurnover_law (hn : 2 ≤ Fintype.card ι)
    (a : PositiveReal × Turnover × PosProbability) :
    (birthDeathTaxaDivTurnover (ι := ι) hn).law a = (birthDeathTaxa (ι := ι) hn).law (ofDivTurnoverTaxa a) :=
  rfl

/-! ### Birth-death-sampling with removal, conditioned on the root age -/

/-- The arguments of `bdsRemovalRootAge`, for taxa of ages `a`: speciation,
extinction (`0` allowed) and serial sampling rates, the sampling probability `ρ` at the present
(`0` allowed), and a root age above every taxon (CODEPhylo/phylospec#203); at `ρ = 0` every taxon
has a positive age, as no tip is sampled at the present. -/
abbrev BDSRootArgs (a : ι → NonNegativeReal) : Type :=
  {p : PositiveReal × NonNegativeReal × PositiveReal × Probability × PositiveReal //
    (∀ i, (a i : ℝ) < p.2.2.2.2.1) ∧ ((p.2.2.2.1 : ℝ) = 0 → ∀ i, 0 < (a i : ℝ))}

theorem measurable_bdsRootArgs_coord {a : ι → NonNegativeReal} :
    Measurable (fun p : BDSRootArgs a => (p.1.1 : ℝ)) ∧ Measurable (fun p : BDSRootArgs a => (p.1.2.1 : ℝ)) ∧
    Measurable (fun p : BDSRootArgs a => (p.1.2.2.1 : ℝ)) ∧
    Measurable (fun p : BDSRootArgs a => (p.1.2.2.2.1.1 : ℝ)) ∧
    Measurable (fun p : BDSRootArgs a => (p.1.2.2.2.2 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop

/-- **Birth-death-sampling with removal, conditioned on the root age**, for taxa of ages `a`:
Stadler's birth-death-sampling prior, in which a sampled lineage is removed (every sample is a tip),
conditioned on the root age and the ages of the taxa, as a kernel in the rates, the sampling
probability and the root age. PhyloSpec has no component for it, so it is not tagged. PhyloSpec's
`FossilizedBirthDeath` samples without removal (sampled ancestors), and its law differs even on
trees without sampled ancestors (a fossil tip has the factor `ψ p₀(s)` rather than `ψ`): it is
`fbdGivenAges`, conditioned on the root age, the taxa and their ages. -/
noncomputable def bdsRemovalRootAge (a : ι → NonNegativeReal) :
    Kernel (BDSRootArgs a) (TimeTree ι) :=
  bdsRootKernel measurable_bdsRootArgs_coord.1 measurable_bdsRootArgs_coord.2.1 measurable_bdsRootArgs_coord.2.2.1
    measurable_bdsRootArgs_coord.2.2.2.1 measurable_bdsRootArgs_coord.2.2.2.2 fun i => (a i : ℝ)

theorem bdsRemovalRootAge_apply (a : ι → NonNegativeReal) (p : BDSRootArgs a) :
    bdsRemovalRootAge a p = bdsRootPrior p.1.1.1 p.1.2.1.1 p.1.2.2.1.1 p.1.2.2.2.1.1
      (fun i => (a i : ℝ)) p.1.2.2.2.2.1 := rfl

/-- With two or more taxa it is a Markov kernel. -/
theorem isMarkovKernel_bdsRemovalRootAge (hn : 2 ≤ Fintype.card ι)
    (a : ι → NonNegativeReal) : IsMarkovKernel (bdsRemovalRootAge a) := by
  refine isMarkovKernel_bdsRootKernel hn _ _ _ _ _ (fun i => (a i).2) (fun p => p.1.1.2)
    (fun p => bdsC1_pos p.1.1.2 p.1.2.2.1.2) (fun p => bdsC2_gt p.1.1.2 p.1.2.2.1.2 p.1.2.2.2.1.2.1)
    (fun p i => p.2.1 i) fun p i => ?_
  have hc1 := bdsC1_pos p.1.1.2 (mu := p.1.2.1.1) p.1.2.2.1.2
  have hc2 := bdsC2_gt p.1.1.2 (mu := p.1.2.1.1) p.1.2.2.1.2 p.1.2.2.2.1.2.1
  -- a taxon at the present needs `ρ > 0`, which the constraint gives; a fossil needs `ψ > 0`
  refine bdsTip_pos hc1 hc2 (a i).2 (fun h0 => lt_of_le_of_ne p.1.2.2.2.1.2.1 fun hρ =>
    (p.2.2 hρ.symm i).ne' h0) fun _ => p.1.2.2.1.2


/-! ### Fossilized birth-death given the taxa and their ages: PhyloSpec's `FossilizedBirthDeath` -/

/-- The arguments of `fbdGivenAges`, for taxa of ages `a`: speciation, extinction and
serial sampling rates, all positive as in PhyloSpec, the sampling probability `ρ` at the present
(`0` allowed), and a root age above every taxon (CODEPhylo/phylospec#203); at `ρ = 0` every taxon
has a positive age, as no tip is sampled at the present. -/
abbrev FBDArgs (a : ι → NonNegativeReal) : Type :=
  {p : PositiveReal × PositiveReal × PositiveReal × Probability × PositiveReal //
    (∀ i, (a i : ℝ) < p.2.2.2.2.1) ∧ ((p.2.2.2.1 : ℝ) = 0 → ∀ i, 0 < (a i : ℝ))}

theorem measurable_fbdArgs_coord {a : ι → NonNegativeReal} :
    Measurable (fun p : FBDArgs a => (p.1.1 : ℝ)) ∧ Measurable (fun p : FBDArgs a => (p.1.2.1 : ℝ)) ∧
    Measurable (fun p : FBDArgs a => (p.1.2.2.1 : ℝ)) ∧
    Measurable (fun p : FBDArgs a => (p.1.2.2.2.1.1 : ℝ)) ∧
    Measurable (fun p : FBDArgs a => (p.1.2.2.2.2 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop

/-- **PhyloSpec's `FossilizedBirthDeath(speciationRate, extinctionRate, serialSamplingRate,
samplingProbability, rootAge, taxa)`**: the fossilized birth-death law conditioned on the root age,
the taxa and their ages (CODEPhylo/phylospec#207), for taxa of ages `a` (`0` for an extant taxon,
positive for a fossil), carried by PhyloSpec's `taxa` as in `Coalescent`. Sampling is without
removal (removal probability `r = 0`, so sampled ancestors). A Markov kernel in the rates, the
sampling probability and the root age, into sampled-ancestor trees `SATree ι`. It is the conditional
law of the forward process given a birth at the root age, a sample on each side of it, and the ages
of the taxa (`lintegral_bdsrRootLabelled_eq_saRootPrior`). -/
@[phylospec "phylospec.distributions.tree.FossilizedBirthDeath"
  "speciationRate,extinctionRate,serialSamplingRate,samplingProbability,rootAge" "taxa",
  cites stadler2010 gavryushkina2014
  "sampling with removal probability `r`, sampled ancestors: factor `ψ (1 - r)` per ancestor, `ψ \
  (r + (1 - r) p₀) / p₁` per fossil tip, for oriented trees; a sampled ancestor has no \
  orientation, so `ψ (1 - r) / 2` per ancestor for labelled trees, as in Gavryushkina et al. \
  (2014), eq. (1), where the factor `2` is on the `m - 1` bifurcations only and the ancestors \
  carry `ψ (1 - r)`; the zero-length-edge representation of sampled-ancestor trees"
  "derived here from the forward process with removal probability `r`"
  with PhyloLean.bdsrLaw_tree PhyloLean.bdsrLaw_labelled PhyloLean.saDens PhyloLean.SATree PhyloLean.saPrior PhyloLean.saRootPrior,
  cites stadler2010 heath2014 gavryushkina2014 gavryushkina2013]
noncomputable def fbdGivenAges (a : ι → NonNegativeReal) :
    Kernel (FBDArgs a) (SATree ι) :=
  saRootKernel (remF := fun _ => 0) measurable_fbdArgs_coord.1 measurable_fbdArgs_coord.2.1
    measurable_fbdArgs_coord.2.2.1 measurable_fbdArgs_coord.2.2.2.1 measurable_const
    measurable_fbdArgs_coord.2.2.2.2 fun i => (a i : ℝ)

/-- **The law of `FossilizedBirthDeath` with a root age is the law conditioned on the root age, the
taxa and their ages**, `saRootPrior` at removal probability `0`. -/
@[phylospec_law fbdGivenAges
  r"$t$ is a sampled-ancestor tree on the $n \ge 2$ taxa (`SATree`): the set $A$ of the taxa that
    are sampled ancestors and a time-tree on all the taxa. The law is conditioned on the taxa and
    their ages: $d_i$ is the age of the taxon $i$, data carried by `taxa`, $0$ for an extant taxon
    and positive for a fossil; the root, a branching, is at the height $R$ (the root age). The
    formula is the density for a set $A$ and a ranked tree $\tau$ carrying it below the root
    (`FitsAncestorsRoot`), at the heights $0 < y_0 < \dots < y_{n-3} < R$ of the vertices below the
    root in order of rank, those that fit $\tau$ at the ages $d$ (`agesRootSupport`). $a_i = 1$ if the taxon $i$ is a sampled ancestor and $0$ if it is a tip (`saAncestor`); $b_j =
    1$ if the vertex of rank $j$ is a sampled ancestor and $0$ if it is a branching
    (`saAncestorNode`). A sampled ancestor is a vertex of degree two, written as the parent of its
    own tip, at the height $\alpha_j$, the age of its taxon (`ancestorAge`). $w$ is the factor of a
    tip (`saTip`), $4\rho$ at the present and $\psi\,p_0(s)/g(s)$ for a fossil; a sampled ancestor
    has the factor $\psi/2$ and a branching below the root $\lambda\,g(y_j)$. The two lineages at the root
    have the factor $g(R)^2$, the same for every tree, so it cancels with the normaliser and is in
    neither. $p_0(t)$ is the probability that a lineage at the height $t$ leaves no sample (`bdsP0`,
    `bdsrExt_eq_bdsP0`); $g = 1/B^2$ (`bdsG`). $\Phi_{A,\tau}$ carries the heights to the tree
    (`saTreeOfRoot`). Random: $A$, the ranked tree and the heights below the root; given: $\lambda$,
    $\mu$, $\psi > 0$, $\rho \in [0, 1]$, the ages $d$ and the root age $R$, above every age.
    Removal probability $0$: a sampled lineage continues. The law is that of the process given
    the root age, a sample on each side of the root and the ages of the $n$ taxa
    (`lintegral_bdsrRootLabelled_eq_saRootPrior`)."
  r"Depends on $R$ and on the ages $d$: for each set $A$ of sampled ancestors and each ranked tree
    $\tau$ carrying it below the root, $\nu_{A,\tau}$ on the heights of the vertices below the root
    (`saRootHeightMeasure`), Lebesgue measure on the height of a branching and the point mass at the
    age of its taxon on the height of a sampled ancestor, on the heights that fit $\tau$, carried to
    tree space (`saTreeOfRoot`) and summed over $A$ and the ranked trees (`saRootRef`). With the root
    height fixed the law has no density on a reference measure that does not depend on $R$: the
    binding is a Markov kernel in its arguments, not a `PSDistribution`."
  r"$Z = Z_R(d)$, the mass of the unnormalised density over the trees with those ages and the root at
    $R$ (`fbdRootAgesNorm`). With at least one extant taxon and the fossil ages distinct it is
    $Z_R(d) = \Psi_k''(u(R))/2^{n-1}$ (`fbdRootAgesNorm_eq_rec`, `fbdRootAgesNorm_eq_agesPsi`):
    $\Psi$ is the polynomial of the ages (`agesPoly`), $\Psi_0(y) = (m-1)!\,(4\rho)^m y^m$ for the $m$
    extant taxa and $\Psi \mapsto (y - u(s))(\psi + w(s)(y - u(s)))\,\Psi'$ over the $k$ fossil ages
    $s$, youngest first (`agesStep`), $u(t) = \lambda \int_0^t g$ (`agesU`), $\Psi'$ and $\Psi''$ the
    derivatives in $y$. An engine expands $\Psi$ about the point where it is evaluated: every
    coefficient is then positive, so no digit is lost, at a cost of $O(k(k + m))$ operations
    (`logFBDRootAgesS`). It depends on the parameters and on $R$, so it cannot be dropped in
    inference. It is finite and positive, so the law is a probability measure
    (`isMarkovKernel_fbdGivenAges`)."]
theorem fbdGivenAges_apply (a : ι → NonNegativeReal) (p : FBDArgs a) :
    fbdGivenAges a p = saRootPrior p.1.1.1 p.1.2.1.1 p.1.2.2.1.1 p.1.2.2.2.1.1 0
      (fun i => (a i : ℝ)) p.1.2.2.2.2.1 := rfl

/-- `fbdGivenAges a` is the kernel `d ↦ saRootPrior d R` (`saRootAgesKernel`) at the ages `a`. -/
theorem fbdGivenAges_eq_saRootAgesKernel (hn : 2 ≤ Fintype.card ι) (a : ι → NonNegativeReal)
    (p : FBDArgs a) :
    fbdGivenAges a p = saRootAgesKernel p.1.1.1 p.1.2.1.1 p.1.2.2.1.1 p.1.2.2.2.1.1 0 hn
      p.1.2.2.2.2.1 fun i => (a i : ℝ) := rfl

/-- With two or more taxa it is a Markov kernel. -/
theorem isMarkovKernel_fbdGivenAges (hn : 2 ≤ Fintype.card ι)
    (a : ι → NonNegativeReal) : IsMarkovKernel (fbdGivenAges a) := by
  refine isMarkovKernel_saRootKernel hn _ _ _ _ _ _ (fun i => (a i).2) (fun p => p.1.1.2)
    (fun p => p.1.2.2.1.2) (fun p => bdsC1_pos p.1.1.2 p.1.2.2.1.2)
    (fun p => bdsC2_gt p.1.1.2 p.1.2.2.1.2 p.1.2.2.2.1.2.1) (fun p i => p.2.1 i) fun p i => ?_
  -- a taxon at the present needs `ρ > 0`, which the constraint gives; a fossil tip needs `p₀ > 0`
  exact saTip_zero_pos p.1.1.2 p.1.2.1.2 p.1.2.2.1.2 p.1.2.2.2.1.2.1 p.1.2.2.2.1.2.2 (a i).2
    fun h0 => lt_of_le_of_ne p.1.2.2.2.1.2.1 fun hρ => (p.2.2 hρ.symm i).ne' h0

/-- **The same construction at `r = 1` is the removal model** `bdsRemovalRootAge`:
`saRootPrior … 1 … = bdsRootPrior` carried to the trees with no sampled ancestor
(`saRootPrior_one`). -/
theorem fbdGivenAges_removal (a : ι → NonNegativeReal) (p : FBDArgs a) :
    saRootPrior p.1.1.1 p.1.2.1.1 p.1.2.2.1.1 p.1.2.2.2.1.1 1 (fun i => (a i : ℝ)) p.1.2.2.2.2.1
      = (bdsRemovalRootAge a ⟨(p.1.1, ⟨p.1.2.1.1, p.1.2.1.2.le⟩, p.1.2.2), p.2⟩).map
        (Prod.mk ∅) :=
  saRootPrior_one _ _

/-- Turnovers at which the speciation rate `r / (1 - ε)` is positive and the extinction rate
`ε b` positive: `(0, 1)`. -/
abbrev PosTurnover : Type := {ε : ℝ // 0 < ε ∧ ε < 1}

/-- The arguments of the diversification/turnover overload of `FossilizedBirthDeath` with a root
age, for taxa of ages `a`: the turnover in `(0, 1)`, so that the speciation and extinction rates are
positive. -/
abbrev FBDDivArgs (a : ι → NonNegativeReal) : Type :=
  {p : PositiveReal × PosTurnover × PositiveReal × Probability × PositiveReal //
    (∀ i, (a i : ℝ) < p.2.2.2.2.1) ∧ ((p.2.2.2.1 : ℝ) = 0 → ∀ i, 0 < (a i : ℝ))}

/-- The speciation and extinction rates of a diversification rate `r = λ - μ` and a turnover
`ε = μ / λ`. -/
noncomputable def ofDivTurnoverFBD {a : ι → NonNegativeReal} (p : FBDDivArgs a) : FBDArgs a :=
  ⟨(⟨p.1.1.1 / (1 - p.1.2.1.1), div_pos p.1.1.2 (by linarith [p.1.2.1.2.2])⟩,
    ⟨p.1.2.1.1 * (p.1.1.1 / (1 - p.1.2.1.1)),
      mul_pos p.1.2.1.2.1 (div_pos p.1.1.2 (by linarith [p.1.2.1.2.2]))⟩,
    p.1.2.2), p.2⟩

theorem measurable_ofDivTurnoverFBD {a : ι → NonNegativeReal} :
    Measurable (ofDivTurnoverFBD (a := a)) := by
  have h1 : Measurable fun p : FBDDivArgs a => (p.1.1.1 : ℝ) := by fun_prop
  have h2 : Measurable fun p : FBDDivArgs a => (p.1.2.1.1 : ℝ) := by fun_prop
  have h3 : Measurable fun p : FBDDivArgs a => p.1.2.2 := by fun_prop
  have hr : Measurable fun p : FBDDivArgs a => p.1.1.1 / (1 - p.1.2.1.1) :=
    h1.div (measurable_const.sub h2)
  refine Measurable.subtype_mk ((hr.subtype_mk).prodMk (((h2.mul hr).subtype_mk).prodMk h3))

/-- **PhyloSpec's `FossilizedBirthDeath(diversificationRate, turnover, serialSamplingRate,
samplingProbability, rootAge, taxa)`**: `fbdGivenAges` at the speciation rate `λ = r / (1 - ε)` and
the extinction rate `μ = ε λ`. -/
@[phylospec "phylospec.distributions.tree.FossilizedBirthDeath"
  "diversificationRate,turnover,serialSamplingRate,samplingProbability,rootAge" "taxa",
  cites stadler2010 heath2014 gavryushkina2014 gavryushkina2013]
noncomputable def fbdGivenAgesDivTurnover (a : ι → NonNegativeReal) :
    Kernel (FBDDivArgs a) (SATree ι) :=
  (fbdGivenAges a).comap ofDivTurnoverFBD measurable_ofDivTurnoverFBD

/-- **The two overloads agree**: `FossilizedBirthDeath(r, ε, …, rootAge, taxa)` is
`FossilizedBirthDeath(λ, μ, …, rootAge, taxa)` at `λ = r / (1 - ε)` and `μ = ε λ`. -/
@[phylospec_law fbdGivenAgesDivTurnover
  r"The law of `fbdGivenAges` at the speciation rate $\lambda = r/(1 - \varepsilon)$ and the
    extinction rate $\mu = \varepsilon r/(1 - \varepsilon)$, those with the diversification rate
    $r = \lambda - \mu > 0$ and the turnover $\varepsilon = \mu/\lambda \in (0, 1)$ (`ofDivTurnoverFBD`): conditioned on the root age, the taxa and their ages. $t$ is a sampled-ancestor tree on the $n \ge 2$ taxa (`SATree`): the set $A$ of the taxa that
    are sampled ancestors and a time-tree on all the taxa. The law is conditioned on the taxa and
    their ages: $d_i$ is the age of the taxon $i$, data carried by `taxa`, $0$ for an extant taxon
    and positive for a fossil; the root, a branching, is at the height $R$. The formula is the
    density for a set $A$ and a ranked tree $\tau$ carrying it below the root, at the heights $y$ of
    the vertices below the root in order of rank. $a_i = 1$ if the taxon $i$ is a sampled ancestor and $0$ if it is a tip (`saAncestor`); $b_j =
    1$ if the vertex of rank $j$ is a sampled ancestor and $0$ if it is a branching
    (`saAncestorNode`). A sampled ancestor is a vertex of degree two, written as the parent of its
    own tip, at the height $\alpha_j$, the age of its taxon (`ancestorAge`). $w$ is the factor of a
    tip (`saTip`), $4\rho$ at the present and $\psi\,p_0(s)/g(s)$ for a fossil; a sampled ancestor
    has the factor $\psi/2$ and a branching below the root $\lambda\,g(y_j)$. Random: $A$, the ranked tree and
    the heights below the root; given: $r$, $\varepsilon$, $\psi > 0$, $\rho \in [0, 1]$, the ages $d$
    and the root age $R$, above every age. Removal probability $0$."
  r"As for `fbdGivenAges`: for each set $A$ of sampled ancestors and each ranked tree $\tau$ carrying
    it below the root, Lebesgue measure on the height of a branching and the point mass at the age of
    its taxon on the height of a sampled ancestor (`saRootHeightMeasure`), on the heights that fit
    $\tau$, carried to tree space and summed. It depends on $R$ and on the ages $d$: the binding is a
    Markov kernel in its arguments, not a `PSDistribution`."
  r"$Z = Z_R(d)$ (`fbdRootAgesNorm`) at $\lambda = r/(1 - \varepsilon)$, $\mu = \varepsilon\lambda$:
    $\Psi_k''(u(R))/2^{n-1}$ with at least one extant taxon and the fossil ages distinct
    (`fbdRootAgesNorm_eq_agesPsi`), $\Psi$ the polynomial of the ages, computed by its recursion in
    $O(k(k + m))$ operations, stably when expanded about $u(R)$ (see `fbdGivenAges`). It is finite and
    positive (`isMarkovKernel_fbdGivenAgesDivTurnover`)."]
theorem fbdGivenAgesDivTurnover_apply (a : ι → NonNegativeReal) (p : FBDDivArgs a) :
    fbdGivenAgesDivTurnover a p = fbdGivenAges a (ofDivTurnoverFBD p) := rfl

theorem isMarkovKernel_fbdGivenAgesDivTurnover (hn : 2 ≤ Fintype.card ι)
    (a : ι → NonNegativeReal) : IsMarkovKernel (fbdGivenAgesDivTurnover a) := by
  have := isMarkovKernel_fbdGivenAges hn a
  unfold fbdGivenAgesDivTurnover; infer_instance

/-! ### Fossilized birth-death given the taxa and their ages, the origin integrated out -/

/-- The arguments of `fbdGivenAgesTaxa`: speciation, extinction and serial sampling rates, all
positive as in PhyloSpec, and the sampling probability `ρ` at the present, positive: a taxon is
extant. -/
abbrev FBDAgesTaxaArgs : Type := PositiveReal × PositiveReal × PositiveReal × PosProbability

/-- The density of `fbdGivenAgesTaxa` at the ages `d`: `fbdAgesDens d / Z_∞(d)`. -/
noncomputable def fbdAgesTaxaDens (d : ι → NonNegativeReal) (p : FBDAgesTaxaArgs) (t : SATree ι) :
    ℝ≥0∞ :=
  fbdAgesDens p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1 0 (fun i => (d i : ℝ)) t
    / fbdAgesNorm p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1 0 fun i => (d i : ℝ)

theorem measurable_fbdAgesTaxaDens (d : ι → NonNegativeReal) :
    Measurable (Function.uncurry (fbdAgesTaxaDens (ι := ι) d)) := by
  have h1 : Measurable fun p : FBDAgesTaxaArgs => (p.1.1 : ℝ) := by fun_prop
  have h2 : Measurable fun p : FBDAgesTaxaArgs => (p.2.1.1 : ℝ) := by fun_prop
  have h3 : Measurable fun p : FBDAgesTaxaArgs => (p.2.2.1.1 : ℝ) := by fun_prop
  have h4 : Measurable fun p : FBDAgesTaxaArgs => (p.2.2.2.1 : ℝ) := by fun_prop
  have hD := measurable_fbdAgesDens_param (remF := fun _ => 0) h1 h2 h3 h4 measurable_const
    fun i => (d i : ℝ)
  have hZ := measurable_fbdAgesNorm_param (remF := fun _ => 0) h1 h2 h3 h4 measurable_const
    fun i => (d i : ℝ)
  exact hD.div (hZ.comp measurable_fst)

/-- The normaliser of `fbdGivenAgesTaxa` is positive. -/
theorem fbdAgesTaxaNorm_pos (d : ι → NonNegativeReal) (p : FBDAgesTaxaArgs) :
    0 < fbdAgesNorm p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1 0 fun i => (d i : ℝ) :=
  fbdAgesNorm_pos (bdsrParams_zero p.1.2 p.2.1.2.le p.2.2.1.2 p.2.2.2.2.1.le p.2.2.2.2.2) p.1.2
    p.2.2.1.2 p.2.2.2.2.1 (Or.inr (by linarith [p.2.1.2])) fun i => (d i).2

/-- **PhyloSpec's `FossilizedBirthDeath(speciationRate, extinctionRate, serialSamplingRate,
samplingProbability, taxa)`**, without a root age: the fossilized birth-death law conditioned on the
taxa and their ages `d`, at least one of them extant (age `0`), the origin integrated out under the
improper uniform prior on `(0, ∞)`. Sampling is without removal (removal probability `r = 0`, so
sampled ancestors). The reference measure `saRef d` depends on the ages, which are data, and on no
argument, so the binding is a `PSDistribution`: the density `fbdAgesDens d / Z_∞(d)`. The law is
specified for distinct fossil ages; at a tie, an event of probability `0` under the process, it is a
convention, and not the limit of the laws at distinct ages (`BirthDeath/SampledAncestors`). -/
@[phylospec "phylospec.distributions.tree.FossilizedBirthDeath"
  "speciationRate,extinctionRate,serialSamplingRate,samplingProbability" "taxa",
  cites stadler2010 heath2014 gavryushkina2014 gavryushkina2013]
noncomputable def fbdGivenAgesTaxa (d : ι → NonNegativeReal) (_h0 : ∃ i, (d i : ℝ) = 0) :
    PSDistribution FBDAgesTaxaArgs (SATree ι) where
  ref := saRef fun i => (d i : ℝ)
  dens := fbdAgesTaxaDens d
  measurable_dens := measurable_fbdAgesTaxaDens d
  dens_ne_top p t := ENNReal.div_ne_top
    (fbdAgesDens_ne_top (bdsC1_pos p.1.2 p.2.2.1.2) (bdsC2_gt p.1.2 p.2.2.1.2 p.2.2.2.2.1.le) _ t)
    (fbdAgesTaxaNorm_pos d p).ne'
  isProb p := by
    have h := isProbabilityMeasure_fbdAgesLaw (r := 0) p.1.2 p.2.2.1.2 p.2.2.2.2.1.le
      (fbdAgesTaxaNorm_pos d p)
    rw [fbdAgesLaw_eq_withDensity_div] at h
    exact h

/-- **The law of `FossilizedBirthDeath` without a root age is the law conditioned on the taxa and
their ages, the origin integrated out**, `fbdAgesLaw` at removal probability `0`. -/
@[phylospec_law fbdGivenAgesTaxa
  r"$t$ is a sampled-ancestor tree on the $n \ge 1$ taxa (`SATree`): the set $A$ of the taxa that
    are sampled ancestors and a time-tree on all the taxa. The law is conditioned on the taxa and
    their ages: $d_i$ is the age of the taxon $i$, data carried by `taxa`, $0$ for an extant taxon
    and positive for a fossil; at least one taxon is extant. The formula is the density for a
    set $A$ and a ranked tree $\tau$ carrying it (`FitsAncestors`), at the heights $0 < y_0 < \dots <
    y_{n-2}$ of the $n - 1$ vertices in order of rank, those that fit $\tau$ at the ages $d$
    (`agesSupport`). $a_i = 1$ if the taxon $i$ is a sampled ancestor and $0$ if it is a tip (`saAncestor`); $b_j =
    1$ if the vertex of rank $j$ is a sampled ancestor and $0$ if it is a branching
    (`saAncestorNode`). A sampled ancestor is a vertex of degree two, written as the parent of its
    own tip, at the height $\alpha_j$, the age of its taxon (`ancestorAge`). $w$ is the factor of a
    tip (`saTip`), $4\rho$ at the present and $\psi\,p_0(s)/g(s)$ for a fossil; a sampled ancestor
    has the factor $\psi/2$ and a branching $\lambda\,g(y_j)$. $p_0(t)$ is the probability that a lineage at
    the height $t$ leaves no sample (`bdsP0`) and $g = 1/B^2$ (`bdsG`). The process starts with one
    lineage at an origin $T$, whose factor $g(T)$ is integrated over the origins above the tree under
    the improper uniform prior: $\bar g(M) = \int_M^\infty g$ (`bdsGTail`, `lintegral_origin`), $M$
    the height of the root vertex (`agesRootHeight`). $\Phi_{A,\tau}$ carries the heights to the tree
    (`saTreeOf`). Random: $A$, the ranked tree and the heights, the root included; given: $\lambda$,
    $\mu$, $\psi > 0$, $\rho \in (0, 1]$ and the ages $d$. Removal probability $0$: a sampled lineage
    continues."
  r"`saRef d`, which depends on the ages, data, and on no parameter: for each set $A$ of sampled
    ancestors and each ranked tree $\tau$ carrying it, $\nu_{A,\tau}$ on the heights of the vertices
    (`saHeightMeasure`), Lebesgue measure on the height of a branching and the point mass at the age
    of its taxon on the height of a sampled ancestor, on the heights that fit $\tau$, carried to tree
    space (`saTreeOf`) and summed over $A$ and the ranked trees. The formula holds for almost every
    $y$."
  r"$Z = Z_\infty(d)$, the mass of the unnormalised density over the trees with those ages, the origin
    integrated out (`fbdAgesNorm`). With the fossil ages distinct it is $Z_\infty(d) =
    \Psi_k(\lambda\,\bar g(0))/(\lambda\,2^{n-1})$ (`fbdAgesNorm_eq_rec`, `fbdAgesNorm_eq_agesPsi`):
    $\Psi$ is the polynomial of the ages (`agesPoly`), $\Psi_0(y) = (m-1)!\,(4\rho)^m y^m$ for the $m$
    extant taxa and $\Psi \mapsto (y - u(s))(\psi + w(s)(y - u(s)))\,\Psi'$ over the $k$ fossil ages
    $s$, youngest first (`agesStep`), $u(t) = \lambda \int_0^t g$ (`agesU`), $\Psi'$ the derivative in
    $y$. An engine expands $\Psi$ about the point where it is evaluated: every coefficient is then
    positive, so no digit is lost, at a cost of $O(k(k + m))$ operations (`logFBDAgesS`). It depends
    on the parameters, so it cannot be dropped in inference. It is finite and positive
    (`fbdAgesNorm_ne_top`, `fbdAgesNorm_pos`), so the law is a probability measure
    (`isProbabilityMeasure_fbdAgesLaw`)."]
theorem fbdGivenAgesTaxa_law (d : ι → NonNegativeReal) (h0 : ∃ i, (d i : ℝ) = 0)
    (p : FBDAgesTaxaArgs) :
    (fbdGivenAgesTaxa d h0).law p
      = fbdAgesLaw p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1 0 fun i => (d i : ℝ) :=
  (fbdAgesLaw_eq_withDensity_div _).symm

/-- The arguments of the diversification/turnover overload of `FossilizedBirthDeath` without a root
age: the turnover in `(0, 1)`, so that the speciation and extinction rates are positive. -/
abbrev FBDAgesTaxaDivArgs : Type := PositiveReal × PosTurnover × PositiveReal × PosProbability

/-- The speciation and extinction rates of a diversification rate `r = λ - μ` and a turnover
`ε = μ / λ`. -/
noncomputable def ofDivTurnoverFBDAgesTaxa (p : FBDAgesTaxaDivArgs) : FBDAgesTaxaArgs :=
  (⟨p.1.1 / (1 - p.2.1.1), div_pos p.1.2 (by linarith [p.2.1.2.2])⟩,
    ⟨p.2.1.1 * (p.1.1 / (1 - p.2.1.1)),
      mul_pos p.2.1.2.1 (div_pos p.1.2 (by linarith [p.2.1.2.2]))⟩,
    p.2.2)

theorem measurable_ofDivTurnoverFBDAgesTaxa : Measurable ofDivTurnoverFBDAgesTaxa := by
  have hr : Measurable fun p : FBDAgesTaxaDivArgs => p.1.1 / (1 - p.2.1.1) :=
    (measurable_subtype_coe.comp measurable_fst).div
      (measurable_const.sub (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)))
  exact (hr.subtype_mk).prodMk ((((measurable_subtype_coe.comp
    (measurable_fst.comp measurable_snd)).mul hr).subtype_mk).prodMk
    (measurable_snd.comp measurable_snd))

/-- **PhyloSpec's `FossilizedBirthDeath(diversificationRate, turnover, serialSamplingRate,
samplingProbability, taxa)`**, without a root age: `fbdGivenAgesTaxa` at the speciation rate
`λ = r / (1 - ε)` and the extinction rate `μ = ε λ`. -/
@[phylospec "phylospec.distributions.tree.FossilizedBirthDeath"
  "diversificationRate,turnover,serialSamplingRate,samplingProbability" "taxa",
  cites stadler2010 heath2014 gavryushkina2014 gavryushkina2013]
noncomputable def fbdGivenAgesTaxaDivTurnover (d : ι → NonNegativeReal)
    (h0 : ∃ i, (d i : ℝ) = 0) : PSDistribution FBDAgesTaxaDivArgs (SATree ι) :=
  (fbdGivenAgesTaxa d h0).comap ofDivTurnoverFBDAgesTaxa measurable_ofDivTurnoverFBDAgesTaxa

/-- **The two overloads agree**: `FossilizedBirthDeath(r, ε, …, taxa)` is
`FossilizedBirthDeath(λ, μ, …, taxa)` at `λ = r / (1 - ε)` and `μ = ε λ`. -/
@[phylospec_law fbdGivenAgesTaxaDivTurnover
  r"The law of `fbdGivenAgesTaxa` at the speciation rate $\lambda = r/(1 - \varepsilon)$ and the
    extinction rate $\mu = \varepsilon r/(1 - \varepsilon)$, those with the diversification rate
    $r = \lambda - \mu > 0$ and the turnover $\varepsilon = \mu/\lambda \in (0, 1)$ (`ofDivTurnoverFBDAgesTaxa`): conditioned on the taxa and their ages, the origin
    integrated out under the improper uniform prior. $t$ is a sampled-ancestor tree on the $n \ge 1$ taxa (`SATree`): the set $A$ of the taxa that
    are sampled ancestors and a time-tree on all the taxa. The law is conditioned on the taxa and
    their ages: $d_i$ is the age of the taxon $i$, data carried by `taxa`, $0$ for an extant taxon
    and positive for a fossil; at least one taxon is extant. The formula is the density for a set $A$ and
    a ranked tree $\tau$ carrying it, at the heights $y$ of the $n - 1$ vertices in order of rank.
    $a_i = 1$ if the taxon $i$ is a sampled ancestor and $0$ if it is a tip (`saAncestor`); $b_j =
    1$ if the vertex of rank $j$ is a sampled ancestor and $0$ if it is a branching
    (`saAncestorNode`). A sampled ancestor is a vertex of degree two, written as the parent of its
    own tip, at the height $\alpha_j$, the age of its taxon (`ancestorAge`). $w$ is the factor of a
    tip (`saTip`), $4\rho$ at the present and $\psi\,p_0(s)/g(s)$ for a fossil; a sampled ancestor
    has the factor $\psi/2$ and a branching $\lambda\,g(y_j)$; $\bar g(M) = \int_M^\infty g$ is the factor of
    the origin, $M$ the height of the root vertex. Random: $A$, the ranked tree and the heights, the
    root included; given: $r$, $\varepsilon$, $\psi > 0$, $\rho \in (0, 1]$ and the ages $d$. Removal
    probability $0$."
  r"`saRef d`, as for `fbdGivenAgesTaxa`: for each set $A$ of sampled ancestors and each ranked tree
    carrying it, Lebesgue measure on the height of a branching and the point mass at the age of its
    taxon on the height of a sampled ancestor (`saHeightMeasure`), on the heights that fit the ranked
    tree, carried to tree space and summed. It depends on no parameter."
  r"$Z = Z_\infty(d)$ (`fbdAgesNorm`) at $\lambda = r/(1 - \varepsilon)$, $\mu = \varepsilon\lambda$:
    $\Psi_k(\lambda\,\bar g(0))/(\lambda\,2^{n-1})$ with the fossil ages distinct
    (`fbdAgesNorm_eq_agesPsi`), $\Psi$ the polynomial of the ages, computed by its recursion in
    $O(k(k + m))$ operations, stably when expanded about $\lambda\,\bar g(0)$ (see
    `fbdGivenAgesTaxa`). It is finite and positive (`fbdAgesNorm_ne_top`, `fbdAgesNorm_pos`)."]
theorem fbdGivenAgesTaxaDivTurnover_law (d : ι → NonNegativeReal) (h0 : ∃ i, (d i : ℝ) = 0)
    (p : FBDAgesTaxaDivArgs) :
    (fbdGivenAgesTaxaDivTurnover d h0).law p
      = (fbdGivenAgesTaxa d h0).law (ofDivTurnoverFBDAgesTaxa p) := rfl

end BirthDeath

/-! ### The phylogenetic CTMC -/

section CTMC

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- PhyloSpec's `QMatrix`: a rate matrix with its stationary frequencies, which are the root
frequencies of `PhyloCTMC`. -/
abbrev QMatrix (S : Type*) [Fintype S] [DecidableEq S] : Type _ :=
  {p : (S → S → ℝ) × (S → ℝ) // IsRateMatrix ((p.1 : Matrix S S ℝ)) ∧ (∀ a, 0 ≤ p.2 a) ∧
    ∑ a, p.2 a = 1 ∧ p.2 ᵥ* (p.1 : Matrix S S ℝ) = 0}

/-- PhyloSpec's `Tree<numTaxa = n>`: a time-tree with all the taxa as tips. -/
abbrev FullTree (ι : Type*) [Fintype ι] [DecidableEq ι] : Type _ :=
  {t : TimeTree ι // t.tips = Finset.univ}

/-- The density of `PhyloCTMC`: Felsenstein's likelihood of the alignment. -/
noncomputable def ctmcDens (m : ℕ) (a : FullTree ι × QMatrix S) (x : Fin m → ι → S) : ℝ≥0∞ :=
  seqLik ((a.2.1.1 : Matrix S S ℝ)) a.2.1.2 x a.1.1

theorem measurable_ctmcDens (m : ℕ) :
    Measurable (Function.uncurry (ctmcDens (ι := ι) (S := S) m)) := by
  refine measurable_from_prod_countable_left fun x => ?_
  have hp : Measurable fun a : FullTree ι × QMatrix S => (a.2 : (S → S → ℝ) × (S → ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have hQ : ∀ i j, Measurable fun a : FullTree ι × QMatrix S => (a.2.1.1 : Matrix S S ℝ) i j :=
    fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_fst.comp hp))
  have hπ : ∀ b, Measurable fun a : FullTree ι × QMatrix S => a.2.1.2 b :=
    fun b => (measurable_pi_apply b).comp (measurable_snd.comp hp)
  have h1 : Measurable fun a : FullTree ι × QMatrix S => (a.1 : TimeTree ι) :=
    measurable_subtype_coe.comp measurable_fst
  have h3 := (measurable_seqLik_param hQ hπ x).comp (Measurable.prodMk measurable_id h1)
  simp only [Function.comp_def] at h3
  unfold ctmcDens
  exact h3

/-- **PhyloSpec's `PhyloCTMC(tree, qMatrix)`** on alignments of `m` sites: the counting measure
with the density `seqLik Q π x t`, Felsenstein's likelihood of the alignment. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC" "tree,qMatrix" "numSites",
  cites felsenstein1973a felsenstein1981]
noncomputable def phyloCTMC (m : ℕ) :
    PSDistribution (FullTree ι × QMatrix S) (Fin m → ι → S) where
  ref := Measure.count
  dens := ctmcDens m
  measurable_dens := measurable_ctmcDens m
  dens_ne_top _ _ := ENNReal.ofReal_ne_top
  isProb a := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype]
    exact sum_seqLik a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.1.2

/-- **Under `PhyloCTMC(tree = t, qMatrix = Q)` the alignment `x` has probability
`seqLik Q π x t`.** -/
@[phylospec_law phyloCTMC
  r"$x$ is an alignment of $m$ sites (`numSites`, data), $x_{k,i}$ the state of the taxon $i$ at the
    site $k$, the states in $S$. $o$ is the tree written as an oriented tree: $\mathrm{leaf}(i, a)$
    is the tip $i$ at the age $a$, and $\mathrm{node}(u, l, r)$ a node at the height $u$ above the
    subtrees $l$ and $r$; the likelihood does not depend on the orientation (`TimeTree.likelihood`).
    $L_k(o, z)$ is the partial likelihood at the site $k$ of the tips of $o$ given the state $z$ at
    its root (`siteLik`, Felsenstein's pruning), and $P(t) = e^{tQ}$ is the transition matrix of the
    rate matrix $Q$ over a time $t$ (`transition`). $\pi$ is the stationary distribution carried by
    the Q-matrix ($\pi Q = 0$), the frequencies at the root. Summed out, the likelihood at a site is
    the sum, over the states of the interior nodes, of the root frequency times the transition
    probabilities along the branches (`likelihood_eq_sum`). Random: the alignment; given: the tree,
    with all the taxa as tips, and $Q$. The sites are independent given the tree and $Q$."
  r"Counting measure on the alignments $S^{m \times n}$: the density is the probability of each
    alignment."
  r"None: the likelihoods of all the alignments sum to $1$ (`sum_seqLik`)."]
theorem phyloCTMC_law_singleton (m : ℕ) (a : FullTree ι × QMatrix S) (x : Fin m → ι → S) :
    (phyloCTMC m).law a {x} = seqLik ((a.2.1.1 : Matrix S S ℝ)) a.2.1.2 x a.1.1 := by
  rw [PSDistribution.law, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  simp only [phyloCTMC, Measure.count_singleton, mul_one, ctmcDens]

end CTMC

end PhyloLean.Spec
