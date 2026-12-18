import PhyloLean.Spec.Distribution
import PhyloLean.Spec.Attr
import PhyloLean.Coalescent.ParamKernel
import PhyloLean.BirthDeath.ParamKernel
import PhyloLean.BirthDeath.YuleTaxa
import PhyloLean.BirthDeath.SamplingRootAge
import PhyloLean.BirthDeath.SampledAncestorsRootAge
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
| `BirthDeath(birthRate, deathRate, samplingProbability, taxa)`, origin-conditioned | `birthDeathOrigin` | `bdPrior b d ρ T` (`birthDeathOrigin_law`) |
| `BirthDeath(diversificationRate, turnover, ...)` | `birthDeathDivTurnover` | `birthDeathOrigin` at `b = r / (1 - ε)`, `d = ε b` (`birthDeathDivTurnover_eq`) |
| `BirthDeath(birthRate, deathRate, samplingProbability, taxa, rootAge)` | `birthDeathRootAge` | `bdRootPrior b d ρ R` (`birthDeathRootAge_apply`) |
| `BirthDeath(diversificationRate, turnover, samplingProbability, rootAge, taxa)` | `birthDeathRootAgeDivTurnover` | `birthDeathRootAge` at `ofDivTurnover` |
| `Yule(birthRate, rootAge, taxa)` | `yuleRootAge` | `yuleRootPrior b R` (`yuleRootAge_apply`) |
| `Yule(birthRate, taxa)` | `yule hn` | `yuleTaxaPrior b` (`yule_law`), density `n! / R · e^{-b R} · ∏_j b e^{-b x_j}` |
| none: birth-death-sampling with removal, conditioned on the root age | `bdsRemovalRootAge a` (untagged) | `bdsRootPrior λ μ ψ ρ a R` (`bdsRemovalRootAge_apply`) |
| none yet (law (C) of CODEPhylo/phylospec#207) | `fbdGivenAges a` (untagged) | `saRootPrior λ μ ψ ρ 0 a R` on sampled-ancestor trees (`fbdGivenAges_apply`) |
| none yet, diversification/turnover form | `fbdGivenAgesDivTurnover a` (untagged) | `fbdGivenAges` at `λ = r / (1 - ε)`, `μ = ε λ` |

**Origin and root age.** `birthDeathOrigin` is conditioned on the time of origin `T`, the start of
the process above the root, as `bdPrior` is. PhyloSpec's `rootAge` is the age of the root node:
`birthDeathRootAge` and `yuleRootAge`, with the root at `R` almost surely (`ae_bdRootPrior`). With
the root height fixed these laws have no density on a reference measure that does not depend on
`R`, so they are Markov kernels rather than `PSDistribution`s. `Yule(birthRate, taxa)`, conditioned
on the number of taxa only, has a density and is a `PSDistribution` (`yule`), for two or more taxa.

**Birth-death-sampling with removal.** `bdsRemovalRootAge` is Stadler's birth-death-sampling model
with removal (a sampled lineage is removed, so every sample is a tip), conditioned on the root age:
a kernel whose argument type carries the constraint that the root age is above every taxon
(CODEPhylo/phylospec#203). PhyloSpec has no component for it, so it is not tagged.

**Fossilized birth-death: three laws.** Sampling without removal (removal probability `r = 0`, so
a sample can be a sampled ancestor) gives three different laws, according to what is conditioned
on (CODEPhylo/phylospec#207, CODEPhylo/phylolean#15):

- **(A)** the tree with the number and ages of its samples random, conditioned on the root age and
  on a sample on each side of the root (BEAST's SA package);
- **(B)** the tree and the fossil ages, conditioned on the root age and the number of taxa
  (PhyloSpec's description of `FossilizedBirthDeath`);
- **(C)** the tree only, conditioned on the root age, the number of taxa and every taxon's
  sampling age (as in tip dating).

Only (C) is formalised: `fbdGivenAges` is `saRootPrior` at `r = 0` (`BirthDeath/SampledAncestorsRootAge`),
a kernel into sampled-ancestor trees `SATree ι`, not `TimeTree ι`. It is not tagged: PhyloSpec's
`FossilizedBirthDeath` is law (B), not yet formalised, and PhyloSpec has no component for (C). Its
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

**Not yet bound.** The Q-matrix generators (`jc69`, `k80`, `f81`, `hky`, `gtr`, `mk`) wait for
PhyloSpec's normalisation convention (CODEPhylo/phylospec#190); `StrictClock` and the site and
branch rates of `PhyloCTMC` are not formalised yet.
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
@[phylospec "phylospec.distributions.tree.Coalescent" "populationSize" "taxa"]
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
  r"p(t \mid \theta) = \prod_{j=1}^{n-1} \frac{1}{\theta}\; \exp\Bigl(-\sum_{i=1}^{m} \binom{k_i}{2}
    \frac{\tau_i - \tau_{i-1}}{\theta}\Bigr)"
  r"$t$ is a time-tree on the $n$ taxa, sampled at the ages $s_i \ge 0$ (data, `taxa`): a labelled
    ranked tree and the coalescence heights $x_1 < \dots < x_{n-1}$ in order of rank, each above the
    sampling ages of the tips below it. $\tau_0 = 0 < \tau_1 < \cdots < \tau_m$ are $0$, the sampling ages and the coalescence heights, without repeats, in increasing order: at most $2n$ points ($0$, $n$ sampling ages, $n - 1$ coalescences), so $m \le 2n - 1$, and $m = n - 1$ with every tip at the present. The product has one factor per coalescence; a sampling age only ends an interval of the sum, and $k_i$ is the number of lineages (sampled, not yet
    merged) in $(\tau_{i-1}, \tau_i)$: every pair of them coalesces at rate $1/\theta$. With every
    tip at the present, $\tau_i = x_i$ and $k_i = n - i + 1$. Random: the ranked tree and the
    heights; given: $\theta$ and the sampling ages (`treeDens`, `rankDens`)."
  r"`refMeasure s`: the sum over the labelled ranked trees of Lebesgue measure $dx_1 \cdots
    dx_{n-1}$ on the heights in order of rank that are valid for the sampling ages, carried to tree
    space."
  r"None: the density is that of the coalescent `treePrior (constRate θ) s 0`, a probability
    measure (`treePrior_eq_withDensity`)."]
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

/-- **PhyloSpec's `BirthDeath(diversificationRate, turnover, ...)`**, origin-conditioned: the
reparameterisation of `birthDeathOrigin`. -/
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
  "birthRate,deathRate,samplingProbability,rootAge" "taxa"]
noncomputable def birthDeathRootAge : Kernel BDArgs (TimeTree ι) :=
  bdRootKernel (measurable_subtype_coe.comp measurable_fst)
    (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
    (measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    (measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

@[phylospec_law birthDeathRootAge
  r"p(x_1, \dots, x_{n-2} \mid b, d, \rho, R) = \frac{(n-2)!}{|\mathcal R_n|} \prod_{j=1}^{n-2}
    \frac{F'(x_j)}{F(x_j)^2\,\bigl(1 - 1/F(R)\bigr)}, \qquad 0 < x_1 < \dots < x_{n-2} < R"
  r"$t$ is a time-tree on the $n \ge 2$ taxa, all at the present: a labelled ranked tree and the
    heights $0 < x_1 < \dots < x_{n-1}$ of its interior nodes in order of rank, $x_{n-1}$ the root.
    Random: the ranked tree, uniform (`bdRootPrior_ranked`), and the heights below the root, the
    order statistics of $n - 2$ independent node depths with the density $g(y) = F'(y) /
    \bigl(F(y)^2\,(1 - 1/F(R))\bigr)$ on $(0, R)$ (`bdDepth`); the root is at $x_{n-1} = R$ almost
    surely (`ae_bdRootPrior`). Given: $b > 0$, $d \ge 0$, $\rho \in (0, 1]$, $R$ and $n$. $F(t) = 1
    + \rho b \int_0^t e^{(b-d)s}\,ds$, which is $1 + \rho b\,(e^{(b-d)t} - 1)/(b - d)$ for $b \ne d$
    (`bdF_eq`) and $1 + \rho b\,t$ for $b = d$, and $F'(t) = \rho b\,e^{(b-d)t}$: $1/F(t)$ is the
    probability that a node depth of the coalescent point process exceeds $t$. $|\mathcal R_n| =
    n!\,(n-1)!/2^{n-1}$ is the number of labelled ranked trees on $n$ taxa."
  r"Depends on $R$: the sum over the labelled ranked trees of Lebesgue measure $dx_1 \cdots
    dx_{n-2}$ on the heights below the root, with the root put at $R$, carried to tree space
    (`rootIidPrior`). With the root height fixed the law has no density on a reference measure that
    does not depend on $R$, such as `refMeasure 0`: the binding is a Markov kernel in its arguments,
    not a `PSDistribution`."
  r"None: $\int_0^R g(y)\,dy = 1$ (`lintegral_bdDepth`), so the law is a probability measure
    (`isProbabilityMeasure_bdRootPrior`). The constant $(n-2)!/|\mathcal R_n|$ is the uniform ranked
    tree, $1/|\mathcal R_n|$, times the $(n-2)!$ orderings of the depths."]
theorem birthDeathRootAge_apply (a : BDArgs) :
    birthDeathRootAge (ι := ι) a = bdRootPrior a.1.1 a.2.1.1 a.2.2.1.1 a.2.2.2.1 := rfl

instance : IsMarkovKernel (birthDeathRootAge (ι := ι)) :=
  isMarkovKernel_bdRootKernel _ _ _ _ (fun a => mul_pos a.2.2.1.2.1 a.1.2) fun a => a.2.2.2.2

/-- PhyloSpec's `BirthDeath(diversificationRate, turnover, samplingProbability, rootAge, taxa)`. -/
@[phylospec "phylospec.distributions.tree.BirthDeath"
  "diversificationRate,turnover,samplingProbability,rootAge" "taxa"]
noncomputable def birthDeathRootAgeDivTurnover :
    Kernel (PositiveReal × Turnover × PosProbability × PositiveReal) (TimeTree ι) :=
  (birthDeathRootAge (ι := ι)).comap ofDivTurnover measurable_ofDivTurnover

@[phylospec_law birthDeathRootAgeDivTurnover
  r"p(\,\cdot \mid r, \varepsilon, \rho, R) = p_{\mathrm{BD}}\Bigl(\,\cdot \;\Big|\; b =
    \frac{r}{1 - \varepsilon},\; d = \frac{\varepsilon\, r}{1 - \varepsilon},\; \rho,\; R\Bigr)"
  r"$p_{\mathrm{BD}}$ is the law of `birthDeathRootAge`, at the birth and death rates with
    diversification rate $r = b - d > 0$ and turnover $\varepsilon = d/b \in [0, 1)$
    (`ofDivTurnover`, `ofDivTurnover_spec`). Written out, as for `birthDeathRootAge`, with $F(t) = 1
    + \frac{\rho}{1 - \varepsilon}\,(e^{rt} - 1)$ and $F'(t) = \frac{\rho\, r}{1 -
    \varepsilon}\,e^{rt}$: the density of the heights $0 < x_1 < \dots < x_{n-2} < R$ below the root
    is $\frac{(n-2)!}{|\mathcal R_n|} \prod_j F'(x_j) / \bigl(F(x_j)^2 (1 - 1/F(R))\bigr)$, the root
    at $R$, the ranked tree uniform. $|\mathcal R_n| = n!\,(n-1)!/2^{n-1}$ is the number of labelled
    ranked trees on $n$ taxa."
  r"Depends on $R$: the sum over the labelled ranked trees of Lebesgue measure $dx_1 \cdots
    dx_{n-2}$ on the heights below the root, with the root put at $R$, carried to tree space
    (`rootIidPrior`). With the root height fixed the law has no density on a reference measure that
    does not depend on $R$, such as `refMeasure 0`: the binding is a Markov kernel in its arguments,
    not a `PSDistribution`."
  r"None: $\int_0^R g(y)\,dy = 1$ (`lintegral_bdDepth`), so the law is a probability measure
    (`isProbabilityMeasure_bdRootPrior`). The constant $(n-2)!/|\mathcal R_n|$ is the uniform ranked
    tree, $1/|\mathcal R_n|$, times the $(n-2)!$ orderings of the depths."]
theorem birthDeathRootAgeDivTurnover_apply
    (a : PositiveReal × Turnover × PosProbability × PositiveReal) :
    birthDeathRootAgeDivTurnover (ι := ι) a = birthDeathRootAge (ofDivTurnover a) := rfl

instance : IsMarkovKernel (birthDeathRootAgeDivTurnover (ι := ι)) := by
  unfold birthDeathRootAgeDivTurnover; infer_instance

/-- **PhyloSpec's `Yule(birthRate, rootAge, taxa)`**: the Yule prior conditioned on the age `R` of
the root, as a Markov kernel in `(b, R)`. -/
@[phylospec "phylospec.distributions.tree.Yule" "birthRate,rootAge" "taxa"]
noncomputable def yuleRootAge : Kernel (PositiveReal × PositiveReal) (TimeTree ι) :=
  bdRootKernel (b := fun a : PositiveReal × PositiveReal => a.1.1) (d := fun _ => 0)
    (ρ := fun _ => 1) (R := fun a => a.2.1) (measurable_subtype_coe.comp measurable_fst)
    measurable_const measurable_const (measurable_subtype_coe.comp measurable_snd)

@[phylospec_law yuleRootAge
  r"p(x_1, \dots, x_{n-2} \mid b, R) = \frac{(n-2)!}{|\mathcal R_n|} \prod_{j=1}^{n-2} \frac{b\,
    e^{-b x_j}}{1 - e^{-bR}}, \qquad 0 < x_1 < \dots < x_{n-2} < R"
  r"The birth-death law of `birthDeathRootAge` at $d = 0$, $\rho = 1$ (`yuleRootPrior b R =
    bdRootPrior b 0 1 R`), where $F(t) = e^{bt}$ and the node depth density is $b e^{-by} / (1 -
    e^{-bR})$ on $(0, R)$ (`yuleDepth_eq`). $t$ is a time-tree on the $n \ge 2$ taxa, all at the
    present: a labelled ranked tree and the heights $0 < x_1 < \dots < x_{n-1}$ of its interior
    nodes in order of rank, $x_{n-1}$ the root. Random: the ranked tree, uniform, and the heights
    below the root; the root is at $x_{n-1} = R$ almost surely. Given: $b$, $R$ and $n$. $|\mathcal
    R_n| = n!\,(n-1)!/2^{n-1}$ is the number of labelled ranked trees on $n$ taxa."
  r"Depends on $R$: the sum over the labelled ranked trees of Lebesgue measure $dx_1 \cdots
    dx_{n-2}$ on the heights below the root, with the root put at $R$, carried to tree space
    (`rootIidPrior`). With the root height fixed the law has no density on a reference measure that
    does not depend on $R$, such as `refMeasure 0`: the binding is a Markov kernel in its arguments,
    not a `PSDistribution`."
  r"None: $\int_0^R g(y)\,dy = 1$ (`lintegral_bdDepth`), so the law is a probability measure
    (`isProbabilityMeasure_bdRootPrior`). The constant $(n-2)!/|\mathcal R_n|$ is the uniform ranked
    tree, $1/|\mathcal R_n|$, times the $(n-2)!$ orderings of the depths."]
theorem yuleRootAge_apply (a : PositiveReal × PositiveReal) :
    yuleRootAge (ι := ι) a = yuleRootPrior a.1.1 a.2.1 := rfl

instance : IsMarkovKernel (yuleRootAge (ι := ι)) :=
  isMarkovKernel_bdRootKernel _ _ _ _ (fun a => by simpa using a.1.2) fun a => a.2.2

theorem measurable_yuleDens :
    Measurable (Function.uncurry fun b : PositiveReal => yuleTaxaDens (ι := ι) b.1) := by
  have hp : Measurable fun z : PositiveReal × TimeTree ι => ((z.1 : ℝ), z.2) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have h := (measurable_yuleTaxaDens (ι := ι)).comp hp
  exact h

/-- **PhyloSpec's `Yule(birthRate, taxa)`**, conditioned on the number of taxa only, with two or more
taxa: the density `yuleTaxaDens b` on `refMeasure 0`. -/
@[phylospec "phylospec.distributions.tree.Yule" "birthRate" "taxa"]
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
  r"p(t \mid b) = \frac{2^{n-1}}{(n-1)!}\; e^{-b x_{n-1}} \prod_{j=1}^{n-1} b\, e^{-b x_j}"
  r"$t$ is a time-tree on the $n \ge 2$ taxa, all at the present: a labelled ranked tree and the
    heights $0 < x_1 < \dots < x_{n-1}$ of its interior nodes in order of rank, $x_{n-1}$ the root.
    Random: the ranked tree and all the heights, the root included; given: $b$ and $n$. The constant
    is $n!/|\mathcal R_n|$ (`yuleTaxaG`, `fact_div_card_rankedTrees`), where $|\mathcal R_n| =
    n!\,(n-1)!/2^{n-1}$ is the number of labelled ranked trees on $n$ taxa. The law is the root
    height with its marginal density followed by the Yule prior conditioned on that root age
    (`yuleTaxaPrior`)."
  r"`refMeasure 0`: the sum over the labelled ranked trees of Lebesgue measure $dx_1 \cdots
    dx_{n-1}$ on the heights in order of rank, carried to tree space."
  r"None: the density integrates to $1$ (`yuleTaxaPrior_eq_withDensity`,
    `isProbabilityMeasure_yuleTaxaPrior`)."]
theorem yule_law (hn : 2 ≤ Fintype.card ι) (b : PositiveReal) :
    (yule (ι := ι) hn).law b = yuleTaxaPrior b.1 :=
  (yuleTaxaPrior_eq_withDensity hn b.2).symm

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
trees without sampled ancestors (a fossil tip has the factor `ψ p₀(s)` rather than `ψ`); it is
law (B) of CODEPhylo/phylospec#207, not yet formalised; `fbdGivenAges` is law (C). -/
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


/-! ### Fossilized birth-death given the sampling ages: law (C), sampled ancestors -/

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

/-- **The fossilized birth-death prior given the sampling ages** (law (C) of
CODEPhylo/phylospec#207), for taxa of ages `a`: sampling without removal (removal probability
`r = 0`, so sampled ancestors), conditioned on the root age, the number of taxa and every taxon's
sampling age, on sampled-ancestor trees (`SATree ι`), as a kernel in the rates, the sampling
probability and the root age. Not tagged: PhyloSpec's `FossilizedBirthDeath` is law (B), which
conditions on the number of taxa but not on their ages. -/
noncomputable def fbdGivenAges (a : ι → NonNegativeReal) :
    Kernel (FBDArgs a) (SATree ι) :=
  saRootKernel (remF := fun _ => 0) measurable_fbdArgs_coord.1 measurable_fbdArgs_coord.2.1
    measurable_fbdArgs_coord.2.2.1 measurable_fbdArgs_coord.2.2.2.1 measurable_const
    measurable_fbdArgs_coord.2.2.2.2 fun i => (a i : ℝ)

theorem fbdGivenAges_apply (a : ι → NonNegativeReal) (p : FBDArgs a) :
    fbdGivenAges a p = saRootPrior p.1.1.1 p.1.2.1.1 p.1.2.2.1.1 p.1.2.2.2.1.1 0
      (fun i => (a i : ℝ)) p.1.2.2.2.2.1 := rfl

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

/-- The arguments of the diversification/turnover overload of `FossilizedBirthDeath`. -/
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

/-- `fbdGivenAges` in the diversification/turnover parameterisation: `λ = r / (1 - ε)`,
`μ = ε λ`. Not tagged, as `fbdGivenAges`. -/
noncomputable def fbdGivenAgesDivTurnover (a : ι → NonNegativeReal) :
    Kernel (FBDDivArgs a) (SATree ι) :=
  (fbdGivenAges a).comap ofDivTurnoverFBD measurable_ofDivTurnoverFBD

theorem fbdGivenAgesDivTurnover_apply (a : ι → NonNegativeReal) (p : FBDDivArgs a) :
    fbdGivenAgesDivTurnover a p = fbdGivenAges a (ofDivTurnoverFBD p) := rfl

theorem isMarkovKernel_fbdGivenAgesDivTurnover (hn : 2 ≤ Fintype.card ι)
    (a : ι → NonNegativeReal) : IsMarkovKernel (fbdGivenAgesDivTurnover a) := by
  have := isMarkovKernel_fbdGivenAges hn a
  unfold fbdGivenAgesDivTurnover; infer_instance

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
@[phylospec "phylospec.distributions.sequence.PhyloCTMC" "tree,qMatrix" "numSites"]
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
  r"P(X = x \mid t, Q) = \prod_{k=1}^{m} \sum_{z} \pi_{z_{\mathrm{root}}} \prod_{u \to v}
    \bigl[e^{(h_u - h_v)\, Q}\bigr]_{z_u z_v}"
  r"$x$ is an alignment of $m$ sites (`numSites`, data), $x_{k,i}$ the state of taxon $i$ at site
    $k$. For each site the sum is over the states $z$ of the interior nodes of $t$, with $z_i =
    x_{k,i}$ at the tips, and the product over the branches $u \to v$, of length $h_u - h_v$:
    Felsenstein's likelihood (`seqLik`, computed by pruning). $\pi$ is the stationary distribution
    carried by the Q-matrix ($\pi Q = 0$), the frequencies at the root. Random: the alignment;
    given: the tree $t$, with all the taxa as tips, and $Q$. The sites are independent given $t$ and
    $Q$."
  r"Counting measure on the alignments $S^{m \times n}$: the density is the probability of each
    alignment."
  r"None: the likelihoods of all the alignments sum to $1$ (`sum_seqLik`)."]
theorem phyloCTMC_law_singleton (m : ℕ) (a : FullTree ι × QMatrix S) (x : Fin m → ι → S) :
    (phyloCTMC m).law a {x} = seqLik ((a.2.1.1 : Matrix S S ℝ)) a.2.1.2 x a.1.1 := by
  rw [PSDistribution.law, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  simp only [phyloCTMC, Measure.count_singleton, mul_one, ctmcDens]

end CTMC

end PhyloLean.Spec
