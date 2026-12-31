# phylolean

A Lean 4 library, on Mathlib, of machine-checked mathematics for statistical phylogenetics. It
gives each model component of [PhyloSpec](https://phylospec.com) a meaning as a probability law,
proves what that law is, and supplies reference log-densities to test inference engines against.

**Start at the site: <https://codephylo.github.io/phylolean/>.** It is rebuilt by CI from the
library on every push to `main`.

| Page | What it has |
|---|---|
| [Introduction](https://codephylo.github.io/phylolean/) | why formalise phylogenetic models, and what is in the library |
| [Tree spaces](https://codephylo.github.io/phylolean/tree-spaces.html) | the spaces of trees a prior can be stated on, their reference measures, and the constants between them |
| [Definitions](https://codephylo.github.io/phylolean/definitions.html) | the definitions everything rests on: those that carry the meaning, what to compare each with, what holds it in place, and the known weaknesses; with pages for the [tree priors](https://codephylo.github.io/phylolean/definitions-tree-priors.html), the [coalescent](https://codephylo.github.io/phylolean/definitions-coalescent.html), the [birth-death processes](https://codephylo.github.io/phylolean/definitions-birth-death.html) and the [substitution models and other distributions](https://codephylo.github.io/phylolean/definitions-substitution.html) |
| [Navigator](https://codephylo.github.io/phylolean/navigator.html) | every PhyloSpec distribution: the Lean definition that formalises it, its density (generated from the statement of a proved theorem), worked examples, and how its argument domains compare |
| [Engines](https://codephylo.github.io/phylolean/engines.html) | BEAST 3, BEAST X and RevBayes against the reference values, with a page for the tree priors (where each agrees, differs by a constant, or differs), a page for each engine (every family of cases, for each configuration of the engine), one for the likelihood, and one for the trees their moves sample |
| [References](https://codephylo.github.io/phylolean/references.html) | each classical result proved, with its declaration and its source in the literature |

## Build

Lean 4.36.0, Mathlib v4.36.0.

    lake exe cache get    # prebuilt Mathlib
    lake build

## What is proved, and what is not

No `sorry`, and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`: CI checks this
for every declaration of the library, private and compiler-generated ones included
(`scripts/CheckAxioms.lean`). That is about the proofs. Whether
the definitions are those of the literature is for a person to judge:
[docs/definitions.md](docs/definitions.md) lists the ones to read.

The theorems are about the real numbers. Not verified:

- floating point: the executables run the proved programs over `Float`
  ([reference densities](docs/reference-densities.md));
- the Newick reader, the parsing of sequences and the random numbers;
- the checks in `scripts/`, which test what is displayed and computed; the theorems are the
  guarantee.

PhyloSpec's `FossilizedBirthDeath` is bound to the law conditioned on the taxa and their ages, with
the root age or with the origin integrated out; its reference programs are proved. The law
conditioned on the numbers of extant and fossil taxa, the fossil ages random, is in the library too
(`BirthDeath/Forward/FBDGivenTaxa`), its reference program proved with the origin integrated out and
no removal (`Exec/FBDTaxaCount`); PhyloSpec has no signature for it.

No released engine computes that law. BEAST 3's `SABirthDeathModel` and RevBayes' `dnFBDP`
compute the density of the tree and its sampling ages jointly, given a sample, and BEAST X's
`EpisodicBirthDeathSamplingModel` gives no density of a sampled ancestor; with the taxa and their ages given, as in an analysis, its
mass over the trees sampled is below one and depends on the rates, so it is not a prior on
the tree, where each engine has Yule, coalescent and birth-death priors that are laws on their taxa.
It is that prior times a law of the taxa, their number and ages, given a sample: the two are proved
to compose to the law of the process (`BirthDeath/Forward/FBDTaxaOrigin`, `FBDTaxaRoot`), and
the released `SABirthDeathModel` is the product times `n!`, the number of labellings, on every case. BEAST 3
computes the prior with `conditionOnFossilAges`, the law of the taxa with `SABirthDeathTaxaModel` and
the product itself in
[sampled-ancestors#38](https://github.com/CompEvol/sampled-ancestors/pull/38), each at the reference in
the build that runs the pull request ([docs/engines.md](docs/engines.md)).

## The library

| Directory | Content |
|---|---|
| `Probability` | exponential clocks; a family of densities as a kernel in its parameters |
| `TimeTree`, `TreeTopology` | time-trees, ranked trees and rooted topologies; counting formulas; NNI, SPR and RNNI moves, connectivity and diameter bounds |
| `Coalescent` | the coalescent with dated tips as a probability measure on time-trees, and its density; Kingman's theorem; population functions as time changes, and the law conditioned on full coalescence; the skyline |
| `PointProcess` | coalescent point processes |
| `MultiSpecies` | the multispecies coalescent |
| `BirthDeath` | Yule and birth-death priors; the birth-death-sampling forward process with any removal probability; the sampled-ancestor and fossilized birth-death densities derived from it, with their normalisers |
| `Substitution` | rate matrices, Felsenstein's likelihood, site and branch rates, the posterior |
| `Spec` | the PhyloSpec bindings: each distribution as a reference measure and a density, with its law and its density in textbook form |
| `Exec` | programs that run: the reference log-densities, proved correct over the real numbers |

[docs/modules.md](docs/modules.md) describes every module and names its main theorems.

## Reference densities

`lake exe phylospec-ref` prints reference log-densities as JSON, each case with the binding it
belongs to and the theorem that makes it the log of the binding's density. For one tree:

    lake exe phylospec-ref yule 0.5 "((A:1.0,B:1.0):0.5,C:1.5);"
    lake exe phylospec-ref coalescent 0.7 "((A:1.0,B:0.5):0.5,C:1.0);"

Each prints the reference log-density, the one on labelled unoriented trees, the space a sampler
samples, and the log-density on oriented trees, smaller by `(n - 1) log 2`.

## More

| | |
|---|---|
| [docs/definitions.md](docs/definitions.md) | the definitions that carry the meaning, and the known weaknesses; the [tree priors](docs/definitions-tree-priors.md), the [coalescent](docs/definitions-coalescent.md), the [birth-death processes](docs/definitions-birth-death.md) and the [substitution models](docs/definitions-substitution.md) on pages of their own |
| [docs/modules.md](docs/modules.md) | every module and what it proves |
| [docs/phylospec-mapping.md](docs/phylospec-mapping.md) | how the bindings are tagged, exported and checked against PhyloSpec's component library |
| [docs/reference-densities.md](docs/reference-densities.md) | the reference suite: its cases, commands, and what is proved of each |
| [docs/engines.md](docs/engines.md) | running the BEAST 3, BEAST X and RevBayes checks, and their results in full |
| [docs/references.md](docs/references.md) | the `@[cites]` attribute and `references.bib` |
| [docs/conventions.md](docs/conventions.md) | the conventions below, at more length |

## Conventions

Heights run into the past. The tips are a finite type `ι`; `s : ι → ℝ` are the sampling times and
`t₀` a floor below which nothing happens.

The population size enters through a time change `Λ : ℝ ≃o ℝ`, the cumulative coalescent intensity
`∫ du / N(u)`: a pair of lineages both present from height `a` merges at `Λ⁻¹(Λ a + E)`, `E` a
mean-one exponential clock. A constant size `θ` is `constRate θ`.

`TimeTree` and `RankedTree` are unoriented: the two children of a node are not ordered.
`OrientedTimeTree` and `OrientedRankedTree` have a left and a right child. A tree prior is stated
on labelled unoriented trees, where each law is derived and has mass one. Carried to labelled
oriented trees with the orientation uniform (`OrientedSATree`, a sampled ancestor being a
zero-length leaf), its density is the unoriented density over `2 ^ (n - 1)`: the form to compare
with a model that tells the two children of a node apart.

## Contributing, citing, licence

Open work is tracked in the [issues](https://github.com/CODEPhylo/phylolean/issues). To cite the
library, see [`CITATION.cff`](CITATION.cff). Apache 2.0, as Mathlib: see [`LICENSE`](LICENSE).
