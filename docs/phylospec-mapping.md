# The PhyloSpec mapping

Each binding in `Spec/Bindings.lean` and `Spec/PopulationFunctions.lean` is tagged with the
PhyloSpec overload it gives a meaning to. An argument whose value is a nested generator is tagged
with the generator and its own arguments, as in
`Coalescent(populationSize = exponentialPopulationFunction(populationSize, growthRate), taxa)`.
`lake exe phylospec-map` (`PhyloSpecMap.lean`) loads the built library and writes
`phylolean-map.json`: for each tagged definition the component, the argument names, the Lean
type of each argument (for a nested generator, the generator with its arguments and their types),
any constraint across the arguments, as a string and as data (`constraintData`: comparisons,
`∧ ∨ ¬` and `StrictMono` over the arguments' PhyloSpec paths, or `unparsed`), and whether it is
proved, and its law (`@[phylospec_law]`: the theorem, its statement, the prose on its notation, and
`display`: the formula of each display theorem, `@[phylospec_display]`, **generated from the
theorem's statement** by the printer of `Spec/Latex.lean`, as LaTeX and as a Python expression);
and the overloads not formalised, with the reason. It fails if a tagged definition has no law
theorem, or if the theorem's statement mentions neither the definition nor a constant it unfolds to
by definition, or if it has no display theorem, or if a display theorem's statement has a head
symbol the printer has no notation for: the site shows no formula written by hand.
`scripts/check-phylospec-display.py` evaluates the generated formulas at the reference cases and,
for the coalescents, on random histories with dated tips against the per-coalescence form, and
`PhyloCTMC(tree, qMatrix, siteRates)` at random rates against `PhyloCTMC(tree, qMatrix)` one site
at a time with the rate matrix scaled by the site's rate, and the branch-rate bindings at random
rates against pruning by hand, and the continuous distributions by numerical integration of the
generated density (mass `1`, the known mean; `WeightedDirichlet` also against the Dirichlet density by hand) and the discrete ones by summing the generated
probabilities: a smoke
test of what is displayed, the theorems being the guarantee; `scripts/sample_count_check.py`
checks the generating function of the number of samples of the fossilized birth-death process
(`sampleCountPgf`) and its coefficients at the root against the density of the trees and against
simulation. `scripts/check-death-formula.py` checks the coefficients of the closed form of the coalescent's transition probabilities (`deathCoef`) against Tavaré's formula, in exact arithmetic. `scripts/check-phylospec-map.py` checks the map
against PhyloSpec's component library: every tagged definition matches an overload (names, required
arguments, each Lean type of the kind of the PhyloSpec type, `Fin n → T` against `Vector<T>`), nested
generators likewise, and every distribution overload, and every generator of a nested argument's
type, is mapped or listed as not formalised. It then compares the domains, PhyloSpec's types and
`constraints` against the Lean types, the vector lengths they fix and the Lean constraint, by
boundary testing on generated points (not a proof): a PhyloSpec-valid point outside the Lean domain
fails (NARROWER, a PhyloSpec model with no formal meaning); a Lean-valid point that PhyloSpec
excludes is a finding (WIDER), as are constraints neither side's grammar covers (UNCHECKED) and
PhyloSpec constraints naming an argument the mapped overload omits (ABSENT). A data argument that
is an index of the binding, an explicit parameter of the same name (`dataTypes` in the map: the
weights and the mean of `WeightedDirichlet`), is matched and compared like a random argument; of
two overloads that differ only in a type (`WeightedDirichlet` with real or integer weights), the
one whose types the Lean types equal by name is taken.

    lake build && lake exe phylospec-map
    python3 scripts/check-phylospec-map.py phylolean-map.json \
      ../phylospec/core/java/src/main/resources/phylospec-core-component-library.json


The build runs the check against PhyloSpec at the commit pinned in `.github/workflows/build.yml`
(`PHYLOSPEC_COMMIT`), as the engines are pinned, and fails on a failure; the site is made from that
report. A second step runs it against PhyloSpec's `main` and warns, without failing the build, when
the pin is behind: to move the pin, change the commit and bring the map and its `accepted` list up
to date.
