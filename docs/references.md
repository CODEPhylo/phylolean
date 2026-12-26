# References

The literature is recorded beside the mathematics. A declaration that states a classical result,
or that gives a model its meaning, carries its sources:

    @[cites kingman1982a tavare1984
      "the density of the coalescent, `∏ (1/θ) exp(-C(k, 2) Δt / θ)`"
      "the note: where in the source it is, or how the statement here differs"
      with stepDens_eq_lineages]
    theorem treePrior_eq_withDensity …

The keys are those of [`references.bib`](../references.bib), the one bibliography of the repository,
each entry with its DOI where it has one (checked against Crossref's record). The attribute is
defined in `PhyloLean/Cites.lean`; the declarations after `with` state the same result and are
resolved by Lean, so a renamed declaration cannot leave a stale reference.

Everything else is generated. `lake exe phylospec-map` writes the citations and the bibliography
into `phylolean-map.json` (`citations`, `references`, and `sources` on each binding: those of the
definition, of its law theorem and of its display theorems). From that the site has its
[references page](https://codephylo.github.io/phylolean/references.html) (the results with their
sources, by area, and the bibliography), the literature of each model in the navigator and on the
page of tree priors by engine, and `sources` on every case of the reference densities.

`phylospec-map` fails if a declaration cites a key that is not in `references.bib`, if an entry of
`references.bib` is cited by no declaration, or if a binding of a phylogenetic model (a tree
prior, a likelihood, a clock, a model of continuous traits) has no source. The distributions of
elementary probability need none. To cite the library itself, see [`CITATION.cff`](../CITATION.cff).

