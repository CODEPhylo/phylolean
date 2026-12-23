# Code that runs: the heat-bath move

`Exec/HeatBath.lean` is the heat-bath move written as an ordinary program, generic in the type of
numbers. The executable `heatbath` (`Main.lean`) runs it over `Float`; `Exec/Correct.lean` proves
it correct over `ℝ`.

    lake exe heatbath "((A:1,B:0.5):1,(C:0.3,(D:1.5,E:0.2):0.4):0.5);" 1.0 42 6
    lake exe heatbath --self-test 200000 1

The arguments are a rooted binary Newick tree with branch lengths (tips may have different dates;
the most recent tip is at height 0), `θ`, a seed and the number of replicates. Each replicate
starts from the tree given, picks one of the `2n - 2` vertices below the root uniformly, draws an
`Exp(1)` clock for each lineage of the rest, applies the move and prints the new tree. The
self-test runs a chain on two four-tip trees, checks every output, and prints the mean root height
and the frequency of each topology.

| Part | Verified |
|---|---|
| The move over the real numbers: the output is a well-formed tree on the same tips, the subtree moved and the rest keep their heights (`heatBathMove_spec`) | yes |
| The move over the real numbers equals `reattach` of `Coalescent/Genealogy`, when no two candidate lineages ring at the same time (`toGen_heatBathMove`) | yes |
| Floating point rounding (the program is run over `Float`, the proof is over `ℝ`) | no |
| The random numbers (`StdGen`, clocks as `-log U`) and the uniform choice of subtree | no |
| The Newick reader and printer, the self-test statistics | no |

