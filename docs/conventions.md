# Conventions

Heights run into the past. The tips are a finite type `ι`; `s : ι → ℝ` are the sampling
times and `t₀` a floor below which nothing happens.

The population size enters through a time change `Λ : ℝ ≃o ℝ`, an increasing bijection of the
line: `Λ t` is the cumulative coalescent intensity `∫ du / N(u)` up to height `t`. A pair of
lineages both present from height `a` merges at `ring Λ a E = Λ⁻¹(Λ a + E)` with `E` a mean-one
exponential clock, which is "each pair merges at rate `1/N(t)`". The process, its Markov
property, sampling consistency, the uniform law on ranked trees and the law on time-trees are
proved for every `Λ`. A constant population size `θ` is `constRate θ`, for which
`ring Λ a E = a + θ E`; the density theorems are stated for such `Λ` (`IsConstRate Λ θ`), and
the executable runs at constant `θ`.

`TimeTree` and `RankedTree` are unoriented: the two children of a node are not ordered, as in
the field. `OrientedTimeTree` and `OrientedRankedTree` are the inductive types with a left and a
right child; the unoriented types are their well-formed elements up to swapping children.

A tree prior is stated on labelled oriented trees, the trees a sampler stores (`OrientedSATree`,
with a sampled ancestor as a zero-length leaf). Each law is derived on unoriented trees, where the
process gives it, and carried to oriented trees with the orientation uniform: there its density is
the unoriented density over `2 ^ (n - 1)` (`Spec/Oriented.lean`). The reference log-density is the log of
the oriented density. The formulas of the navigator are the unoriented ones, whose log is the reference plus
`(n - 1) log 2`; the data give both.

