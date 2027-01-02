import PhyloLean.Exec.FBD

/-!
# Reference log-densities of the fossilized birth-death priors with rates by epoch, as programs

The fossilized birth-death prior on a sampled-ancestor tree, given the taxa and their sampling
ages, with birth, death and sampling rates that are constant within epochs (`epochSaPrior`,
`epochSaRootPrior`, `BirthDeath/EpochSampledAncestors.lean`). Written as `Exec/FBD.lean`, with the
core library only and generic in the numbers `α`.

**The epochs.** The rates are lists `lam`, `mu`, `psi` of `k + 1` numbers, from the present
backwards, and `c` the `k` change times, increasing. Epoch `j` runs from the age `t_j` (`t_0 = 0`,
`t_{j+1}` the `j`-th change time) to the next change time, which belongs to the older epoch, and
the last epoch has no end. `epochRows` is the table of the epochs, each with its start `t_j`, its
rates, and the values at its start that the closed forms of one epoch are restarted from
(`BirthDeath/Epochs.lean`): `ρ_j = 1 - p₀(t_j)` (`epochRho`), `w_j = 4 g(t_j)` (`epochWt`) and
`v_j = u(t_j)` (`epochUStart`). At an age `t` of epoch `j`, with `s = t - t_j`:

    p₀(t) = p₀(s; λ_j, μ_j, ψ_j, ρ_j),   g(t) = w_j g(s; …),   u(t) = v_j + w_j u(s; …)

the functions on the right those of constant rates (`fbdP0`, `fbdG`, `fbdU`).

**The density.** On labelled unoriented sampled-ancestor trees with `n` samples, sampling without
removal:

    2^{n-1} · ∏_{ancestors a} ψ(d_a)/2 · ∏_{tips i} w(d_i) · ∏_{branchings j} λ(x_j) g(x_j) / Ψ-value

`w(0) = 4ρ`, `w(s) = ψ(s) p₀(s) / g(s)`, each rate read at the age of its event. `Ψ` is the
polynomial of the ages: from `Ψ₀ = (m-1)! (4ρ)^m y^m`, each fossil age `s`, youngest first, maps
`Ψ ↦ (y - u(s)) (ψ(s) + w(s) (y - u(s))) Ψ'`.

| Program | Law | Ψ-value |
|---|---|---|
| `logEpochFBDOriginAges` | `epochSaPrior`, given the origin `T` | `Ψ'(u(T))` |
| `logEpochFBDRootAges` | `epochSaRootPrior`, given the root age `R`, the root a branching | `Ψ''(u(R))` |

`logEpochFBDOriginNorm` and `logEpochFBDRootNorm` are the logs of the normalisers.

With one epoch the programs are those of `Exec/FBD.lean` up to the order of the operations. As
there, `Ψ` is kept by its coefficients and its value is a sum of terms of alternating sign: these
are programs for small trees. They are the densities of the laws at the tree
(`epochFbdOriginAges_eq`, `epochFbdRootAges_eq`, `Exec/EpochFBDTreeCorrect.lean`).
-/

namespace PhyloLean
namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-- An epoch: its start `t_j`, its rates `λ_j`, `μ_j`, `ψ_j`, and the values at its start,
`ρ_j = 1 - p₀(t_j)`, `w_j = 4 g(t_j)` and `v_j = u(t_j)`. -/
structure EpochRow (α : Type) where
  /-- The age at which the epoch starts. -/
  start : α
  /-- The birth rate. -/
  lam : α
  /-- The death rate. -/
  mu : α
  /-- The sampling rate. -/
  psi : α
  /-- One minus the probability of no sample at the start of the epoch. -/
  rho : α
  /-- Four times the density of a lineage at the start of the epoch. -/
  wt : α
  /-- `u` at the start of the epoch. -/
  u : α

/-- The epochs from the age `t` backwards, given the values `rho`, `w`, `u` at `t`. -/
def epochRowsFrom (t rho w u : α) : List α → List α → List α → List α → List (EpochRow α)
  | l :: ls, m :: ms, p :: ps, cs =>
    ⟨t, l, m, p, rho, w, u⟩ ::
      match cs with
      | [] => []
      | c :: cs' =>
        epochRowsFrom c (1 - fbdP0 l m p rho (c - t)) (ofNat 4 * (w * fbdG l m p rho (c - t)))
          (u + w * fbdU l m p rho (c - t)) ls ms ps cs'
  | _, _, _, _ => []

/-- **The table of the epochs**, from the present backwards: rates `lam`, `mu`, `psi`, one for each
epoch, change times `c`, and `rho` the sampling probability at the present. -/
def epochRows (lam mu psi c : List α) (rho : α) : List (EpochRow α) :=
  epochRowsFrom 0 rho 1 0 lam mu psi c

/-- The epoch of the age `t`: the last one that starts at or before `t`, a change time belonging to
the older epoch. -/
def epochRowAt (t : α) : EpochRow α → List (EpochRow α) → EpochRow α
  | r, [] => r
  | r, r' :: rs => if ble r'.start t then epochRowAt t r' rs else r

/-- The epoch of the age `t` in a table, the first epoch for an empty table's sake. -/
def epochAt (rows : List (EpochRow α)) (t : α) : EpochRow α :=
  match rows with
  | [] => ⟨0, 1, 1, 1, 1, 1, 0⟩
  | r :: rs => epochRowAt t r rs

/-- `p₀(t)`: the probability that a lineage at the age `t` leaves no sample. -/
def epochFbdP0 (rows : List (EpochRow α)) (t : α) : α :=
  let r := epochAt rows t
  fbdP0 r.lam r.mu r.psi r.rho (t - r.start)

/-- `g(t)`, the density of a lineage. -/
def epochFbdG (rows : List (EpochRow α)) (t : α) : α :=
  let r := epochAt rows t
  r.wt * fbdG r.lam r.mu r.psi r.rho (t - r.start)

/-- `u(t) = ∫₀ᵗ λ g`. -/
def epochFbdU (rows : List (EpochRow α)) (t : α) : α :=
  let r := epochAt rows t
  r.u + r.wt * fbdU r.lam r.mu r.psi r.rho (t - r.start)

/-- The birth rate at the age `t`. -/
def epochFbdLam (rows : List (EpochRow α)) (t : α) : α := (epochAt rows t).lam

/-- The sampling rate at the age `t`. -/
def epochFbdPsi (rows : List (EpochRow α)) (t : α) : α := (epochAt rows t).psi

/-- The factor of a tip sampled at the age `y`, without removal: `4ρ` at the present,
`ψ(y) p₀(y) / g(y)` for a fossil. -/
def epochFbdTip (rows : List (EpochRow α)) (rho y : α) : α :=
  if beq y 0 then ofNat 4 * rho
  else epochFbdPsi rows y * epochFbdP0 rows y / epochFbdG rows y

/-- One fossil at the age `s`: `Ψ ↦ (y - u(s)) (ψ(s) + w(s) (y - u(s))) Ψ'`. -/
def epochAgesStepL (rows : List (EpochRow α)) (rho s : α) (p : List α) : List α :=
  polyMulLin (-(epochFbdU rows s)) 1
    (polyMulLin (epochFbdPsi rows s - epochFbdTip rows rho s * epochFbdU rows s)
      (epochFbdTip rows rho s) (polyDeriv p))

/-- `Ψ` after the fossil ages `L`, youngest first, from `Ψ₀ = (m - 1)! (4ρ)^m y^m`. -/
def epochAgesPolyL (rows : List (EpochRow α)) (rho : α) (m : Nat) (L : List α) : List α :=
  L.foldl (fun p s => epochAgesStepL rows rho s p)
    (List.replicate m 0 ++ [ofNat (factN (m - 1)) * powN (ofNat 4 * rho) m])

/-- The ages of the sampled ancestors: the heights of the nodes with a zero-length leaf. -/
def ancestorAges : HTree α ι → List α
  | leaf _ _ => []
  | node h l r =>
    if isZeroLeaf h l then h :: ancestorAges r
    else if isZeroLeaf h r then h :: ancestorAges l
    else ancestorAges l ++ ancestorAges r

/-- `Ψ` of the tree's ages. -/
def epochTreePoly (rows : List (EpochRow α)) (rho : α) (t : HTree α ι) : List α :=
  epochAgesPolyL rows rho (extantCount t) (fossilAgesL t)

/-- The part of the log-density common to the two laws: `(n - 1) log 2 + ∑_{ancestors}
log (ψ(d_a)/2) + ∑_{tips} log w(d_i)`. -/
def logEpochFBDTaxa (rows : List (EpochRow α)) (rho : α) (t : HTree α ι) : α :=
  ofNat (leafCount t - 1) * log (ofNat 2)
    + sumL ((ancestorAges t).map fun d => log (epochFbdPsi rows d / ofNat 2))
    + sumL ((tipAges t).map fun d => log (epochFbdTip rows rho d))

/-- `∑ log (λ(x) g(x))` over the heights `x`. -/
def logEpochBranchings (rows : List (EpochRow α)) (x : List α) : α :=
  sumL (x.map fun h => log (epochFbdLam rows h * epochFbdG rows h))

/-- **`log` of the normaliser given the origin `T`**, `g(T) Ψ'(u(T)) / 2^{n-1}`: the mass of the
labelled unoriented sampled-ancestor trees with the sampling ages of the tree
(`epochSaMeasure`). -/
def logEpochFBDOriginNorm (lam mu psi c : List α) (rho T : α) (t : HTree α ι) : α :=
  let rows := epochRows lam mu psi c rho
  log (epochFbdG rows T)
    + log (polyEval (epochFbdU rows T) (polyDeriv (epochTreePoly rows rho t)))
    - ofNat (leafCount t - 1) * log (ofNat 2)

/-- **`log` of the normaliser given the root age**, the height `R` of the root:
`Ψ''(u(R)) / 2^{n-1}` (`epochSaRootMeasure`). -/
def logEpochFBDRootNorm (lam mu psi c : List α) (rho : α) (t : HTree α ι) : α :=
  let rows := epochRows lam mu psi c rho
  log (polyEval (epochFbdU rows (height t)) (polyDeriv (polyDeriv (epochTreePoly rows rho t))))
    - ofNat (leafCount t - 1) * log (ofNat 2)

/-- **`log` of the fossilized birth-death density with rates by epoch, given the taxa, their ages
and the origin `T`** (`epochSaPrior`), on labelled unoriented sampled-ancestor trees:
`2^{n-1} ∏ ψ(d_a)/2 ∏ w(d_i) ∏_j λ(x_j) g(x_j) / Ψ'(u(T))`. -/
def logEpochFBDOriginAges (lam mu psi c : List α) (rho T : α) (t : HTree α ι) : α :=
  let rows := epochRows lam mu psi c rho
  logEpochFBDTaxa rows rho t + logEpochBranchings rows (branchHeights t)
    - log (polyEval (epochFbdU rows T) (polyDeriv (epochTreePoly rows rho t)))

/-- **`log` of the fossilized birth-death density with rates by epoch, given the taxa, their ages
and the root age** (`epochSaRootPrior`), the root age the height `R` of the root, a branching:
`2^{n-1} ∏ ψ(d_a)/2 ∏ w(d_i) ∏_{j below the root} λ(x_j) g(x_j) / Ψ''(u(R))`. -/
def logEpochFBDRootAges (lam mu psi c : List α) (rho : α) (t : HTree α ι) : α :=
  let rows := epochRows lam mu psi c rho
  logEpochFBDTaxa rows rho t + logEpochBranchings rows (branchHeights t).tail
    - log (polyEval (epochFbdU rows (height t))
        (polyDeriv (polyDeriv (epochTreePoly rows rho t))))

end HTree
end PhyloLean
