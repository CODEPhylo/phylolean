import PhyloLean.Exec.EpochFBD

/-!
# The fossilized birth-death density with rates by epoch and no origin, as a program

The fossilized birth-death prior on a sampled-ancestor tree given the taxa and their sampling ages,
with rates constant within epochs and the origin integrated out under the improper uniform prior
(`epochFbdAgesLaw`, `BirthDeath/Forward/EpochFBDGivenAges.lean`): the program `logFBDAges` of
`Exec/FBD.lean` for rates by epoch. The rates, the change times, the table `epochRows` of the epochs
and the functions `g`, `u` and `Ψ` are those of `Exec/EpochFBD.lean`; core library only, generic in
the numbers `α`.

**The density.** On labelled unoriented sampled-ancestor trees with `n` samples, sampling without
removal:

    2^{n-1} · ∏_{ancestors a} ψ(d_a)/2 · ∏_{tips i} w(d_i)
      · ∏_{branchings j} λ(x_j) g(x_j) · Ḡ(x_top) / S

`Ḡ(t) = ∫_t^∞ g` at the height of the tree, and `S = ∫_a^∞ g(T) Ψ'(u(T)) dT` with `a` the oldest
age, a sum over the epochs. Epoch `j` runs from `t_j` to `t_{j+1}`, and the oldest epoch `k` has no
end:

    S = ∑_{j < k} [Ψ(u(max a t_{j+1})) - Ψ(u(max a t_j))] / λ_j + [Ψ(u(∞)) - Ψ(u(max a t_k))] / λ_k

`u(∞) = v_k + w_k λ_k Ḡ_k(0)`. An epoch that ends at or before `a` contributes `0`.

`Ḡ(t)` in epoch `j` is `w_j Ḡ_j(t - t_j) + q_j`, `q_k = 0` and
`q_j = q_{j+1} + w_{j+1} Ḡ_{j+1}(0) - w_j Ḡ_j(t_{j+1} - t_j)`, with `Ḡ_j` the constant-rate tail
integral `fbdGTail` at the rates of epoch `j` and `ρ_j`.

| Program | Law |
|---|---|
| `logEpochFBDAges` | `epochFbdAgesLaw`, the origin integrated out |
| `logEpochFBDAgesNorm` | the log of its normaliser, `S / 2^{n-1}` |

With one epoch the values are those of `logFBDAges` and `logFBDAgesNorm`, where
`S = Ψ(λ Ḡ(0)) / λ`. As in `Exec/EpochFBD.lean`, `Ψ` is kept by its coefficients: these are programs
for small trees. They are the density of the law at the tree and its normaliser
(`epochFbdAges_eq`, `epochFbdAgesNorm_eq`, `Exec/EpochFBDAgesCorrect.lean`).
-/

namespace PhyloLean
namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-- The larger of two numbers. -/
def maxA (a b : α) : α := if ble a b then b else a

/-- `w_j Ḡ_j(s)`, the tail integral of the epoch's own closed form at the time `s` since its
start. -/
def rowGTail (r : EpochRow α) (s : α) : α := r.wt * fbdGTail r.lam r.mu r.psi r.rho s

/-- `q_j`, what is added in the epoch `r` to the tail integral of its own closed form, given the
older epochs. -/
def epochRest : EpochRow α → List (EpochRow α) → α
  | _, [] => 0
  | r, r' :: rs => epochRest r' rs + rowGTail r' 0 - rowGTail r (r'.start - r.start)

/-- `Ḡ(t)`, looking for the epoch of `t` from the epoch `r` backwards, as `epochRowAt` does. -/
def epochTailAt (t : α) : EpochRow α → List (EpochRow α) → α
  | r, [] => rowGTail r (t - r.start) + epochRest r []
  | r, r' :: rs =>
    if ble r'.start t then epochTailAt t r' rs
    else rowGTail r (t - r.start) + epochRest r (r' :: rs)

/-- `Ḡ(t) = ∫_t^∞ g`. -/
def epochFbdGTail (rows : List (EpochRow α)) (t : α) : α :=
  match rows with
  | [] => 0
  | r :: rs => epochTailAt t r rs

/-- The sum over the epochs from the epoch `r` backwards, for the function `u`, the polynomial `p`
and the age `a`: the increment of `p(u)` over the part of each epoch above `a`, divided by its birth
rate. -/
def epochPieces (u : α → α) (p : List α) (a : α) : EpochRow α → List (EpochRow α) → α
  | r, [] =>
    (polyEval (r.u + r.wt * (r.lam * fbdGTail r.lam r.mu r.psi r.rho 0)) p
      - polyEval (u (maxA a r.start)) p) / r.lam
  | r, r' :: rs =>
    (polyEval (u (maxA a r'.start)) p - polyEval (u (maxA a r.start)) p) / r.lam
      + epochPieces u p a r' rs

/-- `∫_{T > a} g(T) p'(u(T)) dT` as the sum over the epochs. -/
def epochFbdSum (rows : List (EpochRow α)) (a : α) (p : List α) : α :=
  match rows with
  | [] => 0
  | r :: rs => epochPieces (epochFbdU rows) p a r rs

/-- The oldest sampling age, `0` with no fossil. -/
def oldestAge (t : HTree α ι) : α := (fossilAgesL t).getLastD 0

/-- `S`, the sum over the epochs for the polynomial of the tree's ages. -/
def epochTreeSum (rows : List (EpochRow α)) (rho : α) (t : HTree α ι) : α :=
  epochFbdSum rows (oldestAge t) (epochTreePoly rows rho t)

/-- **`log` of the normaliser with rates by epoch, the origin integrated out**, `S / 2^{n-1}`
(`epochFbdAgesMeasure`). -/
def logEpochFBDAgesNorm (lam mu psi c : List α) (rho : α) (t : HTree α ι) : α :=
  let rows := epochRows lam mu psi c rho
  log (epochTreeSum rows rho t) - ofNat (leafCount t - 1) * log (ofNat 2)

/-- **`log` of the fossilized birth-death density with rates by epoch, given the taxa and their
ages, the origin integrated out** under the improper uniform prior (`epochFbdAgesLaw`), on labelled
unoriented sampled-ancestor trees:
`2^{n-1} ∏ ψ(d_a)/2 ∏ w(d_i) ∏_j λ(x_j) g(x_j) · Ḡ(x_top) / S`. -/
def logEpochFBDAges (lam mu psi c : List α) (rho : α) (t : HTree α ι) : α :=
  let rows := epochRows lam mu psi c rho
  logEpochFBDTaxa rows rho t + logEpochBranchings rows (branchHeights t)
    + log (epochFbdGTail rows (height t)) - log (epochTreeSum rows rho t)

end HTree
end PhyloLean
