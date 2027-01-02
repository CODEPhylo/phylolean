import PhyloLean.Exec.Density

/-!
# Reference log-densities of the birth-death priors with rates by epoch, as programs

The birth-death prior on a time-tree with all its taxa at the present, with birth, death and serial
sampling rates constant within epochs, **each serial sampling rate `0` or more**: with every serial
rate `0` the rate-shift birth-death prior, and with one epoch PhyloSpec's `BirthDeath`. Core library
only, generic in the numbers `α`, as `Exec/Density.lean`.

**The epochs.** The rates are lists `lam`, `mu`, `psi` of `k + 1` numbers, from the present
backwards, and `c` the `k` change times, increasing, as in `Exec/EpochFBD.lean`.

**One epoch, with nothing that degenerates.** With `x = λ - μ - ψ`, `c₁ = √(x² + 4λψ)` and a start
value `ρ`, put `E = e^{-c₁ t}`, `S = (1 - E) / (2 c₁)` (`t / 2` at `c₁ = 0`, which is `λ = μ`,
`ψ = 0`) and `b = c₁ + 2λρ - x ≥ 0`. Then, with `β = E + b S`,

    1 - p₀(t) = (ρ E + (2ψ + ρ (c₁ + x)) S) / β,     g(t) = E / (4 β²),
    ∫₀ᵗ g = S / (2 β),                               ∫_t^∞ g = E / (2 b β)

Every term is nonnegative, so nothing cancels, and no exponential grows, so nothing overflows.
`S` is computed through `(1 - E) / (-log E)` for small `c₁ t`, which loses no digits near `λ = μ`.

**The epochs together.** `epochBDRows` is the table of the epochs, with the values at the start
`t_j` of each that its closed form is restarted from: `ρ_j = 1 - p₀(t_j)` (in `b`),
`lw = log (4 g(t_j))` and `u(t_j)`, `u(t) = ∫₀ᵗ λ g`.

**The densities.** On labelled unoriented time-trees with `n` taxa and node heights `x_j`:

| Program | Law | Value |
|---|---|---|
| `logEpochBDOrigin` | given the origin `T` | `2^{n-1}/n! · ∏_j λ(x_j) g(x_j) / u(T)^{n-1}` |
| `logEpochBDRoot` | given the root age | `2^{n-1}/(n! (n-1)) · ∏_j λ(x_j) g(x_j) / u(R)^{n-2}` |
| `logEpochBDTaxa` | given the taxa only | `2^{n-1}/n! · ∏_j λ(x_j) g(x_j) · ∫_R^∞ g / Z` |

`R` is the root age, the height of the tree. Given it, the density is on the heights below the root,
and the product is over them. Given the taxa only, the origin is integrated out.

`Z = ∫₀^∞ g(T) u(T)^{n-1} dT = ∑_j (u(t_{j+1})ⁿ - u(t_j)ⁿ) / (n λ_j)`, the last term to `u(∞)`. It
is computed as `u(∞)ⁿ` times a sum of nonnegative terms, so the programs are for trees of any size.
`logEpochBDTaxaNorm` is `log Z`.

They are the densities of the laws (`Exec/EpochBDCorrect.lean`).
-/

namespace PhyloLean
namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-! ### One epoch -/

/-- `c₁ = √((λ - μ - ψ)² + 4λψ)`, `|λ - μ|` at `ψ = 0`. -/
def regC1x (lam mu psi : α) : α :=
  if beq psi 0 then (if ble mu lam then lam - mu else mu - lam)
  else exp (log ((lam - mu - psi) * (lam - mu - psi) + ofNat 4 * lam * psi) / ofNat 2)

/-- `c₁ - x`, `x = λ - μ - ψ`, without cancellation. -/
def regSubx (lam mu psi : α) : α :=
  if ble (lam - mu - psi) 0 then regC1x lam mu psi - (lam - mu - psi)
  else ofNat 4 * lam * psi / (regC1x lam mu psi + (lam - mu - psi))

/-- `c₁ + x`, without cancellation. -/
def regAddx (lam mu psi : α) : α :=
  if ble 0 (lam - mu - psi) then regC1x lam mu psi + (lam - mu - psi)
  else ofNat 4 * lam * psi / (regC1x lam mu psi - (lam - mu - psi))

/-- `b = c₁ + 2λρ - x`. -/
def regBx (lam mu psi rho : α) : α := ofNat 2 * lam * rho + regSubx lam mu psi

/-- `S = (1 - e^{-c t}) / (2 c)`, `t / 2` at `c = 0`. For `c t ≤ 1` it is `t / 2` times
`(1 - E) / (-log E)`, `E = e^{-c t}` as rounded, which is accurate for small `c t`. -/
def regSx (c t : α) : α :=
  let e := exp (-(c * t))
  if beq e 1 then t / ofNat 2
  else if ble (c * t) 1 then t / ofNat 2 * ((1 - e) / -(log e))
  else (1 - e) / (ofNat 2 * c)

/-- `β = e^{-c t} + b S`. -/
def regBetax (c b t : α) : α := exp (-(c * t)) + b * regSx c t

/-- `1 - p₀(t)`, the probability that a lineage leaves a sample. -/
def regSampledx (lam mu psi rho t : α) : α :=
  let c := regC1x lam mu psi
  (rho * exp (-(c * t)) + (ofNat 2 * psi + rho * regAddx lam mu psi) * regSx c t)
    / regBetax c (regBx lam mu psi rho) t

/-- `∫₀ᵗ g = S / (2 β)`. -/
def regIx (c b t : α) : α := regSx c t / (ofNat 2 * regBetax c b t)

/-! ### The table of the epochs -/

/-- An epoch of the birth-death program: its start, its birth rate, the constants `c₁` and `b` of
its closed form, and the values `log (4 g)` and `u` at its start. -/
structure BDRow (α : Type) where
  /-- The age at which the epoch starts. -/
  start : α
  /-- The birth rate. -/
  lam : α
  /-- `c₁`. -/
  c1 : α
  /-- `b = c₁ + 2λρ_j - (λ - μ - ψ)`. -/
  b : α
  /-- `log (4 g)` at the start of the epoch. -/
  lw : α
  /-- `u` at the start of the epoch. -/
  u : α

/-- The epochs from the age `t` backwards, given `1 - p₀ = rho`, `log (4 g) = lw` and `u` at `t`. -/
def epochBDRowsFrom (t rho lw u : α) : List α → List α → List α → List α → List (BDRow α)
  | l :: ls, m :: ms, p :: ps, cs =>
    let c := regC1x l m p
    let b := regBx l m p rho
    ⟨t, l, c, b, lw, u⟩ ::
      match cs with
      | [] => []
      | a :: cs' =>
        epochBDRowsFrom a (regSampledx l m p rho (a - t))
          (lw + (-(c * (a - t)) - ofNat 2 * log (regBetax c b (a - t))))
          (u + exp lw * (l * regIx c b (a - t))) ls ms ps cs'
  | _, _, _, _ => []

/-- **The table of the epochs**, from the present backwards. -/
def epochBDRows (lam mu psi c : List α) (rho : α) : List (BDRow α) :=
  epochBDRowsFrom 0 rho 0 0 lam mu psi c

/-- The epoch of the age `t`, a change time belonging to the older epoch. -/
def bdRowAt (t : α) : BDRow α → List (BDRow α) → BDRow α
  | r, [] => r
  | r, r' :: rs => if ble r'.start t then bdRowAt t r' rs else r

/-- The epoch of the age `t` in a table. -/
def bdAt (rows : List (BDRow α)) (t : α) : BDRow α :=
  match rows with
  | [] => ⟨0, 1, 0, 1, 0, 0⟩
  | r :: rs => bdRowAt t r rs

/-- `log (λ(t) g(t))`. -/
def logBDBranch (rows : List (BDRow α)) (t : α) : α :=
  let r := bdAt rows t
  log r.lam + (r.lw + (-(r.c1 * (t - r.start)) - log (ofNat 4)
    - ofNat 2 * log (regBetax r.c1 r.b (t - r.start))))

/-- `u(t) = ∫₀ᵗ λ g`. -/
def epochBDU (rows : List (BDRow α)) (t : α) : α :=
  let r := bdAt rows t
  r.u + exp r.lw * (r.lam * regIx r.c1 r.b (t - r.start))

/-- `log ∫_t^∞ g`, `t` the start of the epoch `r`. -/
def logBDTailStart : BDRow α → List (BDRow α) → α
  | r, [] => r.lw - log (ofNat 2 * r.b)
  | r, r' :: rs =>
    r.lw + log (regIx r.c1 r.b (r'.start - r.start) + exp (logBDTailStart r' rs - r.lw))

/-- `log ∫_t^∞ g`, looking for the epoch of `t` from the epoch `r` backwards. -/
def logBDTailAt (t : α) : BDRow α → List (BDRow α) → α
  | r, [] =>
    r.lw + (-(r.c1 * (t - r.start)) - log (ofNat 2 * r.b * regBetax r.c1 r.b (t - r.start)))
  | r, r' :: rs =>
    if ble r'.start t then logBDTailAt t r' rs
    else
      let s := t - r.start
      let d := r'.start - r.start
      r.lw + (-(r.c1 * s) + log (regSx r.c1 (d - s)
          / (ofNat 2 * (regBetax r.c1 r.b s * regBetax r.c1 r.b d))
        + exp (logBDTailStart r' rs - r.lw + r.c1 * s)))

/-- `log ∫_t^∞ g`. -/
def logBDTail (rows : List (BDRow α)) (t : α) : α :=
  match rows with
  | [] => 0
  | r :: rs => logBDTailAt t r rs

/-- `u(∞)`, from the epoch `r` backwards. -/
def epochBDUInf : BDRow α → List (BDRow α) → α
  | r, [] => r.u + exp r.lw * (r.lam * (1 / (ofNat 2 * r.b)))
  | _, r' :: rs => epochBDUInf r' rs

/-- `(∑_{i < n} a^i b^{n-1-i}, a^n)`. -/
def geomPair (a b : α) : Nat → α × α
  | 0 => (0, 1)
  | n + 1 => let q := geomPair a b n; (b * q.1 + q.2, q.2 * a)

/-- `∑_j (u(t_{j+1})ⁿ - u(t_j)ⁿ) / (n λ_j) / vⁿ` from the epoch `r` backwards, `v = u(∞)`: each
term is `(u(t_{j+1}) - u(t_j)) / λ_j` times a sum of products of powers. -/
def bdNormPieces (v : α) (n : Nat) : BDRow α → List (BDRow α) → α
  | r, [] =>
    exp r.lw * (1 / (ofNat 2 * r.b)) / v * ((geomPair 1 (r.u / v) n).1 / ofNat n)
  | r, r' :: rs =>
    exp r.lw * regIx r.c1 r.b (r'.start - r.start) / v
        * ((geomPair (r'.u / v) (r.u / v) n).1 / ofNat n)
      + bdNormPieces v n r' rs

/-- `log Z`, `Z = ∫₀^∞ g u^{n-1}`. -/
def logBDNorm (rows : List (BDRow α)) (n : Nat) : α :=
  match rows with
  | [] => 0
  | r :: rs =>
    let v := epochBDUInf r rs
    ofNat n * log v + log (bdNormPieces v n r rs)

/-! ### The densities -/

/-- **`log` of the normaliser with the origin integrated out**, `Z = ∫₀^∞ g(T) u(T)^{n-1} dT`. -/
def logEpochBDTaxaNorm (lam mu psi c : List α) (rho : α) (n : Nat) : α :=
  logBDNorm (epochBDRows lam mu psi c rho) n

/-- **`log` of the birth-death density with rates by epoch, given the number of taxa and the origin
`T`** (`epochBdPrior`), on labelled unoriented time-trees. -/
def logEpochBDOrigin (lam mu psi c : List α) (rho T : α) (t : HTree α ι) : α :=
  let rows := epochBDRows lam mu psi c rho
  let n := leafCount t
  ofNat (n - 1) * log (ofNat 2) - logFact n
    + sumL ((sortedHeights t).map (logBDBranch rows)) - ofNat (n - 1) * log (epochBDU rows T)

/-- **`log` of the birth-death density of the heights below the root with rates by epoch, given the
number of taxa and the root age** (`epochBdRootPrior`), the root age the height of the tree. -/
def logEpochBDRoot (lam mu psi c : List α) (rho : α) (t : HTree α ι) : α :=
  let rows := epochBDRows lam mu psi c rho
  let n := leafCount t
  ofNat (n - 1) * log (ofNat 2) - logFact n - log (ofNat (n - 1))
    + sumL ((sortedHeights t).dropLast.map (logBDBranch rows))
    - ofNat (n - 2) * log (epochBDU rows (height t))

/-- **`log` of the birth-death density with rates by epoch, given the number of taxa, the origin
integrated out** under the improper uniform prior (`epochBdTaxaPrior`), on labelled unoriented
time-trees. -/
def logEpochBDTaxa (lam mu psi c : List α) (rho : α) (t : HTree α ι) : α :=
  let rows := epochBDRows lam mu psi c rho
  let n := leafCount t
  ofNat (n - 1) * log (ofNat 2) - logFact n
    + sumL ((sortedHeights t).map (logBDBranch rows))
    + logBDTail rows ((sortedHeights t).getLastD 0) - logBDNorm rows n

end HTree
end PhyloLean
