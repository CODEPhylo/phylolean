import PhyloLean.Exec.EpochBD
import PhyloLean.Exec.EpochFBDAges
import PhyloLean.Exec.FBDStable

/-!
# The fossilized birth-death densities with rates by epoch, for trees of any size

The programs of `Exec/EpochFBD` and `Exec/EpochFBDAges` keep the polynomial `Ψ` of the ages by its
coefficients in `y`, and take values of it and of its derivatives as sums of terms of alternating
sign: in floating point they are lost beyond about ten taxa. Here the same numbers are computed
without subtraction, as `Exec/FBDStable` does for constant rates, and with the closed forms of
`Exec/EpochBD`, which hold for a sampling rate of `0` and for `λ = μ`. So these are also the
programs for the laws with **a sampling rate of `0` in some epochs**, positive in the epoch of each
fossil (`BirthDeath/Forward/EpochNonnegLaws`).

**The increments of `u`.** `u(X) - u(s)` for `s < X` is a sum over the epochs between `s` and `X` of
positive terms, in the epoch `j`, with `a`, `b` the times since its start,

    w_j λ_j (I_j(b) - I_j(a)) = w_j e^{-c₁ a} λ_j S(b - a) / (2 β(a) β(b)),

and `w_j e^{-c₁ a} λ_j / (2 b_j β(a))` where the oldest epoch runs to `X = ∞`; `c₁`, `S`, `β`, `b_j`
are those of `Exec/EpochBD`. It is kept by its logarithm (`logUInc`), so that it does not underflow
at old ages. Two values of `u` are never subtracted.

**`p₀`.** In one epoch that starts with `1 - ρ = q`,

    p₀(t) = (q E + (q (c₁ - z) + 2 ρ μ) S) / β,   z = λ - μ + ψ,   c₁ - z = 4 μ ψ / (c₁ + z),

the last for `z > 0`. Every term is nonnegative, and `q = p₀(t_j)` is carried from epoch to epoch
beside `ρ_j = 1 - q` (`SampRow`), so `p₀` loses no digits where it is small.

**`Ψ` about a point.** About `c = u(X)` a fossil at the age `s` acts as
`Ψ ↦ (y' + δ) (ψ + w δ + w y') Ψ'`, `δ = u(X) - u(s) > 0`, with `ψ` and `w` read at `s`; the steps
on the logs of the coefficients are those of `Exec/FBDStable` (`stableStepL`, `stableStepL0`). With
an origin or a root age `X` the values wanted are `Ψ'(c)` and `Ψ''(c)`.

**With the origin integrated out** the normaliser is a sum over the epochs of
`[Ψ(u(B)) - Ψ(u(A))] / λ_j`, from `A` the start of the epoch or the oldest age `a` to `B` its end.

* In the epoch of `a`, `A = a` and `Ψ(u(a)) = 0`: the term is `Ψ(u(B)) / λ_j`, the coefficient of
  order `0` about `u(B)`.
* In an older epoch `A = t_j > a`, and `Ψ(u(B)) - Ψ(u(A)) = ∑_{i ≥ 1} a_i h^i`, with `a_i > 0` the
  coefficients about `u(A)`, all of them, and `h = u(B) - u(A) > 0` (`logEpochPsiInc`).

No two terms of the sum are subtracted. The cost is `O(k (k + m))` for each epoch, `k` fossils and
`m` samples at the present.

| Program | Value |
|---|---|
| `epochTables` | the tables of the epochs |
| `logUInc` | `log (u(X) - u(s))`, `X` an age or `∞` (`none`) |
| `epochMissed` | `p₀` |
| `logEpochTip` | the log of the factor of a tip |
| `logEpochPsiAt`, `logEpochPsiInc` | `log Ψ^{(e)}(u(X))`; `log (Ψ(u(B)) - Ψ(u(A)))` |
| `logEpochSumS` | the log of the sum over the epochs |
| `logEpochFBDOriginNormS`, `logEpochFBDRootNormS`, `logEpochFBDAgesNormS` | the normalisers |
| `logEpochFBDOriginAgesS`, `logEpochFBDRootAgesS`, `logEpochFBDAgesS` | the densities |

`Exec/EpochFBDStableCorrect` proves that over the real numbers these are the densities of the laws
and the logs of their normalisers, and the values of the programs of `Exec/EpochFBD` and
`Exec/EpochFBDAges` where the rates are positive. Core library only, generic in the numbers `α`.
-/

namespace PhyloLean
namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-! ### The probability of no sample -/

/-- `c₁ - z`, `z = λ - μ + ψ`, without cancellation: `c₁² = z² + 4 μ ψ`. -/
def regSubz (lam mu psi : α) : α :=
  if ble (lam - mu + psi) 0 then regC1x lam mu psi - (lam - mu + psi)
  else ofNat 4 * mu * psi / (regC1x lam mu psi + (lam - mu + psi))

/-- `p₀(t)` in an epoch that starts with `1 - p₀ = rho` and `p₀ = q`. -/
def regMissedx (lam mu psi rho q t : α) : α :=
  let c := regC1x lam mu psi
  (q * exp (-(c * t)) + (q * regSubz lam mu psi + ofNat 2 * (rho * mu)) * regSx c t)
    / regBetax c (regBx lam mu psi rho) t

/-- An epoch for the probability of no sample: its start, its rates, and `1 - p₀` and `p₀` at its
start. -/
structure SampRow (α : Type) where
  /-- The age at which the epoch starts. -/
  start : α
  /-- The birth rate. -/
  lam : α
  /-- The death rate. -/
  mu : α
  /-- The sampling rate. -/
  psi : α
  /-- `1 - p₀` at the start of the epoch. -/
  rho : α
  /-- `p₀` at the start of the epoch. -/
  q : α

/-- The epochs from the age `t` backwards, given `1 - p₀ = rho` and `p₀ = q` at `t`. -/
def epochSampRowsFrom (t rho q : α) : List α → List α → List α → List α → List (SampRow α)
  | l :: ls, m :: ms, p :: ps, cs =>
    ⟨t, l, m, p, rho, q⟩ ::
      match cs with
      | [] => []
      | a :: cs' =>
        epochSampRowsFrom a (regSampledx l m p rho (a - t)) (regMissedx l m p rho q (a - t))
          ls ms ps cs'
  | _, _, _, _ => []

/-- The epoch of the age `t`, a change time belonging to the older epoch. -/
def sampRowAt (t : α) : SampRow α → List (SampRow α) → SampRow α
  | r, [] => r
  | r, r' :: rs => if ble r'.start t then sampRowAt t r' rs else r

/-- The epoch of the age `t` in a table. -/
def sampAt (rows : List (SampRow α)) (t : α) : SampRow α :=
  match rows with
  | [] => ⟨0, 1, 1, 1, 1, 0⟩
  | r :: rs => sampRowAt t r rs

/-- The tables of the epochs: that of `Exec/EpochBD` for `g` and `u`, and that for `p₀`. -/
structure EpochTables (α : Type) where
  /-- The epochs for `g` and `u`. -/
  bd : List (BDRow α)
  /-- The epochs for `p₀` and the sampling rate. -/
  samp : List (SampRow α)

/-- **The tables of the epochs**, from the present backwards. -/
def epochTables (lam mu psi c : List α) (rho : α) : EpochTables α :=
  ⟨epochBDRows lam mu psi c rho, epochSampRowsFrom 0 rho (1 - rho) lam mu psi c⟩

/-- `p₀(t)`. -/
def epochMissed (E : EpochTables α) (t : α) : α :=
  let r := sampAt E.samp t
  regMissedx r.lam r.mu r.psi r.rho r.q (t - r.start)

/-- The sampling rate at the age `t`. -/
def epochSampPsi (E : EpochTables α) (t : α) : α := (sampAt E.samp t).psi

/-- `log g(t)`. -/
def logBDG (rows : List (BDRow α)) (t : α) : α :=
  let r := bdAt rows t
  r.lw + (-(r.c1 * (t - r.start)) - log (ofNat 4)
    - ofNat 2 * log (regBetax r.c1 r.b (t - r.start)))

/-- The log of the factor of a tip sampled at the age `y`, without removal: `log (4ρ)` at the
present, `log (ψ(y) p₀(y) / g(y))` for a fossil. -/
def logEpochTip (E : EpochTables α) (rho y : α) : α :=
  if beq y 0 then log (ofNat 4 * rho)
  else log (epochSampPsi E y) + log (epochMissed E y) - logBDG E.bd y

/-! ### The increments of `u` -/

/-- `log (u(X) - u(s))` for `s < X` in the epoch `r`, `X = none` standing for `∞`. -/
def logUPiece (r : BDRow α) (s : α) : Option α → α
  | some X =>
    r.lw + (-(r.c1 * (s - r.start)) + log (r.lam * regSx r.c1 (X - s)
      / (ofNat 2 * (regBetax r.c1 r.b (s - r.start) * regBetax r.c1 r.b (X - r.start)))))
  | none =>
    r.lw + (-(r.c1 * (s - r.start))
      + log (r.lam / (ofNat 2 * r.b * regBetax r.c1 r.b (s - r.start))))

/-- `X ≤ x`, `X = none` standing for `∞`. -/
def endLe : Option α → α → Bool
  | some X, x => ble X x
  | none, _ => false

/-- `log (u(X) - u(s))`, looking for the epoch of `s` from the epoch `r` backwards: the epoch of `s`
up to `X` or to its end, and what the older epochs add. -/
def logUIncFrom (X : Option α) : α → BDRow α → List (BDRow α) → α
  | s, r, [] => logUPiece r s X
  | s, r, r' :: rs =>
    if ble r'.start s then logUIncFrom X s r' rs
    else if endLe X r'.start then logUPiece r s X
    else logSumExp [logUPiece r s (some r'.start), logUIncFrom X r'.start r' rs]

/-- **`log (u(X) - u(s))`** for the ages `s < X`, `X = none` standing for `∞`. -/
def logUInc (rows : List (BDRow α)) (s : α) (X : Option α) : α :=
  match rows with
  | [] => 0
  | r :: rs => logUIncFrom X s r rs

/-! ### The polynomial of the ages about a point -/

/-- One fossil at the age `s`, about `c = u(X)`. The state is the logs of the coefficients and the
number of orders kept. -/
def epochStableStep (E : EpochTables α) (rho : α) (X : Option α) (st : List α × Nat) (s : α) :
    List α × Nat :=
  let ld := logUInc E.bd s X
  let p := epochSampPsi E s
  (if ble (epochMissed E s) 0 then stableStepL0 (ld + log p) (log p) st.2 st.1
    else
      let lw := logEpochTip E rho s
      let wd := exp (lw + ld)
      stableStepL (ld + log (p + wd)) (log (p + ofNat 2 * wd)) lw st.2 st.1,
    st.2 - 1)

/-- The logs of the coefficients of `Ψ` about `c = u(X)`, of order below `N`, after the fossil ages
`L`, youngest first, from `m` samples at the present. -/
def epochStableCoefs (E : EpochTables α) (rho : α) (X : Option α) (m : Nat) (L : List α) (N : Nat) :
    List α :=
  (L.foldl (epochStableStep E rho X)
    (stableInit rho (exp (logUInc E.bd 0 X)) m (L.length + N), L.length + N)).1

/-- **`log Ψ^{(e)}(u(X))`**, `e ≤ 2`, for `X` above the ages `L`. -/
def logEpochPsiAt (E : EpochTables α) (rho : α) (X : Option α) (m : Nat) (L : List α) (e : Nat) :
    α :=
  logFact e + (epochStableCoefs E rho X m L 3).getD e 0

/-- **`log (Ψ(u(B)) - Ψ(u(A)))`** for `A < B`, both above the ages `L`: the sum of `a_i h^i` over
the orders `i ≥ 1`, `a_i` the coefficients about `u(A)` and `h = u(B) - u(A)`. -/
def logEpochPsiInc (E : EpochTables α) (rho A : α) (B : Option α) (m : Nat) (L : List α) : α :=
  let a := (epochStableCoefs E rho (some A) m L (m + L.length + 3)).toArray
  let h := logUInc E.bd A B
  logSumExp ((List.range (a.size - 1)).map fun i => a.getD (i + 1) 0 + ofNat (i + 1) * h)

/-- The log of the term of the epoch `r`, which ends at `B`, above the oldest age `a`. -/
def logEpochPiece (E : EpochTables α) (rho : α) (m : Nat) (L : List α) (a : α) (r : BDRow α)
    (B : Option α) : α :=
  (if ble r.start a then logEpochPsiAt E rho B m L 0 else logEpochPsiInc E rho r.start B m L)
    - log r.lam

/-- The logs of the terms of the epochs that end above the oldest age `a`, from the epoch `r`
backwards. -/
def logEpochPieces (E : EpochTables α) (rho : α) (m : Nat) (L : List α) (a : α) :
    BDRow α → List (BDRow α) → List α
  | r, [] => [logEpochPiece E rho m L a r none]
  | r, r' :: rs =>
    if ble r'.start a then logEpochPieces E rho m L a r' rs
    else logEpochPiece E rho m L a r (some r'.start) :: logEpochPieces E rho m L a r' rs

/-- **The log of the sum over the epochs**, `∫_{T > a} g(T) Ψ'(u(T)) dT`, `a` the oldest age. -/
def logEpochSumS (E : EpochTables α) (rho : α) (m : Nat) (L : List α) : α :=
  match E.bd with
  | [] => 0
  | r :: rs => logSumExp (logEpochPieces E rho m L (L.getLastD 0) r rs)

/-! ### The densities -/

/-- The part of the log-density common to the laws: `(n - 1) log 2 + ∑_{ancestors} log (ψ(d_a)/2) +
∑_{tips} log w(d_i)`. -/
def logEpochFBDTaxaS (E : EpochTables α) (rho : α) (t : HTree α ι) : α :=
  ofNat (leafCount t - 1) * log (ofNat 2)
    + sumL ((ancestorAges t).map fun d => log (epochSampPsi E d / ofNat 2))
    + sumL ((tipAges t).map (logEpochTip E rho))

/-- `logEpochFBDOriginNorm`, computed without cancellation. -/
def logEpochFBDOriginNormS (lam mu psi c : List α) (rho T : α) (t : HTree α ι) : α :=
  let E := epochTables lam mu psi c rho
  logBDG E.bd T + logEpochPsiAt E rho (some T) (extantCount t) (fossilAgesL t) 1
    - ofNat (leafCount t - 1) * log (ofNat 2)

/-- `logEpochFBDRootNorm`, computed without cancellation. -/
def logEpochFBDRootNormS (lam mu psi c : List α) (rho : α) (t : HTree α ι) : α :=
  let E := epochTables lam mu psi c rho
  logEpochPsiAt E rho (some (height t)) (extantCount t) (fossilAgesL t) 2
    - ofNat (leafCount t - 1) * log (ofNat 2)

/-- `logEpochFBDAgesNorm`, computed without cancellation. -/
def logEpochFBDAgesNormS (lam mu psi c : List α) (rho : α) (t : HTree α ι) : α :=
  logEpochSumS (epochTables lam mu psi c rho) rho (extantCount t) (fossilAgesL t)
    - ofNat (leafCount t - 1) * log (ofNat 2)

/-- **`logEpochFBDOriginAges`, computed without cancellation**: the log-density given the taxa,
their ages and the origin `T`, rates by epoch. -/
def logEpochFBDOriginAgesS (lam mu psi c : List α) (rho T : α) (t : HTree α ι) : α :=
  let E := epochTables lam mu psi c rho
  logEpochFBDTaxaS E rho t + sumL ((branchHeights t).map (logBDBranch E.bd))
    - logEpochPsiAt E rho (some T) (extantCount t) (fossilAgesL t) 1

/-- **`logEpochFBDRootAges`, computed without cancellation**: the log-density given the taxa, their
ages and the root age, the height of the root, a branching; rates by epoch. -/
def logEpochFBDRootAgesS (lam mu psi c : List α) (rho : α) (t : HTree α ι) : α :=
  let E := epochTables lam mu psi c rho
  logEpochFBDTaxaS E rho t + sumL ((branchHeights t).tail.map (logBDBranch E.bd))
    - logEpochPsiAt E rho (some (height t)) (extantCount t) (fossilAgesL t) 2

/-- **`logEpochFBDAges`, computed without cancellation**: the log-density given the taxa and their
ages, the origin integrated out, rates by epoch. -/
def logEpochFBDAgesS (lam mu psi c : List α) (rho : α) (t : HTree α ι) : α :=
  let E := epochTables lam mu psi c rho
  logEpochFBDTaxaS E rho t + sumL ((branchHeights t).map (logBDBranch E.bd))
    + logBDTail E.bd (height t) - logEpochSumS E rho (extantCount t) (fossilAgesL t)

end HTree
end PhyloLean
