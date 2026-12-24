import PhyloLean.Exec.FBD

/-!
# The fossilized birth-death normalisers given the ages, for trees of any size

`Exec/FBD` keeps the polynomial `Ψ` of the ages by its coefficients in `y` and takes its value, or
that of a derivative, at `u(X)`: a sum of terms of alternating sign, which in floating point is
lost to cancellation beyond about ten taxa. Here the same numbers are computed without
subtraction.

`Ψ` is expanded about the point `c = u(X)` where it is wanted (`X` the origin, the root age, or
`∞`): `Ψ(c + y') = ∑ a_j y'^j`. In `y'` a fossil at the age `s` acts as

  `Ψ ↦ (y' + δ) (ψ + w δ + w y') Ψ'`,  `δ = u(X) - u(s) = λ (Ḡ(s) - Ḡ(X)) > 0`,

so `a_j ↦ e₀ (j + 1) a_{j+1} + e₁ j a_j + e₂ (j - 1) a_{j-1}` with `e₀ = δ (ψ + w δ)`,
`e₁ = ψ + 2 w δ`, `e₂ = w`, all positive: every coefficient is positive and nothing cancels. At
`μ = 0`, `ρ = 1` every lineage leaves a sample and `w = 0`: the last term is left out, the degree of
`Ψ` stays `m`, and the coefficients of order up to `m` are positive (`stableStepL0`). The
coefficients are kept by their logarithms (`logSumExp`), so nothing overflows either, and only
those of order at most `k - i + 2` are kept after `i` of the `k` fossils, the derivative lowering
the order by one at each: `Ψ(c)`, `Ψ'(c)` and `Ψ''(c)` are `a_0`, `a_1` and `2 a_2` at the end.
The cost is `O(k (k + m))` for `m` samples at the present.

| Program | Value |
|---|---|
| `logSumExp xs` | `log ∑ exp x` |
| `stableInit`, `stableStepL`, `stableStepL0`, `stableStep`, `stableCoefs` | the logs of the coefficients of `Ψ` about `c` |
| `logPsiAt λ μ ψ ρ gX m L e` | `log Ψ^{(e)}(c)`, `e ≤ 2`, `c = λ (Ḡ(0) - gX)` |
| `logFBDOriginNormS`, `logFBDRootNormS`, `logFBDAgesNormS` | the normalisers of `Exec/FBD` |
| `logFBDOriginAgesS`, `logFBDRootAgesS`, `logFBDAgesS` | the densities of `Exec/FBD` |

`Exec/FBDStableCorrect` proves that over the real numbers these are the programs of `Exec/FBD`.
-/

namespace PhyloLean

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-- The largest of `x` and the entries of `xs`. -/
def maxL (x : α) (xs : List α) : α := xs.foldl (fun a b => if ble a b then b else a) x

/-- `log ∑ exp x` over the list, the largest entry taken out of the sum; `0` on the empty list. -/
def logSumExp : List α → α
  | [] => 0
  | x :: xs =>
    let M := maxL x xs
    M + log (sumL ((x :: xs).map fun y => exp (y - M)))

/-- The logs of the coefficients of `(m - 1)! (4ρ)^m (c + y')^m` of order below `W`:
`log (m - 1)! + m log (4ρ) + log C(m, j) + (m - j) log c`. -/
def stableInit (rho c : α) (m W : Nat) : List α :=
  (List.range (min (m + 1) W)).map fun j =>
    logFact (m - 1) + ofNat m * log (ofNat 4 * rho)
      + (logFact m - logFact j - logFact (m - j)) + ofNat (m - j) * log c

/-- One fossil, on the logs `l` of the coefficients, keeping the orders below `W - 1`:
`a_j ↦ e₀ (j + 1) a_{j+1} + e₁ j a_j + e₂ (j - 1) a_{j-1}`, a term left out when its coefficient
is not in the list or its factor is `0`. The factors `e₀`, `e₁`, `e₂` are positive. -/
def stableStepL (le0 le1 le2 : α) (W : Nat) (l : List α) : List α :=
  let a := l.toArray
  (List.range (min (l.length + 1) (W - 1))).map fun j =>
    logSumExp
      ((if j + 1 < l.length then [le0 + log (ofNat (j + 1)) + a.getD (j + 1) 0] else [])
        ++ ((if 1 ≤ j ∧ j < l.length then [le1 + log (ofNat j) + a.getD j 0] else [])
        ++ (if 2 ≤ j ∧ j - 1 < l.length then [le2 + log (ofNat (j - 1)) + a.getD (j - 1) 0]
            else [])))

/-- One fossil whose tip has factor `w = 0`, so `e₂ = 0`: `a_j ↦ e₀ (j + 1) a_{j+1} + e₁ j a_j`.
The degree does not rise, so the list does not grow, and each of its orders has a term. -/
def stableStepL0 (le0 le1 : α) (W : Nat) (l : List α) : List α :=
  let a := l.toArray
  (List.range (min l.length (W - 1))).map fun j =>
    logSumExp
      ((if j + 1 < l.length then [le0 + log (ofNat (j + 1)) + a.getD (j + 1) 0] else [])
        ++ (if 1 ≤ j ∧ j < l.length then [le1 + log (ofNat j) + a.getD j 0] else []))

/-- One fossil at the age `s`, about `c = λ (Ḡ(0) - gX)`: `δ = λ (Ḡ(s) - gX)`, `w` the factor of
a fossil tip, which is `0` for `μ = 0`, `ρ = 1`; there rounding can also leave it below `0`, and it
is taken as `0`. The state is the logs of the coefficients and the number of orders kept. -/
def stableStep (lam mu psi rho gX : α) (st : List α × Nat) (s : α) : List α × Nat :=
  let δ := lam * (fbdGTail lam mu psi rho s - gX)
  let w := fbdTip lam mu psi rho s
  (if ble w 0 then stableStepL0 (log (δ * psi)) (log psi) st.2 st.1
    else stableStepL (log (δ * (psi + w * δ))) (log (psi + ofNat 2 * (w * δ))) (log w) st.2 st.1,
    st.2 - 1)

/-- The logs of the coefficients of order `0`, `1`, `2` of `Ψ` about `c = λ (Ḡ(0) - gX)`, after
the fossil ages `L`, youngest first, from `m` samples at the present. -/
def stableCoefs (lam mu psi rho gX : α) (m : Nat) (L : List α) : List α :=
  (L.foldl (stableStep lam mu psi rho gX)
    (stableInit rho (lam * (fbdGTail lam mu psi rho 0 - gX)) m (L.length + 3),
      L.length + 3)).1

/-- **`log Ψ^{(e)}(c)`**, `c = λ (Ḡ(0) - gX)`, for `e ≤ 2`: `log e!` and the log of the
coefficient of order `e`. For `μ = 0`, `ρ = 1` the degree of `Ψ` is `m`, and the value is meaningful
for `e ≤ m` only: beyond, `Ψ^{(e)} = 0` has no log. -/
def logPsiAt (lam mu psi rho gX : α) (m : Nat) (L : List α) (e : Nat) : α :=
  logFact e + (stableCoefs lam mu psi rho gX m L).getD e 0

/-- `log Ψ^{(e)}(u(X))` for the ages of the tree, `gX = Ḡ(X)`. -/
def logTreePsiAt (lam mu psi rho gX : α) (t : HTree α ι) (e : Nat) : α :=
  logPsiAt lam mu psi rho gX (extantCount t) (fossilAgesL t) e

/-- `logFBDOriginNorm`, computed without cancellation. -/
def logFBDOriginNormS (lam mu psi rho T : α) (t : HTree α ι) : α :=
  log (fbdG lam mu psi rho T) + logTreePsiAt lam mu psi rho (fbdGTail lam mu psi rho T) t 1
    - ofNat (leafCount t - 1) * log (ofNat 2)

/-- `logFBDRootNorm`, computed without cancellation. -/
def logFBDRootNormS (lam mu psi rho : α) (t : HTree α ι) : α :=
  logTreePsiAt lam mu psi rho (fbdGTail lam mu psi rho (height t)) t 2
    - ofNat (leafCount t - 1) * log (ofNat 2)

/-- `logFBDAgesNorm`, computed without cancellation. -/
def logFBDAgesNormS (lam mu psi rho : α) (t : HTree α ι) : α :=
  logTreePsiAt lam mu psi rho 0 t 0 - log lam - ofNat (leafCount t - 1) * log (ofNat 2)

/-- `logFBDOriginAges`, computed without cancellation. -/
def logFBDOriginAgesS (lam mu psi rho T : α) (t : HTree α ι) : α :=
  logFBDTaxa lam mu psi rho t + logBranchings lam mu psi rho (branchHeights t)
    - logTreePsiAt lam mu psi rho (fbdGTail lam mu psi rho T) t 1

/-- `logFBDRootAges`, computed without cancellation. -/
def logFBDRootAgesS (lam mu psi rho : α) (t : HTree α ι) : α :=
  logFBDTaxa lam mu psi rho t + logBranchings lam mu psi rho (branchHeights t).tail
    - logTreePsiAt lam mu psi rho (fbdGTail lam mu psi rho (height t)) t 2

/-- `logFBDAges`, computed without cancellation. -/
def logFBDAgesS (lam mu psi rho : α) (t : HTree α ι) : α :=
  logFBDTaxa lam mu psi rho t + logBranchings lam mu psi rho (branchHeights t)
    + log (lam * fbdGTail lam mu psi rho (height t))
    - logTreePsiAt lam mu psi rho 0 t 0

end HTree

end PhyloLean
