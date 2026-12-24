import PhyloLean.Exec.FBDStable

/-!
# The fossilized birth-death density given the numbers of extant and fossil taxa, as a program

The fossilized birth-death law conditioned on the taxa, `m` of them extant and `k` fossils, the
fossil ages random and the origin integrated out (`fbdGivenTaxaLaw`): the law whose data are the
fossil ages as well as the tree. Its normaliser is

  `Z_{k,m} = ∫₀^∞ P_T(k fossils, m extant samples) dT = [z^k] β(z)^m / (λ m)`,  `β = 2λρ / D`

(`fbdFossNorm`, `tsum_fbdFossNorm`), a coefficient of a power series. It is computed here for any
removal probability `r`, by recurrences in which every term is nonnegative, each quantity kept by
its logarithm (`logSumExp`), so that nothing cancels and nothing overflows. With
`c₁ = √((λ - μ - ψ)² + 4λψ)` and `A₁ = ψ (1 - r)`:

* **The square root.** `D(z) = √P(z) - (λ - μ - ψ + A₁ z - 2λρ)`, and the coefficients of `√P`
  given by the recurrence of a square root are differences. They are taken instead from the
  probability `E(z)` that a lineage followed for ever leaves no extant sample, each fossil marked
  by `z`: the root `E = (λ + μ + ψ - A₁ z - √P(z)) / (2λ)` of
  `(λ + μ + ψ) E = λ E² + μ + ψ r z + A₁ z E`. With `E = E₀ + e₁ z + e₂ z² + ⋯`,

    `c₁ e₁ = ψ r + A₁ E₀`,  `c₁ e_j = λ ∑_{0 < i < j} e_i e_{j-i} + A₁ e_{j-1}`.

* **`D = D₀ (1 - T)`**, where `D₀ t₁ = 2 A₁ + 2λ e₁` and `D₀ t_j = 2λ e_j` for `j ≥ 2`.
* **The power.** `F = (1 - T)^{-m}` satisfies `(1 - T) F' = m T' F`:
  `j F_j = ∑_{0 < i ≤ j} (m i + j - i) t_i F_{j-i}`, `F₀ = 1`.

Then `Z_{k,m} = (2λρ / D₀)^m F_k / (λ m)`, at the cost `O(k²)` whatever `m`. When `ψ r + A₁ E₀ = 0`
(no removal and no extinction) every `e_j` is `0` and `T = t₁ z`; its logs are left out, as is the
term in `A₁` when `r = 1`.

**The density.** On labelled unoriented sampled-ancestor trees, with `n = k + m` samples, sampling
without removal (`r = 0`), `a` sampled ancestors and `Ḡ(h) = ∫_h^∞ g`:

  `2^{n-1} (ψ/2)^a ∏_{tips i} w(d_i) ∏_{branchings j} λ g(x_j) · Ḡ(x_top) / (k! m! Z_{k,m})`,

the product that `logFBDAges` has, over another normaliser. It is a density in the tree and the
fossil ages jointly.

| Program | Value |
|---|---|
| `buildLogs next n` | the array `x₀, …, x_{n-1}`, `x_i = next [x₀, …, x_{i-1}]` |
| `fossE0`, `fossE1c`, `fossD0` | `E₀`, `c₁ e₁`, `D₀` |
| `logExtCoefs`, `logTCoefs`, `logPowCoefs` | the logs of `e₁, e₂, …`, of `t₁, t₂, …` and of `F₀, F₁, …` |
| `logFossNorm λ μ ψ ρ r k m` | **`log Z_{k,m}`** |
| `logFBDTaxaNorm` | `log (k! m! Z_{k,m} / 2^{n-1})`, the normaliser of the product of the tree's factors |
| `logFBDTaxaDens` | **the log-density** |

`Exec/FBDTaxaCountCorrect` proves over the real numbers that `logFossNorm` is `log Z_{k,m}`, and
`Exec/FBDTaxaCountTreeCorrect` that `logFBDTaxaDens` is the log of the density of `fbdGivenTaxaLaw`.
-/

namespace PhyloLean

namespace HTree

open ExpLog

variable {α ι : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [OfNat α 0] [OfNat α 1] [ExpLog α]

/-- The array `x₀, …, x_{n-1}` in which `x_i` is `next` of the entries before it. -/
def buildLogs (next : Array α → α) : Nat → Array α
  | 0 => #[]
  | n + 1 =>
    let a := buildLogs next n
    a.push (next a)

/-- `E₀ = 2μ / (λ + μ + ψ + c₁)`: the probability that a lineage followed for ever leaves neither
a fossil nor an extant sample. -/
def fossE0 (lam mu psi : α) : α := ofNat 2 * mu / (lam + mu + psi + fbdC1 lam mu psi)

/-- `c₁ e₁ = ψ r + ψ (1 - r) E₀`. -/
def fossE1c (lam mu psi r : α) : α := psi * r + psi * (1 - r) * fossE0 lam mu psi

/-- `D₀ = c₁ - (λ - μ - ψ) + 2λρ`, the difference as `4λψ / (c₁ + (λ - μ - ψ))` when it would
cancel. -/
def fossD0 (lam mu psi rho : α) : α :=
  (if ble 0 (lam - mu - psi) then ofNat 4 * lam * psi / (fbdC1 lam mu psi + (lam - mu - psi))
    else fbdC1 lam mu psi - (lam - mu - psi)) + ofNat 2 * lam * rho

/-- `log e_{n+1}` from the logs `a` of `e₁, …, e_n`. -/
def logExtNext (lam mu psi r : α) (a : Array α) : α :=
  (if a.size = 0 then log (fossE1c lam mu psi r)
    else logSumExp (((List.range a.size).map fun i =>
        log lam + a.getD i 0 + a.getD (a.size - 1 - i) 0)
      ++ (if ble (psi * (1 - r)) 0 then []
        else [log (psi * (1 - r)) + a.getD (a.size - 1) 0]))) - log (fbdC1 lam mu psi)

/-- The logs of `e₁, …, e_k`. -/
def logExtCoefs (lam mu psi r : α) (k : Nat) : Array α := buildLogs (logExtNext lam mu psi r) k

/-- The logs of `t₁, …, t_k`; of `t₁` only, when the others are `0`. -/
def logTCoefs (lam mu psi rho r : α) (k : Nat) : Array α :=
  if ble (fossE1c lam mu psi r) 0 then
    #[log (ofNat 2 * (psi * (1 - r))) - log (fossD0 lam mu psi rho)]
  else
    let e := logExtCoefs lam mu psi r k
    ((List.range k).map fun i =>
      (if i = 0 then
          log (ofNat 2 * (psi * (1 - r))
            + ofNat 2 * lam * (fossE1c lam mu psi r / fbdC1 lam mu psi))
        else log (ofNat 2 * lam) + e.getD i 0) - log (fossD0 lam mu psi rho)).toArray

/-- `log F_j` from the logs `a` of `F₀, …, F_{j-1}` and the logs `t` of `t₁, t₂, …`. -/
def logPowNext (t : Array α) (m : Nat) (a : Array α) : α :=
  if a.size = 0 then 0
  else logSumExp ((List.range (min a.size t.size)).map fun i =>
      log (ofNat (m * (i + 1) + (a.size - 1 - i))) + t.getD i 0 + a.getD (a.size - 1 - i) 0)
    - log (ofNat a.size)

/-- The logs of `F₀, …, F_k`, the coefficients of `(1 - T)^{-m}`. -/
def logPowCoefs (t : Array α) (m k : Nat) : Array α := buildLogs (logPowNext t m) (k + 1)

/-- **`log Z_{k,m}`**, `Z_{k,m} = ∫₀^∞ P_T(k fossils, m extant samples) dT` (`fbdFossNorm`), for
`m ≥ 1`. -/
def logFossNorm (lam mu psi rho r : α) (k m : Nat) : α :=
  ofNat m * (log (ofNat 2 * lam * rho) - log (fossD0 lam mu psi rho))
    + (logPowCoefs (logTCoefs lam mu psi rho r k) m k).getD k 0 - log (lam * ofNat m)

/-- The number of fossils. -/
def fossilCountL (t : HTree α ι) : Nat := leafCount t - extantCount t

/-- **`log` of the normaliser given the numbers of extant and fossil taxa**, the origin integrated
out: `k! m! Z_{k,m} / 2^{n-1}`, the integral over the fossil ages of the masses of the labelled
unoriented trees with those ages (`fbdAgesMeasure`). -/
def logFBDTaxaNorm (lam mu psi rho : α) (t : HTree α ι) : α :=
  logFact (fossilCountL t) + logFact (extantCount t)
    + logFossNorm lam mu psi rho 0 (fossilCountL t) (extantCount t)
    - ofNat (leafCount t - 1) * log (ofNat 2)

/-- **`log` of the fossilized birth-death density given the extant and the fossil taxa, the fossil
ages random**, the origin integrated out under the improper uniform prior (`fbdGivenTaxaLaw`), on
labelled unoriented sampled-ancestor trees and the fossil ages:
`2^{n-1} (ψ/2)^a ∏ w(d_i) ∏_j λ g(x_j) · Ḡ(x_top) / (k! m! Z_{k,m})`. -/
def logFBDTaxaDens (lam mu psi rho : α) (t : HTree α ι) : α :=
  logFBDTaxa lam mu psi rho t + logBranchings lam mu psi rho (branchHeights t)
    + log (fbdGTail lam mu psi rho (height t))
    - (logFact (fossilCountL t) + logFact (extantCount t)
      + logFossNorm lam mu psi rho 0 (fossilCountL t) (extantCount t))

end HTree

end PhyloLean
