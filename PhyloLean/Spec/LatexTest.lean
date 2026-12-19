import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Basic
import PhyloLean.Spec.Latex

/-!
# Tests of the LaTeX printer

`#display t` prints the statement `t` with the printer of `Spec/Latex.lean`, with no named
functions; `#guard_msgs` checks the output. The first two are the mistake that the printer exists
to rule out: a product of a constant followed by an exponential, and a product of the pair, are
printed differently, by the structure of the term.
-/

open Lean Elab Command Meta PhyloLean.Spec.Latex

/-- Print a statement as LaTeX. -/
elab "#display " t:term : command => liftTermElabM do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let d ← display { named := [] } (← instantiateMVars e)
  logInfo d.latex

/-- Print a statement as the Python expression of its right side. -/
elab "#display_py " t:term : command => liftTermElabM do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let d ← display { named := [] } (← instantiateMVars e)
  logInfo d.py

namespace PhyloLean.Spec.LatexTest

set_option linter.unusedVariables false

-- The exponential outside the product: the product is closed by parentheses.
/-- info: p = \left(\prod_{j = 0}^{n - 1} \frac{1}{\theta}\right) \, \exp\left(-\sum_{i = 0}^{n - 1} x_{i}\right) -/
#guard_msgs in
#display ∀ (θ : ℝ) (n : ℕ) (x : Fin n → ℝ) (p : ℝ),
  p = (∏ j : Fin n, 1 / θ) * Real.exp (-∑ i, x i)

-- The exponential inside the product.
/-- info: p = \prod_{j = 0}^{n - 1} \frac{1}{\theta} \, \exp\left(-x_{j}\right) -/
#guard_msgs in
#display ∀ (θ : ℝ) (n : ℕ) (x : Fin n → ℝ) (p : ℝ), p = ∏ j : Fin n, (1 / θ * Real.exp (-x j))

-- Explicit bounds, a binomial coefficient, a power with a compound exponent.
/-- info: p = \frac{1}{\theta^{n - 1}} \, \exp\left(-\frac{1}{\theta} \, \sum_{i = 0}^{m - 1} \binom{k_{i}}{2} \cdot \left(\tau_{i + 1} - \tau_{i}\right)\right) -/
#guard_msgs in
#display ∀ (θ : ℝ) (n m : ℕ) (k : ℕ → ℕ) (τ : ℕ → ℝ) (p : ℝ),
  p = 1 / θ ^ (n - 1) * Real.exp (-(1 / θ *
    ∑ i ∈ Finset.range m, ((k i).choose 2 : ℝ) * (τ (i + 1) - τ i)))

-- Bounds of `Fin (n - 1)`, `Icc` and `Ico`; a factorial; an index built with `Fin.mk`.
/-- info: p = \frac{2^{n - 1}}{\left(n - 1\right)!} \, \exp\left(-b \, x_{n - 2}\right) \, \prod_{j = 0}^{n - 2} b \, \exp\left(-b \, x_{j}\right) -/
#guard_msgs in
#display ∀ (b : ℝ) (n : ℕ) (hn : n - 2 < n - 1) (x : Fin (n - 1) → ℝ) (p : ENNReal),
  p = ENNReal.ofReal (2 ^ (n - 1) / ((n - 1).factorial : ℝ) * Real.exp (-(b * x ⟨n - 2, hn⟩)) *
    ∏ j, b * Real.exp (-(b * x j)))

/-- info: p = \left(\sum_{i = 1}^{n} a_{i}\right) + \sum_{i = 2}^{n - 1} a_{i} -/
#guard_msgs in
#display ∀ (n : ℕ) (a : ℕ → ℝ) (p : ℝ), p = (∑ i ∈ Finset.Icc 1 n, a i) + ∑ i ∈ Finset.Ico 2 n, a i

-- Parentheses: sums in products, differences, negations, powers, quotients.
/-- info: p = \left(a + b\right) \, c - \left(a - b\right) + \left(-\left(a + b\right)\right) + \frac{\left(a + b\right)^{2}}{c^{2}} - a \cdot \left(-b\right) -/
#guard_msgs in
#display ∀ (a b c : ℝ) (p : ℝ), p = (a + b) * c - (a - b) + -(a + b) + (a + b) ^ 2 / c ^ 2 - a * -b

-- A sum followed by a term, and a term followed by a sum.
/-- info: p = \left(\sum_{i = 0}^{n - 1} a_{i}\right) \, c + c \, \sum_{i = 0}^{n - 1} a_{i} -/
#guard_msgs in
#display ∀ (n : ℕ) (a : ℕ → ℝ) (c p : ℝ), p = (∑ i ∈ Finset.range n, a i) * c + c * ∑ i ∈ Finset.range n, a i

-- `(-a) * b`, cases, the positive part, an absolute value, a function of a real number.
/-- info: N\left(u\right) = \begin{cases} N_{0} & \text{if } u < 0 \\ N_{0} \, \exp\left(-g \cdot \left(u - t_{x}\right)^{+}\right) + \left|u\right| & \text{otherwise} \end{cases} -/
#guard_msgs in
#display ∀ (N₀ g u t_x : ℝ) (N : ℝ → ℝ),
  N u = if u < 0 then N₀ else N₀ * Real.exp (-g * max (u - t_x) 0) + |u|

-- An integral.
/-- info: F\left(b\right) = \int_{a}^{b} \frac{1}{F\left(u\right)} \, du -/
#guard_msgs in
#display ∀ (a b : ℝ) (F : ℝ → ℝ), F b = ∫ u in a..b, 1 / F u

-- The Python expression of a sum.
/-- info: sum((lambda V: ((V["τ"]((V["i"] + 1)) - V["τ"](V["i"]))))({**V, "i": _j}) for _j in range(0, V["m"])) -/
#guard_msgs in
#display_py ∀ (m : ℕ) (τ : ℕ → ℝ) (p : ℝ), p = ∑ i ∈ Finset.range m, (τ (i + 1) - τ i)

-- Counts: a filtered set's cardinality, over `Fin n` and with an `Iic` sum in the condition.
/-- info: c = \#\left\{j : x_{j} \le u\right\} + \#\left\{i : \sum_{l = 0}^{i} g_{l} \le m\right\} -/
#guard_msgs in
#display ∀ (n m c : ℕ) (x : Fin n → ℝ) (u : ℝ) (g : Fin n → ℕ),
  c = (Finset.univ.filter fun j => x j ≤ u).card +
    (Finset.univ.filter fun i => ∑ l ∈ Finset.Iic i, g l ≤ m).card

/-- info: sum(1 for _j in range(0, V["n"]) if (lambda V: (V["x"](V["j"]) <= V["u"]))({**V, "j": _j})) -/
#guard_msgs in
#display_py ∀ (n c : ℕ) (x : Fin n → ℝ) (u : ℝ),
  c = (Finset.univ.filter fun j => x j ≤ u).card

-- A head symbol that is not in the table is an error.
/-- error: phylospec display: no notation for the head symbol Real.sin (in Real.sin u) -/
#guard_msgs in
#display ∀ (u p : ℝ), p = Real.sin u

-- So is a function that is not a symbol.
/-- error: phylospec display: cannot print fun u => u -/
#guard_msgs in
#display ∀ (f : ℝ → ℝ), f = fun u => u

end PhyloLean.Spec.LatexTest
