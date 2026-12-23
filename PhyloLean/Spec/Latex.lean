import Lean

/-!
# A LaTeX printer for the statements of the display theorems

`@[phylospec_display binding]` (`Spec/Attr.lean`) tags a proved theorem that states the density of
a binding in textbook form. The formula on the site is **generated from the statement of that
theorem** by the printer of this file: nobody writes the LaTeX. The printer walks the term and
knows a small table of notations, listed here in full; **it fails on any head symbol that is not in
the table**, so a statement it cannot print faithfully is an error of `lake exe phylospec-map`
rather than an unreadable or wrong formula. Parentheses come from the structure of the term.

Only Lean is imported (Mathlib's constants are named, not referenced), so the exporter can link it.

## The table

| Term | Printed |
|---|---|
| numerals | themselves |
| `a + b`, `a - b`, `-a` | the same; a left operand that ends in the open body of a `∑`/`∏` is parenthesised, as is a right operand that is a sum or a negation, and the operand of `-a` when it is a sum or a negation |
| `a * b` | juxtaposed (`\cdot` before a digit or a parenthesis); `(-a) * b` is written `-a b`; a factor that is a sum or a negation is parenthesised, and a `∑`/`∏` that is not the last factor is parenthesised, so that what follows it is not read as part of its body |
| `a / b`, `a⁻¹` | `\frac{a}{b}`, `\frac{1}{a}` |
| `a ^ b` | `a^{b}`, the base parenthesised unless it is a symbol or an application `f(x)` |
| `Real.exp`, `Real.log`, `Real.sqrt`, `abs` | `\exp(…)`, `\log(…)`, `\sqrt{…}`, `|…|` |
| `Real.Gamma`, `Real.pi`, `true`, `false` | `\Gamma(…)`, `\pi`, `\mathrm{true}`, `\mathrm{false}` |
| `Matrix.det M`, `invEntry M i j` | `\det M`, `(M^{-1})_{i j}` |
| `max a 0`; `max a b`, `min a b` | `(a)^{+}`; `\max(a, b)`, `\min(a, b)` |
| `Nat.choose n k`, `Nat.factorial n` | `\binom{n}{k}`, `n!` |
| `∑ j ∈ s, f j`, `∏ j ∈ s, f j` | `\sum`/`\prod` with the binder's name and **explicit bounds**: `Finset.univ` on `Fin n` and `Finset.range n` are `j = 0, …, n - 1`; `Finset.Icc a b` is `j = a, …, b`; `Finset.Ico a b` is `j = a, …, b - 1`; `Finset.Iic b` is `j = 0, …, b`; `Finset.univ` on a type variable `α` is `j ∈ α`. The body is parenthesised when it is a sum or a negation |
| `#{a ∈ s \| P a}` (`Finset.card` of `Finset.filter`) | `\#\{a : P\}`, the domain `s` read as the bounds of a sum |
| `#s`, `insert a s`, `s ∪ t`, `s.image f` | `\#s`, `\{a\} \cup s`, `s \cup t`, `\{f(k) : k ∈ s\}` (over a whole type, `\{s_a : a ∈ ι\}` or `\{x_j : j = 0, …, n - 2\}`) |
| `s.filter P`, `(s.filter P).image f` | `\{a : P\}`, `\{f(a) : P\}`, the domain `s` not shown when it is a whole type |
| `(s.sort (· ≤ ·)).getD i d` | `\mathrm{sort}(s)_i`, the `i`-th smallest element |
| `∫⁻ t, f t ∂μ` | `\int f(t) \, \mathrm{d}μ(t)`, not evaluated in Python |
| `∫ u in a..b, f u` | `\int_{a}^{b} f \, du` |
| `if c then a else b` | `cases`; `c` built from `<`, `≤`, `=`, `≠`, `∈`, `∧`, `∨`, `¬` |
| `a = b` (the statement) | `a = b` |
| casts and coercions: `Nat.cast`, `Int.cast`, `ENNReal.ofReal`, `Real.toNNReal`, `NNReal.toReal`, `ENNReal.ofNNReal`, `Subtype.val`, `Subtype.mk`, `Fin.val`, `Fin.castSucc`; `TimeTree.mk o _`, the time-tree of an oriented tree `o` | dropped |
| `∑ k ∈ s.erase a` | `∑_{k ≠ a}` |
| `Fin.mk a _`, `Fin.succ i`, `Fin.last n` | `a`, `i + 1`, `n` |
| `if h : p then a else b`, `s.image f`, `∑' i, f i` | a `cases` (the proof `h` not shown), `\{f(x) : x ∈ s\}`, `\sum_{i=0}^{\infty}` |
| `(a, b)` | `a, b` |
| `Fintype.card α`, `α` a type variable | `n` for the taxa `ι`, `K` for any other (the states) |
| a local variable | its name: Greek letters as commands, trailing digits and `_x` as subscripts, a name of several letters upright |
| a local function applied, `f a` | `f(a)` when the argument is a real number (`ℝ`, `ℝ≥0`, `ℝ≥0∞`), `f_{a}` otherwise (an index) |
| `PSDistribution.dens D a t` | `p(t \mid a)` |
| a constant of the caller's list of named functions | its symbol, each explicit argument hidden, a subscript, or in parentheses, as the list says |

Anything else, a projection of a product or a bare `fun` included, is an error.

## The second output

With the LaTeX the printer writes the same term as a Python expression, from the same walk:
`V["x"]` for a local variable, `F["name"](…)` for a named function with the arguments it shows,
`sum(… for j in range(a, b))` for a sum. `scripts/check-phylospec-display.py` evaluates it at the
reference cases and compares with the executable log-density: a smoke test of the scoping and the
ranges of what is displayed, not the guarantee, which is the theorem.
-/

open Lean Meta

namespace PhyloLean.Spec.Latex

/-- How an explicit argument of a named function is shown. -/
inductive ArgStyle where
  /-- Not shown. -/
  | hide
  /-- A subscript. -/
  | sub
  /-- In parentheses. -/
  | arg
  /-- In parentheses, after a bar. -/
  | cond
  /-- In parentheses, after a semicolon: a parameter written out (`p_0(t; λ, μ, ψ, ρ)`). -/
  | param
  deriving Inhabited, BEq, Repr

/-- The notation of a named function: its symbol in LaTeX, its name in the Python output, and how
each of its explicit arguments is shown. -/
structure Notation where
  tex : String
  py : String
  args : Array ArgStyle
  deriving Inhabited, Repr

/-- A printed term. `prec`: `0` a relation or a tuple, `5` cases, `10` a sum, `20` a negation,
`25` a big operator, `30` a product, `40` a power, `90` `\exp(…)` and the like, `95` a factorial,
`100` a symbol, an application or a delimited term. `opn`: it ends in the body of a big operator,
so what is written after it would be read as part of that body. -/
structure Out where
  tex : String
  py : String
  prec : Nat
  opn : Bool := false
  deriving Inhabited

def Out.paren (o : Out) : Out :=
  { tex := "\\left(" ++ o.tex ++ "\\right)", py := "(" ++ o.py ++ ")", prec := 100 }

/-- Parenthesise below the precedence `p`, or when the term is open on the right and `closed` is
asked. -/
def Out.atLeast (o : Out) (p : Nat) (closed : Bool := false) : Out :=
  if o.prec < p || (closed && o.opn) then o.paren else o

private def greek : List (Char × String) := [
  ('α', "\\alpha"), ('β', "\\beta"), ('γ', "\\gamma"), ('δ', "\\delta"), ('ε', "\\varepsilon"),
  ('ζ', "\\zeta"), ('η', "\\eta"), ('θ', "\\theta"), ('ι', "\\iota"), ('κ', "\\kappa"),
  ('λ', "\\lambda"), ('μ', "\\mu"), ('ν', "\\nu"), ('ξ', "\\xi"), ('π', "\\pi"), ('ρ', "\\rho"),
  ('σ', "\\sigma"), ('τ', "\\tau"), ('υ', "\\upsilon"), ('φ', "\\varphi"), ('χ', "\\chi"),
  ('ψ', "\\psi"), ('ω', "\\omega"), ('Γ', "\\Gamma"), ('Δ', "\\Delta"), ('Θ', "\\Theta"),
  ('Λ', "\\Lambda"), ('Ξ', "\\Xi"), ('Π', "\\Pi"), ('Σ', "\\Sigma"), ('Φ', "\\Phi"),
  ('Ψ', "\\Psi"), ('Ω', "\\Omega")]

private def subDigits : List (Char × Char) := [
  ('₀', '0'), ('₁', '1'), ('₂', '2'), ('₃', '3'), ('₄', '4'), ('₅', '5'), ('₆', '6'), ('₇', '7'),
  ('₈', '8'), ('₉', '9')]

/-- The symbol of a local variable: `θ` is `\theta`, `N₀` and `N0` are `N_{0}`, `N_A` is `N_{A}`,
`rate` is `\mathrm{rate}`. -/
def symbolTex (name : String) : String :=
  let cs := name.toList.map fun c => (subDigits.lookup c).getD c
  let (base, rest) := match cs.span (· != '_') with
    | (b, _ :: r) => (b, r)
    | (b, []) =>
      let digits := (b.reverse.takeWhile Char.isDigit).reverse
      if digits.length < b.length then (b.take (b.length - digits.length), digits) else (b, [])
  let (base, primes) := (base.filter (· != '\''), base.filter (· == '\''))
  let letter (c : Char) : String := (greek.lookup c).getD (String.singleton c)
  let b := match base with
    | [c] => letter c
    | cs => if cs.all (fun c => (greek.lookup c).isSome) then String.join (cs.map letter)
      else "\\mathrm{" ++ String.ofList cs ++ "}"
  let subTex := String.join (rest.map letter)
  b ++ String.ofList primes ++ (if rest.isEmpty then "" else "_{" ++ subTex ++ "}")

private def pyStr (s : String) : String := "\"" ++ s ++ "\""

/-- A numeral. -/
def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => match e.getAppFnArgs with
    | (`OfNat.ofNat, #[_, .lit (.natVal n), _]) => some n
    | _ => none

private def num (n : Nat) : Out := { tex := toString n, py := toString n, prec := 100 }

/-- The casts and coercions that are dropped: the constant and the position of the value. -/
private def casts : List (Name × Nat × Nat) := [
  (`Nat.cast, 3, 2), (`NatCast.natCast, 3, 2), (`Int.cast, 3, 2), (`IntCast.intCast, 3, 2),
  (`Int.ofNat, 1, 0), (`ENNReal.ofReal, 1, 0), (`Real.toNNReal, 1, 0), (`NNReal.toReal, 1, 0),
  (`ENNReal.ofNNReal, 1, 0), (`Subtype.val, 3, 2), (`Subtype.mk, 4, 2), (`Fin.val, 2, 1), (`PhyloLean.TimeTree.mk, 4, 2),
  (`Fin.castSucc, 2, 1)]

private def startsDelim (s : String) : Bool :=
  s.startsWith "\\left(" || (s.toList.head?.map Char.isDigit).getD false

private def mulOut (a b : Out) : Out :=
  let a := a.atLeast 30 (closed := true)
  let b := b.atLeast 25
  { tex := a.tex ++ (if startsDelim b.tex then " \\cdot " else " \\, ") ++ b.tex,
    py := "(" ++ a.py ++ " * " ++ b.py ++ ")", prec := 30, opn := b.opn }

private def addOut (op : String) (a b : Out) : Out :=
  let a := a.atLeast 10 (closed := true)
  let b := b.atLeast 25
  { tex := a.tex ++ " " ++ op ++ " " ++ b.tex, py := "(" ++ a.py ++ " " ++ op ++ " " ++ b.py ++ ")",
    prec := 10, opn := b.opn }

/-- A base that can carry a superscript as it is. -/
private def tight (o : Out) : Bool :=
  o.prec == 100 && !o.tex.startsWith "\\frac" && !o.tex.startsWith "\\binom" &&
    !o.tex.startsWith "\\begin" && !o.tex.contains '^'

structure Config where
  /-- The named functions the formula may mention. -/
  named : List (Name × Notation)

/-- The explicit arguments among `args`, by the binders of the constant's type. -/
private def explicitArgs (c : Name) (args : Array Expr) : MetaM (Array Expr) := do
  let mut ty := (← getConstInfo c).type
  let mut out := #[]
  for a in args do
    match ty with
    | .forallE _ _ b bi =>
      if bi.isExplicit then out := out.push a
      ty := b
    | _ => out := out.push a
  return out

mutual

/-- `e - 1` for an upper bound, with the numerals combined: `n - 1 - 1` is `n - 2`. -/
partial def predOut (cfg : Config) (e : Expr) : MetaM Out := do
  let o ← go cfg e
  let py := "(" ++ o.py ++ " - 1)"
  if let some k := natLit? e then
    if k ≥ 1 then return { num (k - 1) with py }
  match e.consumeMData.getAppFnArgs with
  | (`HSub.hSub, #[_, _, _, _, a, c]) =>
    if let some k := natLit? c then
      let a := (← go cfg a).atLeast 10 (closed := true)
      return { tex := a.tex ++ " - " ++ toString (k + 1), py, prec := 10 }
  | (`HAdd.hAdd, #[_, _, _, _, a, c]) =>
    if let some k := natLit? c then
      if k == 1 then return { (← go cfg a) with py }
      if k ≥ 2 then
        let a := (← go cfg a).atLeast 10 (closed := true)
        return { tex := a.tex ++ " + " ++ toString (k - 1), py, prec := 10 }
  | _ => pure ()
  let o := o.atLeast 10 (closed := true)
  return { tex := o.tex ++ " - 1", py, prec := 10 }

/-- The binder and the range of a big operator: `j=a` and `b` for the LaTeX, the Python range. -/
partial def rangeOut (cfg : Config) (s : Expr) (j : Out) : MetaM (String × String × String) := do
  let fromTo (a b : Out) (pyHi : String) : String × String × String :=
    (j.tex ++ " = " ++ a.tex, b.tex, "range(" ++ a.py ++ ", " ++ pyHi ++ ")")
  match s.consumeMData.getAppFnArgs with
  | (`Finset.univ, #[α, _]) =>
    let α' ← whnfR α
    match α'.getAppFnArgs with
    | (`Fin, #[n]) => return fromTo (num 0) (← predOut cfg n) (← go cfg n).py
    | _ =>
      if α.isFVar then
        let a ← go cfg α
        return (j.tex ++ " \\in " ++ a.tex, "", a.py)
      throwError "phylospec display: a sum or product over the type {α}"
  | (`Finset.range, #[n]) => return fromTo (num 0) (← predOut cfg n) (← go cfg n).py
  | (`Finset.erase, #[_, _, s', a]) =>
    -- `∑ k ∈ s.erase a`: `∑_{k ≠ a}`, over the values of `s` other than `a`
    let (_, _, py) ← rangeOut cfg s' j
    let a ← go cfg a
    return (j.tex ++ " \\neq " ++ a.tex, "", "[_e for _e in " ++ py ++ " if _e != " ++ a.py ++ "]")
  | (`Finset.Icc, #[_, _, _, a, b]) =>
    let b' ← go cfg b
    return fromTo (← go cfg a) b' ("(" ++ b'.py ++ " + 1)")
  | (`Finset.Ico, #[_, _, _, a, b]) => return fromTo (← go cfg a) (← predOut cfg b) (← go cfg b).py
  | (`Finset.Iic, args) =>
    let b' ← go cfg args.back!
    return fromTo (num 0) b' ("(" ++ b'.py ++ " + 1)")
  | _ => throwError "phylospec display: a sum or product over {s}"

partial def bigOp (cfg : Config) (tex py : String) (s f : Expr) : MetaM Out := do
  let f ← whnfR f
  unless f.isLambda do throwError "phylospec display: the body of a big operator is not a fun: {f}"
  lambdaBoundedTelescope f 1 fun js body => do
    let j ← go cfg js[0]!
    let (lo, hi, pyRange) ← rangeOut cfg s j
    let b := (← go cfg body).atLeast 25
    let jn := (← js[0]!.fvarId!.getUserName).eraseMacroScopes.toString
    return {
      tex := tex ++ "_{" ++ lo ++ "}" ++ (if hi.isEmpty then "" else "^{" ++ hi ++ "}") ++
        " " ++ b.tex,
      py := py ++ "((lambda V: " ++ b.py ++ ")({**V, " ++ pyStr jn ++ ": _j}) for _j in " ++
        pyRange ++ ")",
      prec := 25, opn := true }

partial def propOut (cfg : Config) (e : Expr) : MetaM Out := do
  let rel (tex py : String) (a b : Expr) : MetaM Out := do
    let a ← go cfg a
    let b ← go cfg b
    return {
      tex := a.tex ++ " " ++ tex ++ " " ++ b.tex,
      py := "(" ++ a.py ++ " " ++ py ++ " " ++ b.py ++ ")", prec := 0 }
  let conn (tex py : String) (p q : Expr) : MetaM Out := do
    let p ← propOut cfg p
    let q ← propOut cfg q
    return {
      tex := p.tex ++ " " ++ tex ++ " " ++ q.tex,
      py := "(" ++ p.py ++ " " ++ py ++ " " ++ q.py ++ ")", prec := 0 }
  match e.consumeMData.getAppFnArgs with
  | (`LT.lt, #[_, _, a, b]) => rel "<" "<" a b
  | (`LE.le, #[_, _, a, b]) => rel "\\le" "<=" a b
  | (`GT.gt, #[_, _, a, b]) => rel ">" ">" a b
  | (`GE.ge, #[_, _, a, b]) => rel "\\ge" ">=" a b
  | (`Eq, #[_, a, b]) => rel "=" "==" a b
  | (`Ne, #[_, a, b]) => rel "\\ne" "!=" a b
  | (`Membership.mem, #[_, _, _, c, a]) =>
    match c.consumeMData.getAppFnArgs, a.consumeMData.getAppFnArgs with
    | (`PhyloLean.posIncr, _), (`PhyloLean.rootHeights, hs) =>
      -- the heights `y`, then the root at `R`, positive and increasing
      let R ← go cfg hs[hs.size - 2]!
      let y ← go cfg hs.back!
      return { tex := "0 < " ++ y.tex ++ "_{0} < \\cdots < " ++ y.tex ++ "_{n - 3} < " ++ R.tex,
               py := "F[\"posIncrRoot\"](" ++ y.py ++ ", " ++ R.py ++ ")", prec := 0 }
    | (`PhyloLean.posIncr, #[k]), _ =>
      -- a vector of `k` heights, positive and increasing: `0 < y_0 < ⋯ < y_{k-1}`
      let y ← go cfg a
      let last ← predOut cfg k
      return { tex := "0 < " ++ y.tex ++ "_{0} < \\cdots < " ++ y.tex ++ "_{" ++ last.tex ++ "}",
               py := "F[\"posIncr\"](" ++ y.py ++ ")", prec := 0 }
    | _, _ => rel "\\in" "in" a c
  | (`Exists, #[_, p]) =>
    -- `∃ j, P j`: `P_j for some j`
    let p ← whnfR p
    unless p.isLambda do throwError "phylospec display: an existential over {p}"
    lambdaBoundedTelescope p 1 fun js body => do
      let b ← propOut cfg body
      let jo ← go cfg js[0]!
      return { tex := b.tex ++ " \\text{ for some } " ++ jo.tex,
               py := "F[\"exists\"](" ++ b.py ++ ")", prec := 0 }
  | (`And, #[p, q]) =>
    -- `a < b ∧ b < c` (or `≤`) as the chain `a < b < c`
    let cmp (e : Expr) : Option (String × Expr × Expr) := match e.consumeMData.getAppFnArgs with
      | (`LT.lt, #[_, _, a, b]) => some ("<", a, b)
      | (`LE.le, #[_, _, a, b]) => some ("\\le", a, b)
      | _ => none
    match cmp p, cmp q with
    | some (r1, a, b), some (r2, b', c) =>
      if b == b' then
        let a ← go cfg a
        let b ← go cfg b
        let c ← go cfg c
        return { tex := a.tex ++ " " ++ r1 ++ " " ++ b.tex ++ " " ++ r2 ++ " " ++ c.tex,
                 py := "(" ++ a.py ++ " " ++ (if r1 == "<" then "<" else "<=") ++ " " ++ b.py ++
                   " " ++ (if r2 == "<" then "<" else "<=") ++ " " ++ c.py ++ ")", prec := 0 }
      else conn "\\text{ and }" "and" p q
    | _, _ => conn "\\text{ and }" "and" p q
  | (`Or, #[p, q]) => conn "\\text{ or }" "or" p q
  | (`Not, #[p]) =>
    let p ← propOut cfg p
    return { tex := "\\text{not } " ++ p.paren.tex, py := "(not " ++ p.py ++ ")", prec := 0 }
  | (`StrictMono, #[_, _, _, _, f]) =>
    -- a vector of heights in increasing order: `y_0 < y_1 < ⋯`
    let f ← go cfg f
    return { tex := f.tex ++ "_{0} < " ++ f.tex ++ "_{1} < \\cdots",
             py := "F[\"strictMono\"](" ++ f.py ++ ")", prec := 0 }
  | _ =>
    match e.consumeMData with
    | .forallE n ty body _ =>
      -- `∀ j, P j`: `P_j for all j`
      withLocalDeclD n ty fun j => do
        let b ← propOut cfg (body.instantiate1 j)
        let jo ← go cfg j
        return { tex := b.tex ++ " \\text{ for all } " ++ jo.tex,
                 py := "F[\"forall\"](" ++ b.py ++ ")", prec := 0 }
    | _ =>
      -- a named predicate (`FitsAncestorsRoot τ A`)
      if (e.getAppFn.constName?.any fun c => cfg.named.any (·.1 == c)) then return ← go cfg e
      throwError "phylospec display: no notation for the condition {e}"

/-- The printed form of a real-valued (or natural, or extended real) term. -/
partial def go (cfg : Config) (e : Expr) : MetaM Out := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  if let some n := natLit? e then return num n
  match e with
  | .fvar id =>
    -- unescaped: a variable named `«λ»` (`λ` is a keyword) is printed as `λ`
    let n := (← id.getUserName).eraseMacroScopes.toString (escape := false)
    return { tex := symbolTex n, py := "V[" ++ pyStr n ++ "]", prec := 100 }
  | .proj `Subtype 0 x => return ← go cfg x
  | .letE _ _ v b _ => return ← go cfg (b.instantiate1 v)
  | _ => pure ()
  let fn := e.getAppFn
  let args := e.getAppArgs
  -- a local function applied
  if fn.isFVar then
    let f ← go cfg fn
    let mut subs : Array Out := #[]
    let mut pars : Array Out := #[]
    for a in args do
      let ty ← whnfR (← inferType a)
      let real := ty.isConstOf `Real || ty.isConstOf `ENNReal || ty.isConstOf `NNReal
      if real then pars := pars.push (← go cfg a) else subs := subs.push (← go cfg a)
    let commas (os : Array Out) := ", ".intercalate (os.map (·.tex)).toList
    let base := if subs.isEmpty then f.tex
      else (if f.tex.contains '_' then "{" ++ f.tex ++ "}" else f.tex) ++ "_{" ++ commas subs ++ "}"
    let tex := if pars.isEmpty then base else base ++ "\\left(" ++ commas pars ++ "\\right)"
    let allArgs ← args.mapM (go cfg)
    let py := f.py ++ "(" ++ ", ".intercalate (allArgs.map (·.py)).toList ++ ")"
    return { tex, py, prec := 100 }
  let some c := fn.constName? | throwError "phylospec display: cannot print {e}"
  if let some (_, n, i) := casts.find? fun (k, n, _) => k == c && n == args.size then
    let _ := n
    return ← go cfg args[i]!
  let fnCall (tex py : String) (x : Expr) : MetaM Out := do
    let x ← go cfg x
    return {
      tex := tex ++ "\\left(" ++ x.tex ++ "\\right)", py := py ++ "(" ++ x.py ++ ")",
      prec := 90 }
  match c, args with
  | `Fin.mk, #[_, v, _] => go cfg v
  | `Fin.last, #[n] => go cfg n
  | `Fin.succ, #[_, i] => return addOut "+" (← go cfg i) (num 1)
  | `HAdd.hAdd, #[_, _, _, _, a, b] => return addOut "+" (← go cfg a) (← go cfg b)
  | `HSub.hSub, #[_, _, _, _, a, b] => return addOut "-" (← go cfg a) (← go cfg b)
  | `HMul.hMul, #[_, _, _, _, a, b] =>
    let a' ← go cfg a
    let b' ← go cfg b
    -- `(-a) * b` is written `-a b`: the same number, and the usual way to write it
    if let (`Neg.neg, #[_, _, a0]) := a.consumeMData.getAppFnArgs then
      let m := mulOut (← go cfg a0) b'
      return { tex := "-" ++ m.tex, py := "(" ++ a'.py ++ " * " ++ b'.py ++ ")", prec := 20,
               opn := m.opn }
    return mulOut a' b'
  | `HDiv.hDiv, #[_, _, _, _, a, b] =>
    let a ← go cfg a
    let b ← go cfg b
    return {
      tex := "\\frac{" ++ a.tex ++ "}{" ++ b.tex ++ "}",
      py := "(" ++ a.py ++ " / " ++ b.py ++ ")", prec := 100 }
  | `Inv.inv, #[_, _, a] =>
    let a ← go cfg a
    return { tex := "\\frac{1}{" ++ a.tex ++ "}", py := "(1 / " ++ a.py ++ ")", prec := 100 }
  | `HPow.hPow, #[_, _, _, _, a, b] =>
    let a ← go cfg a
    let b ← go cfg b
    let a' := if tight a then a else a.paren
    return {
      tex := a'.tex ++ "^{" ++ b.tex ++ "}", py := "(" ++ a.py ++ " ** " ++ b.py ++ ")",
      prec := 40 }
  | `Neg.neg, #[_, _, a] =>
    let a ← go cfg a
    let a' := a.atLeast 25
    return { tex := "-" ++ a'.tex, py := "(-" ++ a.py ++ ")", prec := 20, opn := a'.opn }
  | `Real.exp, #[x] => fnCall "\\exp" "math.exp" x
  | `Real.log, #[x] => fnCall "\\log" "math.log" x
  | `Real.Gamma, #[x] => fnCall "\\Gamma" "math.gamma" x
  | `Real.pi, #[] => return { tex := "\\pi", py := "math.pi", prec := 100 }
  | `Bool.true, #[] => return { tex := "\\mathrm{true}", py := "True", prec := 100 }
  | `Bool.false, #[] => return { tex := "\\mathrm{false}", py := "False", prec := 100 }
  | `Matrix.det, #[_, _, _, _, _, M] =>
    let M ← go cfg M
    return { tex := "\\det " ++ M.tex, py := "F[\"det\"](" ++ M.py ++ ")", prec := 100 }
  | `PhyloLean.Spec.invEntry, #[_, _, _, M, i, j] =>
    let M ← go cfg M
    let i ← go cfg i
    let j ← go cfg j
    return { tex := "\\left(" ++ M.tex ++ "^{-1}\\right)_{" ++ i.tex ++ " " ++ j.tex ++ "}",
             py := "F[\"inv\"](" ++ M.py ++ ")[" ++ i.py ++ "][" ++ j.py ++ "]", prec := 100 }
  | `Real.sqrt, #[x] =>
    let x ← go cfg x
    return { tex := "\\sqrt{" ++ x.tex ++ "}", py := "math.sqrt(" ++ x.py ++ ")", prec := 100 }
  | `abs, #[_, _, _, x] =>
    let x ← go cfg x
    return { tex := "\\left|" ++ x.tex ++ "\\right|", py := "abs(" ++ x.py ++ ")", prec := 100 }
  | `Max.max, #[α, _, a, b] =>
    if (← whnfR α).isAppOf `Finset then
      -- the union of two finite sets (`∪` is `max` on `Finset`)
      let a := (← go cfg a).atLeast 10
      let b := (← go cfg b).atLeast 10
      return { tex := a.tex ++ " \\cup " ++ b.tex, py := "(" ++ a.py ++ " | " ++ b.py ++ ")",
               prec := 10 }
    let a ← go cfg a
    if natLit? b == some 0 then
      return { tex := a.paren.tex ++ "^{+}", py := "max(" ++ a.py ++ ", 0)", prec := 40 }
    let b ← go cfg b
    return {
      tex := "\\max\\left(" ++ a.tex ++ ", " ++ b.tex ++ "\\right)",
      py := "max(" ++ a.py ++ ", " ++ b.py ++ ")", prec := 100 }
  | `Min.min, #[_, _, a, b] =>
    let a ← go cfg a
    let b ← go cfg b
    return {
      tex := "\\min\\left(" ++ a.tex ++ ", " ++ b.tex ++ "\\right)",
      py := "min(" ++ a.py ++ ", " ++ b.py ++ ")", prec := 100 }
  | `Nat.choose, #[n, k] =>
    let n ← go cfg n
    let k ← go cfg k
    return {
      tex := "\\binom{" ++ n.tex ++ "}{" ++ k.tex ++ "}",
      py := "math.comb(" ++ n.py ++ ", " ++ k.py ++ ")", prec := 100 }
  | `Nat.factorial, #[n] =>
    let n ← go cfg n
    return {
      tex := (if tight n then n else n.paren).tex ++ "!",
      py := "math.factorial(" ++ n.py ++ ")", prec := 95 }
  | `Finset.card, #[_, s] =>
    let (`Finset.filter, #[_, p, _, dom]) := s.consumeMData.getAppFnArgs
      | -- the number of elements of a named set: `\#E`
        let s ← go cfg s
        return { tex := "\\#" ++ (s.atLeast 100).tex, py := "len(" ++ s.py ++ ")", prec := 100 }
    let p ← whnfR p
    unless p.isLambda do throwError "phylospec display: the condition of a filter is not a fun: {p}"
    lambdaBoundedTelescope p 1 fun as body => do
      let a ← go cfg as[0]!
      let (_, _, pyRange) ← rangeOut cfg dom a
      let c ← propOut cfg body
      let an := (← as[0]!.fvarId!.getUserName).eraseMacroScopes.toString
      return {
        tex := "\\#\\left\\{" ++ a.tex ++ " : " ++ c.tex ++ "\\right\\}",
        py := "sum(1 for _j in " ++ pyRange ++ " if (lambda V: " ++ c.py ++ ")({**V, " ++
          pyStr an ++ ": _j}))",
        prec := 100 }
  | `Finset.sum, #[_, _, _, s, f] => bigOp cfg "\\sum" "sum" s f
  | `Finset.prod, #[_, _, _, s, f] => bigOp cfg "\\prod" "math.prod" s f
  | `intervalIntegral, #[_, _, _, f, a, b, μ] =>
    unless μ.getAppFn.isConstOf `MeasureTheory.MeasureSpace.volume do
      throwError "phylospec display: an integral against {μ}"
    let f ← whnfR f
    unless f.isLambda do throwError "phylospec display: the integrand is not a fun: {f}"
    let a ← go cfg a
    let b ← go cfg b
    lambdaBoundedTelescope f 1 fun us body => do
      let u ← go cfg us[0]!
      let un := (← us[0]!.fvarId!.getUserName).eraseMacroScopes.toString
      let body := (← go cfg body).atLeast 25 (closed := true)
      return {
        tex := "\\int_{" ++ a.tex ++ "}^{" ++ b.tex ++ "} " ++ body.tex ++ " \\, d" ++ u.tex,
        py := "F[\"integral\"](lambda _u: (lambda V: " ++ body.py ++ ")({**V, " ++ pyStr un ++
          ": _u}), " ++ a.py ++ ", " ++ b.py ++ ")",
        prec := 25 }
  | `ite, #[_, p, _, a, b] =>
    -- `if p then a else if q then b else c`: one `cases` with a row per condition
    let p ← propOut cfg p
    let a ← go cfg a
    let mut rows := a.tex ++ " & \\text{if } " ++ p.tex
    let mut py := "(" ++ a.py ++ " if " ++ p.py ++ " else "
    let mut close := ")"
    let mut rest := b
    repeat
      match rest.consumeMData.getAppFnArgs with
      | (`ite, #[_, q, _, c, d]) =>
        let q ← propOut cfg q
        let c ← go cfg c
        rows := rows ++ " \\\\ " ++ c.tex ++ " & \\text{if } " ++ q.tex
        py := py ++ "(" ++ c.py ++ " if " ++ q.py ++ " else "
        close := close ++ ")"
        rest := d
      | _ => break
    let b ← go cfg rest
    return {
      tex := "\\begin{cases} " ++ rows ++ " \\\\ " ++ b.tex ++
        " & \\text{otherwise} \\end{cases}",
      py := py ++ b.py ++ close, prec := 5 }
  | `dite, #[_, p, _, a, b] =>
    -- `if h : p then a h else b h`: the proof `h` is not shown (it only builds indices)
    let pOut ← propOut cfg p
    let a ← withLocalDeclD `h p fun h => go cfg (mkApp a h).headBeta
    let b ← withLocalDeclD `h (mkNot p) fun h => go cfg (mkApp b h).headBeta
    return {
      tex := "\\begin{cases} " ++ a.tex ++ " & \\text{if } " ++ pOut.tex ++ " \\\\ " ++ b.tex ++
        " & \\text{otherwise} \\end{cases}",
      py := "(" ++ a.py ++ " if " ++ pOut.py ++ " else " ++ b.py ++ ")", prec := 5 }
  | `Finset.filter, #[α, p, _, dom] =>
    -- a finite set given by a condition: `{a : P a}`
    let p ← whnfR p
    unless p.isLambda do throwError "phylospec display: the condition of a filter is not a fun: {p}"
    unless dom.consumeMData.isAppOf `Finset.univ do
      throwError "phylospec display: a filter of {dom}, not of a whole type ({α})"
    lambdaBoundedTelescope p 1 fun as body => do
      let a ← go cfg as[0]!
      let (_, _, pyRange) ← rangeOut cfg dom a
      let c ← propOut cfg body
      let an := (← as[0]!.fvarId!.getUserName).eraseMacroScopes.toString
      return { tex := "\\left\\{" ++ a.tex ++ " : " ++ c.tex ++ "\\right\\}",
               py := "{_j for _j in " ++ pyRange ++ " if (lambda V: " ++ c.py ++ ")({**V, " ++
                 pyStr an ++ ": _j})}", prec := 100 }
  | `Finset.image, #[α, _, _, f, t] =>
    -- `s.image f`: the set `{f(k) : k ∈ s}`; over all of a type, `{s_a : a ∈ ι}` or
    -- `{x_j : j = 0, …, n - 2}`, the bound variable named after the function's
    let f := f.consumeMData
    let isFin := (← whnfR α).isAppOf `Fin
    let nm : Name := match f with
      | .lam n _ _ _ => n
      | _ => if t.consumeMData.isAppOf `Finset.univ && isFin then `j else `k
    withLocalDeclD nm α fun x => do
      let fx ← go cfg (mkApp f x).headBeta
      let xo ← go cfg x
      let xn := nm.eraseMacroScopes.toString
      let (dom, pyDom) ← if t.consumeMData.isAppOf `Finset.univ then do
          let (lo, hi, py) ← rangeOut cfg t xo
          pure ((if hi.isEmpty then lo else lo ++ ", \\dots, " ++ hi), py)
        else if let (`Finset.filter, #[_, p, _, _]) := t.consumeMData.getAppFnArgs then do
          -- `{f(a) : P a}`
          let c ← propOut cfg (mkApp (← whnfR p) x).headBeta
          pure (c.tex, (← go cfg t).py)
        else do
          let t ← go cfg t
          pure (xo.tex ++ " \\in " ++ t.tex, t.py)
      return {
        tex := "\\left\\{" ++ fx.tex ++ " : " ++ dom ++ "\\right\\}",
        py := "{(lambda V: " ++ fx.py ++ ")({**V, " ++ pyStr xn ++ ": _x}) for _x in " ++ pyDom ++
          "}",
        prec := 100 }
  | `Insert.insert, #[_, _, _, a, t] =>
    -- `insert a s`: `{a} ∪ s`
    let a ← go cfg a
    let t := (← go cfg t).atLeast 10
    return { tex := "\\left\\{" ++ a.tex ++ "\\right\\} \\cup " ++ t.tex,
             py := "({" ++ a.py ++ "} | " ++ t.py ++ ")", prec := 10 }
  | `Union.union, #[_, _, a, b] =>
    let a := (← go cfg a).atLeast 10
    let b := (← go cfg b).atLeast 10
    return { tex := a.tex ++ " \\cup " ++ b.tex, py := "(" ++ a.py ++ " | " ++ b.py ++ ")",
             prec := 10 }
  | `List.getD, #[_, l, i, d] =>
    -- `(s.sort (· ≤ ·)).getD i d`: the `i`-th smallest element of `s`, counted from `0`
    let (`Finset.sort, sargs) := l.consumeMData.getAppFnArgs
      | throwError "phylospec display: an entry of the list {l}"
    let t ← go cfg sargs[1]!
    let i ← go cfg i
    let d ← go cfg d
    return { tex := "\\mathrm{sort}\\left(" ++ t.tex ++ "\\right)_{" ++ i.tex ++ "}",
             py := "(sorted(" ++ t.py ++ ") + [" ++ d.py ++ "] * (" ++ i.py ++ " + 1))[" ++ i.py ++
               "]", prec := 100 }
  | `MeasureTheory.lintegral, #[_, _, μ, f] =>
    -- `∫⁻ t, f t ∂μ`: `∫ f(t) dμ(t)`, not evaluated in Python
    let f ← whnfR f
    unless f.isLambda do throwError "phylospec display: the integrand is not a fun: {f}"
    let m ← go cfg μ
    lambdaBoundedTelescope f 1 fun ts body => do
      let t ← go cfg ts[0]!
      let b := (← go cfg body).atLeast 25 (closed := true)
      return { tex := "\\int " ++ b.tex ++ " \\, \\mathrm{d}" ++ m.tex ++ "\\left(" ++ t.tex ++
                 "\\right)",
               py := "F[\"lintegral\"]()", prec := 25, opn := true }
  | `tsum, #[_, _, _, _, f, _] =>
    -- `∑' i, f i` over the naturals: `∑_{i=0}^∞`, and `F["tsum"]` in Python
    let f ← whnfR f
    unless f.isLambda do throwError "phylospec display: the body of a series is not a fun: {f}"
    lambdaBoundedTelescope f 1 fun js body => do
      let j ← go cfg js[0]!
      let jn := (← js[0]!.fvarId!.getUserName).eraseMacroScopes.toString
      let b := (← go cfg body).atLeast 25
      return {
        tex := "\\sum_{" ++ j.tex ++ " = 0}^{\\infty} " ++ b.tex,
        py := "F[\"tsum\"](lambda _j: (lambda V: " ++ b.py ++ ")({**V, " ++ pyStr jn ++
          ": _j}))",
        prec := 25 }
  | `Prod.mk, #[_, _, a, b] =>
    let a ← go cfg a
    let b ← go cfg b
    return { tex := a.tex ++ ", " ++ b.tex, py := a.py ++ ", " ++ b.py, prec := 0 }
  | `PhyloLean.rootHeights, args =>
    -- the heights `y` below the root, then the root at `R`
    let R ← go cfg args[args.size - 2]!
    let y ← go cfg args.back!
    return { tex := y.tex ++ "_{0}, \\dots, " ++ y.tex ++ "_{n - 3}, " ++ R.tex,
             py := "F[\"rootHeights\"](" ++ R.py ++ ", " ++ y.py ++ ")", prec := 0 }
  | `Fintype.card, #[α, _] =>
    unless α.isFVar do throwError "phylospec display: the cardinality of {α}"
    -- the taxa `ι` number `n`; any other type variable (the states `S`) numbers `K`
    if (← α.fvarId!.getUserName).eraseMacroScopes == `ι then
      return { tex := "n", py := "V[\"n\"]", prec := 100 }
    return { tex := "K", py := "V[\"K\"]", prec := 100 }
  | `PhyloLean.Spec.PSDistribution.dens, #[_, _, _, _, _, a, t] =>
    let a ← go cfg a
    let t ← go cfg t
    return {
      tex := "p\\left(" ++ t.tex ++ " \\mid " ++ a.tex ++ "\\right)",
      py := "F[\"dens\"](" ++ t.py ++ ", " ++ a.py ++ ")", prec := 100 }
  | _, _ =>
    let some (_, nt) := cfg.named.find? (·.1 == c)
      | throwError "phylospec display: no notation for the head symbol {c} (in {e})"
    let xs ← explicitArgs c args
    unless xs.size == nt.args.size do
      throwError "phylospec display: {c} is applied to {xs.size} explicit arguments, its notation \
        has {nt.args.size} (in {e})"
    let mut subs : Array Out := #[]
    let mut pars : Array Out := #[]
    let mut conds : Array Out := #[]
    let mut params : Array Out := #[]
    let mut shown : Array Out := #[]
    for (x, st) in xs.zip nt.args do
      if st == .hide then continue
      let o ← go cfg x
      shown := shown.push o
      match st with
      | .sub => subs := subs.push o
      | .arg => pars := pars.push o
      | .param => params := params.push o
      | _ => conds := conds.push o
    let commas (os : Array Out) := ", ".intercalate (os.map (·.tex)).toList
    let base := if subs.isEmpty then nt.tex else nt.tex ++ "_{" ++ commas subs ++ "}"
    let inside := commas pars ++ (if params.isEmpty then "" else "; " ++ commas params) ++
      (if conds.isEmpty then "" else " \\mid " ++ commas conds)
    let tex := if pars.isEmpty && params.isEmpty && conds.isEmpty then base
      else base ++ "\\left(" ++ inside ++ "\\right)"
    let py := "F[" ++ pyStr nt.py ++ "](" ++ ", ".intercalate (shown.map (·.py)).toList ++ ")"
    return { tex, py, prec := 100 }

end

/-- The set a bound variable of a sum of measures ranges over: the ranked trees `\\mathcal{R}_n`,
the subsets of the taxa. -/
def binderOut (cfg : Config) (x : Expr) : MetaM String := do
  let xo ← go cfg x
  let ty := (← instantiateMVars (← inferType x)).consumeMData
  match ty.getAppFnArgs with
  | (`PhyloLean.RankedTrees, _) => return xo.tex ++ " \\in \\mathcal{R}_{n}"
  | (`Finset, _) => return xo.tex ++ " \\subseteq \\iota"
  | _ => return xo.tex

mutual

/-- **A set**, in set-builder form: `{y | P y}` (`Set.ofPred`) as `\\{y : P\\}`, `Ioi a` as `(a, ∞)`, a named set
by its notation. -/
partial def setOut (cfg : Config) (e : Expr) : MetaM String := do
  let e := (← instantiateMVars e).consumeMData
  match e.getAppFnArgs with
  | (`Set.ofPred, #[ty, p]) =>
    let p ← whnfR p
    unless p.isLambda do throwError "phylospec display: a set {e} not in set-builder form"
    match ty.consumeMData.getAppFnArgs with
    | (`Prod, #[α, β]) =>
      -- a set of pairs `z = (x, y)`: the coordinates named `x` and `y`
      withLocalDeclD `x α fun x => withLocalDeclD `y β fun y => do
        let body ← Meta.transform (mkApp p (← mkAppM ``Prod.mk #[x, y])).headBeta
          (post := fun e => return .done <| match e.getAppFnArgs with
            | (`Prod.fst, #[_, _, q]) => match q.getAppFnArgs with
              | (`Prod.mk, #[_, _, a, _]) => a
              | _ => e
            | (`Prod.snd, #[_, _, q]) => match q.getAppFnArgs with
              | (`Prod.mk, #[_, _, _, b]) => b
              | _ => e
            | _ => e)
        return "\\left\\{\\left(x, y\\right) : " ++ (← propOut cfg body).tex ++ "\\right\\}"
    | _ =>
      lambdaBoundedTelescope p 1 fun ys body => do
        let y ← go cfg ys[0]!
        let b ← propOut cfg body
        return "\\left\\{" ++ y.tex ++ " : " ++ b.tex ++ "\\right\\}"
  | (`Set.Ioi, #[_, _, a]) => return "\\left(" ++ (← go cfg a).tex ++ ", \\infty\\right)"
  | _ => return (← go cfg e).tex

/-- **A measure**, from the constructions the laws are stated with: sums (`Measure.sum`, finite sums,
`if p then μ else 0` as `\\mathbf{1}[p] μ`), images (`Measure.map f μ` as `f_* μ`), densities
(`μ.withDensity f` as `p(y) · μ`, `p` the density printed beside it), restrictions (`μ|_S`),
Lebesgue measure, products, point masses and named measures. -/
partial def measureOut (cfg : Config) (e : Expr) : MetaM String := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  match e.getAppFnArgs with
  | (`MeasureTheory.Measure.sum, #[_, _, _, f]) =>
    let f ← whnfR f
    unless f.isLambda do throwError "phylospec display: a sum of measures over {f}"
    lambdaBoundedTelescope f 1 fun xs body => do
      return "\\sum_{" ++ (← binderOut cfg xs[0]!) ++ "} " ++ (← measureOut cfg body)
  | (`Finset.sum, #[_, _, _, _, f]) =>
    let f ← whnfR f
    unless f.isLambda do throwError "phylospec display: a sum of measures over {f}"
    lambdaBoundedTelescope f 1 fun xs body => do
      return "\\sum_{" ++ (← binderOut cfg xs[0]!) ++ "} " ++ (← measureOut cfg body)
  | (`ite, #[_, p, _, a, b]) =>
    let zero := match b.consumeMData.getAppFnArgs with
      | (`OfNat.ofNat, #[_, n, _]) => natLit? n == some 0
      | (`Zero.zero, _) => true
      | _ => false
    let pt := (← propOut cfg p).tex
    if zero then return "\\mathbf{1}\\left[" ++ pt ++ "\\right] " ++ (← measureOut cfg a)
    return "\\begin{cases} " ++ (← measureOut cfg a) ++ " & \\text{if } " ++ pt ++ " \\\\ " ++
      (← measureOut cfg b) ++ " & \\text{otherwise} \\end{cases}"
  | (`MeasureTheory.Measure.map, #[α, _, _, _, f, μ]) =>
    let inner ← measureOut cfg μ
    let fTex ← match f.consumeMData.getAppFnArgs with
      | (`Prod.snd, _) => pure "\\mathrm{pr}_{2}"
      | _ =>
        let f' ← whnfR f
        if f'.isLambda then
          lambdaBoundedTelescope f' 1 fun ys body => do
            return (← go cfg ys[0]!).tex ++ " \\mapsto " ++ (← go cfg body).tex
        else
          withLocalDeclD `z α fun z => do
            return "z \\mapsto " ++ (← go cfg (mkApp f z)).tex
    return "\\left(" ++ fTex ++ "\\right)_{*} \\left(" ++ inner ++ "\\right)"
  | (`MeasureTheory.Measure.withDensity, #[_, _, μ, f]) =>
    let f ← whnfR f
    unless f.isLambda do throwError "phylospec display: the density under withDensity is not a fun"
    lambdaBoundedTelescope f 1 fun ys _ => do
      return "p\\left(" ++ (← go cfg ys[0]!).tex ++ "\\right) \\cdot " ++ (← measureOut cfg μ)
  | (`MeasureTheory.Measure.restrict, #[_, _, μ, t]) =>
    let m ← measureOut cfg μ
    let atomic := μ.consumeMData.isAppOf `MeasureTheory.MeasureSpace.volume
    return (if atomic then m else "\\left(" ++ m ++ "\\right)") ++ "\\big|_{" ++ (← setOut cfg t) ++ "}"
  | (`MeasureTheory.Measure.prod, #[_, _, _, _, μ, ν]) =>
    return "\\left(" ++ (← measureOut cfg μ) ++ "\\right) \\otimes " ++ (← measureOut cfg ν)
  | (`MeasureTheory.Measure.pi, #[ι', _, _, _, μs]) =>
    if let (`Fin, #[n]) := (← whnfR ι').getAppFnArgs then
      -- a product over the ranks `j = 0, …, n - 1`
      let hi ← predOut cfg n
      withLocalDeclD `j ι' fun j => do
        return "\\bigotimes_{j = 0}^{" ++ hi.tex ++ "} " ++ (← measureOut cfg (mkApp μs j))
    else withLocalDeclD `i ι' fun i => do
      return "\\bigotimes_{i \\in \\iota} " ++ (← measureOut cfg (mkApp μs i))
  | (`MeasureTheory.Measure.dirac, #[_, _, a]) => return "\\delta_{" ++ (← go cfg a).tex ++ "}"
  | (`HAdd.hAdd, #[_, _, _, _, a, b]) =>
    return (← measureOut cfg a) ++ " + " ++ (← measureOut cfg b)
  | (`MeasureTheory.MeasureSpace.volume, #[ty, _]) =>
    match ty.consumeMData with
    | .forallE _ (.app (.const `Fin _) k) _ _ => return "\\mathrm{Leb}^{" ++ (← go cfg k).tex ++ "}"
    | _ => return "\\mathrm{Leb}"
  | _ => return (← go cfg e).tex

end

/-- **The named functions a displayed formula may mention**, with their symbols. A hidden argument
is a parameter or the tree that the symbol is understood to depend on; the prose of the law says
what each symbol is.

| Constant | Symbol |
|---|---|
| `rankHeights t.toGen (n - 1) j` | `x_j`, the height of the interior node of rank `j` of the tree `t` |
| `bdF b d ρ t`, `bdF' b d ρ t` | `F(t)`, `F'(t)` |
| `bdW b d ρ t`, `bdWInf b d ρ` | `W(t) = 1 - 1/F(t)` and its limit `W_∞` |
| `eventTime s x i` | `τ_i`, the `i`-th smallest of `0`, the sampling ages and the coalescence heights |
| `eventCount s x` | `m`, the number of intervals between them |
| `eventPoints s x` | `E`, the set of `0`, the sampling ages and the coalescence heights |
| `refMeasure s` | `ν`, the reference measure on the time-trees with tips sampled at the ages `s` |
| `intervalLineages s x i` | `k_i`, the number of lineages in `(τ_i, τ_{i+1})` |
| `SizeFun.N f u`, `SizeFun.intensity f t` | `N(u)`, `I(t)` |
| `popNorm f s 0` | `Z` |
| `epoch c u` | `e(u)`, the number of change times `c_i ≤ u` |
| `skySize a j` | `N_j`, the population size at the coalescence `j` of the classic skyline: the size of its group |
| `skyEpoch x u` | `c(u)`, the number of coalescences by `u` |
| `skyGroup g j` | `h(j)`, the group of the coalescence `j` |
| `siteLik Q x k o z` | `L_k(o, z)`, the partial likelihood at the site `k` of the tips of `o` given the state `z` at its root |
| `rateSiteLik Q ρ x k o z` | `L_k(o, z)`, the same with the site `k` at the rate `ρ_k` |
| `branchSiteLik Q v K x k o z`, `siteBranchSiteLik Q σ v K x k o z` | `L_k(o, z)` with branch rates (and site rates) |
| `branchRatesOf v K C` | `r_C`, the rate of the branch above the clade `C` |
| `OrientedTimeTree.tips o` | `tips(o)`, the clade of `o` |
| `bmCovOf v K o i j`, `bmMatOf v K o` | `C_o(i, j)`, the Brownian covariance of the tips `i` and `j` in `o`, and the matrix `C_o` |
| `numCompositions K n` | `N_K(n)`, the number of compositions of `n` into `K` positive parts |
| `chainPrev m x i` | `μ_i`, the mean of the value `i` of an exponential Markov chain: `m` for the first, else `x_{i-1}` |
| `tipHeightOf o i` | `height(o, i)`, the height of the tip `i` of `o` |
| `ouBaseOf α o i j`, `ouCovOf α o i j`, `ouMatOf α o` | `K_o(i, j)` and `V_o(i, j)`, the clade and the Ornstein-Uhlenbeck covariances of the tips `i` and `j` in `o`, and the matrix `V_o` |
| `revQ R π i j`, `revBeta R π` | `Q_{ij}`, the reversible rate matrix scaled to mean rate `1`, and `β`, the mean rate it is divided by |
| `hkyExch κ i j`, `gtrExch … i j` | `s_{ij}`, the exchangeabilities of HKY (and K80) and of GTR |
| `mkQ r i j` | `Q_{ij}`, the Mk rate matrix |
| `gyExch κ ω i j`, `codonDiff i j`, `codonTs i j`, `aminoAcid i` | `s_{ij}`, the GY94 exchangeabilities; `d(i, j)` and `ts(i, j)`, the positions at which the codons differ and differ by a transition; `aa(i)`, the amino acid of the codon; `ns(i, j)`, `1` if the amino acids differ (`codonNs`) |
| `aaExch t d i j`, `pamlExch t i j`, `pamlFreq f i`, `aaFreq f i` | `s_{ij}`, an amino-acid model's exchangeabilities; `e_{ij}` and `f_i`, the entries of its PAML table; `π_i`, its own frequencies |
| `ouStatCovOf α o i j`, `ouStatMatOf α o` | `V*_o(i, j)`, the Ornstein-Uhlenbeck covariance with a stationary root, and its matrix |
| `transition Q t a b` | `P_{a,b}(t)`, the entry of `exp(tQ)` |
| `siteTransition q k t a b`, `siteFreq q k z` | `P_{k,a,b}(t)`, the entry of `exp(t Q_k)` with the rate matrix of the site `k`, and `π_{k,z}`, its stationary frequency of `z` |
| `siteQSiteLik q x k o z`, `siteQFullSiteLik q σ v μ K x k o z` | `L_k(o, z)` with a rate matrix per site (and the rates) |
| `OrientedTimeTree.leaf i a`, `.node u l r`, `.height o` | `leaf(i, a)`, `node(u, l, r)`, `height(o)` |
| `bdsC1 λ μ ψ`, `bdsC2 λ μ ψ ρ` | `c_1`, `c_2`, the constants of the birth-death-sampling functions |
| `bdsB λ μ ψ ρ t`, `bdsB' λ μ ψ ρ t` | `B(t)`, `B'(t)` |
| `bdsP0 λ μ ψ ρ t`, `bdsG λ μ ψ ρ t` | `p_0(t)`, the probability that a lineage at the height `t` leaves no sample, and `g(t) = 1/B(t)²` |
| `saTip λ μ ψ ρ r s` | `w(s)`, the factor of a tip sampled at the age `s` |
| `fbdNorm ι λ μ ψ ρ r R` | `Z`, the probability of `n` samples, both sides of the root sampled |
| `sampleCountProb hp R i` | `q_i`, the probability that one lineage at the height `R` leaves `i` samples |
| `saAncestor A i` | `a_i`, `1` if the taxon `i` is a sampled ancestor and `0` if it is a tip |
| `saAncestorNode τ A j` | `b_j`, `1` if the vertex of rank `j` is a sampled ancestor and `0` if it is a branching |
| `fbdAge τ A z i`, `fbdHeight z j` | `d_i`, the sampling age of the taxon `i`, and `y_j`, the height of the vertex of rank `j` below the root, at the coordinates `z` |
| `fbdTipAge z i`, `parentRank τ i` | `x_i`, the age coordinate of the taxon `i`, and `r(i)`, the rank of the vertex above it |
| `sampleCountPgf λ μ ψ ρ r z t`, `bdsP0At t λ μ ψ ρ` | `G(z, t)`, the generating function of the number of samples of one lineage at the height `t`, and `p_0(t; λ, μ, ψ, ρ)`, `p_0` at the parameters written out |
| `fbdTaxaNorm hp k`, `bdsGTail λ μ ψ ρ h` | `Z_k`, the normaliser of the fossilized birth-death law without a root age at `k` taxa, and `\bar g(h)`, the origin's factor `g` integrated over the origins above `h` |
| `taxaAge τ A z i`, `taxaHeight z j`, `taxaTipAge z i`, `taxaRootHeight z` | `d_i`, `y_j`, `x_i` and `M`, the sampling age, the height of the vertex of rank `j`, the age coordinate and the height of the root vertex, at the coordinates `z` of a tree without a root age |
| `taxaJointMap A τ z`, `FitsAncestors τ A`, `taxaSupport A τ`, `taxaValid τ A z` | `Φ_{A,τ}(z)`, `fits(τ, A)`, `D_{A,τ}` and `valid_{τ,A}(z)`, as for the root-age law |
| `fbdRootAgesNorm λ μ ψ ρ r R d`, `fbdAgesNorm λ μ ψ ρ r d` | `Z`, the mass over the trees with the ages `d`, given the root age or with the origin integrated out |
| `agesPsi λ μ ψ ρ d i y`, `agesPsi'`, `agesPsi''` | `Ψ_i(y)`, `Ψ_i'(y)`, `Ψ_i''(y)`, the polynomial of the ages after the `i` youngest fossils and its derivatives |
| `agesU λ μ ψ ρ t`, `fossilAge d i`, `fossilNum d`, `extantNum d` | `u(t)`, `s_i`, the `i`-th youngest fossil age, `k` and `m`, the numbers of fossil and of extant taxa |
| `saHeightMeasure d A τ`, `saRootHeightMeasure d A τ`, `ancestorAge d A τ j` | `ν_{A,τ}`, the reference measure of the heights at the ages `d`, and `α_j`, the age of the sampled ancestor at the vertex of rank `j` |
| `saTreeOf d A τ y`, `saTreeOfRoot d A τ R y`, `agesRootHeight y` | `Φ_{A,τ}(y)`, the tree with the heights `y`, and `M`, the height of the root vertex |
| `agesSupport d A τ`, `agesRootSupport d A τ R`, `agesValid d A τ y`, `agesRootValid d A τ R y` | `D_{A,τ}` and `valid_{A,τ}(y)`, at the ages `d` |
| `bdsC1At λ μ ψ`, `bdsC2At λ μ ψ ρ` | `c_1(λ, μ, ψ)`, `c_2(λ, μ, ψ, ρ)`, the constants at the parameters written out |
| `weightedProportion w x i`, `weightedDirichletJacobian w m` | `q_i`, the point of the simplex that `WeightedDirichlet` maps to `x`, and `c`, the Jacobian of its density on the hyperplane |
| `y ∈ posIncr k`, `∃ j, P j` | `0 < y_0 < ⋯ < y_{k-1}`, `P_j for some j` |
-/
def namedFunctions : List (Name × Notation) := [
  (`PhyloLean.rankHeights, ⟨"x", "x", #[.hide, .hide, .sub]⟩),
  (`PhyloLean.bdF, ⟨"F", "F", #[.hide, .hide, .hide, .arg]⟩),
  (`PhyloLean.bdF', ⟨"F'", "dF", #[.hide, .hide, .hide, .arg]⟩),
  (`PhyloLean.bdW, ⟨"W", "W", #[.hide, .hide, .hide, .arg]⟩),
  (`PhyloLean.bdWInf, ⟨"W_{\\infty}", "Winf", #[.hide, .hide, .hide]⟩),
  (`PhyloLean.eventTime, ⟨"\\tau", "tau", #[.hide, .hide, .sub]⟩),
  (`PhyloLean.eventCount, ⟨"m", "m", #[.hide, .hide]⟩),
  (`PhyloLean.eventPoints, ⟨"E", "E", #[.hide, .hide]⟩),
  (`PhyloLean.refMeasure, ⟨"\\nu", "nu", #[.hide]⟩),
  (`PhyloLean.intervalLineages, ⟨"k", "k", #[.hide, .hide, .sub]⟩),
  (`PhyloLean.SizeFun.N, ⟨"N", "N", #[.hide, .arg]⟩),
  (`PhyloLean.SizeFun.intensity, ⟨"I", "I", #[.hide, .arg]⟩),
  (`PhyloLean.popNorm, ⟨"Z", "Z", #[.hide, .hide, .hide]⟩),
  (`PhyloLean.epoch, ⟨"e", "e", #[.hide, .arg]⟩),
  (`PhyloLean.Spec.skySize, ⟨"N", "Nsky", #[.hide, .sub]⟩),
  (`PhyloLean.skyEpoch, ⟨"c", "c", #[.hide, .arg]⟩),
  (`PhyloLean.Spec.skyGroup, ⟨"h", "h", #[.hide, .arg]⟩),
  (`PhyloLean.Spec.siteLik, ⟨"L", "L", #[.hide, .hide, .sub, .arg, .arg]⟩),
  (`PhyloLean.Spec.rateSiteLik, ⟨"L", "L", #[.hide, .hide, .hide, .sub, .arg, .arg]⟩),
  (`PhyloLean.Spec.uniformSiteLik, ⟨"L", "L", #[.hide, .hide, .hide, .sub, .arg, .arg]⟩),
  (`PhyloLean.Spec.branchSiteLik, ⟨"L", "L", #[.hide, .hide, .hide, .hide, .sub, .arg, .arg]⟩),
  (`PhyloLean.Spec.siteBranchSiteLik,
    ⟨"L", "L", #[.hide, .hide, .hide, .hide, .hide, .sub, .arg, .arg]⟩),
  (`PhyloLean.Spec.branchRatesOf, ⟨"r", "r", #[.hide, .hide, .sub]⟩),
  (`PhyloLean.Spec.siteQSiteLik, ⟨"L", "L", #[.hide, .hide, .sub, .arg, .arg]⟩),
  (`PhyloLean.Spec.siteQFullSiteLik,
    ⟨"L", "L", #[.hide, .hide, .hide, .hide, .hide, .hide, .sub, .arg, .arg]⟩),
  (`PhyloLean.Spec.siteFreq, ⟨"\\pi", "pi", #[.hide, .sub, .sub]⟩),
  (`PhyloLean.Spec.siteTransition, ⟨"P", "Pk", #[.hide, .sub, .arg, .sub, .sub]⟩),
  (`PhyloLean.Spec.bmCovOf, ⟨"C", "C", #[.hide, .hide, .sub, .arg, .arg]⟩),
  (`PhyloLean.Spec.bmMatOf, ⟨"C", "Cmat", #[.hide, .hide, .sub]⟩),
  (`PhyloLean.Spec.tipHeightOf, ⟨"\\mathrm{height}", "tipHeight", #[.arg, .arg]⟩),
  (`PhyloLean.Spec.ouBaseOf, ⟨"K", "K", #[.hide, .sub, .arg, .arg]⟩),
  (`PhyloLean.Spec.ouCovOf, ⟨"V", "V", #[.hide, .sub, .arg, .arg]⟩),
  (`PhyloLean.Spec.ouMatOf, ⟨"V", "Vmat", #[.hide, .sub]⟩),
  (`PhyloLean.Spec.ouStatCovOf, ⟨"{V^{\\star}}", "Vst", #[.hide, .sub, .arg, .arg]⟩),
  (`PhyloLean.Spec.ouStatMatOf, ⟨"{V^{\\star}}", "Vstmat", #[.hide, .sub]⟩),
  (`PhyloLean.Spec.revQ, ⟨"Q", "Q", #[.hide, .hide, .sub, .sub]⟩),
  (`PhyloLean.Spec.revBeta, ⟨"\\beta", "beta", #[.hide, .hide]⟩),
  (`PhyloLean.Spec.hkyExch, ⟨"s", "s", #[.hide, .sub, .sub]⟩),
  (`PhyloLean.Spec.gtrExch, ⟨"s", "s", #[.hide, .hide, .hide, .hide, .hide, .hide, .sub, .sub]⟩),
  (`PhyloLean.Spec.mkQ, ⟨"Q", "Q", #[.hide, .sub, .sub]⟩),
  (`PhyloLean.Spec.gyExch, ⟨"s", "s", #[.hide, .hide, .sub, .sub]⟩),
  (`PhyloLean.Spec.codonDiff, ⟨"d", "d", #[.arg, .arg]⟩),
  (`PhyloLean.Spec.codonTs, ⟨"\\mathrm{ts}", "ts", #[.arg, .arg]⟩),
  (`PhyloLean.Spec.aminoAcid, ⟨"\\mathrm{aa}", "aa", #[.arg]⟩),
  (`PhyloLean.Spec.codonNs, ⟨"\\mathrm{ns}", "ns", #[.arg, .arg]⟩),
  (`PhyloLean.Spec.aaExch, ⟨"s", "s", #[.hide, .hide, .sub, .sub]⟩),
  (`PhyloLean.Spec.pamlExch, ⟨"e", "e", #[.hide, .sub, .sub]⟩),
  (`PhyloLean.Spec.pamlFreq, ⟨"f", "f", #[.hide, .sub]⟩),
  (`PhyloLean.Spec.aaFreq, ⟨"\\pi", "piM", #[.hide, .sub]⟩),
  (`PhyloLean.Spec.normalCDF, ⟨"\\Phi", "Phi", #[.sub, .sub, .arg]⟩),
  (`PhyloLean.Spec.numBranches, ⟨"2n - 2", "numBranches", #[.hide]⟩),
  (`PhyloLean.Spec.numCompositions, ⟨"N", "Ncomp", #[.sub, .arg]⟩),
  (`PhyloLean.Spec.chainPrev, ⟨"\\mu", "prev", #[.hide, .hide, .sub]⟩),
  (`PhyloLean.OrientedTimeTree.tips, ⟨"\\mathrm{tips}", "tips", #[.arg]⟩),
  (`PhyloLean.transition, ⟨"P", "P", #[.hide, .arg, .sub, .sub]⟩),
  (`PhyloLean.OrientedTimeTree.leaf, ⟨"\\mathrm{leaf}", "leaf", #[.arg, .arg]⟩),
  (`PhyloLean.OrientedTimeTree.node, ⟨"\\mathrm{node}", "node", #[.arg, .arg, .arg]⟩),
  (`PhyloLean.OrientedTimeTree.height, ⟨"\\mathrm{height}", "height", #[.arg]⟩),
  (`PhyloLean.bdsC1, ⟨"c_1", "c1", #[.hide, .hide, .hide]⟩),
  (`PhyloLean.bdsC2, ⟨"c_2", "c2", #[.hide, .hide, .hide, .hide]⟩),
  (`PhyloLean.bdsB, ⟨"B", "B", #[.hide, .hide, .hide, .hide, .arg]⟩),
  (`PhyloLean.bdsB', ⟨"B'", "dB", #[.hide, .hide, .hide, .hide, .arg]⟩),
  (`PhyloLean.bdsP0, ⟨"p_0", "p0", #[.hide, .hide, .hide, .hide, .arg]⟩),
  (`PhyloLean.bdsG, ⟨"g", "g", #[.hide, .hide, .hide, .hide, .arg]⟩),
  (`PhyloLean.saTip, ⟨"w", "w", #[.hide, .hide, .hide, .hide, .hide, .arg]⟩),
  (`PhyloLean.fbdNorm, ⟨"Z", "Z", #[.hide, .hide, .hide, .hide, .hide, .hide, .hide]⟩),
  (`PhyloLean.sampleCountProb, ⟨"q", "q", #[.hide, .hide, .sub]⟩),
  (`PhyloLean.saAncestor, ⟨"a", "a", #[.hide, .sub]⟩),
  (`PhyloLean.saAncestorNode, ⟨"b", "b", #[.hide, .hide, .sub]⟩),
  (`PhyloLean.fbdAge, ⟨"d", "d", #[.hide, .hide, .hide, .sub]⟩),
  (`PhyloLean.fbdHeight, ⟨"y", "y", #[.hide, .sub]⟩),
  (`PhyloLean.Spec.fbdTipAge, ⟨"x", "x", #[.hide, .sub]⟩),
  (`PhyloLean.parentRank, ⟨"r", "r", #[.hide, .arg]⟩),
  (`PhyloLean.sampleCountPgf, ⟨"G", "G", #[.hide, .hide, .hide, .hide, .hide, .arg, .arg]⟩),
  (`PhyloLean.Spec.bdsP0At, ⟨"p_0", "p0at", #[.arg, .param, .param, .param, .param]⟩),
  (`PhyloLean.treeOfHeights, ⟨"\\mathcal{T}", "tree", #[.hide, .sub, .arg]⟩),
  (`PhyloLean.saRootJointMap, ⟨"\\Phi", "Phi", #[.hide, .sub, .sub, .arg]⟩),
  (`PhyloLean.FitsAncestorsRoot, ⟨"\\mathrm{fits}", "fits", #[.arg, .arg]⟩),
  (`PhyloLean.saTipRef, ⟨"\\nu", "nu", #[.sub, .sub]⟩),
  (`PhyloLean.bdsTipRef, ⟨"\\nu_{\\mathrm{tip}}", "nutip", #[]⟩),
  (`PhyloLean.fbdSupport, ⟨"D", "D", #[.hide, .sub, .sub]⟩),
  (`PhyloLean.Spec.fbdValid, ⟨"\\mathrm{valid}", "valid", #[.sub, .sub, .arg, .hide]⟩),
  (`PhyloLean.fbdTaxaNorm, ⟨"Z", "Zn", #[.hide, .sub]⟩),
  (`PhyloLean.bdsGTail, ⟨"\\bar{g}", "gbar", #[.hide, .hide, .hide, .hide, .arg]⟩),
  (`PhyloLean.taxaAge, ⟨"d", "d", #[.hide, .hide, .hide, .sub]⟩),
  (`PhyloLean.taxaHeight, ⟨"y", "y", #[.hide, .sub]⟩),
  (`PhyloLean.Spec.taxaTipAge, ⟨"x", "x", #[.hide, .sub]⟩),
  (`PhyloLean.taxaRootHeight, ⟨"M", "M", #[.hide]⟩),
  (`PhyloLean.taxaJointMap, ⟨"\\Phi", "Phi", #[.sub, .sub, .arg]⟩),
  (`PhyloLean.FitsAncestors, ⟨"\\mathrm{fits}", "fits", #[.arg, .arg]⟩),
  (`PhyloLean.taxaSupport, ⟨"D", "D", #[.sub, .sub]⟩),
  (`PhyloLean.Spec.taxaValid, ⟨"\\mathrm{valid}", "valid", #[.sub, .sub, .arg]⟩),
  (`PhyloLean.fbdRootAgesNorm, ⟨"Z", "Z", #[.hide, .hide, .hide, .hide, .hide, .hide, .hide]⟩),
  (`PhyloLean.fbdAgesNorm, ⟨"Z", "Z", #[.hide, .hide, .hide, .hide, .hide, .hide]⟩),
  (`PhyloLean.agesPsi, ⟨"\\Psi", "Psi", #[.hide, .hide, .hide, .hide, .hide, .sub, .arg]⟩),
  (`PhyloLean.agesPsi', ⟨"\\Psi'", "dPsi", #[.hide, .hide, .hide, .hide, .hide, .sub, .arg]⟩),
  (`PhyloLean.agesPsi'', ⟨"\\Psi''", "ddPsi", #[.hide, .hide, .hide, .hide, .hide, .sub, .arg]⟩),
  (`PhyloLean.agesU, ⟨"u", "u", #[.hide, .hide, .hide, .hide, .arg]⟩),
  (`PhyloLean.fossilAge, ⟨"s", "s", #[.hide, .sub]⟩),
  (`PhyloLean.fossilNum, ⟨"k", "k", #[.hide]⟩),
  (`PhyloLean.extantNum, ⟨"m", "m", #[.hide]⟩),
  (`PhyloLean.saHeightMeasure, ⟨"\\nu", "nu", #[.hide, .sub, .sub]⟩),
  (`PhyloLean.saRootHeightMeasure, ⟨"\\nu", "nu", #[.hide, .sub, .sub]⟩),
  (`PhyloLean.ancestorAge, ⟨"\\alpha", "alpha", #[.hide, .hide, .hide, .sub]⟩),
  (`PhyloLean.saTreeOf, ⟨"\\Phi", "Phi", #[.hide, .sub, .sub, .arg]⟩),
  (`PhyloLean.saTreeOfRoot, ⟨"\\Phi", "Phi", #[.hide, .sub, .sub, .hide, .arg]⟩),
  (`PhyloLean.agesRootHeight, ⟨"M", "M", #[.hide]⟩),
  (`PhyloLean.agesSupport, ⟨"D", "D", #[.hide, .sub, .sub]⟩),
  (`PhyloLean.agesRootSupport, ⟨"D", "D", #[.hide, .sub, .sub, .hide]⟩),
  (`PhyloLean.Spec.agesValid, ⟨"\\mathrm{valid}", "valid", #[.hide, .sub, .sub, .arg]⟩),
  (`PhyloLean.Spec.agesRootValid, ⟨"\\mathrm{valid}", "valid", #[.hide, .sub, .sub, .hide, .arg]⟩),
  (`PhyloLean.Spec.bdsC1At, ⟨"c_1", "c1at", #[.arg, .arg, .arg]⟩),
  (`PhyloLean.Spec.bdsC2At, ⟨"c_2", "c2at", #[.arg, .arg, .arg, .arg]⟩),
  (`PhyloLean.Spec.weightedProportion, ⟨"q", "qw", #[.hide, .hide, .sub]⟩),
  (`PhyloLean.Spec.weightedDirichletJacobian, ⟨"c", "cw", #[.hide, .hide]⟩)]

/-- A displayed statement: the formula in LaTeX, its right side (or the density) as a Python
expression, and what was printed: `equation`, the statement `lhs = rhs` itself, or `density`, the
function under the `withDensity` of its right side, as `p(y) = …`. For a density, `measure` is the
law around it in LaTeX: the sums, images and restrictions of the right side, with the density as
`p(y)`. -/
structure Display where
  latex : String
  py : String
  kind : String
  measure : String := ""

/-- Print the statement of a display theorem. After its hypotheses it is an equation. If the right
side has a `Measure.withDensity μ fun y => d`, the formula is `p(y) = d`, the density, and the right
side is printed as a measure; an equation of measures or of sets is printed as such; otherwise it is
the equation `lhs = rhs`. -/
def display (cfg : Config) (type : Expr) : MetaM Display :=
  forallTelescope type fun _ body => do
    let body ← instantiateMVars body
    let (`Eq, #[ty, lhs, rhs]) := body.getAppFnArgs
      | throwError "phylospec display: the statement is not an equation: {body}"
    let wd := rhs.find? fun e => e.isAppOfArity `MeasureTheory.Measure.withDensity 4
    match wd with
    | some e =>
      let f ← whnfR e.appArg!
      unless f.isLambda do
        throwError "phylospec display: the density under withDensity is not a fun: {f}"
      let measure ← measureOut cfg rhs
      lambdaBoundedTelescope f 1 fun ys d => do
        let y ← go cfg ys[0]!
        let o ← go cfg d
        return { latex := "p\\left(" ++ y.tex ++ "\\right) = " ++ o.tex, py := o.py,
                 kind := "density", measure }
    | none =>
      match ty.consumeMData.getAppFnArgs with
      | (`MeasureTheory.Measure, _) =>
        return { latex := (← measureOut cfg lhs) ++ " = " ++ (← measureOut cfg rhs), py := "",
                 kind := "measure" }
      | (`Set, _) =>
        return { latex := (← setOut cfg lhs) ++ " = " ++ (← setOut cfg rhs), py := "",
                 kind := "set" }
      | _ =>
        let l ← go cfg lhs
        let r ← go cfg rhs
        return { latex := l.tex ++ " = " ++ r.tex, py := r.py, kind := "equation" }

end PhyloLean.Spec.Latex
