import PhyloLean.Cites
import PhyloLean.Spec.Attr
import PhyloLean.Spec.Latex

/-!
# `phylospec-map`: export the PhyloSpec mapping

    lake exe phylospec-map [output.json [references.bib]]

Loads the environment of the built library and writes, for each definition tagged
`@[phylospec ...]` (`PhyloLean/Spec/Attr.lean`):

| Field | Meaning |
|---|---|
| `component`, `arguments`, `data` | the PhyloSpec component and the names of its random and data arguments |
| `lean`, `leanType` | the Lean definition and its type |
| `dataTypes` | the Lean type of each data argument that the definition takes as an explicit parameter of the same name (an index of the binding, as `weights` and `mean` of `weightedDirichlet`); a data argument read off the observed value, or a parameter named otherwise (`s` for `taxa`), has none |
| `argumentTypes` | the Lean type of each random argument, splitting the argument type (a `PSDistribution Args T` or `Kernel Args T`) into its product components; for an argument that is the value of a nested generator, `{component, arguments, argumentTypes}` of the generator, taking the next components |
| `constraint` | a constraint across the arguments (nested ones included), when `Args` is a subtype of the product |
| `constraintData` | the same constraint as data over the arguments' PhyloSpec paths (grammar below), or `{unparsed}` |
| `status` | `proved` if the definition and everything it uses have no `sorry`, `stated` otherwise |
| `doc`, `module`, `line` | the definition's docstring, its module and the line of its declaration |
| `law` | the theorem stating its law (`@[phylospec_law]`): `theorem`, its `statement`, `module` and `line`, the constant of the definition that the statement mentions (`mentions`), the prose (`where`, `reference`, `normaliser`), the source of the Lean names quoted in the prose (`names`), and `display`: for each display theorem (`@[phylospec_display]`) its `theorem`, `statement`, `module`, `line`, and the formula **generated from the statement** by the printer of `PhyloLean/Spec/Latex.lean`: `latex`, the same term as a Python expression (`py`), `kind` (`equation`: the statement `lhs = rhs`; `density`: the function under the `withDensity` of its right side, as `p(y) = …`; `measure` or `set`: an equation of measures or of sets, with `py` empty), and for a density `measure`, the law around it: the sums, images and restrictions of the right side, with the density as `p(y)` |

| `sources` | the literature of the binding: the entries of `references.bib` that its definition, its law theorem or its display theorems cite (`@[cites]`, `PhyloLean/Cites.lean`), each with its `key`, `label` (author and year), `reference` and `doi` |

the laws of the library that are not PhyloSpec bindings but have display theorems (`@[law_display]`),
under `laws`: `lean`, `doc`, `module`, `line` and `display`, as above;
and the distribution overloads of PhyloSpec that phylolean does not formalise, with the reason
(`unformalised`), the deliberate narrowings of PhyloSpec's domains, with the reason (`accepted`),
every `@[cites]` attribute of the library (`citations`: the declarations, the keys, the result and
the note) and the bibliography (`references`, read from `references.bib`, or from the file given as
a second argument); and the index of the library (`declarations`): every declaration written in its
sources that is not private, with its `kind`, `module` and `line`, by which
`scripts/render-site.py` resolves the names in `docs/definitions.md`.
`scripts/check-phylospec-map.py` checks the result against PhyloSpec's
`phylospec-core-component-library.json`. Default output: `phylolean-map.json`.

It fails (exit code 1) if a tagged definition has no law theorem, or more than one, or if the
statement of its law theorem mentions neither the definition nor a constant that the definition
unfolds to by definition (as `birthDeathRootAge` unfolds to `bdRootKernel`). It fails if a tagged
definition has no display theorem, unless it is listed in `pendingDisplay`, and if the statement of
a display theorem has a head symbol that the printer has no notation for. It fails if a declaration
cites a key that is not in the bibliography, if an entry of the bibliography is cited by no
declaration, or if a binding of a model of phylogenetics (`needsSource`) has no source.
-/

open Lean Meta PhyloLean.Spec

/-- PhyloSpec distribution overloads with no formal meaning here yet: component, the arguments
named, and the reason. -/
def unformalised : List (String × List String × String) := [
  ("phylospec.functions.coalescent.compoundPopulationFunction", ["functions", "changeTimes"],
    "law level only (Spec/PopulationFunctions.lean: coalescentCond f s 0 for any SizeFun f, compound sizes included): a PSDistribution needs one measurable parameter space, and a vector of population functions of arbitrary shapes has none"),
  ("phylospec.distributions.clock.StrictClock", [],
    "not a density: every rate is clockRate, a point mass, which has no density on the product of the positive reals; constant branch rates are phyloCTMCBranch_const"),
  ("phylospec.distributions.siterates", [],
    "law level only (Substitution/SiteRateLaw.lean: discreteGammaInvLaw, and integrating it out of PhyloCTMC gives the +G+I mixture likelihood, lintegral_ratesLik_discreteGammaInv): its atoms depend on the shape, so it has no density with respect to a fixed reference measure and is not a PSDistribution"),
  ("phylospec.distributions.DiscreteGamma", ["shape", "numCategories"],
    "law level only (Substitution/DiscreteGamma.lean: gammaRates, isRateMixture_gammaRates): its atoms, the class means, depend on the shape, so it has no density with respect to a fixed reference measure and is not a PSDistribution"),
  ("phylospec.distributions.tree.SkylineCoalescent", ["populationSizes", "changeTimes", "groupSizes", "taxa"],
    "with groupSizes as well as changeTimes: PhyloSpec does not say what groupSizes means when the epochs end at given times (the classic skyline, where they end at coalescent events, is its own overload, bound as classicSkylineCoalescent); CODEPhylo/phylospec#210 proposes dropping it from this overload"),
  ("phylospec.distributions.continuous.PhyloBM", ["tree", "branchRates", "siteRates"],
    "without rootValues: Brownian motion has no stationary law to draw the root from, and a flat prior on the root value gives an improper law (integrating it out is the REML likelihood, which is not a probability law on the traits); PhyloSpec does not say what the default is; CODEPhylo/phylospec#220 proposes making rootValues required"),
        ("phylospec.distributions", [], "not bound: outside PhyloSpec's primitive distributions and combinators (#5, all bound in Spec/Continuous.lean, Spec/Discrete.lean, Spec/Combinators.lean and Spec/Vector.lean); a further distribution is bound where Mathlib proves its normalisation")]

/-- Deliberate narrowings: points that PhyloSpec's types admit but a binding's Lean domain
excludes, each with its reason. `scripts/check-phylospec-map.py` reports a NARROWER finding listed
here as ACCEPTED, not as a failure, and fails on an entry that no longer matches a finding. Keys:
the definition's short name and the excluded atom exactly as the checker prints it. -/
def accepted : List (String × String × String) := [
  ("bernoulli", "p : Probability",
    "a probability outside [0, 1] is no distribution; PhyloSpec types p as Real where it means Probability"),
  ("geometric", "p : PosProbability",
    "p = 0 never succeeds, so the number of failures is infinite with probability 1 and there is no law on the naturals"),
  ("dirichlet", "len concentration = k + 1 for some natural numbers (from the Lean types)",
    "a Dirichlet on an empty vector has no simplex to live on"),
  ("dirichlet", "concentration : Fin (k + 1) → PositiveReal",
    "a concentration ≤ 0 makes the Dirichlet normaliser diverge; PhyloSpec types concentration as Vector<Real> where it means Vector<PositiveReal>"),
  ("uniform", "lower < upper (Lean constraint)",
    "lower = upper is a point mass, which has no density against Lebesgue measure; PhyloSpec allows equality (lessThanOrEqual)"),
  ("truncatedNormal", "lower < upper (Lean constraint)",
    "lower = upper truncates to a point, which has no density against Lebesgue measure"),
  ("phyloCTMCBranch", "branchRates : Fin (numBranches ι) → PositiveReal",
    "a negative rate gives a transition matrix that is not stochastic; a zero rate gives a well-defined law (P = I on that branch), excluded only because the rescaled tree must have positive branch lengths. PhyloSpec types branchRates as Vector<Real>, while its generators of branch rates (StrictClock, RelaxedClock) produce Vector<PositiveReal>"),
  ("phyloCTMCSiteBranch", "branchRates : Fin (numBranches ι) → PositiveReal",
    "a negative rate gives a transition matrix that is not stochastic; a zero rate gives a well-defined law (P = I on that branch), excluded only because the rescaled tree must have positive branch lengths. PhyloSpec types branchRates as Vector<Real>, while its generators of branch rates (StrictClock, RelaxedClock) produce Vector<PositiveReal>"),
  ("phyloCTMCSiteQFull", "branchRates : Fin (numBranches ι) → PositiveReal",
    "a negative rate gives a transition matrix that is not stochastic; a zero rate gives a well-defined law (P = I on that branch), excluded only because the rescaled tree must have positive branch lengths. PhyloSpec types branchRates as Vector<Real>, while its generators of branch rates (StrictClock, RelaxedClock) produce Vector<PositiveReal>"),
  ("phyloCTMCRates", "siteRates : Fin m → NonNegativeReal",
    "a negative site rate gives a transition matrix exp(rQt) that is not stochastic; zero is allowed (an invariant site). PhyloSpec types siteRates as Vector<Real>"),
  ("phyloCTMCSiteBranch", "siteRates : Fin m → NonNegativeReal",
    "a negative site rate gives a transition matrix exp(rQt) that is not stochastic; zero is allowed (an invariant site). PhyloSpec types siteRates as Vector<Real>"),
  ("phyloCTMCSiteQFull", "siteRates : Fin m → NonNegativeReal",
    "a negative site rate gives a transition matrix exp(rQt) that is not stochastic; zero is allowed (an invariant site). PhyloSpec types siteRates as Vector<Real>"),
  ("yuleRootAge", "rootAge : PositiveReal",
    "rootAge = 0 conditions on a tree of height 0: no tree with two or more tips has it, so there is no conditional law; PhyloSpec's NonNegativeReal should be PositiveReal (CODEPhylo/phylospec#206)"),
  ("birthDeathRootAge", "rootAge : PositiveReal",
    "rootAge = 0 conditions on a tree of height 0: no tree with two or more tips has it, so there is no conditional law; PhyloSpec's NonNegativeReal should be PositiveReal (CODEPhylo/phylospec#206)"),
  ("birthDeathRootAgeDivTurnover", "rootAge : PositiveReal",
    "rootAge = 0 conditions on a tree of height 0: no tree with two or more tips has it, so there is no conditional law; PhyloSpec's NonNegativeReal should be PositiveReal (CODEPhylo/phylospec#206)"),
  ("birthDeathRootAge", "samplingProbability : PosProbability",
    "samplingProbability = 0 samples no tips, so conditioning on the sampled tree is conditioning on an event of probability 0 (CODEPhylo/phylospec#206)"),
  ("birthDeathRootAgeDivTurnover", "samplingProbability : PosProbability",
    "samplingProbability = 0 samples no tips, so conditioning on the sampled tree is conditioning on an event of probability 0 (CODEPhylo/phylospec#206)"),
  ("birthDeathRootAgeDivTurnover", "turnover : Turnover",
    "turnover ≥ 1 makes the birth rate r / (1 − turnover) infinite or negative (CODEPhylo/phylospec#206)"),
  ("birthDeathTaxa", "samplingProbability : PosProbability",
    "samplingProbability = 0 samples no tips, so conditioning on the number of sampled tips is conditioning on an event of probability 0 (CODEPhylo/phylospec#206)"),
  ("birthDeathTaxaDivTurnover", "samplingProbability : PosProbability",
    "samplingProbability = 0 samples no tips, so conditioning on the number of sampled tips is conditioning on an event of probability 0 (CODEPhylo/phylospec#206)"),
  ("birthDeathTaxaDivTurnover", "turnover : Turnover",
    "turnover ≥ 1 makes the birth rate r / (1 − turnover) infinite or negative (CODEPhylo/phylospec#206)"),
  ("fbdGivenAges", "rootAge : PositiveReal",
    "rootAge = 0 conditions on a tree of height 0: no tree with two or more tips has it, so there is no conditional law; PhyloSpec's NonNegativeReal should be PositiveReal (CODEPhylo/phylospec#206)"),
  ("fbdGivenAgesDivTurnover", "rootAge : PositiveReal",
    "rootAge = 0 conditions on a tree of height 0: no tree with two or more tips has it, so there is no conditional law; PhyloSpec's NonNegativeReal should be PositiveReal (CODEPhylo/phylospec#206)"),
  ("fbdGivenAgesDivTurnover", "turnover : PosTurnover",
    "turnover ≥ 1 makes the birth rate r / (1 − turnover) infinite or negative (CODEPhylo/phylospec#206)"),
  ("fbdGivenAgesTaxa", "samplingProbability : PosProbability",
    "samplingProbability = 0 samples nothing at the present, where at least one taxon has its age (0): without a root age the law is conditioned on an extant taxon"),
  ("fbdGivenAgesTaxaDivTurnover", "samplingProbability : PosProbability",
    "samplingProbability = 0 samples nothing at the present, where at least one taxon has its age (0): without a root age the law is conditioned on an extant taxon"),
  ("fbdGivenAgesTaxaDivTurnover", "turnover : PosTurnover",
    "turnover ≥ 1 makes the birth rate r / (1 − turnover) infinite or negative (CODEPhylo/phylospec#206)"),
  ("exponentialAsymCoalescent", "(0 ≤ populationSize.growthRate ∨ populationSize.ancestralPopulationSize ≤ populationSize.populationSize) (Lean constraint)",
    "g < 0 with an ancestral size above the present size is the founder case, in which the size reaches zero in the past; it is a proper coalescent but deliberately not bound: with an ancestral size, BEAST X's Expansion has g ≥ 0 (CODEPhylo/phylospec#205)"),
  ("skylineCoalescent", "len populationSizes = k + 1, len changeTimes = k for some natural numbers (from the Lean types)",
    "a skyline needs at least one population size; PhyloSpec's overload does not yet tie #populationSizes to #changeTimes + 1 (CODEPhylo/phylospec#210)"),
  ("skylineCoalescent", "StrictMono changeTimes (Lean constraint)",
    "equal or decreasing change times give epochs of zero or negative length; equal times would give a well-defined law (the zero-length epoch drops out) and could be admitted by a proof that it does (CODEPhylo/phylospec#210)")]

/-- Tagged definitions whose display theorem is not proved yet, with the reason: the site shows
no formula for them. -/
def pendingDisplay : List (Name × String) := []

def ppStr (e : Expr) : MetaM String := return (← ppExpr e).pretty 100000

/-- Split a right-nested product into `n` components. -/
partial def splitProd (e : Expr) (n : Nat) : MetaM (Array Expr) := do
  if n ≤ 1 then return #[e]
  match (← whnfR e).getAppFnArgs with
  | (``Prod, #[a, b]) => return #[a] ++ (← splitProd b (n - 1))
  | _ => return #[e]

/-! ### The constraint as data

A subtype's predicate `fun a => …` is read into a small grammar, the leaves of `a` named by their
PhyloSpec argument paths (`populationSize.growthRate` for a nested generator's argument):

    term := {"arg": path} | {"const": number}
    prop := {"op": "le" | "lt" | "eq" | "ne", "lhs": term, "rhs": term}
          | {"op": "and" | "or", "args": [prop, prop]} | {"op": "not", "args": [prop]}
          | {"op": "strictMono", "arg": path}       -- a vector leaf, strictly increasing

`≥` and `>` are flipped, coercions (`Subtype.val`) are dropped. Anything else makes the whole
constraint `{"unparsed": the predicate}`. -/

/-- The leaves `[start, start + count)` that a projection chain from `a` denotes. -/
partial def leafRange (a : Expr) (n : Nat) (e : Expr) : Option (Nat × Nat) :=
  if e == a then some (0, n) else
  let sub (x : Expr) (fst : Bool) : Option (Nat × Nat) := do
    let (s, c) ← leafRange a n x
    guard (c ≥ 2)
    if fst then some (s, 1) else some (s + 1, c - 1)
  match e with
  | .proj ``Prod 0 x => sub x true
  | .proj ``Prod 1 x => sub x false
  | _ => match e.getAppFnArgs with
    | (``Prod.fst, #[_, _, x]) => sub x true
    | (``Prod.snd, #[_, _, x]) => sub x false
    | _ => none

/-- Drop coercions to the underlying value. -/
partial def stripVal (e : Expr) : Expr :=
  match e with
  | .proj ``Subtype 0 x => stripVal x
  | _ => match e.getAppFnArgs with
    | (``Subtype.val, #[_, _, x]) => stripVal x
    | _ => e

/-- A single leaf, by name. -/
def leafName (a : Expr) (names : Array String) (e : Expr) : Option String := do
  let (s, c) ← leafRange a names.size (stripVal e)
  guard (c == 1)
  names[s]?

partial def cTerm (a : Expr) (names : Array String) (e : Expr) : Option Json :=
  match leafName a names e with
  | some n => some (Json.mkObj [("arg", n)])
  | none => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, .lit (.natVal k), _]) => some (Json.mkObj [("const", k)])
    | (``Neg.neg, #[_, _, x]) => do
      let j ← cTerm a names x
      match j.getObjValAs? Int "const" with
      | .ok k => some (Json.mkObj [("const", toJson (-k))])
      | .error _ => none
    | _ => none

partial def cProp (a : Expr) (names : Array String) (e : Expr) : MetaM (Option Json) := do
  let rel (op : String) (x y : Expr) : Option Json := do
    some (Json.mkObj [("op", op), ("lhs", ← cTerm a names x), ("rhs", ← cTerm a names y)])
  let conn (op : String) (ps : List Expr) : MetaM (Option Json) := do
    let js ← ps.mapM (cProp a names)
    return (js.mapM id).map fun js => Json.mkObj [("op", op), ("args", Json.arr js.toArray)]
  match e.getAppFnArgs with
  | (``LE.le, #[_, _, x, y]) => return rel "le" x y
  | (``LT.lt, #[_, _, x, y]) => return rel "lt" x y
  | (``GE.ge, #[_, _, x, y]) => return rel "le" y x
  | (``GT.gt, #[_, _, x, y]) => return rel "lt" y x
  | (``Eq, #[_, x, y]) => return rel "eq" x y
  | (``Ne, #[_, x, y]) => return rel "ne" x y
  | (``And, #[p, q]) => conn "and" [p, q]
  | (``Or, #[p, q]) => conn "or" [p, q]
  | (``Not, #[p]) => conn "not" [p]
  | (`StrictMono, #[_, _, _, _, f]) =>  -- Mathlib's, not imported here
    lambdaTelescope f fun is b => do
      let #[i] := is | return none
      let b := stripVal b
      if b.isApp && b.appArg! == i then
        return (leafName a names b.appFn!).map fun n => Json.mkObj [("op", "strictMono"), ("arg", n)]
      else return none
  | _ => return none

/-- The predicate `p` on the product of the leaves `names`, as data. -/
def constraintJson (base p : Expr) (names : Array String) : MetaM Json :=
  withLocalDeclD `a base fun a => do
    let body ← instantiateMVars (mkApp p a).headBeta
    match ← cProp a names body with
    | some j => return j
    | none => return Json.mkObj [("unparsed", ← ppStr p)]

/-- The named value types: a single argument of one of these is exported as that type, not as a
constraint on its base. They are the subtypes among the types `scripts/check-phylospec-map.py` knows by name (`LEAN_DOM`
and `LEAN_IN`; `TimeTree` is a quotient, so never unfolded to a subtype); a new one belongs in both. -/
def valueTypes : List Name :=
  [`PhyloLean.Spec.PositiveReal, `PhyloLean.Spec.NonNegativeReal, `PhyloLean.Spec.Probability,
   `PhyloLean.Spec.PosProbability, `PhyloLean.Spec.Turnover, `PhyloLean.Spec.PosTurnover,
   `PhyloLean.Spec.PositiveInteger, `PhyloLean.Spec.Simplex, `PhyloLean.Spec.CovMatrix,
   `PhyloLean.Spec.FullTree, `PhyloLean.Spec.QMatrix]

/-- The argument types of a binding, and a constraint across them, as a string and as data. -/
def argTypes (ty : Expr) (names : Array String) :
    MetaM (Array String × Option String × Option Json) :=
  forallTelescope ty fun _ body => do
    let n := names.size
    let args := match body.getAppFnArgs with
      | (`PhyloLean.Spec.PSDistribution, #[a, _, _, _]) => some a
      | (`ProbabilityTheory.Kernel, #[a, _, _, _]) => some a
      | _ => none
    let some a := args | return (#[], none, none)
    let (base, constraint) ← do
      if n ≥ 2 then
        match (← whnfR a).getAppFnArgs with
        | (``Subtype, #[b, p]) => pure (b, some (← ppStr p, ← constraintJson b p names))
        | _ => pure (a, none)
      else
        -- a single argument: a named value type (`PositiveReal`, `Simplex`) is kept as the type;
        -- any other subtype, written inline or through an abbreviation (`CompositionArgs k`), is
        -- unfolded and its predicate read as the constraint
        if a.consumeMData.getAppFn.constName?.any (valueTypes.contains ·) then pure (a, none)
        else match (← whnfR a).getAppFnArgs with
          | (``Subtype, #[b, p]) => pure (b, some (← ppStr p, ← constraintJson b p names))
          | _ => pure (a, none)
    return (← (← splitProd base n).mapM ppStr, constraint.map (·.1), constraint.map (·.2))

/-- The PhyloSpec paths of the leaves of the arguments, in order. -/
partial def leafPaths (prefix_ : String) (as : Array PSArg) : Array String :=
  as.foldl (init := #[]) fun out a => match a with
    | .leaf n => out.push (prefix_ ++ n)
    | .gen n _ bs => out ++ leafPaths (prefix_ ++ n ++ ".") bs

/-- The types of the arguments `as`, taken in order from the leaf types `ts`: a string for a
plain argument, `{component, arguments, argumentTypes}` for a nested generator. -/
partial def nestTypes (as : Array PSArg) (ts : List String) : Array Json × List String :=
  as.foldl (init := (#[], ts)) fun (out, ts) a => match a with
    | .leaf _ => (out.push (toJson (ts.headD "")), ts.drop 1)
    | .gen _ c bs =>
      let (inner, ts) := nestTypes bs ts
      (out.push (Json.mkObj [("component", c), ("arguments", toJson (bs.map (·.name))),
        ("argumentTypes", Json.arr inner)]), ts)

/-! ### The law -/

/-- The constants of the library that `decl` unfolds to by definition: the heads of its body,
unfolded in turn, without constructors (as `bdRootKernel`, `rootIidKernel` for
`birthDeathRootAge`, not `Kernel.mk`). -/
def unfoldHeads (decl : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let ours (c : Name) : Bool := match env.getModuleIdxFor? c with
    | some i => (`PhyloLean).isPrefixOf env.header.moduleNames[i.toNat]! &&
      !(env.find? c matches some (.ctorInfo _))
    | none => false
  let some v := (← getConstInfo decl).value? | return #[decl]
  lambdaTelescope v fun _ body => do
    let mut out := #[decl]
    let mut e := body
    for _ in [0:16] do
      e ← whnfCore e
      let some c := e.getAppFn.constName? | break
      if ours c && !out.contains c then out := out.push c
      let some e' ← unfoldDefinition? e | break
      e := e'
    return out

/-- The constant of `binding`, or of what it unfolds to, that the statement of `thm` mentions. -/
def lawMentions (binding thm : Name) : MetaM (Option Name) := do
  let used := (← getConstInfo thm).type.getUsedConstants
  return (← unfoldHeads binding).find? used.contains

/-- The source of a constant: its module and the line of its declaration. -/
def declSource (env : Environment) (n : Name) : CoreM Json := do
  let mod := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let rng ← findDeclarationRanges? n
  return Json.mkObj [("module", toJson (mod.map (·.toString))),
    ("line", toJson (rng.map (·.range.pos.line)))]

/-- The Lean names that the code quoted between backquotes in `s` starts with, as in
`` `refMeasure s` ``. -/
def quotedNames (s : String) : Array String :=
  let isId (c : Char) := c.isAlphanum || c == '_' || c == '.' || c == '\'' ||
    (c.toNat > 127 && !c.isWhitespace)
  ((s.splitOn "`").toArray.zipIdx.filter (·.2 % 2 == 1)).map (fun (q, _) =>
    String.ofList (q.toList.takeWhile isId)) |>.filter fun q =>
      !q.isEmpty && !q.front.isDigit && !q.endsWith "."

/-- Resolve a quoted name in the namespaces of the library: the first that exists. -/
def resolveQuoted (env : Environment) (q : String) : Option Name :=
  let n := q.toName
  [`PhyloLean.Spec, `PhyloLean, `PhyloLean.HTree, Name.anonymous].findSome? fun ns =>
    let m := ns ++ n
    if env.contains m then some m else none

/-- A display theorem, printed. -/
def displayJson (env : Environment) (ctx : Core.Context) (d : PSDisplay) : IO Json := do
  let (j, _) ← (do
      let some ci := env.find? d.thm | throwError "unknown theorem {d.thm}"
      let (stmt, disp) ← MetaM.run' do
        let disp ← try
            Latex.display { named := Latex.namedFunctions } ci.type
          catch ex => throwError "{d.thm}: {← ex.toMessageData.toString}"
        return (← ppStr ci.type, disp)
      let src ← declSource env d.thm
      return Json.mkObj [("theorem", d.thm.toString), ("statement", stmt),
        ("module", src.getObjValD "module"), ("line", src.getObjValD "line"),
        ("latex", disp.latex), ("py", disp.py), ("kind", disp.kind),
        ("measure", disp.measure)]).toIO ctx { env }
  return j

/-- The context in which statements are printed: the library's namespaces open. -/
def printCtx : Core.Context :=
  { fileName := "<phylospec-map>"
    fileMap := default
    currNamespace := `PhyloLean.Spec
    openDecls := [.simple `PhyloLean [], .simple `MeasureTheory [], .simple `ProbabilityTheory []] }

/-- A law that is not a PhyloSpec binding, with its display theorems (`@[law_display]`). -/
def alternativeJson (env : Environment) (displays : Array PSDisplay) (decl : Name) : IO Json := do
  let doc ← findDocString? env decl
  let (src, _) ← (declSource env decl).toIO printCtx { env }
  let dj ← (displays.filter (·.binding == decl)).mapM (displayJson env printCtx)
  return Json.mkObj [("lean", decl.toString), ("doc", toJson doc),
    ("module", src.getObjValD "module"), ("line", src.getObjValD "line"),
    ("display", Json.arr dj)]

/-- The law of `e.decl`: its theorem, checked to mention the definition. -/
def lawJson (env : Environment) (e : PSEntry) (laws : Array PSLaw)
    (displays : Array PSDisplay) : IO Json := do
  let ls := laws.filter (·.binding == e.decl)
  let some l := ls[0]? | throw <| IO.userError s!"{e.decl} has no @[phylospec_law] theorem"
  if ls.size > 1 then
    throw <| IO.userError s!"{e.decl} has {ls.size} @[phylospec_law] theorems: {ls.map (·.thm)}"
  let ctx := printCtx
  let ((stmt, mentions, src, names), _) ← (do
      let some ci := env.find? l.thm | throwError "unknown theorem {l.thm}"
      let (stmt, mentions) ← MetaM.run' do
        return (← ppStr ci.type, ← lawMentions e.decl l.thm)
      let qs := (quotedNames l.«where» ++ quotedNames l.reference ++ quotedNames l.normaliser)
      let mut names : Array (String × Json) := #[]
      for q in qs do
        if names.any (·.1 == q) then continue
        if let some n := resolveQuoted env q then
          let j ← declSource env n
          names := names.push (q, j.setObjVal! "lean" (toJson n.toString))
      return (stmt, mentions, ← declSource env l.thm, names)).toIO ctx { env }
  -- the display theorems, printed
  let ds := displays.filter (·.binding == e.decl)
  let pending := (pendingDisplay.find? (·.1 == e.decl)).map (·.2)
  if ds.isEmpty && pending.isNone then
    throw <| IO.userError s!"{e.decl} has no @[phylospec_display] theorem"
  let dj ← ds.mapM (displayJson env ctx)
  let some m := mentions | throw <| IO.userError (s!"the law theorem {l.thm} of {e.decl} " ++
    s!"mentions neither {e.decl} nor a constant it unfolds to")
  return Json.mkObj [
    ("theorem", l.thm.toString),
    ("statement", stmt),
    ("module", src.getObjValD "module"),
    ("line", src.getObjValD "line"),
    ("mentions", m.toString),
    ("display", Json.arr dj),
    ("displayPending", toJson pending),
    ("where", l.«where»),
    ("reference", l.reference),
    ("normaliser", l.normaliser),
    ("names", Json.mkObj names.toList)]

/-! ### The literature -/

/-- An entry of `references.bib`: its key, its type and its fields. -/
structure BibEntry where
  key : String
  type : String
  fields : List (String × String)

def BibEntry.get (b : BibEntry) (f : String) : String := ((b.fields.find? (·.1 == f)).map (·.2)).getD ""

/-- Read `references.bib`: entries `@type{key,` followed by one `field = {value}` a line. -/
def parseBib (text : String) : Array BibEntry := Id.run do
  let mut out : Array BibEntry := #[]
  let mut cur : Option BibEntry := none
  for raw in text.splitOn "\n" do
    let l := raw.trimAscii.toString
    if l.startsWith "@" then
      match (l.drop 1).toString.splitOn "{" with
      | [t, k] => cur := some { key := (k.dropEnd 1).toString, type := t, fields := [] }
      | _ => pure ()
    else if l == "}" then
      if let some b := cur then out := out.push b
      cur := none
    else if let some b := cur then
      match l.splitOn " = {" with
      | f :: v :: rest =>
        let v := " = {".intercalate (v :: rest)
        let v := if v.endsWith "," then (v.dropEnd 1).toString else v
        let v := if v.endsWith "}" then (v.dropEnd 1).toString else v
        cur := some { b with fields := b.fields ++ [(f.trimAscii.toString, v)] }
      | _ => pure ()
  return out

/-- A field as text: the braces that protect capitals removed, `--` an en dash. -/
def bibText (s : String) : String :=
  ((s.replace "{" "").replace "}" "").replace "--" "–"

/-- `A, B and C` from BibTeX's `A and B and C`. -/
def bibAuthors (s : String) : String :=
  match (s.splitOn " and ").reverse with
  | [] => ""
  | [a] => a
  | last :: rest => ", ".intercalate rest.reverse ++ " and " ++ last

/-- The entry as a reference in prose. -/
def BibEntry.formatted (b : BibEntry) : String :=
  let g := fun f => bibText (b.get f)
  let year := if g "year" == "" then "" else s!" ({g "year"})"
  let authors := bibAuthors (g "author")
  let head := if year == "" && authors.endsWith "." then authors ++ " " else s!"{authors}{year}. "
  let vp := (if g "volume" == "" then "" else s!" {g "volume"}") ++
    (if g "pages" == "" then "" else s!", {g "pages"}")
  let tail :=
    if b.type == "article" then s!"{g "title"}. {g "journal"}{vp}."
    else if b.type == "incollection" then
      s!"{g "title"}. In {bibAuthors (g "editor")} (ed.), {g "booktitle"}, {g "publisher"}" ++
        (if g "pages" == "" then "." else s!", {g "pages"}.")
    else if b.type == "book" then
      s!"{g "title"}" ++ (if g "edition" == "" then "" else s!", {(g "edition").toLower} edition") ++
        s!". {g "publisher"}."
    else s!"{g "title"}" ++ (if g "note" == "" then "." else s!", {g "note"}.")
  head ++ tail

def BibEntry.json (b : BibEntry) : Json :=
  let opt := fun f => if b.get f == "" then Json.null else toJson (b.get f)
  let surnames := ((b.get "author").splitOn " and ").map fun a => bibText ((a.splitOn ",").headD a)
  let suffix := String.ofList (b.key.toList.reverse.takeWhile Char.isAlpha).reverse
  let year := if b.get "year" == "" then "" else b.get "year" ++ (if suffix.length == 1 then suffix else "")
  let names := match surnames with
    | [a] => a
    | [a, c] => s!"{a} and {c}"
    | a :: _ => s!"{a} et al."
    | [] => ""
  Json.mkObj [("key", b.key), ("label", (names ++ " " ++ year).trimAscii.toString),
    ("reference", b.formatted), ("doi", opt "doi"), ("url", opt "url")]

/-- The keys of the sources of a declaration: of its own `cites`, and of those that name it after
`with`. -/
def citedKeys (cs : Array PhyloLean.Citation) (n : Name) : Array String := Id.run do
  let mut out : Array String := #[]
  for c in cs do
    if c.decl == n || c.also.contains n then
      for k in c.keys do
        if !out.contains k then out := out.push k
  return out

/-- The components whose bindings must name a source: the models of phylogenetics. The
distributions of elementary probability (`Normal`, `Gamma`, …) need none. -/
def needsSource (component : String) : Bool :=
  ["phylospec.distributions.tree.", "phylospec.distributions.sequence.",
    "phylospec.distributions.clock.", "phylospec.distributions.continuous."].any
    (component.startsWith ·)

/-- The kind of a declaration, for the index: `theorem`, `definition`, `instance`, `inductive`
(structures included), `constructor`, `field` (the projections of a structure), or none for what
the index leaves out (axioms, recursors, quotients). -/
def declKind (env : Environment) (n : Name) (ci : ConstantInfo) : Option String :=
  if env.isProjectionFn n then some "field"
  else if isInstanceCore env n then some "instance"
  else match ci with
  | .thmInfo _ => some "theorem"
  | .inductInfo _ => some "inductive"
  | .ctorInfo _ => some "constructor"
  | .defnInfo _ | .opaqueInfo _ => some "definition"
  | _ => none

/-- The index of the library: every declaration of a `PhyloLean` module that is written in the
source and is not private, with its kind, module and line. What Lean generates for a declaration
(`noConfusion`, `casesOn`, `injEq`, …) has no declaration range, or that of the declaration its
name extends, and is left out. -/
def declarationIndex (env : Environment) : CoreM (Array Json) := do
  let mut out : Array (Name × Nat × Name × String) := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`PhyloLean).isPrefixOf mod do continue
    if n.isInternal || isPrivateName n then continue
    let some kind := declKind env n ci | continue
    let some rng ← findDeclarationRanges? n | continue
    let mut generated := false
    let mut p := n.getPrefix
    while !p.isAnonymous do
      if let some r ← findDeclarationRanges? p then
        if r.range.pos == rng.range.pos && env.getModuleIdxFor? p == some idx then generated := true
      p := p.getPrefix
    if generated then continue
    out := out.push (mod, rng.range.pos.line, n, kind)
  let sorted := out.qsort fun a b =>
    a.1.toString < b.1.toString || (a.1 == b.1 && (a.2.1 < b.2.1 ||
      (a.2.1 == b.2.1 && a.2.2.1.toString < b.2.2.1.toString)))
  return sorted.map fun (mod, line, n, kind) => Json.mkObj
    [("lean", n.toString), ("kind", kind), ("module", mod.toString), ("line", line)]

def entryJson (env : Environment) (laws : Array PSLaw) (displays : Array PSDisplay)
    (cites : Array PhyloLean.Citation) (bib : Array BibEntry) (e : PSEntry) : IO Json := do
  let ctx : Core.Context := { fileName := "<phylospec-map>", fileMap := default }
  let ((ty, ats, con, cj, dts, axs, rng), _) ← (do
      let some ci := env.find? e.decl | throwError "unknown declaration {e.decl}"
      let (ty, ats, con, cj, dts) ← MetaM.run' do
        let (ats, con, cj) ← argTypes ci.type (leafPaths "" e.args)
        -- the data arguments that are explicit parameters of the same name, with their types
        let dts ← forallTelescope ci.type fun xs _ => do
          let mut out : Array (String × Json) := #[]
          for x in xs do
            let d ← x.fvarId!.getDecl
            let n := d.userName.toString
            if e.data.contains n && !out.any (·.1 == n) then
              out := out.push (n, toJson (← ppStr d.type))
          return out
        return (← ppStr ci.type, ats, con, cj, dts)
      return (ty, ats, con, cj, dts, ← collectAxioms e.decl,
        ← findDeclarationRanges? e.decl)).toIO ctx { env }
  let doc ← findDocString? env e.decl
  let mod := (env.getModuleIdxFor? e.decl).map fun i => env.header.moduleNames[i.toNat]!
  -- fewer leaf types than leaves: report the plain split, for the checker to flag
  let ats := if ats.size == e.leaves then Json.arr (nestTypes e.args ats.toList).1 else toJson ats
  -- the sources: of the definition, of its law theorem and of its display theorems
  let mut keys := citedKeys cites e.decl
  for n in (laws.filter (·.binding == e.decl)).map (·.thm) ++
      (displays.filter (·.binding == e.decl)).map (·.thm) do
    for k in citedKeys cites n do
      if !keys.contains k then keys := keys.push k
  if keys.isEmpty && needsSource e.component then
    throw <| IO.userError s!"{e.decl} has no source: tag it @[cites key …], key in references.bib"
  let sources := keys.filterMap fun k => (bib.find? (·.key == k)).map (·.json)
  return Json.mkObj [
    ("sources", Json.arr sources),
    ("component", e.component),
    ("arguments", toJson (e.args.map (·.name))),
    ("argumentTypes", ats),
    ("constraint", toJson con),
    ("constraintData", toJson cj),
    ("data", toJson e.data),
    ("dataTypes", Json.mkObj dts.toList),
    ("lean", e.decl.toString),
    ("leanType", ty),
    ("doc", toJson doc),
    ("module", toJson (mod.map (·.toString))),
    ("line", toJson (rng.map (·.range.pos.line))),
    ("status", if axs.contains ``sorryAx then "stated" else "proved"),
    ("law", ← lawJson env e laws displays)]

unsafe def main (args : List String) : IO UInt32 := do
  let out := args.headD "phylolean-map.json"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `PhyloLean }] {} (loadExts := true)
  let entries := (phylospecExt.getState env).qsort fun a b =>
    a.component < b.component || (a.component == b.component &&
      (a.leaves < b.leaves || (a.leaves == b.leaves && a.decl.toString < b.decl.toString)))
  let laws := phylospecLawExt.getState env
  let displays := phylospecDisplayExt.getState env
  -- the literature: every key cited is in the bibliography, and every entry of it is cited
  let bibPath := (args.drop 1).headD "references.bib"
  let bib := parseBib (← IO.FS.readFile bibPath)
  let cites := PhyloLean.citesExt.getState env
  let mut bad := false
  for c in cites do
    for k in c.keys do
      unless bib.any (·.key == k) do
        IO.eprintln s!"phylospec-map: {c.decl} cites {k}, which is not in {bibPath}"; bad := true
  for b in bib do
    unless cites.any (·.keys.contains b.key) do
      IO.eprintln s!"phylospec-map: {b.key} of {bibPath} is cited by no declaration"; bad := true
  if bad then return 1
  let ctx : Core.Context := { fileName := "<phylospec-map>", fileMap := default }
  let mut cj : Array Json := #[]
  for c in cites do
    let mut ds : Array Json := #[]
    for n in #[c.decl] ++ c.also do
      let (src, _) ← (declSource env n).toIO ctx { env }
      ds := ds.push (src.setObjVal! "lean" (toJson n.toString))
    cj := cj.push (Json.mkObj [("declarations", Json.arr ds), ("keys", toJson c.keys),
      ("result", c.result), ("note", c.note)])
  let js ← match ← (entries.mapM (entryJson env laws displays cites bib)).toBaseIO with
    | .ok js => pure js
    | .error err => IO.eprintln s!"phylospec-map: {err}"; return 1
  -- the laws that are not PhyloSpec bindings
  let alts := lawDisplayExt.getState env
  let altNames := alts.foldl (init := #[]) fun out d =>
    if out.contains d.binding then out else out.push d.binding
  let lj ← match ← (altNames.mapM (alternativeJson env alts)).toBaseIO with
    | .ok lj => pure lj
    | .error err => IO.eprintln s!"phylospec-map: {err}"; return 1
  let (index, _) ← (declarationIndex env).toIO ctx { env }
  let ac := accepted.map fun (d, a, r) =>
    Json.mkObj [("lean", d), ("atom", a), ("reason", r)]
  let un := unformalised.map fun (c, a, r) =>
    Json.mkObj [("component", c), ("arguments", toJson a), ("reason", r)]
  IO.FS.writeFile out ((Json.mkObj [("library", "phylolean"), ("entries", Json.arr js), ("laws", Json.arr lj),
    ("unformalised", Json.arr un.toArray), ("accepted", Json.arr ac.toArray),
    ("citations", Json.arr cj), ("references", Json.arr (bib.map (·.json))),
    ("declarations", Json.arr index)]).pretty ++ "\n")
  IO.println s!"wrote {js.size} entries to {out}"
  return 0
