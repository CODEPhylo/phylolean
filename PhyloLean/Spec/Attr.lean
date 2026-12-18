import Lean

/-!
# The `phylospec` attribute

Tags a Lean definition as the meaning of an overload of a PhyloSpec component:

    @[phylospec "phylospec.distributions.tree.Yule" "birthRate,rootAge" "taxa"]

the component's qualified name, the names of the arguments in the order of the components of the
definition's argument type (a `PSDistribution Args T` or a `Kernel Args T`, `Args` a nested product
or a subtype of one), and optionally the names of the arguments that are data, parameters of the
definition rather than random arguments (such as `taxa`). `lake exe phylospec-map` writes all the
tagged definitions to `phylolean-map.json`.

An argument that is the value of a nested generator is written `name=generator(arg1,arg2)`:

    @[phylospec "phylospec.distributions.tree.Coalescent"
      "populationSize=phylospec.functions.coalescent.\
        exponentialPopulationFunction(populationSize,growthRate)" "taxa"]

is `Coalescent(populationSize = exponentialPopulationFunction(populationSize, growthRate), taxa)`.
The generator's own arguments take the next components of the argument type, in order: the
components are the leaves of the arguments, read left to right. Whitespace in the argument string is
ignored. Only Lean is imported here, so the exporter can load the library's environment without
linking it.
-/

open Lean

namespace PhyloLean.Spec

/-- A random argument of a tagged definition: a name, or a name whose value is a nested
generator applied to its own arguments. -/
inductive PSArg where
  | leaf (name : String)
  | gen (name component : String) (args : Array PSArg)
  deriving Inhabited, Repr

/-- The argument's name. -/
def PSArg.name : PSArg → String
  | .leaf n => n
  | .gen n _ _ => n

/-- The number of components of the argument type that the argument takes. -/
partial def PSArg.leaves : PSArg → Nat
  | .leaf _ => 1
  | .gen _ _ as => as.foldl (fun k a => k + a.leaves) 0

/-- A tagged definition. -/
structure PSEntry where
  /-- The Lean definition. -/
  decl : Name
  /-- The PhyloSpec component, e.g. `phylospec.distributions.tree.Yule`. -/
  component : String
  /-- The random arguments, in the order of the components of the argument type. -/
  args : Array PSArg
  /-- The names of the data arguments. -/
  data : Array String
  deriving Inhabited, Repr

initialize phylospecExt : SimplePersistentEnvExtension PSEntry (Array PSEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- The number of components of the argument type that the entry's arguments take. -/
def PSEntry.leaves (e : PSEntry) : Nat := e.args.foldl (fun k a => k + a.leaves) 0

/-- `@[phylospec "component" "arg1,arg2" "data1"]`; an argument may be `name=generator(args)`. -/
syntax (name := phylospecAttr) "phylospec " str (ppSpace str)? (ppSpace str)? : attr

private def splitNames (s : String) : Array String :=
  ((s.splitOn ",").map (fun t => (t.trimAscii).toString) |>.filter (· ≠ "")).toArray

/-- Split at the commas outside parentheses. -/
private def splitTop (cs : List Char) : List (List Char) :=
  let (acc, cur, _) := cs.foldl (init := (([] : List (List Char)), ([] : List Char), (0 : Nat)))
    fun (acc, cur, d) c =>
      if c == ',' && d == 0 then (cur.reverse :: acc, [], d)
      else if c == '(' then (acc, c :: cur, d + 1)
      else if c == ')' then (acc, c :: cur, d - 1)
      else (acc, c :: cur, d)
  (cur.reverse :: acc).reverse.filter (· ≠ [])

/-- Parse `a,b=gen(c,d),e`, whitespace removed. -/
private partial def parseArgs (cs : List Char) : Except String (Array PSArg) :=
  (splitTop cs).toArray.mapM fun item =>
    match item.span (· != '(') with
    | (h, []) =>
      if h.contains '=' || h.contains ')' then .error s!"malformed argument {String.ofList item}"
      else .ok (.leaf (String.ofList h))
    | (h, _ :: rest) =>
      match h.span (· != '='), rest.getLast? with
      | (n, _ :: g), some ')' =>
        if n.isEmpty || g.isEmpty then .error s!"malformed argument {String.ofList item}"
        else return .gen (String.ofList n) (String.ofList g) (← parseArgs rest.dropLast)
      | _, _ => .error s!"malformed argument {String.ofList item}: expected name=generator(args)"

initialize registerBuiltinAttribute {
  name := `phylospecAttr
  descr := "the PhyloSpec component overload that this definition gives a meaning to"
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    match stx with
    | `(attr| phylospec $c:str $[$a:str]? $[$d:str]?) =>
      let args ← match a with
        | none => pure #[]
        | some a => match parseArgs (a.getString.toList.filter (!·.isWhitespace)) with
          | .ok args => pure args
          | .error msg => throwError "@[phylospec]: {msg}"
      let data := (d.map fun d => splitNames d.getString).getD #[]
      modifyEnv fun env => phylospecExt.addEntry env { decl, component := c.getString, args, data }
    | _ => Lean.Elab.throwUnsupportedSyntax
}

/-! ### The law of a tagged definition

    @[phylospec_law yule r"latex" r"where" r"reference" r"normaliser"]
    theorem yule_law … : (yule hn).law b = yuleTaxaPrior b.1

on the theorem that states the law of the tagged definition `yule`: a human rendering of the law
in LaTeX (display math), the notation it uses, the reference measure it is a density on, and its
normalising constant. The last three are prose with inline math between `$`s and Lean names
between backquotes. The rendering is not checked by Lean; the theorem is the authority. The
definition is resolved here and must be tagged `@[phylospec]`; `lake exe phylospec-map` checks
that the theorem's statement mentions it (or a constant it unfolds to by definition) and fails if
a tagged definition has no law. -/

/-- The law of a tagged definition. -/
structure PSLaw where
  /-- The theorem stating the law. -/
  thm : Name
  /-- The tagged definition whose law it is. -/
  binding : Name
  /-- The law, in LaTeX (display math). -/
  latex : String
  /-- The notation of `latex`, what is random and what is given. -/
  «where» : String
  /-- The reference measure. -/
  reference : String
  /-- The normalising constant. -/
  normaliser : String
  deriving Inhabited, Repr

initialize phylospecLawExt : SimplePersistentEnvExtension PSLaw (Array PSLaw) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- `@[phylospec_law binding "latex" "where" "reference" "normaliser"]` on a law theorem. -/
syntax (name := phylospecLawAttr)
  "phylospec_law " ident ppSpace str ppSpace str ppSpace str ppSpace str : attr

initialize registerBuiltinAttribute {
  name := `phylospecLawAttr
  descr := "the theorem stating the law of a @[phylospec] definition, with a rendering in LaTeX"
  applicationTime := .afterTypeChecking
  add := fun thm stx _kind => do
    match stx with
    | `(attr| phylospec_law $b:ident $l:str $w:str $r:str $n:str) =>
      let env ← getEnv
      unless (env.find? thm).any (fun c => c matches .thmInfo _) do
        throwError "@[phylospec_law]: {thm} is not a theorem"
      let binding ← Elab.realizeGlobalConstNoOverloadWithInfo b
      unless (phylospecExt.getState env).any (·.decl == binding) do
        throwError "@[phylospec_law]: {binding} is not tagged @[phylospec]"
      modifyEnv fun env => phylospecLawExt.addEntry env
        { thm, binding, latex := l.getString, «where» := w.getString, reference := r.getString,
          normaliser := n.getString }
    | _ => Lean.Elab.throwUnsupportedSyntax
}

end PhyloLean.Spec
