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

    @[phylospec_law yule r"where" r"reference" r"normaliser"]
    theorem yule_law … : (yule hn).law b = yuleTaxaPrior b.1

on the theorem that states the law of the tagged definition `yule`, with three pieces of prose: the
notation of its density (what is random, what is given, what the symbols are), the reference
measure it is a density on, and its normalising constant. The prose has inline math between `$`s
and Lean names between backquotes; it explains, and is not checked by Lean. **The formula of the
density is not written here**: it is generated from the statement of the binding's display
theorems (below). The definition is resolved here and must be tagged `@[phylospec]`;
`lake exe phylospec-map` checks that the theorem's statement mentions it (or a constant it unfolds
to by definition) and fails if a tagged definition has no law.

### The display theorems of a tagged definition

    @[phylospec_display yule]
    theorem yule_density … : (yule hn).dens b t = ENNReal.ofReal (2 ^ (n - 1) / (n - 1)! * …)

on a proved theorem that states the density of the tagged definition in textbook form, or the
definition of a function that the density mentions (`F(t) = …`). `lake exe phylospec-map` prints
the statement as LaTeX with the printer of `Spec/Latex.lean`, a walk of the term over a fixed table
of notations, and fails if the statement has a head symbol that is not in the table. A definition
may have several display theorems; they are shown in the order of their declaration, the density
first. -/

/-- The law of a tagged definition. -/
structure PSLaw where
  /-- The theorem stating the law. -/
  thm : Name
  /-- The tagged definition whose law it is. -/
  binding : Name
  /-- The notation of the density, what is random and what is given. -/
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

/-- `@[phylospec_law binding "where" "reference" "normaliser"]` on a law theorem. -/
syntax (name := phylospecLawAttr)
  "phylospec_law " ident ppSpace str ppSpace str ppSpace str : attr

initialize registerBuiltinAttribute {
  name := `phylospecLawAttr
  descr := "the theorem stating the law of a @[phylospec] definition, with its notation in prose"
  applicationTime := .afterTypeChecking
  add := fun thm stx _kind => do
    match stx with
    | `(attr| phylospec_law $b:ident $w:str $r:str $n:str) =>
      let env ← getEnv
      unless (env.find? thm).any (fun c => c matches .thmInfo _) do
        throwError "@[phylospec_law]: {thm} is not a theorem"
      let binding ← Elab.realizeGlobalConstNoOverloadWithInfo b
      unless (phylospecExt.getState env).any (·.decl == binding) do
        throwError "@[phylospec_law]: {binding} is not tagged @[phylospec]"
      modifyEnv fun env => phylospecLawExt.addEntry env
        { thm, binding, «where» := w.getString, reference := r.getString,
          normaliser := n.getString }
    | _ => Lean.Elab.throwUnsupportedSyntax
}

/-- A display theorem of a tagged definition. -/
structure PSDisplay where
  /-- The theorem whose statement is displayed. -/
  thm : Name
  /-- The tagged definition whose density it states. -/
  binding : Name
  deriving Inhabited, Repr

initialize phylospecDisplayExt : SimplePersistentEnvExtension PSDisplay (Array PSDisplay) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- `@[phylospec_display binding …]` on a theorem stating the density of `binding` in textbook
form, or the definition of a symbol that its density names; a symbol shared by several bindings
(`k_i`, the lineages in an interval) names them all. -/
syntax (name := phylospecDisplayAttr) "phylospec_display" (ppSpace ident)+ : attr

initialize registerBuiltinAttribute {
  name := `phylospecDisplayAttr
  descr := "a proved statement of the density of a @[phylospec] definition, printed as LaTeX"
  applicationTime := .afterTypeChecking
  add := fun thm stx _kind => do
    match stx with
    | `(attr| phylospec_display $bs:ident*) =>
      let env ← getEnv
      unless (env.find? thm).any (fun c => c matches .thmInfo _) do
        throwError "@[phylospec_display]: {thm} is not a theorem"
      for b in bs do
        let binding ← Elab.realizeGlobalConstNoOverloadWithInfo b
        unless (phylospecExt.getState (← getEnv)).any (·.decl == binding) do
          throwError "@[phylospec_display]: {binding} is not tagged @[phylospec]"
        modifyEnv fun env => phylospecDisplayExt.addEntry env { thm, binding }
    | _ => Lean.Elab.throwUnsupportedSyntax
}

/-! ### The display theorems of a law that is not a PhyloSpec binding

    @[law_display fossilizedBirthDeath]
    theorem fossilizedBirthDeath_density … : fossilizedBirthDeath (…) = …

as `@[phylospec_display]`, for a definition of the library that is not tagged `@[phylospec]`: a law
that PhyloSpec has no component for, or an alternative reading of one. `lake exe phylospec-map`
prints the statements with the same printer, under the key `laws` of the map, so the scripts check
the printed formulas as they check those of the bindings. -/

/-- The display theorems of the definitions that are not PhyloSpec bindings. -/
initialize lawDisplayExt : SimplePersistentEnvExtension PSDisplay (Array PSDisplay) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- `@[law_display law …]` on a theorem stating the density of `law`, a definition that is not
tagged `@[phylospec]`, in textbook form, or the definition of a symbol that its density names. -/
syntax (name := lawDisplayAttr) "law_display" (ppSpace ident)+ : attr

initialize registerBuiltinAttribute {
  name := `lawDisplayAttr
  descr := "a proved statement of the density of a law that is not a @[phylospec] definition"
  applicationTime := .afterTypeChecking
  add := fun thm stx _kind => do
    match stx with
    | `(attr| law_display $bs:ident*) =>
      let env ← getEnv
      unless (env.find? thm).any (fun c => c matches .thmInfo _) do
        throwError "@[law_display]: {thm} is not a theorem"
      for b in bs do
        let binding ← Elab.realizeGlobalConstNoOverloadWithInfo b
        if (phylospecExt.getState (← getEnv)).any (·.decl == binding) then
          throwError "@[law_display]: {binding} is tagged @[phylospec]: use phylospec_display"
        modifyEnv fun env => lawDisplayExt.addEntry env { thm, binding }
    | _ => Lean.Elab.throwUnsupportedSyntax
}

end PhyloLean.Spec
