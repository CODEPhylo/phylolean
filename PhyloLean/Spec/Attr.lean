import Lean

/-!
# The `phylospec` attribute

Tags a Lean definition as the meaning of an overload of a PhyloSpec component:

    @[phylospec "phylospec.distributions.tree.Yule" "birthRate,rootAge" "taxa"]

the component's qualified name, the names of the arguments in the order of the components of the
definition's argument type (a `PSDistribution Args T` or a `Kernel Args T`, `Args` a nested product
or a subtype of one), and optionally the names of the arguments that are data, parameters of the
definition rather than random arguments (such as `taxa`). `lake exe phylospec-map` writes all the
tagged definitions to `phylolean-map.json`. Only Lean is imported here, so the exporter can load
the library's environment without linking it.
-/

open Lean

namespace PhyloLean.Spec

/-- A tagged definition. -/
structure PSEntry where
  /-- The Lean definition. -/
  decl : Name
  /-- The PhyloSpec component, e.g. `phylospec.distributions.tree.Yule`. -/
  component : String
  /-- The names of the random arguments, in the order of the components of the argument type. -/
  args : Array String
  /-- The names of the data arguments. -/
  data : Array String
  deriving Inhabited, Repr

initialize phylospecExt : SimplePersistentEnvExtension PSEntry (Array PSEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- `@[phylospec "component" "arg1,arg2" "data1"]`. -/
syntax (name := phylospecAttr) "phylospec " str (ppSpace str)? (ppSpace str)? : attr

private def splitNames (s : String) : Array String :=
  ((s.splitOn ",").map (fun t => (t.trimAscii).toString) |>.filter (· ≠ "")).toArray

initialize registerBuiltinAttribute {
  name := `phylospecAttr
  descr := "the PhyloSpec component overload that this definition gives a meaning to"
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    match stx with
    | `(attr| phylospec $c:str $[$a:str]? $[$d:str]?) =>
      let args := (a.map fun a => splitNames a.getString).getD #[]
      let data := (d.map fun d => splitNames d.getString).getD #[]
      modifyEnv fun env => phylospecExt.addEntry env { decl, component := c.getString, args, data }
    | _ => Lean.Elab.throwUnsupportedSyntax
}

end PhyloLean.Spec
