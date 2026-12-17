import PhyloLean.Spec.Attr

/-!
# `phylospec-map`: export the PhyloSpec mapping

    lake exe phylospec-map [output.json]

Loads the environment of the built library and writes, for each definition tagged
`@[phylospec ...]` (`PhyloLean/Spec/Attr.lean`):

| Field | Meaning |
|---|---|
| `component`, `arguments`, `data` | the PhyloSpec component and the names of its random and data arguments |
| `lean`, `leanType` | the Lean definition and its type |
| `argumentTypes` | the Lean type of each random argument, splitting the argument type (a `PSDistribution Args T` or `Kernel Args T`) into its product components |
| `constraint` | a constraint across the arguments, when `Args` is a subtype of the product |
| `status` | `proved` if the definition and everything it uses have no `sorry`, `stated` otherwise |

and the distribution overloads of PhyloSpec that phylolean does not formalise, with the reason
(`unformalised`). `scripts/check-phylospec-map.py` checks the result against PhyloSpec's
`phylospec-core-component-library.json`. Default output: `phylolean-map.json`.
-/

open Lean Meta PhyloLean.Spec

/-- PhyloSpec distribution overloads with no formal meaning here yet: component, the arguments
named, and the reason. -/
def unformalised : List (String × List String × String) := [
  ("phylospec.distributions.tree.BirthDeath", ["birthRate", "deathRate", "samplingProbability", "taxa"],
    "without rootAge: the origin-conditioned prior exists (birthDeathOrigin) but PhyloSpec has no origin argument"),
  ("phylospec.distributions.tree.BirthDeath", ["diversificationRate", "turnover", "samplingProbability", "taxa"],
    "without rootAge, as above"),
  ("phylospec.distributions.tree.FossilizedBirthDeath", ["speciationRate", "extinctionRate", "serialSamplingRate", "samplingProbability", "taxa"],
    "without rootAge; and sampled ancestors throughout"),
  ("phylospec.distributions.tree.FossilizedBirthDeath", ["diversificationRate", "turnover", "serialSamplingRate", "samplingProbability", "rootAge", "taxa"],
    "the diversification-turnover parameterisation is not bound yet"),
  ("phylospec.distributions.tree.Coalescent", ["populationSize: PopulationFunction", "taxa"],
    "bound but untagged (Spec/PopulationFunctions.lean: popCoalescent, coalescentCond): the population function is a nested generator, which the exporter cannot match"),
  ("phylospec.distributions.tree.SkylineCoalescent", ["populationSizes", "changeTimes", "taxa"],
    "bound but untagged (skylineCoalescent): vector arguments are not yet known to the exporter"),
  ("phylospec.distributions.tree.SkylineCoalescent", [], "the groupSizes overload (Bayesian skyline, epochs depending on the tree) is not formalised"),
  ("phylospec.distributions.sequence.PhyloCTMC", ["siteRates", "branchRates", "rate"],
    "site and branch rates are not formalised"),
  ("phylospec.distributions.sequence.PhyloCTMC", ["siteQMatrices"], "per-site Q-matrices are not formalised"),
  ("phylospec.distributions.continuous", [], "continuous trait models are not formalised"),
  ("phylospec.distributions.clock", [], "clock models are not formalised"),
  ("phylospec.distributions.siterates", [], "site-rate models are not formalised"),
  ("phylospec.distributions", [], "the standard distributions (Normal, Gamma, ...) are Mathlib's; their bindings are not written yet")]

def ppStr (e : Expr) : MetaM String := return (← ppExpr e).pretty 100000

/-- Split a right-nested product into `n` components. -/
partial def splitProd (e : Expr) (n : Nat) : MetaM (Array Expr) := do
  if n ≤ 1 then return #[e]
  match (← whnfR e).getAppFnArgs with
  | (``Prod, #[a, b]) => return #[a] ++ (← splitProd b (n - 1))
  | _ => return #[e]

/-- The argument types of a binding and a constraint across them. -/
def argTypes (ty : Expr) (n : Nat) : MetaM (Array String × Option String) :=
  forallTelescope ty fun _ body => do
    let args := match body.getAppFnArgs with
      | (`PhyloLean.Spec.PSDistribution, #[a, _, _, _]) => some a
      | (`ProbabilityTheory.Kernel, #[a, _, _, _]) => some a
      | _ => none
    let some a := args | return (#[], none)
    let (base, constraint) ← do
      if n ≥ 2 then
        match (← whnfR a).getAppFnArgs with
        | (``Subtype, #[b, p]) => pure (b, some (← ppStr p))
        | _ => pure (a, none)
      else pure (a, none)
    return (← (← splitProd base n).mapM ppStr, constraint)

def entryJson (env : Environment) (e : PSEntry) : IO Json := do
  let ctx : Core.Context := { fileName := "<phylospec-map>", fileMap := default }
  let ((ty, ats, con, axs), _) ← (do
      let some ci := env.find? e.decl | throwError "unknown declaration {e.decl}"
      let (ty, ats, con) ← MetaM.run' do
        let (ats, con) ← argTypes ci.type e.args.size
        return (← ppStr ci.type, ats, con)
      return (ty, ats, con, ← collectAxioms e.decl)).toIO ctx { env }
  return Json.mkObj [
    ("component", e.component),
    ("arguments", toJson e.args),
    ("argumentTypes", toJson ats),
    ("constraint", toJson con),
    ("data", toJson e.data),
    ("lean", e.decl.toString),
    ("leanType", ty),
    ("status", if axs.contains ``sorryAx then "stated" else "proved")]

unsafe def main (args : List String) : IO UInt32 := do
  let out := args.headD "phylolean-map.json"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `PhyloLean }] {} (loadExts := true)
  let entries := (phylospecExt.getState env).qsort fun a b =>
    a.component < b.component || (a.component == b.component && a.args.size < b.args.size)
  let js ← entries.mapM (entryJson env)
  let un := unformalised.map fun (c, a, r) =>
    Json.mkObj [("component", c), ("arguments", toJson a), ("reason", r)]
  IO.FS.writeFile out ((Json.mkObj [("library", "phylolean"), ("entries", Json.arr js),
    ("unformalised", Json.arr un.toArray)]).pretty ++ "\n")
  IO.println s!"wrote {js.size} entries to {out}"
  return 0
