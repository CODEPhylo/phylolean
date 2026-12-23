import Lean

/-!
# The `cites` attribute

Says where a result was first stated or proved, beside the declaration that states it here:

    @[cites kingman1982a tavare1984
      "the density of the coalescent, `∏ (1/θ) exp(-C(k, 2) Δt / θ)`"
      "for a constant size; the form with dated tips is in Rodrigo and Felsenstein (1999)"
      with stepDens_eq_lineages]
    theorem treePrior_eq_withDensity …

The identifiers after `cites` are keys of `references.bib`, the single bibliography of the
repository. The first string, if there is one, says what the result is; the second how the
statement here differs from the source, or where in the source it is. The declarations after
`with` state the same result with the same sources: they are resolved here, so they are declared
before the one that carries the attribute. A declaration may carry several `cites`.

On a definition tagged `@[phylospec]` the keys are the sources of the model: `lake exe
phylospec-map` writes them, with those of its law and display theorems, into
`phylolean-map.json`, and fails if a key is not in `references.bib` or a tagged definition has no
source. The site's references page and the literature of each model are generated from these
attributes; nothing about the literature is written by hand elsewhere. Only Lean is imported.
-/

open Lean

namespace PhyloLean

/-- A `cites` attribute: the sources of the result that a declaration states. -/
structure Citation where
  /-- The declaration carrying the attribute. -/
  decl : Name
  /-- Keys of `references.bib`. -/
  keys : Array String
  /-- What the result is, in prose with Lean names between backquotes; empty if not given. -/
  result : String
  /-- How the statement differs from the source, or where in the source it is; empty if not given. -/
  note : String
  /-- Other declarations stating the same result. -/
  also : Array Name
  deriving Inhabited, Repr

initialize citesExt : SimplePersistentEnvExtension Citation (Array Citation) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- `@[cites key₁ key₂ … "result" "note" with decl₁ decl₂ …]`: the sources of a result. -/
syntax (name := citesAttr)
  "cites" (ppSpace ident)+ (ppSpace str (ppSpace str)?)? (" with" (ppSpace ident)+)? : attr

initialize registerBuiltinAttribute {
  name := `citesAttr
  descr := "the sources in the literature of the result that this declaration states"
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    match stx with
    | `(attr| cites $ks:ident* $[$r:str $[$n:str]?]? $[with $ds:ident*]?) =>
      let also ← (ds.getD #[]).mapM fun d => Elab.realizeGlobalConstNoOverloadWithInfo d
      let note := match n with
        | some (some n) => n.getString
        | _ => ""
      modifyEnv fun env => citesExt.addEntry env
        { decl, keys := ks.map (·.getId.toString), result := (r.map (·.getString)).getD "",
          note, also }
    | _ => Lean.Elab.throwUnsupportedSyntax
}

end PhyloLean
