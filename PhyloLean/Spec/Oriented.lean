import PhyloLean.BirthDeath.Forward.OrientedSALaws
import PhyloLean.Spec.ClassicSkyline
import PhyloLean.Spec.PopulationFunctions

/-!
# The tree priors on oriented trees

A tree prior is stated on labelled **unoriented** time-trees: the bindings of `Spec/Bindings.lean`
are laws on `TimeTree ι` with a density against `refMeasure s`, of mass one there, and that density
is the reference. It is the mathematical object, what `PhyloCTMC` reads, and the space the tree
moves of an engine sample: an engine stores a left and a right child at each node and Newick
writes them, but its moves do not make the stored orientations of a tree equally likely. This file
gives each binding its oriented form, on labelled oriented time-trees (the oriented tree space
`OrientedSATree`, `BirthDeath/OrientedSA`): the form in which a tree prior is compared with a
model that is oriented in itself, one that tells the two children of a node apart.

`D.oriented s` is the distribution `D` with the orientation of the tree chosen uniformly at random:
a `PSDistribution` on `OrientedSATree ι`, with the reference measure `orientedSARef s` and the
density

  `dens a o = D.dens a (the tree of o) / 2 ^ (n - 1)`

on the trees with no sampled ancestor, `0` elsewhere. Each unoriented tree has `2 ^ (n - 1)`
orientations, so the log-density on oriented trees is the log-density on unoriented trees less
`(n - 1) log 2`: the same constant for every tree on `n` taxa. Forgetting the orientation gives the
law of `D` back (`map_forget_oriented_law`), so nothing about the tree but its orientation changes.

| Object | Meaning |
|---|---|
| `D.oriented s hs href` | `D`, a density against `refMeasure s`, on oriented trees |
| `coalescentOriented`, `yuleOriented`, … | the oriented form of each tree binding that is a `PSDistribution` |

| Theorem | Statement |
|---|---|
| `orientLaw_univ`, `isProbabilityMeasure_orientLaw` | orienting uniformly keeps the total mass |
| `oriented_dens` | **the density on an oriented tree with no sampled ancestor is the unoriented density over `2 ^ (n - 1)`** |
| `oriented_law` | the law is the law of `D` with the orientation uniform |
| `map_forget_oriented_law` | **forgetting the orientation gives the law of `D`** |

`BirthDeath(…, rootAge)` and `Yule(birthRate, rootAge)` fix the root height, so they are Markov
kernels with no density against `refMeasure`. Oriented uniformly they are, for each orientation of
each ranked tree, the density of the heights below the root over `2 ^ (n - 1)`
(`orientLaw_rootIidPrior`, `orientLaw_birthDeathRootAge`, `orientLaw_yuleRootAge`), and forgetting
the orientation gives the binding back (`map_forget_orientLaw_birthDeathRootAge`,
`map_forget_orientLaw_yuleRootAge`).

Not covered here: the fossilized birth-death bindings. The transfer for the fossilized birth-death
laws given the ages and given the taxa is in `BirthDeath/Forward/OrientedSALaws`
(`map_orientJoint_fbdRootTaxaLaw`, …).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PhyloLean

namespace OrientedSATree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Orienting uniformly at random keeps the total mass. -/
theorem orientLaw_univ (μ : Measure (SATree ι)) : orientLaw μ Set.univ = μ Set.univ := by
  have h : ∀ ε : Fin (Fintype.card ι - 1) → Bool, μ.map (orientSA ε) Set.univ = μ Set.univ :=
    fun ε => by rw [Measure.map_apply (measurable_orientSA ε) MeasurableSet.univ, Set.preimage_univ]
  rw [orientLaw, smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [h, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  rw [← mul_assoc]
  push_cast
  rw [ENNReal.inv_mul_cancel two_pow_ne_zero' two_pow_ne_top', one_mul]

instance isProbabilityMeasure_orientLaw (μ : Measure (SATree ι)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (orientLaw μ) :=
  ⟨by rw [orientLaw_univ, measure_univ]⟩

instance sFinite_orientedSARef (d : ι → ℝ) : SFinite (orientedSARef d) := by
  unfold orientedSARef
  infer_instance

/-! ### The priors conditioned on the root age

`rootIidPrior g R` fixes the root height, so it has no density against `refMeasure`. It is still a
sum over the ranked trees of a density on the heights below the root, and orienting it uniformly
gives the same sum over the oriented ranked trees with the density over `2 ^ (n - 1)`. -/

/-- Almost every tree of the prior conditioned on the root age is, with no sampled ancestor, the
image of each of its orientations. -/
theorem ae_rootIidPrior_forget {g : ℝ → ℝ≥0∞} {R : ℝ} (hg : Measurable g) (hR : 0 < R)
    (hgR : ∀ x, R ≤ x → g x = 0) :
    ∀ᵐ t ∂rootIidPrior (ι := ι) g R,
      ∀ ε, forget (orientSA ε ((∅ : Finset ι), t)) = ((∅ : Finset ι), t) := by
  have hS : MeasurableSet {t : TimeTree ι |
      ∀ ε, forget (orientSA ε ((∅ : Finset ι), t)) = ((∅ : Finset ι), t)} :=
    measurable_prodMk_left (measurableSet_forget_orientSA (ι := ι))
  rw [rootIidPrior, Measure.ae_sum_iff]
  intro r
  refine (ae_map_iff (measurable_treeOfRootHeights' r.1 R).aemeasurable hS).2 ?_
  rw [ae_withDensity_iff (measurable_rootDens hg)]
  refine Filter.Eventually.of_forall fun y hy ε => ?_
  obtain ⟨hP, hyR⟩ := mem_of_rootDens_ne_zero hgR hy
  have hx := posIncr_subset_validHeights r (rootHeights_mem_posIncr hR hP hyR)
  have e : saTimes (fun _ : ι => (0 : ℝ)) ∅ = fun _ => 0 := by
    funext i; simp [saTimes]
  have h := (orientSA_spec (fitsAncestors_empty r.1) (d := fun _ : ι => (0 : ℝ))
    (fun _ => le_rfl) (x := rootHeights R y) (by rw [e]; exact hx) (by simp) ε).2.2
  rw [e] at h
  exact h

/-- **The prior conditioned on the root age, oriented uniformly, forgets to the prior.** -/
theorem map_forget_orientLaw_rootIidPrior {g : ℝ → ℝ≥0∞} {R : ℝ} (hg : Measurable g)
    (hR : 0 < R) (hgR : ∀ x, R ≤ x → g x = 0) :
    (orientLaw ((rootIidPrior (ι := ι) g R).map (Prod.mk ∅))).map (fun o => (forget o).2)
      = rootIidPrior g R := by
  have h : (fun o : OrientedSATree ι => (forget o).2) = Prod.snd ∘ forget := rfl
  have hae : ∀ᵐ p ∂(rootIidPrior (ι := ι) g R).map (Prod.mk (∅ : Finset ι)),
      ∀ ε, forget (orientSA ε p) = p :=
    (ae_map_iff measurable_prodMk_left.aemeasurable measurableSet_forget_orientSA).2
      (ae_rootIidPrior_forget hg hR hgR)
  rw [h, ← Measure.map_map measurable_snd measurable_forget, map_forget_orientLaw hae,
    Measure.map_map measurable_snd measurable_prodMk_left]
  exact Measure.map_id

/-- **The prior conditioned on the root age on oriented trees, written out**: for each orientation
`ε` of each ranked tree `r`, the heights below the root have the density of the unoriented prior
over `2 ^ (n - 1)`. -/
theorem orientLaw_rootIidPrior {g : ℝ → ℝ≥0∞} (hg : Measurable g) (R : ℝ) :
    orientLaw ((rootIidPrior (ι := ι) g R).map (Prod.mk ∅))
      = Measure.sum fun ε : Fin (Fintype.card ι - 1) → Bool =>
        Measure.sum fun r : RankedTrees ι =>
          ((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).withDensity fun y =>
            (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * rootDens (ι := ι) g y).map fun y =>
              orientSA ε ((∅ : Finset ι),
                treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights R y)) := by
  ext S hS
  have hT : ∀ r : RankedTrees ι, Measurable fun y : Fin (Fintype.card ι - 2) → ℝ =>
      treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights R y) :=
    fun r => measurable_treeOfRootHeights' r.1 R
  have hm : ∀ (ε : Fin (Fintype.card ι - 1) → Bool) (r : RankedTrees ι),
      Measurable fun y : Fin (Fintype.card ι - 2) → ℝ => orientSA ε ((∅ : Finset ι),
        treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights R y)) :=
    fun ε r => (measurable_orientSA ε).comp (measurable_prodMk_left.comp (hT r))
  have hS' : ∀ ε : Fin (Fintype.card ι - 1) → Bool,
      MeasurableSet (Prod.mk (∅ : Finset ι) ⁻¹' (orientSA ε ⁻¹' S)) :=
    fun ε => measurable_prodMk_left ((measurable_orientSA ε) hS)
  rw [orientLaw, smul_apply, Measure.sum_apply _ hS, Measure.sum_apply _ hS, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun ε => ?_
  rw [Measure.map_apply (measurable_orientSA ε) hS, Measure.map_apply measurable_prodMk_left
    ((measurable_orientSA ε) hS), rootIidPrior, Measure.sum_apply _ (hS' ε),
    Measure.sum_apply _ hS, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun r => ?_
  rw [Measure.map_apply (hT r) (hS' ε), Measure.map_apply (hm ε r) hS,
    withDensity_apply _ ((hT r) (hS' ε)), withDensity_apply _ ((hm ε r) hS),
    ← lintegral_const_mul _ (measurable_rootDens hg)]
  rfl

end OrientedSATree

namespace Spec

open OrientedSATree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {Args : Type*} [MeasurableSpace Args]

namespace PSDistribution

/-- **A tree prior on oriented trees.** A distribution on time-trees with a density against
`refMeasure s`, the orientation of the tree chosen uniformly at random: a distribution on the
oriented tree space, with the reference measure `orientedSARef s` and the density of `D` over
`2 ^ (n - 1)` on the trees with no sampled ancestor. It is what a tree prior is compared through
with a model that tells the two children of a node apart, such as the fossilized birth-death model
for stratigraphic ranges under asymmetric speciation, the sources cited. -/
@[cites stadler2018 warnock2020 stolz2025]
noncomputable def oriented (D : PSDistribution Args (TimeTree ι)) (s : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i) (href : D.ref = refMeasure s) :
    PSDistribution Args (OrientedSATree ι) where
  ref := orientedSARef s
  dens a o := (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * emptyDens (D.dens a) (forget o)
  measurable_dens := by
    classical
    have h : Measurable fun z : Args × OrientedSATree ι =>
        emptyDens (D.dens z.1) (forget z.2) :=
      Measurable.ite
        (show MeasurableSet {z : Args × OrientedSATree ι | (forget z.2).1 = ∅} from
          (measurable_fst.comp (measurable_forget.comp measurable_snd))
            (measurableSet_singleton (∅ : Finset ι)))
        (D.measurable_dens.comp
          (measurable_fst.prodMk (measurable_snd.comp (measurable_forget.comp measurable_snd))))
        measurable_const
    exact h.const_mul _
  dens_ne_top a o := by
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_pow_ne_zero') ?_
    unfold emptyDens
    split_ifs
    · exact D.dens_ne_top _ _
    · exact ENNReal.zero_ne_top
  isProb a := by
    have hm : Measurable (D.dens a) := D.measurable_dens.comp measurable_prodMk_left
    rw [← orientLaw_map_empty hs hm, ← href]
    have : IsProbabilityMeasure (D.ref.withDensity (D.dens a)) := D.isProb a
    have : IsProbabilityMeasure ((D.ref.withDensity (D.dens a)).map (Prod.mk (∅ : Finset ι))) :=
      (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr inferInstance
    infer_instance

variable (D : PSDistribution Args (TimeTree ι)) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
  (href : D.ref = refMeasure s)

/-- **The density on an oriented tree with no sampled ancestor is the density on its unoriented
tree over `2 ^ (n - 1)`**: the log-density less `(n - 1) log 2`. -/
theorem oriented_dens (a : Args) {o : OrientedSATree ι} (ho : (forget o).1 = ∅) :
    (D.oriented s hs href).dens a o
      = (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * D.dens a (forget o).2 := by
  simp [oriented, emptyDens, ho]

/-- The law on oriented trees is the law of `D` with the orientation chosen uniformly at random. -/
theorem oriented_law (a : Args) :
    (D.oriented s hs href).law a = orientLaw ((D.law a).map (Prod.mk ∅)) := by
  have hm : Measurable (D.dens a) := D.measurable_dens.comp measurable_prodMk_left
  rw [law, law, href, orientLaw_map_empty hs hm]
  rfl

/-- **Forgetting the orientation gives the law of `D`.** -/
theorem map_forget_oriented_law (a : Args) :
    ((D.oriented s hs href).law a).map (fun o => (forget o).2) = D.law a := by
  have hm : Measurable (D.dens a) := D.measurable_dens.comp measurable_prodMk_left
  have h : (fun o : OrientedSATree ι => (forget o).2) = Prod.snd ∘ forget := rfl
  rw [oriented_law, h, ← Measure.map_map measurable_snd measurable_forget, law, href,
    map_forget_orientLaw_map_empty hs hm, Measure.map_map measurable_snd measurable_prodMk_left]
  exact Measure.map_id

end PSDistribution

/-! ### The tree bindings on oriented trees -/

/-- `Coalescent(populationSize, taxa)` on oriented trees. -/
noncomputable def coalescentOriented (s : ι → NonNegativeReal) :=
  (coalescent s).oriented (fun i => (s i : ℝ)) (fun i => (s i).2) rfl

/-- `Yule(birthRate, taxa)` on oriented trees. -/
noncomputable def yuleOriented (hn : 2 ≤ Fintype.card ι) :=
  (yule (ι := ι) hn).oriented (fun _ => 0) (fun _ => le_rfl) rfl

/-- `BirthDeath(birthRate, deathRate, samplingProbability, taxa)` on oriented trees. -/
noncomputable def birthDeathTaxaOriented (hn : 2 ≤ Fintype.card ι) :=
  (birthDeathTaxa (ι := ι) hn).oriented (fun _ => 0) (fun _ => le_rfl) rfl

/-- `BirthDeath(diversificationRate, turnover, samplingProbability, taxa)` on oriented trees. -/
noncomputable def birthDeathTaxaDivTurnoverOriented (hn : 2 ≤ Fintype.card ι) :=
  (birthDeathTaxaDivTurnover (ι := ι) hn).oriented (fun _ => 0) (fun _ => le_rfl) rfl

/-- The birth-death prior conditioned on the origin, on oriented trees. -/
noncomputable def birthDeathOriginOriented :=
  (birthDeathOrigin (ι := ι)).oriented (fun _ => 0) (fun _ => le_rfl) rfl

/-- `Coalescent(populationSize: PopulationFunction, taxa)` on oriented trees, for any measurable
family of population sizes: the constant, exponential, Expansion (exponential with an ancestral size), logistic,
exponential-plateau and skyline bindings
are cases of `popCoalescent`. -/
noncomputable def popCoalescentOriented {Φ : Type*} [MeasurableSpace Φ] (F : Φ → SizeFun)
    (hF : Measurable fun z : Φ × ℝ => (F z.1).N z.2) (s : ι → NonNegativeReal) :=
  (popCoalescent F hF s).oriented (fun i => (s i : ℝ)) (fun i => (s i).2) rfl

/-- `SkylineCoalescent(populationSizes, groupSizes, taxa)` on oriented trees. -/
noncomputable def classicSkylineCoalescentOriented (K : ℕ) (s : ι → NonNegativeReal) :=
  (classicSkylineCoalescent K s).oriented (fun i => (s i : ℝ)) (fun i => (s i).2) rfl

/-! ### The bindings conditioned on the root age -/

/-- **`BirthDeath(…, rootAge)` oriented uniformly forgets to the binding.** -/
theorem map_forget_orientLaw_birthDeathRootAge (a : BDArgs) :
    (orientLaw ((birthDeathRootAge (ι := ι) a).map (Prod.mk ∅))).map (fun o => (forget o).2)
      = birthDeathRootAge a :=
  map_forget_orientLaw_rootIidPrior (measurable_bdDepth _ _ _ _) a.2.2.2.2
    fun _ hx => bdDepth_of_ge hx

/-- **`BirthDeath(…, rootAge)` on oriented trees**: for each orientation of each ranked tree, the
heights below the root have the density of the binding over `2 ^ (n - 1)`. -/
theorem orientLaw_birthDeathRootAge (a : BDArgs) :
    orientLaw ((birthDeathRootAge (ι := ι) a).map (Prod.mk ∅))
      = Measure.sum fun ε : Fin (Fintype.card ι - 1) → Bool =>
        Measure.sum fun r : RankedTrees ι =>
          ((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).withDensity fun y =>
            (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ *
              rootDens (ι := ι) (bdDepth a.1.1 a.2.1.1 a.2.2.1.1 a.2.2.2.1) y).map fun y =>
              orientSA ε ((∅ : Finset ι),
                treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights a.2.2.2.1 y)) :=
  orientLaw_rootIidPrior (measurable_bdDepth _ _ _ _) _

/-- **`Yule(birthRate, rootAge)` oriented uniformly forgets to the binding.** -/
theorem map_forget_orientLaw_yuleRootAge (a : PositiveReal × PositiveReal) :
    (orientLaw ((yuleRootAge (ι := ι) a).map (Prod.mk ∅))).map (fun o => (forget o).2)
      = yuleRootAge a :=
  map_forget_orientLaw_rootIidPrior (measurable_bdDepth _ _ _ _) a.2.2
    fun _ hx => bdDepth_of_ge hx

/-- **`Yule(birthRate, rootAge)` on oriented trees**: the density of the heights below the root over
`2 ^ (n - 1)`, for each orientation of each ranked tree. -/
theorem orientLaw_yuleRootAge (a : PositiveReal × PositiveReal) :
    orientLaw ((yuleRootAge (ι := ι) a).map (Prod.mk ∅))
      = Measure.sum fun ε : Fin (Fintype.card ι - 1) → Bool =>
        Measure.sum fun r : RankedTrees ι =>
          ((volume : Measure (Fin (Fintype.card ι - 2) → ℝ)).withDensity fun y =>
            (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ *
              rootDens (ι := ι) (bdDepth a.1.1 0 1 a.2.1) y).map fun y =>
              orientSA ε ((∅ : Finset ι),
                treeOfHeights (fun _ : ι => (0 : ℝ)) r.1 (rootHeights a.2.1 y)) :=
  orientLaw_rootIidPrior (measurable_bdDepth _ _ _ _) _

end Spec

end PhyloLean
