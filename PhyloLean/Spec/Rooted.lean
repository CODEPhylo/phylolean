import PhyloLean.Spec.Bindings
import PhyloLean.Spec.Continuous

/-!
# Distributions conditioned on a root age drawn earlier in the model

`BirthDeath(…, rootAge)` and `Yule(birthRate, rootAge)` put the root of the tree at `rootAge`
exactly: given the root age the law of the tree is singular, with no density on a reference measure
that does not depend on `rootAge`, so they are Markov kernels (`birthDeathRootAge`, `yuleRootAge`)
and not `PSDistribution`s. In a model the root age is itself a variable, `rootAge ~ prior`, and the
pair has a density: the root age is then read off the tree, and the reference measure of the pair is
that of the tree alone (`bind_rootIidKernel`).

A `RootedDist Φ T` packages such a kernel for use in a `Model` (`Model.drawRooted`): a kernel from
arguments `φ : Φ` and a root age `R : PositiveReal` into `T`, a reference measure `ref` on `T`, the
root age of an outcome (`height`), and a density `dens φ` that does not involve `R`, related by
the **disintegration identity** (`disint`): integrating the root age over Lebesgue measure, the
kernel becomes `ref` with the density `dens φ`, the root age being `height t`:

  `∫ dR ∫ F(R, t) kernel(φ, R)(dt) = ∫ dens φ t · F(height t, t) ref(dt)`.

| Object | Meaning |
|---|---|
| `rootH t` | the root height of a time-tree: the top of its heights in order of rank |
| `toPos x` | `x` as a positive real, `1` when `x ≤ 0` |
| `RootedDist Φ T` | a kernel conditioned on a root age, with its disintegration identity |
| `RootedDist.comap` | the same with its arguments computed by a measurable map |
| `RootedDist.ofRootIid` | the root at `R` and the other heights independent with density `g φ R` |
| `birthDeathRooted`, `yuleRooted`, `birthDeathRootedDivTurnover` | PhyloSpec's `BirthDeath(…, rootAge)` and `Yule(birthRate, rootAge)` |

| Theorem | Statement |
|---|---|
| `lintegral_rootIidPrior_root` | **the disintegration identity of `rootIidPrior`**: a root age with density `h`, then the tree, is `refMeasure 0` with `rootJointDens h g`, for integrands depending on the root age too |
| `birthDeathRooted_kernel` | its kernel is `birthDeathRootAge` |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

/-! ### The root height of a time-tree -/

section RootHeight

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The root height of a time-tree: the top of its heights in order of rank. -/
noncomputable def rootH (t : TimeTree ι) : ℝ := topHeight (rankHeights t.toGen (Fintype.card ι - 1))

theorem measurable_rootH : Measurable (rootH (ι := ι)) :=
  measurable_topHeight.comp ((measurable_rankHeights _).comp TimeTree.measurable_toGen)

/-- On the trees with the root at `R`, `rootH` is `R`. -/
theorem rootH_eq_of_mem (hn : 2 ≤ Fintype.card ι) {R : ℝ} {t : TimeTree ι}
    (ht : t ∈ ⋃ r : RankedTrees ι, rankedEvent r.1 (topAt R ∩ posIncr _)) : rootH t = R := by
  obtain ⟨r, hd, -, -, hx⟩ := Set.mem_iUnion.1 ht
  have h : Fintype.card ι - 2 < Fintype.card ι - 1 := by omega
  unfold rootH topHeight
  rw [dif_pos h]
  exact hx.1 ⟨_, h⟩ le_rfl

end RootHeight

/-- `x` as a positive real, `1` when `x ≤ 0`. -/
noncomputable def toPos (x : ℝ) : PositiveReal :=
  ⟨if 0 < x then x else 1, by split_ifs with h <;> [exact h; exact one_pos]⟩

theorem toPos_coe (R : PositiveReal) : toPos R = R := Subtype.ext (if_pos R.2)

theorem toPos_of_pos {x : ℝ} (hx : 0 < x) : (toPos x : ℝ) = x := if_pos hx

theorem measurable_toPos : Measurable toPos :=
  (Measurable.ite measurableSet_Ioi measurable_id measurable_const).subtype_mk

/-! ### The disintegration identity of `rootIidPrior` -/

section RootIid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The disintegration identity of `rootIidPrior`**: a root age `R` with density `h` (zero at
`R ≤ 0`), then the tree from `rootIidPrior (g R) R` (`g R` zero above `R`), integrates `F(R, t)`
as `refMeasure 0` with the density `rootJointDens h g` integrates `F(rootH t, t)`: the root age is
the root height of the tree. -/
theorem lintegral_rootIidPrior_root (hn : 2 ≤ Fintype.card ι) {h : ℝ → ℝ≥0∞} {g : ℝ → ℝ → ℝ≥0∞}
    (hh : Measurable h) (hg : Measurable (Function.uncurry g)) (hh0 : ∀ R ≤ 0, h R = 0)
    (hgR : ∀ R x, R ≤ x → g R x = 0) {F : ℝ × TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ R, h R * ∫⁻ t, F (R, t) ∂rootIidPrior (g R) R
      = ∫⁻ t, rootJointDens h g t * F (rootH t, t) ∂refMeasure fun _ : ι => (0 : ℝ) := by
  set κ := rootIidKernel (ι := ι) g hg id measurable_id
  have hF' : Measurable fun t : TimeTree ι => F (rootH t, t) := hF.comp (measurable_rootH.prodMk measurable_id)
  have e1 : ∀ R, h R * ∫⁻ t, F (R, t) ∂rootIidPrior (g R) R = h R * ∫⁻ t, F (rootH t, t) ∂κ R := by
    intro R
    rcases le_or_gt R 0 with hR | hR
    · rw [hh0 R hR, zero_mul, zero_mul]
    · congr 1
      rw [rootIidKernel_apply]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_rootIidPrior (ι := ι) (hg.comp (measurable_const.prodMk measurable_id)) hR
        (hgR R)] with t ht
      rw [rootH_eq_of_mem hn ht]
  simp_rw [e1]
  rw [show (∫⁻ R, h R * ∫⁻ t, F (rootH t, t) ∂κ R)
      = ∫⁻ R, ∫⁻ t, F (rootH t, t) ∂κ R ∂volume.withDensity h from
      (lintegral_withDensity_eq_lintegral_mul _ hh hF'.lintegral_kernel).symm,
    ← Measure.lintegral_bind κ.measurable.aemeasurable hF'.aemeasurable]
  have hb := bind_rootIidKernel (ι := ι) hn hh hg hh0 hgR
  rw [show (volume.withDensity h).bind κ = (volume.withDensity h).bind ⇑κ from rfl, hb]
  exact lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (rootJointDens (ι := ι) h g) from
      measurable_rankTreeDens fun _ => measurable_rootJointG hh hg) hF'

end RootIid

/-! ### Distributions conditioned on a root age -/

/-- **A distribution conditioned on a root age**, for a model in which the root age is drawn
earlier (`Model.drawRooted`): a kernel from the arguments and the root age, with a reference
measure, the root age of an outcome, and a density not involving the root age, related by the
disintegration identity. -/
structure RootedDist (Φ T : Type) [MeasurableSpace Φ] [MeasurableSpace T] where
  /-- The kernel: the law of the outcome given the arguments and the root age. -/
  kernel : Kernel (Φ × PositiveReal) T
  [markov : IsMarkovKernel kernel]
  /-- The reference measure of the outcome, the root age included. -/
  ref : Measure T
  [sFinite : SFinite ref]
  /-- The root age of an outcome. -/
  height : T → PositiveReal
  measurable_height : Measurable height
  /-- The density, what an engine computes for the outcome given its root age. -/
  dens : Φ → T → ℝ≥0∞
  measurable_dens : Measurable (Function.uncurry dens)
  dens_ne_top : ∀ φ t, dens φ t ≠ ∞
  /-- **The disintegration identity**: the root age integrated over Lebesgue measure. -/
  disint : ∀ φ {F : PositiveReal × T → ℝ≥0∞}, Measurable F →
    ∫⁻ R, ∫⁻ t, F (R, t) ∂kernel (φ, R) ∂posRef = ∫⁻ t, dens φ t * F (height t, t) ∂ref

namespace RootedDist

variable {Φ Φ' T : Type} [MeasurableSpace Φ] [MeasurableSpace Φ'] [MeasurableSpace T]

attribute [instance] RootedDist.markov RootedDist.sFinite

/-- The same distribution with its arguments computed by a measurable map. -/
noncomputable def comap (D : RootedDist Φ T) (f : Φ' → Φ) (hf : Measurable f) : RootedDist Φ' T where
  kernel := D.kernel.comap (fun p => (f p.1, p.2)) ((hf.comp measurable_fst).prodMk measurable_snd)
  ref := D.ref
  height := D.height
  measurable_height := D.measurable_height
  dens φ := D.dens (f φ)
  measurable_dens := D.measurable_dens.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  dens_ne_top φ := D.dens_ne_top (f φ)
  disint φ _ hF := D.disint (f φ) hF

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The root at `R` and the other heights independent with density `g φ R`** (`rootIidPrior`), as
a distribution conditioned on the root age: the reference measure `refMeasure 0`, the root age
`rootH t`, and the density `rootJointDens 1_{(0,∞)} (g φ)`. -/
noncomputable def ofRootIid (hn : 2 ≤ Fintype.card ι) (g : Φ → ℝ → ℝ → ℝ≥0∞)
    (hg : Measurable fun p : (Φ × ℝ) × ℝ => g p.1.1 p.1.2 p.2) (hgR : ∀ φ R x, R ≤ x → g φ R x = 0)
    (hgfin : ∀ φ R x, g φ R x ≠ ∞)
    (hprob : ∀ φ (R : PositiveReal), IsProbabilityMeasure (rootIidPrior (ι := ι) (g φ R) R)) :
    RootedDist Φ (TimeTree ι) where
  kernel := rootIidKernel (fun p : Φ × PositiveReal => g p.1 p.2)
    (hg.comp ((measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)).comp measurable_fst
      |>.prodMk measurable_snd)) (fun p => (p.2 : ℝ)) (measurable_subtype_coe.comp measurable_snd)
  markov := ⟨fun p => hprob p.1 p.2⟩
  ref := refMeasure fun _ : ι => (0 : ℝ)
  height t := toPos (rootH t)
  measurable_height := measurable_toPos.comp measurable_rootH
  dens φ := rootJointDens ((Ioi (0 : ℝ)).indicator 1) (g φ)
  measurable_dens := by
    have hI : Measurable ((Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_const.indicator measurableSet_Ioi
    have h1 : Measurable fun q : Φ × (Fin (Fintype.card ι - 1) → ℝ) =>
        rootConst ι * (Ioi (0 : ℝ)).indicator 1 (topHeight q.2) *
          ∏ j, g q.1 (topHeight q.2) (lowerHeights q.2 j) :=
      (measurable_const.mul (hI.comp (measurable_topHeight.comp measurable_snd))).mul
        (Finset.measurable_prod _ fun j _ => hg.comp ((measurable_fst.prodMk
          (measurable_topHeight.comp measurable_snd)).prodMk
          ((measurable_pi_apply j).comp (measurable_lowerHeights.comp measurable_snd))))
    exact measurable_rankTreeDens_param (Φ := Φ) (g := fun φ _ => (posIncr _).indicator fun x =>
      rootConst ι * (Ioi (0 : ℝ)).indicator 1 (topHeight x) * ∏ j, g φ (topHeight x) (lowerHeights x j))
      fun _ => h1.indicator ((measurableSet_posIncr _).preimage measurable_snd)
  dens_ne_top φ t := by
    classical
    have := nonempty_rankedTrees (ι := ι)
    have hc : rootConst ι ≠ ∞ := by
      unfold rootConst
      exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
        (by exact_mod_cast (Fintype.card_pos (α := RankedTrees ι)).ne')
    unfold rootJointDens rankTreeDens
    refine ENNReal.sum_ne_top.2 fun r _ => ?_
    split_ifs
    · beta_reduce
      simp only [Set.indicator_apply]
      split_ifs
      · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hc (by simp)) (ENNReal.prod_ne_top fun j _ => hgfin _ _ _)
      · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hc (by simp)) (ENNReal.prod_ne_top fun j _ => hgfin _ _ _)
      · exact ENNReal.zero_ne_top
    · exact ENNReal.zero_ne_top
  disint φ F hF := by
    have hF' : Measurable fun p : ℝ × TimeTree ι => F (toPos p.1, p.2) :=
      hF.comp ((measurable_toPos.comp measurable_fst).prodMk measurable_snd)
    have hgφ : Measurable (Function.uncurry (g φ)) :=
      hg.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hI : Measurable ((Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_const.indicator measurableSet_Ioi
    have key := lintegral_rootIidPrior_root (ι := ι) hn hI hgφ
      (fun R hR => indicator_of_notMem (fun h => absurd (mem_Ioi.1 h) (not_lt.2 hR)) _)
      (hgR φ) hF'
    dsimp only at key
    set f : ℝ → ℝ≥0∞ := fun x => ∫⁻ t, F (toPos x, t) ∂rootIidPrior (g φ x) x
    calc ∫⁻ R, ∫⁻ t, F (R, t) ∂rootIidKernel (fun p : Φ × PositiveReal => g p.1 p.2) _
            (fun p => (p.2 : ℝ)) _ (φ, R) ∂posRef
        = ∫⁻ R : PositiveReal, f R ∂posRef :=
          lintegral_congr fun R => by simp only [f, toPos_coe]; rfl
      _ = ∫⁻ x in Ioi 0, f x := lintegral_posRef f
      _ = ∫⁻ x, (Ioi (0 : ℝ)).indicator 1 x * f x := by
          rw [← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ Ioi (0 : ℝ)
          · simp [indicator_of_mem hx]
          · simp [indicator_of_notMem hx]
      _ = _ := key

end RootedDist

/-! ### `BirthDeath(…, rootAge)` and `Yule(birthRate, rootAge)` -/

section BirthDeath

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem measurable_bdDepth_taxaArgs : Measurable fun p : (BDTaxaArgs × ℝ) × ℝ =>
    bdDepth p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2 :=
  measurable_bdDepth_param.comp
    (((measurable_subtype_coe.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      ((measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp
        (measurable_fst.comp measurable_fst)))).prodMk
        ((measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_fst.comp measurable_fst)))).prodMk
          (measurable_snd.comp measurable_fst)))).prodMk measurable_snd)

/-- **PhyloSpec's `BirthDeath(birthRate, deathRate, samplingProbability, rootAge, taxa)` with the
root age drawn earlier in the model**: the birth-death prior conditioned on the root age
(`bdRootPrior`), with the density on `refMeasure 0` of the heights below the root,
`rootJointDens 1_{(0,∞)} (bdDepth b d ρ)`. -/
noncomputable def birthDeathRooted (hn : 2 ≤ Fintype.card ι) : RootedDist BDTaxaArgs (TimeTree ι) :=
  RootedDist.ofRootIid hn (fun a R => bdDepth a.1 a.2.1 a.2.2 R) measurable_bdDepth_taxaArgs
    (fun _ _ _ hx => bdDepth_of_ge hx)
    (fun _ _ x => by unfold bdDepth Set.indicator; split_ifs <;> simp)
    (fun a R => isProbabilityMeasure_bdRootPrior (d := a.2.1) (mul_pos a.2.2.2.1 a.1.2) R.2)

/-- Its kernel is `birthDeathRootAge`, the binding of `BirthDeath(…, rootAge)`. -/
theorem birthDeathRooted_kernel (hn : 2 ≤ Fintype.card ι) (a : BDTaxaArgs) (R : PositiveReal) :
    (birthDeathRooted (ι := ι) hn).kernel (a, R) = birthDeathRootAge (a.1, a.2.1, a.2.2, R) := rfl

/-- `BirthDeath(diversificationRate, turnover, samplingProbability, rootAge, taxa)` with the root age
drawn earlier: `birthDeathRooted` at the birth and death rates of `ofDivTurnoverTaxa`. -/
noncomputable def birthDeathRootedDivTurnover (hn : 2 ≤ Fintype.card ι) :
    RootedDist (PositiveReal × Turnover × PosProbability) (TimeTree ι) :=
  (birthDeathRooted hn).comap ofDivTurnoverTaxa measurable_ofDivTurnoverTaxa

/-- `Yule(birthRate, rootAge, taxa)` with the root age drawn earlier: `birthDeathRooted` at
`d = 0`, `ρ = 1`. -/
noncomputable def yuleRooted (hn : 2 ≤ Fintype.card ι) : RootedDist PositiveReal (TimeTree ι) :=
  (birthDeathRooted hn).comap (fun b => (b, ⟨0, le_rfl⟩, ⟨1, one_pos, le_rfl⟩)) (measurable_id.prodMk measurable_const)

theorem yuleRooted_kernel (hn : 2 ≤ Fintype.card ι) (b R : PositiveReal) :
    (yuleRooted (ι := ι) hn).kernel (b, R) = yuleRootAge (b, R) := rfl

end BirthDeath

end PhyloLean.Spec
