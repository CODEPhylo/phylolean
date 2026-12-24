import PhyloLean.BirthDeath.OrientedSARef
import PhyloLean.BirthDeath.Forward.FBDGivenAges
import PhyloLean.BirthDeath.YuleTaxa

/-!
# The tree priors of the library as densities on the oriented tree space

The oriented tree space (`BirthDeath/OrientedSA`, CODEPhylo/phylospec#207) holds every tree the
library's priors produce: an oriented time-tree with the sampled ancestors written as zero-length
leaves. `BirthDeath/OrientedSARef` gives its reference measure `orientedSARef d` at the ages `d`
and the transfer of a density `f` against `saRef d` to the density `f ∘ forget / 2 ^ (n - 1)`
under a uniformly random orientation (`orientLaw`). This file applies it to the priors.

**Laws given the ages.** `saPrior` (the fossilized birth-death law given the origin and the ages,
`fbdOriginAgesLaw`) and `fbdAgesLaw` (the origin integrated out) have densities against `saRef d`,
so their uniformly oriented forms have densities against `orientedSARef d` and push forward to
them. `saRootPrior` (given the root age) is not absolutely continuous with respect to `saRef d`:
it fixes the root height. It is still carried by the trees that are the image of each of their
orientations (`ae_saRootMeasure_forget`), so its uniformly oriented form pushes forward to it.
`bdsPrior` (removal, `r = 1`, no sampled ancestor) is `saPrior` at `r = 1`, and its oriented form
lives on the trees with no zero-length leaf. The contemporaneous and heterochronous coalescent and
the Yule prior given the taxa are densities against `refMeasure s` on `TimeTree`; embedded with no
ancestors they are densities against `saRef s` (`map_empty_withDensity`), hence against
`orientedSARef s`.

**Laws on the ages and the tree.** The laws conditioned on the taxa (`fbdOriginTaxaLaw`,
`fbdRootTaxaLaw`, `fbdGivenTaxaLaw`) are laws on `(ι → ℝ) × SATree ι` that factorise as a density
on the ages against `δ₀ + Leb` on each age, times the law given the ages
(`lintegral_fbdOriginTaxaLaw_ages`, …). Orienting the tree uniformly (`orientJoint`) gives laws on
`(ι → ℝ) × OrientedSATree ι` that factorise the same way, with the law given the ages replaced by
its oriented form (`lintegral_orientJoint_of`), and push forward to the original laws
(`map_orientJoint_of`). With the density of the oriented law given the ages against
`orientedSARef d`, this is the density of each law against the reference measure of the oriented trees: ages
against `∏ (δ₀ + Leb)`, then the tree against `orientedSARef d`.

| Object | Meaning |
|---|---|
| `orientJoint ν` | a law on the ages and the tree with the orientation chosen uniformly at random |
| `emptyDens f` | a density on time-trees as a density on sampled-ancestor trees with no ancestor |

| Theorem | Statement |
|---|---|
| `lintegral_orientLaw` | integrating against `orientLaw μ` is averaging over the orientations |
| `ae_orientLaw_of` | a measurable property of every orientation of almost every tree holds almost surely for the oriented law |
| `ae_nonneg_bdsTipRef` | the ages are almost surely nonnegative under `∏ (δ₀ + Leb)` |
| `lintegral_orientJoint_of`, `map_orientJoint_of` | **a factorised law on the ages and the tree, oriented, factorises with the oriented law given the ages, and pushes forward to the law** |
| `orientLaw_saPrior`, `map_forget_orientLaw_saPrior` | **`saPrior` has density `saDens ∘ forget / (Z · 2 ^ (n - 1))` against `orientedSARef s`** |
| `orientLaw_fbdAgesLaw`, `map_forget_orientLaw_fbdAgesLaw` | **the same for `fbdAgesLaw`** |
| `ae_saRootHeightMeasure_anc`, `ae_saRootMeasure_forget`, `map_forget_orientLaw_saRootPrior` | `saRootPrior` is carried by the image of the orientations, and its oriented form pushes forward to it |
| `orientLaw_bdsPrior`, `ae_ancestors_orientLaw_bdsPrior` | **`bdsPrior` has density `saDens₁ ∘ forget / (Z · 2 ^ (n - 1))`, and its oriented trees have no zero-length leaf** |
| `map_empty_withDensity`, `orientLaw_map_empty`, `map_forget_orientLaw_map_empty` | a density against `refMeasure s` is, with no ancestors, a density against `saRef s`, and so against `orientedSARef s` |
| `orientLaw_treePrior`, `orientLaw_yuleTaxaPrior` | **the coalescent with constant size, and the Yule prior given the taxa, as densities against `orientedSARef`** |
| `lintegral_orientJoint_fbdOriginTaxaLaw`, `map_orientJoint_fbdOriginTaxaLaw` | **`fbdOriginTaxaLaw` on the oriented space** |
| `lintegral_orientJoint_fbdRootTaxaLaw`, `map_orientJoint_fbdRootTaxaLaw` | **`fbdRootTaxaLaw` on the oriented space** |
| `lintegral_orientJoint_fbdGivenTaxaLaw`, `map_orientJoint_fbdGivenTaxaLaw` | **`fbdGivenTaxaLaw` on the oriented space** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace OrientedSATree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-! ### Averaging over the orientations -/

/-- **Integrating against the uniformly oriented law is averaging over the orientations.** -/
theorem lintegral_orientLaw (μ : Measure (SATree ι)) {g : OrientedSATree ι → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ o, g o ∂orientLaw μ = ∫⁻ p, (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ *
      ∑ ε : Fin (Fintype.card ι - 1) → Bool, g (orientSA ε p) ∂μ := by
  rw [orientLaw, lintegral_smul_measure, lintegral_sum_measure, tsum_fintype]
  simp only [lintegral_map hg (measurable_orientSA _), smul_eq_mul]
  have hm : ∀ ε : Fin (Fintype.card ι - 1) → Bool, Measurable fun p => g (orientSA ε p) :=
    fun ε => hg.comp (measurable_orientSA ε)
  rw [lintegral_const_mul (f := fun p => ∑ ε : Fin (Fintype.card ι - 1) → Bool,
      g (orientSA ε p)) _ (Finset.measurable_sum _ fun ε _ => hm ε),
    lintegral_finsetSum (f := fun ε p => g (orientSA ε p)) _ fun ε _ => hm ε]

/-- **A law on the ages and the tree with the orientation of the tree chosen uniformly at
random.** -/
noncomputable def orientJoint (ν : Measure ((ι → ℝ) × SATree ι)) :
    Measure ((ι → ℝ) × OrientedSATree ι) :=
  (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ •
    Measure.sum fun ε : Fin (Fintype.card ι - 1) → Bool => ν.map (Prod.map id (orientSA ε))

theorem measurable_prodMap_orientSA (ε : Fin (Fintype.card ι - 1) → Bool) :
    Measurable (Prod.map id (orientSA (ι := ι) ε) : (ι → ℝ) × SATree ι → _) :=
  measurable_id.prodMap (measurable_orientSA ε)

theorem lintegral_orientJoint (ν : Measure ((ι → ℝ) × SATree ι))
    {G : (ι → ℝ) × OrientedSATree ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, G q ∂orientJoint ν = ∫⁻ q, (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ *
      ∑ ε : Fin (Fintype.card ι - 1) → Bool, G (q.1, orientSA ε q.2) ∂ν := by
  rw [orientJoint, lintegral_smul_measure, lintegral_sum_measure, tsum_fintype]
  simp only [lintegral_map hG (measurable_prodMap_orientSA _), smul_eq_mul]
  have hm : ∀ ε : Fin (Fintype.card ι - 1) → Bool,
      Measurable fun q : (ι → ℝ) × SATree ι => G (q.1, orientSA ε q.2) :=
    fun ε => hG.comp (measurable_prodMap_orientSA ε)
  symm
  rw [lintegral_const_mul (f := fun q : (ι → ℝ) × SATree ι =>
      ∑ ε : Fin (Fintype.card ι - 1) → Bool, G (q.1, orientSA ε q.2)) _
      (Finset.measurable_sum _ fun ε _ => hm ε),
    lintegral_finsetSum (f := fun ε (q : (ι → ℝ) × SATree ι) => G (q.1, orientSA ε q.2)) _
      fun ε _ => hm ε]
  rfl

/-- The reference measure on each age is carried by the nonnegative reals. -/
theorem ae_nonneg_bdsTipRef : ∀ᵐ d ∂Measure.pi fun _ : ι => bdsTipRef, ∀ i, 0 ≤ d i := by
  have h1 : bdsTipRef (Iio (0 : ℝ)) = 0 := by
    unfold bdsTipRef
    rw [add_apply, Measure.dirac_apply' _ measurableSet_Iio,
      Measure.restrict_apply measurableSet_Iio]
    simp [Iio_inter_Ioi]
  rw [ae_all_iff]
  intro i
  have h0 := Measure.pi_eval_preimage_null (fun _ : ι => bdsTipRef) (i := i) h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with d hd
  simpa using hd

/-- **A law on the ages and the tree that factorises as a density on the ages times a law given
the ages, oriented uniformly, factorises with the oriented law given the ages.** -/
theorem lintegral_orientJoint_of {ν : Measure ((ι → ℝ) × SATree ι)} {c : ℝ≥0∞}
    {S P : Set (ι → ℝ)} {w : (ι → ℝ) → ℝ≥0∞} {κ : (ι → ℝ) → Measure (SATree ι)}
    (hrep : ∀ F : (ι → ℝ) × SATree ι → ℝ≥0∞, Measurable F → ∫⁻ q, F q ∂ν
      = c * ∫⁻ d in S, P.indicator (fun d => w d * ∫⁻ t, F (d, t) ∂κ d) d
          ∂Measure.pi fun _ : ι => bdsTipRef)
    {G : (ι → ℝ) × OrientedSATree ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, G q ∂orientJoint ν
      = c * ∫⁻ d in S, P.indicator (fun d => w d * ∫⁻ o, G (d, o) ∂orientLaw (κ d)) d
          ∂Measure.pi fun _ : ι => bdsTipRef := by
  have hF : Measurable fun q : (ι → ℝ) × SATree ι => (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ *
      ∑ ε : Fin (Fintype.card ι - 1) → Bool, G (q.1, orientSA ε q.2) :=
    measurable_const.mul (Finset.measurable_sum _ fun ε _ =>
      hG.comp (measurable_prodMap_orientSA ε))
  have e : ∀ d, ∫⁻ o, G (d, o) ∂orientLaw (κ d) = ∫⁻ t, (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ *
      ∑ ε : Fin (Fintype.card ι - 1) → Bool, G (d, orientSA ε t) ∂κ d := fun d =>
    lintegral_orientLaw (κ d) (g := fun o => G (d, o)) (hG.comp measurable_prodMk_left)
  rw [lintegral_orientJoint ν hG, hrep _ hF]
  simp only [e]

/-- **A factorised law whose laws given the nonnegative ages are carried by the images of the
orientations is the image of its oriented form.** -/
theorem map_orientJoint_of {ν : Measure ((ι → ℝ) × SATree ι)} {c : ℝ≥0∞}
    {S P : Set (ι → ℝ)} {w : (ι → ℝ) → ℝ≥0∞} {κ : (ι → ℝ) → Measure (SATree ι)}
    (hrep : ∀ F : (ι → ℝ) × SATree ι → ℝ≥0∞, Measurable F → ∫⁻ q, F q ∂ν
      = c * ∫⁻ d in S, P.indicator (fun d => w d * ∫⁻ t, F (d, t) ∂κ d) d
          ∂Measure.pi fun _ : ι => bdsTipRef)
    (hκ : ∀ d : ι → ℝ, (∀ i, 0 ≤ d i) → ∀ᵐ t ∂κ d, ∀ ε, forget (orientSA ε t) = t) :
    (orientJoint ν).map (Prod.map id forget) = ν := by
  have hm : Measurable (Prod.map id forget : (ι → ℝ) × OrientedSATree ι → _) :=
    measurable_id.prodMap measurable_forget
  ext s hs
  rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs),
    ← lintegral_indicator_one hs,
    lintegral_orientJoint_of hrep (measurable_one.indicator (hm hs)),
    hrep _ (measurable_one.indicator hs)]
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_nonneg_bdsTipRef] with d hd
  by_cases hP : d ∈ P
  · simp only [indicator_of_mem hP]
    congr 1
    have hmk : Measurable fun t : SATree ι => s.indicator (1 : (ι → ℝ) × SATree ι → ℝ≥0∞) (d, t) :=
      (measurable_one.indicator hs).comp measurable_prodMk_left
    have e := lintegral_map (μ := orientLaw (κ d)) hmk measurable_forget
    rw [map_forget_orientLaw (hκ d hd)] at e
    rw [e]
    rfl
  · simp only [indicator_of_notMem hP]

/-! ### Laws given the ages -/

variable {lam mu psi rho r T : ℝ}

theorem saPrior_eq_withDensity (s : ι → ℝ) :
    saPrior lam mu psi rho r T s = (saRef s).withDensity
      ((saMeasure lam mu psi rho r T s univ)⁻¹ • saDens lam mu psi rho r T s) := by
  rw [withDensity_smul _ (measurable_saDens s)]
  rfl

/-- **The fossilized birth-death prior given the origin and the ages, oriented uniformly, has
density `saDens ∘ forget / (Z · 2 ^ (n - 1))` against `orientedSARef s`.** -/
theorem orientLaw_saPrior {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    orientLaw (saPrior lam mu psi rho r T s) = (orientedSARef s).withDensity fun o =>
      (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ *
        ((saMeasure lam mu psi rho r T s univ)⁻¹ * saDens lam mu psi rho r T s (forget o)) := by
  rw [saPrior_eq_withDensity, orientLaw_withDensity hs ((measurable_saDens s).const_smul _)]
  rfl

theorem map_forget_orientLaw_saPrior {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    (orientLaw (saPrior lam mu psi rho r T s)).map forget = saPrior lam mu psi rho r T s := by
  rw [saPrior_eq_withDensity]
  exact map_forget_orientLaw_withDensity hs _

theorem fbdAgesLaw_eq_withDensity (d : ι → ℝ) :
    fbdAgesLaw lam mu psi rho r d = (saRef d).withDensity
      ((fbdAgesNorm lam mu psi rho r d)⁻¹ • fbdAgesDens lam mu psi rho r d) := by
  rw [withDensity_smul _ (measurable_fbdAgesDens d)]
  rfl

/-- **The fossilized birth-death law given the taxa and the ages, the origin integrated out,
oriented uniformly, has density `fbdAgesDens ∘ forget / (Z_∞ · 2 ^ (n - 1))` against
`orientedSARef d`.** -/
theorem orientLaw_fbdAgesLaw {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    orientLaw (fbdAgesLaw lam mu psi rho r d) = (orientedSARef d).withDensity fun o =>
      (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ *
        ((fbdAgesNorm lam mu psi rho r d)⁻¹ * fbdAgesDens lam mu psi rho r d (forget o)) := by
  rw [fbdAgesLaw_eq_withDensity,
    orientLaw_withDensity hd ((measurable_fbdAgesDens d).const_smul _)]
  rfl

theorem map_forget_orientLaw_fbdAgesLaw {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (orientLaw (fbdAgesLaw lam mu psi rho r d)).map forget = fbdAgesLaw lam mu psi rho r d := by
  rw [fbdAgesLaw_eq_withDensity]
  exact map_forget_orientLaw_withDensity hd _

/-- **The removal prior, as the fossilized birth-death prior at `r = 1`, has density
`saDens₁ ∘ forget / (Z · 2 ^ (n - 1))` against `orientedSARef s`.** -/
theorem orientLaw_bdsPrior {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    orientLaw ((bdsPrior lam mu psi rho T s).map (Prod.mk ∅)) =
      (orientedSARef s).withDensity fun o => (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ *
        ((saMeasure lam mu psi rho 1 T s univ)⁻¹ * saDens lam mu psi rho 1 T s (forget o)) := by
  rw [← saPrior_one, orientLaw_saPrior hs]

theorem measurableSet_ancestors_eq (B : Finset ι) :
    MeasurableSet {o : OrientedSATree ι | OrientedTimeTree.ancestors o.1 = B} :=
  measurable_ancestors (measurableSet_singleton B)

/-- A measurable property of every orientation of almost every tree holds almost surely under the
uniformly oriented law. -/
theorem ae_orientLaw_of {μ : Measure (SATree ι)} {P : OrientedSATree ι → Prop}
    (hP : MeasurableSet {o | P o}) (h : ∀ᵐ p ∂μ, ∀ ε, P (orientSA ε p)) :
    ∀ᵐ o ∂orientLaw μ, P o := by
  rw [orientLaw]
  refine (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 two_pow_ne_top')).2 ?_
  rw [Measure.ae_sum_iff]
  intro ε
  rw [ae_map_iff (measurable_orientSA ε).aemeasurable hP]
  filter_upwards [h] with p hp using hp ε

/-- **The trees of the oriented removal prior have no zero-length leaf.** -/
theorem ae_ancestors_orientLaw_bdsPrior {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    ∀ᵐ o ∂orientLaw ((bdsPrior lam mu psi rho T s).map (Prod.mk ∅)),
      OrientedTimeTree.ancestors o.1 = ∅ := by
  refine ae_orientLaw_of (measurableSet_ancestors_eq (∅ : Finset ι)) ?_
  have hac : (bdsPrior lam mu psi rho T s).map (Prod.mk ∅) ≪ saRef s := by
    rw [← saPrior_one, saPrior_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have h0 : ∀ᵐ p ∂(bdsPrior lam mu psi rho T s).map (Prod.mk ∅), p.1 = (∅ : Finset ι) := by
    rw [ae_map_iff measurable_prodMk_left.aemeasurable
      (show MeasurableSet {p : SATree ι | p.1 = ∅} from
        measurable_fst (measurableSet_singleton (∅ : Finset ι)))]
    exact Filter.Eventually.of_forall fun _ => rfl
  filter_upwards [ae_forget_orientSA_of_ac hs hac, h0] with p hp h0 ε
  rw [← forget_fst, hp ε, h0]

/-! ### Given the root age -/

/-- Almost every height vector below the root has each ancestor at its sampling time. -/
theorem ae_saRootHeightMeasure_anc (d : ι → ℝ) {A : Finset ι} {τ : RankedTree ι}
    (hfit : FitsAncestorsRoot τ A) (R : ℝ) :
    ∀ᵐ y ∂saRootHeightMeasure d A τ,
      ∀ a ∈ A, ∀ h : parentRank τ a < Fintype.card ι - 1, rootHeights R y ⟨_, h⟩ = d a := by
  have key : ∀ a, ∀ᵐ y ∂saRootHeightMeasure d A τ,
      a ∈ A → ∀ h : parentRank τ a < Fintype.card ι - 1, rootHeights R y ⟨_, h⟩ = d a := by
    intro a
    by_cases haA : a ∈ A
    · have h2 := hfit.2 a haA
      set j : Fin (Fintype.card ι - 2) := ⟨parentRank τ a, h2⟩
      have hc : saRootCoord d A τ j = Measure.dirac (d a) := by
        unfold saRootCoord saCoord
        have hex : ∃ a' ∈ A, parentRank τ a' = (⟨j, by omega⟩ : Fin (Fintype.card ι - 1)) :=
          ⟨a, haA, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hs := hex.choose_spec
        rw [hfit.1.2 hs.1 haA hs.2]
      have h0 : saRootHeightMeasure d A τ (Function.eval j ⁻¹' {d a}ᶜ) = 0 := by
        unfold saRootHeightMeasure
        refine Measure.pi_eval_preimage_null _ ?_
        rw [hc, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
        simp
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy _ h
      have hy' : y j = d a := by simpa using hy
      simp only [rootHeights, h2, ↓reduceDIte]
      exact hy'
    · exact Filter.Eventually.of_forall fun y h => absurd h haA
  filter_upwards [ae_all_iff.2 key] with y hy a ha h using hy a ha h

theorem measurableSet_forget_orientSA :
    MeasurableSet {p : SATree ι | ∀ ε, forget (orientSA ε p) = p} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun ε =>
    measurableSet_eq_self (f := fun p => forget (orientSA ε p))
      (measurable_forget.comp (measurable_orientSA ε))

/-- **The trees of the prior given the root age are the image of each of their orientations**,
for nonnegative sampling times. -/
theorem ae_saRootMeasure_forget {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (R : ℝ) :
    ∀ᵐ p ∂saRootMeasure lam mu psi rho r s R, ∀ ε, forget (orientSA ε p) = p := by
  classical
  unfold saRootMeasure
  rw [Measure.ae_sum_iff]
  intro A
  rw [Measure.ae_sum_iff]
  intro τ
  split_ifs with hfit
  · have hm : Measurable (saTreeOfRoot s A τ.1 R) :=
      (measurable_saTreeOfRoot_joint s A τ.1).comp (measurable_const.prodMk measurable_id)
    rw [ae_map_iff hm.aemeasurable measurableSet_forget_orientSA,
      ae_withDensity_iff (measurable_saRootDens s A τ.1 R)]
    filter_upwards [ae_saRootHeightMeasure_anc s hfit R] with y hW hpos
    have hx : rootHeights R y ∈ validHeights (saTimes s A) τ.1 := by
      by_contra h
      exact hpos (by simp only [saRootDens, indicator_of_notMem h])
    exact fun ε => (orientSA_spec hfit.1 hs hx hW ε).2.2
  · simp

/-- **The fossilized birth-death prior given the root age, oriented uniformly, pushes forward to
it.** -/
theorem map_forget_orientLaw_saRootPrior {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (R : ℝ) :
    (orientLaw (saRootPrior lam mu psi rho r s R)).map forget = saRootPrior lam mu psi rho r s R :=
  map_forget_orientLaw (Measure.ae_smul_measure (ae_saRootMeasure_forget hs R) _)

/-! ### Trees with no sampled ancestor -/

open Classical in
/-- A density on time-trees as a density on sampled-ancestor trees with no ancestor. -/
noncomputable def emptyDens (f : TimeTree ι → ℝ≥0∞) (p : SATree ι) : ℝ≥0∞ :=
  if p.1 = ∅ then f p.2 else 0

theorem measurable_emptyDens {f : TimeTree ι → ℝ≥0∞} (hf : Measurable f) :
    Measurable (emptyDens f) := by
  classical
  exact Measurable.ite (show MeasurableSet {p : SATree ι | p.1 = ∅} from
    measurable_fst (measurableSet_singleton (∅ : Finset ι))) (hf.comp measurable_snd)
    measurable_const

/-- **A density against `refMeasure s` on time-trees is, with no ancestors, the density
`emptyDens f` against `saRef s`.** -/
theorem map_empty_withDensity (s : ι → ℝ) {f : TimeTree ι → ℝ≥0∞} (hf : Measurable f) :
    ((refMeasure s).withDensity f).map (Prod.mk ∅) = (saRef s).withDensity (emptyDens f) := by
  have hg := measurable_emptyDens hf
  have e : ∀ A : Finset ι, ((saFiberRef s A).map (Prod.mk A)).withDensity (emptyDens f)
      = if A = ∅ then ((refMeasure s).withDensity f).map (Prod.mk ∅) else 0 := by
    intro A
    rw [withDensity_map_eq measurable_prodMk_left hg]
    by_cases hA : A = ∅
    · subst hA
      simp only [↓reduceIte]
      rw [saFiberRef_empty]
      congr 2
    · simp only [hA, ↓reduceIte]
      have : emptyDens f ∘ Prod.mk A = 0 := by
        funext t; simp [emptyDens, hA]
      rw [this, withDensity_zero, Measure.map_zero]
  rw [saRef, withDensity_sum]
  simp only [e]
  rw [Measure.sum_fintype]
  simp

/-- **A density `f` against `refMeasure s`, embedded with no ancestors and oriented uniformly, has
density `emptyDens f ∘ forget / 2 ^ (n - 1)` against `orientedSARef s`.** -/
theorem orientLaw_map_empty {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) {f : TimeTree ι → ℝ≥0∞}
    (hf : Measurable f) :
    orientLaw (((refMeasure s).withDensity f).map (Prod.mk ∅)) = (orientedSARef s).withDensity
      fun o => (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * emptyDens f (forget o) := by
  rw [map_empty_withDensity s hf, orientLaw_withDensity hs (measurable_emptyDens hf)]

theorem map_forget_orientLaw_map_empty {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) {f : TimeTree ι → ℝ≥0∞}
    (hf : Measurable f) :
    (orientLaw (((refMeasure s).withDensity f).map (Prod.mk ∅))).map forget
      = ((refMeasure s).withDensity f).map (Prod.mk ∅) := by
  rw [map_empty_withDensity s hf]
  exact map_forget_orientLaw_withDensity hs _

/-- **The coalescent with constant population size `θ`, at the tip times `s ≥ 0`, as a density
against `orientedSARef s`.** -/
theorem orientLaw_treePrior {θ : ℝ} (hθ : 0 < θ) {Λ : ℝ ≃o ℝ} (hΛ : IsConstRate Λ θ)
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (t₀ : ℝ) :
    orientLaw ((treePrior Λ s t₀).map (Prod.mk ∅)) = (orientedSARef s).withDensity
      fun o => (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * emptyDens (treeDens θ s t₀) (forget o) := by
  rw [treePrior_eq_withDensity hθ hΛ s t₀, orientLaw_map_empty hs (measurable_treeDens θ s t₀)]

/-- **The Yule prior given the number of taxa as a density against `orientedSARef 0`.** -/
theorem orientLaw_yuleTaxaPrior (hn : 2 ≤ Fintype.card ι) {b : ℝ} (hb : 0 < b) :
    orientLaw ((yuleTaxaPrior (ι := ι) b).map (Prod.mk ∅)) =
      (orientedSARef fun _ : ι => (0 : ℝ)).withDensity
        fun o => (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * emptyDens (yuleTaxaDens b) (forget o) := by
  have hm : Measurable (yuleTaxaDens (ι := ι) b) := by
    have h := (measurable_yuleTaxaDens (ι := ι)).comp (measurable_prodMk_left (x := b))
    simp only [Function.comp_def] at h
    exact h
  have h0 : ∀ i : ι, 0 ≤ (fun _ : ι => (0 : ℝ)) i := fun _ => le_rfl
  rw [yuleTaxaPrior_eq_withDensity hn hb]
  exact orientLaw_map_empty h0 hm

/-! ### Laws conditioned on the taxa: the ages and the oriented tree -/

theorem saPrior_ac (T : ℝ) (d : ι → ℝ) : saPrior lam mu psi rho r T d ≪ saRef d := by
  rw [saPrior_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

theorem fbdAgesLaw_ac (d : ι → ℝ) : fbdAgesLaw lam mu psi rho r d ≪ saRef d := by
  rw [fbdAgesLaw_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

variable (hp : BdsrParams lam mu psi rho r)

/-- **The fossilized birth-death law conditioned on the taxa, given the origin `T`, on the oriented
space**: the ages with density `2^{n-1}/n! · Z_T(d)` against `∏ (δ₀ + Leb)`, then the oriented law
given the ages (the density `saDens T d ∘ forget / (Z_T(d) · 2 ^ (n - 1))` against
`orientedSARef d`, `orientLaw_saPrior`). -/
theorem lintegral_orientJoint_fbdOriginTaxaLaw (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ}
    (hT : 0 ≤ T) (E : Finset ι) {G : (ι → ℝ) × OrientedSATree ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, G q ∂orientJoint (fbdOriginTaxaLaw hp T E)
      = (fbdOriginTaxaPiece hp T E univ)⁻¹ * orientConst ι * ∫⁻ d in univ.pi fun _ => Icc 0 T,
          (agesPattern E).indicator (fun d => fbdOriginAgesNorm lam mu psi rho r T d *
            ∫⁻ o, G (d, o) ∂orientLaw (saPrior lam mu psi rho r T d)) d
            ∂Measure.pi fun _ : ι => bdsTipRef :=
  lintegral_orientJoint_of (fun F hF => by
    rw [lintegral_fbdOriginTaxaLaw_ages hp hl hpsi hT E hF, mul_assoc]; rfl) hG

/-- **…and it pushes forward to the law conditioned on the taxa.** -/
theorem map_orientJoint_fbdOriginTaxaLaw (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ} (hT : 0 ≤ T)
    (E : Finset ι) :
    (orientJoint (fbdOriginTaxaLaw hp T E)).map (Prod.map id forget) = fbdOriginTaxaLaw hp T E :=
  map_orientJoint_of (κ := fun d => saPrior lam mu psi rho r T d) (fun F hF => by
    rw [lintegral_fbdOriginTaxaLaw_ages hp hl hpsi hT E hF, mul_assoc]; rfl)
    fun d hd => ae_forget_orientSA_of_ac hd (saPrior_ac T d)

/-- **The fossilized birth-death law conditioned on the taxa, the origin integrated out, on the oriented
space**: the ages with density `2^{n-1}/n! · Z_∞(d)`, then the oriented law given the ages (the
density of `orientLaw_fbdAgesLaw` against `orientedSARef d`). -/
theorem lintegral_orientJoint_fbdGivenTaxaLaw (hl : 0 < lam) (hpsi : 0 < psi) {E : Finset ι}
    (hE : E.Nonempty) {G : (ι → ℝ) × OrientedSATree ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, G q ∂orientJoint (fbdGivenTaxaLaw hp E)
      = (fbdGivenTaxaPiece hp E univ)⁻¹ * orientConst ι * ∫⁻ d in univ,
          (agesPattern E).indicator (fun d => fbdAgesNorm lam mu psi rho r d *
            ∫⁻ o, G (d, o) ∂orientLaw (fbdAgesLaw lam mu psi rho r d)) d
            ∂Measure.pi fun _ : ι => bdsTipRef :=
  lintegral_orientJoint_of (fun F hF => by
    rw [lintegral_fbdGivenTaxaLaw_ages hp hl hpsi hE hF, mul_assoc, Measure.restrict_univ]) hG

theorem map_orientJoint_fbdGivenTaxaLaw (hl : 0 < lam) (hpsi : 0 < psi) {E : Finset ι}
    (hE : E.Nonempty) :
    (orientJoint (fbdGivenTaxaLaw hp E)).map (Prod.map id forget) = fbdGivenTaxaLaw hp E :=
  map_orientJoint_of (S := univ) (κ := fun d => fbdAgesLaw lam mu psi rho r d) (fun F hF => by
    rw [lintegral_fbdGivenTaxaLaw_ages hp hl hpsi hE hF, mul_assoc, Measure.restrict_univ])
    fun d hd => ae_forget_orientSA_of_ac hd (fbdAgesLaw_ac d)

/-- **The fossilized birth-death law conditioned on the taxa, given the root age `R`, on the oriented
space**: the ages with density `2^{n-1}/n! · g(R)² · Z_R(d)`, then the oriented law given the ages
and the root age. -/
theorem lintegral_orientJoint_fbdRootTaxaLaw (hn : 2 ≤ Fintype.card ι) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 ≤ rho) (R : ℝ) (E : Finset ι)
    {G : (ι → ℝ) × OrientedSATree ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, G q ∂orientJoint (fbdRootTaxaLaw lam mu psi rho r R E)
      = (fbdRootTaxaPiece lam mu psi rho r R E univ)⁻¹ *
          (orientConst ι * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2)) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R,
            (agesPattern E).indicator (fun d => fbdRootAgesNorm lam mu psi rho r R d *
              ∫⁻ o, G (d, o) ∂orientLaw (saRootPrior lam mu psi rho r d R)) d
            ∂Measure.pi fun _ : ι => bdsTipRef :=
  lintegral_orientJoint_of (fun F hF => by
    rw [lintegral_fbdRootTaxaLaw_ages hn hl hpsi hrho R E hF]; exact (mul_assoc _ _ _).symm) hG

theorem map_orientJoint_fbdRootTaxaLaw (hn : 2 ≤ Fintype.card ι) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 ≤ rho) (R : ℝ) (E : Finset ι) :
    (orientJoint (fbdRootTaxaLaw lam mu psi rho r R E)).map (Prod.map id forget)
      = fbdRootTaxaLaw lam mu psi rho r R E :=
  map_orientJoint_of (κ := fun d => saRootPrior lam mu psi rho r d R) (fun F hF => by
    rw [lintegral_fbdRootTaxaLaw_ages hn hl hpsi hrho R E hF]; exact (mul_assoc _ _ _).symm)
    fun d hd => Measure.ae_smul_measure (ae_saRootMeasure_forget hd R) _

end OrientedSATree

end PhyloLean
