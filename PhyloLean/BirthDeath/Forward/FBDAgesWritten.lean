import PhyloLean.BirthDeath.Forward.FBDTaxaDensity
import PhyloLean.BirthDeath.Forward.RootAgesKernelSA
import PhyloLean.BirthDeath.Forward.FBDGivenAges
import PhyloLean.BirthDeath.Forward.FossilAgesCPP
import PhyloLean.BirthDeath.SampledAncestorsRootAge

/-!
# The fossilized birth-death laws given the taxa and their ages, in their parameters and written out

The two laws PhyloSpec's `FossilizedBirthDeath` is bound to (`Spec/Bindings`): given the root age
`R`, the taxa and their ages `d`, `saRootPrior d R`; and given the taxa and their ages, the origin
integrated out under the improper uniform prior, `fbdAgesLaw d` (`FBDGivenAges`).

**The law with the origin integrated out as a density in its parameters.** Its reference measure
`saRef d` does not depend on the parameters; its density `fbdAgesDens d / Z_∞(d)` is finite at
every tree (`fbdAgesDens_ne_top`) and measurable jointly in the parameters and the tree
(`measurable_fbdAgesDens_param`, `measurable_fbdAgesNorm_param`), so it is a density that an engine
can evaluate and a `PSDistribution`.

**The laws written out.** For each set `A` of sampled ancestors and each ranked tree `τ` carrying
it, the heights `y` of the vertices in order of rank have the reference measure `saHeightMeasure d
A τ` (below the root `saRootHeightMeasure d A τ`): Lebesgue measure on the height of a branching,
the point mass at `d a` on the height of the vertex of the sampled ancestor `a`. On the heights
that fit the ranked tree (`agesSupport`, `agesRootSupport`) the density is

`ḡ(M) / Z_∞(d) · ∏ᵢ (ψ/2 if i ∈ A, else w(dᵢ)) · ∏ⱼ (λ g(yⱼ) if j is a branching)`

with the origin integrated out, `M` the height of the root vertex and `ḡ = bdsGTail`
(`fbdAgesLaw_eq_sum`), and given the root age

`1 / Z_R(d) · ∏ᵢ (ψ/2 if i ∈ A, else w(dᵢ)) · ∏ⱼ (λ g(yⱼ) if j is a branching)`

over the vertices below the root (`saRootPrior_eq_sum`). The largest age is the height of the root
vertex only for almost every `y` (`maxAge_eq_agesRootHeight`): the height of the vertex of a sampled
ancestor is its age by the point mass (`ae_saHeightMeasure_ancestor`).

**The normalisers, step by step.** With `m` ages `0` and the `k` fossil ages `s_0 < ⋯ < s_{k-1}`
distinct, `Ψ_i` is the polynomial after the `i` youngest fossils (`agesPoly`, `FossilAgesRec`):
`Ψ_0(y) = (m - 1)! (4ρ)^m y^m` and `Ψ_{i+1}(y) = (y - u(s_i)) (ψ + w(s_i) (y - u(s_i))) Ψ_i'(y)`,
and `Z_R(d) = Ψ_k''(u(R)) / 2^{n-1}`, `Z_∞(d) = Ψ_k(λ ḡ(0)) / (λ 2^{n-1})`.

| Object | Meaning |
|---|---|
| `ancestorAge d A τ j` | the age of the sampled ancestor whose vertex has rank `j` |
| `saTreeOf d A τ y` | the sampled-ancestor tree with the heights `y`, in order of rank |
| `agesRootHeight y` | `M`: the height `y_{n-2}` of the root vertex, `0` for one taxon |
| `fossilNum d`, `fossilAge d i` | `k`, the number of fossils, and `s_i`, the `i`-th youngest fossil age |
| `agesPsi i y`, `agesPsi' i y`, `agesPsi'' i y` | `Ψ_i(y)` and its first two derivatives |
| `agesSupport d A τ`, `agesRootSupport d A τ R` | the heights that fit the ranked tree: of all the vertices; of those below the root at `R` |

| Theorem | Statement |
|---|---|
| `fbdAgesDens_ne_top` | the density with the origin integrated out is finite at every tree |
| `measurable_fbdAgesDens_param`, `measurable_fbdAgesNorm_param` | **the density and the normaliser are measurable in the parameters** |
| `saCoord_eq`, `ancestorAge_parentRank` | the reference measure of the height of rank `j`: `δ` at the ancestor's age, else Lebesgue |
| `fbdAgesLaw_eq_sum`, `saRootPrior_eq_sum` | **the two laws, written out** |
| `agesPsi_zero`, `agesPsi_succ` | `Ψ_0` and the step of the recursion, as functions of `y` |
| `fbdRootAgesNorm_eq_agesPsi`, `fbdAgesNorm_eq_agesPsi` | **the two normalisers from `Ψ_k`** |
| `fossilAge_eq_sort` | `s_i` is the `i`-th smallest of the nonzero ages |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {lam mu psi rho r : ℝ}

/-! ### The density with the origin integrated out is finite -/

/-- **The density with the origin integrated out is finite at every tree.** -/
theorem fbdAgesDens_ne_top [Nonempty ι] (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) (d : ι → ℝ) (p : SATree ι) :
    fbdAgesDens lam mu psi rho r d p ≠ ∞ := by
  classical
  have hm : ∀ τ : RankedTrees ι, Measurable fun T : ℝ =>
      if rankedOfGen p.2.toGen = some τ.1 then saTaxa lam mu psi rho r d p.1 *
        saHeights lam mu psi rho T p.1 τ.1 (rankHeights p.2.toGen (Fintype.card ι - 1)) else 0 := by
    intro τ
    split_ifs
    · exact measurable_const.mul ((measurable_saHeights_joint p.1 τ.1).comp
        (measurable_id.prodMk measurable_const))
    · exact measurable_const
  rw [← lt_top_iff_ne_top]
  calc fbdAgesDens lam mu psi rho r d p
      ≤ ∫⁻ T in Ioi 0, saDens lam mu psi rho r T d p :=
        lintegral_mono fun T => indicator_le_self _ _ T
    _ = ∑ τ : RankedTrees ι, ∫⁻ T in Ioi 0, (if rankedOfGen p.2.toGen = some τ.1 then
          saTaxa lam mu psi rho r d p.1 *
            saHeights lam mu psi rho T p.1 τ.1 (rankHeights p.2.toGen (Fintype.card ι - 1))
          else 0) := lintegral_finsetSum _ fun τ _ => hm τ
    _ < ∞ := by
        refine ENNReal.sum_lt_top.2 fun τ _ => ?_
        split_ifs
        · have hTx : saTaxa lam mu psi rho r d p.1 ≠ ∞ := by
            unfold saTaxa
            exact ENNReal.prod_ne_top fun i _ => by split_ifs <;> exact ENNReal.ofReal_ne_top
          rw [lintegral_const_mul' _ _ hTx]
          refine ENNReal.mul_lt_top hTx.lt_top
            ((lintegral_saHeights_origin_le hc1 hc2 p.1 τ.1 _).trans_lt ?_)
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.prod_lt_top fun j _ => ?_)
          split_ifs
          · exact ENNReal.one_lt_top
          · exact (indicator_le_self _ _ _).trans_lt ENNReal.ofReal_lt_top
        · simp

/-! ### Measurable in the parameters -/

section Param

variable [Nonempty ι]

variable {Φ : Type*} [MeasurableSpace Φ] {lamF muF psiF rhoF remF : Φ → ℝ}

theorem measurable_saHeightProd_param (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) {x : Φ → Fin (Fintype.card ι - 1) → ℝ}
    (hx : Measurable x) (A : Finset ι) (τ : RankedTree ι) :
    Measurable fun φ => saHeightProd (lamF φ) (muF φ) (psiF φ) (rhoF φ) A τ (x φ) := by
  unfold saHeightProd
  refine Finset.measurable_prod _ fun j _ => ?_
  split_ifs
  · exact measurable_const
  · exact ENNReal.measurable_ofReal.comp
      (hl.mul (measurable_bdsG_comp hl hm hp hr ((measurable_pi_apply j).comp hx)))

theorem measurable_saHeights_param (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) {T : Φ → ℝ} (hT : Measurable T)
    (A : Finset ι) (τ : RankedTree ι) :
    Measurable fun q : Φ × (Fin (Fintype.card ι - 1) → ℝ) =>
      saHeights (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) (T q.1) A τ q.2 := by
  set W := {q : Φ × (Fin (Fintype.card ι - 1) → ℝ) |
    q.2 ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T q.1} ∩ posIncr _}
  have hW : MeasurableSet W := by
    have : W = (⋂ j, {q : Φ × (Fin (Fintype.card ι - 1) → ℝ) | q.2 j < T q.1}) ∩
        Prod.snd ⁻¹' posIncr _ := by
      ext q; simp [W]
    rw [this]
    exact (MeasurableSet.iInter fun j => measurableSet_lt
      ((measurable_pi_apply j).comp measurable_snd) (hT.comp measurable_fst)).inter
      (measurable_snd (measurableSet_posIncr _))
  have e : (fun q : Φ × (Fin (Fintype.card ι - 1) → ℝ) =>
        saHeights (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) (T q.1) A τ q.2)
      = W.indicator fun q =>
          ENNReal.ofReal (bdsG (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) (T q.1)) *
            saHeightProd (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) A τ q.2 := by
    funext q; rfl
  rw [e]
  exact ((ENNReal.measurable_ofReal.comp (measurable_bdsG_comp (hl.comp measurable_fst)
    (hm.comp measurable_fst) (hp.comp measurable_fst) (hr.comp measurable_fst)
    (hT.comp measurable_fst))).mul (measurable_saHeightProd_param (hl.comp measurable_fst)
    (hm.comp measurable_fst) (hp.comp measurable_fst) (hr.comp measurable_fst) measurable_snd
    A τ)).indicator hW

/-- `saDens` is measurable jointly in the parameters, the origin and the tree. -/
theorem measurable_saDens_param (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) {T : Φ → ℝ}
    (hT : Measurable T) (d : ι → ℝ) :
    Measurable fun q : Φ × SATree ι =>
      saDens (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) (remF q.1) (T q.1) d q.2 := by
  have hA : ∀ A : Finset ι, Measurable fun q : Φ × TimeTree ι =>
      saDens (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) (remF q.1) (T q.1) d (A, q.2) := fun A => by
    have hTx := measurable_saTaxa_param hl hm hp hr hrem d A
    have := measurable_rankTreeDens_param (g := fun φ τ x =>
      saTaxa (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) d A *
        saHeights (lamF φ) (muF φ) (psiF φ) (rhoF φ) (T φ) A τ x) fun τ =>
      (hTx.comp measurable_fst).mul (measurable_saHeights_param hl hm hp hr hT A τ)
    exact this
  have h2 : Measurable fun z : Finset ι × (Φ × TimeTree ι) =>
      saDens (lamF z.2.1) (muF z.2.1) (psiF z.2.1) (rhoF z.2.1) (remF z.2.1) (T z.2.1) d
        (z.1, z.2.2) :=
    measurable_from_prod_countable_right fun A => hA A
  have h3 : Measurable fun q : Φ × SATree ι => (q.2.1, (q.1, q.2.2)) :=
    measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  have := h2.comp h3
  exact this

/-- **The density with the origin integrated out is measurable jointly in the parameters and the
tree.** -/
theorem measurable_fbdAgesDens_param (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (d : ι → ℝ) :
    Measurable fun q : Φ × SATree ι =>
      fbdAgesDens (lamF q.1) (muF q.1) (psiF q.1) (rhoF q.1) (remF q.1) d q.2 := by
  have h := measurable_saDens_param (Φ := Φ × ℝ) (hl.comp measurable_fst) (hm.comp measurable_fst)
    (hp.comp measurable_fst) (hr.comp measurable_fst) (hrem.comp measurable_fst)
    (T := Prod.snd) measurable_snd d
  have hJ : Measurable fun z : (Φ × SATree ι) × ℝ => (originsAbove d).indicator (fun T =>
      saDens (lamF z.1.1) (muF z.1.1) (psiF z.1.1) (rhoF z.1.1) (remF z.1.1) T d z.1.2) z.2 := by
    have e : (fun z : (Φ × SATree ι) × ℝ => (originsAbove d).indicator (fun T =>
        saDens (lamF z.1.1) (muF z.1.1) (psiF z.1.1) (rhoF z.1.1) (remF z.1.1) T d z.1.2) z.2)
        = (Prod.snd ⁻¹' originsAbove d).indicator fun z =>
          saDens (lamF z.1.1) (muF z.1.1) (psiF z.1.1) (rhoF z.1.1) (remF z.1.1) z.2 d z.1.2 := by
      funext z; rfl
    rw [e]
    exact (h.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
      measurable_fst.snd)).indicator (measurable_snd (measurableSet_originsAbove d))
  exact hJ.lintegral_prod_right'

/-- **The normaliser with the origin integrated out is measurable in the parameters.** -/
theorem measurable_fbdAgesNorm_param (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (d : ι → ℝ) :
    Measurable fun φ => fbdAgesNorm (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) d := by
  have e : (fun φ => fbdAgesNorm (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) d)
      = fun φ => ∫⁻ p, fbdAgesDens (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) d p ∂saRef d := by
    funext φ
    rw [fbdAgesNorm, fbdAgesMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [e]
  exact (measurable_fbdAgesDens_param hl hm hp hr hrem d).lintegral_prod_right'

end Param

/-- **The law given the taxa and the ages, the origin integrated out, is `saRef d` with the density
`fbdAgesDens d / Z_∞(d)`.** -/
theorem fbdAgesLaw_eq_withDensity_div [Nonempty ι] (d : ι → ℝ) :
    fbdAgesLaw lam mu psi rho r d = (saRef d).withDensity fun p =>
      fbdAgesDens lam mu psi rho r d p / fbdAgesNorm lam mu psi rho r d := by
  have e : (fun p => fbdAgesDens lam mu psi rho r d p / fbdAgesNorm lam mu psi rho r d)
      = (fbdAgesNorm lam mu psi rho r d)⁻¹ • fbdAgesDens lam mu psi rho r d := by
    funext p
    rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [e, withDensity_smul _ (measurable_fbdAgesDens d)]
  rfl

/-! ### The coordinates -/

open Classical in
/-- The age of the sampled ancestor whose vertex has rank `j`; `0` when the vertex of rank `j` is
a branching. -/
noncomputable def ancestorAge (d : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) (j : ℕ) : ℝ :=
  if h : ∃ a ∈ A, parentRank τ a = j then d h.choose else 0

/-- **The age at the vertex of the sampled ancestor `i` is `dᵢ`.** -/
theorem ancestorAge_parentRank (d : ι → ℝ) {A : Finset ι} {τ : RankedTree ι}
    (hfit : FitsAncestors τ A) {i : ι} (hi : i ∈ A) : ancestorAge d A τ (parentRank τ i) = d i := by
  have h : ∃ a ∈ A, parentRank τ a = parentRank τ i := ⟨i, hi, rfl⟩
  rw [ancestorAge, dite_eq_left h, hfit.2 h.choose_spec.1 hi h.choose_spec.2]

/-- **The reference measure of the height of the vertex of rank `j`**: the point mass at the
sampled ancestor's age, or Lebesgue measure for a branching. -/
theorem saCoord_eq (d : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) (j : Fin (Fintype.card ι - 1)) :
    saCoord d A τ j = if saAncestorNode τ A j = 1 then Measure.dirac (ancestorAge d A τ j)
      else volume := by
  by_cases h : ∃ a ∈ A, parentRank τ a = j
  · have h' : saAncestorNode τ A j = 1 := by
      simp only [saAncestorNode, Finset.mem_image, h, ↓reduceIte]
    rw [ite_eq_left h', saCoord, ancestorAge, dite_eq_left h, dite_eq_left h]
  · have h' : saAncestorNode τ A j ≠ 1 := by
      simp only [saAncestorNode, Finset.mem_image, h, ↓reduceIte]; norm_num
    rw [ite_eq_right h', saCoord, dite_eq_right h]

/-- The sampled-ancestor tree with the ancestors `A`, the ranked tree `τ` and the heights `y` of
its vertices in order of rank, for the ages `d`. -/
noncomputable def saTreeOf [Nonempty ι] (d : ι → ℝ) (A : Finset ι) (τ : RankedTree ι)
    (y : Fin (Fintype.card ι - 1) → ℝ) : SATree ι := (A, treeOfHeights (saTimes d A) τ y)

theorem measurable_saTreeOf [Nonempty ι] (d : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) :
    Measurable (saTreeOf d A τ) :=
  measurable_prodMk_left.comp (measurable_treeOfHeights _ τ)

/-- `M`: the height `y_{n-2}` of the root vertex, the vertex of the highest rank; `0` for one
taxon, which has no vertex. -/
noncomputable def agesRootHeight (y : Fin (Fintype.card ι - 1) → ℝ) : ℝ :=
  if h : 2 ≤ Fintype.card ι then y ⟨Fintype.card ι - 2, by omega⟩ else 0

/-- The heights `y` of the vertices of a tree with the ancestors `A`, the ranked tree `τ` and the
ages `d`: they are valid for the ages, positive and increasing. -/
def agesSupport (d : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) :
    Set (Fin (Fintype.card ι - 1) → ℝ) :=
  {y | y ∈ validHeights (saTimes d A) τ ∧ y ∈ posIncr (Fintype.card ι - 1)}

/-- The heights `y` below the root of a tree with the ancestors `A`, the ranked tree `τ`, the ages
`d` and the root at `R`: with `R` on top they are valid for the ages, positive and increasing. -/
def agesRootSupport (d : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) (R : ℝ) :
    Set (Fin (Fintype.card ι - 2) → ℝ) :=
  {y | rootHeights R y ∈ validHeights (saTimes d A) τ ∧
    rootHeights R y ∈ posIncr (Fintype.card ι - 1)}

theorem measurableSet_agesSupport (d : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) :
    MeasurableSet (agesSupport d A τ) :=
  (measurableSet_validHeights _ τ).inter (measurableSet_posIncr _)

theorem measurableSet_agesRootSupport (d : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) (R : ℝ) :
    MeasurableSet (agesRootSupport d A τ R) :=
  have h : Measurable fun y : Fin (Fintype.card ι - 2) → ℝ => rootHeights (ι := ι) R y :=
    measurable_rootHeights.comp (measurable_const.prodMk measurable_id)
  (h (measurableSet_validHeights _ τ)).inter (h (measurableSet_posIncr _))

/-- **The height of the vertex of a sampled ancestor is its age**, for almost every height vector
of the reference measure. -/
theorem ae_saHeightMeasure_ancestor (d : ι → ℝ) {A : Finset ι} {τ : RankedTree ι}
    (hfit : FitsAncestors τ A) :
    ∀ᵐ y ∂saHeightMeasure d A τ, ∀ i, ∀ hi : i ∈ A, y ⟨parentRank τ i, hfit.1 i hi⟩ = d i := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun hi => ?_
  have h : ∀ᵐ x ∂saCoord d A τ ⟨parentRank τ i, hfit.1 i hi⟩, x = d i := by
    have hb : saAncestorNode τ A (parentRank τ i) = 1 := by
      rw [saAncestorNode, ite_eq_left (Finset.mem_image_of_mem _ hi)]
    rw [saCoord_eq]
    simp only [hb, ↓reduceIte, ancestorAge_parentRank d hfit hi]
    exact (ae_dirac_iff (measurableSet_singleton (d i))).2 rfl
  exact (Measure.tendsto_eval_ae_ae (μ := saCoord d A τ)
    (i := ⟨parentRank τ i, hfit.1 i hi⟩)).eventually h

/-- **The largest age is the height of the root vertex**, on the heights that fit the ranked tree
and put every sampled ancestor at its age, for ages in `[0, ∞)`, some age `0`. -/
theorem maxAge_eq_agesRootHeight {d : ι → ℝ} (h0 : ∃ i, d i = 0) {A : Finset ι}
    {τ : RankedTree ι} (hfit : FitsAncestors τ A) {y : Fin (Fintype.card ι - 1) → ℝ}
    (hy : y ∈ agesSupport d A τ) (hA : ∀ i, ∀ hi : i ∈ A, y ⟨parentRank τ i, hfit.1 i hi⟩ = d i) :
    maxAge d y = agesRootHeight y := by
  obtain ⟨hv, hpos⟩ := hy
  obtain ⟨i0, hi0⟩ := h0
  have : Nonempty ι := ⟨i0⟩
  unfold agesRootHeight
  split_ifs with hn
  · set L : Fin (Fintype.card ι - 1) := ⟨Fintype.card ι - 2, by omega⟩
    have hyL : ∀ j, y j ≤ y L := fun j => hpos.1.monotone (Fin.mk_le_mk.2 (by omega))
    refine le_antisymm ((maxAge_le_iff _ _ _).2 ⟨(hpos.2 L).le, fun i => ?_, hyL⟩)
      (((maxAge_le_iff _ _ _).1 le_rfl).2.2 L)
    by_cases hi : i ∈ A
    · rw [← hA i hi]; exact hyL _
    · obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
      have hlt := lt_genOf_of_mem_validHeights hv hb.symm
      have hst : saTimes d A i = d i := by simp [saTimes, hi]
      rw [hst] at hlt
      refine hlt.le.trans ?_
      unfold genOf
      simp only [hb.symm, ↓reduceIte]
      split_ifs
      · exact hyL _
      · exact (hpos.2 L).le
  · have h1 : Fintype.card ι = 1 := by
      have := Fintype.card_pos (α := ι); omega
    refine le_antisymm ((maxAge_le_iff _ _ _).2 ⟨le_rfl, fun i => ?_, fun j => ?_⟩)
      (maxAge_nonneg _ _)
    · rw [Fintype.card_le_one_iff.1 h1.le i i0, hi0]
    · exact absurd j.isLt (by omega)

/-! ### The factors -/

theorem saTaxa_eq_prod (d : ι → ℝ) (A : Finset ι) :
    saTaxa lam mu psi rho 0 d A = ∏ i, ENNReal.ofReal (if saAncestor A i = 1 then psi / 2
      else saTip lam mu psi rho 0 (d i)) := by
  unfold saTaxa
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A <;> simp [saAncestor, hi]

theorem saHeightProd_eq_prod (A : Finset ι) (τ : RankedTree ι)
    (y : Fin (Fintype.card ι - 1) → ℝ) :
    saHeightProd lam mu psi rho A τ y = ∏ j : Fin (Fintype.card ι - 1),
      ENNReal.ofReal (if saAncestorNode τ A j = 1 then 1 else lam * bdsG lam mu psi rho (y j)) := by
  unfold saHeightProd
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : (j : ℕ) ∈ A.image (parentRank τ)
  · simp only [saAncestorNode, hj, ↓reduceIte, ENNReal.ofReal_one]
  · simp only [saAncestorNode, hj, ↓reduceIte, zero_ne_one]

/-! ### The origin integrated out, written out -/

section Integrated

variable [Nonempty ι]

/-- The density with the origin integrated out, at the tree with the valid heights `y`. -/
theorem fbdAgesDens_saTreeOf (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (A : Finset ι) (τ : RankedTrees ι)
    {y : Fin (Fintype.card ι - 1) → ℝ} (hy : y ∈ validHeights (saTimes d A) τ.1) :
    fbdAgesDens lam mu psi rho r d (saTreeOf d A τ.1 y)
      = saTaxa lam mu psi rho r d A * saHeightsTail lam mu psi rho A τ.1 d y := by
  have hs : ∀ T, saDens lam mu psi rho r T d (saTreeOf d A τ.1 y)
      = saTaxa lam mu psi rho r d A * saHeights lam mu psi rho T A τ.1 y := fun T =>
    rankTreeDens_treeOfHeights (g := fun τ x => saTaxa lam mu psi rho r d A *
      saHeights lam mu psi rho T A τ x) τ hy
  have hTx : saTaxa lam mu psi rho r d A ≠ ∞ := by
    unfold saTaxa
    exact ENNReal.prod_ne_top fun i _ => by split_ifs <;> exact ENNReal.ofReal_ne_top
  unfold fbdAgesDens
  simp only [hs]
  by_cases hpos : y ∈ posIncr (Fintype.card ι - 1)
  · have key : ∀ T, (originsAbove d).indicator (fun T => saTaxa lam mu psi rho r d A *
          saHeights lam mu psi rho T A τ.1 y) T
        = {h : ℝ | (∀ i, d i ≤ h) ∧ ∀ j, y j < h}.indicator
            (fun h => ENNReal.ofReal (bdsG lam mu psi rho h)) T *
          (saTaxa lam mu psi rho r d A * saHeightProd lam mu psi rho A τ.1 y) := by
      intro T
      by_cases h1 : ∀ i, d i ≤ T
      · have hT : T ∈ originsAbove d := fun i _ => ⟨hd i, h1 i⟩
        rw [indicator_of_mem hT]
        unfold saHeights
        by_cases h2 : ∀ j, y j < T
        · rw [indicator_of_mem (⟨h2, hpos⟩ : y ∈ {x : Fin (Fintype.card ι - 1) → ℝ |
              ∀ j, x j < T} ∩ posIncr _),
            indicator_of_mem (show T ∈ {h : ℝ | (∀ i, d i ≤ h) ∧ ∀ j, y j < h} from ⟨h1, h2⟩)]
          simp only [saHeightProd]
          ring
        · rw [indicator_of_notMem (fun h : y ∈ {x : Fin (Fintype.card ι - 1) → ℝ |
              ∀ j, x j < T} ∩ posIncr _ => h2 h.1),
            indicator_of_notMem (fun h : T ∈ {h : ℝ | (∀ i, d i ≤ h) ∧ ∀ j, y j < h} => h2 h.2)]
          simp
      · rw [indicator_of_notMem (fun h : T ∈ originsAbove d => h1 fun i => (h i (mem_univ i)).2),
          indicator_of_notMem (fun h : T ∈ {h : ℝ | (∀ i, d i ≤ h) ∧ ∀ j, y j < h} => h1 h.1),
          zero_mul]
    have hm : Measurable ({h : ℝ | (∀ i, d i ≤ h) ∧ ∀ j, y j < h}.indicator
        fun h => ENNReal.ofReal (bdsG lam mu psi rho h)) :=
      (ENNReal.measurable_ofReal.comp measurable_bdsG').indicator (measurableSet_originSet d y)
    rw [lintegral_congr key, lintegral_mul_const _ hm, lintegral_origin hc1 hc2]
    unfold saHeightsTail
    rw [indicator_of_mem hpos]
    ring
  · have h0 : ∀ T, saHeights lam mu psi rho T A τ.1 y = 0 := fun T => by
      unfold saHeights
      exact indicator_of_notMem (fun h : y ∈ {x : Fin (Fintype.card ι - 1) → ℝ |
        ∀ j, x j < T} ∩ posIncr _ => hpos h.2) _
    unfold saHeightsTail
    simp only [h0, mul_zero, indicator_zero, lintegral_zero]
    rw [indicator_of_notMem hpos, mul_zero]

open Classical in
/-- **The fossilized birth-death law given the taxa and their ages `d`, the origin integrated out,
written out**, without removal, some age `0`: for each set `A` of sampled ancestors and each ranked
tree `τ` carrying it, the heights `y` of the vertices in order of rank have, against
`saHeightMeasure d A τ` on the heights that fit the ranked tree, the density

`ḡ(M) / Z_∞(d) · ∏ᵢ (ψ/2 if i ∈ A, else w(dᵢ)) · ∏ⱼ (λ g(yⱼ) if j is a branching)`,

`ḡ = bdsGTail` and `M` the height of the root vertex. -/
theorem fbdAgesLaw_eq_sum (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) (h0 : ∃ i, d i = 0) :
    fbdAgesLaw lam mu psi rho 0 d
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          (((saHeightMeasure d A τ.1).restrict (agesSupport d A τ.1)).withDensity fun y =>
            ENNReal.ofReal (bdsGTail lam mu psi rho (agesRootHeight y))
              / fbdAgesNorm lam mu psi rho 0 d *
            (∏ i, ENNReal.ofReal (if saAncestor A i = 1 then psi / 2
              else saTip lam mu psi rho 0 (d i))) *
            ∏ j : Fin (Fintype.card ι - 1), ENNReal.ofReal (if saAncestorNode τ.1 A j = 1 then 1
              else lam * bdsG lam mu psi rho (y j))).map (saTreeOf d A τ.1)
        else 0 := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hrho
  have hD : Measurable fun p => fbdAgesDens lam mu psi rho 0 d p / fbdAgesNorm lam mu psi rho 0 d :=
    (measurable_fbdAgesDens d).div_const _
  rw [fbdAgesLaw_eq_withDensity_div, saRef, withDensity_sum, Measure.sum_fintype]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [withDensity_map_eq measurable_prodMk_left hD, saFiberRef, withDensity_sum,
    Measure.sum_fintype]
  have hmap : ∀ s : RankedTrees ι → Measure (TimeTree ι),
      (∑ τ, s τ).map (Prod.mk A) = ∑ τ, (s τ).map (Prod.mk A) := fun s => by
    rw [← Measure.sum_fintype, Measure.map_sum measurable_prodMk_left.aemeasurable,
      Measure.sum_fintype]
  rw [hmap]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs with hfit
  · rw [withDensity_map_eq (measurable_treeOfHeights _ τ.1) (hD.comp measurable_prodMk_left),
      Measure.map_map measurable_prodMk_left (measurable_treeOfHeights _ τ.1)]
    change Measure.map (saTreeOf d A τ.1) _ = _
    congr 1
    have hV := measurableSet_validHeights (saTimes d A) τ.1
    have hS := measurableSet_agesSupport d A τ.1
    rw [← withDensity_indicator hV, ← withDensity_indicator hS]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_saHeightMeasure_ancestor d hfit] with y hyA
    by_cases hv : y ∈ validHeights (saTimes d A) τ.1
    · rw [indicator_of_mem hv]
      change fbdAgesDens lam mu psi rho 0 d (saTreeOf d A τ.1 y) / _ = _
      rw [fbdAgesDens_saTreeOf hc1 hc2 hd A τ hv]
      unfold saHeightsTail
      by_cases hpos : y ∈ posIncr (Fintype.card ι - 1)
      · have hy : y ∈ agesSupport d A τ.1 := ⟨hv, hpos⟩
        rw [indicator_of_mem hpos, indicator_of_mem hy, maxAge_eq_agesRootHeight h0 hfit hy hyA,
          saTaxa_eq_prod, saHeightProd_eq_prod]
        simp only [div_eq_mul_inv]
        ring
      · rw [indicator_of_notMem hpos, indicator_of_notMem (fun h : y ∈ agesSupport d A τ.1 => hpos h.2)]
        simp
    · rw [indicator_of_notMem hv,
        indicator_of_notMem (fun h : y ∈ agesSupport d A τ.1 => hv h.1)]
  · simp

end Integrated

/-! ### Given the root age, written out -/

section Root

variable [Nonempty ι]

open Classical in
/-- **The fossilized birth-death law given the root age `R`, the taxa and their ages `d`, written
out**, without removal: for each set `A` of sampled ancestors and each ranked tree `τ` carrying it
below the root, the heights `y` of the vertices below the root in order of rank have, against
`saRootHeightMeasure d A τ` on the heights that fit the ranked tree below the root at `R`, the
density

`1 / Z_R(d) · ∏ᵢ (ψ/2 if i ∈ A, else w(dᵢ)) · ∏ⱼ (λ g(yⱼ) if j is a branching)`. -/
theorem saRootPrior_eq_sum (d : ι → ℝ) (R : ℝ) :
    saRootPrior lam mu psi rho 0 d R
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          (((saRootHeightMeasure d A τ.1).restrict (agesRootSupport d A τ.1 R)).withDensity fun y =>
            1 / fbdRootAgesNorm lam mu psi rho 0 R d *
            (∏ i, ENNReal.ofReal (if saAncestor A i = 1 then psi / 2
              else saTip lam mu psi rho 0 (d i))) *
            ∏ j : Fin (Fintype.card ι - 2), ENNReal.ofReal (if saAncestorNode τ.1 A j = 1 then 1
              else lam * bdsG lam mu psi rho (y j))).map (saTreeOfRoot d A τ.1 R)
        else 0 := by
  rw [saRootPrior]
  change (fbdRootAgesNorm lam mu psi rho 0 R d)⁻¹ • _ = _
  rw [saRootMeasure, Measure.sum_fintype, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Measure.sum_fintype, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs with hfit
  · rw [← Measure.map_smul _ (measurable_saTreeOfRoot d A τ.1 R).aemeasurable,
      ← withDensity_smul _ (measurable_saRootDens d A τ.1 R),
      ← withDensity_indicator (measurableSet_agesRootSupport d A τ.1 R)]
    congr 2
    funext y
    simp only [Pi.smul_apply, smul_eq_mul]
    unfold saRootDens
    by_cases hv : rootHeights R y ∈ validHeights (saTimes d A) τ.1
    · rw [indicator_of_mem hv]
      unfold saRootH
      by_cases hpos : rootHeights R y ∈ posIncr (Fintype.card ι - 1)
      · rw [indicator_of_mem hpos, indicator_of_mem (show y ∈ agesRootSupport d A τ.1 R from
            ⟨hv, hpos⟩), saTaxa_eq_prod, lowerHeights_rootHeights, one_div, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : (j : ℕ) ∈ A.image (parentRank τ.1)
        · simp only [saAncestorNode, hj, ↓reduceIte, ENNReal.ofReal_one]
        · simp only [saAncestorNode, hj, ↓reduceIte, zero_ne_one]
      · rw [indicator_of_notMem hpos,
          indicator_of_notMem (fun h : y ∈ agesRootSupport d A τ.1 R => hpos h.2)]
        simp
    · rw [indicator_of_notMem hv,
        indicator_of_notMem (fun h : y ∈ agesRootSupport d A τ.1 R => hv h.1), mul_zero]
  · simp

end Root

/-! ### The normalisers, step by step -/

section Normaliser

open Polynomial

/-- `k`: the number of fossils, the samples of nonzero age. -/
noncomputable def fossilNum (d : ι → ℝ) : ℕ := (Finset.univ.filter fun i => d i ≠ 0).card

/-- `s_i`: the `i`-th youngest fossil age, counted from `0` (`0` for `i ≥ k`). -/
noncomputable def fossilAge (d : ι → ℝ) (i : ℕ) : ℝ := (fossilAges d).getD i 0

theorem length_fossilAges (d : ι → ℝ) : (fossilAges d).length = fossilNum d := by
  rw [fossilAges, Multiset.length_sort, Multiset.card_map]; rfl

/-- **`s_i` is the `i`-th smallest of the nonzero ages**, for distinct fossil ages. -/
theorem fossilAge_eq_sort {d : ι → ℝ} (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (i : ℕ) :
    fossilAge d i
      = (((Finset.univ.filter fun a => d a ≠ 0).image d).sort (· ≤ ·)).getD i 0 := by
  have h : ((Finset.univ.filter fun a => d a ≠ 0).image d).val
      = (Finset.univ.filter fun a => d a ≠ 0).val.map d :=
    Finset.image_val_of_injOn fun a ha b _ hab =>
      hinj a b hab (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
  rw [fossilAge, fossilAges, ← h]
  rfl

variable (lam mu psi rho) in
/-- The polynomial `Ψ_i` of the ages after the `i` youngest fossils (`agesPoly` at `r = 0`). -/
noncomputable def agesPsiPoly (d : ι → ℝ) (i : ℕ) : ℝ[X] :=
  agesPoly lam mu psi rho 0 (extantNum d) ((fossilAges d).take i)

variable (lam mu psi rho) in
/-- `Ψ_i(y)`: the polynomial of the ages after the `i` youngest fossils, at `y`. -/
noncomputable def agesPsi (d : ι → ℝ) (i : ℕ) (y : ℝ) : ℝ := (agesPsiPoly lam mu psi rho d i).eval y

variable (lam mu psi rho) in
/-- `Ψ_i'(y)`, the derivative of `Ψ_i` at `y` (`hasDerivAt_agesPsi`). -/
noncomputable def agesPsi' (d : ι → ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  (derivative (agesPsiPoly lam mu psi rho d i)).eval y

variable (lam mu psi rho) in
/-- `Ψ_i''(y)`, the second derivative of `Ψ_i` at `y` (`hasDerivAt_agesPsi'`). -/
noncomputable def agesPsi'' (d : ι → ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  (derivative (derivative (agesPsiPoly lam mu psi rho d i))).eval y

theorem hasDerivAt_agesPsi (d : ι → ℝ) (i : ℕ) (y : ℝ) :
    HasDerivAt (agesPsi lam mu psi rho d i) (agesPsi' lam mu psi rho d i y) y :=
  (agesPsiPoly lam mu psi rho d i).hasDerivAt y

theorem hasDerivAt_agesPsi' (d : ι → ℝ) (i : ℕ) (y : ℝ) :
    HasDerivAt (agesPsi' lam mu psi rho d i) (agesPsi'' lam mu psi rho d i y) y :=
  (derivative (agesPsiPoly lam mu psi rho d i)).hasDerivAt y

/-- **The start of the recursion**: `Ψ_0(y) = (m - 1)! (4ρ)^m y^m`. -/
theorem agesPsi_zero (d : ι → ℝ) (y : ℝ) :
    agesPsi lam mu psi rho d 0 y
      = ((extantNum d - 1).factorial : ℝ) * (4 * rho) ^ extantNum d * y ^ extantNum d := by
  simp [agesPsi, agesPsiPoly, agesPoly]

/-- **The step of the recursion**, the fossil of age `s_i` added:
`Ψ_{i+1}(y) = (y - u(s_i)) (ψ + w(s_i) (y - u(s_i))) Ψ_i'(y)`. -/
theorem agesPsi_succ (d : ι → ℝ) {i : ℕ} (hi : i < fossilNum d) (y : ℝ) :
    agesPsi lam mu psi rho d (i + 1) y
      = (y - agesU lam mu psi rho (fossilAge d i)) *
          (psi + saTip lam mu psi rho 0 (fossilAge d i) *
            (y - agesU lam mu psi rho (fossilAge d i))) * agesPsi' lam mu psi rho d i y := by
  rw [← length_fossilAges] at hi
  have h1 : (fossilAges d).take (i + 1) = (fossilAges d).take i ++ [fossilAge d i] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    simp [fossilAge, hi]
  have h2 : agesPsiPoly lam mu psi rho d (i + 1)
      = agesStep lam mu psi rho 0 (fossilAge d i) (agesPsiPoly lam mu psi rho d i) := by
    unfold agesPsiPoly agesPoly
    rw [h1, List.foldl_append]
    rfl
  rw [agesPsi, h2, agesPsi', agesStep]
  simp

theorem agesPsiPoly_fossilNum (d : ι → ℝ) : agesPsiPoly lam mu psi rho d (fossilNum d)
    = agesPoly lam mu psi rho 0 (extantNum d) (fossilAges d) := by
  rw [agesPsiPoly, ← length_fossilAges, List.take_length]

/-- **The normaliser given the root age**: `Z_R(d) = Ψ_k''(u(R)) / 2^{n-1}`, for distinct fossil
ages and at least one sample at the present. -/
theorem fbdRootAgesNorm_eq_agesPsi [Nonempty ι] (hp : BdsrParams lam mu psi rho 0) (hl : 0 < lam)
    (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < R) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : ∃ i, d i = 0) :
    fbdRootAgesNorm lam mu psi rho 0 R d
      = ENNReal.ofReal (agesPsi'' lam mu psi rho d (fossilNum d) (agesU lam mu psi rho R)
          / 2 ^ (Fintype.card ι - 1)) := by
  have hm' : 1 ≤ extantNum d := by
    obtain ⟨i, hi⟩ := hm
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  rw [fbdRootAgesNorm_eq_rec hp hl hpsi hn hd0 hdR hinj hm', agesPsi'', agesPsiPoly_fossilNum]
  rfl

/-- **The normaliser with the origin integrated out**: `Z_∞(d) = Ψ_k(λ ḡ(0)) / (λ 2^{n-1})`, for
distinct fossil ages and at least one sample at the present. -/
theorem fbdAgesNorm_eq_agesPsi [Nonempty ι] (hp : BdsrParams lam mu psi rho 0) (hl : 0 < lam)
    (hpsi : 0 < psi) {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : ∃ i, d i = 0) :
    fbdAgesNorm lam mu psi rho 0 d
      = ENNReal.ofReal (agesPsi lam mu psi rho d (fossilNum d) (lam * bdsGTail lam mu psi rho 0)
          / (lam * 2 ^ (Fintype.card ι - 1))) := by
  have hm' : 1 ≤ extantNum d := by
    obtain ⟨i, hi⟩ := hm
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  rw [fbdAgesNorm_eq_rec hp hl hpsi hd0 hinj hm', agesPsi, agesPsiPoly_fossilNum]
  rfl

end Normaliser

end PhyloLean
