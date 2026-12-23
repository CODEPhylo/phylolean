import PhyloLean.BirthDeath.Forward.FBDTaxaKernel

/-!
# The fossilized birth-death law on the taxa, written out as a measure

`fbdTaxaLaw` (`FBDTaxaLaw`), the fossilized birth-death law conditioned on the number of taxa, with
at least one extant sample, the origin integrated out under the improper uniform prior (#39), has
its density with the origin integrated out as an integral formula (`lintegral_fbdTaxaLaw_tail`,
`FBDTaxaDensity`). Here, without removal, it is written as an equation of measures: for each set
`A` of sampled ancestors and each ranked tree `τ` carrying it, `pi (saTipRef A) ⊗ Leb` on the
sampling ages of the tips and the heights of the `n - 1` vertices in order of rank, restricted to
the valid coordinates with a sample at the present (`taxaSupport`), with the density

`2^{n-1} ḡ(M) / (n! Zₙ) · ∏ᵢ (ψ/2 if i ∈ A, else w(dᵢ)) · ∏ⱼ (λ g(yⱼ) if j is a branching)`,

carried to `(ι → ℝ) × SATree ι` (`taxaJointMap`) and summed (`fbdTaxaLaw_eq_sum`,
`fbdTaxaTreeLaw_eq_sum`). `ḡ = bdsGTail` is the origin's factor `g(T)` integrated over the origins
above the largest age, which on the support is the height `M` of the root vertex
(`maxAge_eq_taxaRootHeight`).

| Object | Meaning |
|---|---|
| `taxaAge τ A z i`, `taxaHeight z j` | `dᵢ`, the sampling age of the taxon `i` (its coordinate for a tip, the height of its vertex for a sampled ancestor), and `yⱼ`, the height of the vertex of rank `j` |
| `taxaRootHeight z` | `M`: the height `y_{n-2}` of the root vertex, `0` for one taxon |
| `taxaSupport A τ` | the coordinates of a tree: ages `≥ 0`, valid heights, `0 < y₀ < ⋯ < y_{n-2}`, some age `0` |
| `taxaJointMap A τ` | the sampling ages and the sampled-ancestor tree at the coordinates |

| Theorem | Statement |
|---|---|
| `maxAge_eq_taxaRootHeight` | on the support the largest age is the height of the root vertex |
| `fbdTaxaLaw_eq_sum`, `fbdTaxaTreeLaw_eq_sum` | **the law, written out**, for `λ, ψ > 0` |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {lam mu psi rho : ℝ}

/-! ### The coordinates -/

/-- `dᵢ`: the sampling age of the taxon `i` at the coordinates `z` — its own coordinate for a tip,
the height of its vertex for a sampled ancestor (`saSubst`). -/
noncomputable def taxaAge (τ : RankedTree ι) (A : Finset ι)
    (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) (i : ι) : ℝ := saSubst τ A z.1 z.2 i

/-- `yⱼ`: the height of the vertex of rank `j` at the coordinates `z`. -/
def taxaHeight (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) (j : Fin (Fintype.card ι - 1)) :
    ℝ := z.2 j

/-- `M`: the height `y_{n-2}` of the root vertex, the vertex of the highest rank; `0` for one
taxon, which has no vertex. -/
noncomputable def taxaRootHeight (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) : ℝ :=
  if h : 2 ≤ Fintype.card ι then taxaHeight z ⟨Fintype.card ι - 2, by omega⟩ else 0

/-- The coordinates `z` of a tree with ancestors `A` and ranked tree `τ`: the sampling ages are
`≥ 0`, the heights are valid for them, positive and increasing, and some sample is at the
present. -/
def taxaSupport (A : Finset ι) (τ : RankedTree ι) :
    Set ((ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) :=
  {z | (∀ i, 0 ≤ taxaAge τ A z i) ∧ z.2 ∈ validHeights (saTimes (saSubst τ A z.1 z.2) A) τ ∧
    z.2 ∈ posIncr (Fintype.card ι - 1) ∧ ∃ i, taxaAge τ A z i = 0}

/-- The sampling ages and the sampled-ancestor tree at the coordinates `z`, for the ancestors `A`
and the ranked tree `τ`. -/
noncomputable def taxaJointMap (A : Finset ι) (τ : RankedTree ι)
    (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) : (ι → ℝ) × SATree ι :=
  (saSubst τ A z.1 z.2, (A, treeOfHeights (saTimes (saSubst τ A z.1 z.2) A) τ z.2))

theorem measurable_taxaJointMap (A : Finset ι) (τ : RankedTree ι) :
    Measurable (taxaJointMap A τ) :=
  (measurable_saSubst τ A).prodMk (measurable_const.prodMk
    (measurable_treeOfGen.comp ((measurable_genOf_saTimes A τ).comp
      ((measurable_saSubst τ A).prodMk measurable_snd))))

theorem measurableSet_taxaSupport (A : Finset ι) (τ : RankedTree ι) :
    MeasurableSet (taxaSupport A τ) := by
  have hd := measurable_saSubst (ι := ι) τ A
  have h1 : MeasurableSet {z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) |
      ∀ i, 0 ≤ taxaAge τ A z i} := by
    have : {z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) | ∀ i, 0 ≤ taxaAge τ A z i}
        = ⋂ i, {z | 0 ≤ saSubst τ A z.1 z.2 i} := by ext z; simp [taxaAge]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const ((measurable_pi_apply i).comp hd)
  have h4 : MeasurableSet {z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) |
      ∃ i, taxaAge τ A z i = 0} := by
    have : {z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) | ∃ i, taxaAge τ A z i = 0}
        = ⋃ i, {z | saSubst τ A z.1 z.2 i = 0} := by ext z; simp [taxaAge]
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_eq_fun ((measurable_pi_apply i).comp hd) measurable_const
  exact h1.inter ((((hd.prodMk measurable_snd) (measurableSet_validHeights_saTimes A τ))).inter
    ((measurable_snd (measurableSet_posIncr _)).inter h4))

theorem measurable_taxaRootHeight :
    Measurable (taxaRootHeight (ι := ι)) := by
  unfold taxaRootHeight taxaHeight
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact measurable_const

/-! ### The largest age is the height of the root vertex -/

/-- **On the support, the largest age is the height of the root vertex**: every sampling age is
below the vertex above it, and the heights increase with the rank. -/
theorem maxAge_eq_taxaRootHeight {A : Finset ι} {τ : RankedTree ι} (hfit : FitsAncestors τ A)
    {z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)} (hz : z ∈ taxaSupport A τ) :
    maxAge (saSubst τ A z.1 z.2) z.2 = taxaRootHeight z := by
  obtain ⟨h0, hv, hpos, i0, hi0⟩ := hz
  unfold taxaRootHeight taxaHeight
  split_ifs with hn
  · set L : Fin (Fintype.card ι - 1) := ⟨Fintype.card ι - 2, by omega⟩
    have hyL : ∀ j, z.2 j ≤ z.2 L := fun j => hpos.1.monotone (Fin.mk_le_mk.2 (by omega))
    have hL0 : 0 < z.2 L := hpos.2 L
    refine le_antisymm ((maxAge_le_iff _ _ _).2 ⟨hL0.le, fun i => ?_, hyL⟩)
      (((maxAge_le_iff _ _ _).1 le_rfl).2.2 L)
    unfold saSubst
    split_ifs with hi
    · exact hyL _
    · have hiA : i ∉ A := fun hA => hi ⟨hA, hfit.1 i hA⟩
      obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
      have hlt := lt_genOf_of_mem_validHeights hv hb.symm
      have hst : saTimes (saSubst τ A z.1 z.2) A i = z.1 i := by
        simp [saTimes, hiA, saSubst]
      rw [hst] at hlt
      refine hlt.le.trans ?_
      unfold genOf
      simp only [hb.symm, ↓reduceIte]
      split_ifs
      · exact hyL _
      · exact hL0.le
  · have h1 : Fintype.card ι = 1 := by
      have := Fintype.card_pos (α := ι); omega
    refine le_antisymm ((maxAge_le_iff _ _ _).2 ⟨le_rfl, fun i => ?_, fun j => ?_⟩)
      (maxAge_nonneg _ _)
    · have : i = i0 := Fintype.card_le_one_iff.1 h1.le i i0
      subst this
      exact hi0.le
    · exact absurd j.isLt (by omega)

/-! ### The law written out -/

variable (hp : BdsrParams lam mu psi rho 0)

open Classical in
/-- **The fossilized birth-death law on the number of taxa, the origin integrated out, written out.** For `λ, ψ > 0`: for each
set `A` of sampled ancestors and each ranked tree `τ` carrying it, the sampling ages of the tips
(against `δ₀ + Leb`) and the heights `y` of the `n - 1` vertices (against Lebesgue measure; a
sampled ancestor's age is the height of its vertex) have the density

`2^{n-1} ḡ(M) / (n! Zₙ) · ∏ᵢ (ψ/2 if i ∈ A, else w(dᵢ)) · ∏ⱼ (λ g(yⱼ) if j is a branching)`

on the valid coordinates with a sample at the present, with `ḡ = bdsGTail`, `M` the height of the
root vertex, `w(0) = 4 ρ`, `w(s) = ψ p₀(s) / g(s)` and `Zₙ` the normaliser `fbdTaxaNorm`. -/
theorem fbdTaxaLaw_eq_sum (hl : 0 < lam) (hpsi : 0 < psi) :
    fbdTaxaLaw (ι := ι) hp
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ((((Measure.pi (saTipRef A)).prod
              (volume : Measure (Fin (Fintype.card ι - 1) → ℝ))).restrict
            (taxaSupport A τ.1)).withDensity fun z =>
              2 ^ (Fintype.card ι - 1) * ENNReal.ofReal (bdsGTail lam mu psi rho (taxaRootHeight z))
                / (((Fintype.card ι).factorial : ℝ≥0∞) * fbdTaxaNorm hp (Fintype.card ι)) *
              (∏ i, ENNReal.ofReal (if saAncestor A i = 1 then psi / 2
                else saTip lam mu psi rho 0 (taxaAge τ.1 A z i))) *
              ∏ j : Fin (Fintype.card ι - 1), ENNReal.ofReal (if saAncestorNode τ.1 A j = 1 then 1
                else lam * bdsG lam mu psi rho (taxaHeight z j))).map (taxaJointMap A τ.1)
        else 0 := by
  set f : Finset ι → RankedTree ι → (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞ :=
    fun A τ z => 2 ^ (Fintype.card ι - 1) *
        ENNReal.ofReal (bdsGTail lam mu psi rho (taxaRootHeight z))
          / (((Fintype.card ι).factorial : ℝ≥0∞) * fbdTaxaNorm hp (Fintype.card ι)) *
        (∏ i, ENNReal.ofReal (if saAncestor A i = 1 then psi / 2
          else saTip lam mu psi rho 0 (taxaAge τ A z i))) *
        ∏ j : Fin (Fintype.card ι - 1), ENNReal.ofReal (if saAncestorNode τ A j = 1 then 1
          else lam * bdsG lam mu psi rho (taxaHeight z j)) with hf
  have hfm : ∀ A τ, Measurable (f A τ) := by
    intro A τ
    refine (((measurable_const.mul (ENNReal.measurable_ofReal.comp
      (measurable_bdsGTail_comp measurable_const measurable_const measurable_const
        measurable_const measurable_taxaRootHeight))).div_const _).mul
      (Finset.measurable_prod _ fun i _ => ?_)).mul (Finset.measurable_prod _ fun j _ => ?_)
    · refine ENNReal.measurable_ofReal.comp ?_
      split_ifs
      · exact measurable_const
      · exact measurable_saTip.comp ((measurable_pi_apply i).comp (measurable_saSubst τ A))
    · refine ENNReal.measurable_ofReal.comp ?_
      split_ifs
      · exact measurable_const
      · exact measurable_const.mul (measurable_bdsG'.comp
          ((measurable_pi_apply j).comp measurable_snd))
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFi := hF.indicator (measurableSet_extantSet (ι := ι))
  rw [lintegral_fbdTaxaLaw_tail hp hl hpsi hF, lintegral_finsetSum_measure]
  simp_rw [lintegral_finsetSum_measure]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hfit : FitsAncestors τ.1 A
  swap
  · simp only [hfit, ↓reduceIte, mul_zero, lintegral_zero_measure]
  simp only [hfit, ↓reduceIte]
  have hJ : Measurable fun q : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) =>
      taxaIntegrand lam mu psi rho 0 (extantSet.indicator F) A τ.1 (saSubst τ.1 A q.1 q.2, q.2) :=
    measurable_taxaIntegrand_comp measurable_const measurable_const measurable_const
      measurable_const measurable_const hFi A τ.1
      ((measurable_saSubst τ.1 A).prodMk measurable_snd)
  have hG : Measurable ((taxaSupport A τ.1).indicator (f A τ.1 * F ∘ taxaJointMap A τ.1)) :=
    ((hfm A τ.1).mul (hF.comp (measurable_taxaJointMap A τ.1))).indicator
      (measurableSet_taxaSupport A τ.1)
  rw [lintegral_map hF (measurable_taxaJointMap A τ.1)]
  erw [lintegral_withDensity_eq_lintegral_mul _ (hfm A τ.1) (hF.comp (measurable_taxaJointMap A τ.1))]
  rw [← lintegral_indicator (measurableSet_taxaSupport A τ.1),
    lintegral_prod _ hG.aemeasurable, ← mul_assoc,
    ← lintegral_const_mul _ hJ.lintegral_prod_right']
  refine lintegral_congr fun d => ?_
  rw [← lintegral_const_mul _ (show Measurable fun y => taxaIntegrand lam mu psi rho 0
    (extantSet.indicator F) A τ.1 (saSubst τ.1 A (d, y).1 (d, y).2, (d, y).2) from
      hJ.comp measurable_prodMk_left)]
  refine lintegral_congr fun y => ?_
  -- the integrands agree at every point
  have hZ : 2 ^ (Fintype.card ι - 1) * ENNReal.ofReal (bdsGTail lam mu psi rho (taxaRootHeight (d, y)))
      / (((Fintype.card ι).factorial : ℝ≥0∞) * fbdTaxaNorm hp (Fintype.card ι))
      = (fbdTaxaNorm hp (Fintype.card ι))⁻¹ * (orientConst ι * ENNReal.ofReal (bdsGTail lam mu psi rho (taxaRootHeight (d, y)))) := by
    rw [orientConst, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl (by simp [Nat.factorial_ne_zero])) (Or.inl (by simp))]
    ring
  by_cases hz : (d, y) ∈ taxaSupport A τ.1
  · rw [indicator_of_mem hz]
    obtain ⟨h0, hv, hpos, i0, hi0⟩ := hz
    have hext : (saSubst τ.1 A d y,
        ((A, treeOfHeights (saTimes (saSubst τ.1 A d y) A) τ.1 y) : SATree ι)) ∈ extantSet :=
      ⟨i0, hi0⟩
    have hbox : saSubst τ.1 A d y ∈ univ.pi fun _ : ι => Ici (0 : ℝ) := fun i _ => h0 i
    unfold taxaIntegrand saHeightsTail
    simp only
    rw [indicator_of_mem hbox, indicator_of_mem hv, indicator_of_mem hpos, indicator_of_mem hext,
      maxAge_eq_taxaRootHeight hfit ⟨h0, hv, hpos, i0, hi0⟩]
    simp only [hf, Pi.mul_apply, Function.comp_apply, Pi.one_apply, one_mul]
    rw [hZ]
    have e1 : saTaxa lam mu psi rho 0 (saSubst τ.1 A d y) A
        = ∏ i, ENNReal.ofReal (if saAncestor A i = 1 then psi / 2
          else saTip lam mu psi rho 0 (taxaAge τ.1 A (d, y) i)) := by
      unfold saTaxa
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A
      · simp [saAncestor, hi]
      · simp [saAncestor, hi, taxaAge]
    have e2 : saHeightProd lam mu psi rho A τ.1 y
        = ∏ j : Fin (Fintype.card ι - 1), ENNReal.ofReal (if saAncestorNode τ.1 A j = 1 then 1
          else lam * bdsG lam mu psi rho (taxaHeight (d, y) j)) := by
      unfold saHeightProd
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : (j : ℕ) ∈ A.image (parentRank τ.1)
      · simp [saAncestorNode, hj]
      · simp [saAncestorNode, hj, taxaHeight]
    rw [e1, e2]
    simp only [taxaJointMap]
    ring
  · rw [indicator_of_notMem hz]
    unfold taxaIntegrand saHeightsTail
    simp only
    by_cases h0 : ∀ i, 0 ≤ taxaAge τ.1 A (d, y) i
    · have hbox : saSubst τ.1 A d y ∈ univ.pi fun _ : ι => Ici (0 : ℝ) := fun i _ => h0 i
      rw [indicator_of_mem hbox]
      by_cases hv : y ∈ validHeights (saTimes (saSubst τ.1 A d y) A) τ.1
      · rw [indicator_of_mem hv]
        by_cases hpos : y ∈ posIncr (Fintype.card ι - 1)
        · rw [indicator_of_mem hpos]
          have hext : (saSubst τ.1 A d y,
              ((A, treeOfHeights (saTimes (saSubst τ.1 A d y) A) τ.1 y) : SATree ι)) ∉ extantSet :=
            fun ⟨i0, hi0⟩ => hz ⟨h0, hv, hpos, i0, hi0⟩
          rw [indicator_of_notMem hext]
          simp
        · rw [indicator_of_notMem hpos]; simp
      · rw [indicator_of_notMem hv]; simp
    · have hbox : saSubst τ.1 A d y ∉ univ.pi fun _ : ι => Ici (0 : ℝ) := fun hm =>
        h0 fun i => hm i (mem_univ i)
      rw [indicator_of_notMem hbox]; simp

open Classical in
/-- **The law on sampled-ancestor trees, written out**: the image under `Prod.snd` of
`fbdTaxaLaw_eq_sum`. -/
theorem fbdTaxaTreeLaw_eq_sum (hl : 0 < lam) (hpsi : 0 < psi) :
    fbdTaxaTreeLaw (ι := ι) hp
      = (∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ((((Measure.pi (saTipRef A)).prod
              (volume : Measure (Fin (Fintype.card ι - 1) → ℝ))).restrict
            (taxaSupport A τ.1)).withDensity fun z =>
              2 ^ (Fintype.card ι - 1) * ENNReal.ofReal (bdsGTail lam mu psi rho (taxaRootHeight z))
                / (((Fintype.card ι).factorial : ℝ≥0∞) * fbdTaxaNorm hp (Fintype.card ι)) *
              (∏ i, ENNReal.ofReal (if saAncestor A i = 1 then psi / 2
                else saTip lam mu psi rho 0 (taxaAge τ.1 A z i))) *
              ∏ j : Fin (Fintype.card ι - 1), ENNReal.ofReal (if saAncestorNode τ.1 A j = 1 then 1
                else lam * bdsG lam mu psi rho (taxaHeight z j))).map (taxaJointMap A τ.1)
        else 0).map Prod.snd := by
  classical
  rw [fbdTaxaTreeLaw, fbdTaxaLaw_eq_sum hp hl hpsi]

end PhyloLean
