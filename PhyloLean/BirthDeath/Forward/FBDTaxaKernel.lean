import PhyloLean.BirthDeath.Forward.FBDTaxaDensity
import PhyloLean.BirthDeath.Forward.RootJointSA
import PhyloLean.BirthDeath.Forward.RootCountSA

/-!
# The fossilized birth-death law on the taxa as a kernel in its parameters

`fbdTaxaLaw` (`FBDTaxaLaw`), the fossilized birth-death law conditioned on the number of taxa, with
at least one extant sample, the origin integrated out under the improper uniform prior (#39), is
defined from the forward process. Its density with the origin integrated out
(`lintegral_fbdTaxaLaw_tail`, `FBDTaxaDensity`) is an explicit function of the parameters against
reference measures that do not depend on them. So the law is measurable in the parameters: the
mass it gives a set `S` is the integral of that density over `S` divided by its integral over
everything (`fbdTaxaLaw_apply_eq_tail`), and both integrals are measurable in the parameters
(`measurable_fbdTaxaTail_comp`).

| Object | Meaning |
|---|---|
| `fbdTaxaTail lam mu psi rho r F` | `2 ^ (n - 1) / n!` times the integral of `F` against the density with the origin integrated out, on the trees with an extant sample |
| `fbdTaxaTreeLaw hp` | the law on sampled-ancestor trees, the image of `fbdTaxaLaw` under `Prod.snd` |
| `fbdTaxaKernel`, `fbdTaxaTreeKernel` | the two laws as kernels in `(λ, μ, ψ, ρ, r)` |

| Theorem | Statement |
|---|---|
| `measurable_taxaIntegrand_comp` | the integrand is measurable jointly in the parameters and the coordinates |
| `fbdTaxaNorm_eq_tail` | `Zₙ = fbdTaxaTail 1` |
| `fbdTaxaLaw_apply_eq_tail` | `fbdTaxaLaw S = (fbdTaxaTail 1)⁻¹ * fbdTaxaTail 1_S` |
| `measurable_fbdTaxaLaw`, `measurable_fbdTaxaTreeLaw` | **the laws are measurable in the parameters** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-! ### The integrand, measurable in the parameters -/

section Comp

variable {α : Type*} [MeasurableSpace α] {L M P Q Rm : α → ℝ}

theorem measurable_bdsGTail_comp (hL : Measurable L) (hM : Measurable M) (hP : Measurable P)
    (hQ : Measurable Q) {f : α → ℝ} (hf : Measurable f) :
    Measurable fun a => bdsGTail (L a) (M a) (P a) (Q a) (f a) := by
  unfold bdsGTail bdsC2 bdsC1
  fun_prop

theorem measurable_saHeightProd_comp (hL : Measurable L) (hM : Measurable M) (hP : Measurable P)
    (hQ : Measurable Q) {x : α → Fin (Fintype.card ι - 1) → ℝ} (hx : Measurable x)
    (A : Finset ι) (τ : RankedTree ι) :
    Measurable fun a => saHeightProd (L a) (M a) (P a) (Q a) A τ (x a) := by
  unfold saHeightProd
  refine Finset.measurable_prod _ fun j _ => ?_
  split_ifs
  · exact measurable_const
  · exact ENNReal.measurable_ofReal.comp
      (hL.mul (measurable_bdsG_comp hL hM hP hQ ((measurable_pi_apply j).comp hx)))

/-- **The integrand with the origin integrated out is measurable jointly in the parameters and the
coordinates.** -/
theorem measurable_taxaIntegrand_comp (hL : Measurable L) (hM : Measurable M) (hP : Measurable P)
    (hQ : Measurable Q) (hRm : Measurable Rm) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F)
    (A : Finset ι) (τ : RankedTree ι) {z : α → (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)}
    (hz : Measurable z) :
    Measurable fun a => taxaIntegrand (L a) (M a) (P a) (Q a) (Rm a) F A τ (z a) := by
  have hbox : MeasurableSet (univ.pi fun _ : ι => Ici (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ici
  have hW : MeasurableSet {a | (z a).2 ∈ posIncr (Fintype.card ι - 1)} :=
    hz.snd (measurableSet_posIncr _)
  have e : (fun a => taxaIntegrand (L a) (M a) (P a) (Q a) (Rm a) F A τ (z a)) = fun a =>
      (univ.pi fun _ : ι => Ici (0 : ℝ)).indicator 1 (z a).1 *
        ({z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) |
            z.2 ∈ validHeights (saTimes z.1 A) τ}.indicator 1 (z a) *
          (saTaxa (L a) (M a) (P a) (Q a) (Rm a) (z a).1 A *
            {a | (z a).2 ∈ posIncr (Fintype.card ι - 1)}.indicator (fun a =>
              ENNReal.ofReal (bdsGTail (L a) (M a) (P a) (Q a) (maxAge (z a).1 (z a).2)) *
                saHeightProd (L a) (M a) (P a) (Q a) A τ (z a).2) a *
            F ((z a).1, (A, treeOfHeights (saTimes (z a).1 A) τ (z a).2)))) := by
    funext a; rfl
  rw [e]
  refine ((measurable_one.indicator hbox).comp hz.fst).mul
    (((measurable_one.indicator (measurableSet_validHeights_saTimes A τ)).comp hz).mul
      (((measurable_saTaxa_comp hL hM hP hQ hRm hz.fst A).mul
        (((ENNReal.measurable_ofReal.comp (measurable_bdsGTail_comp hL hM hP hQ
          (measurable_maxAge.comp hz))).mul
          (measurable_saHeightProd_comp hL hM hP hQ hz.snd A τ)).indicator hW)).mul
        (hF.comp (hz.fst.prodMk (measurable_const.prodMk ?_)))))
  exact measurable_treeOfGen.comp ((measurable_genOf_saTimes A τ).comp hz)

end Comp

/-! ### The law as a ratio of integrals of its density -/

open Classical in
variable (ι) in
/-- `2 ^ (n - 1) / n!` times the integral of `F` against the density with the origin integrated
out, on the trees with a sample at the present (`lintegral_fbdTaxaLaw_tail`). -/
noncomputable def fbdTaxaTail (lam mu psi rho r : ℝ) (F : (ι → ℝ) × SATree ι → ℝ≥0∞) : ℝ≥0∞ :=
  orientConst ι * ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
    ∫⁻ d, (∫⁻ y, taxaIntegrand lam mu psi rho r (extantSet.indicator F) A τ.1
      (saSubst τ.1 A d y, y)) ∂Measure.pi (saTipRef A) else 0

section Ratio

variable {lam mu psi rho r : ℝ} (hp : BdsrParams lam mu psi rho r)

theorem lintegral_fbdTaxaLaw_eq_tail (hl : 0 < lam) (hpsi : 0 < psi)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdTaxaLaw hp = (fbdTaxaNorm hp (Fintype.card ι))⁻¹ *
      fbdTaxaTail ι lam mu psi rho r F :=
  lintegral_fbdTaxaLaw_tail hp hl hpsi hF

/-- **`Zₙ` is the integral of the density with the origin integrated out.** -/
theorem fbdTaxaNorm_eq_tail (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) :
    fbdTaxaNorm hp (Fintype.card ι) = fbdTaxaTail ι lam mu psi rho r 1 := by
  have h0 := (fbdTaxaNorm_pos hp hl hrho (Fintype.card_pos (α := ι))).ne'
  have ht := fbdTaxaNorm_ne_top hp hl hpsi (Fintype.card ι)
  have h1 : (fbdTaxaNorm hp (Fintype.card ι))⁻¹ * fbdTaxaTail ι lam mu psi rho r 1 = 1 := by
    have := isProbabilityMeasure_fbdTaxaLaw (ι := ι) hp hl hpsi hrho
    rw [← lintegral_fbdTaxaLaw_eq_tail hp hl hpsi measurable_one]
    simp
  calc fbdTaxaNorm hp (Fintype.card ι)
      = fbdTaxaNorm hp (Fintype.card ι) *
          ((fbdTaxaNorm hp (Fintype.card ι))⁻¹ * fbdTaxaTail ι lam mu psi rho r 1) := by
        rw [h1, mul_one]
    _ = fbdTaxaTail ι lam mu psi rho r 1 := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- **The mass of a set is the integral of the density over it divided by the integral over
everything.** -/
theorem fbdTaxaLaw_apply_eq_tail (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho)
    {S : Set ((ι → ℝ) × SATree ι)} (hS : MeasurableSet S) :
    fbdTaxaLaw hp S = (fbdTaxaTail ι lam mu psi rho r 1)⁻¹ *
      fbdTaxaTail ι lam mu psi rho r (S.indicator 1) := by
  rw [← fbdTaxaNorm_eq_tail hp hl hpsi hrho, ← lintegral_fbdTaxaLaw_eq_tail hp hl hpsi
    (measurable_one.indicator hS), lintegral_indicator_one hS]

end Ratio

/-- **The integral of the density is measurable in the parameters.** -/
theorem measurable_fbdTaxaTail_comp {α : Type*} [MeasurableSpace α] {L M P Q Rm : α → ℝ}
    (hL : Measurable L) (hM : Measurable M) (hP : Measurable P) (hQ : Measurable Q)
    (hRm : Measurable Rm) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun a => fbdTaxaTail ι (L a) (M a) (P a) (Q a) (Rm a) F := by
  classical
  have hFi := hF.indicator (measurableSet_extantSet (ι := ι))
  refine measurable_const.mul (Finset.measurable_sum _ fun A _ =>
    Finset.measurable_sum _ fun τ _ => ?_)
  by_cases hc : FitsAncestors τ.1 A
  · simp only [hc, ite_true]
    have hf : Measurable fun p : (α × (ι → ℝ)) × (Fin (Fintype.card ι - 1) → ℝ) =>
        taxaIntegrand (L p.1.1) (M p.1.1) (P p.1.1) (Q p.1.1) (Rm p.1.1) (extantSet.indicator F)
          A τ.1 (saSubst τ.1 A p.1.2 p.2, p.2) :=
      measurable_taxaIntegrand_comp (hL.comp measurable_fst.fst) (hM.comp measurable_fst.fst)
        (hP.comp measurable_fst.fst) (hQ.comp measurable_fst.fst) (hRm.comp measurable_fst.fst)
        hFi A τ.1 ((measurable_saSubst τ.1 A).comp (measurable_fst.snd.prodMk measurable_snd)
          |>.prodMk measurable_snd)
    exact hf.lintegral_prod_right'.lintegral_prod_right'
  · simp only [hc, ite_false]; exact measurable_const

/-! ### Kernels in the parameters -/

/-- **The law on sampled-ancestor trees**: the image of `fbdTaxaLaw` under `Prod.snd`. -/
noncomputable def fbdTaxaTreeLaw {lam mu psi rho r : ℝ} (hp : BdsrParams lam mu psi rho r) :
    Measure (SATree ι) :=
  (fbdTaxaLaw (ι := ι) hp).map Prod.snd

theorem isProbabilityMeasure_fbdTaxaTreeLaw {lam mu psi rho r : ℝ}
    (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho) :
    IsProbabilityMeasure (fbdTaxaTreeLaw (ι := ι) hp) := by
  have := isProbabilityMeasure_fbdTaxaLaw (ι := ι) hp hl hpsi hrho
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 this

/-! ### The sampling ages are read off the tree -/

/-- The ages recorded in the tree with ancestors `A`, ranked tree `τ` and valid heights are the
sampling ages it was built from. -/
theorem saAges_treeOfHeights {d : ι → ℝ} {A : Finset ι} {τ : RankedTree ι}
    {x : Fin (Fintype.card ι - 1) → ℝ} (hv : x ∈ validHeights (saTimes d A) τ) :
    saAges ((A, treeOfHeights (saTimes d A) τ x) : SATree ι) = d := by
  obtain ⟨u, -, hu, huG, -⟩ := rankedOfGen_eq_some_iff.1 hv.1
  have hG : (treeOfHeights (saTimes d A) τ x).toGen = genOf (saTimes d A) τ x :=
    toGen_treeOfGen ⟨u, hu, huG⟩
  funext i
  simp only [saAges, hG, genOf, saTimes, ↓reduceIte]
  by_cases hi : i ∈ A
  · simp [hi]
  · simp [hi]

/-- **The sampling ages are a function of the tree, almost surely**: under `fbdTaxaLaw` the
sampling ages are those recorded in the sampled-ancestor tree. -/
theorem fbdTaxaLaw_ages {lam mu psi rho r : ℝ} (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) : fbdTaxaLaw (ι := ι) hp {p | saAges p.2 ≠ p.1} = 0 := by
  classical
  have hB : MeasurableSet {p : (ι → ℝ) × SATree ι | saAges p.2 ≠ p.1} :=
    (measurableSet_eq_fun (measurable_saAges.comp measurable_snd) measurable_fst).compl
  have h0 : ∀ (A : Finset ι) (τ : RankedTree ι) (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)),
      taxaIntegrand lam mu psi rho r
        (extantSet.indicator ({p : (ι → ℝ) × SATree ι | saAges p.2 ≠ p.1}.indicator 1)) A τ z
        = 0 := by
    intro A τ z
    unfold taxaIntegrand
    by_cases hv : z.2 ∈ validHeights (saTimes z.1 A) τ
    · have hn : (z.1, ((A, treeOfHeights (saTimes z.1 A) τ z.2) : SATree ι)) ∉
          {p : (ι → ℝ) × SATree ι | saAges p.2 ≠ p.1} := by
        simp [saAges_treeOfHeights hv]
      have hF : extantSet.indicator ({p : (ι → ℝ) × SATree ι | saAges p.2 ≠ p.1}.indicator
          (1 : (ι → ℝ) × SATree ι → ℝ≥0∞)) (z.1, ((A, treeOfHeights (saTimes z.1 A) τ z.2) : SATree ι)) = 0 := by
        by_cases he : (z.1, ((A, treeOfHeights (saTimes z.1 A) τ z.2) : SATree ι)) ∈ extantSet
        · rw [indicator_of_mem he, indicator_of_notMem hn]
        · rw [indicator_of_notMem he]
      rw [hF]; simp
    · rw [indicator_of_notMem hv]; simp
  rw [← lintegral_indicator_one hB, lintegral_fbdTaxaLaw_tail hp hl hpsi (measurable_one.indicator hB)]
  simp only [h0, lintegral_zero, ite_self, Finset.sum_const_zero, mul_zero]

/-- **The law is carried by its marginal on sampled-ancestor trees**: it is the image of
`fbdTaxaTreeLaw` under the map that reads the sampling ages off the tree. -/
theorem fbdTaxaLaw_eq_map_saAges {lam mu psi rho r : ℝ} (hp : BdsrParams lam mu psi rho r)
    (hl : 0 < lam) (hpsi : 0 < psi) :
    fbdTaxaLaw (ι := ι) hp = (fbdTaxaTreeLaw (ι := ι) hp).map fun t => (saAges t, t) := by
  have hm : Measurable fun t : SATree ι => (saAges t, t) := measurable_saAges.prodMk measurable_id
  rw [fbdTaxaTreeLaw, Measure.map_map hm measurable_snd]
  have hae : (fun p : (ι → ℝ) × SATree ι => (saAges p.2, p.2)) =ᵐ[fbdTaxaLaw (ι := ι) hp] id := by
    rw [Filter.EventuallyEq, Filter.eventually_iff, mem_ae_iff]
    refine measure_mono_null (fun p hp' => ?_) (fbdTaxaLaw_ages hp hl hpsi)
    intro h
    exact hp' (Prod.ext h rfl)
  exact ((Measure.map_congr hae).trans Measure.map_id).symm

section Kernel

variable {Φ : Type*} [MeasurableSpace Φ] {lamF muF psiF rhoF remF : Φ → ℝ}
  (hpF : ∀ φ, BdsrParams (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ))

/-- **The law is measurable in the parameters** `φ ↦ (λ, μ, ψ, ρ, r)`, where `λ, ψ, ρ > 0`. -/
theorem measurable_fbdTaxaLaw (hl : Measurable lamF) (hm : Measurable muF)
    (hps : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF)
    (hl0 : ∀ φ, 0 < lamF φ) (hpsi0 : ∀ φ, 0 < psiF φ) (hrho0 : ∀ φ, 0 < rhoF φ)
    {S : Set ((ι → ℝ) × SATree ι)} (hS : MeasurableSet S) :
    Measurable fun φ => fbdTaxaLaw (ι := ι) (hpF φ) S := by
  simp only [fun φ => fbdTaxaLaw_apply_eq_tail (hpF φ) (hl0 φ) (hpsi0 φ) (hrho0 φ) hS]
  exact (measurable_fbdTaxaTail_comp hl hm hps hr hrem measurable_one).inv.mul
    (measurable_fbdTaxaTail_comp hl hm hps hr hrem (measurable_one.indicator hS))

/-- **The law on sampled-ancestor trees is measurable in the parameters.** -/
theorem measurable_fbdTaxaTreeLaw (hl : Measurable lamF) (hm : Measurable muF)
    (hps : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF)
    (hl0 : ∀ φ, 0 < lamF φ) (hpsi0 : ∀ φ, 0 < psiF φ) (hrho0 : ∀ φ, 0 < rhoF φ)
    {S : Set (SATree ι)} (hS : MeasurableSet S) :
    Measurable fun φ => fbdTaxaTreeLaw (ι := ι) (hpF φ) S := by
  simp only [fbdTaxaTreeLaw, Measure.map_apply measurable_snd hS]
  exact measurable_fbdTaxaLaw hpF hl hm hps hr hrem hl0 hpsi0 hrho0 (measurable_snd hS)

/-- **The law, the sampling ages and the tree, as a kernel in its parameters**
`φ ↦ (λ, μ, ψ, ρ, r)`. -/
noncomputable def fbdTaxaKernel (hl : Measurable lamF) (hm : Measurable muF)
    (hps : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF)
    (hl0 : ∀ φ, 0 < lamF φ) (hpsi0 : ∀ φ, 0 < psiF φ) (hrho0 : ∀ φ, 0 < rhoF φ) :
    Kernel Φ ((ι → ℝ) × SATree ι) where
  toFun φ := fbdTaxaLaw (hpF φ)
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hS =>
    measurable_fbdTaxaLaw hpF hl hm hps hr hrem hl0 hpsi0 hrho0 hS

/-- **The law on sampled-ancestor trees, as a kernel in its parameters** `φ ↦ (λ, μ, ψ, ρ, r)`. -/
noncomputable def fbdTaxaTreeKernel (hl : Measurable lamF) (hm : Measurable muF)
    (hps : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF)
    (hl0 : ∀ φ, 0 < lamF φ) (hpsi0 : ∀ φ, 0 < psiF φ) (hrho0 : ∀ φ, 0 < rhoF φ) :
    Kernel Φ (SATree ι) where
  toFun φ := fbdTaxaTreeLaw (hpF φ)
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hS =>
    measurable_fbdTaxaTreeLaw hpF hl hm hps hr hrem hl0 hpsi0 hrho0 hS

theorem fbdTaxaKernel_apply (hl : Measurable lamF) (hm : Measurable muF)
    (hps : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF)
    (hl0 : ∀ φ, 0 < lamF φ) (hpsi0 : ∀ φ, 0 < psiF φ) (hrho0 : ∀ φ, 0 < rhoF φ) (φ : Φ) :
    fbdTaxaKernel (ι := ι) hpF hl hm hps hr hrem hl0 hpsi0 hrho0 φ = fbdTaxaLaw (hpF φ) := rfl

theorem fbdTaxaTreeKernel_apply (hl : Measurable lamF) (hm : Measurable muF)
    (hps : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF)
    (hl0 : ∀ φ, 0 < lamF φ) (hpsi0 : ∀ φ, 0 < psiF φ) (hrho0 : ∀ φ, 0 < rhoF φ) (φ : Φ) :
    fbdTaxaTreeKernel (ι := ι) hpF hl hm hps hr hrem hl0 hpsi0 hrho0 φ
      = fbdTaxaTreeLaw (hpF φ) := rfl

instance (hl : Measurable lamF) (hm : Measurable muF)
    (hps : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF)
    (hl0 : ∀ φ, 0 < lamF φ) (hpsi0 : ∀ φ, 0 < psiF φ) (hrho0 : ∀ φ, 0 < rhoF φ) :
    IsMarkovKernel (fbdTaxaTreeKernel (ι := ι) hpF hl hm hps hr hrem hl0 hpsi0 hrho0) :=
  ⟨fun φ => isProbabilityMeasure_fbdTaxaTreeLaw (hpF φ) (hl0 φ) (hpsi0 φ) (hrho0 φ)⟩

instance (hl : Measurable lamF) (hm : Measurable muF)
    (hps : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF)
    (hl0 : ∀ φ, 0 < lamF φ) (hpsi0 : ∀ φ, 0 < psiF φ) (hrho0 : ∀ φ, 0 < rhoF φ) :
    IsMarkovKernel (fbdTaxaKernel (ι := ι) hpF hl hm hps hr hrem hl0 hpsi0 hrho0) :=
  ⟨fun φ => isProbabilityMeasure_fbdTaxaLaw (hpF φ) (hl0 φ) (hpsi0 φ) (hrho0 φ)⟩

end Kernel

end PhyloLean
