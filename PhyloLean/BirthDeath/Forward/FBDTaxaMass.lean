import PhyloLean.BirthDeath.Forward.ExtantSA
import PhyloLean.BirthDeath.Forward.LabelledSA

/-!
# The labelled trees of the fossilized birth-death process, the origin integrated out

One lineage starts at an origin `T` with the improper uniform prior on `(0, ∞)`, and runs the
process with removal probability `r` (`ProcessSA`). Here is the measure of the outcomes with
`n = card ι` samples, at least one of them at the present, the samples labelled uniformly at random:
a measure on `(ι → ℝ) × SATree ι`, the sampling ages and the labelled sampled-ancestor tree. It is
not normalised. Restricted to the trees with given extant taxa, or with a given number of extant
samples, and divided by its mass, it is the law conditioned on them (`FBDGivenTaxa`, `FBDExtLaw`).

**The construction.** The measure `Leb|(0, ∞) ⊗ bdsrLaw` on the origin and the planar outcome is
restricted to the event `Planar.extCount n` (`fbdTaxaJoint`); labelling it at random as in
`bdsrLabelled` gives `fbdTaxaMass`.

**The density.** In labelled coordinates the planar event `extCount n` is "some sampling age is
`0`" (`saLabelledOf_mem_extantSet`). So by the labelled density of the forward process
(`lintegral_bdsrLabelled`, which derives `saDens` from the process for every `r`), at each origin
`T` the measure is `2 ^ (n - 1) / n!` times `saMeasure` with origin `T` on the trees with an extant
sample, and integrating over `T`:

  `∫ F d fbdTaxaMass = 2 ^ (n - 1) / n! · ∫_{T > 0} ∫_{d ∈ [0, T]^ι, some dᵢ = 0}
      ∫ F (d, t) d saMeasure(T, d)(t) dd dT`

(`lintegral_fbdTaxaMass_origin`). The origin enters `saMeasure(T, d)` only through the factor `g(T)`
and the bound that every age is below `T`; integrated out it is `bdsGTail` of the root age
(`SAOrigin`, `FBDTaxaDensity`).

| Object | Meaning |
|---|---|
| `Planar.extCount n` | `n` samples, at least one at the present |
| `extantSet` | the sampling ages with one at `0`: a sample at the present |
| `fbdTaxaJoint hp n` | `Leb|(0, ∞) ⊗ bdsrLaw` restricted to `n` samples with one at the present |
| `fbdTaxaMass hp` | **its labelling at random, on `(ι → ℝ) × SATree ι`** |

| Theorem | Statement |
|---|---|
| `saLabelledOf_mem_extantSet` | an outcome with `n` samples has an extant sample exactly when a labelled sampling age is `0` |
| `lintegral_fbdTaxaJoint` | integrals against `fbdTaxaJoint` are integrals over the origin |
| `setLIntegral_extCount_saLabelledOf` | integrals over the event `extCount` in labelled coordinates |
| `lintegral_fbdTaxaMass` | integrals against `fbdTaxaMass` are integrals over the origin of the labelled law of the process |
| `lintegral_fbdTaxaMass_origin` | **its density, from the forward process**, as an integral over the origin |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {lam mu psi rho r : ℝ}

/-- `n` samples, at least one of them at the present. -/
def Planar.extCount (n : ℕ) : Set Planar := {a | a.count = n} ∩ Planar.noExtantᶜ

theorem Planar.measurableSet_extCount (n : ℕ) : MeasurableSet (Planar.extCount n) :=
  (measurable_fst (measurableSet_singleton n)).inter Planar.measurableSet_noExtant.compl

/-- The sampling ages with one at `0`: a sample at the present. -/
def extantSet : Set ((ι → ℝ) × SATree ι) := {p | ∃ i, p.1 i = 0}

theorem measurableSet_extantSet : MeasurableSet (extantSet (ι := ι)) := by
  have e : extantSet (ι := ι) = ⋃ i, {p | p.1 i = 0} := by ext p; simp [extantSet]
  rw [e]
  exact MeasurableSet.iUnion fun i =>
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const

/-- **An outcome with `n` samples has a sample at the present exactly when one of its labelled
sampling ages is `0`.** -/
theorem saLabelledOf_mem_extantSet {m : ℕ} (e : Fin (m + 1) ≃ ι) {a : Planar}
    (ha : a.count = m + 1) : saLabelledOf e a ∈ extantSet ↔ a ∉ Planar.noExtant := by
  simp only [extantSet, saLabelledOf, tipsOf, Planar.rt, mem_ofPred_eq, Planar.noExtant, not_forall,
    not_not, exists_prop, Planar.count, ha]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e.symm i, (e.symm i).2, hi⟩
  · rintro ⟨k, hk, h0⟩
    exact ⟨e ⟨k, hk⟩, by simpa using h0⟩

variable (hp : BdsrParams lam mu psi rho r)

/-- `Leb|(0, ∞) ⊗ bdsrLaw` on the origin and the planar outcome, restricted to `n` samples with one
at the present. -/
noncomputable def fbdTaxaJoint (n : ℕ) : Measure (ℝ × Planar) :=
  ((volume.restrict (Ioi (0 : ℝ))) ⊗ₘ bdsrLaw hp).restrict (univ ×ˢ Planar.extCount n)

theorem measurableSet_univ_extCount (n : ℕ) :
    MeasurableSet (univ ×ˢ Planar.extCount n : Set (ℝ × Planar)) :=
  MeasurableSet.univ.prod (Planar.measurableSet_extCount n)

/-- Integrals against `fbdTaxaJoint` are integrals over the origin. -/
theorem lintegral_fbdTaxaJoint (n : ℕ) {F : ℝ × Planar → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂fbdTaxaJoint hp n
      = ∫⁻ T in Ioi 0, ∫⁻ a in Planar.extCount n, F (T, a) ∂bdsrLaw hp T := by
  rw [fbdTaxaJoint, ← lintegral_indicator (measurableSet_univ_extCount n),
    Measure.lintegral_compProd ((hF.indicator (measurableSet_univ_extCount n)))]
  refine lintegral_congr fun T => ?_
  rw [← lintegral_indicator (Planar.measurableSet_extCount n)]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ Planar.extCount n <;> simp [indicator, ha]

/-- The labelling at random of `fbdTaxaJoint`: the unnormalised law on the sampling ages and the
labelled sampled-ancestor tree. -/
noncomputable def fbdTaxaMass : Measure ((ι → ℝ) × SATree ι) :=
  ((Fintype.card ι).factorial : ℝ≥0∞)⁻¹ •
    ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
      (fbdTaxaJoint hp (Fintype.card ι - 1 + 1)).map fun x => saLabelledOf e x.2

theorem measurable_saLabelledOf_snd {m : ℕ} (e : Fin (m + 1) ≃ ι) :
    Measurable fun x : ℝ × Planar => saLabelledOf e x.2 :=
  (measurable_saLabelledOf e).comp measurable_snd

theorem card_sub_one_add_one : Fintype.card ι - 1 + 1 = Fintype.card ι :=
  Nat.sub_add_cancel Fintype.card_pos

/-- Integrals over the outcomes with `n` samples and an extant sample, in labelled coordinates. -/
theorem setLIntegral_extCount_saLabelledOf {m : ℕ} (e : Fin (m + 1) ≃ ι) (μ : Measure Planar)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a in Planar.extCount (m + 1), F (saLabelledOf e a) ∂μ
      = ∫⁻ a in {a : Planar | a.count = m + 1}, extantSet.indicator F (saLabelledOf e a) ∂μ := by
  have hC : MeasurableSet {a : Planar | a.count = m + 1} :=
    measurable_fst (measurableSet_singleton _)
  have hFe := hF.comp (measurable_saLabelledOf e)
  rw [Planar.extCount, inter_comm, ← Measure.restrict_restrict Planar.measurableSet_noExtant.compl,
    ← lintegral_indicator Planar.measurableSet_noExtant.compl]
  refine setLIntegral_congr_fun hC fun a ha => ?_
  by_cases hx : a ∈ Planar.noExtant
  · have : saLabelledOf e a ∉ extantSet := fun h => (saLabelledOf_mem_extantSet e ha).1 h hx
    simp [indicator, hx, this]
  · have : saLabelledOf e a ∈ extantSet := (saLabelledOf_mem_extantSet e ha).2 hx
    simp [indicator, hx, this]

/-- **Integrals against `fbdTaxaMass` are integrals over the origin of the labelled law of the
forward process on the outcomes with an extant sample.** -/
theorem lintegral_fbdTaxaMass {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdTaxaMass hp
      = ∫⁻ T in Ioi 0, ∫⁻ p, extantSet.indicator F p ∂bdsrLabelled hp T := by
  have hFi := hF.indicator (measurableSet_extantSet (ι := ι))
  have hC : MeasurableSet {a : Planar | a.count = Fintype.card ι - 1 + 1} :=
    measurable_fst (measurableSet_singleton _)
  have hm : ∀ e : Fin (Fintype.card ι - 1 + 1) ≃ ι, Measurable fun T =>
      ∫⁻ a in {a : Planar | a.count = Fintype.card ι - 1 + 1},
        extantSet.indicator F (saLabelledOf e a) ∂bdsrLaw hp T := fun e => by
    simp_rw [← lintegral_indicator hC]
    exact Measurable.lintegral_kernel ((hFi.comp (measurable_saLabelledOf e)).indicator hC)
  rw [fbdTaxaMass, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_map hF (measurable_saLabelledOf_snd _)]
  simp only [bdsrLabelled, lintegral_smul_measure, lintegral_finsetSum_measure,
    lintegral_map hFi (measurable_saLabelledOf _), smul_eq_mul]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun e _ => hm e),
    lintegral_finsetSum _ fun e _ => hm e]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [lintegral_fbdTaxaJoint hp _ (F := fun x => F (saLabelledOf e x.2))
    (hF.comp (measurable_saLabelledOf_snd e))]
  exact lintegral_congr fun T => setLIntegral_extCount_saLabelledOf e (bdsrLaw hp T) hF

/-- **The density of `fbdTaxaMass`, from the forward process**, as an integral over the origin:
`∫ F d fbdTaxaMass = 2 ^ (n - 1) / n! · ∫_{T > 0} ∫_{d ∈ [0, T]^ι} ∫ 1{some dᵢ = 0} F (d, t)
d saMeasure(T, d)(t) dd dT`, for `λ, ψ > 0`. -/
theorem lintegral_fbdTaxaMass_origin (hl : 0 < lam) (hpsi : 0 < psi)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdTaxaMass hp
      = orientConst ι * ∫⁻ T in Ioi 0, ∫⁻ d in univ.pi fun _ => Icc 0 T,
          ∫⁻ t, extantSet.indicator F (d, t) ∂saMeasure lam mu psi rho r T d
          ∂Measure.pi fun _ : ι => bdsTipRef := by
  have hFi := hF.indicator (measurableSet_extantSet (ι := ι))
  have hO : orientConst ι ≠ ⊤ := ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (by simp [Nat.factorial_ne_zero])
  rw [lintegral_fbdTaxaMass hp hF, ← lintegral_const_mul' (orientConst ι) _ hO]
  refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
  exact lintegral_bdsrLabelled hp hl hpsi (mem_Ioi.1 hT).le hFi

end PhyloLean
