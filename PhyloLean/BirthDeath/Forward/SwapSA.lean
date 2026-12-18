import PhyloLean.BirthDeath.Forward.Labelled
import PhyloLean.BirthDeath.SampledAncestors
import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Swapping the sampling times of the ancestors for the heights of their parents

In the reference measure of sampled-ancestor trees the height of the parent of an ancestor `a` is
pinned at the sampling time `s a` (`saHeightMeasure`). Integrating the sampling times of the
ancestors against Lebesgue measure and their parents' heights against the point masses is the same
as integrating the parents' heights against Lebesgue measure and reading the ancestors' sampling
times off them (`lintegral_saHeightMeasure_swap`).

One ancestor `a` with parent of rank `j` at a time (the parents are distinct): peel the coordinate
`a` of the times and the coordinate `j` of the heights (`lintegral_pi_peel`); for an integrand
`φ (t, u)` that vanishes for `u ≤ 0`,
`∫ t ∂bdsTipRef, ∫ u ∂δ_t, φ (t, u) = φ (0, 0) + ∫_{t > 0} φ (t, t) = ∫ u, φ (u, u)`.

| Object | Meaning |
|---|---|
| `saSubst τ A d x` | the sampling times `d`, with that of each ancestor replaced by the height of its parent |
| `saTipRef A a` | the reference measure of a sampling time: a dummy point mass for an ancestor, `bdsTipRef` otherwise |
| `saPinned τ C j` | the interior vertex of rank `j` is the parent of an ancestor in `C` |
| `saParTime τ A d j` | the sampling time of the ancestor in `A` whose parent has rank `j` |
| `saHeightRef τ C j` | a dummy point mass on a pinned height, Lebesgue measure on a free one |
| `saFill τ A C d x` | the heights `x`, with the pinned ones replaced by the sampling times of the ancestors |

| Theorem | Statement |
|---|---|
| `lintegral_pi_peel`, `lintegral_pi_peel₂` | peel one coordinate off an integral against a finite product measure, or one off each of two |
| `measurable_saSubst` | `saSubst` is jointly measurable |
| `lintegral_saHeightMeasure_eq` | the pinned heights as the image of dummy point masses |
| `lintegral_bdsTipRef_diag` | `bdsTipRef` and Lebesgue measure agree on a function that vanishes on `(-∞, 0]` |
| `lintegral_saHeightMeasure_swap` | **sampling times of the ancestors against Lebesgue measure and their parents' heights pinned, or the parents' heights against Lebesgue measure and the ancestors' times read off them** |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### Peeling a coordinate off a product measure -/

section Peel

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

instance sigmaFinite_update_dirac (μ : κ → Measure ℝ) [∀ k, SigmaFinite (μ k)] (i : κ) (c : ℝ)
    (k : κ) : SigmaFinite (Function.update μ i (Measure.dirac c) k) := by
  by_cases h : k = i
  · subst h; rw [Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; infer_instance

/-- **Peeling a coordinate**: an integral against a finite product measure is the integral over
the coordinate `i`, inside the integral against the product with a dummy point mass at `i`. -/
theorem lintegral_pi_peel (μ : κ → Measure ℝ) [∀ k, SigmaFinite (μ k)] (i : κ) (c : ℝ)
    {f : (κ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.pi μ
      = ∫⁻ x, ∫⁻ t, f (Function.update x i t) ∂μ i
          ∂Measure.pi (Function.update μ i (Measure.dirac c)) := by
  set μ' := Function.update μ i (Measure.dirac c) with hμ'
  set g : (κ → ℝ) → ℝ≥0∞ := fun x => ∫⁻ t, f (Function.update x i t) ∂μ i with hg
  have hgm : Measurable g := Measurable.lintegral_prod_right' (hf.comp measurable_update')
  let x0 : κ → ℝ := fun _ => 0
  have hfam : (fun k : (Finset.univ.erase i : Finset κ) => μ' k)
      = fun k : (Finset.univ.erase i : Finset κ) => μ k := by
    funext k
    exact Function.update_of_ne (Finset.ne_of_mem_erase k.2) _ _
  have hmarg : ∀ y, (∫⋯∫⁻_Finset.univ.erase i, g ∂μ') y = (∫⋯∫⁻_Finset.univ.erase i, g ∂μ) y := by
    intro y
    unfold lmarginal
    rw [hfam]
  rw [lintegral_eq_lmarginal_univ (Function.update x0 i c),
    lmarginal_erase' f hf (Finset.mem_univ i), lintegral_eq_lmarginal_univ x0,
    lmarginal_erase g hgm (Finset.mem_univ i) x0]
  have hi : μ' i = Measure.dirac c := Function.update_self _ _ _
  rw [hi, lintegral_dirac, hmarg]

/-- **Peeling a coordinate off each of two product measures.** -/
theorem lintegral_pi_peel₂ (μ : κ → Measure ℝ) [∀ k, SigmaFinite (μ k)]
    (ν : κ' → Measure ℝ) [∀ k, SigmaFinite (ν k)] (i : κ) (j : κ') (c c' : ℝ)
    {F : (κ → ℝ) × (κ' → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ d, ∫⁻ x, F (d, x) ∂Measure.pi ν ∂Measure.pi μ
      = ∫⁻ d, ∫⁻ x, ∫⁻ t, ∫⁻ u, F (Function.update d i t, Function.update x j u) ∂ν j ∂μ i
          ∂Measure.pi (Function.update ν j (Measure.dirac c'))
          ∂Measure.pi (Function.update μ i (Measure.dirac c)) := by
  -- the integrand in the four variables
  have hK : Measurable fun z : (((κ → ℝ) × ℝ) × (κ' → ℝ)) × ℝ =>
      F (Function.update z.1.1.1 i z.1.1.2, Function.update z.1.2 j z.2) :=
    hF.comp (((measurable_update' (a := i)).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_update' (a := j)).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hK1 : Measurable fun z : ((κ → ℝ) × ℝ) × (κ' → ℝ) =>
      ∫⁻ u, F (Function.update z.1.1 i z.1.2, Function.update z.2 j u) ∂ν j :=
    hK.lintegral_prod_right'
  have hK2 : Measurable fun z : (κ → ℝ) × ℝ =>
      ∫⁻ x, ∫⁻ u, F (Function.update z.1 i z.2, Function.update x j u) ∂ν j
        ∂Measure.pi (Function.update ν j (Measure.dirac c')) :=
    hK1.lintegral_prod_right'
  have hin : ∀ d, ∫⁻ x, F (d, x) ∂Measure.pi ν
      = ∫⁻ x, ∫⁻ u, F (d, Function.update x j u) ∂ν j
          ∂Measure.pi (Function.update ν j (Measure.dirac c')) := fun d =>
    lintegral_pi_peel ν j c' (hF.comp measurable_prodMk_left)
  have hG : Measurable fun d : κ → ℝ => ∫⁻ x, ∫⁻ u, F (d, Function.update x j u) ∂ν j
      ∂Measure.pi (Function.update ν j (Measure.dirac c')) := by
    have h1 : Measurable fun z : (κ → ℝ) × (κ' → ℝ) =>
        ∫⁻ u, F (z.1, Function.update z.2 j u) ∂ν j :=
      Measurable.lintegral_prod_right' (f := fun z : ((κ → ℝ) × (κ' → ℝ)) × ℝ =>
        F (z.1.1, Function.update z.1.2 j z.2))
        (hF.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_update' (a := j)).comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
    exact h1.lintegral_prod_right'
  simp_rw [hin]
  rw [lintegral_pi_peel μ i c hG]
  refine lintegral_congr fun d => ?_
  refine lintegral_lintegral_swap (f := fun t x =>
    ∫⁻ u, F (Function.update d i t, Function.update x j u) ∂ν j) ?_
  exact (hK1.comp ((measurable_prodMk_left (x := d)).prodMap measurable_id)).aemeasurable

end Peel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The substitution and the reference measures -/

/-- The sampling times `d`, with the sampling time of each ancestor `a ∈ A` replaced by the height
of its parent. -/
noncomputable def saSubst (τ : RankedTree ι) (A : Finset ι) (d : ι → ℝ)
    (x : Fin (Fintype.card ι - 1) → ℝ) : ι → ℝ :=
  fun a => if h : a ∈ A ∧ parentRank τ a < Fintype.card ι - 1 then x ⟨parentRank τ a, h.2⟩
    else d a

/-- The reference measure of a sampling time: a dummy point mass for an ancestor, `bdsTipRef`
otherwise. -/
noncomputable def saTipRef (A : Finset ι) (a : ι) : Measure ℝ :=
  if a ∈ A then Measure.dirac 0 else bdsTipRef

instance sigmaFinite_saTipRef (A : Finset ι) (a : ι) : SigmaFinite (saTipRef A a) := by
  unfold saTipRef; split <;> infer_instance

theorem measurable_saSubst (τ : RankedTree ι) (A : Finset ι) :
    Measurable fun z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => saSubst τ A z.1 z.2 := by
  rw [measurable_pi_iff]
  intro a
  unfold saSubst
  split
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact (measurable_pi_apply _).comp measurable_fst

/-- The interior vertex of rank `j` is the parent of an ancestor in `C`. -/
def saPinned (τ : RankedTree ι) (C : Finset ι) (j : Fin (Fintype.card ι - 1)) : Prop :=
  ∃ a ∈ C, parentRank τ a = j

open Classical in
/-- The sampling time of the ancestor in `A` whose parent has rank `j` (`0` if there is none). -/
noncomputable def saParTime (τ : RankedTree ι) (A : Finset ι) (d : ι → ℝ)
    (j : Fin (Fintype.card ι - 1)) : ℝ :=
  if h : ∃ a ∈ A, parentRank τ a = j then d h.choose else 0

open Classical in
/-- The reference measure of the height of rank `j`: a dummy point mass when it is the parent of
an ancestor in `C`, Lebesgue measure otherwise. -/
noncomputable def saHeightRef (τ : RankedTree ι) (C : Finset ι) (j : Fin (Fintype.card ι - 1)) :
    Measure ℝ :=
  if saPinned τ C j then Measure.dirac 0 else volume

instance sigmaFinite_saHeightRef (τ : RankedTree ι) (C : Finset ι)
    (j : Fin (Fintype.card ι - 1)) : SigmaFinite (saHeightRef τ C j) := by
  unfold saHeightRef; split <;> infer_instance

open Classical in
/-- The heights `x`, with the height of the parent of each ancestor in `C` replaced by the
sampling time of that ancestor. -/
noncomputable def saFill (τ : RankedTree ι) (A C : Finset ι) (d : ι → ℝ)
    (x : Fin (Fintype.card ι - 1) → ℝ) : Fin (Fintype.card ι - 1) → ℝ :=
  fun j => if saPinned τ C j then saParTime τ A d j else x j

theorem saParTime_eq (τ : RankedTree ι) {A : Finset ι} (hinj : Set.InjOn (parentRank τ) A)
    (d : ι → ℝ) {a : ι} (ha : a ∈ A) {j : Fin (Fintype.card ι - 1)} (hj : parentRank τ a = j) :
    saParTime τ A d j = d a := by
  have h : ∃ a ∈ A, parentRank τ a = j := ⟨a, ha, hj⟩
  simp only [saParTime, h, ↓reduceDIte]
  congr 1
  exact hinj (Finset.mem_coe.2 h.choose_spec.1) (Finset.mem_coe.2 ha) (h.choose_spec.2.trans hj.symm)

theorem measurable_saFill (τ : RankedTree ι) (A C : Finset ι) :
    Measurable fun z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) => saFill τ A C z.1 z.2 := by
  rw [measurable_pi_iff]
  intro j
  unfold saFill
  split
  · unfold saParTime
    split
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact measurable_const
  · exact (measurable_pi_apply _).comp measurable_snd

/-- **The pinned heights as the image of dummy point masses.** -/
theorem lintegral_saHeightMeasure_eq (τ : RankedTree ι) (A : Finset ι) (d : ι → ℝ)
    {F : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂saHeightMeasure d A τ
      = ∫⁻ x, F (saFill τ A A d x) ∂Measure.pi (saHeightRef τ A) := by
  classical
  set φ : Fin (Fintype.card ι - 1) → ℝ → ℝ := fun j =>
    if saPinned τ A j then fun _ => saParTime τ A d j else id with hφ
  have hφm : ∀ j, Measurable (φ j) := by
    intro j
    simp only [hφ]
    split
    · exact measurable_const
    · exact measurable_id
  have hc : ∀ j, saCoord d A τ j = (saHeightRef τ A j).map (φ j) := by
    intro j
    by_cases h : ∃ a ∈ A, parentRank τ a = j
    · have h' : saPinned τ A j := h
      simp [saCoord, saHeightRef, saParTime, hφ, h, h']
    · have h' : ¬ saPinned τ A j := h
      simp [saCoord, saHeightRef, hφ, h, h']
  have hfill : (fun (x : Fin (Fintype.card ι - 1) → ℝ) j => φ j (x j)) = saFill τ A A d := by
    funext x j
    simp only [hφ, saFill]
    split <;> rfl
  have hsf : ∀ j, SigmaFinite ((saHeightRef τ A j).map (φ j)) := by
    intro j; rw [← hc]; infer_instance
  have hpi : saHeightMeasure d A τ = (Measure.pi (saHeightRef τ A)).map (saFill τ A A d) := by
    rw [← hfill, Measure.pi_map_pi fun j => (hφm j).aemeasurable]
    unfold saHeightMeasure
    congr 1
    funext j
    exact hc j
  rw [hpi, lintegral_map hF]
  rw [← hfill]
  exact measurable_pi_iff.2 fun j => (hφm j).comp (measurable_pi_apply j)

/-- `bdsTipRef` and Lebesgue measure agree on a function that vanishes on `(-∞, 0]`. -/
theorem lintegral_bdsTipRef_diag {g : ℝ → ℝ≥0∞} (hg : ∀ u, u ≤ 0 → g u = 0) :
    ∫⁻ t, g t ∂bdsTipRef = ∫⁻ u, g u := by
  have hind : (Ioi (0 : ℝ)).indicator g = g := by
    funext u
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · exact indicator_of_mem hu _
    · rw [indicator_of_notMem hu, hg u (not_lt.1 hu)]
  rw [bdsTipRef, lintegral_add_measure, lintegral_dirac, hg 0 le_rfl, zero_add,
    ← lintegral_indicator measurableSet_Ioi, hind]

/-! ### The swap -/

/-- The swap with the ancestors in `B ⊆ A` already swapped. -/
theorem lintegral_saHeightMeasure_swap_aux (τ : RankedTree ι) (A : Finset ι)
    (hfit : FitsAncestors τ A)
    {Ψ : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ)
    (hpos : ∀ d x, (∃ j, x j ≤ 0) → Ψ (d, x) = 0) (B : Finset ι) (hB : B ⊆ A) :
    ∫⁻ d, ∫⁻ x, Ψ (d, saFill τ A A d x) ∂Measure.pi (saHeightRef τ A)
        ∂Measure.pi (fun _ : ι => bdsTipRef)
      = ∫⁻ d, ∫⁻ x, Ψ (saSubst τ B d x, saFill τ A (A \ B) d x)
          ∂Measure.pi (saHeightRef τ (A \ B)) ∂Measure.pi (saTipRef B) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have h1 : saTipRef (∅ : Finset ι) = fun _ => bdsTipRef := by
      funext a; simp [saTipRef]
    have h2 : ∀ d x, saSubst τ ∅ d x = d := by
      intro d x; funext a; simp [saSubst]
    simp only [h1, h2, Finset.sdiff_empty]
  | insert a B haB ih =>
    have haA : a ∈ A := hB (Finset.mem_insert_self a B)
    have hBA : B ⊆ A := fun b hb => hB (Finset.mem_insert_of_mem hb)
    rw [ih hBA]
    have hlt : parentRank τ a < Fintype.card ι - 1 := hfit.1 a haA
    set j : Fin (Fintype.card ι - 1) := ⟨parentRank τ a, hlt⟩ with hj
    have hinj := hfit.2
    -- facts about the pinned heights
    have hne : ∀ b ∈ A, b ≠ a → parentRank τ b ≠ parentRank τ a := fun b hb hba h =>
      hba (hinj (Finset.mem_coe.2 hb) (Finset.mem_coe.2 haA) h)
    have hpj : saPinned τ (A \ B) j := ⟨a, Finset.mem_sdiff.2 ⟨haA, haB⟩, rfl⟩
    have hnpj : ¬ saPinned τ (A \ insert a B) j := by
      rintro ⟨b, hb, hbj⟩
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hb
      exact hne b hb.1 hb.2.1 hbj
    have hpin : ∀ j', j' ≠ j → (saPinned τ (A \ B) j' ↔ saPinned τ (A \ insert a B) j') := by
      intro j' hj'
      constructor
      · rintro ⟨b, hb, hbj⟩
        refine ⟨b, ?_, hbj⟩
        rw [Finset.mem_sdiff] at hb
        rw [Finset.mem_sdiff, Finset.mem_insert, not_or]
        refine ⟨hb.1, ?_, hb.2⟩
        rintro rfl
        exact hj' (Fin.ext hbj.symm)
      · rintro ⟨b, hb, hbj⟩
        refine ⟨b, ?_, hbj⟩
        rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hb
        exact Finset.mem_sdiff.2 ⟨hb.1, hb.2.2⟩
    have hpar : ∀ (d : ι → ℝ) (t : ℝ) j', j' ≠ j → saPinned τ (A \ insert a B) j' →
        saParTime τ A (Function.update d a t) j' = saParTime τ A d j' := by
      rintro d t j' hj' ⟨b, hb, hbj⟩
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hb
      rw [saParTime_eq τ hinj _ hb.1 hbj, saParTime_eq τ hinj _ hb.1 hbj,
        Function.update_of_ne hb.2.1]
    -- the measures
    have e1 : Function.update (saTipRef B) a (Measure.dirac 0) = saTipRef (insert a B) := by
      funext b
      by_cases hb : b = a
      · subst hb; simp [saTipRef]
      · rw [Function.update_of_ne hb]; simp [saTipRef, hb]
    have e2 : Function.update (saHeightRef τ (A \ B)) j (Measure.dirac 0)
        = Function.update (saHeightRef τ (A \ insert a B)) j (Measure.dirac 0) := by
      funext j'
      by_cases hj' : j' = j
      · subst hj'; simp
      · rw [Function.update_of_ne hj', Function.update_of_ne hj']
        simp only [saHeightRef, hpin j' hj']
    have e3 : saTipRef B a = bdsTipRef := by simp [saTipRef, haB]
    have e4 : saHeightRef τ (A \ B) j = Measure.dirac 0 := by simp [saHeightRef, hpj]
    have e5 : saHeightRef τ (A \ insert a B) j = volume := by simp [saHeightRef, hnpj]
    -- the common form of the two integrands
    set H : (ι → ℝ) → (Fin (Fintype.card ι - 1) → ℝ) → ℝ →
        (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) := fun d x t =>
      (Function.update (saSubst τ B d x) a t,
        Function.update (saFill τ A (A \ insert a B) d x) j t) with hH
    have hL : ∀ d x t u, (saSubst τ B (Function.update d a t) (Function.update x j u),
        saFill τ A (A \ B) (Function.update d a t) (Function.update x j u)) = H d x t := by
      intro d x t u
      refine Prod.ext ?_ ?_
      · funext b
        by_cases hb : b = a
        · subst hb
          simp [hH, saSubst, haB]
        · simp only [hH, Function.update_of_ne hb, saSubst]
          split
          · rename_i hbB
            rw [Function.update_of_ne]
            intro h
            exact hne b (hBA hbB.1) hb (congrArg Fin.val h)
          · rfl
      · funext j'
        by_cases hj' : j' = j
        · subst hj'
          simp only [hH, saFill, hpj, ↓reduceIte, Function.update_self]
          rw [saParTime_eq τ hinj _ haA rfl, Function.update_self]
        · simp only [hH, saFill, Function.update_of_ne hj']
          by_cases hp : saPinned τ (A \ insert a B) j'
          · have hp' := (hpin j' hj').2 hp
            simp only [hp, hp', ↓reduceIte, hpar d t j' hj' hp]
          · have hp' : ¬ saPinned τ (A \ B) j' := fun h => hp ((hpin j' hj').1 h)
            simp only [hp, hp', ↓reduceIte]
    have hR : ∀ d x u, (saSubst τ (insert a B) d (Function.update x j u),
        saFill τ A (A \ insert a B) d (Function.update x j u)) = H d x u := by
      intro d x u
      refine Prod.ext ?_ ?_
      · funext b
        by_cases hb : b = a
        · subst hb
          simp [hH, saSubst, hlt, hj]
        · simp only [hH, Function.update_of_ne hb, saSubst, Finset.mem_insert, hb, false_or]
          split
          · rename_i hbB
            rw [Function.update_of_ne]
            intro h
            exact hne b (hBA hbB.1) hb (congrArg Fin.val h)
          · rfl
      · funext j'
        by_cases hj' : j' = j
        · subst hj'
          simp only [hH, saFill, hnpj, ↓reduceIte, Function.update_self]
        · simp only [hH, saFill, Function.update_of_ne hj']
    have hH0 : ∀ d x u, u ≤ 0 → Ψ (H d x u) = 0 := fun d x u hu =>
      hpos _ _ ⟨j, by simp only [Function.update_self]; exact hu⟩
    -- peel
    have hΦ : Measurable fun z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) =>
        Ψ (saSubst τ B z.1 z.2, saFill τ A (A \ B) z.1 z.2) :=
      hΨ.comp ((measurable_saSubst τ B).prodMk (measurable_saFill τ A (A \ B)))
    have hΦ' : Measurable fun z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) =>
        Ψ (saSubst τ (insert a B) z.1 z.2, saFill τ A (A \ insert a B) z.1 z.2) :=
      hΨ.comp ((measurable_saSubst τ (insert a B)).prodMk
        (measurable_saFill τ A (A \ insert a B)))
    rw [lintegral_pi_peel₂ (saTipRef B) (saHeightRef τ (A \ B)) a j 0 0 hΦ, e1, e2, e3, e4]
    refine lintegral_congr fun d => ?_
    rw [lintegral_pi_peel (saHeightRef τ (A \ insert a B)) j 0
      (f := fun x => Ψ (saSubst τ (insert a B) d x, saFill τ A (A \ insert a B) d x))
      (hΦ'.comp (measurable_prodMk_left (x := d))), e5]
    refine lintegral_congr fun x => ?_
    simp only [hL, hR, lintegral_dirac]
    exact lintegral_bdsTipRef_diag (hH0 d x)

/-- **Sampling times of the ancestors against Lebesgue measure and their parents' heights pinned,
or the parents' heights against Lebesgue measure and the ancestors' times read off them.** -/
theorem lintegral_saHeightMeasure_swap (τ : RankedTree ι) (A : Finset ι)
    (hfit : FitsAncestors τ A)
    {Ψ : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ)
    (hpos : ∀ d x, (∃ j, x j ≤ 0) → Ψ (d, x) = 0) :
    ∫⁻ d, ∫⁻ x, Ψ (d, x) ∂saHeightMeasure d A τ ∂Measure.pi (fun _ : ι => bdsTipRef)
      = ∫⁻ d, ∫⁻ x, Ψ (saSubst τ A d x, x) ∂volume ∂Measure.pi (saTipRef A) := by
  classical
  have h0 : ∀ d, ∫⁻ x, Ψ (d, x) ∂saHeightMeasure d A τ
      = ∫⁻ x, Ψ (d, saFill τ A A d x) ∂Measure.pi (saHeightRef τ A) := fun d =>
    lintegral_saHeightMeasure_eq τ A d (hΨ.comp measurable_prodMk_left)
  simp_rw [h0]
  rw [lintegral_saHeightMeasure_swap_aux τ A hfit hΨ hpos A subset_rfl]
  have h1 : saHeightRef τ (A \ A) = fun _ => volume := by
    funext j; simp [saHeightRef, saPinned]
  have h2 : ∀ d x, saFill τ A (A \ A) d x = x := by
    intro d x; funext j; simp [saFill, saPinned]
  simp only [h1, h2, volume_pi]

end PhyloLean
