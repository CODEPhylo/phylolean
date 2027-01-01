import PhyloLean.MultiSpecies.FloorModel

/-!
# The multispecies coalescent in the order of time

The multispecies coalescent is built branch by branch up the species tree. Seen in the order of
time it makes one coalescence after the other, anywhere in the species tree: from the blocks `𝒜`,
the matrix `T` and the height `a` of the last coalescence, the next one is of the pair `p` at the
height `σ` with the density `mscStep t 𝒜 T a p σ`, and the model starts afresh from the state
after it. The law of the matrix of heights is therefore a sum over histories of a product of step
densities.

The proof is by induction on the species tree, with the model started from any state and any floor
(`MultiSpecies/FloorModel.lean`). At a speciation the left daughter runs first, whole, then the
right one. When the left one has its first merge at `σ`, the right one is split at `σ`: it has no
merge before, or a first merge at `σ' < σ`. The terms of the second kind are those of a right
daughter that merges first, after the left daughter is expanded in turn from `σ'`.

| Object | Meaning |
|---|---|
| `StepLaw t top` | the law of the first merge in the branches of `t`, followed by the model from the new state |
| `nodeModel l r h B` | the two daughters of a speciation, then `B` |
| `wholeModel t k F` | the model of the whole species tree, from any state |
| `histInt D F j` | the sum over the histories of length `j`, for the step density `D` |

| Theorem | Statement |
|---|---|
| `lintegral_fromFloor_restart` | **the model starts afresh at any height `c` by which nothing has merged** |
| `daughters_step` | the first merge in two daughters run one after the other |
| `stepLaw` | **the first merge in the branches of a subtree has density `stepUntil`** |
| `wholeModel_step` | **the first merge in the species tree has density `mscStep`** |
| `lintegral_msc_histories` | **the law of the heights is the sum over the histories of the product of the `mscStep`** |
-/

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The law of the first merge in a subtree -/

/-- The law of the first merge in the branches of `t`, the branch above `t` ending at `top`: nothing
merges, or the pair `p` merges at `σ` and the model goes on from the new state and the floor `σ`. -/
def StepLaw (t : SpeciesTree ι) (top : ℝ) : Prop :=
  ∀ (𝒜 : Finset (Finset ι)), ∅ ∉ 𝒜 → ∀ (T : Gen ι) (a : ℝ) (F : BState ι → ℝ≥0∞), Measurable F →
    ∫⁻ S, F S ∂fromFloor t top 𝒜 (T, a)
      = t.surv top 𝒜 T a top * F (blocksIn 𝒜 t.tips, T)
        + ∑ p, ∫⁻ σ, t.stepUntil top 𝒜 T a p σ *
            ∫⁻ S, F S ∂fromFloor t top (mergePair 𝒜 p) (pairGen T σ p, σ)

theorem measurable_pairGen_right (T : Gen ι) (p : Sym2 (Finset ι)) :
    Measurable fun σ : ℝ => pairGen T σ p :=
  (measurable_pairGen p).comp (measurable_const.prodMk measurable_id)

theorem measurable_afterFirst (t : SpeciesTree ι) (top : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (p : Sym2 (Finset ι)) {F : BState ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun σ : ℝ => ∫⁻ S, F S ∂fromFloor t top 𝒜 (pairGen T σ p, σ) :=
  measurable_lintegral_fromFloor t top 𝒜 (hF.comp measurable_snd)
    ((measurable_pairGen_right T p).prodMk measurable_id)

theorem measurable_stepUntil_right (t : SpeciesTree ι) (top : ℝ) (𝒜 : Finset (Finset ι))
    (T : Gen ι) (a : ℝ) (p : Sym2 (Finset ι)) :
    Measurable fun σ : ℝ => t.stepUntil top 𝒜 T a p σ :=
  (t.measurable_stepUntil top 𝒜 p).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem measurable_surv_right (t : SpeciesTree ι) (top : ℝ) (𝒜 : Finset (Finset ι))
    (T : Gen ι) (a : ℝ) : Measurable fun σ : ℝ => t.surv top 𝒜 T a σ :=
  (t.measurable_surv top 𝒜).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- From a floor at or above the top the model returns its state. -/
theorem StepLaw.frozen {t : SpeciesTree ι} {top : ℝ} (hs : StepLaw t top) (hw : t.WellFormed)
    (hb : t.bottom ≤ top) {𝒜 : Finset (Finset ι)} (h0 : ∅ ∉ 𝒜) (T : Gen ι) {a : ℝ} (ha : top ≤ a)
    {F : BState ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ S, F S ∂fromFloor t top 𝒜 (T, a) = F (blocksIn 𝒜 t.tips, T) := by
  have hz : ∀ p σ, t.stepUntil top 𝒜 T a p σ = 0 := fun p σ => by
    by_contra h
    exact h (t.stepUntil_eq_zero_of_top_lt hw hb 𝒜 T a p
      (ha.trans_lt (t.lt_of_stepUntil_ne_zero h)))
  rw [hs 𝒜 h0 T a F hF, t.surv_of_top_le hw hb 𝒜 T top ha]
  simp [hz]

/-- `1` when `x < y`, else `0`. -/
noncomputable def before (x y : ℝ) : ℝ≥0∞ := if x < y then 1 else 0

theorem measurable_before : Measurable fun z : ℝ × ℝ => before z.1 z.2 :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const measurable_const

/-- **The model starts afresh at `c`**: nothing merges from `a` to `c` and the model runs from the
floor `c`, or there is a first merge before `c`. -/
theorem lintegral_fromFloor_restart {t : SpeciesTree ι} {top : ℝ} (hs : StepLaw t top)
    (hw : t.WellFormed) {𝒜 : Finset (Finset ι)} (h0 : ∅ ∉ 𝒜) (T : Gen ι)
    {a c : ℝ} (hac : a ≤ c) (hc : c ≤ top) {F : BState ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ S, F S ∂fromFloor t top 𝒜 (T, a)
      = t.surv top 𝒜 T a c * ∫⁻ S, F S ∂fromFloor t top 𝒜 (T, c)
        + ∑ p, ∫⁻ σ, before σ c * (t.stepUntil top 𝒜 T a p σ *
            ∫⁻ S, F S ∂fromFloor t top (mergePair 𝒜 p) (pairGen T σ p, σ)) := by
  have hm : ∀ u p, Measurable fun σ => t.stepUntil top 𝒜 T u p σ *
      ∫⁻ S, F S ∂fromFloor t top (mergePair 𝒜 p) (pairGen T σ p, σ) := fun u p =>
    (measurable_stepUntil_right t top 𝒜 T u p).mul (measurable_afterFirst t top _ T p hF)
  rw [hs 𝒜 h0 T a F hF, hs 𝒜 h0 T c F hF, mul_add, ← mul_assoc, ← t.surv_mul top 𝒜 T hac hc,
    add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← lintegral_const_mul _ (hm c p), ← lintegral_add_left ((hm c p).const_mul _)]
  have hne : ∀ᵐ σ : ℝ, σ ≠ c := by simp [ae_iff]
  refine lintegral_congr_ae ?_
  filter_upwards [hne] with σ hσ
  unfold before
  rcases lt_or_gt_of_ne hσ with h | h
  · have hz : t.stepUntil top 𝒜 T c p σ = 0 := by
      by_contra h'
      exact lt_asymm h (t.lt_of_stepUntil_ne_zero h')
    rw [if_pos h, hz, zero_mul, mul_zero, zero_add, one_mul]
  · rw [if_neg (not_lt.2 h.le), zero_mul, add_zero, ← mul_assoc,
      ← t.surv_mul_stepUntil hw top 𝒜 T p hac h]

/-! ### Two daughters -/

section Daughters

variable {l r : SpeciesTree ι} {h : ℝ}

/-- The right daughter from the matrix `T`, with the blocks `B` of the left one. -/
noncomputable def rightInt (r : SpeciesTree ι) (h : ℝ) (G : Finset (Finset ι) × BState ι → ℝ≥0∞)
    (𝒜 : Finset (Finset ι)) (a : ℝ) (S : BState ι) : ℝ≥0∞ :=
  ∫⁻ S', G (S.1, S') ∂fromFloor r h 𝒜 (S.2, a)

theorem measurable_rightInt (r : SpeciesTree ι) (h : ℝ)
    {G : Finset (Finset ι) × BState ι → ℝ≥0∞} (hG : Measurable G) (𝒜 : Finset (Finset ι)) :
    Measurable fun x : ℝ × BState ι => rightInt r h G 𝒜 x.1 x.2 :=
  measurable_lintegral_fromFloor r h 𝒜
    (hG.comp (measurable_fst.snd.fst.prodMk measurable_snd))
    (measurable_snd.snd.prodMk measurable_fst)

theorem measurable_rightInt_state (r : SpeciesTree ι) (h : ℝ)
    {G : Finset (Finset ι) × BState ι → ℝ≥0∞} (hG : Measurable G) (𝒜 : Finset (Finset ι)) (a : ℝ) :
    Measurable (rightInt r h G 𝒜 a) :=
  (measurable_rightInt r h hG 𝒜).comp (measurable_const.prodMk measurable_id)

/-- The left daughter after its first merge, of `p` at `σ`, and the right one after its first merge,
of `q` at `σ'`. -/
noncomputable def bothInt (l r : SpeciesTree ι) (h : ℝ)
    (G : Finset (Finset ι) × BState ι → ℝ≥0∞) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (p q : Sym2 (Finset ι)) (σ σ' : ℝ) : ℝ≥0∞ :=
  ∫⁻ S, rightInt r h G (mergePair 𝒜 q) σ' (S.1, pairGen S.2 σ' q)
    ∂fromFloor l h (mergePair 𝒜 p) (pairGen T σ p, σ)

attribute [local irreducible] rightInt pairGen in
theorem measurable_rightInt_merge (r : SpeciesTree ι) (h : ℝ)
    {G : Finset (Finset ι) × BState ι → ℝ≥0∞} (hG : Measurable G) (𝒜 : Finset (Finset ι))
    (q : Sym2 (Finset ι)) :
    Measurable fun x : ℝ × BState ι => rightInt r h G 𝒜 x.1 (x.2.1, pairGen x.2.2 x.1 q) := by
  have h1 : Measurable fun x : ℝ × BState ι => pairGen x.2.2 x.1 q :=
    (measurable_pairGen q).comp (measurable_snd.snd.prodMk measurable_fst)
  have h2 : Measurable fun x : ℝ × BState ι => (x.1, ((x.2.1, pairGen x.2.2 x.1 q) : BState ι)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk h1)
  exact (measurable_rightInt r h hG 𝒜).comp h2

theorem measurable_bothInt (l r : SpeciesTree ι) (h : ℝ)
    {G : Finset (Finset ι) × BState ι → ℝ≥0∞} (hG : Measurable G) (𝒜 : Finset (Finset ι))
    (T : Gen ι) (p q : Sym2 (Finset ι)) :
    Measurable fun z : ℝ × ℝ => bothInt l r h G 𝒜 T p q z.1 z.2 :=
  measurable_lintegral_fromFloor l h _
    (G := fun x : (ℝ × ℝ) × BState ι =>
      rightInt r h G (mergePair 𝒜 q) x.1.2 (x.2.1, pairGen x.2.2 x.1.2 q))
    ((measurable_rightInt_merge r h hG _ q).comp (measurable_fst.snd.prodMk measurable_snd))
    (((measurable_pairGen_right T p).comp measurable_fst).prodMk measurable_fst)

theorem agreeOn_of_reach {C D : Finset ι} (hCD : Disjoint C D) {𝒜 : Finset (Finset ι)}
    {p : Sym2 (Finset ι)} (hp : p ∈ pairsOf (blocksIn 𝒜 C)) {T : Gen ι} {σ : ℝ} {S : BState ι}
    (hS : S ∈ reach C (pairGen T σ p)) : AgreeOn D S.2 T := fun i hi j _ => by
  have hij : ¬ (i ∈ C ∧ j ∈ C) := fun h => Finset.disjoint_left.1 hCD h.1 hi
  rw [hS.2 i j hij, pairGen_apply_of_notMem hp T σ hij]

/-- After the left daughter has its first merge at `σ`, the right one has no merge before `σ`, or a
first merge at `σ' < σ`. -/
theorem daughters_left_first (hr : StepLaw r h) (hwr : r.WellFormed) (hd : Disjoint l.tips r.tips)
    (hwl : l.WellFormed) (hlb : l.bottom ≤ h)
    {G : Finset (Finset ι) × BState ι → ℝ≥0∞} (hG : Measurable G)
    {𝒜 : Finset (Finset ι)} (h0 : ∅ ∉ 𝒜) {T : Gen ι} {a : ℝ} {p : Sym2 (Finset ι)} {σ : ℝ}
    (hp : l.stepUntil h 𝒜 T a p σ ≠ 0) :
    ∫⁻ S, rightInt r h G 𝒜 a S ∂fromFloor l h (mergePair 𝒜 p) (pairGen T σ p, σ)
      = r.surv h 𝒜 T a σ * daughters l r h (mergePair 𝒜 p) G (pairGen T σ p) σ
        + ∑ q, ∫⁻ σ', before σ' σ * (r.stepUntil h 𝒜 T a q σ' * bothInt l r h G 𝒜 T p q σ σ') := by
  have hpp := (l.stepUntil_ne_zero hp).1
  have haσ := l.lt_of_stepUntil_ne_zero hp
  have hσh : σ ≤ h := by
    by_contra h'
    exact hp (l.stepUntil_eq_zero_of_top_lt hwl hlb 𝒜 T a p (not_le.1 h'))
  have hbr : blocksIn 𝒜 r.tips = blocksIn (mergePair 𝒜 p) r.tips :=
    (blocksIn_mergePair_of_disjoint h0 hd.symm hpp).symm
  set μ := fromFloor l h (mergePair 𝒜 p) (pairGen T σ p, σ) with hμ
  have hmj : ∀ q, Measurable fun z : BState ι × ℝ =>
      before z.2 σ * (r.stepUntil h 𝒜 T a q z.2 *
        rightInt r h G (mergePair 𝒜 q) z.2 (z.1.1, pairGen z.1.2 z.2 q)) := fun q =>
    (measurable_before.comp (measurable_snd.prodMk measurable_const)).mul
      (((measurable_stepUntil_right r h 𝒜 T a q).comp measurable_snd).mul
        ((measurable_rightInt_merge r h hG _ q).comp (measurable_snd.prodMk measurable_fst)))
  have e : ∀ᵐ S ∂μ, rightInt r h G 𝒜 a S
      = r.surv h 𝒜 T a σ * rightInt r h G (mergePair 𝒜 p) σ S
        + ∑ q, ∫⁻ σ', before σ' σ * (r.stepUntil h 𝒜 T a q σ' *
            rightInt r h G (mergePair 𝒜 q) σ' (S.1, pairGen S.2 σ' q)) := by
    filter_upwards [ae_fromFloor l h (mergePair 𝒜 p) (pairGen T σ p) σ] with S hS
    have hag := agreeOn_of_reach hd hpp hS
    have := lintegral_fromFloor_restart hr hwr h0 S.2 haσ.le hσh
      (F := fun S' => G (S.1, S')) (hG.comp (measurable_const.prodMk measurable_id))
    unfold rightInt
    rw [this, r.surv_congr h rfl hag, fromFloor_congr r h hbr]
    simp only [r.stepUntil_congr h rfl hag]
  rw [lintegral_congr_ae e, lintegral_add_left
    ((measurable_rightInt_state r h hG _ σ).const_mul _),
    lintegral_const_mul _ (measurable_rightInt_state r h hG _ σ), lintegral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [lintegral_lintegral_swap (hmj q).aemeasurable]
    refine lintegral_congr fun σ' => ?_
    have hmi : Measurable fun S : BState ι =>
        rightInt r h G (mergePair 𝒜 q) σ' (S.1, pairGen S.2 σ' q) :=
      (measurable_rightInt_merge r h hG _ q).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ (hmi.const_mul _), lintegral_const_mul _ hmi]
    rfl
  · intro q _
    exact (hmj q).lintegral_prod_right'

/-- After the right daughter has its first merge at `σ'`, the left one, with no merge before `σ'`,
has none at all, or a first merge at `σ > σ'`. -/
theorem daughters_right_first (hl : StepLaw l h) (hwl : l.WellFormed) (hwr : r.WellFormed)
    (hrb : r.bottom ≤ h) (hd : Disjoint l.tips r.tips)
    {G : Finset (Finset ι) × BState ι → ℝ≥0∞} (hG : Measurable G)
    {𝒜 : Finset (Finset ι)} (h0 : ∅ ∉ 𝒜) {T : Gen ι} {a : ℝ} {q : Sym2 (Finset ι)} {σ' : ℝ}
    (hq : r.stepUntil h 𝒜 T a q σ' ≠ 0) :
    l.surv h 𝒜 T a σ' * daughters l r h (mergePair 𝒜 q) G (pairGen T σ' q) σ'
      = l.surv h 𝒜 T a h *
          rightInt r h G (mergePair 𝒜 q) σ' (blocksIn 𝒜 l.tips, pairGen T σ' q)
        + ∑ p, ∫⁻ σ, before σ' σ * (l.stepUntil h 𝒜 T a p σ * bothInt l r h G 𝒜 T p q σ σ') := by
  have hqq := (r.stepUntil_ne_zero hq).1
  have haσ := r.lt_of_stepUntil_ne_zero hq
  have hσh : σ' ≤ h := by
    by_contra h'
    exact hq (r.stepUntil_eq_zero_of_top_lt hwr hrb 𝒜 T a q (not_le.1 h'))
  have hbl : blocksIn (mergePair 𝒜 q) l.tips = blocksIn 𝒜 l.tips :=
    blocksIn_mergePair_of_disjoint h0 hd hqq
  have hmi : Measurable fun S : BState ι =>
      rightInt r h G (mergePair 𝒜 q) σ' (S.1, pairGen S.2 σ' q) :=
    (measurable_rightInt_merge r h hG _ q).comp (measurable_const.prodMk measurable_id)
  have e : daughters l r h (mergePair 𝒜 q) G (pairGen T σ' q) σ'
      = ∫⁻ S, rightInt r h G (mergePair 𝒜 q) σ' (S.1, pairGen S.2 σ' q)
          ∂fromFloor l h 𝒜 (T, σ') := by
    rw [← fromFloor_congr l h hbl]
    exact lintegral_fromFloor_offMap l h _ T σ' (φ := fun T => pairGen T σ' q)
      (offMap_pairGen hd hqq σ')
      ((measurable_pairGen q).comp (measurable_id.prodMk measurable_const))
      (measurable_rightInt_state r h hG _ σ')
  rw [e, hl 𝒜 h0 T σ' _ hmi, mul_add, ← mul_assoc, ← l.surv_mul h 𝒜 T haσ.le hσh, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hmp : Measurable fun σ => l.stepUntil h 𝒜 T σ' p σ *
      ∫⁻ S, rightInt r h G (mergePair 𝒜 q) σ' (S.1, pairGen S.2 σ' q)
        ∂fromFloor l h (mergePair 𝒜 p) (pairGen T σ p, σ) :=
    (measurable_stepUntil_right l h 𝒜 T σ' p).mul (measurable_afterFirst l h _ T p hmi)
  rw [← lintegral_const_mul _ hmp]
  refine lintegral_congr fun σ => ?_
  show _ = before σ' σ * (l.stepUntil h 𝒜 T a p σ * bothInt l r h G 𝒜 T p q σ σ')
  unfold before
  split_ifs with hlt
  · rw [one_mul, l.surv_mul_stepUntil hwl h 𝒜 T p haσ.le hlt, mul_assoc]
    rfl
  · have hz : l.stepUntil h 𝒜 T σ' p σ = 0 := by
      by_contra h'
      exact hlt (l.lt_of_stepUntil_ne_zero h')
    rw [hz, zero_mul, mul_zero, zero_mul]

theorem measurable_daughters_after (l r : SpeciesTree ι) (h : ℝ) (𝒜 : Finset (Finset ι))
    {G : Finset (Finset ι) × BState ι → ℝ≥0∞} (hG : Measurable G) (T : Gen ι)
    (p : Sym2 (Finset ι)) :
    Measurable fun σ : ℝ => daughters l r h 𝒜 G (pairGen T σ p) σ :=
  measurable_lintegral_fromFloor l h 𝒜
    (G := fun x : ℝ × BState ι => rightInt r h G 𝒜 x.1 x.2) (measurable_rightInt r h hG 𝒜)
    ((measurable_pairGen_right T p).prodMk measurable_id)

theorem rightInt_step (hr : StepLaw r h) {G : Finset (Finset ι) × BState ι → ℝ≥0∞}
    (hG : Measurable G) {𝒜 : Finset (Finset ι)} (h0 : ∅ ∉ 𝒜) (T : Gen ι) (a : ℝ)
    (B : Finset (Finset ι)) :
    rightInt r h G 𝒜 a (B, T)
      = r.surv h 𝒜 T a h * G (B, (blocksIn 𝒜 r.tips, T))
        + ∑ q, ∫⁻ σ', r.stepUntil h 𝒜 T a q σ' *
            rightInt r h G (mergePair 𝒜 q) σ' (B, pairGen T σ' q) :=
  hr 𝒜 h0 T a (fun S' => G (B, S')) (hG.comp (measurable_const.prodMk measurable_id))

theorem daughters_left_step (hl : StepLaw l h) {G : Finset (Finset ι) × BState ι → ℝ≥0∞}
    (hG : Measurable G) {𝒜 : Finset (Finset ι)} (h0 : ∅ ∉ 𝒜) (T : Gen ι) (a : ℝ) :
    daughters l r h 𝒜 G T a
      = l.surv h 𝒜 T a h * rightInt r h G 𝒜 a (blocksIn 𝒜 l.tips, T)
        + ∑ p, ∫⁻ σ, l.stepUntil h 𝒜 T a p σ *
          ∫⁻ S, rightInt r h G 𝒜 a S ∂fromFloor l h (mergePair 𝒜 p) (pairGen T σ p, σ) :=
  hl 𝒜 h0 T a (rightInt r h G 𝒜 a) (measurable_rightInt_state r h hG 𝒜 a)

theorem measurable_rightInt_first (r : SpeciesTree ι) (h : ℝ)
    {G : Finset (Finset ι) × BState ι → ℝ≥0∞} (hG : Measurable G) (𝒜 B : Finset (Finset ι))
    (T : Gen ι) (q : Sym2 (Finset ι)) :
    Measurable fun σ' => rightInt r h G 𝒜 σ' (B, pairGen T σ' q) :=
  (measurable_rightInt r h hG 𝒜).comp
    (measurable_id.prodMk (measurable_const.prodMk (measurable_pairGen_right T q)))

attribute [local irreducible] rightInt bothInt daughters pairGen SpeciesTree.surv
  SpeciesTree.stepUntil before fromFloor in
/-- **The first merge in two daughters run one after the other.** It is in the left one, with no
merge before in the right one, or in the right one, with no merge before in the left one. -/
theorem daughters_step (hl : StepLaw l h) (hr : StepLaw r h) (hwl : l.WellFormed)
    (hwr : r.WellFormed) (hlb : l.bottom ≤ h) (hrb : r.bottom ≤ h) (hd : Disjoint l.tips r.tips)
    {G : Finset (Finset ι) × BState ι → ℝ≥0∞} (hG : Measurable G)
    {𝒜 : Finset (Finset ι)} (h0 : ∅ ∉ 𝒜) (T : Gen ι) (a : ℝ) :
    daughters l r h 𝒜 G T a
      = l.surv h 𝒜 T a h * r.surv h 𝒜 T a h * G (blocksIn 𝒜 l.tips, (blocksIn 𝒜 r.tips, T))
        + ∑ p, ∫⁻ σ, (l.stepUntil h 𝒜 T a p σ * r.surv h 𝒜 T a σ
            + l.surv h 𝒜 T a σ * r.stepUntil h 𝒜 T a p σ) *
              daughters l r h (mergePair 𝒜 p) G (pairGen T σ p) σ := by
  have mfl := measurable_stepUntil_right l h 𝒜 T a
  have mfr := measurable_stepUntil_right r h 𝒜 T a
  have msl := measurable_surv_right l h 𝒜 T a
  have msr := measurable_surv_right r h 𝒜 T a
  have mD := fun p => measurable_daughters_after l r h (mergePair 𝒜 p) hG T p
  have mR := fun q => measurable_rightInt_first r h hG (mergePair 𝒜 q) (blocksIn 𝒜 l.tips) T q
  have mW := fun p q => measurable_bothInt l r h hG 𝒜 T p q
  -- the double terms, as functions of `(σ, σ')`
  have mJ : ∀ p q, Measurable fun z : ℝ × ℝ => l.stepUntil h 𝒜 T a p z.1 *
      (before z.2 z.1 * (r.stepUntil h 𝒜 T a q z.2 * bothInt l r h G 𝒜 T p q z.1 z.2)) :=
    fun p q => ((mfl p).comp measurable_fst).mul
      ((measurable_before.comp (measurable_snd.prodMk measurable_fst)).mul
        (((mfr q).comp measurable_snd).mul (mW p q)))
  have mJ' : ∀ p q, Measurable fun z : ℝ × ℝ =>
      before z.2 z.1 * (r.stepUntil h 𝒜 T a q z.2 * bothInt l r h G 𝒜 T p q z.1 z.2) :=
    fun p q => (measurable_before.comp (measurable_snd.prodMk measurable_fst)).mul
        (((mfr q).comp measurable_snd).mul (mW p q))
  have mK : ∀ p q, Measurable fun z : ℝ × ℝ =>
      before z.1 z.2 * (l.stepUntil h 𝒜 T a p z.2 * bothInt l r h G 𝒜 T p q z.2 z.1) :=
    fun p q => measurable_before.mul (((mfl p).comp measurable_snd).mul
      ((mW p q).comp measurable_swap))
  have mA : ∀ p, Measurable fun σ => l.stepUntil h 𝒜 T a p σ * r.surv h 𝒜 T a σ *
      daughters l r h (mergePair 𝒜 p) G (pairGen T σ p) σ := fun p =>
    ((mfl p).mul msr).mul (mD p)
  have mB : ∀ q, Measurable fun σ' => r.stepUntil h 𝒜 T a q σ' *
      rightInt r h G (mergePair 𝒜 q) σ' (blocksIn 𝒜 l.tips, pairGen T σ' q) := fun q =>
    (mfr q).mul (mR q)
  have mC : ∀ p q, Measurable fun σ' => r.stepUntil h 𝒜 T a q σ' * ∫⁻ σ, before σ' σ *
      (l.stepUntil h 𝒜 T a p σ * bothInt l r h G 𝒜 T p q σ σ') := fun p q =>
    (mfr q).mul (mK p q).lintegral_prod_right'
  have mJs : ∀ p q σ, Measurable fun σ' => before σ' σ *
      (r.stepUntil h 𝒜 T a q σ' * bothInt l r h G 𝒜 T p q σ σ') := fun p q σ =>
    (mJ' p q).comp (measurable_const.prodMk measurable_id)
  have mKs : ∀ p q σ', Measurable fun σ => before σ' σ *
      (l.stepUntil h 𝒜 T a p σ * bothInt l r h G 𝒜 T p q σ σ') := fun p q σ' =>
    (mK p q).comp (measurable_const.prodMk measurable_id)
  -- the left daughter merges first, or last
  have hL : ∀ p, ∫⁻ σ, l.stepUntil h 𝒜 T a p σ *
        ∫⁻ S, rightInt r h G 𝒜 a S ∂fromFloor l h (mergePair 𝒜 p) (pairGen T σ p, σ)
      = (∫⁻ σ, l.stepUntil h 𝒜 T a p σ * r.surv h 𝒜 T a σ *
            daughters l r h (mergePair 𝒜 p) G (pairGen T σ p) σ)
        + ∑ q, ∫⁻ σ, ∫⁻ σ', l.stepUntil h 𝒜 T a p σ *
          (before σ' σ * (r.stepUntil h 𝒜 T a q σ' * bothInt l r h G 𝒜 T p q σ σ')) := by
    intro p
    rw [← lintegral_finsetSum _ fun q _ => (mJ p q).lintegral_prod_right',
      ← lintegral_add_left (mA p)]
    refine lintegral_congr fun σ => ?_
    by_cases hz : l.stepUntil h 𝒜 T a p σ = 0
    · simp [hz]
    · simp only
      rw [daughters_left_first hr hwr hd hwl hlb hG h0 hz, mul_add, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      exact (lintegral_const_mul _ (mJs p q σ)).symm
  -- the right daughter merges first
  have hR : ∀ q, ∫⁻ σ', l.surv h 𝒜 T a σ' * r.stepUntil h 𝒜 T a q σ' *
        daughters l r h (mergePair 𝒜 q) G (pairGen T σ' q) σ'
      = l.surv h 𝒜 T a h * (∫⁻ σ', r.stepUntil h 𝒜 T a q σ' *
            rightInt r h G (mergePair 𝒜 q) σ' (blocksIn 𝒜 l.tips, pairGen T σ' q))
        + ∑ p, ∫⁻ σ, ∫⁻ σ', l.stepUntil h 𝒜 T a p σ *
          (before σ' σ * (r.stepUntil h 𝒜 T a q σ' * bothInt l r h G 𝒜 T p q σ σ')) := by
    intro q
    have hsw : ∀ p, ∫⁻ σ, ∫⁻ σ', l.stepUntil h 𝒜 T a p σ *
          (before σ' σ * (r.stepUntil h 𝒜 T a q σ' * bothInt l r h G 𝒜 T p q σ σ'))
        = ∫⁻ σ', r.stepUntil h 𝒜 T a q σ' * ∫⁻ σ, before σ' σ *
            (l.stepUntil h 𝒜 T a p σ * bothInt l r h G 𝒜 T p q σ σ') := fun p => by
      rw [lintegral_lintegral_swap (mJ p q).aemeasurable]
      refine lintegral_congr fun σ' => ?_
      rw [← lintegral_const_mul _ (mKs p q σ')]
      refine lintegral_congr fun σ => ?_
      ring
    simp only [hsw]
    rw [← lintegral_finsetSum _ fun p _ => mC p q, ← lintegral_const_mul _ (mB q),
      ← lintegral_add_left ((mB q).const_mul _)]
    refine lintegral_congr fun σ' => ?_
    by_cases hz : r.stepUntil h 𝒜 T a q σ' = 0
    · simp [hz]
    · rw [mul_comm (l.surv h 𝒜 T a σ'), mul_assoc,
        daughters_right_first hl hwl hwr hrb hd hG h0 hz, mul_add, Finset.mul_sum]
      congr 1
      ring
  have hsplit : ∀ p, ∫⁻ σ, (l.stepUntil h 𝒜 T a p σ * r.surv h 𝒜 T a σ
            + l.surv h 𝒜 T a σ * r.stepUntil h 𝒜 T a p σ) *
              daughters l r h (mergePair 𝒜 p) G (pairGen T σ p) σ
      = (∫⁻ σ, l.stepUntil h 𝒜 T a p σ * r.surv h 𝒜 T a σ *
            daughters l r h (mergePair 𝒜 p) G (pairGen T σ p) σ)
        + ∫⁻ σ', l.surv h 𝒜 T a σ' * r.stepUntil h 𝒜 T a p σ' *
            daughters l r h (mergePair 𝒜 p) G (pairGen T σ' p) σ' := fun p => by
    rw [← lintegral_add_left (mA p)]
    exact lintegral_congr fun σ => add_mul _ _ _
  rw [daughters_left_step hl hG h0 T a, rightInt_step hr hG h0 T a]
  simp only [hsplit, hL, hR, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun p q =>
    ∫⁻ σ, ∫⁻ σ', l.stepUntil h 𝒜 T a p σ *
      (before σ' σ * (r.stepUntil h 𝒜 T a q σ' * bothInt l r h G 𝒜 T p q σ σ'))),
    ← Finset.mul_sum]
  ring

/-! ### Two daughters and what is above them -/

/-- The two daughters of a speciation at `h`, then `B` from the state they leave. -/
noncomputable def nodeModel (l r : SpeciesTree ι) (h : ℝ) (B : BState ι × ℝ → ℝ≥0∞)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) (a : ℝ) : ℝ≥0∞ :=
  daughters l r h 𝒜 (fun z => B (joinState h (midBlocks 𝒜 l.tips r.tips) a z)) T a

theorem blocks_join (𝒜 : Finset (Finset ι)) (C D : Finset ι) :
    blocksIn 𝒜 C ∪ blocksIn 𝒜 D ∪ midBlocks 𝒜 C D = blocksIn 𝒜 (C ∪ D) := by
  ext Z
  simp only [midBlocks, Finset.mem_union, Finset.mem_filter, mem_blocksIn]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨h.1, h.2.trans Finset.subset_union_left⟩
    · exact ⟨h.1, h.2.trans Finset.subset_union_right⟩
    · exact h.1
  · intro h; tauto

theorem midBlocks_comm (𝒜 : Finset (Finset ι)) (C D : Finset ι) :
    midBlocks 𝒜 C D = midBlocks 𝒜 D C := by
  unfold midBlocks
  rw [Finset.union_comm]
  exact Finset.filter_congr fun Z _ => and_comm

/-- A merge within one daughter leaves the blocks that are in neither. -/
theorem midBlocks_mergePair {𝒜 : Finset (Finset ι)} {C : Finset ι} (D : Finset ι)
    {p : Sym2 (Finset ι)} (hp : p ∈ pairsOf (blocksIn 𝒜 C)) :
    midBlocks (mergePair 𝒜 p) C D = midBlocks 𝒜 C D := by
  induction p using Sym2.ind with
  | _ X Y =>
    obtain ⟨-, hX, hY⟩ := isPair_mk.1 (mem_pairsOf.1 hp)
    rw [mem_blocksIn] at hX hY
    ext Z
    simp only [midBlocks, Finset.mem_filter, mem_blocksIn, mergePair_mk, mem_mergeBlocks]
    constructor
    · rintro ⟨⟨rfl | h1, h2⟩, h3⟩
      · exact absurd (Finset.union_subset hX.2 hY.2) h3.1
      · exact ⟨⟨h1.1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨Or.inr ⟨h1, fun e => h3.1 (e ▸ hX.2), fun e => h3.1 (e ▸ hY.2)⟩, h2⟩, h3⟩

theorem measurable_join_comp (h : ℝ) (ℳ : Finset (Finset ι)) (a : ℝ) {B : BState ι × ℝ → ℝ≥0∞}
    (hB : Measurable B) : Measurable fun z => B (joinState h ℳ a z) :=
  hB.comp ((measurable_joinState h ℳ).comp (measurable_const.prodMk measurable_id))

/-- From a floor above the speciation the daughters do nothing. -/
theorem nodeModel_above (hl : StepLaw l h) (hr : StepLaw r h) (hwl : l.WellFormed)
    (hwr : r.WellFormed) (hlb : l.bottom ≤ h) (hrb : r.bottom ≤ h)
    {B : BState ι × ℝ → ℝ≥0∞} (hB : Measurable B) {𝒜 : Finset (Finset ι)} (h0 : ∅ ∉ 𝒜) (T : Gen ι)
    {a : ℝ} (ha : h ≤ a) :
    nodeModel l r h B 𝒜 T a = B ((blocksIn 𝒜 (l.tips ∪ r.tips), T), a) := by
  have hG := measurable_join_comp h (midBlocks 𝒜 l.tips r.tips) a hB
  have h1 : nodeModel l r h B 𝒜 T a = rightInt r h
      (fun z => B (joinState h (midBlocks 𝒜 l.tips r.tips) a z)) 𝒜 a (blocksIn 𝒜 l.tips, T) :=
    hl.frozen hwl hlb h0 T ha (measurable_rightInt_state r h hG 𝒜 a)
  rw [h1, rightInt, hr.frozen hwr hrb h0 T ha
    (F := fun S' => B (joinState h (midBlocks 𝒜 l.tips r.tips) a (blocksIn 𝒜 l.tips, S')))
    (hG.comp (measurable_const.prodMk measurable_id))]
  simp only [joinState, blocks_join, max_eq_left ha]

/-- **The first merge below and above a speciation**, when the first merge above it has the density
`v`, and no merge the value `c`. -/
theorem nodeModel_step (hl : StepLaw l h) (hr : StepLaw r h) (hwl : l.WellFormed)
    (hwr : r.WellFormed) (hlb : l.bottom ≤ h) (hrb : r.bottom ≤ h) (hd : Disjoint l.tips r.tips)
    {B : BState ι × ℝ → ℝ≥0∞} (hB : Measurable B) {𝒜 : Finset (Finset ι)} (h0 : ∅ ∉ 𝒜) (T : Gen ι)
    (a : ℝ) {c : ℝ≥0∞} {v : Sym2 (Finset ι) → ℝ → ℝ≥0∞} (hvm : ∀ p, Measurable (v p))
    (hv : ∀ p σ, v p σ ≠ 0 → p ∈ pairsOf (blocksIn 𝒜 (l.tips ∪ r.tips)) ∧ max a h < σ)
    (hstep : B ((blocksIn 𝒜 (l.tips ∪ r.tips), T), max a h)
      = c + ∑ p, ∫⁻ σ, v p σ *
          B ((mergePair (blocksIn 𝒜 (l.tips ∪ r.tips)) p, pairGen T σ p), σ)) :
    nodeModel l r h B 𝒜 T a
      = l.surv h 𝒜 T a h * r.surv h 𝒜 T a h * c
        + ∑ p, ∫⁻ σ, (l.stepUntil h 𝒜 T a p σ * r.surv h 𝒜 T a σ
            + l.surv h 𝒜 T a σ * r.stepUntil h 𝒜 T a p σ
            + l.surv h 𝒜 T a σ * r.surv h 𝒜 T a σ * v p σ) *
              nodeModel l r h B (mergePair 𝒜 p) (pairGen T σ p) σ := by
  have hG := measurable_join_comp h (midBlocks 𝒜 l.tips r.tips) a hB
  have mB : ∀ p, Measurable fun σ =>
      B ((mergePair (blocksIn 𝒜 (l.tips ∪ r.tips)) p, pairGen T σ p), σ) := fun p =>
    hB.comp ((measurable_const.prodMk (measurable_pairGen_right T p)).prodMk measurable_id)
  rw [nodeModel, daughters_step hl hr hwl hwr hlb hrb hd hG h0 T a]
  have h1 : B (joinState h (midBlocks 𝒜 l.tips r.tips) a
      (blocksIn 𝒜 l.tips, (blocksIn 𝒜 r.tips, T)))
      = B ((blocksIn 𝒜 (l.tips ∪ r.tips), T), max a h) := by
    simp only [joinState, blocks_join]
  rw [h1, hstep, mul_add, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have mvB : Measurable fun σ => v p σ *
      B ((mergePair (blocksIn 𝒜 (l.tips ∪ r.tips)) p, pairGen T σ p), σ) := (hvm p).mul (mB p)
  rw [← lintegral_const_mul _ mvB, ← lintegral_add_left (mvB.const_mul _)]
  refine lintegral_congr fun σ => ?_
  rw [add_mul (_ + _), add_comm]
  congr 1
  · -- a merge in a daughter
    by_cases hz : l.stepUntil h 𝒜 T a p σ * r.surv h 𝒜 T a σ
        + l.surv h 𝒜 T a σ * r.stepUntil h 𝒜 T a p σ = 0
    · rw [hz, zero_mul, zero_mul]
    · congr 1
      have key : midBlocks (mergePair 𝒜 p) l.tips r.tips = midBlocks 𝒜 l.tips r.tips ∧
          a < σ ∧ σ ≤ h := by
        by_cases h1 : l.stepUntil h 𝒜 T a p σ = 0
        · by_cases h2 : r.stepUntil h 𝒜 T a p σ = 0
          · exact absurd (by rw [h1, h2]; simp) hz
          · refine ⟨?_, r.lt_of_stepUntil_ne_zero h2, ?_⟩
            · rw [midBlocks_comm, midBlocks_mergePair _ (r.stepUntil_ne_zero h2).1, midBlocks_comm]
            · by_contra h'
              exact h2 (r.stepUntil_eq_zero_of_top_lt hwr hrb 𝒜 T a p (not_le.1 h'))
        · refine ⟨midBlocks_mergePair _ (l.stepUntil_ne_zero h1).1,
            l.lt_of_stepUntil_ne_zero h1, ?_⟩
          by_contra h'
          exact h1 (l.stepUntil_eq_zero_of_top_lt hwl hlb 𝒜 T a p (not_le.1 h'))
      obtain ⟨k1, k2, k3⟩ := key
      rw [nodeModel, k1]
      simp only [joinState, max_eq_right k3, max_eq_right (k2.le.trans k3)]
  · -- a merge above the speciation
    by_cases hz : v p σ = 0
    · simp [hz]
    · obtain ⟨hp, hσ⟩ := hv p σ hz
      have hhσ : h ≤ σ := (le_max_right a h).trans hσ.le
      rw [nodeModel_above hl hr hwl hwr hlb hrb hB
        (empty_notMem_mergePair h0 (isPair_of_blocksIn (mem_pairsOf.1 hp))) _ hhσ,
        mergePair_blocksIn hp, l.surv_eq_top hwl hlb 𝒜 T a hhσ, r.surv_eq_top hwr hrb 𝒜 T a hhσ,
        ← mul_assoc]

end Daughters

/-! ### The law of the first merge, by induction on the species tree -/

theorem measurable_branchInt (Λ : ℝ ≃o ℝ) (top : ℝ) {F : BState ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun x : BState ι × ℝ => ∫⁻ S, F S ∂branchF Λ top x :=
  hF.lintegral_kernel

attribute [local irreducible] varStepDens in
theorem measurable_varStepDens_right (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t : ℝ)
    (p : Sym2 (Finset ι)) : Measurable fun σ => varStepDens Λ 𝒜 T t p σ :=
  (measurable_varStepDens Λ 𝒜 p).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

open Classical in
/-- **The first merge in the branches of a subtree has density `stepUntil`**, nothing merges with
probability `surv`, and after the first merge the model starts afresh from the new state. -/
theorem stepLaw : ∀ (t : SpeciesTree ι), t.WellFormed → t.Diff → ∀ {top : ℝ}, t.bottom ≤ top →
    StepLaw t top
  | .leaf A b Λ, _, hd, top, _ => by
    intro 𝒜 _ T a F hF
    rw [lintegral_fromFloor_leaf, lintegral_branch_step hd top _ T _ hF]
    simp only [SpeciesTree.surv, SpeciesTree.stepUntil, SpeciesTree.tips, min_self]
    congr 1
    refine Finset.sum_congr rfl fun p _ => lintegral_congr fun σ => ?_
    split_ifs with hp
    · by_cases hz : varStepDens Λ (blocksIn 𝒜 A) T (max a b) p σ = 0
      · rw [hz, zero_mul, zero_mul]
      · have hσ : max a b < σ := (le_pairStart T _ p).trans_lt (varStepDens_ne_zero hz)
        rw [lintegral_fromFloor_leaf, mergePair_blocksIn hp.1,
          max_eq_left ((le_max_right a b).trans hσ.le)]
    · rw [zero_mul, zero_mul]
  | .node h Λ l r, hw, hd, top, hb => by
    obtain ⟨hlb, hrb, hdis, hwl, hwr⟩ := hw
    have hb' : h ≤ top := hb
    have hl := stepLaw l hwl hd.2.1 hlb.le
    have hr := stepLaw r hwr hd.2.2 hrb.le
    intro 𝒜 h0 T a F hF
    have hn : ∀ 𝒜' T' a', ∫⁻ S, F S ∂fromFloor (.node h Λ l r) top 𝒜' (T', a')
        = nodeModel l r h (fun x => ∫⁻ S, F S ∂branchF Λ top x) 𝒜' T' a' := fun 𝒜' T' a' =>
      lintegral_fromFloor_node h Λ l r top 𝒜' T' a' hF
    simp only [hn]
    rw [nodeModel_step hl hr hwl hwr hlb.le hrb.le hdis (measurable_branchInt Λ top hF) h0 T a
      (v := fun p σ => if p ∈ pairsOf (blocksIn 𝒜 (l.tips ∪ r.tips)) ∧ σ ≤ top then
        varStepDens Λ (blocksIn 𝒜 (l.tips ∪ r.tips)) T (max a h) p σ else 0)
      (fun p => Measurable.ite ((MeasurableSet.const _).inter
        (measurableSet_le measurable_id measurable_const))
        (measurable_varStepDens_right Λ _ T _ p) measurable_const)
      (fun p σ hz => by
        split_ifs at hz with hp
        · exact ⟨hp.1, (le_pairStart T _ p).trans_lt (varStepDens_ne_zero hz)⟩
        · exact absurd rfl hz)
      (lintegral_branch_step hd.1 top _ T _ hF)]
    simp only [SpeciesTree.surv, SpeciesTree.stepUntil, SpeciesTree.tips, min_self]
    rw [l.surv_eq_top hwl hlb.le 𝒜 T a hb', r.surv_eq_top hwr hrb.le 𝒜 T a hb', ← mul_assoc]

/-! ### The coalescent above the root -/

theorem firstPair_isPair {Λ : ℝ ≃o ℝ} {𝒜 : Finset (Finset ι)} (T : Gen ι) (t : ℝ)
    (E : Sym2 (Finset ι) → ℝ) (h : ∃ p, IsPair 𝒜 p) : IsPair 𝒜 (firstPair Λ 𝒜 T t E).2 :=
  (firstPair_spec Λ 𝒜 T t E h).1

theorem measurable_coalInt (Λ : ℝ ≃o ℝ) (k : ℕ) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun x : BState ι × ℝ => ∫⁻ G, F G ∂rootF Λ k x :=
  hF.lintegral_kernel

/-- **One step of the coalescent without a top**: with two blocks or more a pair merges. -/
theorem lintegral_coal_step {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ) (k : ℕ)
    {ℬ : Finset (Finset ι)} (hpair : ∃ p, IsPair ℬ p) (T : Gen ι) (t : ℝ) {F : Gen ι → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ G, F G ∂coal Λ (k + 1) ℬ T t
      = ∑ p ∈ pairsOf ℬ, ∫⁻ σ, (∫⁻ G, F G ∂coal Λ k (mergePair ℬ p) (pairGen T σ p) σ) *
          varStepDens Λ ℬ T t p σ := by
  have hm : ∀ p, Measurable fun σ : ℝ =>
      ∫⁻ G, F G ∂coal Λ k (mergePair ℬ p) (pairGen T σ p) σ := fun p => by
    have := (measurable_coalInt Λ k hF).comp
      ((measurable_const (a := mergePair ℬ p).prodMk (measurable_pairGen_right T p)).prodMk
        measurable_id)
    simpa only [Function.comp_def, rootF_apply, id] using this
  have hfp := measurable_firstPair_clocks Λ ℬ T t
  rw [lintegral_coal_succ Λ k ℬ T t hF]
  have hsum : ∀ E, ∫⁻ G, F G ∂coal Λ k (step Λ ℬ T t E).1 (step Λ ℬ T t E).2.1 (step Λ ℬ T t E).2.2
      = ∑ p ∈ pairsOf ℬ, {E : Sym2 (Finset ι) → ℝ | (firstPair Λ ℬ T t E).2 = p}.indicator
        (fun E => ∫⁻ G, F G ∂coal Λ k (mergePair ℬ p)
          (pairGen T (firstPair Λ ℬ T t E).1 p) (firstPair Λ ℬ T t E).1) E := by
    intro E
    have hok := firstPair_isPair (Λ := Λ) T t E hpair
    rw [Finset.sum_eq_single (firstPair Λ ℬ T t E).2]
    · rw [Set.indicator_of_mem (a := E) (s := {E' : Sym2 (Finset ι) → ℝ |
        (firstPair Λ ℬ T t E').2 = (firstPair Λ ℬ T t E).2}) rfl,
        step_eq_of_firstPair_snd rfl hok, mergeState_fst, mergeState_gen, mergeState_snd_snd]
    · intro q _ hq
      exact Set.indicator_of_notMem (fun h => hq (Eq.symm h)) _
    · intro h; exact absurd (mem_pairsOf.2 hok) h
  rw [lintegral_congr hsum, lintegral_finsetSum]
  · exact Finset.sum_congr rfl fun p hp =>
      lintegral_firstPair_var hΛ ℬ T t (mem_pairsOf.1 hp) (hm p)
  · intro p _
    exact ((hm p).comp hfp.fst).indicator (hfp.snd (measurableSet_singleton p))

/-- With one block the coalescent does nothing. -/
theorem lintegral_coal_of_no_pair (Λ : ℝ ≃o ℝ) (k : ℕ) {ℬ : Finset (Finset ι)}
    (h : ¬ ∃ p, IsPair ℬ p) (T : Gen ι) (t : ℝ) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, F G ∂coal Λ k ℬ T t = F T := by
  induction k with
  | zero => exact lintegral_coal_zero Λ ℬ T t hF
  | succ k ih =>
    rw [lintegral_coal_succ Λ k ℬ T t hF]
    simp only [step_of_no_pair h, ih, lintegral_const, measure_univ, mul_one]

theorem card_mergePair_le {ℬ : Finset (Finset ι)} {p : Sym2 (Finset ι)} (hp : IsPair ℬ p) :
    (mergePair ℬ p).card + 1 ≤ ℬ.card := by
  induction p using Sym2.ind with
  | _ X Y =>
    obtain ⟨hne, hX, hY⟩ := isPair_mk.1 hp
    exact card_mergeBlocks_le hX hY hne

/-- One step more than the blocks need changes nothing. -/
theorem lintegral_coal_more {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ) {F : Gen ι → ℝ≥0∞}
    (hF : Measurable F) (k : ℕ) : ∀ (ℬ : Finset (Finset ι)) (T : Gen ι) (t : ℝ), ℬ.card ≤ k + 1 →
    ∫⁻ G, F G ∂coal Λ (k + 1) ℬ T t = ∫⁻ G, F G ∂coal Λ k ℬ T t := by
  induction k with
  | zero =>
    intro ℬ T t hc
    have h : ¬ ∃ p, IsPair ℬ p := fun ⟨p, hp⟩ => by
      have h1 := Finset.card_pos.2 ⟨p, mem_pairsOf.2 hp⟩
      rw [card_pairsOf, Nat.choose_eq_zero_of_lt (by omega)] at h1
      exact lt_irrefl _ h1
    rw [lintegral_coal_of_no_pair Λ _ h T t hF, lintegral_coal_of_no_pair Λ _ h T t hF]
  | succ k ih =>
    intro ℬ T t hc
    by_cases h : ∃ p, IsPair ℬ p
    · rw [lintegral_coal_step hΛ (k + 1) h T t hF, lintegral_coal_step hΛ k h T t hF]
      refine Finset.sum_congr rfl fun p hp => lintegral_congr fun σ => ?_
      have := card_mergePair_le (mem_pairsOf.1 hp)
      rw [ih _ _ _ (by omega)]
    · rw [lintegral_coal_of_no_pair Λ _ h T t hF, lintegral_coal_of_no_pair Λ _ h T t hF]

open Classical in
/-- One step of the coalescent without a top, the number of steps allowed playing no part. -/
theorem lintegral_root_step {Λ : ℝ ≃o ℝ} (hΛ : DiffOffCountable Λ) {k : ℕ}
    {ℬ : Finset (Finset ι)} (hk : ℬ.card ≤ k + 1) (hpair : ∃ p, IsPair ℬ p) (T : Gen ι) (t : ℝ)
    {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, F G ∂rootF Λ k ((ℬ, T), t)
      = 0 + ∑ p, ∫⁻ σ, (if p ∈ pairsOf ℬ then varStepDens Λ ℬ T t p σ else 0) *
          ∫⁻ G, F G ∂rootF Λ k ((mergePair ℬ p, pairGen T σ p), σ) := by
  simp only [rootF_apply]
  rw [← lintegral_coal_more hΛ hF k ℬ T t hk, lintegral_coal_step hΛ k hpair T t hF, zero_add,
    ← Finset.sum_subset (Finset.subset_univ (pairsOf ℬ))]
  · refine Finset.sum_congr rfl fun p hp => lintegral_congr fun σ => ?_
    rw [if_pos hp, mul_comm]
  · intro p _ hp
    simp [hp]

/-! ### The whole species tree -/

/-- The model of the whole species tree from the blocks `𝒜`, the matrix `T` and the floor `a`,
integrated against `F`. The root branch has no top and at most `k` merges. -/
noncomputable def wholeModel (t : SpeciesTree ι) (k : ℕ) (F : Gen ι → ℝ≥0∞)
    (𝒜 : Finset (Finset ι)) (T : Gen ι) (a : ℝ) : ℝ≥0∞ :=
  match t with
  | .leaf A b Λ => ∫⁻ G, F G ∂rootF Λ k ((blocksIn 𝒜 A, T), max a b)
  | .node h Λ l r => nodeModel l r h (fun x => ∫⁻ G, F G ∂rootF Λ k x) 𝒜 T a

open Classical in
/-- **The first merge in the species tree has density `mscStep`**, and after it the model starts
afresh from the new state. -/
theorem wholeModel_step {t : SpeciesTree ι} (hw : t.WellFormed) (hd : t.Diff) {k : ℕ}
    {F : Gen ι → ℝ≥0∞} (hF : Measurable F) {𝒜 : Finset (Finset ι)} (h0 : ∅ ∉ 𝒜)
    (hk : (blocksIn 𝒜 t.tips).card ≤ k + 1) (hpair : ∃ p, IsPair (blocksIn 𝒜 t.tips) p)
    (T : Gen ι) (a : ℝ) :
    wholeModel t k F 𝒜 T a
      = ∑ p, ∫⁻ σ, mscStep t 𝒜 T a p σ * wholeModel t k F (mergePair 𝒜 p) (pairGen T σ p) σ := by
  cases t with
  | leaf A b Λ =>
    have hd' : DiffOffCountable Λ := hd
    simp only [wholeModel, mscStep]
    rw [lintegral_root_step (ℬ := blocksIn 𝒜 A) hd' hk hpair T _ hF, zero_add]
    refine Finset.sum_congr rfl fun p _ => lintegral_congr fun σ => ?_
    split_ifs with hp
    · by_cases hz : varStepDens Λ (blocksIn 𝒜 A) T (max a b) p σ = 0
      · rw [hz, zero_mul, zero_mul]
      · have hσ : max a b < σ := (le_pairStart T _ p).trans_lt (varStepDens_ne_zero hz)
        rw [mergePair_blocksIn hp, max_eq_left ((le_max_right a b).trans hσ.le)]
    · rw [zero_mul, zero_mul]
  | node h Λ l r =>
    obtain ⟨hlb, hrb, hdis, hwl, hwr⟩ := hw
    have hl := stepLaw l hwl hd.2.1 hlb.le
    have hr := stepLaw r hwr hd.2.2 hrb.le
    simp only [wholeModel, mscStep]
    rw [nodeModel_step hl hr hwl hwr hlb.le hrb.le hdis (measurable_coalInt Λ k hF) h0 T a
      (v := fun p σ => if p ∈ pairsOf (blocksIn 𝒜 (l.tips ∪ r.tips)) then
        varStepDens Λ (blocksIn 𝒜 (l.tips ∪ r.tips)) T (max a h) p σ else 0)
      (fun p => Measurable.ite (MeasurableSet.const _)
        (measurable_varStepDens_right Λ _ T _ p) measurable_const)
      (fun p σ hz => by
        split_ifs at hz with hp
        · exact ⟨hp, (le_pairStart T _ p).trans_lt (varStepDens_ne_zero hz)⟩
        · exact absurd rfl hz)
      (lintegral_root_step hd.1 hk hpair T _ hF), mul_zero, zero_add]

/-- With one block left the model returns the matrix. -/
theorem wholeModel_of_no_pair {t : SpeciesTree ι} (hw : t.WellFormed) (hd : t.Diff) (k : ℕ)
    {F : Gen ι → ℝ≥0∞} (hF : Measurable F) {𝒜 : Finset (Finset ι)} (h0 : ∅ ∉ 𝒜)
    (hpair : ¬ ∃ p, IsPair (blocksIn 𝒜 t.tips) p) (T : Gen ι) (a : ℝ) :
    wholeModel t k F 𝒜 T a = F T := by
  cases t with
  | leaf A b Λ =>
    simp only [wholeModel, rootF_apply]
    exact lintegral_coal_of_no_pair Λ k hpair T _ hF
  | node h Λ l r =>
    obtain ⟨hlb, hrb, hdis, hwl, hwr⟩ := hw
    have hl := stepLaw l hwl hd.2.1 hlb.le
    have hr := stepLaw r hwr hd.2.2 hrb.le
    have hno : ∀ C ⊆ l.tips ∪ r.tips, pairsOf (blocksIn 𝒜 C) = ∅ := fun C hC =>
      Finset.eq_empty_of_forall_notMem fun p hp =>
        hpair ⟨p, mem_pairsOf.1 (pairsOf_blocksIn_mono hC hp)⟩
    simp only [wholeModel]
    rw [nodeModel_step hl hr hwl hwr hlb.le hrb.le hdis (measurable_coalInt Λ k hF) h0 T a
      (c := F T) (v := fun _ _ => 0) (fun _ => measurable_const) (fun _ _ h => absurd rfl h)
      (by
        simp only [rootF_apply, zero_mul, lintegral_zero, Finset.sum_const_zero, add_zero]
        exact lintegral_coal_of_no_pair Λ k hpair T _ hF),
      l.surv_of_no_pair h (hno _ Finset.subset_union_left),
      r.surv_of_no_pair h (hno _ Finset.subset_union_right)]
    have hzl : ∀ p σ, l.stepUntil h 𝒜 T a p σ = 0 := fun p σ => by
      by_contra h'
      have := (l.stepUntil_ne_zero h').1
      rw [hno _ Finset.subset_union_left] at this
      exact absurd this (Finset.notMem_empty _)
    have hzr : ∀ p σ, r.stepUntil h 𝒜 T a p σ = 0 := fun p σ => by
      by_contra h'
      have := (r.stepUntil_ne_zero h').1
      rw [hno _ Finset.subset_union_right] at this
      exact absurd this (Finset.notMem_empty _)
    simp [hzl, hzr]

/-- From the single tips and the floor `t.low` the whole model is the multispecies coalescent. -/
theorem lintegral_msc_eq_wholeModel (t : SpeciesTree ι) (s : ι → ℝ) {F : Gen ι → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ G, F G ∂msc t s
      = wholeModel t (mscSteps ι) F (singletons ι) (startGen s) t.low := by
  have hm : ∀ (Λ : ℝ ≃o ℝ) (b : ℝ),
      Measurable fun x : BState ι => ∫⁻ G, F G ∂rootF Λ (mscSteps ι) (x, b) := fun Λ b =>
    (measurable_coalInt Λ _ hF).comp (measurable_id.prodMk measurable_const)
  rw [lintegral_msc t s hF]
  cases t with
  | leaf A b Λ =>
    simp only [wholeModel, SpeciesTree.low, max_self, blocksIn_singletons, SpeciesTree.rate,
      SpeciesTree.bottom]
    have hm' := hm Λ b
    simp only [rootF_apply] at hm' ⊢
    rw [below, Kernel.lintegral_deterministic'
      (f := fun x : BState ι => ∫⁻ G, F G ∂coal Λ (mscSteps ι) x.1 x.2 b) _ hm']
  | node h Λ l r =>
    have ha1 : (SpeciesTree.node h Λ l r).low ≤ h := min_le_left _ _
    have ha2 : (SpeciesTree.node h Λ l r).low ≤ l.low := (min_le_right _ _).trans (min_le_left _ _)
    have ha3 : (SpeciesTree.node h Λ l r).low ≤ r.low :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hu : Measurable fun z : Finset (Finset ι) × BState ι => (z.1 ∪ z.2.1, z.2.2) :=
      measurable_pool
    simp only [wholeModel, nodeModel, midBlocks_singletons, joinState, Finset.union_empty,
      max_eq_right ha1]
    simp only [← rootF_apply Λ _ ((_, _), _), SpeciesTree.rate, SpeciesTree.bottom]
    rw [lintegral_below_node h Λ l r (startGen s)
      (F := fun x => ∫⁻ G, F G ∂rootF Λ (mscSteps ι) ((x.1, x.2), h)) (hm Λ h)]
    have e : ∀ S : BState ι, ∫⁻ y, ∫⁻ G, F G ∂rootF Λ (mscSteps ι) ((S.1 ∪ y.1, y.2), h)
          ∂above r h S.2
        = ∫⁻ y, ∫⁻ G, F G ∂rootF Λ (mscSteps ι) ((S.1 ∪ y.1, y.2), h)
          ∂fromFloor r h (singletons ι) (S.2, (SpeciesTree.node h Λ l r).low) := fun S =>
      lintegral_above_eq_fromFloor r h S.2 ha3
        ((hm Λ h).comp (hu.comp (measurable_const.prodMk measurable_id)))
    simp only [e]
    exact lintegral_above_eq_fromFloor l h (startGen s) ha2
      (measurable_lintegral_fromFloor r h _
        ((hm Λ h).comp (hu.comp (measurable_fst.fst.prodMk measurable_snd)))
        (measurable_snd.prodMk measurable_const))

/-! ### The histories -/

/-- The sum over the histories of length `j` of the integral of the density along the history, for
the step density `D`, against `F` of the matrix reached. -/
noncomputable def histInt (D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞)
    (F : Gen ι → ℝ≥0∞) (j : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (a : ℝ) : ℝ≥0∞ :=
  ∑ L : Fin j → Sym2 (Finset ι), ∫⁻ x : Fin j → ℝ,
    histDensOf D j 𝒜 T a (List.ofFn L) x * F (endState j 𝒜 T L x).2

theorem histInt_zero (D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞)
    (F : Gen ι → ℝ≥0∞) (𝒜 : Finset (Finset ι)) (T : Gen ι) (a : ℝ) :
    histInt D F 0 𝒜 T a = F T := by
  simp only [histInt, histDensOf, endState, Finset.univ_unique, Finset.sum_singleton, one_mul]
  rw [lintegral_const, volume_pi, Measure.pi_of_empty]
  simp

/-- The histories of length `j + 1` are a first merge followed by a history of length `j`. -/
theorem histInt_succ {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hD : ∀ (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)),
      Measurable fun y : Gen ι × ℝ × ℝ => D 𝒜 y.1 y.2.1 p y.2.2)
    {F : Gen ι → ℝ≥0∞} (hF : Measurable F) (j : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (a : ℝ) :
    histInt D F (j + 1) 𝒜 T a
      = ∑ p, ∫⁻ σ, D 𝒜 T a p σ * histInt D F j (mergePair 𝒜 p) (pairGen T σ p) σ := by
  let K : Sym2 (Finset ι) → (Fin j → Sym2 (Finset ι)) → ℝ × (Fin j → ℝ) → ℝ≥0∞ := fun p L y =>
    histDensOf D j (mergePair 𝒜 p) (pairGen T y.1 p) y.1 (List.ofFn L) y.2 *
      F (endState j (mergePair 𝒜 p) (pairGen T y.1 p) L y.2).2
  have hK : ∀ p L, Measurable (K p L) := fun p L =>
    ((measurable_histDensOf hD j (mergePair 𝒜 p) (List.ofFn L)).comp
      (((measurable_pairGen_right T p).comp measurable_fst).prodMk
        (measurable_fst.prodMk measurable_snd))).mul
      (hF.comp ((measurable_endState j (mergePair 𝒜 p) L).comp
        (((measurable_pairGen_right T p).comp measurable_fst).prodMk measurable_snd)).snd)
  have hv : ∀ p, Measurable fun σ : ℝ => D 𝒜 T a p σ := fun p =>
    (hD 𝒜 p).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hterm : ∀ L : Fin (j + 1) → Sym2 (Finset ι),
      ∫⁻ x : Fin (j + 1) → ℝ,
          histDensOf D (j + 1) 𝒜 T a (List.ofFn L) x * F (endState (j + 1) 𝒜 T L x).2
        = (fun q : Sym2 (Finset ι) × (Fin j → Sym2 (Finset ι)) =>
            ∫⁻ σ, D 𝒜 T a q.1 σ * ∫⁻ x', K q.1 q.2 (σ, x')) (L 0, fun i => L i.succ) := by
    intro L
    have hg : Measurable fun y : ℝ × (Fin j → ℝ) =>
        D 𝒜 T a (L 0) y.1 * K (L 0) (fun i => L i.succ) y :=
      ((hv (L 0)).comp measurable_fst).mul (hK _ _)
    have h1 := lintegral_fin_succ hg
    simp only
    have hKs : ∀ σ, Measurable fun x' => K (L 0) (fun i => L i.succ) (σ, x') := fun σ =>
      (hK _ _).comp (measurable_const.prodMk measurable_id)
    refine Eq.trans ?_ (h1.trans (lintegral_congr fun σ =>
      lintegral_const_mul (D 𝒜 T a (L 0) σ) (hKs σ)))
    refine lintegral_congr fun x => ?_
    simp only [List.ofFn_succ, histDensOf, endState, mergeState_gen, K, mul_assoc]
  rw [histInt, Finset.sum_congr rfl fun L _ => hterm L,
    ← (Fin.consEquiv fun _ : Fin (j + 1) => Sym2 (Finset ι)).sum_comp]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hvK : ∀ L, Measurable fun σ => D 𝒜 T a p σ * ∫⁻ x', K p L (σ, x') := fun L =>
    (hv p).mul (hK p L).lintegral_prod_right'
  simp only
  rw [← lintegral_finsetSum _ fun L _ => hvK L]
  refine lintegral_congr fun σ => ?_
  rw [histInt, Finset.mul_sum]

theorem card_mergePair_eq {𝒜 : Finset (Finset ι)}
    (hdisj : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → Disjoint Z Z') (hne : ∀ Z ∈ 𝒜, Z.Nonempty)
    {p : Sym2 (Finset ι)} (hp : IsPair 𝒜 p) : (mergePair 𝒜 p).card + 1 = 𝒜.card := by
  induction p using Sym2.ind with
  | _ X Y =>
    obtain ⟨hXY, hX, hY⟩ := isPair_mk.1 hp
    have hY' : Y ∈ 𝒜.erase X := Finset.mem_erase.2 ⟨hXY.symm, hY⟩
    have hU : X ∪ Y ∉ (𝒜.erase X).erase Y := fun h =>
      union_notMem hdisj hne hX hY hXY (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have h1 := Finset.card_erase_add_one hX
    have h2 := Finset.card_erase_add_one hY'
    show (insert (X ∪ Y) ((𝒜.erase X).erase Y)).card + 1 = 𝒜.card
    rw [Finset.card_insert_of_notMem hU]
    omega

/-- **The model from any state is a sum over the histories.** -/
theorem wholeModel_eq_histInt {t : SpeciesTree ι} (hw : t.WellFormed) (hd : t.Diff)
    (ht : t.tips = Finset.univ) {k : ℕ} {F : Gen ι → ℝ≥0∞} (hF : Measurable F) (j : ℕ) :
    ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (a : ℝ),
    (∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → Disjoint Z Z') → (∀ Z ∈ 𝒜, Z.Nonempty) →
    𝒜.card ≤ j + 1 → j + 1 ≤ 𝒜.card ∨ j = 0 → j ≤ k →
    wholeModel t k F 𝒜 T a = histInt (mscStep t) F j 𝒜 T a := by
  induction j with
  | zero =>
    intro 𝒜 T a _ hne hc _ _
    have h0 : ∅ ∉ 𝒜 := fun h => Finset.not_nonempty_empty (hne ∅ h)
    rw [histInt_zero, wholeModel_of_no_pair hw hd k hF h0]
    rw [ht, blocksIn_univ]
    rintro ⟨p, hp⟩
    have h1 := Finset.card_pos.2 ⟨p, mem_pairsOf.2 hp⟩
    rw [card_pairsOf, Nat.choose_eq_zero_of_lt (by omega)] at h1
    exact lt_irrefl _ h1
  | succ j ih =>
    intro 𝒜 T a hdisj hne hc hc' hjk
    have h0 : ∅ ∉ 𝒜 := fun h => Finset.not_nonempty_empty (hne ∅ h)
    have hcard : 𝒜.card = j + 2 := by omega
    have hpair : ∃ p, IsPair 𝒜 p := by
      by_contra h
      have := card_le_one_of_no_pair h
      omega
    rw [histInt_succ (measurable_mscStep t) hF, wholeModel_step hw hd hF h0
      (by rw [ht, blocksIn_univ]; omega) (by rwa [ht, blocksIn_univ])]
    refine Finset.sum_congr rfl fun p _ => lintegral_congr fun σ => ?_
    by_cases hz : mscStep t 𝒜 T a p σ = 0
    · rw [hz, zero_mul, zero_mul]
    · have hp := (mscStep_ne_zero t hz).1
      have h1 := card_mergePair_eq hdisj hne hp
      have h2 : (∀ Z ∈ mergePair 𝒜 p, ∀ Z' ∈ mergePair 𝒜 p, Z ≠ Z' → Disjoint Z Z') ∧
          ∀ Z ∈ mergePair 𝒜 p, Z.Nonempty := by
        clear hz h1
        induction p using Sym2.ind with
        | _ X Y =>
          obtain ⟨-, hX, hY⟩ := isPair_mk.1 hp
          exact ⟨mergeBlocks_disj hX hY hdisj, mergeBlocks_nonempty hX hne⟩
      rw [ih _ _ _ h2.1 h2.2 (by omega) (Or.inl (by omega)) (by omega)]

/-- **The multispecies coalescent in the order of time**: the law of the matrix of heights is the
sum over the histories of the product of the step densities along the history. -/
theorem lintegral_msc_histories (t : SpeciesTree ι) (hw : t.WellFormed) (hd : t.Diff)
    (ht : t.tips = Finset.univ) (s : ι → ℝ) {F : Gen ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, F G ∂msc t s
      = ∑ L : Fin (Fintype.card ι - 1) → Sym2 (Finset ι),
          ∫⁻ x : Fin (Fintype.card ι - 1) → ℝ,
            histDensOf (mscStep t) (Fintype.card ι - 1) (singletons ι) (startGen s) t.low
                (List.ofFn L) x
              * F (endState (Fintype.card ι - 1) (singletons ι) (startGen s) L x).2 := by
  have hcard : (singletons ι).card = Fintype.card ι := by
    unfold singletons
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
  rw [lintegral_msc_eq_wholeModel t s hF]
  refine wholeModel_eq_histInt hw hd ht hF _ _ _ _ ?_ ?_ (by omega) (by omega) le_rfl
  · intro Z hZ Z' hZ' hne
    simp only [singletons, Finset.mem_image, Finset.mem_univ, true_and] at hZ hZ'
    obtain ⟨i, rfl⟩ := hZ
    obtain ⟨j, rfl⟩ := hZ'
    exact Finset.disjoint_singleton.2 fun e => hne (by rw [e])
  · intro Z hZ
    simp only [singletons, Finset.mem_image, Finset.mem_univ, true_and] at hZ
    obtain ⟨i, rfl⟩ := hZ
    exact Finset.singleton_nonempty i

end PhyloLean
