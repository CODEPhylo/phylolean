import PhyloLean.BirthDeath.Forward.Conditional
import PhyloLean.BirthDeath.Forward.DensitySA
import PhyloLean.BirthDeath.Forward.OrientSA
import PhyloLean.BirthDeath.Forward.SwapSA

/-!
# The labelled sampled-ancestor tree of the forward process: `saDens` derived

The analogue of `Labelled` and `Conditional` for the process with removal probability `r`
(`ProcessSA`). The reconstructed tree with `n` samples is a planar tree in which a sampled ancestor
is a tip tied to the gap on its right (`DensitySA`, `bdsrLaw_tree`). Label the samples by a
bijection `e` from positions to labels. The tips tied to their right gap are the sampled ancestors
(`ancOf`), and the time-tree is that of the planar tree with each tied tip lowered by `1`, the
dummy height of `BirthDeath/SampledAncestors` (`saOf`). Then, summed over the labellings,

  the law of the sampling times and the labelled sampled-ancestor tree is `2 ^ (n - 1)` times
  `saMeasure` with origin `h`, against `δ₀ + Leb` on each sampling time in `[0, h]`

(`bdsrLaw_labelled`): **`saDens` is the density of the forward process.**

**The factor `1/2` of an ancestor.** In the planar tree a sampled ancestor is always the left
child, so a ranked tree carrying the ancestors `A` comes from `2 ^ (n - 1 - |A|)` planar trees
(`OrientSA`), not `2 ^ (n - 1)`: a sampled ancestor is not a branching vertex and has no
orientation. With the constant `2 ^ (n - 1)` of the model with removal taken out, an ancestor
carries `ψ (1 - r) / 2` in `saTaxa`. The oriented-tree density of Stadler (2010), Theorem 3.5, has
`ψ (1 - r)`; the count of orientations is that of Gavryushkina et al. (2014).

The proof follows `Labelled`: for each set `D` of tied positions, the reference measure `saVec m D`
in labelled coordinates (`lintegral_saVec`); the gaps sorted, one integral over increasing heights
for each order `π` of the gaps (`lintegral_eq_sum_strictMono`); the planar density at the sorted
heights is the integrand of `saMeasure` at the ranked tree of `(e, π)` when the tied tips are left
children (`dens_planarOf_sa`, `lintegral_strictMono_planarOf_sa`); the pairs `(e, π)` counted
(`sum_rankedOfPair_ancLeft`); and the ancestors' sampling times moved from the heights to the
sampling times (`lintegral_saHeightMeasure_swap`).

| Object | Meaning |
|---|---|
| `PlanarVec.dummy w` | `w` with each tip tied to its right gap lowered by `1` |
| `ancImage e D`, `ancOf e w` | the taxa at the positions `D`; the taxa whose tip is tied to its right gap |
| `saOf e w` | **the labelled sampled-ancestor tree of the planar tree `w`** |
| `GapsDown p D` | each tied tip of `D` is the left child of its parent in the orderings `p` |
| `saIntegrand` | the integrand of `saMeasure` at the ancestors `A` and the ranked tree `τ` |
| `tiedTimes`, `saWeight` | the sampling times with the tied ones read off the gaps; the weight of a sampling time |
| `saLabelledOf e a`, `bdsrLabelled hp h` | **the law of the sampling times and the labelled sampled-ancestor tree, `n` samples, labelled at random** |

| Theorem | Statement |
|---|---|
| `validSA_planarOf_iff` | validity of the planar tree is validity of the heights for the dummy times and the ranked tree |
| `saOf_planarOf` | the sampled-ancestor tree of a planar tree built from labelled times and sorted heights |
| `dens_planarOf_sa` | the planar density is `2 ^ |A|` times the integrand of `saMeasure` |
| `lintegral_saVec` | the reference measure `saVec m D` in labelled coordinates |
| `lintegral_saMeasure` | integrals against `saMeasure`, ancestor set by ancestor set, ranked tree by ranked tree |
| `bdsrLaw_labelled` | **summed over labellings, the labelled law is `2 ^ (n - 1) · saMeasure` against the sampling times** |
| `lintegral_bdsrLabelled` | **`saDens` is the density of the forward process**: the same for a random labelling, with `2 ^ (n - 1) / n!` |
| `lintegral_bdsrLabelled_eq_saPrior` | **`saPrior` is the conditional law of the tree given the sampling times** |
| `bdsrLabelled_univ`, `bdsrLaw_count_eq` | the probability of `n` samples is `2 ^ (n - 1) / n! · ∫ saMeasure d univ` |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### The labelled sampled-ancestor tree of a planar tree -/

namespace PlanarVec

variable {m : ℕ}

/-- The planar tree with each tip tied to the gap on its right (a sampled ancestor) lowered by
one: the dummy height of the tip of a sampled ancestor (`saTimes`). -/
noncomputable def dummy (w : PlanarVec m) : PlanarVec m
  | .inl i => if (i : ℕ) < m ∧ w.tipH i = w.gapH i then w (.inl i) - 1 else w (.inl i)
  | .inr j => w (.inr j)

theorem measurable_dummy : Measurable (dummy (m := m)) := by
  refine measurable_pi_iff.2 fun x => ?_
  rcases x with i | j
  · simp only [dummy]
    refine Measurable.ite ?_ ((measurable_pi_apply _).sub measurable_const) (measurable_pi_apply _)
    by_cases hi : (i : ℕ) < m
    · simp only [hi, true_and]
      exact measurableSet_eq_fun (measurable_tipH m i) (measurable_gapH m i)
    · simp [hi]
  · exact measurable_pi_apply _

end PlanarVec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The taxa at the positions `D`. -/
def ancImage {m : ℕ} (e : Fin (m + 1) ≃ ι) (D : Finset ℕ) : Finset ι :=
  Finset.univ.filter fun a => ((e.symm a : ℕ) ∈ D)

theorem mem_ancImage {m : ℕ} {e : Fin (m + 1) ≃ ι} {D : Finset ℕ} {a : ι} :
    a ∈ ancImage e D ↔ (e.symm a : ℕ) ∈ D := by simp [ancImage]

theorem apply_mem_ancImage {m : ℕ} {e : Fin (m + 1) ≃ ι} {D : Finset ℕ} {i : Fin (m + 1)} :
    e i ∈ ancImage e D ↔ (i : ℕ) ∈ D := by simp [ancImage]

open Classical in
/-- **The sampled ancestors of a labelled planar tree**: the taxa whose tip is at the height of
the gap on its right. -/
noncomputable def ancOf {m : ℕ} (e : Fin (m + 1) ≃ ι) (w : PlanarVec m) : Finset ι :=
  Finset.univ.filter fun a => ((e.symm a : ℕ) < m ∧ w.tipH (e.symm a) = w.gapH (e.symm a))

theorem measurable_ancOf {m : ℕ} (e : Fin (m + 1) ≃ ι) : Measurable (ancOf (m := m) e) := by
  classical
  refine measurable_to_countable' fun A => ?_
  have e1 : ancOf e ⁻¹' {A} = ⋂ a : ι, {w : PlanarVec m | a ∈ A ↔
      ((e.symm a : ℕ) < m ∧ w.tipH (e.symm a) = w.gapH (e.symm a))} := by
    ext w
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq, ancOf]
    constructor
    · rintro rfl a; simp
    · intro h; ext a; simp [h a]
  rw [e1]
  refine MeasurableSet.iInter fun a => ?_
  by_cases ha : a ∈ A <;> by_cases hm : (e.symm a : ℕ) < m <;> simp only [ha, hm, true_and,
    false_and, true_iff, false_iff, ofPred_true, ofPred_false,
    MeasurableSet.univ, MeasurableSet.empty]
  · exact measurableSet_eq_fun (PlanarVec.measurable_tipH m _) (PlanarVec.measurable_gapH m _)
  · exact (measurableSet_eq_fun (PlanarVec.measurable_tipH m _)
      (PlanarVec.measurable_gapH m _)).compl

/-- **The labelled sampled-ancestor tree of a planar tree**, with the tip at position `i` labelled
`e i`: the taxa tied to the gap on their right are the sampled ancestors, and their tips are at
the dummy heights. -/
noncomputable def saOf [Nonempty ι] {m : ℕ} (e : Fin (m + 1) ≃ ι) (w : PlanarVec m) : SATree ι :=
  (ancOf e w, treeOfGen (labelGen e w.dummy))

theorem measurable_saOf [Nonempty ι] {m : ℕ} (e : Fin (m + 1) ≃ ι) : Measurable (saOf (m := m) e) :=
  (measurable_ancOf e).prodMk
    (measurable_treeOfGen.comp ((measurable_labelGen e).comp PlanarVec.measurable_dummy))

section Pair

variable [Nonempty ι]

/-- The gap on the right of each position of `D` is lower than the gap on its left: the tips at
the positions `D` can be sampled ancestors. -/
def GapsDown (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃
    Fin (Fintype.card ι - 1))) (D : Finset ℕ) : Prop :=
  ∀ k ∈ D, ∀ hk : k < Fintype.card ι - 1, 0 < k → p.2 ⟨k, hk⟩ < p.2 ⟨k - 1, by omega⟩

/-- **Every tip is below its neighbouring gaps exactly when the heights are valid for the ranked
tree**, away from ties between a tip and a neighbouring gap. -/
theorem nbr_planarOf_iff (c : ι → ℝ)
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {y : Fin (Fintype.card ι - 1) → ℝ} (hy : StrictMono y)
    (hties : ∀ j, j < Fintype.card ι - 1 →
      (planarOf c p.1 (y ∘ p.2)).tipH j ≠ (planarOf c p.1 (y ∘ p.2)).gapH j ∧
      (planarOf c p.1 (y ∘ p.2)).tipH (j + 1) ≠ (planarOf c p.1 (y ∘ p.2)).gapH j) :
    (∀ j, j < Fintype.card ι - 1 →
      (planarOf c p.1 (y ∘ p.2)).tipH j ≤ (planarOf c p.1 (y ∘ p.2)).gapH j ∧
      (planarOf c p.1 (y ∘ p.2)).tipH (j + 1) ≤ (planarOf c p.1 (y ∘ p.2)).gapH j) ↔
      y ∈ validHeights c (OrientedRankedTree.rankedOfPair p) := by
  set w := planarOf c p.1 (y ∘ p.2)
  set e := p.1
  have hT : ∀ i (hi : i < Fintype.card ι - 1 + 1), w.tipH i = c (e ⟨i, hi⟩) :=
    fun i hi => tipH_planarOf c e _ hi
  have hLG := labelGen_eq_genOf c p hy
  have hcross : (∀ a b, a ≠ b → c a < genOf c (OrientedRankedTree.rankedOfPair p) y a b) ↔
      y ∈ validHeights c (OrientedRankedTree.rankedOfPair p) :=
    ⟨fun H => OrientedRankedTree.mem_validHeights c (OrientedRankedTree.isRanked_ofPair p)
      (OrientedRankedTree.tips_ofPair p) hy H,
     fun H a b hab => lt_genOf_of_mem_validHeights H hab⟩
  rw [← hcross, ← hLG]
  constructor
  · intro h3 a b hab
    unfold labelGen
    simp only [hab, ↓reduceIte]
    set i := (e.symm a : ℕ)
    set j := (e.symm b : ℕ)
    have hij : i ≠ j := fun h => hab (e.symm.injective (Fin.ext h))
    have hda : c a = w.tipH i := by rw [hT i (e.symm a).isLt]; simp [i]
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      have him : i < Fintype.card ι - 1 := by have := (e.symm b).isLt; omega
      have hne : (Finset.Ico i j).Nonempty := ⟨i, Finset.mem_Ico.2 ⟨le_rfl, hlt⟩⟩
      have hle : w.gapH i ≤ w.gapMax i j := by
        simp only [PlanarVec.gapMax, hne, ↓reduceDIte]
        exact Finset.le_sup' _ (Finset.mem_Ico.2 ⟨le_rfl, hlt⟩)
      refine lt_of_lt_of_le (lt_of_le_of_ne ?_ ?_) hle
      · rw [hda]; exact (h3 i him).1
      · rw [hda]; exact (hties i him).1
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      have him : i - 1 < Fintype.card ι - 1 := by have := (e.symm a).isLt; omega
      have hne : (Finset.Ico j i).Nonempty := ⟨j, Finset.mem_Ico.2 ⟨le_rfl, hlt⟩⟩
      have hle : w.gapH (i - 1) ≤ w.gapMax j i := by
        simp only [PlanarVec.gapMax, hne, ↓reduceDIte]
        exact Finset.le_sup' _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hi1 : i = i - 1 + 1 := by omega
      refine lt_of_lt_of_le (lt_of_le_of_ne ?_ ?_) hle
      · rw [hda, hi1]; exact (h3 (i - 1) him).2
      · rw [hda, hi1]; exact (hties (i - 1) him).2
  · intro h3 j hj
    have hne : e ⟨j, by omega⟩ ≠ e ⟨j + 1, by omega⟩ :=
      fun h => by have := congrArg Fin.val (e.injective h); simp at this
    have ha := h3 _ _ hne
    have hb := h3 _ _ hne.symm
    obtain ⟨n1, n2⟩ := labelGen_next e w hj
    rw [n1] at ha
    rw [n2] at hb
    rw [hT j (by omega), hT (j + 1) (by omega)]
    exact ⟨ha.le, hb.le⟩

/-- **A planar tree with the tips at the positions `D` tied to the gap on their right is valid
exactly when those gaps are lower than the gaps on their left, the sampling times are in `[0, h]`,
the heights in `(0, h)`, and the heights are valid for the ranked tree with the tied tips at their
dummy heights**, away from ties between the other tips and the heights. -/
theorem validSA_planarOf_iff (c : ι → ℝ)
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {y : Fin (Fintype.card ι - 1) → ℝ} (hy : StrictMono y) {D : Finset ℕ}
    (hD : ∀ k ∈ D, k < Fintype.card ι - 1)
    (htie : ∀ k (hk : k < Fintype.card ι - 1), k ∈ D → c (p.1 ⟨k, by omega⟩) = y (p.2 ⟨k, hk⟩))
    (hN1 : ∀ i : Fin (Fintype.card ι - 1 + 1), (i : ℕ) ∉ D → ∀ j, c (p.1 i) ≠ y j) (h : ℝ) :
    PlanarVec.ValidSA D h (planarOf c p.1 (y ∘ p.2)) ↔
      GapsDown p D ∧ (∀ a, c a ∈ Icc 0 h) ∧ (∀ k, y k ∈ Ioo 0 h) ∧
        y ∈ validHeights (saTimes c (ancImage p.1 D)) (OrientedRankedTree.rankedOfPair p) := by
  set w := planarOf c p.1 (y ∘ p.2) with hw
  set w' := planarOf (saTimes c (ancImage p.1 D)) p.1 (y ∘ p.2) with hw'
  set e := p.1
  set π := p.2
  have hT : ∀ i (hi : i < Fintype.card ι - 1 + 1), w.tipH i = c (e ⟨i, hi⟩) :=
    fun i hi => tipH_planarOf c e _ hi
  have hG : ∀ k (hk : k < Fintype.card ι - 1), w.gapH k = y (π ⟨k, hk⟩) :=
    fun k hk => by rw [gapH_planarOf c e _ hk]; rfl
  have hT' : ∀ i (hi : i < Fintype.card ι - 1 + 1),
      w'.tipH i = if i ∈ D then c (e ⟨i, hi⟩) - 1 else c (e ⟨i, hi⟩) := fun i hi => by
    rw [tipH_planarOf _ e _ hi, saTimes]
    have hmem : e ⟨i, hi⟩ ∈ ancImage p.1 D ↔ i ∈ D := apply_mem_ancImage
    simp only [hmem]
  have hG' : ∀ k (hk : k < Fintype.card ι - 1), w'.gapH k = y (π ⟨k, hk⟩) :=
    fun k hk => by rw [gapH_planarOf _ e _ hk]; rfl
  have hdown : GapsDown p D → ∀ j (hj : j < Fintype.card ι - 1), j + 1 ∈ D →
      ∀ hj1 : j + 1 < Fintype.card ι - 1, y (π ⟨j + 1, hj1⟩) < y (π ⟨j, hj⟩) := by
    intro hgd j hj hjD hj1
    have := hgd (j + 1) hjD hj1 (Nat.succ_pos j)
    exact hy this
  -- the dummy tree, given that the tied gaps are lower than the gaps on their left
  have hties' : GapsDown p D → ∀ j, j < Fintype.card ι - 1 →
      w'.tipH j ≠ w'.gapH j ∧ w'.tipH (j + 1) ≠ w'.gapH j := by
    intro hgd j hj
    rw [hT' j (by omega), hT' (j + 1) (by omega), hG' j hj]
    constructor
    · split_ifs with hjD
      · rw [htie j hj hjD]; linarith
      · exact hN1 ⟨j, by omega⟩ hjD _
    · split_ifs with hjD
      · have hj1 := hD _ hjD
        have := hdown hgd j hj hjD hj1
        rw [htie (j + 1) hj1 hjD]; linarith
      · exact hN1 ⟨j + 1, by omega⟩ hjD _
  have hnbr : GapsDown p D → ((∀ j, j < Fintype.card ι - 1 →
      w.tipH j ≤ w.gapH j ∧ w.tipH (j + 1) ≤ w.gapH j) ↔ (∀ j, j < Fintype.card ι - 1 →
      w'.tipH j ≤ w'.gapH j ∧ w'.tipH (j + 1) ≤ w'.gapH j)) := by
    intro hgd
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [hT j (by omega), hT (j + 1) (by omega), hG j hj, hT' j (by omega), hT' (j + 1) (by omega),
      hG' j hj]
    refine and_congr ?_ ?_
    · split_ifs with hjD
      · rw [htie j hj hjD]; constructor <;> intro <;> linarith
      · rfl
    · split_ifs with hjD
      · have hj1 := hD _ hjD
        have := hdown hgd j hj hjD hj1
        rw [htie (j + 1) hj1 hjD]; constructor <;> intro <;> linarith
      · rfl
  constructor
  · rintro ⟨⟨h1, h2, h3, -⟩, ht⟩
    have hgd : GapsDown p D := by
      intro k hkD hk hk0
      have h31 := (h3 (k - 1) (by omega)).2
      rw [show k - 1 + 1 = k by omega, hT k (by omega), hG (k - 1) (by omega), htie k hk hkD] at h31
      have hle := hy.le_iff_le.1 h31
      refine lt_of_le_of_ne hle fun heq => ?_
      have := congrArg Fin.val (π.injective heq)
      simp at this; omega
    refine ⟨hgd, fun a => ?_, fun k => ?_, ?_⟩
    · have := h1 (e.symm a) (e.symm a).isLt
      rw [hT _ (e.symm a).isLt] at this
      simpa using this
    · have := h2 (π.symm k) (π.symm k).isLt
      rw [hG _ (π.symm k).isLt] at this
      simpa using this
    · exact (nbr_planarOf_iff _ p hy (hties' hgd)).1 ((hnbr hgd).1 h3)
  · rintro ⟨hgd, h1, h2, h3⟩
    refine ⟨⟨fun i hi => ?_, fun k hk => ?_, ?_, fun j j' hjj' hj' heq => ?_⟩, fun j hj hjD => ?_⟩
    · rw [hT i hi]; exact h1 _
    · rw [hG k hk]; exact h2 _
    · exact (hnbr hgd).2 ((nbr_planarOf_iff _ p hy (hties' hgd)).2 h3)
    · rw [hG j (by omega), hG j' hj'] at heq
      have := congrArg Fin.val (π.injective (hy.injective heq))
      simp at this; omega
    · rw [hT j (by omega), hG j hj]; exact htie j hj hjD

theorem tipsOf_planarOf {m : ℕ} (c : ι → ℝ) (e : Fin (m + 1) ≃ ι) (H : Fin m → ℝ) :
    tipsOf e (planarOf c e H) = c := by
  funext a; simp [tipsOf, planarOf]

/-- The sampled ancestors of a planar tree with the tips at the positions `D` tied, and no other
tie. -/
theorem ancOf_planarOf (c : ι → ℝ)
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {y : Fin (Fintype.card ι - 1) → ℝ} {D : Finset ℕ}
    (hD : ∀ k ∈ D, k < Fintype.card ι - 1)
    (htie : ∀ k (hk : k < Fintype.card ι - 1), k ∈ D → c (p.1 ⟨k, by omega⟩) = y (p.2 ⟨k, hk⟩))
    (hN1 : ∀ i : Fin (Fintype.card ι - 1 + 1), (i : ℕ) ∉ D → ∀ j, c (p.1 i) ≠ y j) :
    ancOf p.1 (planarOf c p.1 (y ∘ p.2)) = ancImage p.1 D := by
  classical
  ext a
  simp only [ancOf, Finset.mem_filter, Finset.mem_univ, true_and, mem_ancImage]
  constructor
  · rintro ⟨hi, ht⟩
    by_contra hiD
    rw [tipH_planarOf c p.1 _ (p.1.symm a).isLt, gapH_planarOf c p.1 _ hi] at ht
    exact hN1 (p.1.symm a) hiD _ ht
  · intro hiD
    have hi := hD _ hiD
    refine ⟨hi, ?_⟩
    rw [tipH_planarOf c p.1 _ (p.1.symm a).isLt, gapH_planarOf c p.1 _ hi]
    exact htie _ hi hiD

/-- Lowering the tied tips gives the planar tree with the dummy heights. -/
theorem dummy_planarOf (c : ι → ℝ)
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {y : Fin (Fintype.card ι - 1) → ℝ} {D : Finset ℕ}
    (hD : ∀ k ∈ D, k < Fintype.card ι - 1)
    (htie : ∀ k (hk : k < Fintype.card ι - 1), k ∈ D → c (p.1 ⟨k, by omega⟩) = y (p.2 ⟨k, hk⟩))
    (hN1 : ∀ i : Fin (Fintype.card ι - 1 + 1), (i : ℕ) ∉ D → ∀ j, c (p.1 i) ≠ y j) :
    (planarOf c p.1 (y ∘ p.2)).dummy = planarOf (saTimes c (ancImage p.1 D)) p.1 (y ∘ p.2) := by
  funext x
  rcases x with i | j
  · have hiff : ((i : ℕ) < Fintype.card ι - 1 ∧ (planarOf c p.1 (y ∘ p.2)).tipH i
        = (planarOf c p.1 (y ∘ p.2)).gapH i) ↔ p.1 i ∈ ancImage p.1 D := by
      rw [apply_mem_ancImage]
      constructor
      · rintro ⟨hi, ht⟩
        by_contra hiD
        rw [tipH_planarOf c p.1 _ i.isLt, gapH_planarOf c p.1 _ hi] at ht
        exact hN1 i hiD _ ht
      · intro hiD
        have hi := hD _ hiD
        refine ⟨hi, ?_⟩
        rw [tipH_planarOf c p.1 _ i.isLt, gapH_planarOf c p.1 _ hi]
        exact htie _ hi hiD
    simp only [PlanarVec.dummy, planarOf, saTimes]
    exact if_congr hiff rfl rfl
  · rfl

/-- **The labelled sampled-ancestor tree of a planar tree with the tips at the positions `D`
tied**: the ancestors are the taxa at `D`, and the tree is that of the ranked tree with the gaps
in order of rank and the dummy heights. -/
theorem saOf_planarOf (c : ι → ℝ)
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {y : Fin (Fintype.card ι - 1) → ℝ} (hy : StrictMono y) {D : Finset ℕ}
    (hD : ∀ k ∈ D, k < Fintype.card ι - 1)
    (htie : ∀ k (hk : k < Fintype.card ι - 1), k ∈ D → c (p.1 ⟨k, by omega⟩) = y (p.2 ⟨k, hk⟩))
    (hN1 : ∀ i : Fin (Fintype.card ι - 1 + 1), (i : ℕ) ∉ D → ∀ j, c (p.1 i) ≠ y j) :
    saOf p.1 (planarOf c p.1 (y ∘ p.2)) = (ancImage p.1 D,
      treeOfHeights (saTimes c (ancImage p.1 D)) (OrientedRankedTree.rankedOfPair p) y) := by
  rw [saOf, ancOf_planarOf c p hD htie hN1, dummy_planarOf c p hD htie hN1,
    labelGen_eq_genOf _ p hy]
  rfl

/-! ### The density -/

variable (lam mu psi rho r : ℝ)

/-- The integrand on the side of `saMeasure`, for the ancestors `A` and the ranked tree `τ`, as a
function of the sampling times and the heights in order of rank: sampling times in `[0, h]`, valid
heights, the factors `saTaxa` and `saHeights`, and the function `F` at the tree. -/
noncomputable def saIntegrand (h : ℝ) (F : (ι → ℝ) × SATree ι → ℝ≥0∞) (A : Finset ι)
    (τ : RankedTree ι) (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) : ℝ≥0∞ :=
  (univ.pi fun _ : ι => Icc (0 : ℝ) h).indicator 1 z.1 *
    ((validHeights (saTimes z.1 A) τ).indicator 1 z.2 *
      (saTaxa lam mu psi rho r z.1 A * saHeights lam mu psi rho h A τ z.2 *
        F (z.1, (A, treeOfHeights (saTimes z.1 A) τ z.2))))

variable {lam mu psi rho r}

theorem tipWeight_mul_saTipFac (hp : BdsrParams lam mu psi rho r) {s : ℝ} :
    tipWeight rho psi s * ENNReal.ofReal (saTipFac lam mu psi rho r s)
      = ENNReal.ofReal (saTip lam mu psi rho r s) := by
  unfold tipWeight saTipFac saTip
  split_ifs with hs
  · rw [← ENNReal.ofReal_mul hp.rho_nonneg, hs, bdsG_zero]; congr 1; ring
  · rw [← ENNReal.ofReal_mul hp.psi_nonneg]; congr 1; ring

/-- **The planar density at a labelled tree with tied tips**: with the weights of the sampling
times of the other tips, it is the integrand of `saMeasure` at the ranked tree of the two
orderings, when the tied gaps are lower than the gaps on their left, and `0` otherwise. -/
theorem dens_planarOf_sa (hp : BdsrParams lam mu psi rho r) (c : ι → ℝ)
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {y : Fin (Fintype.card ι - 1) → ℝ} (hy : StrictMono y) {D : Finset ℕ}
    (hD : ∀ k ∈ D, k < Fintype.card ι - 1)
    (htie : ∀ k (hk : k < Fintype.card ι - 1), k ∈ D → c (p.1 ⟨k, by omega⟩) = y (p.2 ⟨k, hk⟩))
    (hN1 : ∀ i : Fin (Fintype.card ι - 1 + 1), (i : ℕ) ∉ D → ∀ j, c (p.1 i) ≠ y j)
    (hpar : GapsDown p D → ∀ k (hk : k < Fintype.card ι - 1), k ∈ D →
      parentRank (OrientedRankedTree.rankedOfPair p) (p.1 ⟨k, by omega⟩) = (p.2 ⟨k, hk⟩ : ℕ))
    (h : ℝ) (F : (ι → ℝ) × SATree ι → ℝ≥0∞) [Decidable (GapsDown p D)] :
    (∏ a, if a ∈ ancImage p.1 D then 1 else tipWeight rho psi (c a)) *
      (bdsrTreeDens lam mu psi rho r (Fintype.card ι - 1) D h (planarOf c p.1 (y ∘ p.2)) *
        F (tipsOf p.1 (planarOf c p.1 (y ∘ p.2)), saOf p.1 (planarOf c p.1 (y ∘ p.2))))
      = if GapsDown p D then 2 ^ (ancImage p.1 D).card *
          saIntegrand lam mu psi rho r h F (ancImage p.1 D)
            (OrientedRankedTree.rankedOfPair p) (c, y) else 0 := by
  set A := ancImage p.1 D with hA
  set τ := OrientedRankedTree.rankedOfPair p with hτ
  have hV := validSA_planarOf_iff c p hy hD htie hN1 h
  by_cases hgd : GapsDown p D
  swap
  · rw [ite_eq_right hgd, bdsrTreeDens_of_not_valid (fun hv => hgd (hV.1 hv).1), zero_mul, mul_zero]
  rw [ite_eq_left hgd, saIntegrand]
  by_cases hv : PlanarVec.ValidSA D h (planarOf c p.1 (y ∘ p.2))
  swap
  · rw [bdsrTreeDens_of_not_valid hv, zero_mul, mul_zero]
    by_cases h1 : c ∈ univ.pi fun _ : ι => Icc (0 : ℝ) h
    swap
    · rw [indicator_of_notMem h1, zero_mul, mul_zero]
    by_cases h3 : y ∈ validHeights (saTimes c A) τ
    swap
    · rw [indicator_of_notMem h3, zero_mul, mul_zero, mul_zero]
    have h2 : y ∉ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < h} ∩ posIncr _ := fun hy2 =>
      hv (hV.2 ⟨hgd, fun a => h1 a (mem_univ a), fun k => ⟨hy2.2.2 k, hy2.1 k⟩, h3⟩)
    rw [saHeights, indicator_of_notMem h2]
    simp
  obtain ⟨-, h1, h2, h3⟩ := hV.1 hv
  have hy2 : y ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < h} ∩ posIncr _ :=
    ⟨fun j => (h2 j).2, hy, fun j => (h2 j).1⟩
  rw [indicator_of_mem (show c ∈ univ.pi fun _ : ι => Icc (0 : ℝ) h from fun a _ => h1 a),
    indicator_of_mem h3, Pi.one_apply, Pi.one_apply, one_mul, one_mul, tipsOf_planarOf,
    saOf_planarOf c p hy hD htie hN1, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [bdsrTreeDens_of_valid hv, bdsrTreeProd, saHeights, indicator_of_mem hy2, saTaxa]
  set q := ENNReal.ofReal (psi * (1 - r) / 2) with hq
  have h2q : (2 : ℝ≥0∞) * q = ENNReal.ofReal (psi * (1 - r)) := by
    rw [hq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have e0 : 2 ^ A.card * (∏ a, if a ∈ A then q else 1)
      = ∏ a, if a ∈ A then ENNReal.ofReal (psi * (1 - r)) else 1 := by
    have : (2 : ℝ≥0∞) ^ A.card = ∏ a, if a ∈ A then (2 : ℝ≥0∞) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [this, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs
    · exact h2q
    · rw [one_mul]
  -- the gaps
  have hG : ∏ j : Fin (Fintype.card ι - 1), saGapF lam mu psi rho r D j
        ((h, planarOf c p.1 (y ∘ p.2)).2 (.inr j))
      = 2 ^ A.card * (∏ a, if a ∈ A then q else 1) *
        ∏ j : Fin (Fintype.card ι - 1), if j.val ∈ A.image (parentRank τ) then 1
          else ENNReal.ofReal (lam * bdsG lam mu psi rho (y j)) := by
    have e1 : 2 ^ A.card * (∏ a, if a ∈ A then q else 1)
        = ∏ j : Fin (Fintype.card ι - 1), if (j : ℕ) ∈ D then ENNReal.ofReal (psi * (1 - r))
          else 1 := by
      rw [e0, ← Equiv.prod_comp p.1 fun a => if a ∈ A then ENNReal.ofReal (psi * (1 - r)) else 1,
        Fin.prod_univ_castSucc]
      have hlast : ¬ ((Fin.last (Fintype.card ι - 1) : Fin (Fintype.card ι - 1 + 1)) : ℕ) ∈ D :=
        fun hmem => by have := hD _ hmem; simp at this
      simp only [hA, apply_mem_ancImage, hlast, ↓reduceIte, mul_one, Fin.val_castSucc]
    have e2 : (∏ j : Fin (Fintype.card ι - 1), if j.val ∈ A.image (parentRank τ) then 1
          else ENNReal.ofReal (lam * bdsG lam mu psi rho (y j)))
        = ∏ j : Fin (Fintype.card ι - 1), if (j : ℕ) ∈ D then 1
          else ENNReal.ofReal (lam * bdsG lam mu psi rho (y (p.2 j))) := by
      rw [← Equiv.prod_comp p.2 fun j : Fin (Fintype.card ι - 1) =>
        if j.val ∈ A.image (parentRank τ) then 1
          else ENNReal.ofReal (lam * bdsG lam mu psi rho (y j))]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hiff : (p.2 j : ℕ) ∈ A.image (parentRank τ) ↔ (j : ℕ) ∈ D := by
        rw [Finset.mem_image]
        constructor
        · rintro ⟨a, haA, hpa⟩
          have haD : (p.1.symm a : ℕ) ∈ D := mem_ancImage.1 haA
          have hk := hD _ haD
          have := hpar hgd _ hk haD
          rw [show (⟨(p.1.symm a : ℕ), by omega⟩ : Fin (Fintype.card ι - 1 + 1)) = p.1.symm a
            from Fin.ext rfl, Equiv.apply_symm_apply, hpa] at this
          have hj : j = ⟨(p.1.symm a : ℕ), hk⟩ := p.2.injective (Fin.ext this)
          rw [hj]; exact haD
        · intro hjD
          refine ⟨p.1 ⟨j, by omega⟩, apply_mem_ancImage.2 hjD, ?_⟩
          exact hpar hgd j j.isLt hjD
      exact if_congr hiff rfl rfl
    rw [e1, e2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [saGapF, planarOf, Function.comp_apply]
    split_ifs <;> simp
  -- the tips
  have hTip : (∏ a, if a ∈ A then 1 else tipWeight rho psi (c a)) *
      ∏ i : Fin (Fintype.card ι - 1 + 1), saTipF lam mu psi rho r D i
        ((h, planarOf c p.1 (y ∘ p.2)).2 (.inl i))
      = ∏ a, if a ∈ A then 1 else ENNReal.ofReal (saTip lam mu psi rho r (c a)) := by
    have e1 : (∏ i : Fin (Fintype.card ι - 1 + 1), saTipF lam mu psi rho r D i
        ((h, planarOf c p.1 (y ∘ p.2)).2 (.inl i)))
        = ∏ a, if a ∈ A then 1 else ENNReal.ofReal (saTipFac lam mu psi rho r (c a)) := by
      rw [← Equiv.prod_comp p.1 fun a => if a ∈ A then 1
        else ENNReal.ofReal (saTipFac lam mu psi rho r (c a))]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [saTipF, planarOf, hA, apply_mem_ancImage]
    rw [e1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs
    · rw [one_mul]
    · exact tipWeight_mul_saTipFac hp
  have hTaxa : (∏ i, if i ∈ A then q else ENNReal.ofReal (saTip lam mu psi rho r (c i)))
      = (∏ a, if a ∈ A then q else 1) *
        ∏ a, if a ∈ A then 1 else ENNReal.ofReal (saTip lam mu psi rho r (c a)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [hG, hTaxa, ← hTip]
  ring

end Pair

/-! ### The reference measure in labelled coordinates -/

/-- The integral of a product of functions of the coordinates, over a finite index type. -/
theorem lintegral_pi_prod_fintype {κ : Type*} [Fintype κ] (ν : κ → Measure ℝ)
    [∀ k, SigmaFinite (ν k)] (f : κ → ℝ → ℝ≥0∞) (hf : ∀ k, Measurable (f k)) :
    ∫⁻ x, ∏ k, f k (x k) ∂Measure.pi ν = ∏ k, ∫⁻ y, f k y ∂ν k := by
  classical
  set e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  rw [← (measurePreserving_piCongrLeft ν e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _), ← Equiv.prod_comp e fun k => ∫⁻ y, f k y ∂ν k,
    ← PointProcess.lintegral_pi_prod _ (fun i => ν (e i)) (fun i => f (e i)) fun i => hf (e i)]
  refine lintegral_congr fun t => ?_
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ => ℝ) e t i]

/-- **Independent coordinates with densities have the product density.** -/
theorem pi_withDensity_family {κ : Type*} [Fintype κ] (ν : κ → Measure ℝ) [∀ k, SigmaFinite (ν k)]
    {f : κ → ℝ → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) [∀ k, SigmaFinite ((ν k).withDensity (f k))] :
    Measure.pi (fun k => (ν k).withDensity (f k))
      = (Measure.pi ν).withDensity fun x => ∏ k, f k (x k) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_pi_prod_fintype _ _ hf]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

/-- The sampling times of a labelled planar tree with gaps `H` whose tips at the positions `D` are
tied: `d a`, or the gap on the right of the tip of `a`. -/
noncomputable def tiedTimes {m : ℕ} (e : Fin (m + 1) ≃ ι) (D : Finset ℕ) (d : ι → ℝ)
    (H : Fin m → ℝ) : ι → ℝ := fun a =>
  if (e.symm a : ℕ) ∈ D then (if h : (e.symm a : ℕ) < m then H ⟨e.symm a, h⟩ else 0) else d a

/-- The weight of the sampling time of `a`: `1` for a sampled ancestor, `tipWeight` otherwise. -/
noncomputable def saWeight (rho psi : ℝ) (A : Finset ι) (a : ι) (s : ℝ) : ℝ≥0∞ :=
  if a ∈ A then 1 else tipWeight rho psi s

theorem measurable_saWeight (rho psi : ℝ) (A : Finset ι) (a : ι) :
    Measurable (saWeight rho psi A a) := by
  unfold saWeight; split_ifs
  · exact measurable_const
  · exact measurable_tipWeight rho psi

theorem tipCoord_eq_withDensity (rho psi : ℝ) {m : ℕ} (e : Fin (m + 1) ≃ ι) (D : Finset ℕ)
    (i : Fin (m + 1)) : tipCoord rho psi D i
      = (saTipRef (ancImage e D) (e i)).withDensity (saWeight rho psi (ancImage e D) (e i)) := by
  unfold tipCoord saTipRef saWeight
  simp only [apply_mem_ancImage]
  split_ifs
  · exact (withDensity_one).symm
  · exact tipMeasure_eq_withDensity rho psi

/-- **The reference measure with sampled ancestors at `D`, in labelled coordinates**: the sampling
times of the taxa that are not ancestors from `bdsTipRef` with the weight `tipWeight`, the gaps
from Lebesgue measure, and the ancestors' times read off the gaps. -/
theorem lintegral_saVec (rho psi : ℝ) {m : ℕ} (e : Fin (m + 1) ≃ ι) (D : Finset ℕ)
    {G : PlanarVec m → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w, G w ∂saVec rho psi m D
      = ∫⁻ d, (∏ a, saWeight rho psi (ancImage e D) a (d a)) *
          (∫⁻ H : Fin m → ℝ, G (planarOf (tiedTimes e D d H) e H))
            ∂Measure.pi (saTipRef (ancImage e D)) := by
  set A := ancImage e D
  have hsf : ∀ a, SigmaFinite ((saTipRef A a).withDensity (saWeight rho psi A a)) := fun a => by
    rw [← e.apply_symm_apply a, ← tipCoord_eq_withDensity rho psi e D]; infer_instance
  have hw : Measurable fun d : ι → ℝ => ∏ a, saWeight rho psi A a (d a) :=
    Finset.measurable_prod _ fun a _ => (measurable_saWeight rho psi A a).comp (measurable_pi_apply a)
  have hGt := hG.comp (PlanarVec.measurable_tie m D)
  -- the integrand as a function of the sampling times by label
  set K : (ι → ℝ) → ℝ≥0∞ := fun d => ∫⁻ H : Fin m → ℝ, G (planarOf (tiedTimes e D d H) e H) with hK
  have hfam : (fun i : Fin (m + 1) => tipCoord rho psi D i)
      = fun i => (saTipRef A (e i)).withDensity (saWeight rho psi A (e i)) :=
    funext fun i => tipCoord_eq_withDensity rho psi e D i
  rw [saVec, lintegral_map hG (PlanarVec.measurable_tie m D), piVec]
  change ∫⁻ a, (G ∘ PlanarVec.tie D) a ∂_ = _
  rw [← (measurePreserving_sumPiEquivProdPi_symm (Sum.elim (fun i : Fin (m + 1) =>
      tipCoord rho psi D i) (fun _ : Fin m => (volume : Measure ℝ)))).lintegral_comp hGt,
    lintegral_prod (fun z => (G ∘ PlanarVec.tie D)
      ((MeasurableEquiv.sumPiEquivProdPi fun _ : PlanarIdx m => ℝ).symm z))
      (hGt.comp (MeasurableEquiv.measurable _)).aemeasurable]
  simp only [Sum.elim_inl, Sum.elim_inr]
  change _ = ∫⁻ d, ((fun d : ι → ℝ => ∏ a, saWeight rho psi A a (d a)) * K) d
    ∂Measure.pi (saTipRef A)
  rw [hfam, ← lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw
      (Filter.Eventually.of_forall fun t => ENNReal.prod_lt_top fun a _ => by
        unfold saWeight tipWeight; split_ifs <;> simp),
    ← pi_withDensity_family (saTipRef A) (measurable_saWeight rho psi A),
    ← (measurePreserving_piCongrLeft (fun a : ι => (saTipRef A a).withDensity
      (saWeight rho psi A a)) e).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun t => ?_
  have ht : ∀ i, MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e t (e i) = t i := fun i =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e t i
  simp only [hK]
  rw [← volume_pi]
  refine lintegral_congr fun H => congrArg G ?_
  funext x
  rcases x with i | j
  · simp only [PlanarVec.tie, planarOf, tiedTimes, Equiv.symm_apply_apply, ht, PlanarVec.gapH]
    rfl
  · rfl

/-! ### The integrand of `saMeasure` -/

section Integrand

variable [Nonempty ι] {lam mu psi rho r : ℝ}

theorem measurable_saTip : Measurable (saTip lam mu psi rho r) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_const.mul (measurable_const.add (measurable_const.mul measurable_bdsP0))).div
      measurable_bdsG')

theorem measurable_genOf_saTimes (A : Finset ι) (τ : RankedTree ι) :
    Measurable fun z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) =>
      genOf (saTimes z.1 A) τ z.2 := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  unfold genOf
  by_cases hab : a = b
  · simp only [hab, ite_true, saTimes]
    split_ifs
    · exact ((measurable_pi_apply b).comp measurable_fst).sub measurable_const
    · exact (measurable_pi_apply b).comp measurable_fst
  · simp only [hab, ite_false]
    by_cases hm : mergeRank τ.rankedClusters a b < Fintype.card ι - 1
    · simp only [hm, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_snd
    · simp only [hm, ↓reduceDIte]; exact measurable_const

theorem measurable_saIntegrand (h : ℝ) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F)
    (A : Finset ι) (τ : RankedTree ι) : Measurable (saIntegrand lam mu psi rho r h F A τ) := by
  have hg := measurable_genOf_saTimes A τ
  have hS : MeasurableSet {z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) |
      z.2 ∈ validHeights (saTimes z.1 A) τ} :=
    (hg (measurableSet_rankedOfGen_eq_some τ)).inter
      (measurableSet_eq_fun ((measurable_rankHeights _).comp hg) measurable_snd)
  have h1 : Measurable fun z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) =>
      (validHeights (saTimes z.1 A) τ).indicator (1 : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞) z.2 := by
    have : (fun z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) =>
        (validHeights (saTimes z.1 A) τ).indicator (1 : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞) z.2)
        = {z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) |
          z.2 ∈ validHeights (saTimes z.1 A) τ}.indicator 1 := by
      funext z; rfl
    rw [this]; exact measurable_one.indicator hS
  have h2 : Measurable fun z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ) =>
      saTaxa lam mu psi rho r z.1 A := by
    unfold saTaxa
    refine Finset.measurable_prod _ fun i _ => ?_
    split_ifs
    · exact measurable_const
    · exact ENNReal.measurable_ofReal.comp (measurable_saTip.comp
        ((measurable_pi_apply i).comp measurable_fst))
  unfold saIntegrand
  refine (((measurable_one.indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).comp
    measurable_fst).mul (h1.mul ((h2.mul ((measurable_saHeights A τ).comp measurable_snd)).mul
      (hF.comp (measurable_fst.prodMk (measurable_const.prodMk ?_))))))
  exact measurable_treeOfGen.comp hg

/-- The integrand vanishes off the positive increasing heights. -/
theorem saIntegrand_eq_zero (h : ℝ) (F : (ι → ℝ) × SATree ι → ℝ≥0∞) (A : Finset ι)
    (τ : RankedTree ι) {z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)}
    (hz : z.2 ∉ posIncr (Fintype.card ι - 1)) : saIntegrand lam mu psi rho r h F A τ z = 0 := by
  unfold saIntegrand saHeights
  rw [indicator_of_notMem (s := {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < h} ∩ posIncr _)
    fun hmem => hz hmem.2]
  simp

open Classical in
/-- **The integral against `saMeasure`**, ancestor set by ancestor set and ranked tree by ranked
tree. -/
theorem lintegral_saMeasure (h : ℝ) (d : ι → ℝ) {φ : SATree ι → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t, φ t ∂saMeasure lam mu psi rho r h d
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ∫⁻ x, (validHeights (saTimes d A) τ.1).indicator 1 x *
            (saTaxa lam mu psi rho r d A * saHeights lam mu psi rho h A τ.1 x *
              φ (A, treeOfHeights (saTimes d A) τ.1 x)) ∂saHeightMeasure d A τ.1
        else 0 := by
  have hd := measurable_saDens (lam := lam) (mu := mu) (psi := psi) (rho := rho) (rem := r)
    (T := h) d
  rw [saMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hφ, saRef, lintegral_sum_measure,
    tsum_fintype]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [lintegral_map (hd.mul hφ) measurable_prodMk_left, saFiberRef, lintegral_sum_measure,
    tsum_fintype]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs with hτ
  · rw [lintegral_map (f := fun a => (saDens lam mu psi rho r h d * φ) (A, a))
        ((hd.mul hφ).comp measurable_prodMk_left) (measurable_treeOfHeights _ τ.1),
      ← lintegral_indicator (measurableSet_validHeights _ τ.1)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ validHeights (saTimes d A) τ.1
    · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, one_mul, Pi.mul_apply, saDens]
      simp only
      rw [rankTreeDens_treeOfHeights
        (g := fun τ x => saTaxa lam mu psi rho r d A * saHeights lam mu psi rho h A τ x) τ hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  · simp

end Integrand

/-! ### The labelled law -/

section Main

variable [Nonempty ι] {lam mu psi rho r : ℝ}

theorem ancLeft_ancImage_iff
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {D : Finset ℕ} (hD : ∀ k ∈ D, k < Fintype.card ι - 1) :
    OrientedRankedTree.AncLeft p (ancImage p.1 D) ↔ GapsDown p D := by
  constructor
  · intro hA k hkD hk hk0
    obtain ⟨hi, h2⟩ := hA ⟨k, by omega⟩ (apply_mem_ancImage.2 hkD)
    exact h2 hk0
  · intro hgd i hiA
    have hiD := apply_mem_ancImage.1 hiA
    exact ⟨hD _ hiD, fun h0 => hgd _ hiD (hD _ hiD) h0⟩

theorem card_le_of_fitsAncestors {τ : RankedTree ι} {A : Finset ι} (hfit : FitsAncestors τ A) :
    A.card ≤ Fintype.card ι - 1 := by
  have := Finset.card_le_card_of_injOn (s := A) (t := Finset.range (Fintype.card ι - 1))
    (parentRank τ) (fun a ha => Finset.mem_range.2 (hfit.1 a ha)) hfit.2
  simpa using this

open Classical in
/-- **One ordering of the gaps, at increasing heights without ties**: for the labelling `p.1`, the
positions `D` of the tied tips and the order `p.2` of the gaps, the planar density with the
weights of the sampling times is the integrand of `saMeasure` at the ranked tree of `p`, with the
ancestors' times read off the heights, when every tied tip is a left child, and `0` otherwise. -/
theorem planarOf_sa_pointwise (hp : BdsrParams lam mu psi rho r) (h : ℝ)
    (F : (ι → ℝ) × SATree ι → ℝ≥0∞)
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {D : Finset ℕ} (hD : ∀ k ∈ D, k < Fintype.card ι - 1) (d : ι → ℝ)
    {y : Fin (Fintype.card ι - 1) → ℝ} (hmono : StrictMono y) (hy : ∀ a k, d a ≠ y k) :
    (∏ a, saWeight rho psi (ancImage p.1 D) a (d a)) *
        (bdsrTreeDens lam mu psi rho r (Fintype.card ι - 1) D h
            (planarOf (tiedTimes p.1 D d (y ∘ p.2)) p.1 (y ∘ p.2)) *
          F (tipsOf p.1 (planarOf (tiedTimes p.1 D d (y ∘ p.2)) p.1 (y ∘ p.2)),
            saOf p.1 (planarOf (tiedTimes p.1 D d (y ∘ p.2)) p.1 (y ∘ p.2))))
      = if OrientedRankedTree.AncLeft p (ancImage p.1 D) then
          2 ^ (ancImage p.1 D).card * saIntegrand lam mu psi rho r h F (ancImage p.1 D)
            (OrientedRankedTree.rankedOfPair p)
            (saSubst (OrientedRankedTree.rankedOfPair p) (ancImage p.1 D) d y, y) else 0 := by
  set A := ancImage p.1 D with hA
  set τ := OrientedRankedTree.rankedOfPair p with hτ
  set c := tiedTimes p.1 D d (y ∘ p.2) with hc
  have htie : ∀ k (hk : k < Fintype.card ι - 1), k ∈ D →
      c (p.1 ⟨k, by omega⟩) = y (p.2 ⟨k, hk⟩) := fun k hk hkD => by
    simp only [hc, tiedTimes, Equiv.symm_apply_apply, hkD, hk, ↓reduceIte, ↓reduceDIte,
      Function.comp_apply]
  have hcd : ∀ a, a ∉ A → c a = d a := fun a ha => by
    have : ¬ (p.1.symm a : ℕ) ∈ D := fun hmem => ha (mem_ancImage.2 hmem)
    simp only [hc, tiedTimes, this, ↓reduceIte]
  have hN1 : ∀ i : Fin (Fintype.card ι - 1 + 1), (i : ℕ) ∉ D → ∀ j, c (p.1 i) ≠ y j :=
    fun i hi j => by
      rw [hcd _ fun hmem => hi (apply_mem_ancImage.1 hmem)]; exact hy _ _
  have hpar : GapsDown p D → ∀ k (hk : k < Fintype.card ι - 1), k ∈ D →
      parentRank τ (p.1 ⟨k, by omega⟩) = (p.2 ⟨k, hk⟩ : ℕ) := fun hgd k hk hkD =>
    OrientedRankedTree.parentRank_rankedOfPair p (i := ⟨k, by omega⟩) hk
      fun h0 => hgd k hkD hk h0
  have hW : (∏ a, saWeight rho psi A a (d a))
      = ∏ a, if a ∈ A then 1 else tipWeight rho psi (c a) := by
    refine Finset.prod_congr rfl fun a _ => ?_
    unfold saWeight
    split_ifs with ha
    · rfl
    · rw [hcd a ha]
  rw [hW, dens_planarOf_sa hp c p hmono hD htie hN1 hpar h F]
  by_cases hgd : GapsDown p D
  · have hcs : c = saSubst τ A d y := by
      funext a
      by_cases ha : (p.1.symm a : ℕ) ∈ D
      · have hk := hD _ ha
        have haA : a ∈ A := mem_ancImage.2 ha
        have hpr := hpar hgd _ hk ha
        rw [show (⟨(p.1.symm a : ℕ), by omega⟩ : Fin (Fintype.card ι - 1 + 1)) = p.1.symm a
          from Fin.ext rfl, Equiv.apply_symm_apply] at hpr
        have hlt : parentRank τ a < Fintype.card ι - 1 := by rw [hpr]; exact (p.2 _).isLt
        have h1 : c a = y (p.2 ⟨(p.1.symm a : ℕ), hk⟩) := by
          simp only [hc, tiedTimes, ha, hk, ↓reduceIte, ↓reduceDIte, Function.comp_apply]
        have h2 : saSubst τ A d y a = y ⟨parentRank τ a, hlt⟩ := by
          simp only [saSubst, haA, hlt, and_self, ↓reduceDIte]
        rw [h1, h2]
        exact congrArg y (Fin.ext hpr.symm)
      · have haA : a ∉ A := fun hmem => ha (mem_ancImage.1 hmem)
        rw [hcd a haA]
        simp only [saSubst, haA, false_and, ↓reduceDIte]
    have hAL : OrientedRankedTree.AncLeft p A := (ancLeft_ancImage_iff p hD).2 hgd
    simp only [hgd, hAL, ↓reduceIte, hcs]
    rfl
  · have hna : ¬ OrientedRankedTree.AncLeft p A := fun hA' => hgd ((ancLeft_ancImage_iff p hD).1 hA')
    simp only [hgd, hna, ↓reduceIte]

open Classical in
/-- **One ordering of the gaps**: for the labelling `p.1`, the positions `D` of the tied tips and
the order `p.2` of the gaps, the planar density with the weights of the sampling times is the
integrand of `saMeasure` at the ranked tree of `p`, with the ancestors' times read off the heights,
when every tied tip is a left child, and `0` otherwise. -/
theorem lintegral_strictMono_planarOf_sa (hp : BdsrParams lam mu psi rho r) (h : ℝ)
    (F : (ι → ℝ) × SATree ι → ℝ≥0∞)
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {D : Finset ℕ} (hD : ∀ k ∈ D, k < Fintype.card ι - 1) (d : ι → ℝ) :
    ∫⁻ y in {y : Fin (Fintype.card ι - 1) → ℝ | StrictMono y},
        (∏ a, saWeight rho psi (ancImage p.1 D) a (d a)) *
          (bdsrTreeDens lam mu psi rho r (Fintype.card ι - 1) D h
              (planarOf (tiedTimes p.1 D d (y ∘ p.2)) p.1 (y ∘ p.2)) *
            F (tipsOf p.1 (planarOf (tiedTimes p.1 D d (y ∘ p.2)) p.1 (y ∘ p.2)),
              saOf p.1 (planarOf (tiedTimes p.1 D d (y ∘ p.2)) p.1 (y ∘ p.2))))
      = ∫⁻ y, if OrientedRankedTree.AncLeft p (ancImage p.1 D) then
          2 ^ (ancImage p.1 D).card * saIntegrand lam mu psi rho r h F (ancImage p.1 D)
            (OrientedRankedTree.rankedOfPair p)
            (saSubst (OrientedRankedTree.rankedOfPair p) (ancImage p.1 D) d y, y) else 0 := by
  set A := ancImage p.1 D with hA
  set τ := OrientedRankedTree.rankedOfPair p with hτ
  have hties : ∀ᵐ y ∂(volume : Measure (Fin (Fintype.card ι - 1) → ℝ)), ∀ a k, d a ≠ y k := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro k
    rw [volume_pi]
    filter_upwards [Measure.ae_eval_ne (μ := fun _ : Fin (Fintype.card ι - 1) =>
      (volume : Measure ℝ)) k (d a)] with y hy
    exact fun h => hy h.symm
  have hR : ∀ g : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞, (∀ y, ¬ StrictMono y → g y = 0) →
      ∫⁻ y, g y = ∫⁻ y in {y : Fin (Fintype.card ι - 1) → ℝ | StrictMono y}, g y := by
    intro g hg
    rw [← lintegral_indicator PointProcess.measurableSet_strictMono]
    refine lintegral_congr fun y => ?_
    by_cases hy : StrictMono y
    · rw [indicator_of_mem (show y ∈ {y : Fin (Fintype.card ι - 1) → ℝ | StrictMono y} from hy)]
    · rw [indicator_of_notMem (show y ∉ {y : Fin (Fintype.card ι - 1) → ℝ | StrictMono y} from hy),
        hg y hy]
  rw [hR _ fun y hy => by
    rw [saIntegrand_eq_zero h F A τ (z := (saSubst τ A d y, y)) fun hmem => hy hmem.1]; simp]
  refine setLIntegral_congr_fun_ae PointProcess.measurableSet_strictMono ?_
  filter_upwards [hties] with y hy hmono
  exact planarOf_sa_pointwise hp h F p hD d hmono hy

theorem ancImage_injOn {m : ℕ} (e : Fin (m + 1) ≃ ι) {D D' : Finset ℕ} (hD : ∀ k ∈ D, k < m)
    (hD' : ∀ k ∈ D', k < m) (h : ancImage e D = ancImage e D') : D = D' := by
  ext k
  by_cases hk : k < m
  · have := congrArg (fun A => e ⟨k, by omega⟩ ∈ A) h
    simpa only [apply_mem_ancImage, eq_iff_iff] using this
  · exact ⟨fun hk' => absurd (hD _ hk') hk, fun hk' => absurd (hD' _ hk') hk⟩

theorem measurable_lintegral_saIntegrand_saFill (h : ℝ) {F : (ι → ℝ) × SATree ι → ℝ≥0∞}
    (hF : Measurable F) (A : Finset ι) (τ : RankedTree ι) :
    Measurable fun d : ι → ℝ => ∫⁻ x, saIntegrand lam mu psi rho r h F A τ (d, saFill τ A A d x)
      ∂Measure.pi (saHeightRef τ A) :=
  Measurable.lintegral_prod_right' ((measurable_saIntegrand h hF A τ).comp
    (measurable_fst.prodMk (measurable_saFill τ A A)))

open Classical in
/-- **The labelled reconstructed tree of the forward process with removal probability `r`.**
Label the `n` samples of the reconstructed tree from a lineage at height `h` in every possible
way, by a bijection `e` from left-to-right positions to labels. Summed over labellings, the law of
the sampling times and the labelled sampled-ancestor tree is `2 ^ (n - 1)` times the law with
sampling times from `bdsTipRef` in `[0, h]` and the tree from `saMeasure` with origin `h`: so
`saDens` is the density of the forward process. A sampled ancestor is not a branching and has no
orientation, which is the factor `1/2` of an ancestor in `saTaxa`: a tree with `|A|` ancestors has
`2 ^ (n - 1 - |A|)` orientations. Dividing by `n!`, a uniformly random labelling has the law
`2 ^ (n - 1) / n!` times that. -/
theorem bdsrLaw_labelled (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    {h : ℝ} (hh : 0 ≤ h) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
        ∫⁻ a in {a : Planar | a.count = Fintype.card ι - 1 + 1},
          F (tipsOf e (Planar.rt _ a), saOf e (Planar.rt _ a)) ∂bdsrLaw hp h
      = 2 ^ (Fintype.card ι - 1) * ∫⁻ d in univ.pi fun _ => Icc 0 h,
          ∫⁻ t, F (d, t) ∂saMeasure lam mu psi rho r h d ∂Measure.pi fun _ : ι => bdsTipRef := by
  set m := Fintype.card ι - 1 with hm
  have hn : Fintype.card ι = m + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  have hJ : ∀ (A : Finset ι) (τ : RankedTree ι), Measurable (saIntegrand lam mu psi rho r h F A τ) :=
    fun A τ => measurable_saIntegrand h hF A τ
  have hJs : ∀ (A : Finset ι) (τ : RankedTree ι),
      Measurable fun z : (ι → ℝ) × (Fin m → ℝ) =>
        saIntegrand lam mu psi rho r h F A τ (saSubst τ A z.1 z.2, z.2) :=
    fun A τ => (hJ A τ).comp ((measurable_saSubst τ A).prodMk measurable_snd)
  -- the integral for the ancestors `A` and the ranked tree `τ`
  set Q : Finset ι → RankedTree ι → ℝ≥0∞ := fun A τ =>
    ∫⁻ d, (∫⁻ y : Fin m → ℝ, saIntegrand lam mu psi rho r h F A τ (saSubst τ A d y, y))
      ∂Measure.pi (saTipRef A) with hQ
  have hswap : ∀ (A : Finset ι) (τ : RankedTree ι), FitsAncestors τ A →
      Q A τ = ∫⁻ d, ∫⁻ x, saIntegrand lam mu psi rho r h F A τ (d, x) ∂saHeightMeasure d A τ
        ∂Measure.pi (fun _ : ι => bdsTipRef) := fun A τ hfit =>
    (lintegral_saHeightMeasure_swap τ A hfit (hJ A τ) fun d x ⟨j, hj⟩ =>
      saIntegrand_eq_zero h F A τ (z := (d, x)) fun hmem => absurd (hmem.2 j) (not_lt.2 hj)).symm
  have h2top : ∀ k : ℕ, (2 : ℝ≥0∞) ^ k ≠ ∞ := fun k => ENNReal.pow_ne_top (by norm_num)
  -- one labelling and one set of positions
  have hΦ : ∀ e : Fin (m + 1) ≃ ι, Measurable fun w : PlanarVec m =>
      F (tipsOf e w, saOf e w) := fun e =>
    hF.comp ((measurable_tipsOf e).prodMk (measurable_saOf e))
  have hstep : ∀ (e : Fin (m + 1) ≃ ι), ∀ D ∈ (Finset.range m).powerset,
      ∫⁻ w, F (tipsOf e w, saOf e w)
          ∂(saVec rho psi m D).withDensity (bdsrTreeDens lam mu psi rho r m D h)
        = ∑ π : Fin m ≃ Fin m, if OrientedRankedTree.AncLeft (e, π) (ancImage e D) then
            2 ^ (ancImage e D).card * Q (ancImage e D) (OrientedRankedTree.rankedOfPair (e, π))
          else 0 := by
    intro e D hDmem
    have hD : ∀ k ∈ D, k < m := fun k hk => Finset.mem_range.1 (Finset.mem_powerset.1 hDmem hk)
    have hDh := measurable_bdsrTreeDens_right lam mu psi rho r m D h
    rw [lintegral_withDensity_eq_lintegral_mul _ hDh (hΦ e),
      lintegral_saVec rho psi e D (hDh.mul (hΦ e))]
    have hpt : ∀ d : ι → ℝ, (∏ a, saWeight rho psi (ancImage e D) a (d a)) *
        (∫⁻ H : Fin m → ℝ, (bdsrTreeDens lam mu psi rho r m D h *
          fun w => F (tipsOf e w, saOf e w)) (planarOf (tiedTimes e D d H) e H))
        = ∑ π : Fin m ≃ Fin m, ∫⁻ y, if OrientedRankedTree.AncLeft (e, π) (ancImage e D) then
            2 ^ (ancImage e D).card * saIntegrand lam mu psi rho r h F (ancImage e D)
              (OrientedRankedTree.rankedOfPair (e, π))
              (saSubst (OrientedRankedTree.rankedOfPair (e, π)) (ancImage e D) d y, y)
          else 0 := by
      intro d
      have hWtop : (∏ a, saWeight rho psi (ancImage e D) a (d a)) ≠ ∞ :=
        ENNReal.prod_ne_top fun a _ => by unfold saWeight tipWeight; split_ifs <;> simp
      rw [lintegral_eq_sum_strictMono, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← lintegral_const_mul' _ _ hWtop]
      exact lintegral_strictMono_planarOf_sa hp h F (e, π) hD d
    rw [lintegral_congr hpt, lintegral_finsetSum]
    · refine Finset.sum_congr rfl fun π _ => ?_
      split_ifs with hA
      · rw [hQ]
        simp only
        rw [← lintegral_const_mul' _ _ (h2top _)]
        refine lintegral_congr fun d => ?_
        rw [lintegral_const_mul' _ _ (h2top _)]
      · simp
    · intro π _
      split_ifs with hA
      · exact Measurable.lintegral_prod_right' (measurable_const.mul (hJs _ _))
      · simp
  -- from the positions to the sets of ancestors
  set Θ : (Fin (m + 1) ≃ ι) → Finset ι → ℝ≥0∞ := fun e A =>
    ∑ π : Fin m ≃ Fin m, if OrientedRankedTree.AncLeft (e, π) A then
      2 ^ A.card * Q A (OrientedRankedTree.rankedOfPair (e, π)) else 0 with hΘ
  have hre : ∀ e : Fin (m + 1) ≃ ι,
      ∑ D ∈ (Finset.range m).powerset, Θ e (ancImage e D) = ∑ A : Finset ι, Θ e A := by
    intro e
    rw [← Finset.sum_image (f := fun A => Θ e A) (g := fun D => ancImage e D)
      (s := (Finset.range m).powerset) fun D hD D' hD' hDD' => ancImage_injOn e
        (fun k hk => Finset.mem_range.1 (Finset.mem_powerset.1 hD hk))
        (fun k hk => Finset.mem_range.1 (Finset.mem_powerset.1 hD' hk)) hDD']
    refine Finset.sum_subset (Finset.subset_univ _) fun A _ hA => ?_
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [ite_eq_right_iff]
    intro hAL
    exfalso
    apply hA
    refine Finset.mem_image.2 ⟨A.image fun a => (e.symm a : ℕ), ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨hi, -⟩ := hAL (e.symm a) (by simpa using ha)
      exact Finset.mem_range.2 hi
    · ext a
      rw [mem_ancImage, Finset.mem_image]
      constructor
      · rintro ⟨b, hb, hba⟩
        rwa [← e.symm.injective (Fin.ext hba)]
      · intro ha; exact ⟨a, ha, rfl⟩
  have hL : ∀ e : Fin (m + 1) ≃ ι, ∫⁻ a in {a : Planar | a.count = m + 1},
      F (tipsOf e (Planar.rt m a), saOf e (Planar.rt m a)) ∂bdsrLaw hp h = ∑ A : Finset ι, Θ e A := by
    intro e
    rw [← hre e, ← lintegral_map (hΦ e) (Planar.measurable_rt m), bdsrLaw_tree hp hl hpsi m hh,
      bdsrTreeMeasure, lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun D hD => hstep e D hD
  rw [Finset.sum_congr rfl fun e _ => hL e, Finset.sum_comm]
  -- the right-hand side
  have hR : ∀ d : ι → ℝ, (univ.pi fun _ : ι => Icc (0 : ℝ) h).indicator
      (fun d => ∫⁻ t, F (d, t) ∂saMeasure lam mu psi rho r h d) d
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ∫⁻ x, saIntegrand lam mu psi rho r h F A τ.1 (d, saFill τ.1 A A d x)
            ∂Measure.pi (saHeightRef τ.1 A) else 0 := by
    intro d
    have e1 : ∀ (A : Finset ι) (τ : RankedTree ι),
        ∫⁻ x, saIntegrand lam mu psi rho r h F A τ (d, saFill τ A A d x)
            ∂Measure.pi (saHeightRef τ A)
          = ∫⁻ x, saIntegrand lam mu psi rho r h F A τ (d, x) ∂saHeightMeasure d A τ :=
      fun A τ => (lintegral_saHeightMeasure_eq τ A d
        (F := fun x => saIntegrand lam mu psi rho r h F A τ (d, x))
        ((hJ A τ).comp measurable_prodMk_left)).symm
    simp only [e1]
    by_cases hd : d ∈ univ.pi fun _ : ι => Icc (0 : ℝ) h
    · rw [indicator_of_mem hd, lintegral_saMeasure h d (φ := fun t => F (d, t))
        (hF.comp measurable_prodMk_left)]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun τ _ => ?_
      split_ifs
      · refine lintegral_congr fun x => ?_
        rw [saIntegrand, indicator_of_mem hd, Pi.one_apply, one_mul]
      · rfl
    · rw [indicator_of_notMem hd]
      symm
      refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun τ _ => ?_
      split_ifs
      · rw [← lintegral_zero]
        refine lintegral_congr fun x => ?_
        rw [saIntegrand, indicator_of_notMem hd, zero_mul]
      · rfl
  rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
    lintegral_congr hR, lintegral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [lintegral_finsetSum, Finset.mul_sum]
    · have hG := OrientedRankedTree.sum_rankedOfPair_ancLeft hn A
        (fun τ => 2 ^ A.card * Q A τ)
      rw [← Fintype.sum_prod_type' (fun (e : Fin (m + 1) ≃ ι) (π : Fin m ≃ Fin m) =>
        if OrientedRankedTree.AncLeft (e, π) A then
          2 ^ A.card * Q A (OrientedRankedTree.rankedOfPair (e, π)) else 0)]
      rw [hG]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs with hfit
      · have hc := card_le_of_fitsAncestors hfit
        have e2 : ∫⁻ d, ∫⁻ x, saIntegrand lam mu psi rho r h F A τ.1 (d, saFill τ.1 A A d x)
            ∂Measure.pi (saHeightRef τ.1 A) ∂Measure.pi (fun _ : ι => bdsTipRef) = Q A τ.1 := by
          rw [hswap A τ.1 hfit]
          refine lintegral_congr fun d => ?_
          exact (lintegral_saHeightMeasure_eq τ.1 A d
            (F := fun x => saIntegrand lam mu psi rho r h F A τ.1 (d, x))
            ((hJ A τ.1).comp measurable_prodMk_left)).symm
        rw [e2, nsmul_eq_mul, ← mul_assoc]
        congr 1
        push_cast
        rw [← pow_add, Nat.sub_add_cancel hc]
      · simp
    · intro τ _
      split_ifs
      · exact measurable_lintegral_saIntegrand_saFill h hF A τ.1
      · exact measurable_const
  · intro A _
    refine Finset.measurable_sum _ fun τ _ => ?_
    split_ifs
    · exact measurable_lintegral_saIntegrand_saFill h hF A τ.1
    · exact measurable_const

end Main

/-! ### The conditional law given the sampling times -/

section Conditional

variable [Nonempty ι] {lam mu psi rho r : ℝ}

/-- The sampling times and the labelled sampled-ancestor tree of a planar outcome, with the tip at
position `i` labelled `e i`. -/
noncomputable def saLabelledOf {m : ℕ} (e : Fin (m + 1) ≃ ι) (a : Planar) : (ι → ℝ) × SATree ι :=
  (tipsOf e (Planar.rt m a), saOf e (Planar.rt m a))

theorem measurable_saLabelledOf {m : ℕ} (e : Fin (m + 1) ≃ ι) : Measurable (saLabelledOf e) :=
  ((measurable_tipsOf e).comp (Planar.measurable_rt m)).prodMk
    ((measurable_saOf e).comp (Planar.measurable_rt m))

/-- **The law of the sampling times and the labelled sampled-ancestor tree** from a lineage at
height `h`, with removal probability `r`, on the event that it leaves `n = card ι` samples,
labelled uniformly at random. -/
noncomputable def bdsrLabelled (hp : BdsrParams lam mu psi rho r) (h : ℝ) :
    Measure ((ι → ℝ) × SATree ι) :=
  ((Fintype.card ι).factorial : ℝ≥0∞)⁻¹ •
    ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
      ((bdsrLaw hp h).restrict {a : Planar | a.count = Fintype.card ι - 1 + 1}).map
        (saLabelledOf e)

/-- **`saDens` is the density of the forward process**: integrals against the law of the sampling
times and the labelled sampled-ancestor tree are `2 ^ (n - 1) / n!` times integrals of `saMeasure`
against the sampling times. -/
theorem lintegral_bdsrLabelled (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    {h : ℝ} (hh : 0 ≤ h) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂bdsrLabelled hp h
      = orientConst ι * ∫⁻ d in univ.pi fun _ => Icc 0 h,
          ∫⁻ t, F (d, t) ∂saMeasure lam mu psi rho r h d ∂Measure.pi fun _ : ι => bdsTipRef := by
  rw [bdsrLabelled, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_map hF (measurable_saLabelledOf _), saLabelledOf]
  rw [bdsrLaw_labelled hp hl hpsi hh hF, orientConst, smul_eq_mul, ← mul_assoc, div_eq_mul_inv,
    mul_comm (2 ^ _ : ℝ≥0∞)]

/-- Integrating against `saMeasure` is integrating against `saPrior` times the total mass. -/
theorem lintegral_saMeasure_eq_mul (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) (T : ℝ) (d : ι → ℝ) (φ : SATree ι → ℝ≥0∞) :
    ∫⁻ t, φ t ∂saMeasure lam mu psi rho r T d
      = saMeasure lam mu psi rho r T d univ * ∫⁻ t, φ t ∂saPrior lam mu psi rho r T d := by
  rw [saPrior, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
  by_cases h0 : saMeasure lam mu psi rho r T d univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h0]; simp
  · rw [ENNReal.mul_inv_cancel h0 (saMeasure_lt_top hl hc1 hc2 d).ne, one_mul]

/-- **The sampled-ancestor prior is the conditional law of the tree given the sampling times.**
From a lineage at height `h`, with `n` samples labelled uniformly at random, the sampling times
have density `2 ^ (n - 1) / n! · Z(d)` on `[0, h]ⁿ` with respect to `δ₀ + Leb` on each, with
`Z(d)` the mass of `saMeasure` for the sampling times `d`; given `d`, the sampled-ancestor tree
has the law `saPrior d`. -/
theorem lintegral_bdsrLabelled_eq_saPrior (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {h : ℝ}
    (hh : 0 ≤ h) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂bdsrLabelled hp h
      = ∫⁻ d in univ.pi fun _ => Icc 0 h,
          orientConst ι * saMeasure lam mu psi rho r h d univ *
            ∫⁻ t, F (d, t) ∂saPrior lam mu psi rho r h d ∂Measure.pi fun _ : ι => bdsTipRef := by
  rw [lintegral_bdsrLabelled hp hl hpsi hh hF, ← lintegral_const_mul' _ _ ?_]
  · refine lintegral_congr fun d => ?_
    rw [lintegral_saMeasure_eq_mul hl hc1 hc2, mul_assoc]
  · rw [orientConst]
    exact ENNReal.div_ne_top (by simp) (by simp [Nat.factorial_ne_zero])

/-- The labelled law has the mass of the event of `n` samples: labelling loses nothing. -/
theorem bdsrLabelled_univ (hp : BdsrParams lam mu psi rho r) (h : ℝ) :
    bdsrLabelled (ι := ι) hp h univ = bdsrLaw hp h {a : Planar | a.count = Fintype.card ι} := by
  have hn : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  have hcard : Fintype.card (Fin (Fintype.card ι) ≃ ι) = (Fintype.card ι).factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp)), Fintype.card_fin]
  rw [bdsrLabelled, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.map_apply (measurable_saLabelledOf _) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    smul_eq_mul, hn]
  rw [hcard, ← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp),
    one_mul]

/-- **The probability of `n` samples is the integral of the mass of `saMeasure`**: from a lineage
at height `h`, it is `2 ^ (n - 1) / n!` times the integral of `saMeasure d univ` over sampling
times `d` in `[0, h]ⁿ` against `δ₀ + Leb` on each. -/
theorem bdsrLaw_count_eq (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    {h : ℝ} (hh : 0 ≤ h) :
    bdsrLaw hp h {a : Planar | a.count = Fintype.card ι}
      = orientConst ι * ∫⁻ d : ι → ℝ in univ.pi fun _ => Icc 0 h,
          saMeasure lam mu psi rho r h d univ ∂Measure.pi fun _ => bdsTipRef := by
  rw [← bdsrLabelled_univ hp h, ← lintegral_one,
    lintegral_bdsrLabelled hp hl hpsi hh (F := fun _ => (1 : ℝ≥0∞)) measurable_const]
  simp

end Conditional

end PhyloLean
