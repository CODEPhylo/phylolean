import PhyloLean.BirthDeath.Forward.Orient
import PhyloLean.BirthDeath.Sampling
import PhyloLean.PointProcess.Density

/-!
# The labelled reconstructed tree

The density of the reconstructed tree of the forward process (`EdgeSolution.bdsLaw_tree`) is planar: tips in
left-to-right order, with the gaps between neighbours. Labelling the tips turns a planar tree into a
time-tree. Two tips meet at the largest gap between them, so with the gaps in order of rank `y`
and the rank of the gap at position `k` given by `π k`, the labelled matrix is the matrix of the
ranked tree `rankedOfPair (e, π)` with heights `y` (`labelGen_eq_genOf`). Its validity and its
density split into the tip factors and the factors of the origin and the nodes of that ranked tree
(`valid_planarOf_iff`, `edgeTreeDens_planarOf`). Sorting the gaps (`lintegral_eq_sum_strictMono`)
and counting `2 ^ (n - 1)` orientations for each ranked tree (`sum_rankedOfPair`) gives
the labelled law for any solution `g` of its equation (`EdgeSolution`); with Stadler's it is
`bdsMeasure`.

| Object | Meaning |
|---|---|
| `labelGen e w` | the matrix of the planar tree `w` with the tip at position `i` labelled `e i` |
| `tipsOf e w` | its sampling times, by label |
| `bdsTipRef` | `δ₀ + Leb` on `(0, ∞)`, the reference measure of a sampling time |
| `tipWeight` | `ρ` at the present and `ψ` in the past, so that `tipMeasure = bdsTipRef` with density `tipWeight` |

| Theorem | Statement |
|---|---|
| `lintegral_eq_sum_strictMono` | an integral over `ℝⁿ` is a sum over orders `σ` of integrals over increasing `y` at `y ∘ σ` |
| `labelGen_eq_genOf` | **the matrix of a labelled planar tree is the matrix of its ranked tree with the gaps in order of rank** |
| `valid_planarOf_iff` | a planar tree is valid exactly when its tips are in `[0, h]` and its heights in `(0, h)` are valid for the ranked tree, away from ties |
| `sum_lintegral_planarOf_edge` | for fixed sampling times, the sum over labellings is `2 ^ (n - 1)` times a sum over ranked trees |
| `lintegral_bdsMeasure` | the integral against `bdsMeasure`, ranked tree by ranked tree |
| `EdgeSolution.bdsLaw_labelled` | **summed over labellings, the law of the sampling times and the labelled tree**, for any solution `g` |
| `bdsLaw_labelled` | **with Stadler's closed form: summed over labellings, the law of the sampling times and the labelled tree is `2 ^ (n - 1)` times `bdsMeasure` integrated against the sampling times** |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### Sorting Lebesgue measure -/

section Sorting

open PointProcess

/-- **Lebesgue measure, sorted**: an integral over `ℝⁿ` is the sum, over the orders `σ` of the
coordinates, of the integral over the increasing vectors `y` of the integrand at `y ∘ σ`. -/
theorem lintegral_eq_sum_strictMono {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ H, f H = ∑ σ : Equiv.Perm (Fin n), ∫⁻ y in {y : Fin n → ℝ | StrictMono y}, f (y ∘ σ) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun σ : Equiv.Perm (Fin n) =>
      {H : Fin n → ℝ | OrderedAs σ H}) := fun σ σ' hne =>
    Set.disjoint_left.2 fun H h h' => hne (orderedAs_unique h h')
  have hall : ∀ᵐ H ∂(volume : Measure (Fin n → ℝ)),
      H ∈ ⋃ σ : Equiv.Perm (Fin n), {H : Fin n → ℝ | OrderedAs σ H} := by
    rw [volume_pi]
    filter_upwards [ae_injective_pi (K := Fin n) volume] with H hH
    obtain ⟨σ, hσ⟩ := exists_orderedAs hH
    exact Set.mem_iUnion.2 ⟨σ, hσ⟩
  have hU : (⋃ σ : Equiv.Perm (Fin n), {H : Fin n → ℝ | OrderedAs σ H}) =ᵐ[volume]
      (univ : Set (Fin n → ℝ)) := Filter.eventuallyEqSet_univ.2 hall
  rw [← setLIntegral_univ, ← setLIntegral_congr hU,
    lintegral_iUnion measurableSet_orderedAs hdisj, tsum_fintype]
  refine Finset.sum_congr rfl fun σ _ => ?_
  set Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ
  have hpre : {H : Fin n → ℝ | OrderedAs σ H} = Φ ⁻¹' {y | StrictMono y} := by
    ext H; exact orderedAs_iff_strictMono σ H
  have hcomp : ∀ H, Φ H ∘ σ = H := fun H => by
    funext k
    simp only [Function.comp_apply, Φ, piCongrLeft_apply_eq, Equiv.symm_apply_apply]
  rw [hpre, ← (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ).setLIntegral_comp_preimage_emb
    Φ.measurableEmbedding (fun y => f (y ∘ σ))]
  exact setLIntegral_congr_fun (measurableSet_strictMono.preimage Φ.measurable)
    fun H _ => by rw [hcomp]

/-- **Independent coordinates with densities have the product density.** -/
theorem pi_withDensity' {n : ℕ} (ν : Measure ℝ) [SigmaFinite ν] {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    [SigmaFinite (ν.withDensity f)] :
    Measure.pi (fun _ : Fin n => ν.withDensity f)
      = (Measure.pi fun _ : Fin n => ν).withDensity fun x => ∏ i, f (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_pi_prod n _ (fun _ => f) fun _ => hf]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

end Sorting

namespace PlanarVec

variable {m : ℕ}

/-- The largest gap between positions `i` and `j`, `i < j`. -/
noncomputable def gapMax (w : PlanarVec m) (i j : ℕ) : ℝ :=
  if h : (Finset.Ico i j).Nonempty then (Finset.Ico i j).sup' h w.gapH else 0

theorem measurable_gapMax (i j : ℕ) : Measurable fun w : PlanarVec m => w.gapMax i j := by
  unfold gapMax
  split
  · rename_i h
    have := Finset.measurable_sup' h (f := fun k (w : PlanarVec m) => w.gapH k)
      fun k _ => measurable_gapH m k
    convert this using 1
    funext w
    rw [Finset.sup'_apply]
  · exact measurable_const

end PlanarVec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the planar tree `w` with the tip at position `i` labelled `e i`: a tip at its
height, and two tips meeting at the largest gap between them. -/
noncomputable def labelGen {m : ℕ} (e : Fin (m + 1) ≃ ι) (w : PlanarVec m) : Gen ι := fun a b =>
  if a = b then w.tipH (e.symm a)
  else w.gapMax (min (e.symm a : ℕ) (e.symm b)) (max (e.symm a : ℕ) (e.symm b))

theorem measurable_labelGen {m : ℕ} (e : Fin (m + 1) ≃ ι) : Measurable (labelGen e) := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  unfold labelGen
  split
  · exact PlanarVec.measurable_tipH m _
  · exact PlanarVec.measurable_gapMax _ _

/-- The planar tree with the tip at position `i` at height `d (e i)` and gaps `H`. -/
def planarOf {m : ℕ} (d : ι → ℝ) (e : Fin (m + 1) ≃ ι) (H : Fin m → ℝ) : PlanarVec m
  | .inl i => d (e i)
  | .inr k => H k

theorem tipH_planarOf {m : ℕ} (d : ι → ℝ) (e : Fin (m + 1) ≃ ι) (H : Fin m → ℝ) {i : ℕ}
    (hi : i < m + 1) : (planarOf d e H).tipH i = d (e ⟨i, hi⟩) := by
  simp [PlanarVec.tipH, hi, planarOf]

theorem gapH_planarOf {m : ℕ} (d : ι → ℝ) (e : Fin (m + 1) ≃ ι) (H : Fin m → ℝ) {k : ℕ}
    (hk : k < m) : (planarOf d e H).gapH k = H ⟨k, hk⟩ := by
  simp [PlanarVec.gapH, hk, planarOf]

theorem labelGen_next {m : ℕ} (e : Fin (m + 1) ≃ ι) (w : PlanarVec m) {j : ℕ} (hj : j < m) :
    labelGen e w (e ⟨j, by omega⟩) (e ⟨j + 1, by omega⟩) = w.gapH j ∧
      labelGen e w (e ⟨j + 1, by omega⟩) (e ⟨j, by omega⟩) = w.gapH j := by
  have hne : e ⟨j, by omega⟩ ≠ e ⟨j + 1, by omega⟩ :=
    fun h => by have := congrArg Fin.val (e.injective h); simp at this
  unfold labelGen
  simp only [hne, hne.symm, ↓reduceIte, Equiv.symm_apply_apply, Fin.val_mk,
    min_eq_left (Nat.le_succ j), max_eq_right (Nat.le_succ j), min_eq_right (Nat.le_succ j),
    max_eq_left (Nat.le_succ j), PlanarVec.gapMax, Nat.Ico_succ_singleton, Finset.sup'_singleton,
    Finset.singleton_nonempty, ↓reduceDIte, and_self]

section Pair

variable [Nonempty ι]

theorem card_pos : 0 < Fintype.card ι := Fintype.card_pos

/-- **The matrix of a labelled planar tree is the matrix of its ranked tree**: with the gap at
position `k` of rank `π k`, the gaps are the heights `y` in order of rank. -/
theorem labelGen_eq_genOf (d : ι → ℝ)
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {y : Fin (Fintype.card ι - 1) → ℝ} (hy : StrictMono y) :
    labelGen p.1 (planarOf d p.1 (y ∘ p.2)) = genOf d (OrientedRankedTree.rankedOfPair p) y := by
  set o := OrientedRankedTree.ofPair p
  obtain ⟨hwf, hL, hK⟩ := OrientedRankedTree.ofPair_spec p
  have hu := OrientedRankedTree.tips_ofPair p
  rw [OrientedRankedTree.rankedOfPair, OrientedRankedTree.genOf_mk d
    (OrientedRankedTree.isRanked_ofPair p) hu]
  funext a b
  unfold labelGen
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [OrientedRankedTree.toGen_withHeights_self d _ hwf (hu ▸ Finset.mem_univ a),
      tipH_planarOf d p.1 _ (p.1.symm a).isLt]
    simp
  · simp only [hab, ↓reduceIte]
    rw [OrientedRankedTree.toGen_withHeights d _ hwf hab (hu ▸ Finset.mem_univ a)
      (hu ▸ Finset.mem_univ b)]
    -- the positions of `a` and `b`, in order
    have key : ∀ a b : ι, (p.1.symm a : ℕ) < p.1.symm b →
        OrientedRankedTree.extHeights y (OrientedRankedTree.mrcaRank a b o)
          = (planarOf d p.1 (y ∘ p.2)).gapMax (p.1.symm a) (p.1.symm b) := by
      intro a b hlt
      have ha : (OrientedRankedTree.leaves o)[(p.1.symm a : ℕ)]? = some a := by
        have := (p.1.symm a).isLt
        rw [hL, List.getElem?_ofFn]; simp; omega
      have hb : (OrientedRankedTree.leaves o)[(p.1.symm b : ℕ)]? = some b := by
        have := (p.1.symm b).isLt
        rw [hL, List.getElem?_ofFn]; simp; omega
      rw [OrientedRankedTree.mrcaRank_eq_sup hwf hlt ha hb, hK]
      set i := (p.1.symm a : ℕ)
      set j := (p.1.symm b : ℕ)
      have hjm : j ≤ Fintype.card ι - 1 := Nat.lt_succ_iff.1 (p.1.symm b).isLt
      have hlt' : ∀ k ∈ Finset.Ico i j, k < Fintype.card ι - 1 := fun k hk => by
        have := (Finset.mem_Ico.1 hk).2; omega
      have hne : (Finset.Ico i j).Nonempty := ⟨i, Finset.mem_Ico.2 ⟨le_rfl, hlt⟩⟩
      have hget : ∀ k (hk : k < Fintype.card ι - 1), (List.ofFn fun k => (p.2 k : ℕ)).getD k 0
          = (p.2 ⟨k, hk⟩ : ℕ) := fun k hk => by
        simp [List.getD_eq_getElem?_getD, hk]
      have hgap : ∀ k (hk : k < Fintype.card ι - 1), (planarOf d p.1 (y ∘ p.2)).gapH k
          = y (p.2 ⟨k, hk⟩) := fun k hk => by
        rw [gapH_planarOf d p.1 _ hk]; rfl
      obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.Ico i j)
        (fun k => (List.ofFn fun k => (p.2 k : ℕ)).getD k 0) hne
      have hsup : (Finset.Ico i j).sup (fun k => (List.ofFn fun k => (p.2 k : ℕ)).getD k 0)
          = (List.ofFn fun k => (p.2 k : ℕ)).getD k₀ 0 :=
        le_antisymm (Finset.sup_le hmax)
          (Finset.le_sup (f := fun k => (List.ofFn fun k => (p.2 k : ℕ)).getD k 0) hk₀)
      rw [hsup, hget k₀ (hlt' k₀ hk₀), PlanarVec.gapMax]
      simp only [hne, ↓reduceDIte, OrientedRankedTree.extHeights, (p.2 _).isLt, Fin.eta]
      refine le_antisymm ?_ (Finset.sup'_le _ _ fun k hk => ?_)
      · exact (le_of_eq (hgap k₀ (hlt' k₀ hk₀)).symm).trans (Finset.le_sup' _ hk₀)
      · rw [hgap k (hlt' k hk)]
        refine hy.monotone ?_
        have := hmax k hk
        rw [hget k (hlt' k hk), hget k₀ (hlt' k₀ hk₀)] at this
        exact this
    rcases lt_or_gt_of_ne (show (p.1.symm a : ℕ) ≠ p.1.symm b from
      fun h => hab (p.1.symm.injective (Fin.ext h))) with hlt | hlt
    · rw [key a b hlt, min_eq_left hlt.le, max_eq_right hlt.le]
    · rw [OrientedRankedTree.mrcaRank_symm, key b a hlt, min_eq_right hlt.le, max_eq_left hlt.le]

/-- Valid heights are those of a tree: every tip is below the vertices above it. -/
theorem lt_genOf_of_mem_validHeights {d : ι → ℝ} {r : RankedTree ι}
    {y : Fin (Fintype.card ι - 1) → ℝ} (hy : y ∈ validHeights d r) {a b : ι} (hab : a ≠ b) :
    d a < genOf d r y a b := by
  obtain ⟨t, hd, hu, htG, -⟩ := rankedOfGen_eq_some_iff.1 hy.1
  have hT := (exists_timeTree_iff.1 ⟨t, hu, htG⟩).2
  have := hT.2.1 a (Finset.mem_univ a) b (Finset.mem_univ b) hab
  simpa [genOf] using this

/-- **The planar tree is valid exactly when the tips are in `[0, h]`, the heights in `(0, h)`, and
the heights are valid for the ranked tree**, away from ties between a tip and a height. -/
theorem valid_planarOf_iff (d : ι → ℝ)
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {y : Fin (Fintype.card ι - 1) → ℝ} (hy : StrictMono y) (hties : ∀ a k, d a ≠ y k) (h : ℝ) :
    PlanarVec.Valid h (planarOf d p.1 (y ∘ p.2)) ↔ (∀ a, d a ∈ Icc 0 h) ∧ (∀ k, y k ∈ Ioo 0 h) ∧
      y ∈ validHeights d (OrientedRankedTree.rankedOfPair p) := by
  set w := planarOf d p.1 (y ∘ p.2)
  set e := p.1
  set π := p.2
  have hT : ∀ i (hi : i < Fintype.card ι - 1 + 1), w.tipH i = d (e ⟨i, hi⟩) :=
    fun i hi => tipH_planarOf d e _ hi
  have hG : ∀ k (hk : k < Fintype.card ι - 1), w.gapH k = y (π ⟨k, hk⟩) :=
    fun k hk => by rw [gapH_planarOf d e _ hk]; rfl
  have hLG := labelGen_eq_genOf d p hy
  have hcross : (∀ a b, a ≠ b → d a < genOf d (OrientedRankedTree.rankedOfPair p) y a b) ↔
      y ∈ validHeights d (OrientedRankedTree.rankedOfPair p) :=
    ⟨fun H => OrientedRankedTree.mem_validHeights d (OrientedRankedTree.isRanked_ofPair p)
      (OrientedRankedTree.tips_ofPair p) hy H,
     fun H a b hab => lt_genOf_of_mem_validHeights H hab⟩
  rw [← hcross, ← hLG]
  -- the gap between two neighbouring positions
  have hnext : ∀ j (hj : j < Fintype.card ι - 1), w.gapMax j (j + 1) = w.gapH j := fun j hj => by
    simp only [PlanarVec.gapMax, Nat.Ico_succ_singleton, Finset.sup'_singleton,
      Finset.singleton_nonempty, ↓reduceDIte]
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    refine ⟨fun a => ?_, fun k => ?_, fun a b hab => ?_⟩
    · have := h1 (e.symm a) (e.symm a).isLt
      rw [hT _ (e.symm a).isLt] at this
      simpa using this
    · have := h2 (π.symm k) (π.symm k).isLt
      rw [hG _ (π.symm k).isLt] at this
      simpa using this
    · unfold labelGen
      simp only [hab, ↓reduceIte]
      set i := (e.symm a : ℕ)
      set j := (e.symm b : ℕ)
      have hij : i ≠ j := fun h => hab (e.symm.injective (Fin.ext h))
      have hda : d a = w.tipH i := by rw [hT i (e.symm a).isLt]; simp [i]
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        have him : i < Fintype.card ι - 1 := by have := (e.symm b).isLt; omega
        have hne : (Finset.Ico i j).Nonempty := ⟨i, Finset.mem_Ico.2 ⟨le_rfl, hlt⟩⟩
        have hle : w.gapH i ≤ w.gapMax i j := by
          simp only [PlanarVec.gapMax, hne, ↓reduceDIte]
          exact Finset.le_sup' _ (Finset.mem_Ico.2 ⟨le_rfl, hlt⟩)
        have hne' : d a ≠ w.gapH i := by rw [hG i him]; exact hties _ _
        refine lt_of_lt_of_le (lt_of_le_of_ne ?_ hne') hle
        rw [hda]; exact (h3 i him).1
      · rw [min_eq_right hlt.le, max_eq_left hlt.le]
        have him : i - 1 < Fintype.card ι - 1 := by have := (e.symm a).isLt; omega
        have hne : (Finset.Ico j i).Nonempty := ⟨j, Finset.mem_Ico.2 ⟨le_rfl, hlt⟩⟩
        have hle : w.gapH (i - 1) ≤ w.gapMax j i := by
          simp only [PlanarVec.gapMax, hne, ↓reduceDIte]
          exact Finset.le_sup' _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        have hne' : d a ≠ w.gapH (i - 1) := by rw [hG _ him]; exact hties _ _
        refine lt_of_lt_of_le (lt_of_le_of_ne ?_ hne') hle
        rw [hda, show i = i - 1 + 1 by omega]; exact (h3 (i - 1) him).2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, fun k hk => ?_, fun j hj => ?_, fun j j' hjj' hj' heq => ?_⟩
    · rw [hT i hi]; exact h1 _
    · rw [hG k hk]; exact h2 _
    · have hne : e ⟨j, by omega⟩ ≠ e ⟨j + 1, by omega⟩ :=
        fun h => by have := congrArg Fin.val (e.injective h); simp at this
      have ha := h3 _ _ hne
      have hb := h3 _ _ hne.symm
      obtain ⟨n1, n2⟩ := labelGen_next e w hj
      rw [n1] at ha
      rw [n2] at hb
      rw [hT j (by omega), hT (j + 1) (by omega)]
      exact ⟨ha.le, hb.le⟩
    · rw [hG j (by omega), hG j' hj'] at heq
      have := congrArg Fin.val (π.injective (hy.injective heq))
      simp at this; omega

/-! ### The density -/

/-- The tip factors of the planar density: `1 / g` at each tip, on tips in `[0, h]`. -/
noncomputable def edgeTipFac (g : ℝ → ℝ) (h : ℝ) (d : ι → ℝ) : ℝ≥0∞ :=
  ∏ a, (Icc 0 h).indicator (fun s => ENNReal.ofReal (1 / g s)) (d a)

/-- The factors of the origin and of the nodes, on valid heights in `(0, h)`:
`g h · ∏ λ g (y k)`. -/
noncomputable def edgeCoreDens (lam : ℝ) (g : ℝ → ℝ) (h : ℝ) (d : ι → ℝ) (r : RankedTree ι)
    (y : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  ({y | ∀ k, y k ∈ Ioo 0 h} ∩ validHeights d r).indicator (fun y =>
    ENNReal.ofReal (g h) *
      ∏ k, ENNReal.ofReal (lam * g (y k))) y

/-- **The planar density, at gaps `H = y ∘ π`, is the tip factors times the factors of the origin
and the nodes of the ranked tree**, away from ties between a tip and a height. -/
theorem edgeTreeDens_planarOf (lam : ℝ) (g : ℝ → ℝ) (d : ι → ℝ)
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {y : Fin (Fintype.card ι - 1) → ℝ} (hy : StrictMono y) (hties : ∀ a k, d a ≠ y k) (h : ℝ) :
    edgeTreeDens lam g (Fintype.card ι - 1) h (planarOf d p.1 (y ∘ p.2))
      = edgeTipFac g h d *
        edgeCoreDens lam g h d (OrientedRankedTree.rankedOfPair p) y := by
  by_cases hv : PlanarVec.Valid h (planarOf d p.1 (y ∘ p.2))
  · obtain ⟨h1, h2, h3⟩ := (valid_planarOf_iff d p hy hties h).1 hv
    rw [edgeTreeDens_of_valid hv, edgeCoreDens, indicator_of_mem (Set.mem_inter (show y ∈ {y | ∀ k, y k ∈ Ioo 0 h} from h2) h3), edgeTipFac,
      Finset.prod_congr rfl fun a _ => indicator_of_mem (h1 a) _, edgeTreeProd]
    simp only [planarOf]
    rw [Equiv.prod_comp p.1 (fun a => ENNReal.ofReal (1 / g (d a))),
      show (∏ j, ENNReal.ofReal (lam * g ((y ∘ p.2) j)))
        = ∏ k, ENNReal.ofReal (lam * g (y k)) from
        Equiv.prod_comp p.2 (fun k => ENNReal.ofReal (lam * g (y k)))]
    ring
  · rw [edgeTreeDens_of_not_valid hv]
    by_cases h1 : ∀ a, d a ∈ Icc 0 h
    · have hc : ¬ ((∀ k, y k ∈ Ioo 0 h) ∧ y ∈ validHeights d (OrientedRankedTree.rankedOfPair p)) :=
        fun hc => hv ((valid_planarOf_iff d p hy hties h).2 ⟨h1, hc⟩)
      rw [edgeCoreDens, indicator_of_notMem (fun hm => hc ⟨(Set.mem_inter_iff _ _ _).1 hm |>.1, ((Set.mem_inter_iff _ _ _).1 hm).2⟩), mul_zero]
    · push Not at h1
      obtain ⟨a, ha⟩ := h1
      rw [edgeTipFac, Finset.prod_eq_zero (Finset.mem_univ a) (indicator_of_notMem ha _), zero_mul]

end Pair

/-! ### The labelled law -/

section Law

variable [Nonempty ι] {lam mu psi rho : ℝ}

theorem measurable_planarOf {m : ℕ} (e : Fin (m + 1) ≃ ι) :
    Measurable fun p : (ι → ℝ) × (Fin m → ℝ) => planarOf p.1 e p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  rcases i with i | k
  · exact (measurable_pi_apply (e i)).comp measurable_fst
  · exact (measurable_pi_apply k).comp measurable_snd

theorem edgeTipFac_ne_top (g : ℝ → ℝ) (h : ℝ) (d : ι → ℝ) : edgeTipFac g h d ≠ ∞ :=
  ENNReal.prod_ne_top fun a _ => by
    unfold Set.indicator; split_ifs <;> simp

/-- **For fixed sampling times, summing over labellings gives `2 ^ (n - 1)` times the sum over
ranked trees** of the tip factors times the integral of the factors of the origin and the nodes
over increasing heights. -/
theorem sum_lintegral_planarOf_edge (g : ℝ → ℝ) (h : ℝ) {F : (ι → ℝ) × TimeTree ι → ℝ≥0∞} (d : ι → ℝ) :
    ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι, ∫⁻ H,
        edgeTreeDens lam g (Fintype.card ι - 1) h (planarOf d e H) *
          F (d, treeOfGen (labelGen e (planarOf d e H)))
      = edgeTipFac g h d * (2 ^ (Fintype.card ι - 1) *
          ∑ r : RankedTrees ι, ∫⁻ y in {y | StrictMono y},
            edgeCoreDens lam g h d r.1 y * F (d, treeOfHeights d r.1 y)) := by
  have hties : ∀ᵐ y ∂(volume : Measure (Fin (Fintype.card ι - 1) → ℝ)), ∀ a k, d a ≠ y k := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro k
    rw [volume_pi]
    filter_upwards [Measure.ae_eval_ne (μ := fun _ : Fin (Fintype.card ι - 1) => (volume : Measure ℝ))
      k (d a)] with y hy
    exact fun h => hy h.symm
  have step : ∀ p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) ×
      (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)),
      ∫⁻ y in {y | StrictMono y},
        edgeTreeDens lam g (Fintype.card ι - 1) h (planarOf d p.1 (y ∘ p.2)) *
          F (d, treeOfGen (labelGen p.1 (planarOf d p.1 (y ∘ p.2))))
      = edgeTipFac g h d * ∫⁻ y in {y | StrictMono y},
          edgeCoreDens lam g h d (OrientedRankedTree.rankedOfPair p) y *
            F (d, treeOfHeights d (OrientedRankedTree.rankedOfPair p) y) := by
    intro p
    rw [← lintegral_const_mul' _ _ (edgeTipFac_ne_top g h d)]
    refine setLIntegral_congr_fun_ae PointProcess.measurableSet_strictMono ?_
    filter_upwards [hties] with y hy hmono
    rw [edgeTreeDens_planarOf lam g d p hmono hy h, labelGen_eq_genOf d p hmono, mul_assoc]
    rfl
  calc _ = ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι, ∑ π : Equiv.Perm (Fin (Fintype.card ι - 1)),
        ∫⁻ y in {y | StrictMono y},
          edgeTreeDens lam g (Fintype.card ι - 1) h (planarOf d e (y ∘ π)) *
            F (d, treeOfGen (labelGen e (planarOf d e (y ∘ π)))) :=
        Finset.sum_congr rfl fun e _ => lintegral_eq_sum_strictMono (fun H =>
          edgeTreeDens lam g (Fintype.card ι - 1) h (planarOf d e H) *
            F (d, treeOfGen (labelGen e (planarOf d e H))))
    _ = ∑ p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) ×
          (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)),
        edgeTipFac g h d * ∫⁻ y in {y | StrictMono y},
          edgeCoreDens lam g h d (OrientedRankedTree.rankedOfPair p) y *
            F (d, treeOfHeights d (OrientedRankedTree.rankedOfPair p) y) := by
        rw [Fintype.sum_prod_type' (fun e (π : Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)) =>
          edgeTipFac g h d * ∫⁻ y in {y | StrictMono y},
            edgeCoreDens lam g h d (OrientedRankedTree.rankedOfPair (e, π)) y *
              F (d, treeOfHeights d (OrientedRankedTree.rankedOfPair (e, π)) y))]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun π _ => step (e, π)
    _ = _ := by
        rw [OrientedRankedTree.sum_rankedOfPair (Nat.sub_add_cancel Fintype.card_pos).symm (fun r => edgeTipFac g h d *
          ∫⁻ y in {y | StrictMono y}, edgeCoreDens lam g h d r y * F (d, treeOfHeights d r y)),
          ← Finset.mul_sum, nsmul_eq_mul]
        push_cast
        ring

/-! ### The sampling times -/

/-- The reference measure of a sampling time: an atom at the present and Lebesgue measure on the
past. -/
noncomputable def bdsTipRef : Measure ℝ := Measure.dirac 0 + volume.restrict (Ioi 0)

instance : SigmaFinite bdsTipRef := by unfold bdsTipRef; infer_instance

/-- The weight of a sampling time: `ρ` at the present and `ψ` in the past. -/
noncomputable def tipWeight (rho psi s : ℝ) : ℝ≥0∞ :=
  if s = 0 then ENNReal.ofReal rho else ENNReal.ofReal psi

theorem measurable_tipWeight (rho psi : ℝ) : Measurable (tipWeight rho psi) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

theorem tipMeasure_eq_withDensity (rho psi : ℝ) :
    tipMeasure rho psi = bdsTipRef.withDensity (tipWeight rho psi) := by
  rw [bdsTipRef, withDensity_add_measure, dirac_withDensity, tipMeasure]
  congr 1
  · simp only [tipWeight, ↓reduceIte]
    ext s hs
    simp [ENNReal.ofReal]
  · rw [withDensity_congr_ae (g := fun _ => ENNReal.ofReal psi), withDensity_const]
    · ext s hs
      simp [ENNReal.ofReal]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      simp [tipWeight, (show s ≠ 0 from ne_of_gt hs)]

/-- **The tips of a planar tree, relabelled**: integrating a function of the sampling times
`t ∘ e⁻¹` against `tipMeasure` on each tip is integrating against `bdsTipRef` with the weight
`∏ tipWeight`. -/
theorem lintegral_tipMeasure {N : ℕ} (rho psi : ℝ) (e : Fin N ≃ ι) (K : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ t, K (fun a => t (e.symm a)) ∂Measure.pi (fun _ : Fin N => tipMeasure rho psi)
      = ∫⁻ d, (∏ a, tipWeight rho psi (d a)) * K d ∂Measure.pi fun _ : ι => bdsTipRef := by
  have : SigmaFinite (bdsTipRef.withDensity (tipWeight rho psi)) :=
    tipMeasure_eq_withDensity rho psi ▸ inferInstance
  have hw : Measurable fun t : Fin N → ℝ => ∏ i, tipWeight rho psi (t i) :=
    Finset.measurable_prod _ fun i _ => (measurable_tipWeight rho psi).comp (measurable_pi_apply i)
  rw [show (fun _ : Fin N => tipMeasure rho psi)
      = fun _ => bdsTipRef.withDensity (tipWeight rho psi) from
      funext fun _ => tipMeasure_eq_withDensity rho psi,
    pi_withDensity' bdsTipRef (measurable_tipWeight rho psi),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw
      (Filter.Eventually.of_forall fun t => ENNReal.prod_lt_top fun i _ => by
        unfold tipWeight; split_ifs <;> exact ENNReal.ofReal_lt_top),
    ← (measurePreserving_piCongrLeft (fun _ : ι => bdsTipRef) e).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun t => ?_
  have ht : MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e t = fun a => t (e.symm a) := by
    funext a
    conv_lhs => rw [← e.apply_symm_apply a]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e t (e.symm a)
  rw [ht, Pi.mul_apply]
  congr 1
  exact (Equiv.prod_comp e.symm fun i => tipWeight rho psi (t i)).symm

/-- The tips of the planar tree as a function of the labels. -/
def tipsOf {m : ℕ} (e : Fin (m + 1) ≃ ι) (w : PlanarVec m) : ι → ℝ := fun a => w (.inl (e.symm a))

theorem measurable_tipsOf {m : ℕ} (e : Fin (m + 1) ≃ ι) : Measurable (tipsOf (m := m) e) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

variable {lam mu psi rho : ℝ} (hp : BdsParams lam mu psi rho)

/-- **The labelled reconstructed tree of the forward process**, for any solution `g` of its
equation. Summed over the labellings `e` of the `n` tips, bijections from left-to-right positions to
labels, the law of the sampling times and the labelled time-tree is `2 ^ (n - 1)` times the
integral, over the sampling times `d` from `ρ δ₀ + ψ Leb`, of the tip factors `∏ 1 / g (d a)` and
the sum over ranked trees of the integral of `g h · ∏ λ g (y k)` over increasing heights: each
ranked tree is drawn `2 ^ (n - 1)` times, once for each orientation of its children. -/
theorem EdgeSolution.bdsLaw_labelled {p₀ g : ℝ → ℝ} (sol : EdgeSolution lam mu psi rho p₀ g)
    (hl : 0 < lam) {h : ℝ} (hh : 0 ≤ h) {F : (ι → ℝ) × TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
        ∫⁻ a in {a : Planar | a.count = Fintype.card ι - 1 + 1},
          F (tipsOf e (Planar.rt _ a), treeOfGen (labelGen e (Planar.rt _ a))) ∂bdsLaw hp h
      = ∫⁻ d, (∏ a, tipWeight rho psi (d a)) * edgeTipFac g h d * (2 ^ (Fintype.card ι - 1) *
          ∑ r : RankedTrees ι, ∫⁻ y in {y | StrictMono y},
            edgeCoreDens lam g h d r.1 y * F (d, treeOfHeights d r.1 y))
          ∂Measure.pi fun _ => bdsTipRef := by
  set m := Fintype.card ι - 1 with hm
  -- the integrand for the labelling `e`, as a function of the sampling times
  set K : (Fin (m + 1) ≃ ι) → (ι → ℝ) → ℝ≥0∞ := fun e d => ∫⁻ H,
    edgeTreeDens lam g m h (planarOf d e H) *
      F (d, treeOfGen (labelGen e (planarOf d e H))) with hK
  have hKm : ∀ e, Measurable (K e) := fun e => by
    refine Measurable.lintegral_prod_right' (f := fun p : (ι → ℝ) × (Fin m → ℝ) =>
      edgeTreeDens lam g m h (planarOf p.1 e p.2) *
        F (p.1, treeOfGen (labelGen e (planarOf p.1 e p.2)))) ?_
    exact ((measurable_edgeTreeDens sol.measurable_g lam m).comp
        (measurable_const.prodMk (measurable_planarOf e))).mul
      (hF.comp (measurable_fst.prodMk (measurable_treeOfGen.comp
        ((measurable_labelGen e).comp (measurable_planarOf e)))))
  have hΦ : ∀ e : Fin (m + 1) ≃ ι, Measurable fun w : PlanarVec m =>
      F (tipsOf e w, treeOfGen (labelGen e w)) := fun e =>
    hF.comp ((measurable_tipsOf e).prodMk (measurable_treeOfGen.comp (measurable_labelGen e)))
  have hstep : ∀ e : Fin (m + 1) ≃ ι,
      ∫⁻ a in {a : Planar | a.count = m + 1},
          F (tipsOf e (Planar.rt m a), treeOfGen (labelGen e (Planar.rt m a))) ∂bdsLaw hp h
        = ∫⁻ d, (∏ a, tipWeight rho psi (d a)) * K e d ∂Measure.pi fun _ : ι => bdsTipRef := by
    intro e
    have hD := measurable_edgeTreeDens sol.measurable_g lam m
    have hDh : Measurable (edgeTreeDens lam g m h) :=
      hD.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_map (hΦ e) (Planar.measurable_rt m), sol.bdsLaw_tree hp hl m hh,
      lintegral_withDensity_eq_lintegral_mul _ hDh (hΦ e), vecMeasure,
      ← (measurePreserving_sumPiEquivProdPi_symm (coordMeasure rho psi m)).lintegral_comp
        (hDh.mul (hΦ e)),
      lintegral_prod (f := fun z => (edgeTreeDens lam g m h *
          fun w => F (tipsOf e w, treeOfGen (labelGen e w)))
        ((MeasurableEquiv.sumPiEquivProdPi fun _ : PlanarIdx m => ℝ).symm z))
        ((hDh.mul (hΦ e)).comp (MeasurableEquiv.measurable _)).aemeasurable]
    rw [← lintegral_tipMeasure rho psi e (K e)]
    refine lintegral_congr fun t => ?_
    have hw : ∀ H, (MeasurableEquiv.sumPiEquivProdPi fun _ : PlanarIdx m => ℝ).symm (t, H)
        = planarOf (fun a => t (e.symm a)) e H := fun H => by
      funext i
      rcases i with i | k
      · simp [planarOf]; rfl
      · rfl
    have htips : ∀ H, tipsOf e (planarOf (fun a => t (e.symm a)) e H) = fun a => t (e.symm a) :=
      fun H => by funext a; simp [tipsOf, planarOf]
    simp only [Pi.mul_apply, hw, htips, hK]
    rfl
  have hTW : Measurable fun d : ι → ℝ => ∏ a, tipWeight rho psi (d a) :=
    Finset.measurable_prod _ fun a _ => (measurable_tipWeight rho psi).comp (measurable_pi_apply a)
  rw [Finset.sum_congr rfl fun e _ => hstep e,
    ← lintegral_finsetSum' (f := fun e d => (∏ a, tipWeight rho psi (d a)) * K e d) _
      fun e _ => (hTW.mul (hKm e)).aemeasurable]
  refine lintegral_congr fun d => ?_
  rw [← Finset.mul_sum, hK, sum_lintegral_planarOf_edge g h d, ← mul_assoc]

end Law

/-! ### With Stadler's closed forms -/

section Stadler

variable [Nonempty ι]

section

variable (lam mu psi rho : ℝ)

/-- The tip factors of the planar density with Stadler's `g`: `1 / g` at each tip, on tips in
`[0, h]`. -/
noncomputable def tipFac (h : ℝ) (d : ι → ℝ) : ℝ≥0∞ :=
  ∏ a, (Icc 0 h).indicator (fun s => ENNReal.ofReal (1 / bdsG lam mu psi rho s)) (d a)

/-- The factors of the origin and of the nodes, on valid heights in `(0, h)`:
`g h · ∏ λ g (y k)`. -/
noncomputable def coreDens (h : ℝ) (d : ι → ℝ) (r : RankedTree ι)
    (y : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  ({y | ∀ k, y k ∈ Ioo 0 h} ∩ validHeights d r).indicator (fun y =>
    ENNReal.ofReal (bdsG lam mu psi rho h) *
      ∏ k, ENNReal.ofReal (lam * bdsG lam mu psi rho (y k))) y

end

variable {lam mu psi rho : ℝ}

/-- **The integral against `bdsMeasure`, ranked tree by ranked tree**: the tip factors times the
integral of the factors of the origin and the nodes over increasing heights. -/
theorem lintegral_bdsMeasure (h : ℝ) (d : ι → ℝ) {φ : TimeTree ι → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t, φ t ∂bdsMeasure lam mu psi rho h d
      = (∏ a, ENNReal.ofReal (bdsTip lam mu psi rho (d a))) *
        ∑ r : RankedTrees ι, ∫⁻ y in {y | StrictMono y},
          coreDens lam mu psi rho h d r.1 y * φ (treeOfHeights d r.1 y) := by
  have hC : (∏ a, ENNReal.ofReal (bdsTip lam mu psi rho (d a))) ≠ ∞ :=
    ENNReal.prod_ne_top fun a _ => ENNReal.ofReal_ne_top
  rw [bdsMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_bdsDens d) hφ,
    refMeasure, lintegral_sum_measure, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lintegral_map ((measurable_bdsDens d).mul hφ) (measurable_treeOfHeights d r.1),
    ← lintegral_const_mul' _ _ hC, ← lintegral_indicator (measurableSet_validHeights d r.1),
    ← lintegral_indicator PointProcess.measurableSet_strictMono]
  refine lintegral_congr fun y => ?_
  by_cases hv : y ∈ validHeights d r.1
  · rw [indicator_of_mem hv, Pi.mul_apply, bdsDens, rankTreeDens_treeOfHeights r hv]
    by_cases hm : StrictMono y
    · rw [indicator_of_mem (show y ∈ {y | StrictMono y} from hm), coreDens, bdsHeights]
      by_cases hpos : ∀ k, y k ∈ Ioo 0 h
      · rw [indicator_of_mem (Set.mem_inter (show y ∈ {y | ∀ k, y k ∈ Ioo 0 h} from hpos) hv),
          indicator_of_mem (Set.mem_inter (show y ∈ {x | ∀ j, x j < h} from fun j => (hpos j).2)
            (show y ∈ posIncr _ from ⟨hm, fun j => (hpos j).1⟩))]
        ring
      · rw [indicator_of_notMem (show y ∉ {y | ∀ k, y k ∈ Ioo 0 h} ∩ validHeights d r.1 from
            fun hh => hpos ((Set.mem_inter_iff _ _ _).1 hh).1),
          indicator_of_notMem (fun hh => by
            obtain ⟨h1, h2⟩ := (Set.mem_inter_iff _ _ _).1 hh
            have h2' : StrictMono y ∧ ∀ j, 0 < y j := h2
            exact hpos fun k => ⟨h2'.2 k, h1 k⟩)]
        simp
    · rw [indicator_of_notMem (show y ∉ {y | StrictMono y} from hm), bdsHeights,
        indicator_of_notMem (fun hh => by
          have h2 : StrictMono y ∧ ∀ j, 0 < y j := ((Set.mem_inter_iff _ _ _).1 hh).2
          exact hm h2.1)]
      simp
  · rw [indicator_of_notMem hv]
    by_cases hm : StrictMono y
    · rw [indicator_of_mem (show y ∈ {y | StrictMono y} from hm), coreDens,
        indicator_of_notMem (fun hh => hv ((Set.mem_inter_iff _ _ _).1 hh).2)]
      simp
    · rw [indicator_of_notMem (show y ∉ {y | StrictMono y} from hm)]

/-- The weights of the sampling times and the tip factors of the planar density make the tip
factors of `bdsDens`, on sampling times in `[0, h]`. -/
theorem prod_tipWeight_mul_tipFac {lam mu psi rho : ℝ} (hp : BdsParams lam mu psi rho) (h : ℝ)
    (d : ι → ℝ) :
    (∏ a, tipWeight rho psi (d a)) * tipFac lam mu psi rho h d
      = (univ.pi fun _ => Icc 0 h).indicator
          (fun d => ∏ a, ENNReal.ofReal (bdsTip lam mu psi rho (d a))) d := by
  rw [tipFac, ← Finset.prod_mul_distrib]
  by_cases hd : d ∈ univ.pi fun _ => Icc 0 h
  · rw [indicator_of_mem hd]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [indicator_of_mem (hd a (mem_univ a)), tipWeight, bdsTip]
    by_cases h0 : d a = 0
    · simp only [h0, ↓reduceIte, bdsG_zero, ← ENNReal.ofReal_mul hp.rho_nonneg]
      congr 1; ring
    · simp only [h0, ↓reduceIte, ← ENNReal.ofReal_mul hp.psi_nonneg]
      congr 1; ring
  · rw [indicator_of_notMem hd]
    simp only [Set.mem_univ_pi, not_forall] at hd
    obtain ⟨a, ha⟩ := hd
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [indicator_of_notMem ha, mul_zero])

variable (hp : BdsParams lam mu psi rho)

/-- **The labelled reconstructed tree of the forward birth-death-sampling process.** Label the
`n` tips of the reconstructed tree from a lineage at height `h` in every possible way, by a
bijection `e` from left-to-right positions to labels. Summed over labellings, the law of the
sampling times and the labelled time-tree is `2 ^ (n - 1)` times the law with sampling times from
`ρ δ₀ + ψ Leb` with weight `bdsTip` (`bdsTipRef` with the density `∏ bdsTip`), in `[0, h]`, and
the tree from `bdsMeasure` with origin `h`: each ranked tree is drawn `2 ^ (n - 1)` times, once for
each orientation of its children. Dividing by `n!`, a uniformly random labelling has the law
`2 ^ (n - 1) / n!` times that. -/
theorem bdsLaw_labelled (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {h : ℝ} (hh : 0 ≤ h) {F : (ι → ℝ) × TimeTree ι → ℝ≥0∞}
    (hF : Measurable F) :
    ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
        ∫⁻ a in {a : Planar | a.count = Fintype.card ι - 1 + 1},
          F (tipsOf e (Planar.rt _ a), treeOfGen (labelGen e (Planar.rt _ a))) ∂bdsLaw hp h
      = 2 ^ (Fintype.card ι - 1) * ∫⁻ d in univ.pi fun _ => Icc 0 h,
          ∫⁻ t, F (d, t) ∂bdsMeasure lam mu psi rho h d ∂Measure.pi fun _ => bdsTipRef := by
  rw [(edgeSolution_bds hp hl hc1 hc2).bdsLaw_labelled hp hl hh hF,
    ← lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun d => ?_
  rw [show edgeTipFac (bdsG lam mu psi rho) h d = tipFac lam mu psi rho h d from rfl,
    prod_tipWeight_mul_tipFac hp h d]
  by_cases hd : d ∈ univ.pi fun _ => Icc 0 h
  · rw [indicator_of_mem hd, indicator_of_mem hd,
      lintegral_bdsMeasure h d (φ := fun t => F (d, t)) (hF.comp (measurable_const.prodMk measurable_id))]
    simp only [edgeCoreDens, coreDens]
    ring
  · rw [indicator_of_notMem hd, indicator_of_notMem hd]
    simp

end Stadler

end PhyloLean
