import PhyloLean.Coalescent.TreeDensity
import PhyloLean.MultiSpecies.Density

/-!
# A sum over histories is a density on tree space

Let a measure on matrices of heights be given as a sum over the histories `L` of `n - 1` merges from
the single tips, each term being the integral over the heights `x` of a density `histDensOf D`
along `L`, with the matrix reached by the merges `L` at the heights `x`. Then its image on tree
space is the reference measure `refMeasure s` with the density `treeDensOf D s t₀`. Nothing is
assumed about where the measure comes from: no clocks are needed in the statement. In the proof
clocks serve only to realise a given history with given heights as a run of the coalescent, for
which the matrix is known to be that of a tree.

| Object | Meaning |
|---|---|
| `historyFun r` | the history `historyOf r` of the ranked tree `r`, as a function on `Fin (n - 1)` |

| Theorem | Statement |
|---|---|
| `exists_clocks_of_histDensOf_ne_zero` | a history and heights of non-zero density are those of a run with positive clocks |
| `endState_isTree_of_histDensOf_ne_zero` | from the single tips, the matrix they reach is that of a time-tree with distinct node heights, ranked by the history, with the given heights and sampling times |
| `endState_eq_genOf` | that matrix is `genOf s r x`, and `x` is in `validHeights s r`, when the history is that of `r` |
| `map_treeOfGen_eq_withDensity_of_histories` | **a sum over histories of a density in the heights is, on tree space, `(refMeasure s).withDensity (treeDensOf D s t₀)`** |
| `ae_isTimeTree_of_histories` | such a measure is carried by the matrices of time-trees with distinct node heights |
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Realising a history with given heights as a run -/

/-- Clocks for which the pair `p` is the first to merge, at a height `σ` after its start. -/
theorem exists_clocks_firstPair {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ σ : ℝ}
    {p : Sym2 (Finset ι)} (hp : IsPair 𝒜 p) (hσ : pairStart T t₀ p < σ) :
    ∃ E : Sym2 (Finset ι) → ℝ, (∀ q, 0 < E q) ∧
      firstPair (OrderIso.refl ℝ) 𝒜 T t₀ E = (σ, p) := by
  classical
  have hring : ∀ (E : Sym2 (Finset ι) → ℝ) q,
      pairRing (OrderIso.refl ℝ) T t₀ E q = pairStart T t₀ q + E q := fun _ _ => rfl
  let E : Sym2 (Finset ι) → ℝ := fun q =>
    if q = p then σ - pairStart T t₀ p else max (σ - pairStart T t₀ q) 0 + 1
  have hEp : pairRing (OrderIso.refl ℝ) T t₀ E p = σ := by
    rw [hring]; simp [E]
  refine ⟨E, fun q => ?_, ?_⟩
  · by_cases h : q = p
    · simp only [E, h, if_true]; linarith
    · simp only [E, h, if_false]
      have := le_max_right (σ - pairStart T t₀ q) 0
      linarith
  · rw [firstPair_eq_of_first hp, hEp]
    intro q _ hne
    rw [hEp, hring]
    simp only [E, hne, if_false]
    have := le_max_left (σ - pairStart T t₀ q) 0
    linarith

/-- **A history and heights of non-zero density are those of a run**: some positive clocks give a
run with the history `L`, the heights `x`, and the matrix reached by the merges. -/
theorem exists_clocks_of_histDensOf_ne_zero
    {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (hDs : ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (p : Sym2 (Finset ι)) (σ : ℝ),
      D 𝒜 T t₀ p σ ≠ 0 → IsPair 𝒜 p ∧ pairStart T t₀ p < σ) :
    ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (L : Fin k → Sym2 (Finset ι))
      (x : Fin k → ℝ), histDensOf D k 𝒜 T t₀ (List.ofFn L) x ≠ 0 →
    ∃ E : Fin k → Sym2 (Finset ι) → ℝ, (∀ i p, 0 < E i p) ∧
      history (OrderIso.refl ℝ) k 𝒜 T t₀ E = List.ofFn L ∧
      times (OrderIso.refl ℝ) k 𝒜 T t₀ E = x ∧
      run (OrderIso.refl ℝ) k 𝒜 T t₀ E = (endState k 𝒜 T L x).2 := by
  intro k
  induction k with
  | zero =>
    intro 𝒜 T t₀ L x _
    exact ⟨fun i => i.elim0, fun i => i.elim0, by simp [history], funext fun i => i.elim0, rfl⟩
  | succ k ih =>
    intro 𝒜 T t₀ L x h
    rw [List.ofFn_succ] at h ⊢
    simp only [histDensOf] at h
    obtain ⟨hp, hσ⟩ := hDs _ _ _ _ _ (left_ne_zero_of_mul h)
    obtain ⟨E', hE', hh, ht, hr⟩ := ih _ _ _ _ _ (right_ne_zero_of_mul h)
    obtain ⟨E₀, hE₀, hf⟩ := exists_clocks_firstPair hp hσ
    have hstep : step (OrderIso.refl ℝ) 𝒜 T t₀ E₀ = mergeState 𝒜 T (x 0) (L 0) := by
      rw [step_eq_of_firstPair_snd (p := L 0) (by rw [hf]) hp, hf]
    refine ⟨Fin.cons E₀ E', fun i => ?_, ?_, ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hE₀
      · simpa using hE' j
    · simp only [history, Fin.cons_zero, Fin.cons_succ]
      rw [hstep, hf, mergeState_fst, mergeState_snd_snd, hh]
    · simp only [times, Fin.cons_zero, Fin.cons_succ]
      rw [hstep, hf, mergeState_fst, mergeState_snd_snd, ht]
      exact Fin.cons_self_tail x
    · simp only [run, endState, Fin.cons_zero, Fin.cons_succ]
      rw [hstep, mergeState_fst, mergeState_snd_snd, hr]

/-! ### The matrix reached is that of a tree -/

section Tree

variable {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}

/-- **A history and heights of non-zero density, from the single tips, reach the matrix of a
time-tree** on all the tips with distinct node heights. The history is a possible one and builds
its ranked tree, the heights in order of rank are `x`, and the sampling times are `s`. -/
theorem endState_isTree_of_histDensOf_ne_zero [Nonempty ι]
    (hDs : ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (p : Sym2 (Finset ι)) (σ : ℝ),
      D 𝒜 T t₀ p σ ≠ 0 → IsPair 𝒜 p ∧ pairStart T t₀ p < σ)
    (s : ι → ℝ) (t₀ : ℝ) (L : Fin (Fintype.card ι - 1) → Sym2 (Finset ι))
    (x : Fin (Fintype.card ι - 1) → ℝ)
    (h : histDensOf D (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ (List.ofFn L) x ≠ 0) :
    IsHistory (singletons ι) (List.ofFn L) ∧
    ∃ t : TimeTree ι, ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧
      t.toGen = (endState (Fintype.card ι - 1) (singletons ι) (startGen s) L x).2 ∧
      (t.toRanked hd).rankedClusters = clustersOfHistory (List.ofFn L) ∧
      rankHeights t.toGen (Fintype.card ι - 1) = x ∧ ∀ i, t.toGen i i = s i := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hc : (singletons ι).card = Fintype.card ι - 1 + 1 := by rw [card_singletons_eq]; omega
  obtain ⟨E, hE, hh, ht, hr⟩ := exists_clocks_of_histDensOf_ne_zero hDs _ _ _ _ _ _ h
  obtain ⟨t, htips, hG, hd, hrc⟩ := exists_timeTree_run (Λ := OrderIso.refl ℝ) s t₀ hn E hE
  have hH := isHistory_history_of_valid (OrderIso.refl ℝ) _ _ (startGen s) t₀ E valid_singletons hc
  have hrc' : (t.toRanked hd).rankedClusters = clustersOfHistory (List.ofFn L) := by
    rw [hrc, hh]; rfl
  refine ⟨hh ▸ hH.1, t, hd, htips, hG.trans hr, hrc', ?_, fun i => ?_⟩
  · rw [rankHeights_eq_heightsOf ((TimeTree.rankedClustersOfGen_toGen t htips hd).trans hrc')
      (by simp), hG, ← hh, heightsOf_run _ _ _ _ _ _ valid_singletons hc hE, ht]
  · rw [hG, run_apply_of_mem_block _ _ _ _ t₀ E valid_singletons {i}
      (mem_singletons_iff.2 ⟨i, rfl⟩) i (Finset.mem_singleton_self i) i
      (Finset.mem_singleton_self i)]
    simp [startGen]

/-- When the history builds the ranked tree `r`, the matrix reached is `genOf s r x` and the
heights are valid for `r`. -/
theorem endState_eq_genOf [Nonempty ι]
    (hDs : ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (p : Sym2 (Finset ι)) (σ : ℝ),
      D 𝒜 T t₀ p σ ≠ 0 → IsPair 𝒜 p ∧ pairStart T t₀ p < σ)
    (s : ι → ℝ) (t₀ : ℝ) (L : Fin (Fintype.card ι - 1) → Sym2 (Finset ι))
    (x : Fin (Fintype.card ι - 1) → ℝ)
    (h : histDensOf D (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ (List.ofFn L) x ≠ 0)
    (r : RankedTree ι) (hr : r.tips = Finset.univ)
    (hrL : r.rankedClusters = clustersOfHistory (List.ofFn L)) :
    (endState (Fintype.card ι - 1) (singletons ι) (startGen s) L x).2 = genOf s r x ∧
      x ∈ validHeights s r := by
  obtain ⟨-, t, hd, ht, hG, hrc, hx, hdiag⟩ :=
    endState_isTree_of_histDensOf_ne_zero hDs s t₀ L x h
  have hrt : t.toRanked hd = r :=
    RankedTree.ext_rankedClusters (by rw [TimeTree.tips_toRanked, ht, hr]) (hrc.trans hrL.symm)
  have hgen : genOf s r x = t.toGen := by
    have h1 := genOf_rankHeights t ht hd
    rwa [funext hdiag, hrt, hx] at h1
  refine ⟨hG.symm.trans hgen.symm, ?_, ?_⟩
  · rw [hgen, rankedOfGen_eq t ht rfl hd, hrt]
  · rw [hgen, hx]

end Tree

/-! ### Histories and ranked trees -/

/-- The history `historyOf r` of a ranked tree `r` on all the tips, as a function. -/
noncomputable def historyFun (r : RankedTrees ι) : Fin (Fintype.card ι - 1) → Sym2 (Finset ι) :=
  fun i => (historyOf r.1).get (i.cast (historyOf_spec r.1 r.2).2.1.symm)

theorem ofFn_historyFun (r : RankedTrees ι) : List.ofFn (historyFun r) = historyOf r.1 := by
  have hlen := (historyOf_spec r.1 r.2).2.1
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  simp [historyFun]

/-- Different ranked trees have different histories. -/
theorem historyFun_injective : Function.Injective (historyFun (ι := ι)) := by
  intro r r' h
  have h' : historyOf r.1 = historyOf r'.1 := by rw [← ofFn_historyFun, h, ofFn_historyFun]
  refine Subtype.ext (RankedTree.ext_rankedClusters (r.2.trans r'.2.symm) ?_)
  rw [(historyOf_spec r.1 r.2).2.2, (historyOf_spec r'.1 r'.2).2.2, h']

/-! ### The density on tree space -/

section Main

variable [Nonempty ι] {D : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}

/-- A history of non-zero density is that of a ranked tree on all the tips. -/
theorem mem_range_historyFun
    (hDs : ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (p : Sym2 (Finset ι)) (σ : ℝ),
      D 𝒜 T t₀ p σ ≠ 0 → IsPair 𝒜 p ∧ pairStart T t₀ p < σ)
    (s : ι → ℝ) (t₀ : ℝ) (L : Fin (Fintype.card ι - 1) → Sym2 (Finset ι))
    (x : Fin (Fintype.card ι - 1) → ℝ)
    (h : histDensOf D (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ (List.ofFn L) x ≠ 0) :
    L ∈ Set.range (historyFun (ι := ι)) := by
  obtain ⟨hL, t, hd, ht, -, hrc, -, -⟩ := endState_isTree_of_histDensOf_ne_zero hDs s t₀ L x h
  have hr : (t.toRanked hd).tips = Finset.univ := by rw [TimeTree.tips_toRanked, ht]
  obtain ⟨h1, h2, h3⟩ := historyOf_spec _ hr
  refine ⟨⟨t.toRanked hd, hr⟩, List.ofFn_injective ?_⟩
  rw [ofFn_historyFun]
  exact history_eq_of_clustersOfHistory_eq valid_singletons h1 hL (by simp [h2])
    (h3.symm.trans hrc)

/-- **A sum over histories is a density on tree space.** A measure on matrices of heights that is
a sum over the histories of a density in the heights is, on tree space, the reference measure with
the density `treeDensOf D`. -/
theorem map_treeOfGen_eq_withDensity_of_histories
    (hDm : ∀ (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)),
      Measurable fun y : Gen ι × ℝ × ℝ => D 𝒜 y.1 y.2.1 p y.2.2)
    (hDs : ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (p : Sym2 (Finset ι)) (σ : ℝ),
      D 𝒜 T t₀ p σ ≠ 0 → IsPair 𝒜 p ∧ pairStart T t₀ p < σ)
    (s : ι → ℝ) (t₀ : ℝ) (μ : Measure (Gen ι))
    (hμ : ∀ F : Gen ι → ℝ≥0∞, Measurable F →
      ∫⁻ G, F G ∂μ = ∑ L : Fin (Fintype.card ι - 1) → Sym2 (Finset ι),
        ∫⁻ x : Fin (Fintype.card ι - 1) → ℝ,
          histDensOf D (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ (List.ofFn L) x
            * F (endState (Fintype.card ι - 1) (singletons ι) (startGen s) L x).2) :
    μ.map treeOfGen = (refMeasure s).withDensity (treeDensOf D s t₀) := by
  ext S hS
  -- the heights of the trees in `S` with ranked tree `r`
  set A : RankedTrees ι → Set (Fin (Fintype.card ι - 1) → ℝ) := fun r =>
    validHeights s r.1 ∩ treeOfHeights s r.1 ⁻¹' S with hA
  have hAm : ∀ r, MeasurableSet (A r) := fun r =>
    (measurableSet_validHeights s r.1).inter (measurable_treeOfHeights s r.1 hS)
  -- the right side, ranked tree by ranked tree
  have hR : (refMeasure s).withDensity (treeDensOf D s t₀) S
      = ∑ r : RankedTrees ι, ∫⁻ x in A r, rankDensOf D s t₀ r.1 x := by
    rw [withDensity_apply _ hS, refMeasure, Measure.restrict_sum _ hS, lintegral_sum_measure,
      tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [setLIntegral_map hS (measurable_treeDensOf hDm s t₀) (measurable_treeOfHeights s r.1),
      Measure.restrict_restrict (measurable_treeOfHeights s r.1 hS), Set.inter_comm]
    exact setLIntegral_congr_fun (hAm r) fun x hx => treeDensOf_treeOfHeights D s t₀ r hx.1
  -- the left side, history by history
  have hS' : MeasurableSet (treeOfGen ⁻¹' S : Set (Gen ι)) := measurable_treeOfGen hS
  rw [hR, Measure.map_apply measurable_treeOfGen hS, ← lintegral_indicator_one hS',
    hμ _ (measurable_one.indicator hS')]
  symm
  refine Fintype.sum_of_injective historyFun historyFun_injective _ _ (fun L hL => ?_) fun r => ?_
  · -- a history of no ranked tree has density zero
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    by_contra hne
    exact hL (mem_range_historyFun hDs s t₀ L x (left_ne_zero_of_mul hne))
  · rw [← lintegral_indicator (hAm r)]
    refine lintegral_congr fun x => ?_
    have hD : rankDensOf D s t₀ r.1 x = histDensOf D (Fintype.card ι - 1) (singletons ι)
        (startGen s) t₀ (List.ofFn (historyFun r)) x := by
      rw [ofFn_historyFun]; rfl
    by_cases h0 : histDensOf D (Fintype.card ι - 1) (singletons ι) (startGen s) t₀
        (List.ofFn (historyFun r)) x = 0
    · rw [h0, zero_mul]
      exact Set.indicator_apply_eq_zero.2 fun _ => hD.trans h0
    · obtain ⟨hG, hv⟩ := endState_eq_genOf hDs s t₀ _ x h0 r.1 r.2
        (by rw [ofFn_historyFun]; exact (historyOf_spec r.1 r.2).2.2)
      rw [hG]
      by_cases hx : treeOfGen (genOf s r.1 x) ∈ S
      · rw [Set.indicator_of_mem (show x ∈ A r from ⟨hv, hx⟩),
          Set.indicator_of_mem (show genOf s r.1 x ∈ treeOfGen ⁻¹' S from hx), Pi.one_apply,
          mul_one, hD]
      · rw [Set.indicator_of_notMem (fun h : x ∈ A r => hx h.2),
          Set.indicator_of_notMem (show genOf s r.1 x ∉ treeOfGen ⁻¹' S from hx), mul_zero]

/-- A measure on matrices of heights that is a sum over the histories of a density in the heights
is carried by the matrices of time-trees on all the tips with distinct node heights. -/
theorem ae_isTimeTree_of_histories
    (hDs : ∀ (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (p : Sym2 (Finset ι)) (σ : ℝ),
      D 𝒜 T t₀ p σ ≠ 0 → IsPair 𝒜 p ∧ pairStart T t₀ p < σ)
    (s : ι → ℝ) (t₀ : ℝ) (μ : Measure (Gen ι))
    (hμ : ∀ F : Gen ι → ℝ≥0∞, Measurable F →
      ∫⁻ G, F G ∂μ = ∑ L : Fin (Fintype.card ι - 1) → Sym2 (Finset ι),
        ∫⁻ x : Fin (Fintype.card ι - 1) → ℝ,
          histDensOf D (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ (List.ofFn L) x
            * F (endState (Fintype.card ι - 1) (singletons ι) (startGen s) L x).2) :
    ∀ᵐ G ∂μ, ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧ t.DistinctHeights := by
  have hm := (measurableSet_setOf_isTimeTree_distinct (ι := ι)).compl
  rw [ae_iff]
  change μ ({G : Gen ι | ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧
    t.DistinctHeights}ᶜ) = 0
  rw [← lintegral_indicator_one hm, hμ _ (measurable_one.indicator hm)]
  refine Finset.sum_eq_zero fun L _ => (lintegral_congr fun x => ?_).trans lintegral_zero
  by_cases h0 : histDensOf D (Fintype.card ι - 1) (singletons ι) (startGen s) t₀
      (List.ofFn L) x = 0
  · rw [h0, zero_mul]
  · obtain ⟨-, t, hd, ht, hG, -⟩ := endState_isTree_of_histDensOf_ne_zero hDs s t₀ L x h0
    rw [Set.indicator_of_notMem, mul_zero]
    exact fun hmem => hmem ⟨t, ht, hG, hd⟩

end Main

end PhyloLean
