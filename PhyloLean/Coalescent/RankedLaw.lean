import PhyloLean.Coalescent.TreeOfRun
import PhyloLean.Coalescent.HistoryLaw

/-!
# The coalescent with contemporaneous tips is uniform on ranked trees

| Object | Meaning |
|---|---|
| `rankedOfGen G` | the ranked tree of a matrix of coalescence heights, when it is the matrix of a time-tree on all the tips with distinct node heights; `none` otherwise |
| `rankedOfGen_eq` | the ranked tree of the matrix of a time-tree is the ranked tree of the time-tree |
| `clustersOfHistory L` | the interior vertices, with their ranks, of the ranked tree built by the history `L` |
| `history_eq_of_clustersOfHistory_eq` | a possible history is determined by the ranked tree it builds |
| `historyEvent Λ s t₀ r` | the clocks whose history builds the ranked tree `r` |
| `ae_rankedOfGen_isSome_clocks` | for any sampling times the finished run is almost surely the matrix of a time-tree with distinct node heights |
| `ranked_uniform_clocks` | with contemporaneous tips the ranked tree of the finished run is each ranked tree with probability `2 ^ (n - 1) / (n! (n - 1)!)` |
| `le_prior_ranked` | the same probability is a lower bound under `prior`, the law of the matrix |
| `ranked_uniform_of_nullMeasurableSet` | equality under `prior`, given that the set of matrices with ranked tree `r` is measurable up to a null set |

The main statements are about the clocks that drive the run. The same statements under `prior`,
the image of the clocks under `run`, are in `RankedLawPrior`: they need the set
`{G | rankedOfGen G = some r}` of matrices to be measurable, which `TreeOfGen` provides.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The ranked tree of a matrix -/

open Classical in
/-- The ranked tree of a matrix of coalescence heights, when it is the matrix of a time-tree on all
the tips with distinct node heights; `none` otherwise. -/
noncomputable def rankedOfGen (G : Gen ι) : Option (RankedTree ι) :=
  if h : ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧ t.DistinctHeights then
    some ((Classical.choose h).toRanked (Classical.choose_spec h).2.2) else none

/-- The ranked tree of the matrix of a time-tree is the ranked tree of the time-tree. -/
theorem rankedOfGen_eq {G : Gen ι} (t : TimeTree ι) (ht : t.tips = Finset.univ) (hG : t.toGen = G)
    (hd : t.DistinctHeights) : rankedOfGen G = some (t.toRanked hd) := by
  have h : ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧ t.DistinctHeights :=
    ⟨t, ht, hG, hd⟩
  unfold rankedOfGen
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  have heq : Classical.choose h = t :=
    TimeTree.ext_toGen (hs.1.trans ht.symm) fun a _ b _ => by rw [hs.2.1, hG]
  have key : ∀ (t' : TimeTree ι) (h' : t'.DistinctHeights), t' = t →
      t'.toRanked h' = t.toRanked hd := by
    rintro t' h' rfl; rfl
  exact congrArg some (key _ _ heq)

/-- A ranked tree read off a matrix has all the tips. -/
theorem tips_of_rankedOfGen {G : Gen ι} {r : RankedTree ι} (h : rankedOfGen G = some r) :
    r.tips = Finset.univ := by
  unfold rankedOfGen at h
  split_ifs at h with hex
  · rw [Option.some.injEq] at h
    rw [← h, TimeTree.tips_toRanked]
    exact (Classical.choose_spec hex).1

/-- The interior vertices, with their ranks, of the ranked tree built by the history `L`: the
`j`-th pair merged makes the vertex of rank `j`. -/
def clustersOfHistory (L : List (Sym2 (Finset ι))) : Finset (Finset ι × ℕ) :=
  ((L.zipIdx.map fun q => (pairUnion q.1, q.2)).toFinset)

/-! ### Clocks are positive -/

/-- All the clocks of all the steps are positive almost surely. -/
theorem ae_pos_pi (k : ℕ) (P : Type*) [Fintype P] :
    ∀ᵐ E ∂(Measure.pi fun _ : Fin k => clocks P), ∀ i p, 0 < E i p := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (μ := fun _ : Fin k => clocks P) i).quasiMeasurePreserving.ae
    (clocks_pos_ae (P := P))

/-! ### A history is determined by its ranked clusters -/

/-- Two pairs of blocks of a partition with the same union are the same pair. -/
theorem pair_eq_of_pairUnion_eq {𝒜 : Finset (Finset ι)} (hV : Valid 𝒜) {p p' : Sym2 (Finset ι)}
    (hp : IsPair 𝒜 p) (hp' : IsPair 𝒜 p') (h : pairUnion p = pairUnion p') : p = p' := by
  induction p using Sym2.ind with
  | _ X Y =>
  induction p' using Sym2.ind with
  | _ X' Y' =>
  obtain ⟨hXY, hX, hY⟩ := isPair_mk_iff.1 hp
  obtain ⟨hXY', hX', hY'⟩ := isPair_mk_iff.1 hp'
  rw [pairUnion_mk, pairUnion_mk] at h
  have key : ∀ Z ∈ 𝒜, Z ⊆ X' ∪ Y' → Z = X' ∨ Z = Y' := by
    intro Z hZ hsub
    obtain ⟨x, hx⟩ := hV.nonempty Z hZ
    rcases Finset.mem_union.1 (hsub hx) with h1 | h1
    · left
      by_contra hne
      exact Finset.disjoint_left.1 (hV.disjoint Z hZ X' hX' hne) hx h1
    · right
      by_contra hne
      exact Finset.disjoint_left.1 (hV.disjoint Z hZ Y' hY' hne) hx h1
  have h1 := key X hX (h ▸ Finset.subset_union_left)
  have h2 := key Y hY (h ▸ Finset.subset_union_right)
  rw [Sym2.eq_iff]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hXY
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hXY

/-- Merging a pair of blocks of a valid state gives a valid state. -/
theorem valid_mergePair {𝒜 : Finset (Finset ι)} (hV : Valid 𝒜) {p : Sym2 (Finset ι)}
    (hp : IsPair 𝒜 p) : Valid (mergePair 𝒜 p) := by
  induction p using Sym2.ind with
  | _ X Y =>
  obtain ⟨hXY, hX, hY⟩ := isPair_mk_iff.1 hp
  exact hV.mergeBlocks hX hY hXY

/-- Possible histories from the same partition with the same ranked clusters are equal. -/
theorem history_eq_of_clusters_eq : ∀ (L L' : List (Sym2 (Finset ι))) (𝒜 : Finset (Finset ι))
    (m : ℕ), Valid 𝒜 → IsHistory 𝒜 L → IsHistory 𝒜 L' → L.length = L'.length →
    ((L.zipIdx m).map fun q => (pairUnion q.1, q.2)).toFinset
      = ((L'.zipIdx m).map fun q => (pairUnion q.1, q.2)).toFinset → L = L' := by
  intro L
  induction L with
  | nil =>
    intro L' 𝒜 m _ _ _ hlen _
    exact (List.length_eq_zero_iff.1 hlen.symm).symm
  | cons p L ih =>
    intro L' 𝒜 m hV hL hL' hlen h
    cases L' with
    | nil => simp at hlen
    | cons p' L' =>
    rw [isHistory_cons] at hL hL'
    simp only [List.zipIdx_cons, List.map_cons, List.toFinset_cons] at h
    have hnot : ∀ (M : List (Sym2 (Finset ι))) (u : Finset ι),
        (u, m) ∉ ((M.zipIdx (m + 1)).map fun q => (pairUnion q.1, q.2)).toFinset := by
      intro M u hmem
      rw [List.mem_toFinset, List.mem_map] at hmem
      obtain ⟨q, hq, hqe⟩ := hmem
      have := List.le_snd_of_mem_zipIdx hq
      rw [Prod.mk.injEq] at hqe
      omega
    have hu : pairUnion p = pairUnion p' := by
      have hmem : (pairUnion p, m) ∈ insert (pairUnion p', m)
          ((L'.zipIdx (m + 1)).map fun q => (pairUnion q.1, q.2)).toFinset := by
        rw [← h]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 hmem with h1 | h1
      · exact (Prod.mk.injEq _ _ _ _ ▸ h1).1
      · exact absurd h1 (hnot _ _)
    have hpp : p = p' := pair_eq_of_pairUnion_eq hV hL.1 hL'.1 hu
    subst hpp
    have htail : ((L.zipIdx (m + 1)).map fun q => (pairUnion q.1, q.2)).toFinset
        = ((L'.zipIdx (m + 1)).map fun q => (pairUnion q.1, q.2)).toFinset := by
      have h1 := congrArg (fun S => S.erase (pairUnion p, m)) h
      simp only [Finset.erase_insert (hnot _ _)] at h1
      exact h1
    rw [ih L' (mergePair 𝒜 p) (m + 1) (valid_mergePair hV hL.1) hL.2 hL'.2
      (by simpa using hlen) htail]

/-- **A possible history is determined by the ranked tree it builds.** -/
theorem history_eq_of_clustersOfHistory_eq {𝒜 : Finset (Finset ι)} (hV : Valid 𝒜)
    {L L' : List (Sym2 (Finset ι))} (hL : IsHistory 𝒜 L) (hL' : IsHistory 𝒜 L')
    (hlen : L.length = L'.length) (h : clustersOfHistory L = clustersOfHistory L') : L = L' :=
  history_eq_of_clusters_eq L L' 𝒜 0 hV hL hL' hlen h

/-! ### The ranked tree of a run is read off its history -/

section Run

variable {Λ : ℝ ≃o ℝ} (s : ι → ℝ) (t₀ : ℝ)

/-- With positive clocks, the ranked tree of the finished run is the one whose ranked interior
vertices are those of the history. -/
theorem rankedOfGen_run_eq_iff (hn : 1 ≤ Fintype.card ι)
    (E : Fin (Fintype.card ι - 1) → Sym2 (Finset ι) → ℝ) (hE : ∀ i p, 0 < E i p)
    (r : RankedTree ι) (hr : r.tips = Finset.univ) :
    rankedOfGen (run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E) = some r ↔
      r.rankedClusters
        = clustersOfHistory (history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E) := by
  obtain ⟨t, ht, hG, hd, hrc⟩ := exists_timeTree_run s t₀ hn E hE
  rw [rankedOfGen_eq t ht hG hd, Option.some.injEq]
  constructor
  · rintro rfl; exact hrc
  · intro h
    refine RankedTree.ext_rankedClusters ?_ ?_
    · rw [TimeTree.tips_toRanked, ht, hr]
    · rw [hrc, h]; rfl

/-- With positive clocks some ranked tree on all the tips has the ranked interior vertices of the
history. -/
theorem exists_rankedOfGen_run (hn : 1 ≤ Fintype.card ι)
    (E : Fin (Fintype.card ι - 1) → Sym2 (Finset ι) → ℝ) (hE : ∀ i p, 0 < E i p) :
    ∃ r : RankedTree ι, r.tips = Finset.univ ∧
      r.rankedClusters
        = clustersOfHistory (history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E) := by
  obtain ⟨t, ht, hG, hd, hrc⟩ := exists_timeTree_run s t₀ hn E hE
  exact ⟨t.toRanked hd, by rw [TimeTree.tips_toRanked, ht], hrc⟩

end Run

/-! ### Equal shares of a total of one -/

/-- If `N` quantities, each at most `1 / N`, add up to one, each is `1 / N`. -/
theorem eq_inv_of_sum_eq_one {α : Type*} [Fintype α] (f : α → ℝ≥0∞) (N : ℕ)
    (hN : Fintype.card α = N) (hle : ∀ a, f a ≤ (N : ℝ≥0∞)⁻¹) (hsum : ∑ a, f a = 1) (a : α) :
    f a = (N : ℝ≥0∞)⁻¹ := by
  by_contra hne
  have hlt : f a < (N : ℝ≥0∞)⁻¹ := lt_of_le_of_ne (hle a) hne
  have hN0 : 0 < N := by
    rw [← hN]; exact Fintype.card_pos_iff.2 ⟨a⟩
  have hNtop : ((N : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    rw [Ne, ENNReal.inv_eq_top]; exact_mod_cast hN0.ne'
  have hfin : ∀ b, f b ≠ ⊤ := fun b => ne_top_of_le_ne_top hNtop (hle b)
  have hinv : ((N : ℝ≥0∞)⁻¹).toReal = (N : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have h1 : ∑ b, (f b).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun b _ => hfin b, hsum, ENNReal.toReal_one]
  have h2 : ∑ b, (f b).toReal < ∑ _b : α, (N : ℝ)⁻¹ := by
    refine Finset.sum_lt_sum (fun b _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
    · rw [← hinv]; exact ENNReal.toReal_mono hNtop (hle b)
    · rw [← hinv]; exact (ENNReal.toReal_lt_toReal (hfin a) hNtop).2 hlt
  rw [h1, Finset.sum_const, Finset.card_univ, hN, nsmul_eq_mul,
    mul_inv_cancel₀ (by exact_mod_cast hN0.ne')] at h2
  exact lt_irrefl _ h2

/-! ### The law of the ranked tree -/

section Law

variable {Λ : ℝ ≃o ℝ} (s : ι → ℝ) (t₀ : ℝ)

/-- The clocks whose history builds the ranked tree `r`. -/
def historyEvent (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ) (r : RankedTree ι) :
    Set (Fin (Fintype.card ι - 1) → Sym2 (Finset ι) → ℝ) :=
  {E | r.rankedClusters
    = clustersOfHistory (history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E)}

/-- Membership of the event of a ranked tree, unfolded. -/
theorem mem_historyEvent {r : RankedTree ι} {E : Fin (Fintype.card ι - 1) → Sym2 (Finset ι) → ℝ} :
    E ∈ historyEvent Λ s t₀ r ↔ r.rankedClusters
      = clustersOfHistory (history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E) :=
  Iff.rfl

/-- The event of a ranked tree is empty or the event of one possible history. -/
theorem historyEvent_eq (hn : 1 ≤ Fintype.card ι) (r : RankedTree ι) :
    historyEvent Λ s t₀ r = ∅ ∨ ∃ L, IsHistory (singletons ι) L ∧ L.length = Fintype.card ι - 1 ∧
      historyEvent Λ s t₀ r
        = {E | history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E = L} := by
  have hH : ∀ E : Fin (Fintype.card ι - 1) → Sym2 (Finset ι) → ℝ,
      IsHistory (singletons ι) (history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E) ∧
      (history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E).length
        = Fintype.card ι - 1 := fun E =>
    isHistory_history_of_valid Λ _ _ _ _ E valid_singletons (by rw [card_singletons_eq]; omega)
  rcases Set.eq_empty_or_nonempty (historyEvent Λ s t₀ r) with h | ⟨E₀, hE₀⟩
  · exact Or.inl h
  · refine Or.inr ⟨_, (hH E₀).1, (hH E₀).2, ?_⟩
    ext E
    constructor
    · intro hE
      exact history_eq_of_clustersOfHistory_eq valid_singletons (hH E).1 (hH E₀).1
        ((hH E).2.trans (hH E₀).2.symm)
        (((mem_historyEvent s t₀).1 hE).symm.trans ((mem_historyEvent s t₀).1 hE₀))
    · intro hE
      have hE' : history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E
          = history Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E₀ := hE
      rw [mem_historyEvent, hE']
      exact (mem_historyEvent s t₀).1 hE₀

/-- The event of a ranked tree is measurable. -/
theorem measurableSet_historyEvent (hn : 1 ≤ Fintype.card ι) (r : RankedTree ι) :
    MeasurableSet (historyEvent Λ s t₀ r) := by
  rcases historyEvent_eq s t₀ hn r with h | ⟨L, -, -, h⟩
  · rw [h]; exact MeasurableSet.empty
  · rw [h]; exact measurableSet_history_eq Λ _ _ _ t₀ L

/-- With contemporaneous tips the event of a ranked tree has probability at most one over the
number of ranked trees. -/
theorem measure_historyEvent_le (hs : ∀ i j, s i = s j) (hn : 1 ≤ Fintype.card ι)
    (r : RankedTree ι) :
    (Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι)))
        (historyEvent Λ s t₀ r)
      ≤ (((Fintype.card ι).factorial * (Fintype.card ι - 1).factorial
          / 2 ^ (Fintype.card ι - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  rcases historyEvent_eq s t₀ hn r with h | ⟨L, hL, hlen, h⟩
  · rw [h, measure_empty]; exact bot_le
  · rw [h, history_prob_prior s t₀ hs hn L hL hlen, ← Nat.cast_prod, prod_choose_two hn]

/-- With positive clocks the run has the ranked tree `r` exactly when its history builds `r`. -/
theorem ae_mem_iff_historyEvent (hn : 1 ≤ Fintype.card ι) (r : RankedTree ι)
    (hr : r.tips = Finset.univ) :
    ({E | rankedOfGen (run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E) = some r} :
        Set (Fin (Fintype.card ι - 1) → Sym2 (Finset ι) → ℝ))
      =ᵐ[Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι))]
        historyEvent Λ s t₀ r := by
  refine Filter.eventuallyEq_set.2 ?_
  filter_upwards [ae_pos_pi (Fintype.card ι - 1) (Sym2 (Finset ι))] with E hE
  exact rankedOfGen_run_eq_iff s t₀ hn E hE r hr

/-- **The coalescent with contemporaneous tips is uniform on ranked trees.** When all the tips
are sampled at the same time, the ranked tree of the finished run is each ranked tree on the tips
with probability `2 ^ (n - 1) / (n! (n - 1)!)`, one over the number of ranked trees. -/
theorem ranked_uniform_clocks (hs : ∀ i j, s i = s j) (hn : 1 ≤ Fintype.card ι)
    (r : RankedTree ι) (hr : r.tips = Finset.univ) :
    (Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι)))
        {E | rankedOfGen (run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E) = some r}
      = (((Fintype.card ι).factorial * (Fintype.card ι - 1).factorial
          / 2 ^ (Fintype.card ι - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [measure_congr (ae_mem_iff_historyEvent s t₀ hn r hr)]
  have hcard := RankedTree.card_tips_univ (ι := ι) hn
  have hNpos : 0 < (Fintype.card ι).factorial * (Fintype.card ι - 1).factorial
      / 2 ^ (Fintype.card ι - 1) := by
    rw [← prod_choose_two hn]
    refine Finset.prod_pos fun j hj => Nat.choose_pos ?_
    have := Finset.mem_range.1 hj
    omega
  have hfin : Finite {t : RankedTree ι // t.tips = Finset.univ} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact hNpos.ne')
  let _ : Fintype {t : RankedTree ι // t.tips = Finset.univ} := Fintype.ofFinite _
  have hcard' : Fintype.card {t : RankedTree ι // t.tips = Finset.univ}
      = (Fintype.card ι).factorial * (Fintype.card ι - 1).factorial
        / 2 ^ (Fintype.card ι - 1) := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  have hdisj : Pairwise (Function.onFun Disjoint
      fun q : {t : RankedTree ι // t.tips = Finset.univ} => historyEvent Λ s t₀ q.1) := by
    intro q q' hne
    refine Set.disjoint_left.2 fun E hE hE' => hne (Subtype.ext ?_)
    exact RankedTree.ext_rankedClusters (q.2.trans q'.2.symm)
      (((mem_historyEvent s t₀).1 hE).trans ((mem_historyEvent s t₀).1 hE').symm)
  have hcover : (⋃ q : {t : RankedTree ι // t.tips = Finset.univ}, historyEvent Λ s t₀ q.1)
      =ᵐ[Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι))] Set.univ := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_pos_pi (Fintype.card ι - 1) (Sym2 (Finset ι))] with E hE
    obtain ⟨r', hr', hrc⟩ := exists_rankedOfGen_run s t₀ hn E hE
    exact ⟨fun _ => Set.mem_univ E, fun _ => Set.mem_iUnion.2 ⟨⟨r', hr'⟩, hrc⟩⟩
  have hsum : ∑ q : {t : RankedTree ι // t.tips = Finset.univ},
      (Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι)))
        (historyEvent Λ s t₀ q.1) = 1 := by
    have h := measure_iUnion (μ := Measure.pi fun _ : Fin (Fintype.card ι - 1) =>
      clocks (Sym2 (Finset ι))) hdisj fun q => measurableSet_historyEvent s t₀ hn q.1
    rw [tsum_fintype] at h
    rw [← h, measure_congr hcover, measure_univ]
  exact eq_inv_of_sum_eq_one
    (fun q : {t : RankedTree ι // t.tips = Finset.univ} =>
      (Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι)))
        (historyEvent Λ s t₀ q.1)) _ hcard'
    (fun q => measure_historyEvent_le s t₀ hs hn q.1) hsum ⟨r, hr⟩

/-- **The run is a time-tree.** For any sampling times, the finished run is almost surely the
matrix of a time-tree on all the tips with distinct node heights, so its ranked tree is defined. -/
theorem ae_rankedOfGen_isSome_clocks (hn : 1 ≤ Fintype.card ι) :
    ∀ᵐ E ∂(Measure.pi fun _ : Fin (Fintype.card ι - 1) => clocks (Sym2 (Finset ι))),
      ∃ t : TimeTree ι, t.tips = Finset.univ ∧
        t.toGen = run Λ (Fintype.card ι - 1) (singletons ι) (startGen s) t₀ E ∧
        t.DistinctHeights := by
  filter_upwards [ae_pos_pi (Fintype.card ι - 1) (Sym2 (Finset ι))] with E hE
  obtain ⟨t, ht, hG, hd, -⟩ := exists_timeTree_run s t₀ hn E hE
  exact ⟨t, ht, hG, hd⟩

/-! ### Under the law of the matrix -/

/-- Under the law of the matrix, every ranked tree has probability at least one over the number of
ranked trees. -/
theorem le_prior_ranked (hs : ∀ i j, s i = s j) (hn : 1 ≤ Fintype.card ι)
    (r : RankedTree ι) (hr : r.tips = Finset.univ) :
    (((Fintype.card ι).factorial * (Fintype.card ι - 1).factorial
        / 2 ^ (Fintype.card ι - 1) : ℕ) : ℝ≥0∞)⁻¹
      ≤ prior Λ s t₀ {G | rankedOfGen G = some r} := by
  rw [← ranked_uniform_clocks s t₀ hs hn r hr]
  exact Measure.le_map_apply (measurable_run_clocks Λ _ _ _ t₀).aemeasurable
    {G : Gen ι | rankedOfGen G = some r}

/-- **Uniform on ranked trees, under the law of the matrix**, given that the set of matrices with
ranked tree `r` is measurable up to a null set. -/
theorem ranked_uniform_of_nullMeasurableSet (hs : ∀ i j, s i = s j) (hn : 1 ≤ Fintype.card ι)
    (r : RankedTree ι) (hr : r.tips = Finset.univ)
    (hm : NullMeasurableSet {G | rankedOfGen G = some r} (prior Λ s t₀)) :
    prior Λ s t₀ {G | rankedOfGen G = some r}
      = (((Fintype.card ι).factorial * (Fintype.card ι - 1).factorial
          / 2 ^ (Fintype.card ι - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [← ranked_uniform_clocks s t₀ hs hn r hr]
  exact Measure.map_apply₀ (measurable_run_clocks Λ _ _ _ t₀).aemeasurable hm

end Law

end PhyloLean
