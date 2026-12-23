import PhyloLean.Cites
import PhyloLean.Coalescent.PopulationDensity
import PhyloLean.Coalescent.Singletons

/-!
# The conditioned coalescent as a time-changed standard coalescent

For a size `f` (a `SizeFun`) with intensity `I(t) = ∫₀ᵗ du / N(u)` and limit
`I∞ = lim_{t → ∞} I(t) ∈ (0, ∞]` (`SizeFun.intensityLim`), the coalescent with the size `f` is the
standard coalescent (pairs merging at rate `1`, `stdRate`) run in the time of the intensity. When
`I∞ < ∞`, as for an exponential size with a negative growth rate, the standard coalescent may not
complete before `I∞`, and completing before `I∞` is exactly what the conditioning of
`PopulationDensity.lean` conditions on.

**Changing heights.** The construction of the coalescent from its clocks commutes with a time
change: the run of the standard coalescent from the state with every height mapped by `Λ` is the
run for `Λ`, with every height mapped by `Λ` (`run_mapGen`). With the tips at `Λ (s i)`
(`startGen_comp`, which needs `Λ 0 = 0`: `startGen` puts `0` off the diagonal), the coalescent with
the time change `Λ` is the image of the standard coalescent under `Λ⁻¹` applied to every height
(`treePrior_eq_map`). A strictly increasing change of heights fixing `0` keeps the clusters, the
ranks and the ranked tree, and maps the heights in order of rank (`rankHeights_mapGen`,
`rankedOfGen_mapGen`).

**Densities.** Pointwise on tree space the density an engine computes for the size `f` is the
product of the rates `N(h)⁻¹` at the coalescence heights `h` times the standard density at the
tree with every height mapped by `I` (`popDens_eq_treeDens`), the Jacobian form of the time change.

**Completion.** By the truncation of `PopulationDensity.lean` (the size `f` up to `T`, constant
beyond, a population function) and the time-change picture for it, the mass of the trees with
every coalescence by `T` is the probability that the standard coalescent with the tips at `I(s i)`
has every coalescence by `I(T)` (`treePrior_truncate_inter_heightsLe`). Letting `T → ∞`:
`Z = popNorm f s 0` is the probability that the standard coalescent completes before `I∞`
(`popNorm_eq`), and the conditioned coalescent is the standard coalescent conditioned on that,
with every height mapped by the inverse of `I` (`coalescentCond_eq_map`).

| Object | Meaning |
|---|---|
| `mapGen φ G` | the genealogy `G` with `φ` applied to every entry |
| `treeMapHeights φ t` | the time-tree `t` with `φ` applied to every height |
| `stdRate` | the standard coalescent: constant size `1` |
| `SizeFun.intensityLim f` | `I∞ = sup_t I(t) ∈ (0, ∞]` |
| `SizeFun.invIntensity f` | a measurable inverse of the intensity: `invIntensity (I x) = x` |
| `heightsBelow c` | the trees whose coalescences are all strictly below `c ∈ [0, ∞]` |

| Theorem | Statement |
|---|---|
| `run_mapGen` | **the run of the standard coalescent from `mapGen Λ T`, `Λ t₀` is `mapGen Λ` of the run for `Λ`** |
| `prior_eq_map`, `treePrior_eq_map` | **for `Λ 0 = 0`, `treePrior Λ s t₀ = (treePrior stdRate (Λ ∘ s) (Λ t₀)).map (treeMapHeights Λ⁻¹)`** |
| `treePrior_popFun_eq_map` | the same for the time change of a population function, `t₀ = 0` |
| `rankHeights_mapGen`, `rankedOfGen_mapGen` | a strictly increasing change of heights fixing `0` maps the heights in order of rank and keeps the ranked tree |
| `popStepDens_eq_stepDens`, `histDensOf_popStepDens` | the step and history densities for `f` are the rates times the standard densities at the heights mapped by `I` |
| `popDens_eq_treeDens` | **`popDens f s 0 t = (∏_j N(h_j)⁻¹) · treeDens 1 (I ∘ s) 0 (treeMapHeights I t)`** |
| `treePrior_inter_heightsLe` | the trees in `A` with coalescences by `T`, under `Λ`, are the standard trees with coalescences by `Λ T` mapped into `A` |
| `treePrior_truncate_inter_heightsLe` | the same for `f.truncate T`, with the tips at `I(s i)` and any inverse `ψ` of `I` |
| `popNorm_eq` | **`popNorm f s 0 = treePrior stdRate (I ∘ s) 0 (heightsBelow I∞)`: `Z = P(T_MRCA < I∞)`** |
| `popNorm_eq_one_of_intensityLim` | `I∞ = ∞ → Z = 1` (the converse, for at least two tips: `popNorm_eq_one_iff`, `PopulationRecursion.lean`) |
| `coalescentCond_apply_eq` | **`coalescentCond f s 0 A = P₁{t ∈ heightsBelow I∞, ψ(t) ∈ A} / P₁(heightsBelow I∞)`** |
| `coalescentCond_eq_map` | **`coalescentCond f s 0 = Z⁻¹ • (P₁.restrict (heightsBelow I∞)).map (treeMapHeights I⁻¹)`** |
-/

open MeasureTheory ProbabilityTheory Finset Set Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Changing the heights of a genealogy -/

/-- The genealogy with `φ` applied to every entry: sampling times and coalescence heights. -/
def mapGen (φ : ℝ → ℝ) (G : Gen ι) : Gen ι := fun i j => φ (G i j)

@[simp] theorem mapGen_apply (φ : ℝ → ℝ) (G : Gen ι) (i j : ι) : mapGen φ G i j = φ (G i j) :=
  rfl

theorem mapGen_mapGen (φ ψ : ℝ → ℝ) (G : Gen ι) : mapGen φ (mapGen ψ G) = mapGen (φ ∘ ψ) G :=
  rfl

theorem measurable_mapGen {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable (mapGen (ι := ι) φ) :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => hφ.comp (measurable_entry i j)

theorem map_fold_max_of_monotone {α : Type*} {φ : ℝ → ℝ} (hφ : Monotone φ) (S : Finset α) (b : ℝ)
    (g : α → ℝ) : φ (S.fold max b g) = S.fold max (φ b) (φ ∘ g) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.fold_insert ha, Finset.fold_insert ha, hφ.map_max, ih]; rfl

theorem birth_mapGen {φ : ℝ → ℝ} (hφ : Monotone φ) (T : Gen ι) (X : Finset ι) (t : ℝ) :
    birth (mapGen φ T) X (φ t) = φ (birth T X t) := by
  unfold birth
  rw [map_fold_max_of_monotone hφ]
  rfl

theorem pairStart_mapGen {φ : ℝ → ℝ} (hφ : Monotone φ) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) : pairStart (mapGen φ T) (φ t₀) p = φ (pairStart T t₀ p) := by
  induction p using Sym2.ind with
  | _ X Y => rw [pairStart_mk, pairStart_mk, birth_mapGen hφ, birth_mapGen hφ, hφ.map_max]

theorem mergeGen_mapGen (φ : ℝ → ℝ) (T : Gen ι) (σ : ℝ) (X Y : Finset ι) :
    mapGen φ (mergeGen T σ X Y) = mergeGen (mapGen φ T) (φ σ) X Y := by
  funext i j
  simp only [mapGen, mergeGen]
  split_ifs <;> rfl

/-- A state with `φ` applied to its genealogy and its time. -/
def mapState (φ : ℝ → ℝ) (x : Finset (Finset ι) × Gen ι × ℝ) : Finset (Finset ι) × Gen ι × ℝ :=
  (x.1, mapGen φ x.2.1, φ x.2.2)

theorem mergeState_mapGen (φ : ℝ → ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (σ : ℝ)
    (p : Sym2 (Finset ι)) :
    mergeState 𝒜 (mapGen φ T) (φ σ) p = mapState φ (mergeState 𝒜 T σ p) := by
  induction p using Sym2.ind with
  | _ X Y => simp only [mergeState_mk, mapState, mergeGen_mapGen]

/-- Composing the times of the clocks with a strictly increasing map does not change which clock
rings first, and maps the time at which it rings. -/
theorem firstAlarm_comp {K : Type*} (ok : K → Prop) (τ : K → ℝ) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (l : List K) (k₀ : K) (hk₀ : ¬ ok k₀) :
    (firstAlarm ok (φ ∘ τ) l k₀).2 = (firstAlarm ok τ l k₀).2 ∧
      (ok (firstAlarm ok τ l k₀).2 → (firstAlarm ok (φ ∘ τ) l k₀).1 = φ (firstAlarm ok τ l k₀).1) := by
  induction l with
  | nil => exact ⟨rfl, fun h => absurd h hk₀⟩
  | cons C l ih =>
    obtain ⟨h1, h2⟩ := ih
    have hc : (ok C ∧ (ok (firstAlarm ok (φ ∘ τ) l k₀).2 →
        (φ ∘ τ) C < (firstAlarm ok (φ ∘ τ) l k₀).1))
        ↔ (ok C ∧ (ok (firstAlarm ok τ l k₀).2 → τ C < (firstAlarm ok τ l k₀).1)) := by
      rw [h1]
      refine and_congr_right fun _ => imp_congr_right fun hok => ?_
      rw [h2 hok, Function.comp_apply, hφ.lt_iff_lt]
    rw [firstAlarm_cons, firstAlarm_cons]
    by_cases h : ok C ∧ (ok (firstAlarm ok τ l k₀).2 → τ C < (firstAlarm ok τ l k₀).1)
    · rw [if_pos (hc.2 h), if_pos h]
      exact ⟨rfl, fun _ => rfl⟩
    · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]
      exact ⟨h1, h2⟩

/-- The standard coalescent: constant size `1`, each pair of lineages merges at rate `1`. -/
noncomputable abbrev stdRate : ℝ ≃o ℝ := constRate 1 one_pos

theorem ring_stdRate (a x : ℝ) : ring stdRate a x = a + x := by
  rw [ring_constRate, one_mul]

theorem pairRing_mapGen (Λ : ℝ ≃o ℝ) (T : Gen ι) (t₀ : ℝ) (E : Sym2 (Finset ι) → ℝ) :
    pairRing stdRate (mapGen Λ T) (Λ t₀) E = Λ ∘ pairRing Λ T t₀ E := by
  funext p
  simp only [pairRing, Function.comp_apply, ring_stdRate,
    pairStart_mapGen Λ.monotone, apply_ring]

theorem firstPair_mapGen (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Sym2 (Finset ι) → ℝ) :
    (firstPair stdRate 𝒜 (mapGen Λ T) (Λ t₀) E).2 = (firstPair Λ 𝒜 T t₀ E).2 ∧
      (IsPair 𝒜 (firstPair Λ 𝒜 T t₀ E).2 →
        (firstPair stdRate 𝒜 (mapGen Λ T) (Λ t₀) E).1 = Λ (firstPair Λ 𝒜 T t₀ E).1) := by
  unfold firstPair
  rw [pairRing_mapGen]
  exact firstAlarm_comp _ _ Λ.strictMono _ _ (not_isPair_diag 𝒜 ∅)

/-- **One coalescence commutes with the time change**: the step of the standard coalescent from
the state with heights `Λ` of the heights is the step for `Λ`, with `Λ` applied. -/
theorem step_mapGen (Λ : ℝ ≃o ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Sym2 (Finset ι) → ℝ) :
    step stdRate 𝒜 (mapGen Λ T) (Λ t₀) E = mapState Λ (step Λ 𝒜 T t₀ E) := by
  obtain ⟨h1, h2⟩ := firstPair_mapGen Λ 𝒜 T t₀ E
  unfold step
  rw [h1]
  split_ifs with h
  · rw [h2 h, mergeState_mapGen]
  · rfl

/-- **The construction of the coalescent commutes with the time change.** -/
theorem run_mapGen (Λ : ℝ ≃o ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Fin k → Sym2 (Finset ι) → ℝ),
    run stdRate k 𝒜 (mapGen Λ T) (Λ t₀) E = mapGen Λ (run Λ k 𝒜 T t₀ E)
  | 0, _, _, _, _ => rfl
  | k + 1, 𝒜, T, t₀, E => by
    simp only [run]
    rw [step_mapGen]
    exact run_mapGen Λ k _ _ _ _

theorem startGen_comp {φ : ℝ → ℝ} (h0 : φ 0 = 0) (s : ι → ℝ) :
    startGen (φ ∘ s) = mapGen φ (startGen s) := by
  funext i j
  simp only [startGen, mapGen, Function.comp_apply]
  split_ifs <;> simp [h0]

/-- **The coalescent with the time change `Λ` is the standard coalescent with the heights mapped
by `Λ⁻¹`**, the tips at `Λ (s i)`, when `Λ 0 = 0`. -/
theorem prior_eq_map (Λ : ℝ ≃o ℝ) (h0 : Λ 0 = 0) (s : ι → ℝ) (t₀ : ℝ) :
    prior Λ s t₀ = (prior stdRate (Λ ∘ s) (Λ t₀)).map (mapGen Λ.symm) := by
  have h : (prior Λ s t₀).map (mapGen Λ) = prior stdRate (Λ ∘ s) (Λ t₀) := by
    unfold prior coal
    rw [Measure.map_map (measurable_mapGen (measurable_orderIso Λ))
      (measurable_run_clocks _ _ _ _ _), startGen_comp h0]
    congr 1
    funext E
    exact (run_mapGen Λ _ _ _ _ _).symm
  rw [← h, Measure.map_map (measurable_mapGen (measurable_orderIso Λ.symm))
    (measurable_mapGen (measurable_orderIso Λ))]
  have e : (mapGen (ι := ι) Λ.symm ∘ mapGen Λ) = id := by
    funext G i j
    simp
  rw [e, Measure.map_id]

/-- The time-tree with `φ` applied to every height. -/
noncomputable def treeMapHeights [Nonempty ι] (φ : ℝ → ℝ) (t : TimeTree ι) : TimeTree ι :=
  treeOfGen (mapGen φ t.toGen)

theorem measurable_treeMapHeights [Nonempty ι] {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (treeMapHeights (ι := ι) φ) :=
  measurable_treeOfGen.comp ((measurable_mapGen hφ).comp TimeTree.measurable_toGen)

/-- **The time-change picture**: the coalescent with the time change `Λ` (`Λ 0 = 0`) is the image
of the standard coalescent, with the tips at `Λ (s i)`, under `Λ⁻¹` applied to every height. -/
@[cites kingman1982b slatkin1991 griffiths1994 griffiths1998
  "a varying population size as a time change `Λ = ∫ 1/N`, and the density `Λ'(σ) exp(-…)`"
  "Sources: Kingman 1982b (p. 31); Slatkin and Hudson 1991; Griffiths and Tavaré 1994; Griffiths \
  and Tavaré 1998, eq. (2.1). Kingman's is a remark at the end of his Section 2, in discrete \
  generations: each generation takes the time `1/N`. Griffiths and Tavaré (1998), eq. (2.1), \
  state the time change for the number of lineages, `A_n^ν(t) = A_n(∫₀ᵗ ν(u) du)`; here it is \
  for the whole tree, with dated tips (`treePrior_eq_map`)"
  with PhyloLean.treePrior_eq_withDensity_var]
theorem treePrior_eq_map [Nonempty ι] (Λ : ℝ ≃o ℝ) (h0 : Λ 0 = 0) (s : ι → ℝ) (t₀ : ℝ) :
    treePrior Λ s t₀ = (treePrior stdRate (Λ ∘ s) (Λ t₀)).map (treeMapHeights Λ.symm) := by
  unfold treePrior
  rw [Measure.map_map (measurable_treeMapHeights (measurable_orderIso _)) measurable_treeOfGen,
    prior_eq_map Λ h0, Measure.map_map measurable_treeOfGen
      (measurable_mapGen (measurable_orderIso _))]
  refine Measure.map_congr ?_
  filter_upwards [ae_toGen_treeOfGen (Λ := stdRate) (Λ ∘ s) (Λ t₀)] with G hG
  simp only [Function.comp_apply, treeMapHeights, hG]

/-! ### Heights in order of rank under a change of heights -/

section Clusters

variable {φ : ℝ → ℝ}

theorem isCluster_mapGen (hφ : StrictMono φ) (U : Finset ι) (G : Gen ι) (B : Finset ι) :
    IsCluster U (mapGen φ G) B ↔ IsCluster U G B := by
  unfold IsCluster
  simp only [mapGen_apply, hφ.lt_iff_lt]

theorem clustersOfGen_mapGen (hφ : StrictMono φ) (G : Gen ι) :
    clustersOfGen (mapGen φ G) = clustersOfGen G := by
  ext B
  rw [mem_clustersOfGen, mem_clustersOfGen, isCluster_mapGen hφ]

theorem interiorClustersOfGen_mapGen (hφ : StrictMono φ) (G : Gen ι) :
    interiorClustersOfGen (mapGen φ G) = interiorClustersOfGen G := by
  unfold interiorClustersOfGen
  rw [clustersOfGen_mapGen hφ]

theorem clusterHeight_mapGen (hφ : Monotone φ) (h0 : φ 0 = 0) (G : Gen ι) (B : Finset ι) :
    clusterHeight (mapGen φ G) B = φ (clusterHeight G B) := by
  unfold clusterHeight
  split_ifs with h
  · rw [Finset.apply_sup'_eq_sup'_comp h φ fun x y => hφ.map_max]
    rfl
  · exact h0.symm

theorem rankedClustersOfGen_mapGen (hφ : StrictMono φ) (h0 : φ 0 = 0) (G : Gen ι) :
    rankedClustersOfGen (mapGen φ G) = rankedClustersOfGen G := by
  unfold rankedClustersOfGen
  rw [interiorClustersOfGen_mapGen hφ]
  simp only [clusterHeight_mapGen hφ.monotone h0, hφ.lt_iff_lt]

/-- **The heights in order of rank are mapped by a strictly increasing `φ` with `φ 0 = 0`**, when
the cluster heights are distinct. -/
theorem rankHeights_mapGen (hφ : StrictMono φ) (h0 : φ 0 = 0) {G : Gen ι}
    (hd : DistinctClusterHeights G) (k : ℕ) :
    rankHeights (mapGen φ G) k = φ ∘ rankHeights G k := by
  classical
  funext j
  simp only [rankHeights, Function.comp_apply, rankedClustersOfGen_mapGen hφ h0,
    clusterHeight_mapGen hφ.monotone h0]
  by_cases hex : ∃ B, (B, (j : ℕ)) ∈ rankedClustersOfGen G
  · obtain ⟨B, hB⟩ := hex
    have hu : ∀ B', B' ≠ B → (B', (j : ℕ)) ∉ rankedClustersOfGen G := fun B' hne hB' => by
      obtain ⟨h1, e1⟩ := mem_rankedClustersOfGen_iff.1 hB
      obtain ⟨h2, e2⟩ := mem_rankedClustersOfGen_iff.1 hB'
      exact hne (eq_of_rankOf_eq hd h2 h1 (e2.symm.trans e1))
    rw [Finset.sum_eq_single B (fun B' _ hne => if_neg (hu B' hne))
        (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single B (fun B' _ hne => if_neg (hu B' hne))
        (fun h => absurd (Finset.mem_univ _) h), if_pos hB, if_pos hB]
  · push Not at hex
    rw [Finset.sum_eq_zero fun B _ => if_neg (hex B), Finset.sum_eq_zero fun B _ => if_neg (hex B),
      h0]

end Clusters

/-! ### The sampling times are kept -/

/-- The construction does not change the diagonal: the sampling times. -/
theorem run_diag (Λ : ℝ ≃o ℝ) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (E : Fin k → Sym2 (Finset ι) → ℝ), Valid 𝒜 → ∀ i, run Λ k 𝒜 T t₀ E i i = T i i
  | 0, _, _, _, _ => fun _ _ => rfl
  | k + 1, 𝒜, T, t₀, E => fun h𝒜 i => by
    simp only [run]
    by_cases hp : ∃ p, IsPair 𝒜 p
    · obtain ⟨X, Y, hX, hY, hXY, -, hstep⟩ := step_eq Λ 𝒜 T t₀ hp (E 0)
      rw [hstep, run_diag Λ k _ _ _ _ (h𝒜.mergeBlocks hX hY hXY)]
      simp only [mergeGen]
      rw [if_neg]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Finset.disjoint_left.1 (h𝒜.disjoint X hX Y hY hXY) h1 h2
      · exact Finset.disjoint_left.1 (h𝒜.disjoint X hX Y hY hXY) h2 h1
    · have hstep : step Λ 𝒜 T t₀ (E 0) = (𝒜, T, t₀) := by
        unfold step
        rw [if_neg fun h => hp ⟨_, h⟩]
      rw [hstep]
      exact run_diag Λ k _ _ _ _ h𝒜 i

theorem ae_prior_diag (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ) :
    ∀ᵐ G ∂prior Λ s t₀, ∀ i, G i i = s i := by
  have hS : MeasurableSet {G : Gen ι | ∀ i, G i i = s i} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_entry i i) measurable_const
  unfold prior coal
  rw [ae_map_iff (measurable_run_clocks _ _ _ _ _).aemeasurable hS]
  refine Filter.Eventually.of_forall fun E i => ?_
  rw [run_diag Λ _ _ _ _ _ valid_singletons]
  simp [startGen]

theorem ae_treePrior_diag [Nonempty ι] (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ) :
    ∀ᵐ t ∂treePrior Λ s t₀, ∀ i, t.toGen i i = s i := by
  have h := ae_prior_diag Λ s t₀
  rw [← map_toGen_treePrior] at h
  exact ae_of_ae_map TimeTree.measurable_toGen.aemeasurable h

/-- Every entry of the matrix of a tree with distinct heights is a sampling time, a height in
order of rank, or `0`. -/
theorem entry_le_of_rankHeights_le {G : Gen ι}
    (hG : ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧ t.DistinctHeights) {c : ℝ}
    (hc0 : 0 ≤ c) (hdiag : ∀ i, G i i ≤ c)
    (hrh : ∀ j, rankHeights G (Fintype.card ι - 1) j ≤ c) (a b : ι) : G a b ≤ c := by
  obtain ⟨t, ht, rfl, hd⟩ := hG
  have e := congrFun (congrFun (genOf_rankHeights t ht hd) a) b
  rw [← e]
  unfold genOf
  split_ifs
  · exact hdiag a
  · exact hrh _
  · exact hc0

/-! ### The trees below a height, under the time change -/

/-- **The trees with every coalescence by `T`, under the time change.** For `Λ 0 = 0`, the
probability under the coalescent with the time change `Λ` of the trees in `A` with every
coalescence by `T` is the probability under the standard coalescent, with the tips at `Λ (s i)`,
that every coalescence is by `Λ T` and the tree with the heights mapped by `Λ⁻¹` is in `A`. -/
theorem treePrior_inter_heightsLe [Nonempty ι] (Λ : ℝ ≃o ℝ) (h0 : Λ 0 = 0) (s : ι → ℝ)
    {A : Set (TimeTree ι)} (hA : MeasurableSet A) (T : ℝ) :
    treePrior Λ s 0 (A ∩ heightsLe T)
      = treePrior stdRate (Λ ∘ s) 0 {t | treeMapHeights Λ.symm t ∈ A ∧ t ∈ heightsLe (Λ T)} := by
  have hm := hA.inter (measurableSet_heightsLe T)
  have hs0 : Λ.symm 0 = 0 := by rw [Λ.symm_apply_eq, h0]
  have hP : ∀ᵐ G ∂prior stdRate (Λ ∘ s) 0,
      (treeOfGen (mapGen Λ.symm G)).toGen = mapGen Λ.symm G ∧ DistinctClusterHeights G := by
    have h1 : ∀ᵐ G ∂prior stdRate (Λ ∘ s) 0, ∃ t : TimeTree ι, t.tips = Finset.univ ∧
        t.toGen = mapGen Λ.symm G ∧ t.DistinctHeights := by
      have h := ae_isTimeTree_prior (Λ := Λ) s 0 Fintype.card_pos
      rw [prior_eq_map Λ h0, h0] at h
      exact ae_of_ae_map (measurable_mapGen (measurable_orderIso _)).aemeasurable h
    filter_upwards [h1, ae_isTimeTree_prior (Λ := stdRate) (Λ ∘ s) 0 Fintype.card_pos]
      with G hG1 hG2
    obtain ⟨t, ht, htG, -⟩ := hG1
    obtain ⟨u, hu, rfl, hd⟩ := hG2
    exact ⟨toGen_treeOfGen ⟨t, ht, htG⟩, (TimeTree.distinctClusterHeights_toGen_iff u hu).2 hd⟩
  rw [← map_toGen_treePrior] at hP
  have hT := ae_of_ae_map TimeTree.measurable_toGen.aemeasurable hP
  rw [treePrior_eq_map Λ h0, h0,
    Measure.map_apply (measurable_treeMapHeights (measurable_orderIso _)) hm]
  refine measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [hT] with t ht
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, heightsLe]
  rw [treeMapHeights, ht.1, rankHeights_mapGen Λ.symm.strictMono hs0 ht.2]
  simp only [Function.comp_apply, OrderIso.symm_apply_le]

/-- **The time-change picture for a population function**: the coalescent with the size `g` is
the standard coalescent, with the tips at the intensities `I(s i)`, with every height mapped by the
inverse of the intensity. -/
theorem treePrior_popFun_eq_map [Nonempty ι] (g : PopFun) (s : ι → ℝ) :
    treePrior g.timeChange s 0
      = (treePrior stdRate (g.intensity ∘ s) 0).map (treeMapHeights g.timeChange.symm) := by
  have h0 : g.timeChange 0 = 0 := intervalIntegral.integral_same
  have h := treePrior_eq_map g.timeChange h0 s 0
  rw [h0] at h
  exact h

/-! ### The limit of the intensity and its inverse -/

namespace SizeFun

variable (f : SizeFun)

theorem intensity_zero : f.intensity 0 = 0 := intervalIntegral.integral_same

theorem intensity_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f.intensity t :=
  f.intensity_zero ▸ f.strictMono_intensity.monotone ht

/-- The limit `I∞ = lim_{t → ∞} I(t) = ∫₀^∞ du / N(u) ∈ (0, ∞]` of the intensity. -/
noncomputable def intensityLim : ℝ≥0∞ := ⨆ t, ENNReal.ofReal (f.intensity t)

/-- A height is below the intensity at some age exactly when it is below its limit. -/
theorem exists_le_intensity_iff (x : ℝ) :
    (∃ T, x ≤ f.intensity T) ↔ ENNReal.ofReal x < f.intensityLim := by
  constructor
  · rintro ⟨T, hT⟩
    have h1 : f.intensity T < f.intensity (max T 0 + 1) :=
      f.strictMono_intensity (by linarith [le_max_left T 0])
    have h2 : 0 < f.intensity (max T 0 + 1) :=
      lt_of_le_of_lt (f.intensity_nonneg (le_max_right T 0))
        (f.strictMono_intensity (by linarith))
    exact ((ENNReal.ofReal_lt_ofReal_iff h2).2 (hT.trans_lt h1)).trans_le
      (le_iSup (fun t => ENNReal.ofReal (f.intensity t)) _)
  · intro h
    obtain ⟨t, ht⟩ := lt_iSup_iff.1 h
    exact ⟨t, ((ENNReal.ofReal_lt_ofReal_iff').1 ht).1.le⟩

theorem truncate_timeChange_apply (T : ℝ) {t : ℝ} (ht : t ≤ max T 0) :
    (f.truncate T).timeChange t = f.intensity t :=
  f.truncSize_intensity ht

theorem truncate_timeChange_zero (T : ℝ) : (f.truncate T).timeChange 0 = 0 :=
  (f.truncate_timeChange_apply T (le_max_right T 0)).trans f.intensity_zero

/-- An inverse of the intensity: `invIntensity (I x) = x` (`invIntensity_intensity`). Beyond the
limit `I∞` its values are of no consequence. -/
noncomputable def invIntensity (y : ℝ) : ℝ :=
  ⨆ n : ℕ, min ((f.truncate n).timeChange.symm y) n

theorem measurable_invIntensity : Measurable f.invIntensity :=
  Measurable.iSup fun _ => (measurable_orderIso _).min measurable_const

theorem invIntensity_intensity (x : ℝ) : f.invIntensity (f.intensity x) = x := by
  have he : ∀ n : ℕ, x ≤ n → (f.truncate n).timeChange.symm (f.intensity x) = x := fun n hn => by
    rw [← f.truncate_timeChange_apply n (le_max_of_le_left hn), OrderIso.symm_apply_apply]
  have hb : ∀ n : ℕ, min ((f.truncate n).timeChange.symm (f.intensity x)) n ≤ x := fun n => by
    by_cases hn : x ≤ n
    · rw [he n hn]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (not_le.1 hn).le
  refine le_antisymm (ciSup_le hb) ?_
  obtain ⟨n, hn⟩ := exists_nat_ge x
  refine le_ciSup_of_le ⟨x, ?_⟩ n ?_
  · rintro _ ⟨m, rfl⟩; exact hb m
  · rw [he n hn]; exact le_min le_rfl hn

end SizeFun

/-! ### The density of a population size as a time-changed standard density -/

section TreeMap

variable {φ : ℝ → ℝ}

theorem isTreeGen_mapGen (hφ : StrictMono φ) (U : Finset ι) (G : Gen ι) :
    IsTreeGen U (mapGen φ G) ↔ IsTreeGen U G := by
  unfold IsTreeGen
  simp only [mapGen_apply, hφ.lt_iff_lt, hφ.injective.eq_iff]

theorem distinctClusterHeights_mapGen (hφ : StrictMono φ) (h0 : φ 0 = 0) (G : Gen ι) :
    DistinctClusterHeights (mapGen φ G) ↔ DistinctClusterHeights G := by
  unfold DistinctClusterHeights
  simp only [interiorClustersOfGen_mapGen hφ, clusterHeight_mapGen hφ.monotone h0,
    hφ.injective.eq_iff]

/-- A strictly increasing change of heights fixing `0` takes the matrix of a tree with distinct
heights to the matrix of a tree with distinct heights. -/
theorem exists_distinct_mapGen (hφ : StrictMono φ) (h0 : φ 0 = 0) {G : Gen ι}
    (hG : ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧ t.DistinctHeights) :
    ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = mapGen φ G ∧ t.DistinctHeights := by
  rw [exists_timeTree_distinct_iff] at hG ⊢
  rwa [isTreeGen_mapGen hφ, distinctClusterHeights_mapGen hφ h0]

/-- **A strictly increasing change of heights fixing `0` does not change the ranked tree.** -/
theorem rankedOfGen_mapGen (hφ : StrictMono φ) (h0 : φ 0 = 0) {G : Gen ι}
    (hG : ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧ t.DistinctHeights) :
    rankedOfGen (mapGen φ G) = rankedOfGen G := by
  obtain ⟨t', ht', ht'G, hd'⟩ := exists_distinct_mapGen hφ h0 hG
  obtain ⟨t, ht, rfl, hd⟩ := hG
  have e := rankedOfGen_eq t ht rfl hd
  have e' := rankedOfGen_eq t' ht' ht'G hd'
  rw [e, e']
  congr 1
  refine RankedTree.ext_rankedClusters (by rw [TimeTree.tips_toRanked, TimeTree.tips_toRanked,
    ht, ht']) ?_
  rw [← rankedClustersOfGen_of_rankedOfGen e, ← rankedClustersOfGen_of_rankedOfGen e',
    rankedClustersOfGen_mapGen hφ h0]

end TreeMap

/-- **The density of a coalescence for a size is the rate times the standard density in the time
of the intensity**: `N(σ)⁻¹` times the density of the standard coalescent at `I(σ)`, from the
state with every height mapped by `I`. -/
theorem popStepDens_eq_stepDens (f : SizeFun) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) (σ : ℝ) :
    popStepDens f 𝒜 T t₀ p σ = ENNReal.ofReal (f.rate σ) *
      stepDens 1 𝒜 (mapGen f.intensity T) (f.intensity t₀) p (f.intensity σ) := by
  unfold popStepDens stepDens
  congr 2
  funext q
  exact (pairStart_mapGen f.strictMono_intensity.monotone T t₀ q).symm

/-- Along a history: the product of the rates at the heights, times the standard density at the
heights mapped by the intensity. -/
theorem histDensOf_popStepDens (f : SizeFun) : ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t₀ : ℝ) (L : List (Sym2 (Finset ι))) (x : Fin k → ℝ),
    histDensOf (popStepDens f) k 𝒜 T t₀ L x = (∏ i, ENNReal.ofReal (f.rate (x i))) *
      histDensOf (stepDens 1) k 𝒜 (mapGen f.intensity T) (f.intensity t₀) L (f.intensity ∘ x)
  | 0, _, _, _, _, _ => by simp [histDensOf]
  | k + 1, _, _, _, [], _ => by simp [histDensOf]
  | k + 1, 𝒜, T, t₀, p :: L, x => by
    simp only [histDensOf]
    rw [histDensOf_popStepDens f k, popStepDens_eq_stepDens, Fin.prod_univ_succ]
    have e : (mergeState 𝒜 (mapGen f.intensity T) ((f.intensity ∘ x) 0) p).2.1
        = mapGen f.intensity (mergeState 𝒜 T (x 0) p).2.1 := by
      rw [Function.comp_apply, mergeState_mapGen]; rfl
    rw [e]
    simp only [Function.comp_def]
    ring

/-- **The density of a size is a time-changed standard density** (pointwise, on tree space): at a
tree `t` on all the tips with distinct heights, `popDens f s 0 t` is the product of the rates
`N(h)⁻¹` at the coalescence heights `h` of `t`, times the density of the standard coalescent, with
the tips at `I(s i)`, at the tree with every height mapped by the intensity `I`. -/
theorem popDens_eq_treeDens [Nonempty ι] (f : SizeFun) (s : ι → ℝ) {t : TimeTree ι}
    (ht : t.tips = Finset.univ) (hd : t.DistinctHeights) :
    popDens f s 0 t
      = (∏ j, ENNReal.ofReal (f.rate (rankHeights t.toGen (Fintype.card ι - 1) j))) *
        treeDens 1 (f.intensity ∘ s) 0 (treeMapHeights f.intensity t) := by
  have hI := f.strictMono_intensity
  have hG : ∃ u : TimeTree ι, u.tips = Finset.univ ∧ u.toGen = t.toGen ∧ u.DistinctHeights :=
    ⟨t, ht, rfl, hd⟩
  obtain ⟨u, hu, huG, -⟩ := exists_distinct_mapGen hI f.intensity_zero hG
  have hT : (treeMapHeights f.intensity t).toGen = mapGen f.intensity t.toGen :=
    toGen_treeOfGen ⟨u, hu, huG⟩
  have hdc : DistinctClusterHeights t.toGen := (TimeTree.distinctClusterHeights_toGen_iff t ht).2 hd
  rw [treeDens_eq_treeDensOf, popDens]
  unfold treeDensOf
  rw [hT, rankedOfGen_mapGen hI f.intensity_zero hG, rankHeights_mapGen hI f.intensity_zero hdc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · unfold rankDensOf
    rw [histDensOf_popStepDens, startGen_comp f.intensity_zero, f.intensity_zero]
  · rw [mul_zero]

/-- The trees whose coalescences, in order of rank, are all strictly below `c ∈ [0, ∞]`. -/
def heightsBelow (c : ℝ≥0∞) : Set (TimeTree ι) :=
  {t | ∀ i, ENNReal.ofReal (rankHeights t.toGen (Fintype.card ι - 1) i) < c}

theorem measurableSet_heightsBelow (c : ℝ≥0∞) : MeasurableSet (heightsBelow (ι := ι) c) := by
  simp only [heightsBelow, Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt
    (ENNReal.measurable_ofReal.comp
      (((measurable_pi_apply i).comp (measurable_rankHeights _)).comp TimeTree.measurable_toGen))
    measurable_const

theorem iUnion_heightsLe_intensity (f : SizeFun) :
    ⋃ T, heightsLe (ι := ι) (f.intensity T) = heightsBelow f.intensityLim := by
  ext t
  simp only [mem_iUnion, heightsLe, heightsBelow, mem_setOf_eq]
  constructor
  · rintro ⟨T, hT⟩ i
    exact (f.exists_le_intensity_iff _).1 ⟨T, hT i⟩
  · intro h
    have h' : ∀ i, ∀ᶠ T in atTop,
        rankHeights t.toGen (Fintype.card ι - 1) i ≤ f.intensity T := fun i => by
      obtain ⟨T, hT⟩ := (f.exists_le_intensity_iff _).2 (h i)
      exact (eventually_ge_atTop T).mono fun T' hT' =>
        hT.trans (f.strictMono_intensity.monotone hT')
    exact (eventually_all.2 h').exists

theorem monotone_heightsLe_intensity (f : SizeFun) :
    Monotone fun T => heightsLe (ι := ι) (f.intensity T) :=
  fun _ _ hab => monotone_heightsLe (f.strictMono_intensity.monotone hab)

/-! ### The truncated size as a time change -/

/-- **The truncated coalescent is the standard coalescent, time-changed.** For `T ≥ 0` above every
sampling time and `ψ` an inverse of the intensity, the probability under the coalescent with the
size `f.truncate T` of the trees in `A` with every coalescence by `T` is the probability under the
standard coalescent, with the tips at `I(s i)`, that every coalescence is by `I(T)` and the tree
with the heights mapped by `ψ` is in `A`. -/
theorem treePrior_truncate_inter_heightsLe [Nonempty ι] (f : SizeFun) {s : ι → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hs : ∀ i, s i ≤ T) {ψ : ℝ → ℝ} (hψ : ∀ x, ψ (f.intensity x) = x)
    {A : Set (TimeTree ι)} (hA : MeasurableSet A) :
    treePrior (f.truncate T).timeChange s 0 (A ∩ heightsLe T)
      = treePrior stdRate (f.intensity ∘ s) 0
          {t | treeMapHeights ψ t ∈ A ∧ t ∈ heightsLe (f.intensity T)} := by
  set Λ := (f.truncate T).timeChange with hΛ
  have hmax : max T 0 = T := max_eq_left hT
  have h0 : Λ 0 = 0 := f.truncate_timeChange_zero T
  have hs' : Λ ∘ s = f.intensity ∘ s :=
    funext fun i => f.truncate_timeChange_apply T (hmax.symm ▸ hs i)
  have hΛT : Λ T = f.intensity T := f.truncate_timeChange_apply T (le_max_left T 0)
  have hinv : ∀ y ≤ f.intensity T, Λ.symm y = ψ y := by
    intro y hy
    have hx : Λ.symm y ≤ T := by rw [OrderIso.symm_apply_le, hΛT]; exact hy
    have e : f.intensity (Λ.symm y) = y := by
      rw [← f.truncate_timeChange_apply T (hmax.symm ▸ hx)]
      exact Λ.apply_symm_apply y
    rw [← e, hψ, e]
  rw [treePrior_inter_heightsLe Λ h0 s hA T, hs', hΛT]
  refine measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [ae_treePrior (Λ := stdRate) (f.intensity ∘ s) 0,
    ae_treePrior_diag stdRate (f.intensity ∘ s) 0] with t ht hdiag
  have key : t ∈ heightsLe (f.intensity T) → treeMapHeights Λ.symm t = treeMapHeights ψ t := by
    intro hle
    unfold treeMapHeights
    congr 1
    funext a b
    refine hinv _ (entry_le_of_rankHeights_le ⟨t, ht.1, rfl, ht.2⟩
      (f.intensity_nonneg hT) (fun i => ?_) hle a b)
    rw [hdiag i]
    exact f.strictMono_intensity.monotone (hs i)
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨key h2 ▸ h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(key h2).symm ▸ h1, h2⟩

theorem eventually_sampling_le (s : ι → ℝ) : ∀ᶠ T in atTop, 0 ≤ T ∧ ∀ i, s i ≤ T := by
  obtain ⟨M, hM⟩ := (Set.finite_range s).bddAbove
  filter_upwards [eventually_ge_atTop (max 0 M)] with T hT
  exact ⟨(le_max_left _ _).trans hT, fun i => (hM ⟨i, rfl⟩).trans ((le_max_right _ _).trans hT)⟩

/-! ### The probability of completion -/

/-- **The probability of completion is the probability that the standard coalescent completes
before the limit of the intensity**: `Z = P(T_MRCA < I∞)`, under the standard coalescent (pairs
merging at rate `1`) with the tips at the intensities `I(s i)`. -/
theorem popNorm_eq [Nonempty ι] (f : SizeFun) (s : ι → ℝ) :
    popNorm f s 0
      = treePrior stdRate (f.intensity ∘ s) 0 (heightsBelow f.intensityLim) := by
  have h1 := tendsto_withDensity_heightsLe f s 0 (A := univ)
  rw [withDensity_univ_popDens] at h1
  have h2 : Tendsto (fun T => treePrior stdRate (f.intensity ∘ s) 0 (heightsLe (f.intensity T)))
      atTop (𝓝 (treePrior stdRate (f.intensity ∘ s) 0 (heightsBelow f.intensityLim))) := by
    rw [← iUnion_heightsLe_intensity]
    exact tendsto_measure_iUnion_atTop (monotone_heightsLe_intensity f)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_sampling_le s] with T hT
  rw [withDensity_heightsLe f s 0 MeasurableSet.univ,
    treePrior_truncate_inter_heightsLe f hT.1 hT.2 f.invIntensity_intensity MeasurableSet.univ]
  congr 1
  ext t
  exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩

/-- When the intensity diverges (`I∞ = ∞`) the coalescent completes: `Z = 1`. -/
theorem popNorm_eq_one_of_intensityLim [Nonempty ι] (f : SizeFun) (s : ι → ℝ)
    (h : f.intensityLim = ∞) : popNorm f s 0 = 1 := by
  rw [popNorm_eq, h, show heightsBelow (ι := ι) ∞ = univ from
    eq_univ_of_forall fun t i => ENNReal.ofReal_lt_top, measure_univ]

/-- **The conditioned coalescent is the time-changed standard coalescent conditioned to complete
before `I∞`.** For every measurable `A`, `coalescentCond f s 0 A` is the probability, under the
standard coalescent with the tips at `I(s i)`, that it completes before `I∞` and the tree with the
heights mapped by an inverse `ψ` of the intensity is in `A`, divided by the probability that it
completes before `I∞`. -/
theorem coalescentCond_apply_eq [Nonempty ι] (f : SizeFun) (s : ι → ℝ) {ψ : ℝ → ℝ}
    (hψ : ∀ x, ψ (f.intensity x) = x) {A : Set (TimeTree ι)} (hA : MeasurableSet A) :
    coalescentCond f s 0 A
      = treePrior stdRate (f.intensity ∘ s) 0
          {t | treeMapHeights ψ t ∈ A ∧ t ∈ heightsBelow f.intensityLim}
        / treePrior stdRate (f.intensity ∘ s) 0 (heightsBelow f.intensityLim) := by
  set P₁ := treePrior stdRate (f.intensity ∘ s) 0
  have h1 := tendsto_coalescentCond f s 0 hA
  have hnum : Tendsto (fun T => P₁ {t | treeMapHeights ψ t ∈ A ∧ t ∈ heightsLe (f.intensity T)})
      atTop (𝓝 (P₁ {t | treeMapHeights ψ t ∈ A ∧ t ∈ heightsBelow f.intensityLim})) := by
    have e : {t | treeMapHeights ψ t ∈ A ∧ t ∈ heightsBelow f.intensityLim}
        = ⋃ T, {t | treeMapHeights ψ t ∈ A ∧ t ∈ heightsLe (f.intensity T)} := by
      rw [← iUnion_heightsLe_intensity]
      ext t
      simp only [mem_setOf_eq, mem_iUnion]
      exact ⟨fun ⟨h, T, hT⟩ => ⟨T, h, hT⟩, fun ⟨T, h, hT⟩ => ⟨h, T, hT⟩⟩
    rw [e]
    exact tendsto_measure_iUnion_atTop fun a b hab t ht =>
      ⟨ht.1, monotone_heightsLe_intensity f hab ht.2⟩
  have hden : Tendsto (fun T => P₁ (heightsLe (f.intensity T))) atTop
      (𝓝 (P₁ (heightsBelow f.intensityLim))) := by
    rw [← iUnion_heightsLe_intensity]
    exact tendsto_measure_iUnion_atTop (monotone_heightsLe_intensity f)
  have hZ : P₁ (heightsBelow f.intensityLim) = popNorm f s 0 := (popNorm_eq f s).symm
  have h2 := ENNReal.Tendsto.div hnum (Or.inr (by rw [hZ]; exact popNorm_ne_zero f s 0)) hden
    (Or.inl (by rw [hZ]; exact popNorm_ne_top f s 0))
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_sampling_le s] with T hT
  have hu := treePrior_truncate_inter_heightsLe f hT.1 hT.2 hψ MeasurableSet.univ
  rw [univ_inter] at hu
  show _ = _ / _
  rw [treePrior_truncate_inter_heightsLe f hT.1 hT.2 hψ hA, hu]
  congr 2
  ext t
  exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩

/-- **The conditioned coalescent as an image of the standard coalescent**: the standard
coalescent with the tips at `I(s i)`, restricted to the trees that complete before `I∞`,
normalised by its mass `popNorm f s 0`, with every height mapped by the inverse of the
intensity. -/
theorem coalescentCond_eq_map [Nonempty ι] (f : SizeFun) (s : ι → ℝ) :
    coalescentCond f s 0
      = (treePrior stdRate (f.intensity ∘ s) 0 (heightsBelow f.intensityLim))⁻¹ •
          ((treePrior stdRate (f.intensity ∘ s) 0).restrict (heightsBelow f.intensityLim)).map
            (treeMapHeights f.invIntensity) := by
  ext A hA
  have hm := measurable_treeMapHeights (ι := ι) f.measurable_invIntensity
  rw [coalescentCond_apply_eq f s f.invIntensity_intensity hA, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hm hA, Measure.restrict_apply (hm hA), div_eq_mul_inv, mul_comm]
  rfl

end PhyloLean
