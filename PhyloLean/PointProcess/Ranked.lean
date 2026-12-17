import PhyloLean.PointProcess.Basic

/-!
# The ranked tree of a coalescent point process

The ranked tree of a coalescent point process depends only on the order of the node depths, and
the order can be read back off the ranked tree: the rank of the node at the depth `H k` is the
smallest rank of a vertex above both tips `k` and `k + 1`. When the depths are independent draws
from a law without atoms, each of the `n!` orders has probability `1 / n!`. So the ranked tree is
uniform on the `n!` ranked trees `permRanked σ`, one for each permutation `σ` of the depths,
whatever the law of the depths.

| Object | Meaning |
|---|---|
| `OrderedAs σ H` | the depths `H` are in the order of the permutation `σ`: `H k < H l ↔ σ k < σ l` |
| `permDepths σ` | the depths `σ k + 1`, which are in the order `σ` |
| `permRanked σ` | the ranked tree of the coalescent point process with depths in the order `σ` |
| `nodeCluster H k` | the tips below the node at the depth `H k` |

| Theorem | Statement |
|---|---|
| `rankedClustersOfGen_congr` | two matrices whose entries compare in the same way have the same ranked clusters |
| `rankedOfGen_cppGen_congr` | positive, distinct depths in the same order give the same ranked tree |
| `mem_rankedClustersOfGen_nodeCluster` | the node at the depth `H k` has rank the number of smaller depths |
| `permRanked_injective` | different orders of the depths give different ranked trees |
| `measure_orderedAs` | independent draws from a law without atoms are in each of the `n!` orders with probability `1 / n!` |
| `cppLaw_ranked`, `cppTree_ranked` | **the ranked tree of a coalescent point process is uniform on the `n!` ranked trees `permRanked σ`** |
| `ae_cppLaw_ranked` | almost every draw has one of these ranked trees |
-/

open MeasureTheory Finset
open scoped ENNReal Nat

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

/-! ### Matrices whose entries compare in the same way -/

section Congr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A set with two different tips has its height at an entry that is also the largest for a
matrix whose entries compare in the same way. -/
theorem exists_clusterHeight_eq_congr {G G' : Gen ι}
    (h : ∀ a b c d, G a b < G c d ↔ G' a b < G' c d) {B : Finset ι} (hB : B.offDiag.Nonempty) :
    ∃ p ∈ B.offDiag, clusterHeight G B = G p.1 p.2 ∧ clusterHeight G' B = G' p.1 p.2 := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup' hB fun q => G q.1 q.2
  refine ⟨p, hp, by rw [clusterHeight, dif_pos hB, hmax], ?_⟩
  rw [clusterHeight, dif_pos hB]
  refine le_antisymm (Finset.sup'_le _ _ fun q hq => ?_) (Finset.le_sup' (fun q => G' q.1 q.2) hp)
  by_contra hlt
  have h1 := (h p.1 p.2 q.1 q.2).2 (lt_of_not_ge hlt)
  have h2 : G q.1 q.2 ≤ G p.1 p.2 := by rw [← hmax]; exact Finset.le_sup' (fun q => G q.1 q.2) hq
  exact absurd h1 (not_lt.2 h2)

theorem offDiag_nonempty_of_two_le {B : Finset ι} (hB : 2 ≤ B.card) : B.offDiag.Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hB
  exact ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩⟩

/-- **Two matrices whose entries compare in the same way have the same ranked clusters.** -/
theorem rankedClustersOfGen_congr {G G' : Gen ι}
    (h : ∀ a b c d, G a b < G c d ↔ G' a b < G' c d) :
    rankedClustersOfGen G = rankedClustersOfGen G' := by
  have hcl : ∀ B, IsCluster Finset.univ G B ↔ IsCluster Finset.univ G' B := fun B => by
    simp only [IsCluster, h]
  have hcs : clustersOfGen G = clustersOfGen G' := by
    ext B; rw [mem_clustersOfGen, mem_clustersOfGen, hcl]
  have hint : interiorClustersOfGen G = interiorClustersOfGen G' := by
    unfold interiorClustersOfGen; rw [hcs]
  have hcmp : ∀ B ∈ interiorClustersOfGen G, ∀ B' ∈ interiorClustersOfGen G,
      clusterHeight G B' < clusterHeight G B ↔ clusterHeight G' B' < clusterHeight G' B := by
    intro B hB B' hB'
    obtain ⟨p, -, hp, hp'⟩ :=
      exists_clusterHeight_eq_congr h (offDiag_nonempty_of_two_le (Finset.mem_filter.1 hB).2)
    obtain ⟨q, -, hq, hq'⟩ :=
      exists_clusterHeight_eq_congr h (offDiag_nonempty_of_two_le (Finset.mem_filter.1 hB').2)
    rw [hp, hp', hq, hq']
    exact h _ _ _ _
  unfold rankedClustersOfGen
  rw [← hint]
  refine Finset.image_congr fun B hB => ?_
  simp only [Prod.mk.injEq, true_and]
  congr 1
  exact Finset.filter_congr fun B' hB' => hcmp B hB B' hB'

/-- Two matrices of time-trees on all the tips with distinct node heights whose entries compare in
the same way have the same ranked tree. -/
theorem rankedOfGen_congr {G G' : Gen ι} (h : ∀ a b c d, G a b < G c d ↔ G' a b < G' c d)
    (hG : ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧ t.DistinctHeights)
    (hG' : ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G' ∧ t.DistinctHeights) :
    rankedOfGen G = rankedOfGen G' := by
  obtain ⟨t, ht, rfl, hd⟩ := hG
  obtain ⟨t', ht', rfl, hd'⟩ := hG'
  rw [rankedOfGen_eq t ht rfl hd, rankedOfGen_eq t' ht' rfl hd']
  refine congrArg some (RankedTree.ext_rankedClusters ?_ ?_)
  · rw [TimeTree.tips_toRanked, TimeTree.tips_toRanked, ht, ht']
  · rw [← TimeTree.rankedClustersOfGen_toGen t ht hd, ← TimeTree.rankedClustersOfGen_toGen t' ht' hd',
      rankedClustersOfGen_congr h]

end Congr

namespace PointProcess

variable {n : ℕ}

/-! ### The ranked tree depends only on the order of the depths -/

/-- With positive depths, every entry off the diagonal sits at a depth that is also the largest
between the two tips for depths in the same order. -/
theorem cppGen_entry_congr {H H' : Fin n → ℝ} (hpos : ∀ k, 0 < H k) (hpos' : ∀ k, 0 < H' k)
    (hHH' : ∀ k l, H k < H l ↔ H' k < H' l) (a b : Fin (n + 1)) :
    a = b ∨ ∃ k, cppGen H a b = H k ∧ cppGen H' a b = H' k := by
  by_cases hab : a = b
  · exact Or.inl hab
  obtain ⟨k, hk, e⟩ := exists_cppGen_eq hpos hab
  refine Or.inr ⟨k, e, le_antisymm (cppGen_le (hpos' k).le fun l hl => ?_) (le_cppGen hk)⟩
  by_contra hlt
  have := (hHH' k l).2 (lt_of_not_ge hlt)
  linarith [le_cppGen (H := H) hl]

/-- With positive depths in the same order, the entries of the two matrices compare in the same
way. -/
theorem cppGen_lt_congr {H H' : Fin n → ℝ} (hpos : ∀ k, 0 < H k) (hpos' : ∀ k, 0 < H' k)
    (hHH' : ∀ k l, H k < H l ↔ H' k < H' l) (a b c d : Fin (n + 1)) :
    cppGen H a b < cppGen H c d ↔ cppGen H' a b < cppGen H' c d := by
  rcases cppGen_entry_congr hpos hpos' hHH' a b with rfl | ⟨k, h1, h2⟩ <;>
    rcases cppGen_entry_congr hpos hpos' hHH' c d with rfl | ⟨l, h3, h4⟩
  · simp only [cppGen_self]
  · rw [cppGen_self, cppGen_self, h3, h4]
    exact ⟨fun _ => hpos' l, fun _ => hpos l⟩
  · rw [cppGen_self, cppGen_self, h1, h2]
    exact ⟨fun h => absurd h (not_lt.2 (hpos k).le), fun h => absurd h (not_lt.2 (hpos' k).le)⟩
  · rw [h1, h2, h3, h4]; exact hHH' k l

/-- **Positive, pairwise distinct depths in the same order give the same ranked tree.** -/
theorem rankedOfGen_cppGen_congr {H H' : Fin n → ℝ} (hpos : ∀ k, 0 < H k)
    (hpos' : ∀ k, 0 < H' k) (hinj : Function.Injective H) (hinj' : Function.Injective H')
    (hHH' : ∀ k l, H k < H l ↔ H' k < H' l) :
    rankedOfGen (cppGen H) = rankedOfGen (cppGen H') :=
  rankedOfGen_congr (cppGen_lt_congr hpos hpos' hHH') (exists_timeTree_cppGen hpos hinj)
    (exists_timeTree_cppGen hpos' hinj')

/-! ### The rank of a node -/

variable {H : Fin n → ℝ} {k : Fin n}

/-- The tips below the node at the depth `H k`: those that meet the tip `k` no higher than `H k`. -/
noncomputable def nodeCluster (H : Fin n → ℝ) (k : Fin n) : Finset (Fin (n + 1)) :=
  univ.filter fun c => cppGen H c k.castSucc ≤ H k

theorem mem_nodeCluster {k : Fin n} {c : Fin (n + 1)} :
    c ∈ nodeCluster H k ↔ cppGen H c k.castSucc ≤ H k := by
  simp [nodeCluster]

theorem castSucc_mem_nodeCluster (hH : 0 ≤ H k) : k.castSucc ∈ nodeCluster H k := by
  rw [mem_nodeCluster, cppGen_self]; exact hH

theorem succ_mem_nodeCluster (hH : 0 ≤ H k) : k.succ ∈ nodeCluster H k := by
  rw [mem_nodeCluster, cppGen_symm, cppGen_castSucc_succ hH]

/-- Two tips below the node at `H k` meet no higher than `H k`. -/
theorem cppGen_le_of_mem_nodeCluster {k : Fin n} {a b : Fin (n + 1)} (ha : a ∈ nodeCluster H k)
    (hb : b ∈ nodeCluster H k) : cppGen H a b ≤ H k := by
  rw [mem_nodeCluster] at ha hb
  have := cppGen_le_max H a k.castSucc b
  rw [cppGen_symm H k.castSucc b] at this
  exact this.trans (max_le ha hb)

theorem two_le_card_nodeCluster (hH : 0 ≤ H k) : 2 ≤ (nodeCluster H k).card := by
  refine Finset.one_lt_card.2 ⟨_, castSucc_mem_nodeCluster hH, _, succ_mem_nodeCluster hH, ?_⟩
  exact (show k.castSucc < k.succ from Fin.castSucc_lt_succ).ne

/-- The tips below a node form a cluster. -/
theorem isCluster_nodeCluster (k : Fin n) : IsCluster Finset.univ (cppGen H) (nodeCluster H k) := by
  intro i hi i' hi' k' hk' j hj
  have hj' : ¬ cppGen H j k.castSucc ≤ H k := fun h =>
    (Finset.mem_sdiff.1 hj).2 (mem_nodeCluster.2 h)
  have h1 := cppGen_le_of_mem_nodeCluster hi hi'
  have h2 := cppGen_le_max H k.castSucc k' j
  rw [cppGen_symm H k.castSucc k', cppGen_symm H k.castSucc j] at h2
  have hk'' := mem_nodeCluster.1 hk'
  rcases le_max_iff.1 h2 with h | h
  · exact absurd (h.trans hk'') hj'
  · exact lt_of_le_of_lt h1 (lt_of_lt_of_le (lt_of_not_ge hj') h)

theorem mem_interiorClustersOfGen_nodeCluster (hH : 0 ≤ H k) :
    nodeCluster H k ∈ interiorClustersOfGen (cppGen H) := by
  refine Finset.mem_filter.2 ⟨mem_clustersOfGen.2 ⟨⟨_, castSucc_mem_nodeCluster hH⟩,
    isCluster_nodeCluster k⟩, two_le_card_nodeCluster hH⟩

theorem clusterHeight_nodeCluster (hH : 0 ≤ H k) :
    clusterHeight (cppGen H) (nodeCluster H k) = H k :=
  clusterHeight_eq (fun _ ha _ hb _ => cppGen_le_of_mem_nodeCluster ha hb)
    ⟨_, castSucc_mem_nodeCluster hH, _, succ_mem_nodeCluster hH, (show k.castSucc < k.succ from Fin.castSucc_lt_succ).ne,
      cppGen_castSucc_succ hH⟩

/-- With positive, distinct depths, the vertices lower than the node at `H k` are the nodes at the
smaller depths. -/
theorem filter_clusterHeight_lt_eq (hpos : ∀ k, 0 < H k) (hinj : Function.Injective H)
    (x : ℝ) :
    (interiorClustersOfGen (cppGen H)).filter (fun B => clusterHeight (cppGen H) B < x)
      = (univ.filter fun l => H l < x).image (nodeCluster H) := by
  ext B
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hB, hlt⟩
    obtain ⟨-, -, -, -, l, -, hl, -, -⟩ := exists_clusterHeight_eq hpos (Finset.mem_filter.1 hB).2
    refine ⟨l, hl ▸ hlt, distinctClusterHeights_cppGen hpos hinj _
      (mem_interiorClustersOfGen_nodeCluster (hpos l).le) _ hB ?_⟩
    rw [clusterHeight_nodeCluster (hpos l).le, hl]
  · rintro ⟨l, hl, rfl⟩
    exact ⟨mem_interiorClustersOfGen_nodeCluster (hpos l).le,
      by rw [clusterHeight_nodeCluster (hpos l).le]; exact hl⟩

theorem card_filter_clusterHeight_lt (hpos : ∀ k, 0 < H k) (hinj : Function.Injective H) (k : Fin n) :
    ((interiorClustersOfGen (cppGen H)).filter
        (fun B => clusterHeight (cppGen H) B < H k)).card
      = (univ.filter fun l => H l < H k).card := by
  rw [filter_clusterHeight_lt_eq hpos hinj]
  refine Finset.card_image_of_injOn fun l _ l' _ e => hinj ?_
  have := congrArg (clusterHeight (cppGen H)) e
  rwa [clusterHeight_nodeCluster (hpos l).le, clusterHeight_nodeCluster (hpos l').le] at this

/-- **The node at the depth `H k` has rank the number of smaller depths.** -/
theorem mem_rankedClustersOfGen_nodeCluster (hpos : ∀ k, 0 < H k) (hinj : Function.Injective H)
    (k : Fin n) :
    (nodeCluster H k, (univ.filter fun l => H l < H k).card) ∈ rankedClustersOfGen (cppGen H) := by
  unfold rankedClustersOfGen
  refine Finset.mem_image.2 ⟨nodeCluster H k, mem_interiorClustersOfGen_nodeCluster (hpos k).le, ?_⟩
  rw [clusterHeight_nodeCluster (hpos k).le, card_filter_clusterHeight_lt hpos hinj k]

/-- A vertex above the tips `k` and `k + 1` has rank at least the number of depths smaller than
`H k`. -/
theorem card_lt_le_of_mem_rankedClustersOfGen (hpos : ∀ k, 0 < H k)
    (hinj : Function.Injective H) {B : Finset (Fin (n + 1))} {j : ℕ}
    (hB : (B, j) ∈ rankedClustersOfGen (cppGen H)) {k : Fin n} (hu : k.castSucc ∈ B)
    (hv : k.succ ∈ B) : (univ.filter fun l => H l < H k).card ≤ j := by
  unfold rankedClustersOfGen at hB
  obtain ⟨B', hB', e⟩ := Finset.mem_image.1 hB
  rw [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨-, -, -, -, m, -, hm, -, hle⟩ := exists_clusterHeight_eq hpos (Finset.mem_filter.1 hB').2
  have hkm : H k ≤ clusterHeight (cppGen H) B' := by
    rw [hm, ← cppGen_castSucc_succ (hpos k).le]; exact hle _ hu _ hv
  rw [← card_filter_clusterHeight_lt hpos hinj k]
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun B _ h => lt_of_lt_of_le h hkm)

/-! ### Orders of the depths -/

/-- The depths `H` are in the order of the permutation `σ`. -/
def OrderedAs (σ : Equiv.Perm (Fin n)) (H : Fin n → ℝ) : Prop :=
  ∀ k l, H k < H l ↔ σ k < σ l

/-- A permutation `σ` has `σ k` values below `σ k`. -/
theorem card_filter_perm_lt (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (univ.filter fun l => σ l < σ k).card = σ k := by
  have e : (univ.filter fun l => σ l < σ k) = (univ.filter fun m => m < σ k).map σ.symm.toEmbedding := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    exact ⟨fun h => ⟨σ l, h, σ.symm_apply_apply l⟩, fun ⟨m, hm, hml⟩ => by
      rw [← hml, Equiv.apply_symm_apply]; exact hm⟩
  rw [e, Finset.card_map]
  have e2 : (univ.filter fun m : Fin n => m < σ k) = univ.filter fun m : Fin n => (m : ℕ) < σ k :=
    Finset.filter_congr fun m _ => Fin.lt_def
  rw [e2, Fin.card_filter_val_lt]
  exact min_eq_right (σ k).isLt.le

/-- Depths in the order `σ` have `σ k` depths below `H k`. -/
theorem card_filter_lt_of_orderedAs {σ : Equiv.Perm (Fin n)} (h : OrderedAs σ H) (k : Fin n) :
    (univ.filter fun l => H l < H k).card = σ k := by
  rw [← card_filter_perm_lt σ k]
  exact congrArg Finset.card (Finset.filter_congr fun l _ => h l k)

/-- The depths are in at most one order. -/
theorem orderedAs_unique {σ τ : Equiv.Perm (Fin n)} (hσ : OrderedAs σ H) (hτ : OrderedAs τ H) :
    σ = τ :=
  Equiv.ext fun k => Fin.ext (by rw [← card_filter_lt_of_orderedAs hσ, card_filter_lt_of_orderedAs hτ])

/-- Pairwise distinct depths are in some order. -/
theorem exists_orderedAs (hinj : Function.Injective H) : ∃ σ, OrderedAs σ H := by
  have hmono := (Tuple.monotone_sort H).strictMono_of_injective (hinj.comp (Tuple.sort H).injective)
  refine ⟨(Tuple.sort H).symm, fun k l => ?_⟩
  obtain ⟨a, rfl⟩ := (Tuple.sort H).surjective k
  obtain ⟨b, rfl⟩ := (Tuple.sort H).surjective l
  simp only [Equiv.symm_apply_apply]
  exact hmono.lt_iff_lt

/-- The depths `σ k + 1`, which are in the order `σ`. -/
def permDepths (σ : Equiv.Perm (Fin n)) : Fin n → ℝ := fun k => ((σ k : ℕ) : ℝ) + 1

theorem permDepths_pos (σ : Equiv.Perm (Fin n)) (k : Fin n) : 0 < permDepths σ k := by
  unfold permDepths; positivity

theorem orderedAs_permDepths (σ : Equiv.Perm (Fin n)) : OrderedAs σ (permDepths σ) := by
  intro k l
  unfold permDepths
  rw [add_lt_add_iff_right, Nat.cast_lt, Fin.lt_def]

theorem permDepths_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (permDepths σ) := by
  intro k l e
  have h1 := (orderedAs_permDepths σ k l)
  have h2 := (orderedAs_permDepths σ l k)
  rw [e] at h1 h2
  simp only [lt_irrefl, false_iff, not_lt] at h1 h2
  exact σ.injective (le_antisymm h2 h1)

/-- The ranked tree of the coalescent point process with depths in the order `σ`. -/
noncomputable def permRanked (σ : Equiv.Perm (Fin n)) : Option (RankedTree (Fin (n + 1))) :=
  rankedOfGen (cppGen (permDepths σ))

theorem exists_permRanked_eq_some (σ : Equiv.Perm (Fin n)) : ∃ r, permRanked σ = some r := by
  obtain ⟨t, ht, hG, hd⟩ := exists_timeTree_cppGen (permDepths_pos σ) (permDepths_injective σ)
  exact ⟨_, rankedOfGen_eq t ht hG hd⟩

/-- Positive, distinct depths in the order `σ` have the ranked tree `permRanked σ`. -/
theorem rankedOfGen_cppGen_of_orderedAs {σ : Equiv.Perm (Fin n)} (hpos : ∀ k, 0 < H k)
    (hinj : Function.Injective H) (h : OrderedAs σ H) :
    rankedOfGen (cppGen H) = permRanked σ :=
  rankedOfGen_cppGen_congr hpos (permDepths_pos σ) hinj (permDepths_injective σ)
    fun k l => (h k l).trans (orderedAs_permDepths σ k l).symm

/-- **Different orders of the depths give different ranked trees.** -/
theorem permRanked_injective : Function.Injective (permRanked (n := n)) := by
  intro σ τ e
  obtain ⟨r, hr⟩ := exists_permRanked_eq_some σ
  have hσ := rankedClustersOfGen_of_rankedOfGen hr
  have hτ := rankedClustersOfGen_of_rankedOfGen (e ▸ hr : permRanked τ = some r)
  -- the rank of the node at the depth `k` is read off the ranked clusters
  have bound : ∀ ρ ρ' : Equiv.Perm (Fin n),
      rankedClustersOfGen (cppGen (permDepths ρ)) = rankedClustersOfGen (cppGen (permDepths ρ')) →
      ∀ k, (ρ' k : ℕ) ≤ ρ k := by
    intro ρ ρ' hρ k
    have hmem := mem_rankedClustersOfGen_nodeCluster (permDepths_pos ρ) (permDepths_injective ρ) k
    rw [card_filter_lt_of_orderedAs (orderedAs_permDepths ρ), hρ] at hmem
    have := card_lt_le_of_mem_rankedClustersOfGen (permDepths_pos ρ') (permDepths_injective ρ')
      hmem (castSucc_mem_nodeCluster (permDepths_pos ρ k).le)
      (succ_mem_nodeCluster (permDepths_pos ρ k).le)
    rwa [card_filter_lt_of_orderedAs (orderedAs_permDepths ρ')] at this
  have h1 := bound σ τ (hσ.trans hτ.symm)
  have h2 := bound τ σ (hτ.trans hσ.symm)
  exact Equiv.ext fun k => Fin.ext (le_antisymm (h2 k) (h1 k))

/-! ### Each order has probability `1 / n!` -/

theorem measurableSet_orderedAs (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {H : Fin n → ℝ | OrderedAs σ H} := by
  refine measurableSet_forall_of_countable fun k => measurableSet_forall_of_countable fun l => ?_
  have hm : MeasurableSet {H : Fin n → ℝ | H k < H l} :=
    measurableSet_lt (measurable_pi_apply k) (measurable_pi_apply l)
  by_cases hc : σ k < σ l
  · simp only [hc, iff_true]; exact hm
  · simp only [hc, iff_false]; exact hm.compl

theorem orderedAs_comp {σ τ : Equiv.Perm (Fin n)} {H : Fin n → ℝ} :
    OrderedAs σ (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) τ H) ↔ OrderedAs (τ.trans σ) H := by
  constructor
  · intro h a b
    have := h (τ a) (τ b)
    rwa [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply] at this
  · intro h k l
    obtain ⟨a, rfl⟩ := τ.surjective k
    obtain ⟨b, rfl⟩ := τ.surjective l
    rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    exact h a b

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- All orders of independent draws from one law are equally likely. -/
theorem measure_orderedAs_eq (σ ρ : Equiv.Perm (Fin n)) :
    (Measure.pi fun _ : Fin n => μ) {H | OrderedAs σ H}
      = (Measure.pi fun _ : Fin n => μ) {H | OrderedAs ρ H} := by
  set τ : Equiv.Perm (Fin n) := ρ.trans σ.symm
  have hp := measurePreserving_piCongrLeft (fun _ : Fin n => μ) τ
  rw [← hp.measure_preimage (measurableSet_orderedAs σ).nullMeasurableSet]
  congr 1
  ext H
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [orderedAs_comp]
  have : τ.trans σ = ρ := by ext k; simp [τ]
  rw [this]

variable [NullSingletonClass μ]

/-- **Independent draws from a law without atoms are in each of the `n!` orders with probability
`1 / n!`.** -/
theorem measure_orderedAs (σ : Equiv.Perm (Fin n)) :
    (Measure.pi fun _ : Fin n => μ) {H | OrderedAs σ H} = ((n ! : ℕ) : ℝ≥0∞)⁻¹ := by
  have hdisj : Pairwise (Function.onFun Disjoint fun ρ : Equiv.Perm (Fin n) =>
      {H : Fin n → ℝ | OrderedAs ρ H}) := fun ρ ρ' hne =>
    Set.disjoint_left.2 fun H h h' => hne (orderedAs_unique h h')
  have hall : ∀ᵐ H ∂Measure.pi fun _ : Fin n => μ, H ∈ ⋃ ρ : Equiv.Perm (Fin n), {H : Fin n → ℝ | OrderedAs ρ H} := by
    filter_upwards [ae_injective_pi μ] with H hH
    obtain ⟨ρ, hρ⟩ := exists_orderedAs hH
    exact Set.mem_iUnion.2 ⟨ρ, hρ⟩
  have hone : (Measure.pi fun _ : Fin n => μ) (⋃ ρ : Equiv.Perm (Fin n), {H : Fin n → ℝ | OrderedAs ρ H}) = 1 := by
    rw [← measure_univ (μ := Measure.pi fun _ : Fin n => μ)]
    exact measure_congr (Filter.eventuallyEq_univ.2 hall)
  rw [measure_iUnion hdisj measurableSet_orderedAs, tsum_fintype] at hone
  rw [Finset.sum_congr rfl fun ρ _ => measure_orderedAs_eq μ ρ σ, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hone
  rw [mul_comm] at hone
  exact ENNReal.eq_inv_of_mul_eq_one_left hone

/-! ### The law of the ranked tree -/

/-- Positive depths drawn without atoms are almost surely positive and pairwise distinct. -/
theorem ae_pos_injective (hpos : ∀ᵐ x ∂μ, 0 < x) :
    ∀ᵐ H ∂Measure.pi fun _ : Fin n => μ, (∀ k, 0 < H k) ∧ Function.Injective H := by
  have hall : ∀ᵐ H ∂Measure.pi fun _ : Fin n => μ, ∀ k, 0 < H k := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_eval (fun _ : Fin n => μ) k).quasiMeasurePreserving.ae hpos
  filter_upwards [hall, ae_injective_pi μ] with H h1 h2 using ⟨h1, h2⟩

/-- **The ranked tree of a coalescent point process is uniform on the `n!` ranked trees
`permRanked σ`.** For node depths drawn independently from any law on the positive reals without
atoms, the matrix has the ranked tree `permRanked σ` with probability `1 / n!`. -/
theorem cppLaw_ranked (hpos : ∀ᵐ x ∂μ, 0 < x) (σ : Equiv.Perm (Fin n)) :
    cppLaw n μ {G | rankedOfGen G = permRanked σ} = ((n ! : ℕ) : ℝ≥0∞)⁻¹ := by
  obtain ⟨r, hr⟩ := exists_permRanked_eq_some σ
  have hS : MeasurableSet {G : Gen (Fin (n + 1)) | rankedOfGen G = permRanked σ} := by
    rw [hr]; exact measurableSet_rankedOfGen_eq_some r
  unfold cppLaw
  rw [Measure.map_apply measurable_cppGen hS, ← measure_orderedAs μ σ]
  refine measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [ae_pos_injective μ hpos] with H ⟨hH, hinj⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨τ, hτ⟩ := exists_orderedAs hinj
    rw [rankedOfGen_cppGen_of_orderedAs hH hinj hτ] at h
    exact permRanked_injective h ▸ hτ
  · exact rankedOfGen_cppGen_of_orderedAs hH hinj

/-- Almost every draw has one of the ranked trees `permRanked σ`. -/
theorem ae_cppLaw_ranked (hpos : ∀ᵐ x ∂μ, 0 < x) :
    ∀ᵐ G ∂cppLaw n μ, ∃ σ, rankedOfGen G = permRanked σ := by
  have hS : MeasurableSet {G : Gen (Fin (n + 1)) | ∃ σ, rankedOfGen G = permRanked σ} := by
    have : {G : Gen (Fin (n + 1)) | ∃ σ, rankedOfGen G = permRanked σ}
        = ⋃ σ : Equiv.Perm (Fin n), {G | rankedOfGen G = permRanked σ} := by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [this]
    refine MeasurableSet.iUnion fun σ => ?_
    obtain ⟨r, hr⟩ := exists_permRanked_eq_some σ
    rw [hr]; exact measurableSet_rankedOfGen_eq_some r
  unfold cppLaw
  rw [ae_map_iff measurable_cppGen.aemeasurable hS]
  filter_upwards [ae_pos_injective μ hpos] with H ⟨hH, hinj⟩
  obtain ⟨τ, hτ⟩ := exists_orderedAs hinj
  exact ⟨τ, rankedOfGen_cppGen_of_orderedAs hH hinj hτ⟩

/-- **The ranked tree of a coalescent point process is uniform, as a law on time-trees.** A draw
from `cppTree n μ` has each ranked tree `permRanked σ` with probability `1 / n!`. -/
theorem cppTree_ranked (hpos : ∀ᵐ x ∂μ, 0 < x) (σ : Equiv.Perm (Fin n))
    {r : RankedTree (Fin (n + 1))} (hr : permRanked σ = some r) :
    cppTree n μ {t | ∃ hd : t.DistinctHeights, t.tips = Finset.univ ∧ t.toRanked hd = r}
      = ((n ! : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [setOf_toRanked_eq]
  have hae : ({t : TimeTree (Fin (n + 1)) | t.tips = Finset.univ}
        ∩ TimeTree.toGen ⁻¹' {G : Gen (Fin (n + 1)) | rankedOfGen G = some r} :
          Set (TimeTree (Fin (n + 1))))
      =ᵐ[cppTree n μ] TimeTree.toGen ⁻¹' {G : Gen (Fin (n + 1)) | rankedOfGen G = some r} := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_cppTree μ hpos] with t ht
    exact ⟨fun h => h.2, fun h => ⟨ht.1, h⟩⟩
  rw [measure_congr hae, ← Measure.map_apply TimeTree.measurable_toGen
    (measurableSet_rankedOfGen_eq_some r), map_toGen_cppTree μ hpos, ← hr]
  exact cppLaw_ranked μ hpos σ

end PointProcess

end PhyloLean
