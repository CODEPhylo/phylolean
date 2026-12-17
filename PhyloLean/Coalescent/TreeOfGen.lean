import PhyloLean.Coalescent.Measurability
import PhyloLean.Coalescent.TreeOfRun
import PhyloLean.TimeTree.Ranked

/-!
# Reading the tree off a matrix of coalescence heights, measurably

A genealogy is a matrix `G : Gen ι` of pairwise coalescence heights. This file reads the structure
of the tree off the matrix by comparisons of entries only, so that every piece is a measurable
function of `G` and statements about trees as random variables can be made under a law on
matrices.

| Object | Meaning |
|---|---|
| `measurableSet_setOf_isCluster` | the matrices of which `B` is a cluster form a measurable set |
| `clustersOfGen G` | the nonempty sets of tips that are clusters of `G` among all the tips |
| `clusterHeight G B` | the largest entry `G a b` with `a ≠ b` in `B`; `0` when `B` has fewer than two tips |
| `interiorClustersOfGen G` | the clusters with at least two tips |
| `rankedClustersOfGen G` | every cluster with at least two tips, with the number of such clusters of strictly smaller height |
| `measurable_clustersOfGen`, `measurable_clusterHeight`, `measurable_interiorClustersOfGen`, `measurable_rankedClustersOfGen` | each of these is a measurable function of the matrix |
| `TimeTree.clustersOfGen_toGen` | for a time-tree on all the tips, the clusters read off its matrix are its clusters |
| `TimeTree.rankedClustersOfGen_toGen` | with distinct node heights, the ranked clusters read off its matrix are the ranked interior vertices of its ranked tree |
| `IsTreeGen U G` | `G` is symmetric on `U`, every tip is sampled below every height at which it meets another tip, and of the three heights among any three tips the two largest are equal and the third is strictly smaller |
| `OrientedTimeTree.isTreeGen_toGen`, `exists_tree_of_isTreeGen` | the matrices of well-formed trees with tips `U` are exactly those with `IsTreeGen U G` |
| `DistinctClusterHeights G` | no two clusters with at least two tips have the same height |
| `exists_timeTree_iff`, `exists_timeTree_distinct_iff` | the matrices of time-trees on all the tips, and of those with distinct node heights, described by finitely many comparisons of entries |
| `measurableSet_setOf_isTimeTree`, `measurableSet_setOf_isTimeTree_distinct` | both sets of matrices are measurable |

Finite sets of ranked clusters carry the discrete σ-algebra.
-/

open MeasureTheory Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite sets of ranked clusters carry the discrete σ-algebra. -/
scoped instance instMeasurableSpaceRankedClusters : MeasurableSpace (Finset (Finset ι × ℕ)) := ⊤

/-! ### Measurable sets cut out by countably many conditions -/

/-- A set cut out by countably many measurable conditions is measurable. -/
theorem measurableSet_forall_of_countable {α β : Type*} [MeasurableSpace α] [Countable β]
    {p : β → α → Prop} (h : ∀ b, MeasurableSet {a | p b a}) : MeasurableSet {a | ∀ b, p b a} := by
  have e : {a | ∀ b, p b a} = ⋂ b, {a | p b a} := by
    ext a; exact (Set.mem_iInter (s := fun b => {a | p b a})).symm
  rw [e]
  exact MeasurableSet.iInter h

/-- A set cut out by measurable conditions, one for each index satisfying `S`, is measurable. -/
theorem measurableSet_forall_mem_of_countable {α β : Type*} [MeasurableSpace α] [Countable β]
    (S : β → Prop) {p : β → α → Prop} (h : ∀ b, S b → MeasurableSet {a | p b a}) :
    MeasurableSet {a | ∀ b, S b → p b a} := by
  refine measurableSet_forall_of_countable fun b => ?_
  by_cases hb : S b
  · have e : {a | S b → p b a} = {a | p b a} := by
      ext a; exact ⟨fun h' => h' hb, fun h' _ => h'⟩
    rw [e]; exact h b hb
  · have e : {a | S b → p b a} = Set.univ := by
      ext a; exact ⟨fun _ => trivial, fun _ h' => absurd h' hb⟩
    rw [e]; exact MeasurableSet.univ

/-- A function into a countable type is measurable when its value is determined by which of
finitely many measurable sets the argument is in. -/
theorem measurable_of_finite_pattern {X K J : Type*} [MeasurableSpace X] [MeasurableSpace K]
    [Countable K] [Finite J] (A : J → Set X) (hA : ∀ j, MeasurableSet (A j)) (f : X → K)
    (hf : ∀ x y, (∀ j, x ∈ A j ↔ y ∈ A j) → f x = f y) : Measurable f := by
  refine measurable_to_countable' fun k => ?_
  have hset : f ⁻¹' {k} = ⋃ S : Set J, ⋃ (_ : ∃ y, f y = k ∧ ∀ j, y ∈ A j ↔ j ∈ S),
      ⋂ j, {x | x ∈ A j ↔ j ∈ S} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hx
      exact ⟨{j | x ∈ A j}, ⟨x, hx, fun j => Iff.rfl⟩, fun j => Iff.rfl⟩
    · rintro ⟨S, ⟨y, hy, hyS⟩, hxS⟩
      have hxy : f x = f y := hf x y fun j => (hxS j).trans (hyS j).symm
      exact hxy.trans hy
  rw [hset]
  refine MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j => ?_
  by_cases hj : j ∈ S
  · have e : {x | x ∈ A j ↔ j ∈ S} = A j := by
      ext x; exact ⟨fun h => h.2 hj, fun h => ⟨fun _ => hj, fun _ => h⟩⟩
    rw [e]; exact hA j
  · have e : {x | x ∈ A j ↔ j ∈ S} = (A j)ᶜ := by
      ext x; exact ⟨fun h hx => hj (h.1 hx), fun h => ⟨fun hx => absurd hx h, fun h' => absurd h' hj⟩⟩
    rw [e]; exact (hA j).compl

/-- An entry of the matrix is a measurable function of the matrix. -/
theorem measurable_entry (i j : ι) : Measurable fun G : Gen ι => G i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

/-! ### Clusters of a matrix -/

/-- **Being a cluster is a measurable condition on the matrix.** -/
theorem measurableSet_setOf_isCluster (U B : Finset ι) :
    MeasurableSet {G : Gen ι | IsCluster U G B} := by
  show MeasurableSet {G : Gen ι | ∀ i, i ∈ B → ∀ i', i' ∈ B → ∀ k, k ∈ B → ∀ j, j ∈ U \ B →
    G i i' < G k j}
  exact measurableSet_forall_mem_of_countable (· ∈ B) fun i _ =>
    measurableSet_forall_mem_of_countable (· ∈ B) fun i' _ =>
      measurableSet_forall_mem_of_countable (· ∈ B) fun k _ =>
        measurableSet_forall_mem_of_countable (· ∈ U \ B) fun j _ =>
          measurableSet_lt (measurable_entry i i') (measurable_entry k j)

open Classical in
/-- The clusters of a matrix: the nonempty sets `B` of tips such that any two tips of `B` meet
strictly below the height at which any tip of `B` meets any tip outside `B`. The single tips and
the set of all the tips are always clusters. -/
noncomputable def clustersOfGen (G : Gen ι) : Finset (Finset ι) :=
  Finset.univ.filter fun B => B.Nonempty ∧ IsCluster Finset.univ G B

theorem mem_clustersOfGen {G : Gen ι} {B : Finset ι} :
    B ∈ clustersOfGen G ↔ B.Nonempty ∧ IsCluster Finset.univ G B := by
  unfold clustersOfGen
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The height of a set of tips in a matrix: the largest entry `G a b` over `a ≠ b` in `B`. For a
cluster of a tree this is the height of its node. It is `0` when `B` has fewer than two tips. -/
noncomputable def clusterHeight (G : Gen ι) (B : Finset ι) : ℝ :=
  if h : B.offDiag.Nonempty then B.offDiag.sup' h fun p => G p.1 p.2 else 0

/-- The height of `B` is `h` when every entry between two tips of `B` is at most `h` and some such
entry is `h`. -/
theorem clusterHeight_eq {G : Gen ι} {B : Finset ι} {h : ℝ}
    (hle : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G a b ≤ h) (hex : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ G a b = h) :
    clusterHeight G B = h := by
  obtain ⟨a, ha, b, hb, hab, e⟩ := hex
  have hmem : (a, b) ∈ B.offDiag := Finset.mem_offDiag.2 ⟨ha, hb, hab⟩
  have hne : B.offDiag.Nonempty := ⟨(a, b), hmem⟩
  rw [clusterHeight, dif_pos hne]
  refine le_antisymm (Finset.sup'_le _ _ fun p hp => ?_) ?_
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp
    exact hle _ h1 _ h2 h3
  · rw [← e]
    exact Finset.le_sup' (fun p : ι × ι => G p.1 p.2) hmem

/-- The clusters of a matrix with at least two tips: the interior nodes. -/
noncomputable def interiorClustersOfGen (G : Gen ι) : Finset (Finset ι) :=
  (clustersOfGen G).filter fun B => 2 ≤ B.card

/-- The ranked clusters of a matrix: every cluster with at least two tips, with its rank, the
number of clusters with at least two tips of strictly smaller height. -/
noncomputable def rankedClustersOfGen (G : Gen ι) : Finset (Finset ι × ℕ) :=
  (interiorClustersOfGen G).image fun B =>
    (B, ((interiorClustersOfGen G).filter fun B' => clusterHeight G B' < clusterHeight G B).card)

/-! ### Measurability of the recipe -/

theorem measurableSet_mem_clustersOfGen (B : Finset ι) :
    MeasurableSet {G : Gen ι | B ∈ clustersOfGen G} := by
  have e : {G : Gen ι | B ∈ clustersOfGen G}
      = {G : Gen ι | B.Nonempty} ∩ {G : Gen ι | IsCluster Finset.univ G B} := by
    ext G; exact mem_clustersOfGen
  rw [e]
  exact (MeasurableSet.const _).inter (measurableSet_setOf_isCluster _ _)

/-- The clusters are a measurable function of the matrix. -/
theorem measurable_clustersOfGen : Measurable (clustersOfGen : Gen ι → Finset (Finset ι)) :=
  measurable_of_finite_pattern (fun B : Finset ι => {G : Gen ι | B ∈ clustersOfGen G})
    measurableSet_mem_clustersOfGen _ fun G G' h => Finset.ext fun B => h B

/-- The clusters with at least two tips are a measurable function of the matrix. -/
theorem measurable_interiorClustersOfGen :
    Measurable (interiorClustersOfGen : Gen ι → Finset (Finset ι)) :=
  measurable_of_finite_pattern (fun B : Finset ι => {G : Gen ι | B ∈ clustersOfGen G})
    measurableSet_mem_clustersOfGen _ fun G G' h => by
      have h1 : clustersOfGen G = clustersOfGen G' := Finset.ext fun B => h B
      rw [interiorClustersOfGen, interiorClustersOfGen, h1]

/-- The height of a set of tips is a measurable function of the matrix. -/
theorem measurable_clusterHeight (B : Finset ι) :
    Measurable fun G : Gen ι => clusterHeight G B := by
  by_cases h : B.offDiag.Nonempty
  · have hm := Finset.measurable_sup' h (f := fun (p : ι × ι) (G : Gen ι) => G p.1 p.2)
      fun p _ => measurable_entry p.1 p.2
    have e : (fun G : Gen ι => clusterHeight G B)
        = B.offDiag.sup' h fun (p : ι × ι) (G : Gen ι) => G p.1 p.2 := by
      funext G
      rw [clusterHeight, dif_pos h, Finset.sup'_apply]
    rw [e]; exact hm
  · have e : (fun G : Gen ι => clusterHeight G B) = fun _ => 0 := by
      funext G
      rw [clusterHeight, dif_neg h]
    rw [e]; exact measurable_const

/-- The ranked clusters are a measurable function of the matrix. -/
theorem measurable_rankedClustersOfGen :
    Measurable (rankedClustersOfGen : Gen ι → Finset (Finset ι × ℕ)) := by
  refine measurable_of_finite_pattern
    (J := Finset ι ⊕ (Finset ι × Finset ι))
    (fun j => Sum.elim (fun B : Finset ι => {G : Gen ι | B ∈ clustersOfGen G})
      (fun q : Finset ι × Finset ι => {G : Gen ι | clusterHeight G q.1 < clusterHeight G q.2}) j)
    ?_ _ ?_
  · rintro (B | q)
    · exact measurableSet_mem_clustersOfGen B
    · exact measurableSet_lt (measurable_clusterHeight q.1) (measurable_clusterHeight q.2)
  · intro G G' h
    have h1 : clustersOfGen G = clustersOfGen G' := Finset.ext fun B => h (Sum.inl B)
    have h2 : ∀ B' B : Finset ι,
        (clusterHeight G B' < clusterHeight G B) = (clusterHeight G' B' < clusterHeight G' B) :=
      fun B' B => propext (h (Sum.inr (B', B)))
    simp only [rankedClustersOfGen, interiorClustersOfGen, h1, h2]

/-! ### Interior nodes of an oriented tree and its matrix -/

namespace OrientedTimeTree

/-- The tip set of an interior node is within the tips, every height between two of its tips is at
most the height of the node, and two of its tips meet at the node. -/
theorem nodeClusters_spec {o : OrientedTimeTree ι} (ho : o.WellFormed) {B : Finset ι} {h : ℝ}
    (hp : (B, h) ∈ nodeClusters o) :
    B ⊆ tips o ∧ (∀ a ∈ B, ∀ b ∈ B, toGen o a b ≤ h) ∧
      ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ toGen o a b = h := by
  induction o with
  | leaf i t => simp [nodeClusters] at hp
  | node h0 l r ihl ihr =>
    have hwf := ho
    obtain ⟨hd, hlh, hrh, hl, hr⟩ := ho
    rw [nodeClusters, Finset.mem_insert, Finset.mem_union] at hp
    rcases hp with hp | hp | hp
    · rw [Prod.mk.injEq] at hp
      obtain ⟨hB, hh⟩ := hp
      rw [hB, hh]
      refine ⟨subset_rfl, fun a ha b hb => toGen_le_height hwf ha hb, ?_⟩
      obtain ⟨a, ha⟩ := l.tips_nonempty
      obtain ⟨b, hb⟩ := r.tips_nonempty
      exact ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_right _ hb,
        fun e => Finset.disjoint_left.1 hd ha (by rw [e]; exact hb), toGen_node_cross _ hd ha hb⟩
    · obtain ⟨hs, hle, a, ha, b, hb, hab, e⟩ := ihl hl hp
      refine ⟨hs.trans Finset.subset_union_left, fun a ha b hb => ?_, a, ha, b, hb, hab, ?_⟩
      · rw [toGen_node_left h0 r (hs ha) (hs hb)]; exact hle a ha b hb
      · rw [toGen_node_left h0 r (hs ha) (hs hb)]; exact e
    · obtain ⟨hs, hle, a, ha, b, hb, hab, e⟩ := ihr hr hp
      refine ⟨hs.trans Finset.subset_union_right, fun a ha b hb => ?_, a, ha, b, hb, hab, ?_⟩
      · rw [toGen_node_right h0 hd (hs ha) (hs hb)]; exact hle a ha b hb
      · rw [toGen_node_right h0 hd (hs ha) (hs hb)]; exact e

/-- The height of an interior node is the largest height between two of its tips. -/
theorem clusterHeight_toGen {o : OrientedTimeTree ι} (ho : o.WellFormed) {B : Finset ι} {h : ℝ}
    (hp : (B, h) ∈ nodeClusters o) : clusterHeight (toGen o) B = h := by
  obtain ⟨-, hle, hex⟩ := nodeClusters_spec ho hp
  exact clusterHeight_eq (fun a ha b hb _ => hle a ha b hb) hex

/-- The clusters are the single tips and the tip sets of the interior nodes. -/
theorem clusters_eq_union (o : OrientedTimeTree ι) :
    clusters o = (tips o).image (fun i => ({i} : Finset ι)) ∪ (nodeClusters o).image Prod.fst := by
  induction o with
  | leaf i t => simp [clusters, nodeClusters]
  | node h l r ihl ihr =>
    simp only [clusters, nodeClusters, tips_node, ihl, ihr, Finset.image_union, Finset.image_insert]
    ext B
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto

/-- The node heights are the heights of the interior nodes. -/
theorem nodeHeights_eq_image (o : OrientedTimeTree ι) :
    nodeHeights o = (nodeClusters o).image Prod.snd := by
  induction o with
  | leaf i t => simp [nodeHeights, nodeClusters]
  | node h l r ihl ihr =>
    simp only [nodeHeights, nodeClusters, ihl, ihr, Finset.image_union, Finset.image_insert]

/-- The node heights are distinct exactly when no two interior nodes have the same height. -/
theorem distinctHeights_iff_injOn {o : OrientedTimeTree ι} (ho : o.WellFormed) :
    DistinctHeights o ↔ Set.InjOn Prod.snd (nodeClusters o : Set (Finset ι × ℝ)) := by
  induction o with
  | leaf i t =>
    refine ⟨fun _ p hp => ?_, fun _ => trivial⟩
    simp [nodeClusters] at hp
  | node h0 l r ihl ihr =>
    obtain ⟨hd, hlh, hrh, hl, hr⟩ := ho
    have memL : ∀ p : Finset ι × ℝ, p ∈ nodeClusters l → p.2 ∈ nodeHeights l := fun p hp =>
      mem_nodeHeights_of_mem_nodeClusters (B := p.1) (h := p.2) hp
    have memR : ∀ p : Finset ι × ℝ, p ∈ nodeClusters r → p.2 ∈ nodeHeights r := fun p hp =>
      mem_nodeHeights_of_mem_nodeClusters (B := p.1) (h := p.2) hp
    have hmem : ∀ p : Finset ι × ℝ, p ∈ (nodeClusters (node h0 l r) : Set (Finset ι × ℝ)) ↔
        p = (tips l ∪ tips r, h0) ∨ p ∈ nodeClusters l ∨ p ∈ nodeClusters r := fun p => by
      rw [Finset.mem_coe, nodeClusters, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2, h3, hdl, hdr⟩ p hp q hq e
      have il := (ihl hl).1 hdl
      have ir := (ihr hr).1 hdr
      rcases (hmem p).1 hp with hp | hp | hp <;> rcases (hmem q).1 hq with hq | hq | hq
      · rw [hp, hq]
      · rw [hp] at e
        exact absurd (show h0 ∈ nodeHeights l by rw [show h0 = q.2 from e]; exact memL q hq) h1
      · rw [hp] at e
        exact absurd (show h0 ∈ nodeHeights r by rw [show h0 = q.2 from e]; exact memR q hq) h2
      · rw [hq] at e
        exact absurd (show h0 ∈ nodeHeights l by rw [← show p.2 = h0 from e]; exact memL p hp) h1
      · exact il (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) e
      · exact absurd (memR q hq) (Finset.disjoint_left.1 h3 (by rw [← e]; exact memL p hp))
      · rw [hq] at e
        exact absurd (show h0 ∈ nodeHeights r by rw [← show p.2 = h0 from e]; exact memR p hp) h2
      · exact absurd (memR p hp) (Finset.disjoint_left.1 h3 (by rw [e]; exact memL q hq))
      · exact ir (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) e
    · intro hinj
      have htop : (tips l ∪ tips r, h0) ∈ (nodeClusters (node h0 l r) : Set (Finset ι × ℝ)) :=
        (hmem _).2 (Or.inl rfl)
      obtain ⟨b, hb⟩ := r.tips_nonempty
      obtain ⟨a, ha⟩ := l.tips_nonempty
      refine ⟨fun hc => ?_, fun hc => ?_, Finset.disjoint_left.2 fun x hxl hxr => ?_,
        (ihl hl).2 fun p hp q hq e => hinj ((hmem p).2 (Or.inr (Or.inl (Finset.mem_coe.1 hp))))
          ((hmem q).2 (Or.inr (Or.inl (Finset.mem_coe.1 hq)))) e,
        (ihr hr).2 fun p hp q hq e => hinj ((hmem p).2 (Or.inr (Or.inr (Finset.mem_coe.1 hp))))
          ((hmem q).2 (Or.inr (Or.inr (Finset.mem_coe.1 hq)))) e⟩
      · rw [nodeHeights_eq_image, Finset.mem_image] at hc
        obtain ⟨p, hp, e⟩ := hc
        have hpe := hinj ((hmem p).2 (Or.inr (Or.inl hp))) htop e
        have hsub := (nodeClusters_spec hl (B := p.1) (h := p.2) hp).1
        rw [hpe] at hsub
        exact Finset.disjoint_left.1 hd (hsub (Finset.mem_union_right _ hb)) hb
      · rw [nodeHeights_eq_image, Finset.mem_image] at hc
        obtain ⟨p, hp, e⟩ := hc
        have hpe := hinj ((hmem p).2 (Or.inr (Or.inr hp))) htop e
        have hsub := (nodeClusters_spec hr (B := p.1) (h := p.2) hp).1
        rw [hpe] at hsub
        exact Finset.disjoint_left.1 hd ha (hsub (Finset.mem_union_left _ ha))
      · rw [nodeHeights_eq_image, Finset.mem_image] at hxl hxr
        obtain ⟨p, hp, e⟩ := hxl
        obtain ⟨q, hq, e'⟩ := hxr
        have hpq := hinj ((hmem p).2 (Or.inr (Or.inl hp))) ((hmem q).2 (Or.inr (Or.inr hq)))
          (e.trans e'.symm)
        obtain ⟨hsl, -, c, hc, -⟩ := nodeClusters_spec hl (B := p.1) (h := p.2) hp
        have hsr := (nodeClusters_spec hr (B := q.1) (h := q.2) hq).1
        rw [← hpq] at hsr
        exact Finset.disjoint_left.1 hd (hsl hc) (hsr hc)

/-- For a well-formed tree on all the tips, the clusters read off its matrix are its clusters. -/
theorem clustersOfGen_toGen {o : OrientedTimeTree ι} (ho : o.WellFormed)
    (ht : tips o = Finset.univ) : clustersOfGen (toGen o) = clusters o := by
  ext B
  rw [mem_clustersOfGen, mem_clusters_iff ho, ht]
  exact ⟨fun h => ⟨Finset.subset_univ _, h⟩, fun h => h.2⟩

/-- For a well-formed tree on all the tips, the clusters with at least two tips read off its
matrix are the tip sets of its interior nodes. -/
theorem interiorClustersOfGen_toGen {o : OrientedTimeTree ι} (ho : o.WellFormed)
    (ht : tips o = Finset.univ) :
    interiorClustersOfGen (toGen o) = (nodeClusters o).image Prod.fst := by
  rw [interiorClustersOfGen, clustersOfGen_toGen ho ht]
  ext B
  rw [Finset.mem_filter, clusters_eq_union, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, -, rfl⟩ | h, h2⟩
    · rw [Finset.card_singleton] at h2; omega
    · exact h
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨-, -, a, ha, b, hb, hab, -⟩ := nodeClusters_spec ho (B := p.1) (h := p.2) hp
    exact ⟨Or.inr ⟨p, hp, rfl⟩, Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩⟩

end OrientedTimeTree

/-- Ranking the first components of a set of pairs by a height function that returns the second
component is ranking by the second components. -/
theorem image_rank_eq (N : Finset (Finset ι × ℝ)) (cH : Finset ι → ℝ)
    (h2 : ∀ p ∈ N, cH p.1 = p.2) (h3 : Set.InjOn Prod.snd (N : Set (Finset ι × ℝ))) :
    ((N.image Prod.fst).image fun B =>
        (B, ((N.image Prod.fst).filter fun B' => cH B' < cH B).card))
      = N.image fun p => (p.1, rankIn (N.image Prod.snd) p.2) := by
  rw [Finset.image_image]
  refine Finset.image_congr fun p hp => ?_
  have hp' : p ∈ N := Finset.mem_coe.1 hp
  show (p.1, ((N.image Prod.fst).filter fun B' => cH B' < cH p.1).card)
    = (p.1, rankIn (N.image Prod.snd) p.2)
  rw [rankIn, h2 p hp']
  have hinj : Set.InjOn cH (((N.image Prod.fst).filter fun B' => cH B' < p.2 : Finset (Finset ι)) :
      Set (Finset ι)) := by
    intro B hB B' hB' e
    obtain ⟨hB1, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hB)
    obtain ⟨hB1', -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hB')
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hB1
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hB1'
    rw [h2 q hq, h2 q' hq'] at e
    rw [h3 (Finset.mem_coe.2 hq) (Finset.mem_coe.2 hq') e]
  rw [← Finset.card_image_of_injOn hinj]
  congr 2
  ext x
  rw [Finset.mem_image, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨hB1, hlt⟩ := Finset.mem_filter.1 hB
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hB1
    exact ⟨⟨q, hq, (h2 q hq).symm⟩, hlt⟩
  · rintro ⟨⟨q, hq, rfl⟩, hlt⟩
    refine ⟨q.1, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hq, ?_⟩, h2 q hq⟩
    rw [h2 q hq]; exact hlt

namespace OrientedTimeTree

/-- For a well-formed tree on all the tips with distinct node heights, the ranked clusters read
off its matrix are its interior nodes, each with the rank of its height. -/
theorem rankedClustersOfGen_toGen {o : OrientedTimeTree ι} (ho : o.WellFormed)
    (ht : tips o = Finset.univ) (hd : DistinctHeights o) :
    rankedClustersOfGen (toGen o)
      = (nodeClusters o).image fun p => (p.1, rankIn (nodeHeights o) p.2) := by
  rw [rankedClustersOfGen, interiorClustersOfGen_toGen ho ht, nodeHeights_eq_image]
  exact image_rank_eq _ _ (fun p hp => clusterHeight_toGen ho (B := p.1) (h := p.2) hp)
    ((distinctHeights_iff_injOn ho).1 hd)

end OrientedTimeTree

/-! ### Agreement with time-trees -/

/-- **The clusters read off the matrix of a time-tree are its clusters.** -/
theorem TimeTree.clustersOfGen_toGen (t : TimeTree ι) (ht : t.tips = Finset.univ) :
    clustersOfGen t.toGen = t.clusters := by
  obtain ⟨o, ho, rfl⟩ := TimeTree.exists_rep t
  exact OrientedTimeTree.clustersOfGen_toGen ho ht

/-- **The ranked clusters read off the matrix of a time-tree are the ranked interior vertices of
its ranked tree.** -/
theorem TimeTree.rankedClustersOfGen_toGen (t : TimeTree ι) (ht : t.tips = Finset.univ)
    (hd : t.DistinctHeights) :
    rankedClustersOfGen t.toGen = (t.toRanked hd).rankedClusters := by
  obtain ⟨o, ho, rfl⟩ := TimeTree.exists_rep t
  rw [TimeTree.toRanked_mk o ho hd, RankedTree.rankedClusters_mk,
    OrientedTimeTree.rankedClusters_toRanked]
  exact OrientedTimeTree.rankedClustersOfGen_toGen ho ht hd

/-! ### Which matrices are matrices of trees -/

/-- The conditions on the entries among the tips `U` that make `G` the matrix of a tree with tips
`U`: the matrix is symmetric, every tip is sampled strictly below every height at which it meets
another tip, and of the three heights among any three tips the two largest are equal and the third
is strictly smaller. The last condition says that the tree is binary and that every node is
strictly above its children. -/
def IsTreeGen (U : Finset ι) (G : Gen ι) : Prop :=
  (∀ i, i ∈ U → ∀ j, j ∈ U → G i j = G j i) ∧
  (∀ i, i ∈ U → ∀ j, j ∈ U → i ≠ j → G i i < G i j) ∧
  ∀ i, i ∈ U → ∀ j, j ∈ U → ∀ k, k ∈ U → i ≠ j → j ≠ k → i ≠ k →
    (G i j < G i k ∧ G i k = G j k) ∨ (G i k < G i j ∧ G i j = G j k) ∨
      (G j k < G i j ∧ G i j = G i k)

theorem IsTreeGen.mono {U V : Finset ι} {G : Gen ι} (h : IsTreeGen U G) (hVU : V ⊆ U) :
    IsTreeGen V G :=
  ⟨fun i hi j hj => h.1 i (hVU hi) j (hVU hj), fun i hi j hj => h.2.1 i (hVU hi) j (hVU hj),
    fun i hi j hj k hk => h.2.2 i (hVU hi) j (hVU hj) k (hVU hk)⟩

/-- The conditions for a tree are measurable conditions on the matrix. -/
theorem measurableSet_setOf_isTreeGen (U : Finset ι) :
    MeasurableSet {G : Gen ι | IsTreeGen U G} := by
  have hlt : ∀ i j k l : ι, MeasurableSet {G : Gen ι | G i j < G k l} := fun i j k l =>
    measurableSet_lt (measurable_entry i j) (measurable_entry k l)
  have heq : ∀ i j k l : ι, MeasurableSet {G : Gen ι | G i j = G k l} := fun i j k l =>
    measurableSet_eq_fun (measurable_entry i j) (measurable_entry k l)
  have h1 : MeasurableSet {G : Gen ι | ∀ i, i ∈ U → ∀ j, j ∈ U → G i j = G j i} :=
    measurableSet_forall_mem_of_countable (· ∈ U) fun i _ =>
      measurableSet_forall_mem_of_countable (· ∈ U) fun j _ => heq i j j i
  have h2 : MeasurableSet {G : Gen ι | ∀ i, i ∈ U → ∀ j, j ∈ U → i ≠ j → G i i < G i j} :=
    measurableSet_forall_mem_of_countable (· ∈ U) fun i _ =>
      measurableSet_forall_mem_of_countable (· ∈ U) fun j _ =>
        (MeasurableSet.const _).imp (hlt i i i j)
  have h3 : MeasurableSet {G : Gen ι | ∀ i, i ∈ U → ∀ j, j ∈ U → ∀ k, k ∈ U →
      i ≠ j → j ≠ k → i ≠ k →
      (G i j < G i k ∧ G i k = G j k) ∨ (G i k < G i j ∧ G i j = G j k) ∨
        (G j k < G i j ∧ G i j = G i k)} :=
    measurableSet_forall_mem_of_countable (· ∈ U) fun i _ =>
      measurableSet_forall_mem_of_countable (· ∈ U) fun j _ =>
        measurableSet_forall_mem_of_countable (· ∈ U) fun k _ =>
          (MeasurableSet.const _).imp <| (MeasurableSet.const _).imp <|
            (MeasurableSet.const _).imp <|
              (((hlt i j i k).inter (heq i k j k)).union
                (((hlt i k i j).inter (heq i j j k)).union ((hlt j k i j).inter (heq i j i k))))
  exact h1.inter (h2.inter h3)

namespace OrientedTimeTree

/-- **The matrix of a well-formed tree satisfies the conditions for a tree.** -/
theorem isTreeGen_toGen {o : OrientedTimeTree ι} (ho : o.WellFormed) :
    IsTreeGen (tips o) (toGen o) := by
  induction o with
  | leaf i t =>
    refine ⟨fun a _ b _ => toGen_symm _ a b, fun a ha b hb hab => ?_,
      fun a ha b hb c hc hab => ?_⟩
    · rw [tips_leaf, Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · rw [tips_leaf, Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
  | node h l r ihl ihr =>
    obtain ⟨hd, hlh, hrh, hl, hr⟩ := ho
    have L : ∀ a ∈ tips l, ∀ b ∈ tips l,
        toGen (node h l r) a b = toGen l a b ∧ toGen (node h l r) a b < h := fun a ha b hb => by
      rw [toGen_node_left h r ha hb]
      exact ⟨rfl, (toGen_le_height hl ha hb).trans_lt hlh⟩
    have R : ∀ a ∈ tips r, ∀ b ∈ tips r,
        toGen (node h l r) a b = toGen r a b ∧ toGen (node h l r) a b < h := fun a ha b hb => by
      rw [toGen_node_right h hd ha hb]
      exact ⟨rfl, (toGen_le_height hr ha hb).trans_lt hrh⟩
    have X : ∀ a ∈ tips l, ∀ b ∈ tips r, toGen (node h l r) a b = h := fun a ha b hb =>
      toGen_node_cross h hd ha hb
    have X' : ∀ a ∈ tips r, ∀ b ∈ tips l, toGen (node h l r) a b = h := fun a ha b hb =>
      toGen_node_cross' h hd ha hb
    obtain ⟨-, dl, tl⟩ := ihl hl
    obtain ⟨-, dr, tr⟩ := ihr hr
    refine ⟨fun a _ b _ => toGen_symm _ a b, ?_, ?_⟩
    · intro i hi j hj hij
      rw [tips_node, Finset.mem_union] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · rw [(L i hi i hi).1, (L i hi j hj).1]; exact dl i hi j hj hij
      · rw [X i hi j hj]; exact (L i hi i hi).2
      · rw [X' i hi j hj]; exact (R i hi i hi).2
      · rw [(R i hi i hi).1, (R i hi j hj).1]; exact dr i hi j hj hij
    · intro i hi j hj k hk hij hjk hik
      rw [tips_node, Finset.mem_union] at hi hj hk
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> rcases hk with hk | hk
      · rw [(L i hi j hj).1, (L i hi k hk).1, (L j hj k hk).1]
        exact tl i hi j hj k hk hij hjk hik
      · exact Or.inl ⟨by rw [X i hi k hk]; exact (L i hi j hj).2, by rw [X i hi k hk, X j hj k hk]⟩
      · exact Or.inr (Or.inl ⟨by rw [X i hi j hj]; exact (L i hi k hk).2,
          by rw [X i hi j hj, X' j hj k hk]⟩)
      · exact Or.inr (Or.inr ⟨by rw [X i hi j hj]; exact (R j hj k hk).2,
          by rw [X i hi j hj, X i hi k hk]⟩)
      · exact Or.inr (Or.inr ⟨by rw [X' i hi j hj]; exact (L j hj k hk).2,
          by rw [X' i hi j hj, X' i hi k hk]⟩)
      · exact Or.inr (Or.inl ⟨by rw [X' i hi j hj]; exact (R i hi k hk).2,
          by rw [X' i hi j hj, X j hj k hk]⟩)
      · exact Or.inl ⟨by rw [X' i hi k hk]; exact (R i hi j hj).2,
          by rw [X' i hi k hk, X' j hj k hk]⟩
      · rw [(R i hi j hj).1, (R i hi k hk).1, (R j hj k hk).1]
        exact tr i hi j hj k hk hij hjk hik

end OrientedTimeTree

/-- **A matrix satisfying the conditions for a tree is the matrix of a well-formed tree.** The
root is at the largest height between two different tips; one child holds a tip `a` of a pair
meeting there together with the tips meeting `a` strictly lower, the other child the rest. -/
theorem exists_tree_of_isTreeGen {G : Gen ι} : ∀ U : Finset ι, U.Nonempty → IsTreeGen U G →
    ∃ o : OrientedTimeTree ι, o.WellFormed ∧ o.tips = U ∧
      ∀ a ∈ U, ∀ b ∈ U, o.toGen a b = G a b := by
  classical
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hne hG
    have hsym := hG.1
    have hdiag := hG.2.1
    have h3 := hG.2.2
    rcases Nat.lt_or_ge 1 U.card with hc | hc
    · obtain ⟨a0, ha0, b0, hb0, hab0⟩ := Finset.one_lt_card.1 hc
      have hoff : U.offDiag.Nonempty := ⟨(a0, b0), Finset.mem_offDiag.2 ⟨ha0, hb0, hab0⟩⟩
      obtain ⟨⟨a, b⟩, hp, hmax⟩ :=
        Finset.exists_max_image U.offDiag (fun p : ι × ι => G p.1 p.2) hoff
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 hp
      obtain ⟨h, hh⟩ : ∃ h : ℝ, h = G a b := ⟨_, rfl⟩
      have hmax' : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G x y ≤ h := fun x hx y hy hxy => by
        rw [hh]; exact hmax (x, y) (Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩)
      obtain ⟨L, hL⟩ : ∃ L : Finset ι, ∀ k, k ∈ L ↔ k ∈ U ∧ (k = a ∨ G a k < h) :=
        ⟨U.filter fun k => k = a ∨ G a k < h, fun k => Finset.mem_filter⟩
      obtain ⟨R, hR⟩ : ∃ R : Finset ι, ∀ k, k ∈ R ↔ k ∈ U ∧ ¬ (k = a ∨ G a k < h) :=
        ⟨U.filter fun k => ¬ (k = a ∨ G a k < h), fun k => Finset.mem_filter⟩
      have hRa : ∀ k ∈ R, k ∈ U ∧ k ≠ a ∧ G a k = h := fun k hk => by
        obtain ⟨hkU, hk'⟩ := (hR k).1 hk
        rw [not_or, not_lt] at hk'
        exact ⟨hkU, hk'.1, le_antisymm (hmax' a ha k hkU (Ne.symm hk'.1)) hk'.2⟩
      have haL : a ∈ L := (hL a).2 ⟨ha, Or.inl rfl⟩
      have hbR : b ∈ R := (hR b).2 ⟨hb, by
        rw [not_or, not_lt]; exact ⟨Ne.symm hab, hh.le⟩⟩
      have hLR : Disjoint L R :=
        Finset.disjoint_left.2 fun k h1 h2 => ((hR k).1 h2).2 ((hL k).1 h1).2
      have hLU : L ⊆ U := fun k hk => ((hL k).1 hk).1
      have hRU : R ⊆ U := fun k hk => ((hR k).1 hk).1
      have hLss : L ⊂ U := ⟨hLU, fun hUL => ((hR b).1 hbR).2 ((hL b).1 (hUL hb)).2⟩
      have hRss : R ⊂ U := ⟨hRU, fun hUR => ((hR a).1 (hUR ha)).2 (Or.inl rfl)⟩
      have hsplit : ∀ u ∈ U, u ∈ L ∨ u ∈ R := fun u hu => by
        by_cases c : u = a ∨ G a u < h
        · exact Or.inl ((hL u).2 ⟨hu, c⟩)
        · exact Or.inr ((hR u).2 ⟨hu, c⟩)
      have hunion : L ∪ R = U := by
        ext k
        rw [Finset.mem_union]
        exact ⟨fun hk => hk.elim (fun hk => hLU hk) fun hk => hRU hk, hsplit k⟩
      -- two tips on the side of `a` meet strictly below `h`
      have hi : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → G i j < h := by
        intro i hiL j hjL hij
        obtain ⟨hiU, hi'⟩ := (hL i).1 hiL
        obtain ⟨hjU, hj'⟩ := (hL j).1 hjL
        by_cases hia : i = a
        · have hja : j ≠ a := fun e => hij (hia.trans e.symm)
          rw [hia]; exact hj'.resolve_left hja
        · have hi'' := hi'.resolve_left hia
          by_cases hja : j = a
          · rw [hja, hsym i hiU a ha]; exact hi''
          · have hj'' := hj'.resolve_left hja
            rcases h3 a ha i hiU j hjU (Ne.symm hia) hij (Ne.symm hja) with
              ⟨-, e⟩ | ⟨-, e⟩ | ⟨lt, -⟩
            · rw [← e]; exact hj''
            · rw [← e]; exact hi''
            · exact lt.trans hi''
      -- tips on different sides meet at `h`
      have hii : ∀ i ∈ L, ∀ j ∈ R, G i j = h := by
        intro i hiL j hjR
        obtain ⟨hjU, hja, hje⟩ := hRa j hjR
        obtain ⟨hiU, hi'⟩ := (hL i).1 hiL
        by_cases hia : i = a
        · rw [hia]; exact hje
        · have hi'' := hi'.resolve_left hia
          have hij : i ≠ j := fun e => Finset.disjoint_left.1 hLR hiL (by rw [e]; exact hjR)
          rcases h3 a ha i hiU j hjU (Ne.symm hia) hij (Ne.symm hja) with
            ⟨-, e⟩ | ⟨lt, -⟩ | ⟨-, e⟩
          · rw [← e]; exact hje
          · rw [hje] at lt; exact absurd (lt.trans hi'') (lt_irrefl _)
          · rw [hje] at e; rw [e] at hi''; exact absurd hi'' (lt_irrefl _)
      -- two tips on the other side meet strictly below `h`
      have hiii : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → G i j < h := by
        intro i hiR j hjR hij
        obtain ⟨hiU, hia, hie⟩ := hRa i hiR
        obtain ⟨hjU, hja, hje⟩ := hRa j hjR
        rcases h3 a ha i hiU j hjU (Ne.symm hia) hij (Ne.symm hja) with
          ⟨lt, -⟩ | ⟨lt, -⟩ | ⟨lt, -⟩
        · rw [hie, hje] at lt; exact absurd lt (lt_irrefl _)
        · rw [hie, hje] at lt; exact absurd lt (lt_irrefl _)
        · rw [hie] at lt; exact lt
      -- every tip is sampled strictly below `h`
      have hD : ∀ x ∈ U, G x x < h := by
        intro x hx
        by_cases hxa : x = a
        · have hxb : x ≠ b := fun e => hab (hxa.symm.trans e)
          exact (hdiag x hx b hb hxb).trans_le (hmax' x hx b hb hxb)
        · exact (hdiag x hx a ha hxa).trans_le (hmax' x hx a ha hxa)
      obtain ⟨l, hl, hlt, hlG⟩ := ih L hLss ⟨a, haL⟩ (hG.mono hLU)
      obtain ⟨r, hr, hrt, hrG⟩ := ih R hRss ⟨b, hbR⟩ (hG.mono hRU)
      have hhl : l.height < h := by
        obtain ⟨x, hx, y, hy, e⟩ := TreeOfRun.exists_height_entry hl
        rw [hlt] at hx hy
        rw [← e, hlG x hx y hy]
        by_cases hxy : x = y
        · rw [← hxy]; exact hD x (hLU hx)
        · exact hi x hx y hy hxy
      have hhr : r.height < h := by
        obtain ⟨x, hx, y, hy, e⟩ := TreeOfRun.exists_height_entry hr
        rw [hrt] at hx hy
        rw [← e, hrG x hx y hy]
        by_cases hxy : x = y
        · rw [← hxy]; exact hD x (hRU hx)
        · exact hiii x hx y hy hxy
      have hd : Disjoint l.tips r.tips := by rw [hlt, hrt]; exact hLR
      refine ⟨OrientedTimeTree.node h l r, ⟨hd, hhl, hhr, hl, hr⟩, ?_, ?_⟩
      · rw [OrientedTimeTree.tips_node, hlt, hrt, hunion]
      · intro u hu v hv
        rcases hsplit u hu with hu' | hu' <;> rcases hsplit v hv with hv' | hv'
        · rw [OrientedTimeTree.toGen_node_left h r (by rw [hlt]; exact hu')
            (by rw [hlt]; exact hv')]
          exact hlG u hu' v hv'
        · rw [OrientedTimeTree.toGen_node_cross h hd (by rw [hlt]; exact hu')
            (by rw [hrt]; exact hv')]
          exact (hii u hu' v hv').symm
        · rw [OrientedTimeTree.toGen_node_cross' h hd (by rw [hrt]; exact hu')
            (by rw [hlt]; exact hv'), hsym u hu v hv]
          exact (hii v hv' u hu').symm
        · rw [OrientedTimeTree.toGen_node_right h hd (by rw [hrt]; exact hu')
            (by rw [hrt]; exact hv')]
          exact hrG u hu' v hv'
    · have hc1 : U.card = 1 := le_antisymm hc (Finset.card_pos.2 hne)
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc1
      refine ⟨OrientedTimeTree.leaf i (G i i), trivial, rfl, fun a ha b hb => ?_⟩
      rw [Finset.mem_singleton] at ha hb
      rw [ha, hb, OrientedTimeTree.toGen_leaf]

/-- **The matrices of time-trees on all the tips**, by comparisons of entries. -/
theorem exists_timeTree_iff {G : Gen ι} :
    (∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G)
      ↔ (Finset.univ : Finset ι).Nonempty ∧ IsTreeGen Finset.univ G := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨o, ho, rfl⟩ := TimeTree.exists_rep t
    refine ⟨?_, ?_⟩
    · rw [← ht]; exact TimeTree.tips_nonempty _
    · have h := OrientedTimeTree.isTreeGen_toGen ho
      rw [show o.tips = Finset.univ from ht] at h
      exact h
  · rintro ⟨hne, hG⟩
    obtain ⟨o, ho, ht, hoG⟩ := exists_tree_of_isTreeGen Finset.univ hne hG
    exact ⟨TimeTree.mk o ho, ht,
      funext fun a => funext fun b => hoG a (Finset.mem_univ a) b (Finset.mem_univ b)⟩

/-- No two clusters of the matrix with at least two tips have the same height. -/
def DistinctClusterHeights (G : Gen ι) : Prop :=
  ∀ B, B ∈ interiorClustersOfGen G → ∀ B', B' ∈ interiorClustersOfGen G →
    clusterHeight G B = clusterHeight G B' → B = B'

/-- A well-formed tree on all the tips has distinct node heights exactly when its matrix has
distinct cluster heights. -/
theorem OrientedTimeTree.distinctClusterHeights_toGen_iff {o : OrientedTimeTree ι}
    (ho : o.WellFormed) (ht : o.tips = Finset.univ) :
    DistinctClusterHeights o.toGen ↔ o.DistinctHeights := by
  rw [OrientedTimeTree.distinctHeights_iff_injOn ho]
  unfold DistinctClusterHeights
  rw [OrientedTimeTree.interiorClustersOfGen_toGen ho ht]
  constructor
  · intro h p hp q hq e
    have hp' := Finset.mem_coe.1 hp
    have hq' := Finset.mem_coe.1 hq
    have e1 : p.1 = q.1 :=
      h p.1 (Finset.mem_image_of_mem _ hp') q.1 (Finset.mem_image_of_mem _ hq') (by
        rw [OrientedTimeTree.clusterHeight_toGen ho (B := p.1) (h := p.2) hp',
          OrientedTimeTree.clusterHeight_toGen ho (B := q.1) (h := q.2) hq']
        exact e)
    exact Prod.ext e1 e
  · intro h B hB B' hB' e
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hB'
    rw [OrientedTimeTree.clusterHeight_toGen ho (B := p.1) (h := p.2) hp,
      OrientedTimeTree.clusterHeight_toGen ho (B := q.1) (h := q.2) hq] at e
    rw [h (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) e]

/-- A time-tree on all the tips has distinct node heights exactly when its matrix has distinct
cluster heights. -/
theorem TimeTree.distinctClusterHeights_toGen_iff (t : TimeTree ι) (ht : t.tips = Finset.univ) :
    DistinctClusterHeights t.toGen ↔ t.DistinctHeights := by
  obtain ⟨o, ho, rfl⟩ := TimeTree.exists_rep t
  exact OrientedTimeTree.distinctClusterHeights_toGen_iff ho ht

/-- **The matrices of time-trees on all the tips with distinct node heights**, by comparisons of
entries. -/
theorem exists_timeTree_distinct_iff {G : Gen ι} :
    (∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧ t.DistinctHeights)
      ↔ ((Finset.univ : Finset ι).Nonempty ∧ IsTreeGen Finset.univ G) ∧
        DistinctClusterHeights G := by
  constructor
  · rintro ⟨t, ht, rfl, hd⟩
    exact ⟨exists_timeTree_iff.1 ⟨t, ht, rfl⟩,
      (TimeTree.distinctClusterHeights_toGen_iff t ht).2 hd⟩
  · rintro ⟨hG, hd⟩
    obtain ⟨t, ht, rfl⟩ := exists_timeTree_iff.2 hG
    exact ⟨t, ht, rfl, (TimeTree.distinctClusterHeights_toGen_iff t ht).1 hd⟩

theorem measurableSet_setOf_distinctClusterHeights :
    MeasurableSet {G : Gen ι | DistinctClusterHeights G} := by
  have hmem : ∀ B : Finset ι, MeasurableSet {G : Gen ι | B ∈ interiorClustersOfGen G} :=
    fun B => measurable_interiorClustersOfGen
      (MeasurableSpace.measurableSet_top (s := {𝒞 : Finset (Finset ι) | B ∈ 𝒞}))
  show MeasurableSet {G : Gen ι | ∀ B, B ∈ interiorClustersOfGen G →
    ∀ B', B' ∈ interiorClustersOfGen G → clusterHeight G B = clusterHeight G B' → B = B'}
  exact measurableSet_forall_of_countable fun B => (hmem B).imp <|
    measurableSet_forall_of_countable fun B' => (hmem B').imp <|
      (measurableSet_eq_fun (measurable_clusterHeight B) (measurable_clusterHeight B')).imp
        (MeasurableSet.const _)

/-- **The matrices of time-trees on all the tips form a measurable set.** -/
theorem measurableSet_setOf_isTimeTree :
    MeasurableSet {G : Gen ι | ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G} := by
  have e : {G : Gen ι | ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G}
      = {G : Gen ι | (Finset.univ : Finset ι).Nonempty} ∩ {G : Gen ι | IsTreeGen Finset.univ G} := by
    ext G; exact exists_timeTree_iff
  rw [e]
  exact (MeasurableSet.const _).inter (measurableSet_setOf_isTreeGen _)

/-- **The matrices of time-trees on all the tips with distinct node heights form a measurable
set.** -/
theorem measurableSet_setOf_isTimeTree_distinct :
    MeasurableSet {G : Gen ι | ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧
      t.DistinctHeights} := by
  have e : {G : Gen ι | ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G ∧ t.DistinctHeights}
      = ({G : Gen ι | (Finset.univ : Finset ι).Nonempty} ∩ {G : Gen ι | IsTreeGen Finset.univ G})
        ∩ {G : Gen ι | DistinctClusterHeights G} := by
    ext G; exact exists_timeTree_distinct_iff
  rw [e]
  exact ((MeasurableSet.const _).inter (measurableSet_setOf_isTreeGen _)).inter
    measurableSet_setOf_distinctClusterHeights

end PhyloLean
