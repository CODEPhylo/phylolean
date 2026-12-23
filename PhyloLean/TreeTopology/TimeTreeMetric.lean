import PhyloLean.Cites
import PhyloLean.TreeTopology.Basic

/-!
# A metric on time-trees

A time-tree is determined by its tips and its matrix of heights (`TimeTree.ext_toGen`), so the
time-trees on a fixed set of tips `S` embed in the space of matrices `ι → ι → ℝ`, and the uniform
distance between matrices is a metric on them: two time-trees are within `ε` when every sampling
time and every height of a most recent common ancestor differ by at most `ε`.

The topology of a time-tree is read off strict inequalities between entries of its matrix
(`TimeTree.mem_clusters_iff`, `IsCluster`), so it does not change under small perturbations:
**the topology is locally constant on time-trees**. The space of time-trees on `S` is the disjoint
union of the open sets of time-trees with a given topology; nearby trees with different
topologies would need two node heights to meet, which a time-tree does not allow.

| Object | Meaning |
|---|---|
| `TimeTreeOn S` | the time-trees whose tips are `S` |
| `dist t t'` | the largest difference between corresponding entries of the matrices of heights |

| Theorem | Statement |
|---|---|
| `TimeTreeOn.dist_def`, `TimeTreeOn.dist_le_iff` | the distance is the uniform distance between the matrices |
| `TimeTreeOn.abs_toGen_sub_le` | each entry of the matrix moves by at most the distance |
| `TimeTreeOn.abs_height_sub_le` | so does the height of the root |
| `TimeTreeOn.eventually_topology_eq`, `TimeTreeOn.isLocallyConstant_topology` | **the topology is locally constant**: time-trees close enough to `t` have the topology of `t` |
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The time-trees whose tips are `S`. -/
def TimeTreeOn (S : Finset ι) : Type _ := {t : TimeTree ι // t.tips = S}

namespace TimeTreeOn

variable {S : Finset ι}

theorem toGen_injective : Function.Injective fun t : TimeTreeOn S => TimeTree.toGen t.1 := by
  intro t t' h
  refine Subtype.ext (TimeTree.ext_toGen (t.2.trans t'.2.symm) fun a _ b _ => ?_)
  exact congrFun (congrFun h a) b

/-- The uniform distance between the matrices of heights. -/
noncomputable instance : MetricSpace (TimeTreeOn S) :=
  MetricSpace.induced (fun t => TimeTree.toGen t.1) toGen_injective inferInstance

theorem dist_def (t t' : TimeTreeOn S) : dist t t' = dist t.1.toGen t'.1.toGen := rfl

/-- Two time-trees are within `c` when every pair of corresponding entries is. -/
theorem dist_le_iff {t t' : TimeTreeOn S} {c : ℝ} (hc : 0 ≤ c) :
    dist t t' ≤ c ↔ ∀ a b, |t.1.toGen a b - t'.1.toGen a b| ≤ c := by
  rw [dist_def, dist_pi_le_iff hc]
  refine forall_congr' fun a => ?_
  rw [dist_pi_le_iff hc]
  simp only [Real.dist_eq]

/-- Each sampling time and each height of a common ancestor moves by at most the distance. -/
theorem abs_toGen_sub_le (t t' : TimeTreeOn S) (a b : ι) :
    |t.1.toGen a b - t'.1.toGen a b| ≤ dist t t' :=
  (dist_le_iff dist_nonneg).1 le_rfl a b

/-- The root height is an entry of the matrix: the sampling time of a single tip, or the height
at which two tips on either side of the root meet. -/
theorem exists_toGen_eq_height (t : TimeTree ι) :
    ∃ a ∈ t.tips, ∃ b ∈ t.tips, t.toGen a b = t.height := by
  obtain ⟨o, ho, rfl⟩ := TimeTree.exists_rep t
  cases o with
  | leaf i s => exact ⟨i, by simp, i, by simp, by simp [OrientedTimeTree.toGen]⟩
  | node h l r =>
    obtain ⟨a, ha⟩ := l.tips_nonempty
    obtain ⟨b, hb⟩ := r.tips_nonempty
    refine ⟨a, by simp [ha], b, by simp [hb], ?_⟩
    simp only [TimeTree.toGen_mk, TimeTree.height_mk, OrientedTimeTree.height_node]
    exact OrientedTimeTree.toGen_node_cross h ho.1 ha hb

/-- The root height moves by at most the distance. -/
theorem abs_height_sub_le (t t' : TimeTreeOn S) : |t.1.height - t'.1.height| ≤ dist t t' := by
  have key : ∀ u u' : TimeTreeOn S, u.1.height - u'.1.height ≤ dist u u' := by
    intro u u'
    obtain ⟨a, ha, b, hb, hab⟩ := exists_toGen_eq_height u.1
    have ha' : a ∈ u'.1.tips := by rw [u'.2, ← u.2]; exact ha
    have hb' : b ∈ u'.1.tips := by rw [u'.2, ← u.2]; exact hb
    have h1 := TimeTree.toGen_le_height u'.1 ha' hb'
    have h2 := (abs_le.1 (abs_toGen_sub_le u u' a b)).2
    linarith
  rw [abs_le]
  exact ⟨by have := key t' t; rw [dist_comm] at this; linarith, key t t'⟩

theorem continuous_toGen (a b : ι) : Continuous fun t : TimeTreeOn S => t.1.toGen a b :=
  (continuous_apply b).comp ((continuous_apply a).comp
    (Isometry.continuous fun _ _ => rfl : Continuous fun t : TimeTreeOn S => t.1.toGen))

/-- A cluster of `t` is a cluster of every time-tree close enough to `t`: its defining
inequalities are strict. -/
theorem eventually_mem_clusters (t : TimeTreeOn S) {B : Finset ι} (hB : B ∈ t.1.clusters) :
    ∀ᶠ t' in 𝓝 t, B ∈ t'.1.clusters := by
  rw [TimeTree.mem_clusters_iff] at hB
  obtain ⟨hsub, hne, hcl⟩ := hB
  have hcl' : ∀ᶠ t' in 𝓝 t, IsCluster S (TimeTree.toGen t'.1) B := by
    unfold IsCluster
    simp only [eventually_all_finset]
    intro i hi i' hi' k hk j hj
    rw [t.2] at hcl
    exact (continuous_toGen i i').continuousAt.eventually_lt (continuous_toGen k j).continuousAt
      (hcl i hi i' hi' k hk j hj)
  filter_upwards [hcl'] with t' h
  rw [TimeTree.mem_clusters_iff, t'.2]
  exact ⟨t.2 ▸ hsub, hne, h⟩

/-- **The topology is locally constant**: every time-tree close enough to `t` has the topology
of `t`. -/
theorem eventually_topology_eq (t : TimeTreeOn S) :
    ∀ᶠ t' in 𝓝 t, t'.1.topology = t.1.topology := by
  have h : ∀ᶠ t' in 𝓝 t, ∀ B ∈ t.1.clusters, B ∈ t'.1.clusters :=
    eventually_all_finset _ |>.2 fun B hB => eventually_mem_clusters t hB
  filter_upwards [h] with t' h
  refine TreeTopology.ext ?_
  simp only [TimeTree.clusters_topology]
  refine (Finset.eq_of_subset_of_card_le h ?_).symm
  rw [TimeTree.card_clusters, TimeTree.card_clusters, ← TimeTree.card_tips,
    ← TimeTree.card_tips, t.2, t'.2]

@[cites gavryushkin2016
  "time-trees with the uniform metric on their matrices; the topology is locally constant"
  "a plain metric, not the geodesic geometry of t-space, in which trees of different topologies \
  are glued along faces where heights meet"
  with PhyloLean.TimeTreeOn]
theorem isLocallyConstant_topology :
    IsLocallyConstant fun t : TimeTreeOn S => t.1.topology :=
  (IsLocallyConstant.iff_eventually_eq _).2 eventually_topology_eq

end TimeTreeOn

end PhyloLean
