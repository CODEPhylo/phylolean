import PhyloLean.Cites
import PhyloLean.Coalescent.TreeLaw

/-!
# Coalescent point processes

A coalescent point process draws a tree on `n + 1` contemporaneous tips in a fixed left-to-right
order from `n` node depths `H 0, ..., H (n - 1)`: the depth `H k` sits between the tips `k` and
`k + 1`, and two tips meet at the largest depth between them. When the depths are independent with
a common law `μ`, this is the coalescent point process with node depth law `μ` (Popovic 2004;
Aldous and Popovic 2005; Lambert and Stadler 2013). The reconstructed trees of birth-death
processes are of this form.

All the tips are sampled at height `0`.

| Object | Meaning |
|---|---|
| `gap i j` | the depths between the tips `i` and `j`: the indices `k` with `min i j ≤ k < max i j` |
| `cppGen H` | the matrix of coalescence heights: `0` on the diagonal, the largest depth between two tips off it |
| `cppLaw n μ` | the law of the matrix when the `n` depths are independent with law `μ` |
| `cppTree n μ` | the same law on time-trees |

| Theorem | Statement |
|---|---|
| `cppGen_le_max` | the matrix is an ultrametric: `cppGen H i k ≤ max (cppGen H i j) (cppGen H j k)` |
| `cppGen_castSucc_succ` | neighbouring tips `k` and `k + 1` meet at the depth `H k` |
| `isTreeGen_cppGen` | with positive and pairwise distinct depths, the matrix is the matrix of a tree on all the tips |
| `distinctClusterHeights_cppGen` | and that tree has distinct node heights |
| `exists_timeTree_cppGen` | so it is the matrix of a time-tree on all the tips with distinct node heights |
| `measurable_cppGen` | the matrix is a measurable function of the depths |
| `ae_injective_pi` | independent draws from a law without atoms are almost surely pairwise distinct |
| `ae_cppLaw`, `ae_cppTree` | for positive depths drawn without atoms, almost every draw is a time-tree on all the tips with distinct node heights |
| `map_toGen_cppTree` | the matrix of a draw from `cppTree n μ` has law `cppLaw n μ` |
-/

open MeasureTheory Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

namespace PointProcess

variable {n : ℕ}

/-! ### The matrix of a coalescent point process -/

/-- The depths between the tips `i` and `j`: the depth `k` sits between the tips `k` and `k + 1`,
so these are the `k` with `min i j ≤ k < max i j`. -/
def gap (i j : Fin (n + 1)) : Finset (Fin n) :=
  univ.filter fun k => min (i : ℕ) j ≤ k ∧ (k : ℕ) < max (i : ℕ) j

@[simp] theorem mem_gap {i j : Fin (n + 1)} {k : Fin n} :
    k ∈ gap i j ↔ min (i : ℕ) j ≤ k ∧ (k : ℕ) < max (i : ℕ) j := by
  simp [gap]

theorem gap_comm (i j : Fin (n + 1)) : gap i j = gap j i := by
  ext k; simp [min_comm, max_comm]

theorem gap_self (i : Fin (n + 1)) : gap i i = ∅ := by
  ext k; simp only [mem_gap, min_self, max_self, Finset.notMem_empty, iff_false]; omega

theorem gap_nonempty {i j : Fin (n + 1)} (hij : i ≠ j) : (gap i j).Nonempty := by
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  refine ⟨⟨min (i : ℕ) j, ?_⟩, ?_⟩
  · have := i.isLt; have := j.isLt; omega
  · simp only [mem_gap]; omega

/-- The depths between `i` and `k` lie between `i` and `j` or between `j` and `k`. -/
theorem gap_subset_union (i j k : Fin (n + 1)) : gap i k ⊆ gap i j ∪ gap j k := by
  intro x hx
  simp only [mem_gap, Finset.mem_union] at hx ⊢
  omega

/-- For three different tips, no depth lies between all three pairs. -/
theorem not_mem_gap_three {i j k : Fin (n + 1)} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {x : Fin n} (h1 : x ∈ gap i j) (h2 : x ∈ gap j k) (h3 : x ∈ gap i k) : False := by
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hjk' : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
  have hik' : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
  simp only [mem_gap] at h1 h2 h3
  omega

/-- The matrix of coalescence heights of the coalescent point process with depths `H`: two tips
meet at the largest depth between them, and every tip is sampled at height `0`. -/
@[cites johnson1967 semple2003
  "a time-tree is determined by its matrix of coalescence heights, an ultrametric"
  "ultrametrics and hierarchies",
  cites popovic2004 aldous2005 lambert2010
  "the coalescent point process: tips meet at the largest of the depths between them"]
def cppGen (H : Fin n → ℝ) : Gen (Fin (n + 1)) :=
  fun i j => (gap i j).fold max 0 H

variable {H : Fin n → ℝ}

theorem cppGen_symm (H : Fin n → ℝ) (i j : Fin (n + 1)) : cppGen H i j = cppGen H j i := by
  unfold cppGen; rw [gap_comm]

@[simp] theorem cppGen_self (H : Fin n → ℝ) (i : Fin (n + 1)) : cppGen H i i = 0 := by
  unfold cppGen; rw [gap_self, Finset.fold_empty]

theorem cppGen_nonneg (H : Fin n → ℝ) (i j : Fin (n + 1)) : 0 ≤ cppGen H i j :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem le_cppGen {i j : Fin (n + 1)} {k : Fin n} (hk : k ∈ gap i j) : H k ≤ cppGen H i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨k, hk, le_rfl⟩)

theorem cppGen_le {i j : Fin (n + 1)} {c : ℝ} (hc : 0 ≤ c) (h : ∀ k ∈ gap i j, H k ≤ c) :
    cppGen H i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, h⟩

theorem cppGen_mono {i j i' j' : Fin (n + 1)} (h : gap i j ⊆ gap i' j') :
    cppGen H i j ≤ cppGen H i' j' :=
  cppGen_le (cppGen_nonneg H i' j') fun _ hk => le_cppGen (h hk)

/-- **The matrix is an ultrametric.** -/
theorem cppGen_le_max (H : Fin n → ℝ) (i j k : Fin (n + 1)) :
    cppGen H i k ≤ max (cppGen H i j) (cppGen H j k) := by
  refine cppGen_le (le_max_of_le_left (cppGen_nonneg H i j)) fun x hx => ?_
  rcases Finset.mem_union.1 (gap_subset_union i j k hx) with h | h
  · exact le_max_of_le_left (le_cppGen h)
  · exact le_max_of_le_right (le_cppGen h)

/-- With positive depths, two different tips meet at one of the depths between them. -/
theorem exists_cppGen_eq (hpos : ∀ k, 0 < H k) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∃ k ∈ gap i j, cppGen H i j = H k := by
  obtain ⟨k₀, hk₀⟩ := gap_nonempty (n := n) hij
  rcases (Finset.le_fold_max _).1 (le_refl (cppGen H i j)) with h | ⟨k, hk, h⟩
  · exact absurd (h.trans_lt' ((hpos k₀).trans_le (le_cppGen hk₀))) (lt_irrefl _)
  · exact ⟨k, hk, le_antisymm h (le_cppGen hk)⟩

/-- **Neighbouring tips `k` and `k + 1` meet at the depth `H k`.** -/
theorem cppGen_castSucc_succ {k : Fin n} (hH : 0 ≤ H k) : cppGen H k.castSucc k.succ = H k := by
  refine le_antisymm (cppGen_le hH fun x hx => ?_) (le_cppGen ?_)
  · simp only [mem_gap, Fin.coe_castSucc, Fin.val_succ] at hx
    rw [show x = k from Fin.ext (by omega)]
  · simp only [mem_gap, Fin.coe_castSucc, Fin.val_succ]; omega

/-! ### The matrix is the matrix of a time-tree -/

/-- Three numbers each at most the larger of the other two, not all equal: one is strictly the
smallest and the other two are equal. -/
theorem three_of_ultra {x y z : ℝ} (h1 : x ≤ max y z) (h2 : y ≤ max x z) (h3 : z ≤ max x y)
    (hne : ¬ (x = y ∧ x = z)) :
    (x < y ∧ y = z) ∨ (y < x ∧ x = z) ∨ (z < x ∧ x = y) := by
  rw [le_max_iff] at h1 h2 h3
  rcases lt_trichotomy x y with hxy | hxy | hxy <;>
    rcases lt_trichotomy x z with hxz | hxz | hxz <;>
    rcases lt_trichotomy y z with hyz | hyz | hyz <;>
    first
    | (left; constructor <;> linarith)
    | (right; left; constructor <;> linarith)
    | (right; right; constructor <;> linarith)
    | (exfalso; exact hne ⟨by linarith, by linarith⟩)
    | (exfalso; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rcases h3 with h3 | h3 <;> linarith)

/-- **With positive and pairwise distinct depths, the matrix is the matrix of a tree on all the
tips.** -/
theorem isTreeGen_cppGen (hpos : ∀ k, 0 < H k) (hinj : Function.Injective H) :
    IsTreeGen Finset.univ (cppGen H) := by
  refine ⟨fun i _ j _ => cppGen_symm H i j, fun i _ j _ hij => ?_, fun i _ j _ k _ hij hjk hik => ?_⟩
  · obtain ⟨k, hk, -⟩ := exists_cppGen_eq hpos hij
    rw [cppGen_self]
    exact (hpos k).trans_le (le_cppGen hk)
  · refine three_of_ultra ?_ ?_ ?_ ?_
    · have h := cppGen_le_max H i k j
      rwa [cppGen_symm H k j] at h
    · exact cppGen_le_max H i j k
    · have h := cppGen_le_max H j i k
      rwa [cppGen_symm H j i] at h
    · rintro ⟨e1, e2⟩
      obtain ⟨a, ha, ea⟩ := exists_cppGen_eq hpos hij
      obtain ⟨b, hb, eb⟩ := exists_cppGen_eq hpos hjk
      obtain ⟨c, hc, ec⟩ := exists_cppGen_eq hpos hik
      have hab : a = b := hinj (by rw [← ea, ← eb]; exact e2)
      have hac : a = c := hinj (by rw [← ea, ← ec]; exact e1)
      exact not_mem_gap_three hij hjk hik ha (hab ▸ hb) (hac ▸ hc)

/-- A cluster that contains two tips contains the two tips on either side of every depth between
them. -/
theorem castSucc_succ_mem_of_cluster {B : Finset (Fin (n + 1))}
    (hB : IsCluster Finset.univ (cppGen H) B) {a b : Fin (n + 1)} (ha : a ∈ B) (hb : b ∈ B)
    {k : Fin n} (hk : k ∈ gap a b) :
    k.castSucc ∈ B ∧ k.succ ∈ B := by
  have key : ∀ c : Fin (n + 1), min (a : ℕ) b ≤ c → (c : ℕ) ≤ max (a : ℕ) b → c ∈ B := by
    intro c h1 h2
    by_contra hc
    have hlt := hB a ha b hb a ha c (Finset.mem_sdiff.2 ⟨Finset.mem_univ c, hc⟩)
    have hle : cppGen H a c ≤ cppGen H a b := cppGen_mono fun x hx => by
      simp only [mem_gap] at hx ⊢; omega
    linarith
  simp only [mem_gap] at hk
  exact ⟨key _ (by simp only [Fin.coe_castSucc]; omega) (by simp only [Fin.coe_castSucc]; omega),
    key _ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)⟩

/-- The height of a cluster with at least two tips is one of the depths between two of its tips,
and no entry within the cluster is larger. -/
theorem exists_clusterHeight_eq (hpos : ∀ k, 0 < H k) {B : Finset (Fin (n + 1))}
    (hB : 2 ≤ B.card) :
    ∃ a ∈ B, ∃ b ∈ B, ∃ k ∈ gap a b, clusterHeight (cppGen H) B = H k ∧ cppGen H a b = H k ∧
      ∀ x ∈ B, ∀ y ∈ B, cppGen H x y ≤ H k := by
  have hne : B.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hB
    exact ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩⟩
  obtain ⟨⟨a, b⟩, hp, hmax⟩ := Finset.exists_mem_eq_sup' hne fun p => cppGen H p.1 p.2
  obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 hp
  obtain ⟨k, hk, ek⟩ := exists_cppGen_eq hpos hab
  have hcH : clusterHeight (cppGen H) B = H k := by
    rw [clusterHeight, dif_pos hne, hmax]; exact ek
  refine ⟨a, ha, b, hb, k, hk, hcH, ek, fun x hx y hy => ?_⟩
  by_cases hxy : x = y
  · rw [hxy, cppGen_self]; exact (hpos k).le
  · rw [← hcH, clusterHeight, dif_pos hne]
    have hmem : (x, y) ∈ B.offDiag := Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩
    exact Finset.le_sup' (fun p : Fin (n + 1) × Fin (n + 1) => cppGen H p.1 p.2) hmem

/-- **With positive and pairwise distinct depths, no two clusters with at least two tips have the
same height.** -/
theorem distinctClusterHeights_cppGen (hpos : ∀ k, 0 < H k) (hinj : Function.Injective H) :
    DistinctClusterHeights (cppGen H) := by
  -- a cluster contains every tip of another cluster of the same height
  have sub : ∀ B B' : Finset (Fin (n + 1)), B ∈ interiorClustersOfGen (cppGen H) →
      B' ∈ interiorClustersOfGen (cppGen H) →
      clusterHeight (cppGen H) B = clusterHeight (cppGen H) B' → B ⊆ B' := by
    intro B B' hB hB' e x hx
    obtain ⟨hBc, hB2⟩ := Finset.mem_filter.1 hB
    obtain ⟨hBc', hB2'⟩ := Finset.mem_filter.1 hB'
    have hcl' := (mem_clustersOfGen.1 hBc').2
    have hcl := (mem_clustersOfGen.1 hBc).2
    obtain ⟨a, ha, b, hb, k, hk, hk1, hk2, hle⟩ := exists_clusterHeight_eq hpos hB2
    obtain ⟨a', ha', b', hb', k', hk', hk1', hk2', -⟩ := exists_clusterHeight_eq hpos hB2'
    have hkk : k = k' := hinj (by rw [← hk1, ← hk1', e])
    subst hkk
    obtain ⟨hu, hv⟩ := castSucc_succ_mem_of_cluster hcl ha hb hk
    obtain ⟨hu', hv'⟩ := castSucc_succ_mem_of_cluster hcl' ha' hb' hk'
    by_contra hx'
    have hlt := hcl' _ hu' _ hv' _ hu' x (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx'⟩)
    rw [cppGen_castSucc_succ (hpos k).le] at hlt
    linarith [hle _ hu x hx]
  intro B hB B' hB' e
  exact Finset.Subset.antisymm (sub B B' hB hB' e) (sub B' B hB' hB e.symm)

/-- **With positive and pairwise distinct depths, the matrix is the matrix of a time-tree on all
the tips with distinct node heights.** -/
theorem exists_timeTree_cppGen (hpos : ∀ k, 0 < H k) (hinj : Function.Injective H) :
    ∃ t : TimeTree (Fin (n + 1)), t.tips = Finset.univ ∧ t.toGen = cppGen H ∧ t.DistinctHeights :=
  exists_timeTree_distinct_iff.2
    ⟨⟨Finset.univ_nonempty, isTreeGen_cppGen hpos hinj⟩, distinctClusterHeights_cppGen hpos hinj⟩

/-! ### Measurability -/

theorem measurable_fold_max {α : Type*} [MeasurableSpace α] {K : Type*} (s : Finset K)
    {f : K → α → ℝ} (hf : ∀ k, Measurable (f k)) (b : ℝ) :
    Measurable fun x => s.fold max b fun k => f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.fold_empty]; exact measurable_const
  | insert k s hk ih =>
    simp only [Finset.fold_insert hk]
    exact (hf k).max ih

/-- **The matrix is a measurable function of the depths.** -/
theorem measurable_cppGen : Measurable (cppGen : (Fin n → ℝ) → Gen (Fin (n + 1))) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  exact measurable_fold_max (gap i j) (fun k => measurable_pi_apply k) 0

/-! ### The law -/
/-- Under a product of copies of a measure without atoms, the coordinates are pairwise distinct
almost everywhere. -/
theorem ae_injective_pi {K : Type*} [Fintype K] [DecidableEq K] (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ] :
    ∀ᵐ H ∂Measure.pi fun _ : K => μ, Function.Injective H := by
  have hpair : ∀ p q : K, p ≠ q → ∀ᵐ H ∂Measure.pi fun _ : K => μ, H p ≠ H q := by
    intro p q hpq
    have hS : MeasurableSet {H : K → ℝ | H p = H q} :=
      measurableSet_eq_fun (measurable_pi_apply p) (measurable_pi_apply q)
    have he := (measurePreserving_piEquivPiSubtypeProd (fun _ : K => μ) (fun i => i ≠ p)).symm
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [← he.measure_preimage hS.nullMeasurableSet, Measure.measure_prod_null (he.measurable hS)]
    refine Filter.Eventually.of_forall fun x => ?_
    have hp : ¬ (p ≠ p) := fun h => h rfl
    have hsub : (Prod.mk x ⁻¹' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : K => ℝ)
          (fun i => i ≠ p)).symm ⁻¹' {H : K → ℝ | H p = H q}))
        ⊆ {y : {i // ¬ i ≠ p} → ℝ | y ⟨p, hp⟩ = x ⟨q, hpq.symm⟩} := by
      intro y hy
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq,
        MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right hp,
        dite_eq_left hpq.symm] using hy
    exact measure_mono_null hsub (Measure.pi_hyperplane _ _ _)
  have h : ∀ᵐ H ∂Measure.pi fun _ : K => μ, ∀ p q : K, p ≠ q → H p ≠ H q := by
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    by_cases hpq : p = q
    · exact Filter.Eventually.of_forall fun _ h => absurd hpq h
    · filter_upwards [hpair p q hpq] with H hH _ using hH
  filter_upwards [h] with H hH p q e
  by_contra hpq
  exact hH p q hpq e

variable (n) in
/-- The coalescent point process on `n + 1` tips with node depths independent with law `μ`, as a
law on matrices of coalescence heights. -/
noncomputable def cppLaw (μ : Measure ℝ) : Measure (Gen (Fin (n + 1))) :=
  (Measure.pi fun _ : Fin n => μ).map cppGen

variable (n) in
/-- The coalescent point process on `n + 1` tips with node depths independent with law `μ`, as a
law on time-trees. -/
noncomputable def cppTree (μ : Measure ℝ) : Measure (TimeTree (Fin (n + 1))) :=
  (cppLaw n μ).map treeOfGen

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

instance : IsProbabilityMeasure (cppLaw n μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_cppGen.aemeasurable).2 inferInstance

instance : IsProbabilityMeasure (cppTree n μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_treeOfGen.aemeasurable).2 inferInstance

variable [NullSingletonClass μ]

/-- **For positive depths drawn without atoms, almost every matrix is the matrix of a time-tree on
all the tips with distinct node heights.** -/
theorem ae_cppLaw (hpos : ∀ᵐ x ∂μ, 0 < x) :
    ∀ᵐ G ∂cppLaw n μ, ∃ t : TimeTree (Fin (n + 1)), t.tips = Finset.univ ∧ t.toGen = G ∧
      t.DistinctHeights := by
  unfold cppLaw
  rw [ae_map_iff measurable_cppGen.aemeasurable measurableSet_setOf_isTimeTree_distinct]
  have hall : ∀ᵐ H ∂Measure.pi fun _ : Fin n => μ, ∀ k, 0 < H k := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_eval (fun _ : Fin n => μ) k).quasiMeasurePreserving.ae hpos
  filter_upwards [hall, ae_injective_pi μ] with H hH hinj
  exact exists_timeTree_cppGen hH hinj

/-- Under `cppLaw`, the matrix of the time-tree of the matrix is the matrix. -/
theorem ae_toGen_treeOfGen_cppLaw (hpos : ∀ᵐ x ∂μ, 0 < x) :
    ∀ᵐ G ∂cppLaw n μ, (treeOfGen G).toGen = G := by
  filter_upwards [ae_cppLaw μ hpos] with G hG
  obtain ⟨t, ht, hG, -⟩ := hG
  exact toGen_treeOfGen ⟨t, ht, hG⟩

/-- **The matrix of a draw from `cppTree n μ` has law `cppLaw n μ`.** -/
theorem map_toGen_cppTree (hpos : ∀ᵐ x ∂μ, 0 < x) :
    (cppTree n μ).map TimeTree.toGen = cppLaw n μ := by
  unfold cppTree
  rw [Measure.map_map TimeTree.measurable_toGen measurable_treeOfGen]
  have h : (TimeTree.toGen ∘ treeOfGen : Gen (Fin (n + 1)) → Gen (Fin (n + 1))) =ᵐ[cppLaw n μ]
      id := ae_toGen_treeOfGen_cppLaw μ hpos
  rw [Measure.map_congr h, Measure.map_id]

/-- **For positive depths drawn without atoms, almost every draw from `cppTree n μ` is a time-tree
on all the tips with distinct node heights.** -/
theorem ae_cppTree (hpos : ∀ᵐ x ∂μ, 0 < x) :
    ∀ᵐ t ∂cppTree n μ, t.tips = Finset.univ ∧ t.DistinctHeights := by
  unfold cppTree
  rw [ae_map_iff measurable_treeOfGen.aemeasurable TimeTree.measurableSet_distinctHeights]
  filter_upwards [ae_cppLaw μ hpos] with G hG
  obtain ⟨t, ht, rfl, hd⟩ := hG
  rw [treeOfGen_toGen t ht]
  exact ⟨ht, hd⟩

end PointProcess

end PhyloLean
