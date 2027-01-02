import PhyloLean.PointProcess.Relabel
import PhyloLean.BirthDeath.RootAge

/-!
# Diversified sampling of the tips of a tree

Diversified sampling of `n` of the `m` tips of a tree, all at the present (Höhna et al. 2011): the
`n - 1` oldest branchings cut the tree into `n` clades, and one tip is drawn from each, uniformly.
Here this is a map from trees on the species `κ` to laws on trees on the taxa `ι`: a taxon gets a
species of each clade, uniformly among all the ways to do so (`divChoices`), so the taxa are also
assigned to the clades uniformly; the tree is the tree of the chosen species (`restrictTaxa`).

**What it does to a uniform ranked tree.** For node heights `x` in order of rank on a uniformly
random ranked tree on `κ`, diversified sampling gives the `n - 1` largest of them on a uniformly
random ranked tree on `ι` (`sum_diversify`). The ranked tree is that of a coalescent point process
with its tips labelled at random: an order `σ` of the depths and an order `ε` of the tips. Two tips
are in different clades when one of the `n - 1` largest depths is between them, and then meet at the
largest of these, whichever tips of the two clades they are (`cppGen_keptPos`). So the chosen tree
is the tree of the point process of the kept depths, and the order of the kept depths is uniform when
`σ` is (`sum_keptPerm`).

| Object | Meaning |
|---|---|
| `divHeight n t` | the height of the `(n - 1)`-th oldest branching |
| `divChoices ι t` | the ways to give each taxon a species, no two in the same clade |
| `restrictTaxa t e` | the tree of the species `e i`, labelled `i` |
| `diversify ι t` | **the law of the tree on `ι` under diversified sampling of `t`** |
| `keptHeights ι x` | the `n - 1` largest of the heights `x` |
| `keptPos`, `keptPerm`, `block` | where the kept depths are, their order, and the clade of a tip |

| Theorem | Statement |
|---|---|
| `le_cppGen_iff_block_ne`, `cppGen_keptPos` | tips of different clades meet at a kept depth |
| `sum_keptPerm` | **the order of the kept depths is uniform** |
| `sum_comp_injective` | choosing a tip of each clade uniformly assigns the taxa uniformly |
| `sum_diversify` | **diversified sampling of a uniform ranked tree with given heights** |
| `measurable_lintegral_diversify`, `measurable_diversify` | it is a measurable function of the tree |
-/

open MeasureTheory Finset
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### The kept depths of a coalescent point process -/

namespace PointProcess

section Kept

variable {N K q : ℕ}

/-- The positions of the depths of rank `q` or more. -/
def keptSet (q : ℕ) (σ : Equiv.Perm (Fin N)) : Finset (Fin N) := univ.filter fun k => q ≤ (σ k : ℕ)

theorem mem_keptSet {σ : Equiv.Perm (Fin N)} {k : Fin N} : k ∈ keptSet q σ ↔ q ≤ (σ k : ℕ) := by
  simp [keptSet]

theorem card_keptSet (h : N = q + K) (σ : Equiv.Perm (Fin N)) : (keptSet q σ).card = K := by
  have e : keptSet q σ = (univ.filter fun y : Fin N => q ≤ (y : ℕ)).map σ.symm.toEmbedding := by
    ext k
    simp only [mem_keptSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    exact ⟨fun hk => ⟨σ k, hk, σ.symm_apply_apply k⟩, fun ⟨y, hy, hk⟩ => by
      rw [← hk, Equiv.apply_symm_apply]; exact hy⟩
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
    (fun y : Fin N => (y : ℕ) < q)
  rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at h1
  rw [e, Finset.card_map]
  simp only [not_lt] at h1
  omega

/-- The positions of the `K` deepest depths, from left to right. -/
def keptPos (h : N = q + K) (σ : Equiv.Perm (Fin N)) : Fin K ↪o Fin N :=
  (keptSet q σ).orderEmbOfFin (card_keptSet h σ)

theorem le_keptPos (h : N = q + K) (σ : Equiv.Perm (Fin N)) (j : Fin K) :
    q ≤ (σ (keptPos h σ j) : ℕ) :=
  mem_keptSet.1 (Finset.orderEmbOfFin_mem _ _ j)

theorem exists_keptPos (h : N = q + K) {σ : Equiv.Perm (Fin N)} {k : Fin N} (hk : q ≤ (σ k : ℕ)) :
    ∃ j, keptPos h σ j = k := by
  have h1 : k ∈ Set.range (keptPos h σ) := by
    rw [keptPos, Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (mem_keptSet.2 hk)
  exact h1

/-- The order of the kept depths: their ranks, less `q`. -/
noncomputable def keptPerm (h : N = q + K) (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin K) :=
  Equiv.ofBijective (fun j => ⟨(σ (keptPos h σ j) : ℕ) - q, by
      have := (σ (keptPos h σ j)).isLt; have := le_keptPos h σ j; omega⟩)
    (Finite.injective_iff_bijective.1 fun i j hij => by
      have h1 := Fin.mk.inj_iff.1 hij
      have h2 := le_keptPos h σ i
      have h3 := le_keptPos h σ j
      exact (keptPos h σ).injective (σ.injective (Fin.ext (by omega))))

theorem keptPerm_val (h : N = q + K) (σ : Equiv.Perm (Fin N)) (j : Fin K) :
    (keptPerm h σ j : ℕ) = (σ (keptPos h σ j) : ℕ) - q := rfl

/-- The number of kept depths to the left of the tip `a`: the clade of `a`, from left to right. -/
def block (h : N = q + K) (σ : Equiv.Perm (Fin N)) (a : Fin (N + 1)) : Fin (K + 1) :=
  ⟨(univ.filter fun j : Fin K => (keptPos h σ j : ℕ) < a).card, by
    have := Finset.card_filter_le (univ : Finset (Fin K)) fun j => (keptPos h σ j : ℕ) < a
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega⟩

theorem lt_block_iff (h : N = q + K) (σ : Equiv.Perm (Fin N)) (a : Fin (N + 1)) (j : Fin K) :
    (j : ℕ) < block h σ a ↔ (keptPos h σ j : ℕ) < a := by
  set s := univ.filter fun j : Fin K => (keptPos h σ j : ℕ) < a with hs
  have hmem : ∀ i, i ∈ s ↔ (keptPos h σ i : ℕ) < a := fun i => by simp [hs]
  have hmono : ∀ i i' : Fin K, i ≤ i' → (keptPos h σ i : ℕ) ≤ keptPos h σ i' := fun i i' hi =>
    Fin.le_def.1 ((keptPos h σ).monotone hi)
  show (j : ℕ) < s.card ↔ _
  rw [← hmem]
  constructor
  · intro hj
    by_contra hn
    have hsub : s ⊆ Finset.Iio j := fun i hi => by
      rw [Finset.mem_Iio]
      by_contra hc
      have h1 := hmono j i (not_lt.1 hc)
      have h2 := (hmem i).1 hi
      exact hn ((hmem j).2 (by omega))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro hj
    have hsub : Finset.Iic j ⊆ s := fun i hi => by
      have h1 := hmono i j (Finset.mem_Iic.1 hi)
      have h2 := (hmem j).1 hj
      exact (hmem i).2 (by omega)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

/-- A kept depth is between two tips exactly when its position among the kept ones is between
their clades. -/
theorem mem_gap_block (h : N = q + K) (σ : Equiv.Perm (Fin N)) (a b : Fin (N + 1)) (j : Fin K) :
    j ∈ gap (block h σ a) (block h σ b) ↔ keptPos h σ j ∈ gap a b := by
  have h1 := lt_block_iff h σ a j
  have h2 := lt_block_iff h σ b j
  simp only [mem_gap]
  omega

theorem block_surjective (h : N = q + K) (σ : Equiv.Perm (Fin N)) :
    Function.Surjective (block h σ) := by
  intro c
  rcases Nat.eq_zero_or_pos (c : ℕ) with hc | hc
  · refine ⟨0, Fin.ext ?_⟩
    rw [hc]
    by_contra hne
    have hpos : 0 < (block h σ 0 : ℕ) := Nat.pos_of_ne_zero hne
    have hK : 0 < K := by have := (block h σ 0).isLt; omega
    have := (lt_block_iff h σ 0 ⟨0, hK⟩).1 hpos
    simp at this
  · have hcK := c.isLt
    set j : Fin K := ⟨(c : ℕ) - 1, by omega⟩
    have hjN := (keptPos h σ j).isLt
    refine ⟨⟨(keptPos h σ j : ℕ) + 1, by omega⟩, Fin.ext ?_⟩
    set a : Fin (N + 1) := ⟨(keptPos h σ j : ℕ) + 1, by omega⟩
    have h1 : (j : ℕ) < block h σ a := (lt_block_iff h σ a j).2 (Nat.lt_succ_self _)
    have hj : (j : ℕ) = (c : ℕ) - 1 := rfl
    have h2 : ¬ (c : ℕ) < block h σ a := by
      intro hlt
      have hcK' : (c : ℕ) < K := by have := (block h σ a).isLt; omega
      have h3 := (lt_block_iff h σ a ⟨c, hcK'⟩).1 hlt
      have h4 : (keptPos h σ j : ℕ) < keptPos h σ ⟨c, hcK'⟩ :=
        Fin.lt_def.1 ((keptPos h σ).strictMono (Fin.lt_def.2 (by show (c : ℕ) - 1 < c; omega)))
      have h5 : (a : ℕ) = (keptPos h σ j : ℕ) + 1 := rfl
      omega
    omega

variable {H : Fin N → ℝ} {σ : Equiv.Perm (Fin N)} {τ : ℝ}

/-- **Two tips are in different clades exactly when they meet at the height of the cut or above.**
-/
theorem le_cppGen_iff_block_ne (h : N = q + K) (hτ0 : 0 < τ) (hpos : ∀ k, 0 < H k)
    (hτ : ∀ k, τ ≤ H k ↔ q ≤ (σ k : ℕ)) (a b : Fin (N + 1)) :
    τ ≤ cppGen H a b ↔ block h σ a ≠ block h σ b := by
  constructor
  · intro hle
    have hab : a ≠ b := by rintro rfl; rw [cppGen_self] at hle; linarith
    obtain ⟨k, hk, e⟩ := exists_cppGen_eq hpos hab
    obtain ⟨j, rfl⟩ := exists_keptPos h ((hτ k).1 (e ▸ hle))
    intro hne
    have := (mem_gap_block h σ a b j).2 hk
    rw [hne, gap_self] at this
    exact absurd this (Finset.notMem_empty _)
  · intro hne
    obtain ⟨j, hj⟩ := gap_nonempty hne
    exact ((hτ _).2 (le_keptPos h σ j)).trans (le_cppGen ((mem_gap_block h σ a b j).1 hj))

/-- **Two tips of different clades meet at the largest kept depth between their clades**, whichever
tips of the two clades they are. -/
theorem cppGen_keptPos (h : N = q + K) (hτ0 : 0 < τ) (hpos : ∀ k, 0 < H k)
    (hτ : ∀ k, τ ≤ H k ↔ q ≤ (σ k : ℕ)) {a b : Fin (N + 1)} (hab : block h σ a ≠ block h σ b) :
    cppGen H a b = cppGen (fun j => H (keptPos h σ j)) (block h σ a) (block h σ b) := by
  refine le_antisymm ?_ (cppGen_le (cppGen_nonneg _ _ _) fun j hj =>
    le_cppGen ((mem_gap_block h σ a b j).1 hj))
  have hle := (le_cppGen_iff_block_ne h hτ0 hpos hτ a b).2 hab
  obtain ⟨k, hk, e⟩ := exists_cppGen_eq hpos (fun hc : a = b => hab (hc ▸ rfl))
  obtain ⟨j, rfl⟩ := exists_keptPos h ((hτ k).1 (e ▸ hle))
  rw [e]
  exact le_cppGen (H := fun j => H (keptPos h σ j)) ((mem_gap_block h σ a b j).2 hk)

/-! ### The order of the kept depths is uniform -/

/-- The permutation `ρ` of the `K` largest ranks, the ranks below `q` fixed. -/
def liftRanks (h : N = q + K) (ρ : Equiv.Perm (Fin K)) : Equiv.Perm (Fin N) where
  toFun y := if hy : q ≤ (y : ℕ) then ⟨q + ρ ⟨(y : ℕ) - q, by omega⟩, by omega⟩ else y
  invFun y := if hy : q ≤ (y : ℕ) then ⟨q + ρ.symm ⟨(y : ℕ) - q, by omega⟩, by omega⟩ else y
  left_inv y := by
    by_cases hy : q ≤ (y : ℕ)
    · apply Fin.ext; simp [hy]
    · simp [hy]
  right_inv y := by
    by_cases hy : q ≤ (y : ℕ)
    · apply Fin.ext; simp [hy]
    · simp [hy]

theorem liftRanks_of_le (h : N = q + K) (ρ : Equiv.Perm (Fin K)) {y : Fin N} (hy : q ≤ (y : ℕ)) :
    (liftRanks h ρ y : ℕ) = q + ρ ⟨(y : ℕ) - q, by omega⟩ := by
  simp [liftRanks, hy]

theorem le_liftRanks_iff (h : N = q + K) (ρ : Equiv.Perm (Fin K)) (y : Fin N) :
    q ≤ (liftRanks h ρ y : ℕ) ↔ q ≤ (y : ℕ) := by
  by_cases hy : q ≤ (y : ℕ)
  · rw [liftRanks_of_le h ρ hy]; omega
  · simp [liftRanks, hy]

theorem keptPerm_liftRanks (h : N = q + K) (ρ : Equiv.Perm (Fin K)) (σ : Equiv.Perm (Fin N)) :
    keptPerm h (σ.trans (liftRanks h ρ)) = (keptPerm h σ).trans ρ := by
  have hs : keptSet q (σ.trans (liftRanks h ρ)) = keptSet q σ := by
    ext k; rw [mem_keptSet, mem_keptSet, Equiv.trans_apply, le_liftRanks_iff]
  have hp : ∀ j, keptPos h (σ.trans (liftRanks h ρ)) j = keptPos h σ j := fun j => by
    unfold keptPos; congr 1; simp only [hs]
  ext j
  rw [keptPerm_val, hp, Equiv.trans_apply, liftRanks_of_le h ρ (le_keptPos h σ j),
    Equiv.trans_apply, Nat.add_sub_cancel_left]
  rfl

/-- **The order of the kept depths is uniform when the order of the depths is.** -/
theorem sum_keptPerm (h : N = q + K) (G : Equiv.Perm (Fin K) → ℝ≥0∞) :
    (K ! : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin N), G (keptPerm h σ)
      = (N ! : ℝ≥0∞) * ∑ ρ : Equiv.Perm (Fin K), G ρ := by
  have h1 : ∀ ρ : Equiv.Perm (Fin K), ∑ σ : Equiv.Perm (Fin N), G (keptPerm h σ)
      = ∑ σ : Equiv.Perm (Fin N), G ((keptPerm h σ).trans ρ) := fun ρ => by
    rw [← Equiv.sum_comp (Equiv.mulLeft (liftRanks h ρ)) fun σ => G (keptPerm h σ)]
    exact Finset.sum_congr rfl fun σ _ => congrArg G (keptPerm_liftRanks h ρ σ)
  have h2 : ∀ π : Equiv.Perm (Fin K), ∑ ρ : Equiv.Perm (Fin K), G (π.trans ρ) = ∑ ρ, G ρ :=
    fun π => Equiv.sum_comp (Equiv.mulRight π) G
  calc (K ! : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin N), G (keptPerm h σ)
      = ∑ _ρ : Equiv.Perm (Fin K), ∑ σ : Equiv.Perm (Fin N), G (keptPerm h σ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ ρ : Equiv.Perm (Fin K), ∑ σ : Equiv.Perm (Fin N), G ((keptPerm h σ).trans ρ) :=
        Finset.sum_congr rfl fun ρ _ => h1 ρ
    _ = ∑ σ : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin K), G ρ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun σ _ => h2 _
    _ = (N ! : ℝ≥0∞) * ∑ ρ : Equiv.Perm (Fin K), G ρ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end Kept

end PointProcess

/-! ### Choosing one element of each class -/

section Choice

variable {ι κ Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Y]
  [DecidableEq Y]

open Classical in
/-- **One element of each class, uniformly**: for classes `B : κ → Y`, none empty, as many as the
taxa `ι`, and the functions `e : ι → κ` that take one element of each class, the average of a
function of the classes `B ∘ e` is its average over the bijections from `ι` to the classes. -/
theorem sum_comp_injective {B : κ → Y} (hB : Function.Surjective B)
    (hc : Fintype.card ι = Fintype.card Y) (G : (ι → Y) → ℝ≥0∞) :
    (((univ.filter fun e : ι → κ => Function.Injective (B ∘ e)).card : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ e ∈ univ.filter (fun e : ι → κ => Function.Injective (B ∘ e)), G (B ∘ e)
      = ((Fintype.card (ι ≃ Y) : ℕ) : ℝ≥0∞)⁻¹ * ∑ π : ι ≃ Y, G π := by
  set D := univ.filter fun e : ι → κ => Function.Injective (B ∘ e) with hD
  set P := univ.filter fun p : ι → Y => Function.Bijective p with hP
  set c := ∏ y : Y, (univ.filter fun a : κ => B a = y).card with hcdef
  have hbij : ∀ p : ι → Y, Function.Injective p ↔ Function.Bijective p := fun p =>
    ⟨fun h => (Fintype.bijective_iff_injective_and_card p).2 ⟨h, hc⟩, fun h => h.1⟩
  have hmaps : ∀ e ∈ D, B ∘ e ∈ P := fun e he => by
    simp only [hD, hP, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact (hbij _).1 he
  have hfib : ∀ p ∈ P, (D.filter fun e => B ∘ e = p).card = c := by
    intro p hp
    have hp' : Function.Bijective p := (Finset.mem_filter.1 hp).2
    have e1 : (D.filter fun e => B ∘ e = p)
        = Fintype.piFinset fun i => univ.filter fun a : κ => B a = p i := by
      ext e
      simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, h⟩ i; exact congrFun h i
      · intro h
        have h' : B ∘ e = p := funext h
        exact ⟨h' ▸ hp'.1, h'⟩
    rw [e1, Fintype.card_piFinset, hcdef]
    exact Equiv.prod_comp (Equiv.ofBijective p hp')
      fun y => (univ.filter fun a : κ => B a = y).card
  have hsum : ∀ G : (ι → Y) → ℝ≥0∞, ∑ e ∈ D, G (B ∘ e) = c * ∑ π : ι ≃ Y, G π := by
    intro G
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have h1 : ∀ p ∈ P, ∑ e ∈ D.filter (fun e => B ∘ e = p), G (B ∘ e) = c * G p := by
      intro p hp
      rw [Finset.sum_congr rfl (g := fun _ => G p) fun e he => by rw [(Finset.mem_filter.1 he).2],
        Finset.sum_const, hfib p hp, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij' (fun p hp => Equiv.ofBijective p (Finset.mem_filter.1 hp).2)
      (fun π _ => (π : ι → Y)) (fun _ _ => Finset.mem_univ _)
      (fun π _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, π.bijective⟩) (fun _ _ => rfl)
      (fun π _ => Equiv.ext fun _ => rfl) (fun _ _ => rfl)
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by
    rw [Nat.cast_ne_zero, hcdef, Finset.prod_ne_zero_iff]
    intro y _
    obtain ⟨a, ha⟩ := hB y
    exact (Finset.card_pos.2 ⟨a, by simp [ha]⟩).ne'
  have hcard : ((D.card : ℕ) : ℝ≥0∞) = c * Fintype.card (ι ≃ Y) := by
    have := hsum fun _ => 1
    simpa using this
  rw [hcard, hsum, ENNReal.mul_inv (Or.inl hc0) (Or.inl (by simp))]
  rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel hc0 (by simp), one_mul]

end Choice

/-! ### Diversified sampling -/

section Diversify

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The height of the `(n - 1)`-th oldest branching of a tree, for `2 ≤ n`; `0` for `n = 1`. -/
noncomputable def divHeight (n : ℕ) (t : TimeTree κ) : ℝ :=
  OrientedRankedTree.extHeights (rankHeights t.toGen (Fintype.card κ - 1)) (Fintype.card κ - n)

open Classical in
/-- **The choices of diversified sampling**: a species for each taxon, any two of them meeting at
the `(n - 1)`-th oldest branching or above, `n` the number of taxa; so one species of each of the
`n` clades that the `n - 1` oldest branchings cut. -/
noncomputable def divChoices (t : TimeTree κ) : Finset (ι → κ) :=
  univ.filter fun e => ∀ i j, i ≠ j → divHeight (Fintype.card ι) t ≤ t.toGen (e i) (e j)

variable {ι} [Nonempty ι]

/-- The tree of the species `e i`, the tip of `e i` labelled `i`. -/
noncomputable def restrictTaxa (t : TimeTree κ) (e : ι → κ) : TimeTree ι :=
  treeOfGen fun i j => t.toGen (e i) (e j)

variable (ι) in
/-- **Diversified sampling of the tree `t`** on the species `κ`: the law of the tree on the taxa `ι`
when each taxon is given a species, uniformly among the choices with one species in each of the
clades that the `n - 1` oldest branchings cut. -/
@[cites hohna2011 "diversified taxon sampling: one species of each clade of the oldest branchings"]
noncomputable def diversify (t : TimeTree κ) : Measure (TimeTree ι) :=
  (((divChoices ι t).card : ℕ) : ℝ≥0∞)⁻¹ • ∑ e ∈ divChoices ι t, Measure.dirac (restrictTaxa t e)

theorem lintegral_diversify (t : TimeTree κ) {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂diversify ι t
      = (((divChoices ι t).card : ℕ) : ℝ≥0∞)⁻¹ * ∑ e ∈ divChoices ι t, F (restrictTaxa t e) := by
  rw [diversify, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  simp_rw [lintegral_dirac' _ hF]

theorem measurable_restrictTaxa (e : ι → κ) : Measurable fun t : TimeTree κ => restrictTaxa t e :=
  measurable_treeOfGen.comp (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
    TimeTree.measurable_toGen_apply (e i) (e j))

omit [Nonempty ι] in
theorem measurable_divHeight (n : ℕ) : Measurable (divHeight (κ := κ) n) := by
  unfold divHeight OrientedRankedTree.extHeights
  split_ifs
  · exact (measurable_pi_apply _).comp ((measurable_rankHeights _).comp TimeTree.measurable_toGen)
  · exact measurable_const

omit [Nonempty ι] in
theorem measurableSet_mem_divChoices (e : ι → κ) :
    MeasurableSet {t : TimeTree κ | e ∈ divChoices ι t} := by
  have h : {t : TimeTree κ | e ∈ divChoices ι t}
      = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {t | divHeight (Fintype.card ι) t ≤ t.toGen (e i) (e j)} := by
    ext t; simp [divChoices]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_divHeight _) (TimeTree.measurable_toGen_apply _ _)

theorem measurable_lintegral_diversify {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun t : TimeTree κ => ∫⁻ u, F u ∂diversify ι t := by
  classical
  simp_rw [lintegral_diversify _ hF]
  have hcard : Measurable fun t : TimeTree κ => (((divChoices ι t).card : ℕ) : ℝ≥0∞) := by
    have h : ∀ t : TimeTree κ, (((divChoices ι t).card : ℕ) : ℝ≥0∞)
        = ∑ e : ι → κ, if e ∈ divChoices ι t then 1 else 0 := fun t => by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [h]
    exact Finset.measurable_sum _ fun e _ =>
      Measurable.ite (measurableSet_mem_divChoices e) measurable_const measurable_const
  refine hcard.inv.mul ?_
  have h : ∀ t : TimeTree κ, ∑ e ∈ divChoices ι t, F (restrictTaxa t e)
      = ∑ e : ι → κ, if e ∈ divChoices ι t then F (restrictTaxa t e) else 0 := fun t => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h]
  exact Finset.measurable_sum _ fun e _ => Measurable.ite (measurableSet_mem_divChoices e)
    (hF.comp (measurable_restrictTaxa e)) measurable_const

theorem measurable_diversify : Measurable (diversify (κ := κ) ι) :=
  Measure.measurable_of_measurable_coe _ fun s hs => by
    have h := measurable_lintegral_diversify (κ := κ) (ι := ι)
      (F := s.indicator 1) (measurable_one.indicator hs)
    simpa [lintegral_indicator_one hs] using h

end Diversify

/-! ### Diversified sampling of a uniform ranked tree -/

section Uniform

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
  [Nonempty ι]

variable (ι) in
/-- The `n - 1` largest of `m - 1` heights in order of rank. -/
noncomputable def keptHeights (x : Fin (Fintype.card κ - 1) → ℝ) : Fin (Fintype.card ι - 1) → ℝ :=
  fun j => OrientedRankedTree.extHeights x (Fintype.card κ - Fintype.card ι + j)

omit [Nonempty κ] [Nonempty ι] in
theorem measurable_keptHeights : Measurable (keptHeights (κ := κ) ι) := by
  refine measurable_pi_iff.2 fun j => ?_
  unfold keptHeights OrientedRankedTree.extHeights
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

open PointProcess OrientedRankedTree

/-- A tree with heights `x` on the ranked tree of the orders `ε` of the tips and `σ` of the depths
is the relabelled tree of the point process with the depths `x ∘ σ`. -/
theorem toGen_treeOfHeights_rankedOfPair {n : ℕ} (hn : Fintype.card ι - 1 = n)
    (ε : Fin (n + 1) ≃ ι) (σ : Equiv.Perm (Fin n)) {x : Fin (Fintype.card ι - 1) → ℝ}
    (hx : x ∈ posIncr (Fintype.card ι - 1)) :
    genOf (fun _ => 0) (rankedOfPair (ε, σ)) x
        = PointProcess.relabel ε (cppGen fun k => x (Fin.cast hn.symm (σ k))) ∧
      (treeOfHeights (fun _ => 0) (rankedOfPair (ε, σ)) x).toGen
        = PointProcess.relabel ε (cppGen fun k => x (Fin.cast hn.symm (σ k))) := by
  subst hn
  have hord : OrderedAs σ fun k => x (Fin.cast rfl (σ k)) := fun k l => hx.1.lt_iff_lt
  have e1 : genOf (fun _ => 0) (rankedOfPair (ε, σ)) x
      = PointProcess.relabel ε (cppGen fun k => x (Fin.cast rfl (σ k))) := by
    rw [rankedOfPair, genOf_mk _ (isRanked_ofPair _) (tips_ofPair _),
      relabel_cppGen ε hord fun k => hx.2 _]
    congr 2
    funext k
    unfold extHeights rankDepths
    split_ifs
    · simp
    · rfl
  refine ⟨e1, ?_⟩
  rw [treeOfHeights, e1]
  obtain ⟨t, -, ht, hG, -⟩ := rankedOfGen_eq_some_iff.1
    (rankedOfGen_relabel_cppGen ε hord fun k => hx.2 _)
  exact toGen_treeOfGen ⟨t, ht, hG⟩

omit [Nonempty κ] [Nonempty ι] in
/-- The average over the ranked trees is the average over the two orders. -/
theorem sum_rankedTrees_eq {n : ℕ} (hn : Fintype.card ι = n + 1) (G : RankedTree ι → ℝ≥0∞) :
    ((Fintype.card (RankedTrees ι) : ℕ) : ℝ≥0∞)⁻¹ * ∑ r : RankedTrees ι, G r.1
      = (((n + 1)! * n ! : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ p : (Fin (n + 1) ≃ ι) × (Fin n ≃ Fin n), G (rankedOfPair p) := by
  have h2 : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  rw [sum_rankedOfPair hn, ← card_rankedTrees_mul hn, nsmul_eq_mul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl h2) (Or.inl (by simp)), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel h2 (by simp), one_mul]

/-- **Diversified sampling of a uniform ranked tree with the heights `x`** is a uniform ranked tree
with the `n - 1` largest of them. -/
@[cites hohna2011
  "under diversified sampling the kept branchings are the oldest, and the ranked tree is uniform"]
theorem sum_diversify (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ Fintype.card κ)
    {x : Fin (Fintype.card κ - 1) → ℝ} (hx : x ∈ posIncr (Fintype.card κ - 1))
    {F : TimeTree ι → ℝ≥0∞} (hF : Measurable F) :
    ((Fintype.card (RankedTrees κ) : ℕ) : ℝ≥0∞)⁻¹ * ∑ r : RankedTrees κ,
        ∫⁻ u, F u ∂diversify ι (treeOfHeights (fun _ => 0) r.1 x)
      = ((Fintype.card (RankedTrees ι) : ℕ) : ℝ≥0∞)⁻¹ * ∑ r : RankedTrees ι,
          F (treeOfHeights (fun _ => 0) r.1 (keptHeights ι x)) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card κ - 1 = N := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, Fintype.card ι - 1 = K := ⟨_, rfl⟩
  have hN1 : Fintype.card κ = N + 1 := by omega
  have hK1 : Fintype.card ι = K + 1 := by omega
  set q := Fintype.card κ - Fintype.card ι with hq
  have hNK : N = q + K := by omega
  set z := keptHeights ι x with hz
  have hzx : ∀ (j : Fin (Fintype.card ι - 1)) (h : q + (j : ℕ) < Fintype.card κ - 1),
      z j = x ⟨q + j, h⟩ := fun j h => by
    simp only [hz, keptHeights, extHeights, ← hq, h, ↓reduceDIte]
  have hzP : z ∈ posIncr (Fintype.card ι - 1) := by
    refine ⟨fun i j hij => ?_, fun j => ?_⟩
    · rw [hzx i (by omega), hzx j (by omega)]
      exact hx.1 (Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 hij; omega))
    · rw [hzx j (by omega)]; exact hx.2 _
  rw [sum_rankedTrees_eq hN1 fun r => ∫⁻ u, F u ∂diversify ι (treeOfHeights (fun _ => 0) r x),
    sum_rankedTrees_eq hK1 fun r => F (treeOfHeights (fun _ => 0) r z),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  -- the value for the orders `ε` and `σ`
  set V : Equiv.Perm (Fin K) → ℝ≥0∞ := fun ρ =>
    ∑ ε' : Fin (K + 1) ≃ ι, F (treeOfHeights (fun _ => 0) (rankedOfPair (ε', ρ)) z) with hV
  have key : ∀ (ε : Fin (N + 1) ≃ κ) (σ : Equiv.Perm (Fin N)),
      ∫⁻ u, F u ∂diversify ι (treeOfHeights (fun _ => 0) (rankedOfPair (ε, σ)) x)
        = (((K + 1)! : ℕ) : ℝ≥0∞)⁻¹ * V (keptPerm hNK σ) := by
    intro ε σ
    set t := treeOfHeights (fun _ => 0) (rankedOfPair (ε, σ)) x
    set H : Fin N → ℝ := fun k => x (Fin.cast hN.symm (σ k)) with hH
    have htG : t.toGen = PointProcess.relabel ε (cppGen H) :=
      (toGen_treeOfHeights_rankedOfPair hN ε σ hx).2
    have hrank : rankHeights t.toGen (Fintype.card κ - 1) = x := by
      obtain ⟨-, -, -, h⟩ := exists_treeOfHeights (posIncr_subset_validHeights
        ⟨rankedOfPair (ε, σ), by rw [rankedOfPair, RankedTree.tips_mk, tips_ofPair]⟩ hx)
      exact h
    have hqN : q < Fintype.card κ - 1 := by omega
    have hdiv : divHeight (Fintype.card ι) t = x ⟨q, hqN⟩ := by
      unfold divHeight
      rw [hrank]
      simp only [extHeights, ← hq, hqN, ↓reduceDIte]
    have hHpos : ∀ k, 0 < H k := fun k => hx.2 _
    have hτ : ∀ k, x ⟨q, hqN⟩ ≤ H k ↔ q ≤ (σ k : ℕ) := fun k => by
      rw [hH, hx.1.le_iff_le, Fin.le_def]; rfl
    set B : κ → Fin (K + 1) := fun a => block hNK σ (ε.symm a) with hB
    have hBs : Function.Surjective B := (block_surjective hNK σ).comp ε.symm.surjective
    have hD : divChoices ι t = univ.filter fun e : ι → κ => Function.Injective (B ∘ e) := by
      ext e
      simp only [divChoices, Finset.mem_filter, Finset.mem_univ, true_and, hdiv, htG,
        PointProcess.relabel, le_cppGen_iff_block_ne hNK (hx.2 _) hHpos hτ]
      constructor
      · intro h i j hij
        by_contra hne
        exact h i j hne hij
      · intro h i j hij hc
        exact hij (h hc)
    set G : (ι → Fin (K + 1)) → ℝ≥0∞ := fun p =>
      F (treeOfGen fun i j => cppGen (fun l => H (keptPos hNK σ l)) (p i) (p j)) with hG
    have hval : ∀ e ∈ univ.filter (fun e : ι → κ => Function.Injective (B ∘ e)),
        F (restrictTaxa t e) = G (B ∘ e) := by
      intro e he
      have hinj := (Finset.mem_filter.1 he).2
      simp only [hG, restrictTaxa, htG, PointProcess.relabel]
      congr 2
      funext i j
      by_cases hij : i = j
      · subst hij; rw [cppGen_self, cppGen_self]
      · exact cppGen_keptPos hNK (hx.2 _) hHpos hτ fun hc => hij (hinj hc)
    rw [lintegral_diversify _ hF, hD, Finset.sum_congr rfl hval,
      sum_comp_injective hBs (by rw [hK1, Fintype.card_fin]) G]
    have hcard : Fintype.card (ι ≃ Fin (K + 1)) = (K + 1)! := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hK1])), hK1]
    rw [hcard, hV]
    congr 1
    refine Fintype.sum_equiv ⟨Equiv.symm, Equiv.symm, fun _ => rfl, fun _ => rfl⟩ _ _ fun π => ?_
    show G π = F (treeOfGen (genOf (fun _ => 0) (rankedOfPair (π.symm, keptPerm hNK σ)) z))
    rw [(toGen_treeOfHeights_rankedOfPair hK π.symm (keptPerm hNK σ) hzP).1]
    simp only [hG]
    congr 2
    funext i j
    show cppGen _ (π i) (π j) = cppGen _ (π i) (π j)
    congr 1
    funext l
    have hl := le_keptPos hNK σ l
    have hl2 := (σ (keptPos hNK σ l)).isLt
    have hv := keptPerm_val hNK σ l
    rw [hzx _ (by
      show q + (keptPerm hNK σ l : ℕ) < _
      omega)]
    refine congrArg x (Fin.ext ?_)
    show (σ (keptPos hNK σ l) : ℕ) = q + (keptPerm hNK σ l : ℕ)
    omega
  have hR : ∑ ε' : Fin (K + 1) ≃ ι, ∑ ρ : Equiv.Perm (Fin K),
      F (treeOfHeights (fun _ => 0) (rankedOfPair (ε', ρ)) z) = ∑ ρ, V ρ := Finset.sum_comm
  have hL : ∑ ε : Fin (N + 1) ≃ κ, ∑ σ : Equiv.Perm (Fin N),
      ∫⁻ u, F u ∂diversify ι (treeOfHeights (fun _ => 0) (rankedOfPair (ε, σ)) x)
        = (((N + 1)! : ℕ) : ℝ≥0∞) *
          ((((K + 1)! : ℕ) : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin N), V (keptPerm hNK σ)) := by
    rw [Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun σ _ => key ε σ,
      Finset.sum_const, Finset.card_univ, Fintype.card_equiv
      (Fintype.equivOfCardEq (by simp [hN1]) : Fin (N + 1) ≃ κ), Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  rw [hR, hL]
  have hs := sum_keptPerm hNK V
  have f1 : ∀ k : ℕ, ((k ! : ℕ) : ℝ≥0∞) ≠ 0 := fun k => by simp [Nat.factorial_ne_zero]
  have f2 : ∀ k : ℕ, ((k ! : ℕ) : ℝ≥0∞) ≠ ∞ := fun k => by simp
  have hs' : ∑ σ : Equiv.Perm (Fin N), V (keptPerm hNK σ)
      = ((K ! : ℕ) : ℝ≥0∞)⁻¹ * (((N ! : ℕ) : ℝ≥0∞) * ∑ ρ, V ρ) := by
    rw [← hs, ← mul_assoc, ENNReal.inv_mul_cancel (f1 K) (f2 K), one_mul]
  rw [hs', Nat.cast_mul, Nat.cast_mul, ENNReal.mul_inv (Or.inl (f1 _)) (Or.inl (f2 _)),
    ENNReal.mul_inv (Or.inl (f1 _)) (Or.inl (f2 _))]
  calc (((N + 1)! : ℕ) : ℝ≥0∞)⁻¹ * ((N ! : ℕ) : ℝ≥0∞)⁻¹ * ((((N + 1)! : ℕ) : ℝ≥0∞) *
        ((((K + 1)! : ℕ) : ℝ≥0∞)⁻¹ * (((K ! : ℕ) : ℝ≥0∞)⁻¹ * (((N ! : ℕ) : ℝ≥0∞) * ∑ ρ, V ρ))))
      = ((((N + 1)! : ℕ) : ℝ≥0∞)⁻¹ * (((N + 1)! : ℕ) : ℝ≥0∞)) *
          (((N ! : ℕ) : ℝ≥0∞)⁻¹ * ((N ! : ℕ) : ℝ≥0∞)) *
          ((((K + 1)! : ℕ) : ℝ≥0∞)⁻¹ * ((K ! : ℕ) : ℝ≥0∞)⁻¹ * ∑ ρ, V ρ) := by ring
    _ = _ := by
        rw [ENNReal.inv_mul_cancel (f1 _) (f2 _), ENNReal.inv_mul_cancel (f1 _) (f2 _), one_mul,
          one_mul]

end Uniform

end PhyloLean
