import PhyloLean.Cites
import PhyloLean.TimeTree.OrientedRanked

/-!
# Counting oriented ranked trees

A well-formed ranked tree is the same thing as a pair of orderings: its leaves read from left to
right, and the ranks of its interior vertices read in the same sweep (left subtree, root, right
subtree). The tree is recovered from the two lists by cutting at the largest rank, which is the
root. So the well-formed trees on a set of `m` tips with a given set of `m - 1` ranks number
`m! (m - 1)!`.

| Object | Meaning |
|---|---|
| `leaves t` | the tips of `t`, read from left to right |
| `inorder t` | the ranks of the interior vertices: left subtree, root, right subtree |
| `orderings S` | the lists without repetition whose elements are those of the finite set `S` |
| `Iso t t'` | `t'` is `t` with the two children swapped at some of the interior vertices |
| `isoSetoid ι` | `Iso` as an equivalence relation |
| `isoClass t` | the trees isomorphic to `t` |
| `side t i` | the tips on the same side of the root as `i`, read off the interior vertices |

| Theorem | Statement |
|---|---|
| `eq_of_leaves_inorder` | a well-formed tree is determined by `leaves` and `inorder` |
| `exists_of_lists` | every pair of lists without repetition, of lengths `m` and `m - 1`, comes from a well-formed tree |
| `card_orderings` | a set of `k` elements has `k!` orderings |
| `card_wellFormed` | the well-formed trees with tips `S` and ranks `R` number `|S|! |R|!` |
| `card_isRanked` | the ranked trees on `n` labelled leaves, with ordered children, number `n! (n - 1)!` |
| `finite_ncard_isoClass` | a well-formed tree with `n` leaves is one of `2 ^ (n - 1)` isomorphic trees |
| `ncard_isoClasses` | the ranked trees on `n` labelled leaves, up to the order of children, number `n! (n - 1)! / 2 ^ (n - 1)` |
| `iso_iff_rankedClusters_eq` | well-formed trees are isomorphic exactly when they have the same tips and the same interior vertices with the same ranks |
| `ncard_rankedClusters` | the same count, of the sets `rankedClusters t` |

The inductive type `OrientedRankedTree` holds trees with ordered children: swapping the two children of a
vertex gives a different term. A ranked tree in the usual sense has unordered children, and is a
class of `Iso`. Each class of trees with `n` leaves has `2 ^ (n - 1)` members, one for each choice
of order at the `n - 1` interior vertices, which gives the usual count from the count of terms.
-/

open Finset

set_option linter.unusedSectionVars false

namespace PhyloLean

/-- Two lists cut at an element that occurs in neither left part have equal parts. -/
theorem append_cons_inj_of_notMem {α : Type*} {k : α} {a a' b b' : List α} (h1 : k ∉ a)
    (h2 : k ∉ a') (h : a ++ k :: b = a' ++ k :: b') : a = a' ∧ b = b' := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => simpa using h
    | cons x a' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (List.mem_cons.2 (Or.inl h.1)) h2
  | cons y a ih =>
    cases a' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (List.mem_cons.2 (Or.inl h.1.symm)) h1
    | cons x a' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih (fun hk => h1 (List.mem_cons_of_mem _ hk))
        (fun hk => h2 (List.mem_cons_of_mem _ hk)) h
      exact ⟨rfl, rfl⟩

/-! ### Orderings of a finite set -/

/-- The orderings of a finite set: the lists without repetition whose elements are those of the
set. -/
noncomputable def orderings {α : Type*} [DecidableEq α] (S : Finset α) : Finset (List α) :=
  S.toList.permutations.toFinset

theorem mem_orderings {α : Type*} [DecidableEq α] {S : Finset α} {L : List α} :
    L ∈ orderings S ↔ L.Nodup ∧ ∀ a, a ∈ L ↔ a ∈ S := by
  rw [orderings, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 S.nodup_toList, fun a => by rw [h.mem_iff, Finset.mem_toList]⟩
  · rintro ⟨hn, hm⟩
    refine List.perm_of_nodup_nodup_toFinset_eq hn S.nodup_toList ?_
    ext a
    rw [List.mem_toFinset, List.mem_toFinset, Finset.mem_toList, hm]

/-- A set of `k` elements has `k!` orderings. -/
theorem card_orderings {α : Type*} [DecidableEq α] (S : Finset α) :
    (orderings S).card = S.card.factorial := by
  rw [orderings, List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),
    List.length_permutations, Finset.length_toList]

/-- An ordering of `S` has `|S|` entries. -/
theorem length_of_mem_orderings {α : Type*} [DecidableEq α] {S : Finset α} {L : List α}
    (h : L ∈ orderings S) : L.length = S.card := by
  rw [mem_orderings] at h
  have : L.toFinset = S := by
    ext a
    rw [List.mem_toFinset, h.2]
  rw [← this, List.toFinset_card_of_nodup h.1]

namespace OrientedRankedTree

variable {ι : Type*} [DecidableEq ι]

/-! ### The two lists of a tree -/

/-- The tips of a tree, read from left to right. -/
def leaves : OrientedRankedTree ι → List ι
  | leaf i => [i]
  | node _ l r => leaves l ++ leaves r

/-- The ranks of the interior vertices, read in the same sweep as the leaves: the left subtree,
then the root, then the right subtree. -/
def inorder : OrientedRankedTree ι → List ℕ
  | leaf _ => []
  | node k l r => inorder l ++ k :: inorder r

theorem mem_leaves (t : OrientedRankedTree ι) (i : ι) : i ∈ leaves t ↔ i ∈ tips t := by
  induction t with
  | leaf j => rw [leaves, List.mem_singleton, tips_leaf, Finset.mem_singleton]
  | node k l r ihl ihr => rw [leaves, List.mem_append, tips_node, Finset.mem_union, ihl, ihr]

theorem mem_inorder (t : OrientedRankedTree ι) (j : ℕ) : j ∈ inorder t ↔ j ∈ ranks t := by
  induction t with
  | leaf i => simp [inorder, ranks]
  | node k l r ihl ihr =>
    rw [inorder, ranks, List.mem_append, List.mem_cons, Finset.mem_insert, Finset.mem_union, ihl,
      ihr]
    tauto

/-- There is one more leaf than interior vertices. -/
theorem length_leaves (t : OrientedRankedTree ι) : (leaves t).length = (inorder t).length + 1 := by
  induction t with
  | leaf i => rfl
  | node k l r ihl ihr =>
    rw [leaves, inorder, List.length_append, List.length_append, List.length_cons, ihl, ihr]
    omega

theorem nodup_leaves {t : OrientedRankedTree ι} (ht : WellFormed t) : (leaves t).Nodup := by
  induction t with
  | leaf i => simp [leaves]
  | node k l r ihl ihr =>
    obtain ⟨hd, -, -, -, hl, hr⟩ := ht
    rw [leaves, List.nodup_append]
    refine ⟨ihl hl, ihr hr, fun a ha b hb hab => ?_⟩
    rw [mem_leaves] at ha hb
    subst hab
    exact Finset.disjoint_left.1 hd ha hb

theorem nodup_inorder {t : OrientedRankedTree ι} (ht : WellFormed t) : (inorder t).Nodup := by
  induction t with
  | leaf i => simp [inorder]
  | node k l r ihl ihr =>
    obtain ⟨-, hlk, hrk, hd, hl, hr⟩ := ht
    rw [inorder, List.nodup_append, List.nodup_cons]
    refine ⟨ihl hl, ⟨fun h => ?_, ihr hr⟩, fun a ha b hb hab => ?_⟩
    · exact lt_irrefl _ (hrk k ((mem_inorder r k).1 h))
    · rw [mem_inorder] at ha
      rw [List.mem_cons] at hb
      subst hab
      rcases hb with h | hb
      · exact lt_irrefl _ (h ▸ hlk a ha)
      · exact Finset.disjoint_left.1 hd ha ((mem_inorder r a).1 hb)

/-- A well-formed tree is determined by its leaves from left to right and its ranks in order. -/
theorem eq_of_leaves_inorder {t t' : OrientedRankedTree ι} (ht : WellFormed t) (ht' : WellFormed t')
    (hL : leaves t = leaves t') (hK : inorder t = inorder t') : t = t' := by
  induction t generalizing t' with
  | leaf i =>
    cases t' with
    | leaf j =>
      simp only [leaves, List.cons.injEq, and_true] at hL
      rw [hL]
    | node k' l' r' => simp [inorder] at hK
  | node k l r ihl ihr =>
    cases t' with
    | leaf j => simp [inorder] at hK
    | node k' l' r' =>
      obtain ⟨-, hlk, hrk, -, hl, hr⟩ := ht
      obtain ⟨-, hlk', hrk', -, hl', hr'⟩ := ht'
      simp only [inorder] at hK
      simp only [leaves] at hL
      have h1 : k ≤ k' := by
        have : k ∈ inorder l' ++ k' :: inorder r' := by rw [← hK]; simp
        rw [List.mem_append, List.mem_cons, mem_inorder, mem_inorder] at this
        rcases this with h | h | h
        · exact (hlk' k h).le
        · exact h.le
        · exact (hrk' k h).le
      have h2 : k' ≤ k := by
        have : k' ∈ inorder l ++ k :: inorder r := by rw [hK]; simp
        rw [List.mem_append, List.mem_cons, mem_inorder, mem_inorder] at this
        rcases this with h | h | h
        · exact (hlk k' h).le
        · exact h.le
        · exact (hrk k' h).le
      have hkk : k = k' := le_antisymm h1 h2
      subst hkk
      have hk1 : k ∉ inorder l := fun h => lt_irrefl _ (hlk k ((mem_inorder l k).1 h))
      have hk2 : k ∉ inorder l' := fun h => lt_irrefl _ (hlk' k ((mem_inorder l' k).1 h))
      obtain ⟨hA, hB⟩ := append_cons_inj_of_notMem hk1 hk2 hK
      have hlen : (leaves l).length = (leaves l').length := by
        rw [length_leaves, length_leaves, hA]
      obtain ⟨hL1, hL2⟩ := List.append_inj hL hlen
      rw [ihl hl hl' hL1 hA, ihr hr hr' hL2 hB]

/-- Every list of `n` distinct ranks and every list of `n + 1` distinct tips are the ranks in
order and the leaves of a well-formed tree: the largest rank is the root, and the lists are cut
there. -/
theorem exists_of_lists : ∀ (n : ℕ) (K : List ℕ) (L : List ι), K.length = n → L.length = n + 1 →
    K.Nodup → L.Nodup → ∃ t : OrientedRankedTree ι, WellFormed t ∧ leaves t = L ∧ inorder t = K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K L hK hL hKn hLn
    by_cases hne : K = []
    · subst hne
      have h1 : L.length = 1 := by rw [hL, ← hK]; rfl
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
      exact ⟨leaf a, trivial, rfl, rfl⟩
    · have hne' : K.toFinset.Nonempty := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil K hne
        exact ⟨x, List.mem_toFinset.2 hx⟩
      obtain ⟨k, hkK, hmax⟩ : ∃ k ∈ K, ∀ j ∈ K, j ≤ k :=
        ⟨K.toFinset.max' hne', List.mem_toFinset.1 (Finset.max'_mem _ _),
          fun j hj => Finset.le_max' _ _ (List.mem_toFinset.2 hj)⟩
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hkK
      rw [List.nodup_append, List.nodup_cons] at hKn
      obtain ⟨hAn, ⟨hkB, hBn⟩, hAB⟩ := hKn
      have hkA : k ∉ A := fun h => hAB k h k List.mem_cons_self rfl
      have hAlt : ∀ j ∈ A, j < k := fun j hj =>
        lt_of_le_of_ne (hmax j (List.mem_append_left _ hj)) fun h => hkA (h ▸ hj)
      have hBlt : ∀ j ∈ B, j < k := fun j hj =>
        lt_of_le_of_ne (hmax j (List.mem_append_right _ (List.mem_cons_of_mem _ hj)))
          fun h => hkB (h ▸ hj)
      have hlenK : A.length + B.length + 1 = n := by
        rw [← hK, List.length_append, List.length_cons]
        omega
      obtain ⟨hL1, hL2, hL12⟩ : (L.take (A.length + 1)).Nodup ∧ (L.drop (A.length + 1)).Nodup ∧
          ∀ a ∈ L.take (A.length + 1), ∀ b ∈ L.drop (A.length + 1), a ≠ b := by
        rw [← List.nodup_append, List.take_append_drop]
        exact hLn
      have hlen1 : (L.take (A.length + 1)).length = A.length + 1 := by
        rw [List.length_take]; omega
      have hlen2 : (L.drop (A.length + 1)).length = B.length + 1 := by
        rw [List.length_drop]; omega
      obtain ⟨l, hl, hlL, hlK⟩ := ih A.length (by omega) A _ rfl hlen1 hAn hL1
      obtain ⟨r, hr, hrL, hrK⟩ := ih B.length (by omega) B _ rfl hlen2 hBn hL2
      refine ⟨node k l r, ⟨?_, ?_, ?_, ?_, hl, hr⟩, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro a ha hb
        rw [← mem_leaves, hlL] at ha
        rw [← mem_leaves, hrL] at hb
        exact hL12 a ha a hb rfl
      · intro j hj
        rw [← mem_inorder, hlK] at hj
        exact hAlt j hj
      · intro j hj
        rw [← mem_inorder, hrK] at hj
        exact hBlt j hj
      · rw [Finset.disjoint_left]
        intro a ha hb
        rw [← mem_inorder, hlK] at ha
        rw [← mem_inorder, hrK] at hb
        exact hAB a ha a (List.mem_cons_of_mem _ hb) rfl
      · rw [leaves, hlL, hrL, List.take_append_drop]
      · rw [inorder, hlK, hrK]

/-! ### The count -/

/-- The well-formed trees with a given set `S` of tips and a given set `R` of ranks, one fewer
than the tips, number `|S|! |R|!`: such a tree is an ordering of `S` and an ordering of `R`. -/
theorem card_wellFormed (S : Finset ι) (R : Finset ℕ) (h : R.card + 1 = S.card) :
    Nat.card {t : OrientedRankedTree ι // WellFormed t ∧ tips t = S ∧ ranks t = R}
      = S.card.factorial * R.card.factorial := by
  let f : {t : OrientedRankedTree ι // WellFormed t ∧ tips t = S ∧ ranks t = R} →
      ↥(orderings S ×ˢ orderings R) := fun t =>
    ⟨(leaves t.1, inorder t.1), by
      obtain ⟨t, ht, hS, hR⟩ := t
      rw [Finset.mem_product, mem_orderings, mem_orderings]
      exact ⟨⟨nodup_leaves ht, fun a => by rw [mem_leaves, hS]⟩,
        ⟨nodup_inorder ht, fun a => by rw [mem_inorder, hR]⟩⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨t, ht, hS, hR⟩ ⟨t', ht', hS', hR'⟩ heq
      have h1 : (leaves t, inorder t) = (leaves t', inorder t') := congrArg Subtype.val heq
      exact Subtype.ext (eq_of_leaves_inorder ht ht' (congrArg Prod.fst h1) (congrArg Prod.snd h1))
    · rintro ⟨⟨L, K⟩, hLK⟩
      have hLK' := hLK
      rw [Finset.mem_product] at hLK'
      have hLlen : L.length = S.card := length_of_mem_orderings hLK'.1
      have hKlen : K.length = R.card := length_of_mem_orderings hLK'.2
      obtain ⟨⟨hLn, hLm⟩, hKn, hKm⟩ : (L.Nodup ∧ ∀ a, a ∈ L ↔ a ∈ S) ∧
          K.Nodup ∧ ∀ a, a ∈ K ↔ a ∈ R := ⟨mem_orderings.1 hLK'.1, mem_orderings.1 hLK'.2⟩
      obtain ⟨t, ht, htL, htK⟩ := exists_of_lists K.length K L rfl (by omega) hKn hLn
      refine ⟨⟨t, ht, ?_, ?_⟩, ?_⟩
      · ext a
        rw [← mem_leaves, htL, hLm]
      · ext a
        rw [← mem_inorder, htK, hKm]
      · exact Subtype.ext (Prod.ext htL htK)
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_product, card_orderings, card_orderings]

/-- **The number of ranked trees.** On `n` labelled leaves there are `n! (n - 1)!` ranked trees
with ordered children. Each ranked tree with unordered children is counted `2 ^ (n - 1)` times. -/
theorem card_isRanked [Fintype ι] (hn : 1 ≤ Fintype.card ι) :
    Nat.card {t : OrientedRankedTree ι // IsRanked t ∧ tips t = Finset.univ}
      = (Fintype.card ι).factorial * (Fintype.card ι - 1).factorial := by
  have key : ∀ t : OrientedRankedTree ι, (IsRanked t ∧ tips t = Finset.univ) ↔
      (WellFormed t ∧ tips t = Finset.univ ∧ ranks t = Finset.range (Fintype.card ι - 1)) := by
    intro t
    constructor
    · rintro ⟨⟨hw, hr⟩, hu⟩
      have : leafCount t = Fintype.card ι := by rw [← card_tips hw, hu, Finset.card_univ]
      exact ⟨hw, hu, by rw [hr, this]⟩
    · rintro ⟨hw, hu, hr⟩
      have : leafCount t = Fintype.card ι := by rw [← card_tips hw, hu, Finset.card_univ]
      exact ⟨⟨hw, by rw [hr, this]⟩, hu⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight key),
    card_wellFormed Finset.univ (Finset.range (Fintype.card ι - 1))
      (by rw [Finset.card_range, Finset.card_univ]; omega),
    Finset.card_univ, Finset.card_range]

/-! ### Trees up to swapping children -/

/-- Two trees are isomorphic when one is obtained from the other by swapping the two children at
some of the interior vertices. -/
inductive Iso : OrientedRankedTree ι → OrientedRankedTree ι → Prop
  | leaf (i : ι) : Iso (leaf i) (leaf i)
  | node (k : ℕ) {l l' r r' : OrientedRankedTree ι} : Iso l l' → Iso r r' → Iso (node k l r) (node k l' r')
  | swap (k : ℕ) {l l' r r' : OrientedRankedTree ι} : Iso l l' → Iso r r' → Iso (node k l r) (node k r' l')

theorem Iso.refl (t : OrientedRankedTree ι) : Iso t t := by
  induction t with
  | leaf i => exact Iso.leaf i
  | node k l r ihl ihr => exact Iso.node k ihl ihr

theorem Iso.symm {t t' : OrientedRankedTree ι} (h : Iso t t') : Iso t' t := by
  induction h with
  | leaf i => exact Iso.leaf i
  | node k _ _ ihl ihr => exact Iso.node k ihl ihr
  | swap k _ _ ihl ihr => exact Iso.swap k ihr ihl

theorem Iso.trans {t t' t'' : OrientedRankedTree ι} (h1 : Iso t t') (h2 : Iso t' t'') : Iso t t'' := by
  induction h1 generalizing t'' with
  | leaf i => exact h2
  | node k _ _ ihl ihr =>
    cases h2 with
    | node _ hl hr => exact Iso.node k (ihl hl) (ihr hr)
    | swap _ hl hr => exact Iso.swap k (ihl hl) (ihr hr)
  | swap k _ _ ihl ihr =>
    cases h2 with
    | node _ hr hl => exact Iso.swap k (ihl hl) (ihr hr)
    | swap _ hr hl => exact Iso.node k (ihl hl) (ihr hr)

/-- Isomorphism of trees as an equivalence relation. -/
def isoSetoid (ι : Type*) [DecidableEq ι] : Setoid (OrientedRankedTree ι) :=
  ⟨Iso, ⟨Iso.refl, Iso.symm, Iso.trans⟩⟩

theorem mk_eq_mk_iff {a b : OrientedRankedTree ι} :
    Quotient.mk (isoSetoid ι) a = Quotient.mk (isoSetoid ι) b ↔ Iso a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem Iso.tips_eq {t t' : OrientedRankedTree ι} (h : Iso t t') : tips t' = tips t := by
  induction h with
  | leaf i => rfl
  | node k _ _ ihl ihr => rw [tips_node, tips_node, ihl, ihr]
  | swap k _ _ ihl ihr => rw [tips_node, tips_node, ihl, ihr, Finset.union_comm]

theorem Iso.leafCount_eq {t t' : OrientedRankedTree ι} (h : Iso t t') : leafCount t' = leafCount t := by
  induction h with
  | leaf i => rfl
  | node k _ _ ihl ihr => rw [leafCount, leafCount, ihl, ihr]
  | swap k _ _ ihl ihr => rw [leafCount, leafCount, ihl, ihr, Nat.add_comm]

theorem Iso.ranks_eq {t t' : OrientedRankedTree ι} (h : Iso t t') : ranks t' = ranks t := by
  induction h with
  | leaf i => rfl
  | node k _ _ ihl ihr => rw [ranks, ranks, ihl, ihr]
  | swap k _ _ ihl ihr => rw [ranks, ranks, ihl, ihr, Finset.union_comm]

theorem Iso.clusters_eq {t t' : OrientedRankedTree ι} (h : Iso t t') : clusters t' = clusters t := by
  induction h with
  | leaf i => rfl
  | node k hl hr ihl ihr => rw [clusters, clusters, ihl, ihr, hl.tips_eq, hr.tips_eq]
  | swap k hl hr ihl ihr =>
    rw [clusters, clusters, ihl, ihr, hl.tips_eq, hr.tips_eq, Finset.union_comm (tips _),
      Finset.union_comm (clusters _)]

/-- Swapping children does not change which sets of tips are interior vertices, nor their ranks. -/
theorem Iso.rankedClusters_eq {t t' : OrientedRankedTree ι} (h : Iso t t') :
    rankedClusters t' = rankedClusters t := by
  induction h with
  | leaf i => rfl
  | node k hl hr ihl ihr => rw [rankedClusters, rankedClusters, ihl, ihr, hl.tips_eq, hr.tips_eq]
  | swap k hl hr ihl ihr =>
    rw [rankedClusters, rankedClusters, ihl, ihr, hl.tips_eq, hr.tips_eq,
      Finset.union_comm (tips _), Finset.union_comm (rankedClusters _)]

theorem Iso.wellFormed {t t' : OrientedRankedTree ι} (h : Iso t t') (ht : WellFormed t) :
    WellFormed t' := by
  induction h with
  | leaf i => trivial
  | node k hl hr ihl ihr =>
    obtain ⟨hd, hlk, hrk, hdr, hwl, hwr⟩ := ht
    refine ⟨?_, ?_, ?_, ?_, ihl hwl, ihr hwr⟩
    · rw [hl.tips_eq, hr.tips_eq]; exact hd
    · rw [hl.ranks_eq]; exact hlk
    · rw [hr.ranks_eq]; exact hrk
    · rw [hl.ranks_eq, hr.ranks_eq]; exact hdr
  | swap k hl hr ihl ihr =>
    obtain ⟨hd, hlk, hrk, hdr, hwl, hwr⟩ := ht
    refine ⟨?_, ?_, ?_, ?_, ihr hwr, ihl hwl⟩
    · rw [hl.tips_eq, hr.tips_eq]; exact hd.symm
    · rw [hr.ranks_eq]; exact hrk
    · rw [hl.ranks_eq]; exact hlk
    · rw [hl.ranks_eq, hr.ranks_eq]; exact hdr.symm

theorem Iso.isRanked {t t' : OrientedRankedTree ι} (h : Iso t t') (ht : IsRanked t) : IsRanked t' :=
  ⟨h.wellFormed ht.1, by rw [h.ranks_eq, h.leafCount_eq]; exact ht.2⟩

/-- The trees isomorphic to `t`. -/
def isoClass (t : OrientedRankedTree ι) : Set (OrientedRankedTree ι) := {t' | Iso t t'}

theorem isoClass_leaf (i : ι) : isoClass (leaf i) = {leaf i} := by
  ext t'
  constructor
  · rintro (h : Iso (leaf i) t')
    cases h
    rfl
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst h
    exact Iso.leaf i

/-- The class of a node: a member of the class of each child, in either order. -/
theorem isoClass_node (k : ℕ) (l r : OrientedRankedTree ι) :
    isoClass (node k l r)
      = (fun p : OrientedRankedTree ι × OrientedRankedTree ι => node k p.1 p.2) '' (isoClass l ×ˢ isoClass r)
        ∪ (fun p : OrientedRankedTree ι × OrientedRankedTree ι => node k p.2 p.1) ''
          (isoClass l ×ˢ isoClass r) := by
  ext t'
  constructor
  · rintro (h : Iso (node k l r) t')
    cases h with
    | node _ hl hr => exact Or.inl ⟨(_, _), ⟨hl, hr⟩, rfl⟩
    | swap _ hl hr => exact Or.inr ⟨(_, _), ⟨hl, hr⟩, rfl⟩
  · rintro (⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩)
    · exact Iso.node k ha hb
    · exact Iso.swap k ha hb

/-- A well-formed tree with `n` leaves is one of `2 ^ (n - 1)` isomorphic trees: at each of its
`n - 1` interior vertices the children can be in either order. -/
theorem finite_ncard_isoClass {t : OrientedRankedTree ι} (ht : WellFormed t) :
    (isoClass t).Finite ∧ (isoClass t).ncard = 2 ^ (leafCount t - 1) := by
  induction t with
  | leaf i =>
    rw [isoClass_leaf]
    exact ⟨Set.finite_singleton _, by rw [Set.ncard_singleton]; rfl⟩
  | node k l r ihl ihr =>
    obtain ⟨hd, -, -, -, hl, hr⟩ := ht
    obtain ⟨fl, cl⟩ := ihl hl
    obtain ⟨fr, cr⟩ := ihr hr
    have hf1 : Function.Injective (fun p : OrientedRankedTree ι × OrientedRankedTree ι => node k p.1 p.2) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [node.injEq, true_and] at h
      exact Prod.ext h.1 h.2
    have hf2 : Function.Injective (fun p : OrientedRankedTree ι × OrientedRankedTree ι => node k p.2 p.1) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [node.injEq, true_and] at h
      exact Prod.ext h.2 h.1
    have hfin : (isoClass l ×ˢ isoClass r).Finite := fl.prod fr
    have hdisj : Disjoint
        ((fun p : OrientedRankedTree ι × OrientedRankedTree ι => node k p.1 p.2) '' (isoClass l ×ˢ isoClass r))
        ((fun p : OrientedRankedTree ι × OrientedRankedTree ι => node k p.2 p.1) '' (isoClass l ×ˢ isoClass r)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ ⟨⟨a', b'⟩, ⟨ha', hb'⟩, h⟩
      simp only [node.injEq, true_and] at h
      have h1 : tips a = tips l := Iso.tips_eq ha
      have h2 : tips b' = tips r := Iso.tips_eq hb'
      rw [h.1] at h2
      have h3 : tips l = tips r := h1.symm.trans h2
      obtain ⟨x, hx⟩ := tips_nonempty l
      exact Finset.disjoint_left.1 hd hx (h3 ▸ hx)
    rw [isoClass_node]
    refine ⟨(hfin.image _).union (hfin.image _), ?_⟩
    rw [Set.ncard_union_eq hdisj (hfin.image _) (hfin.image _),
      Set.ncard_image_of_injective _ hf1, Set.ncard_image_of_injective _ hf2, Set.ncard_prod, cl, cr]
    have hnode : leafCount (node k l r) = leafCount l + leafCount r := rfl
    obtain ⟨a, ha⟩ : ∃ a, leafCount l = a + 1 := ⟨leafCount l - 1, by have := leafCount_pos l; omega⟩
    obtain ⟨b, hb⟩ : ∃ b, leafCount r = b + 1 := ⟨leafCount r - 1, by have := leafCount_pos r; omega⟩
    rw [hnode, ha, hb, show a + 1 + (b + 1) - 1 = a + b + 1 by omega, Nat.add_sub_cancel,
      Nat.add_sub_cancel, pow_succ, pow_add]
    ring

/-- **The number of ranked trees with unordered children.** The ranked trees on `n` labelled
leaves fall into classes of `2 ^ (n - 1)` trees that differ only in the order of children, so
the number of classes times `2 ^ (n - 1)` is `n! (n - 1)!`. -/
@[cites harding1971
  "each ranked tree has `2^(n - 1)` orientations; `n!(n - 1)!` oriented ranked trees"
  with PhyloLean.OrientedRankedTree.card_isRanked]
theorem ncard_isoClasses_mul [Fintype ι] (hn : 1 ≤ Fintype.card ι) :
    (Quotient.mk (isoSetoid ι) '' {t : OrientedRankedTree ι | IsRanked t ∧ tips t = Finset.univ}).ncard
        * 2 ^ (Fintype.card ι - 1)
      = (Fintype.card ι).factorial * (Fintype.card ι - 1).factorial := by
  classical
  set T : Set (OrientedRankedTree ι) := {t | IsRanked t ∧ tips t = Finset.univ} with hT
  have hcard : Nat.card ↥T
      = (Fintype.card ι).factorial * (Fintype.card ι - 1).factorial := card_isRanked hn
  have hfinT : T.Finite := by
    have : Finite ↥T := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
    exact Set.toFinite T
  have hN : hfinT.toFinset.card
      = (Fintype.card ι).factorial * (Fintype.card ι - 1).factorial := by
    rw [← hcard, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card T hfinT]
  have hterm : ∀ q ∈ hfinT.toFinset.image (Quotient.mk (isoSetoid ι)),
      (hfinT.toFinset.filter fun a => Quotient.mk (isoSetoid ι) a = q).card
        = 2 ^ (Fintype.card ι - 1) := by
    intro q hq
    obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.1 hq
    rw [Set.Finite.mem_toFinset] at ht0
    have hset : ((hfinT.toFinset.filter fun a =>
        Quotient.mk (isoSetoid ι) a = Quotient.mk (isoSetoid ι) t0 : Finset (OrientedRankedTree ι))
          : Set (OrientedRankedTree ι)) = isoClass t0 := by
      ext a
      rw [Finset.coe_filter, Set.mem_ofPred_eq, Set.Finite.mem_toFinset, mk_eq_mk_iff]
      constructor
      · rintro ⟨-, h⟩
        exact h.symm
      · intro h
        have h' : Iso t0 a := h
        exact ⟨⟨h'.isRanked ht0.1, by rw [h'.tips_eq]; exact ht0.2⟩, h'.symm⟩
    have hleaf : leafCount t0 = Fintype.card ι := by
      rw [← card_tips ht0.1.1, ht0.2, Finset.card_univ]
    rw [← Set.ncard_coe_finset, hset, (finite_ncard_isoClass ht0.1.1).2, hleaf]
  rw [← hN, Finset.card_eq_sum_card_image (Quotient.mk (isoSetoid ι)) hfinT.toFinset,
    Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset,
    Finset.coe_image, Set.Finite.coe_toFinset]

/-- The number of ranked trees on `n` labelled leaves, up to the order of children, is
`n! (n - 1)! / 2 ^ (n - 1)`. -/
@[cites edwards1970 harding1971
  "`n!(n - 1)!/2^(n - 1)` ranked trees (labelled histories) on `n` tips"]
theorem ncard_isoClasses [Fintype ι] (hn : 1 ≤ Fintype.card ι) :
    (Quotient.mk (isoSetoid ι) '' {t : OrientedRankedTree ι | IsRanked t ∧ tips t = Finset.univ}).ncard
      = (Fintype.card ι).factorial * (Fintype.card ι - 1).factorial / 2 ^ (Fintype.card ι - 1) :=
  (Nat.div_eq_of_eq_mul_left (by positivity) (ncard_isoClasses_mul hn).symm).symm

/-! ### The interior vertices with their ranks determine the tree up to swapping children -/

theorem subset_tips_of_mem_rankedClusters {t : OrientedRankedTree ι} {B : Finset ι} {k : ℕ}
    (hp : (B, k) ∈ rankedClusters t) : B ⊆ tips t :=
  subset_tips_of_mem_clusters (mem_clusters_of_mem_rankedClusters hp)

theorem root_mem_rankedClusters (k : ℕ) (l r : OrientedRankedTree ι) :
    (tips l ∪ tips r, k) ∈ rankedClusters (node k l r) := by
  rw [rankedClusters]
  exact Finset.mem_insert_self _ _

theorem le_of_mem_ranks_node {k : ℕ} {l r : OrientedRankedTree ι} (ht : WellFormed (node k l r)) {j : ℕ}
    (hj : j ∈ ranks (node k l r)) : j ≤ k := by
  obtain ⟨-, hlk, hrk, -, -, -⟩ := ht
  rw [ranks, Finset.mem_insert, Finset.mem_union] at hj
  rcases hj with h | h | h
  · exact h.le
  · exact (hlk j h).le
  · exact (hrk j h).le

/-- The interior vertices of the left child are those of the tree that lie within its tips. -/
theorem rankedClusters_left_eq {k : ℕ} {l r : OrientedRankedTree ι} (ht : WellFormed (node k l r)) :
    rankedClusters l = (rankedClusters (node k l r)).filter fun p => p.1 ⊆ tips l := by
  obtain ⟨hd, -, -, -, -, -⟩ := ht
  ext ⟨B, j⟩
  rw [Finset.mem_filter, rankedClusters, Finset.mem_insert, Finset.mem_union]
  constructor
  · intro hp
    exact ⟨Or.inr (Or.inl hp), subset_tips_of_mem_rankedClusters hp⟩
  · rintro ⟨hp | hp | hp, hsub⟩
    · exfalso
      rw [Prod.mk.injEq] at hp
      obtain ⟨x, hx⟩ := tips_nonempty r
      have hx' : x ∈ B := by rw [hp.1]; exact Finset.mem_union_right _ hx
      exact Finset.disjoint_left.1 hd (hsub hx') hx
    · exact hp
    · exfalso
      obtain ⟨x, hx⟩ := nonempty_of_mem_clusters (mem_clusters_of_mem_rankedClusters hp)
      exact Finset.disjoint_left.1 hd (hsub hx) (subset_tips_of_mem_rankedClusters hp hx)

/-- The interior vertices of the right child are those of the tree that lie within its tips. -/
theorem rankedClusters_right_eq {k : ℕ} {l r : OrientedRankedTree ι} (ht : WellFormed (node k l r)) :
    rankedClusters r = (rankedClusters (node k l r)).filter fun p => p.1 ⊆ tips r := by
  obtain ⟨hd, -, -, -, -, -⟩ := ht
  ext ⟨B, j⟩
  rw [Finset.mem_filter, rankedClusters, Finset.mem_insert, Finset.mem_union]
  constructor
  · intro hp
    exact ⟨Or.inr (Or.inr hp), subset_tips_of_mem_rankedClusters hp⟩
  · rintro ⟨hp | hp | hp, hsub⟩
    · exfalso
      rw [Prod.mk.injEq] at hp
      obtain ⟨x, hx⟩ := tips_nonempty l
      have hx' : x ∈ B := by rw [hp.1]; exact Finset.mem_union_left _ hx
      exact Finset.disjoint_left.1 hd hx (hsub hx')
    · exfalso
      obtain ⟨x, hx⟩ := nonempty_of_mem_clusters (mem_clusters_of_mem_rankedClusters hp)
      exact Finset.disjoint_left.1 hd (subset_tips_of_mem_rankedClusters hp hx) (hsub hx)
    · exact hp

/-- The tips on the same side of the root as the tip `i`, read off the interior vertices: `i`
itself and every interior vertex that contains `i` and is not the whole tree. -/
def side (t : OrientedRankedTree ι) (i : ι) : Finset ι :=
  insert i (((rankedClusters t).filter fun p => i ∈ p.1 ∧ p.1 ≠ tips t).biUnion Prod.fst)

theorem side_left {k : ℕ} {l r : OrientedRankedTree ι} (ht : WellFormed (node k l r)) {i : ι}
    (hi : i ∈ tips l) : side (node k l r) i = tips l := by
  obtain ⟨hd, -, -, -, -, -⟩ := ht
  have hne : tips l ≠ tips l ∪ tips r := by
    intro h
    obtain ⟨x, hx⟩ := tips_nonempty r
    have hx' : x ∈ tips l := by rw [h]; exact Finset.mem_union_right _ hx
    exact Finset.disjoint_left.1 hd hx' hx
  ext a
  rw [side, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨⟨B, j⟩, hmem, haB⟩)
    · rw [h]; exact hi
    · obtain ⟨hp, hiB, hB⟩ := Finset.mem_filter.1 hmem
      rw [rankedClusters, Finset.mem_insert, Finset.mem_union] at hp
      rcases hp with hp | hp | hp
      · rw [Prod.mk.injEq] at hp
        exact absurd hp.1 hB
      · exact subset_tips_of_mem_rankedClusters hp haB
      · exact absurd (subset_tips_of_mem_rankedClusters hp hiB)
          fun h => Finset.disjoint_left.1 hd hi h
  · intro ha
    rcases tips_block l with ⟨i0, h0⟩ | ⟨j, -, hj⟩
    · left
      rw [h0, Finset.mem_singleton] at ha hi
      rw [ha, hi]
    · right
      exact ⟨(tips l, j), Finset.mem_filter.2 ⟨mem_rankedClusters_left r hj, hi, hne⟩, ha⟩

theorem side_right {k : ℕ} {l r : OrientedRankedTree ι} (ht : WellFormed (node k l r)) {i : ι}
    (hi : i ∈ tips r) : side (node k l r) i = tips r := by
  obtain ⟨hd, -, -, -, -, -⟩ := ht
  have hne : tips r ≠ tips l ∪ tips r := by
    intro h
    obtain ⟨x, hx⟩ := tips_nonempty l
    have hx' : x ∈ tips r := by rw [h]; exact Finset.mem_union_left _ hx
    exact Finset.disjoint_left.1 hd hx hx'
  ext a
  rw [side, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨⟨B, j⟩, hmem, haB⟩)
    · rw [h]; exact hi
    · obtain ⟨hp, hiB, hB⟩ := Finset.mem_filter.1 hmem
      rw [rankedClusters, Finset.mem_insert, Finset.mem_union] at hp
      rcases hp with hp | hp | hp
      · rw [Prod.mk.injEq] at hp
        exact absurd hp.1 hB
      · exact absurd (subset_tips_of_mem_rankedClusters hp hiB)
          fun h => Finset.disjoint_left.1 hd h hi
      · exact subset_tips_of_mem_rankedClusters hp haB
  · intro ha
    rcases tips_block r with ⟨i0, h0⟩ | ⟨j, -, hj⟩
    · left
      rw [h0, Finset.mem_singleton] at ha hi
      rw [ha, hi]
    · right
      exact ⟨(tips r, j), Finset.mem_filter.2 ⟨mem_rankedClusters_right l hj, hi, hne⟩, ha⟩

theorem eq_of_union_eq {A B A' B' : Finset ι} (hd : Disjoint A B) (hd' : Disjoint A' B')
    (hu : A' ∪ B' = A ∪ B) (hA : A' = A) : B' = B := by
  rw [← Finset.union_sdiff_cancel_left hd', ← Finset.union_sdiff_cancel_left hd, hu, hA]

/-- Two well-formed trees with the same tips and the same interior vertices, with the same ranks,
differ only in the order of children. -/
theorem iso_of_rankedClusters_eq {t t' : OrientedRankedTree ι} (ht : WellFormed t) (ht' : WellFormed t')
    (hT : tips t' = tips t) (hR : rankedClusters t' = rankedClusters t) : Iso t t' := by
  induction t generalizing t' with
  | leaf i =>
    cases t' with
    | leaf j =>
      rw [tips_leaf, tips_leaf, Finset.singleton_inj] at hT
      rw [hT]
      exact Iso.leaf i
    | node k' l' r' =>
      exfalso
      have h := root_mem_rankedClusters k' l' r'
      rw [hR] at h
      simp [rankedClusters] at h
  | node k l r ihl ihr =>
    cases t' with
    | leaf j =>
      exfalso
      have h := root_mem_rankedClusters k l r
      rw [← hR] at h
      simp [rankedClusters] at h
    | node k' l' r' =>
      have h1 : k' ≤ k := by
        have h := root_mem_rankedClusters k' l' r'
        rw [hR] at h
        exact le_of_mem_ranks_node ht (mem_ranks_of_mem_rankedClusters h)
      have h2 : k ≤ k' := by
        have h := root_mem_rankedClusters k l r
        rw [← hR] at h
        exact le_of_mem_ranks_node ht' (mem_ranks_of_mem_rankedClusters h)
      have hk : k' = k := le_antisymm h1 h2
      subst hk
      have hd : Disjoint (tips l) (tips r) := ht.1
      have hd' : Disjoint (tips l') (tips r') := ht'.1
      have hwl : WellFormed l := ht.2.2.2.2.1
      have hwr : WellFormed r := ht.2.2.2.2.2
      have hwl' : WellFormed l' := ht'.2.2.2.2.1
      have hwr' : WellFormed r' := ht'.2.2.2.2.2
      have hu : tips l' ∪ tips r' = tips l ∪ tips r := hT
      obtain ⟨i, hi⟩ := tips_nonempty l'
      have hs : side (node k' l' r') i = side (node k' l r) i := by
        unfold side
        rw [hR, hT]
      rw [side_left ht' hi] at hs
      have hi' : i ∈ tips l ∪ tips r := by
        rw [← hu]
        exact Finset.mem_union_left _ hi
      rcases Finset.mem_union.1 hi' with hil | hir
      · rw [side_left ht hil] at hs
        have hs' : tips r' = tips r := eq_of_union_eq hd hd' hu hs
        have hRl : rankedClusters l' = rankedClusters l := by
          rw [rankedClusters_left_eq ht', rankedClusters_left_eq ht, hR, hs]
        have hRr : rankedClusters r' = rankedClusters r := by
          rw [rankedClusters_right_eq ht', rankedClusters_right_eq ht, hR, hs']
        exact Iso.node k' (ihl hwl hwl' hs hRl) (ihr hwr hwr' hs' hRr)
      · rw [side_right ht hir] at hs
        have hs' : tips r' = tips l :=
          eq_of_union_eq hd.symm hd' (hu.trans (Finset.union_comm _ _)) hs
        have hRl : rankedClusters l' = rankedClusters r := by
          rw [rankedClusters_left_eq ht', rankedClusters_right_eq ht, hR, hs]
        have hRr : rankedClusters r' = rankedClusters l := by
          rw [rankedClusters_right_eq ht', rankedClusters_left_eq ht, hR, hs']
        exact Iso.swap k' (ihl hwl hwr' hs' hRr) (ihr hwr hwl' hs hRl)

/-- For well-formed trees, differing only in the order of children is the same as having the same
tips and the same interior vertices with the same ranks. -/
theorem iso_iff_rankedClusters_eq {t t' : OrientedRankedTree ι} (ht : WellFormed t)
    (ht' : WellFormed t') :
    Iso t t' ↔ tips t' = tips t ∧ rankedClusters t' = rankedClusters t :=
  ⟨fun h => ⟨h.tips_eq, h.rankedClusters_eq⟩, fun h => iso_of_rankedClusters_eq ht ht' h.1 h.2⟩

/-- The number of ranked trees on `n` labelled leaves, counted as sets of interior vertices with
their ranks, which forget the order of children: `n! (n - 1)! / 2 ^ (n - 1)`. -/
theorem ncard_rankedClusters [Fintype ι] (hn : 1 ≤ Fintype.card ι) :
    (rankedClusters '' {t : OrientedRankedTree ι | IsRanked t ∧ tips t = Finset.univ}).ncard
      = (Fintype.card ι).factorial * (Fintype.card ι - 1).factorial / 2 ^ (Fintype.card ι - 1) := by
  rw [← ncard_isoClasses hn]
  let g : Quotient (isoSetoid ι) → Finset (Finset ι × ℕ) :=
    Quotient.lift rankedClusters fun a b (h : Iso a b) => h.rankedClusters_eq.symm
  have himg : rankedClusters '' {t : OrientedRankedTree ι | IsRanked t ∧ tips t = Finset.univ}
      = g '' (Quotient.mk (isoSetoid ι) '' {t : OrientedRankedTree ι | IsRanked t ∧ tips t = Finset.univ}) := by
    rw [Set.image_image]
    rfl
  rw [himg]
  refine Set.InjOn.ncard_image ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have hab' : rankedClusters a = rankedClusters b := hab
  exact mk_eq_mk_iff.2 (iso_of_rankedClusters_eq ha.1.1 hb.1.1 (by rw [ha.2, hb.2]) hab'.symm)

end OrientedRankedTree

/-! ### Swapping children of a time-tree and its ranked tree -/

namespace OrientedTimeTree

variable {ι : Type*} [DecidableEq ι]

theorem Iso.nodeHeights_eq {t t' : OrientedTimeTree ι} (h : Iso t t') :
    nodeHeights t' = nodeHeights t := by
  induction h with
  | leaf i s => rfl
  | node k _ _ ihl ihr => simp only [nodeHeights, ihl, ihr]
  | swap k _ _ ihl ihr => simp only [nodeHeights, ihl, ihr]; rw [Finset.union_comm]

theorem Iso.nodeClusters_eq {t t' : OrientedTimeTree ι} (h : Iso t t') :
    nodeClusters t' = nodeClusters t := by
  induction h with
  | leaf i s => rfl
  | node k hl hr ihl ihr => simp only [nodeClusters, ihl, ihr, hl.tips_eq, hr.tips_eq]
  | swap k hl hr ihl ihr =>
    simp only [nodeClusters, ihl, ihr, hl.tips_eq, hr.tips_eq]
    rw [Finset.union_comm (tips _), Finset.union_comm (nodeClusters _)]

theorem Iso.distinctHeights {t t' : OrientedTimeTree ι} (h : Iso t t') (hd : DistinctHeights t) :
    DistinctHeights t' := by
  induction h with
  | leaf i s => exact hd
  | node k hl hr ihl ihr =>
    obtain ⟨h1, h2, h3, dl, dr⟩ := hd
    exact ⟨by rw [hl.nodeHeights_eq]; exact h1, by rw [hr.nodeHeights_eq]; exact h2,
      by rw [hl.nodeHeights_eq, hr.nodeHeights_eq]; exact h3, ihl dl, ihr dr⟩
  | swap k hl hr ihl ihr =>
    obtain ⟨h1, h2, h3, dl, dr⟩ := hd
    exact ⟨by rw [hr.nodeHeights_eq]; exact h2, by rw [hl.nodeHeights_eq]; exact h1,
      by rw [hl.nodeHeights_eq, hr.nodeHeights_eq]; exact h3.symm, ihr dr, ihl dl⟩

theorem Iso.rankWith (S : Finset ℝ) {t t' : OrientedTimeTree ι} (h : Iso t t') :
    OrientedRankedTree.Iso (rankWith S t) (rankWith S t') := by
  induction h with
  | leaf i s => exact OrientedRankedTree.Iso.leaf i
  | node k _ _ ihl ihr => exact OrientedRankedTree.Iso.node _ ihl ihr
  | swap k _ _ ihl ihr => exact OrientedRankedTree.Iso.swap _ ihl ihr

/-- Swapping children of a time-tree swaps children of its ranked tree. -/
theorem Iso.toRanked {t t' : OrientedTimeTree ι} (h : Iso t t') :
    OrientedRankedTree.Iso (toRanked t) (toRanked t') := by
  unfold OrientedTimeTree.toRanked
  rw [h.nodeHeights_eq]
  exact h.rankWith _

end OrientedTimeTree

end PhyloLean
