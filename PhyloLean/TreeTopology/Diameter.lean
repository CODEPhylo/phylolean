import PhyloLean.TreeTopology.SPR

/-!
# Diameter bounds for the NNI and SPR graphs

Two rooted topologies on the same `n ≥ 2` tips are joined by at most `n - 2` subtree prune and
regrafts, and by at most `(n - 1)(n - 2)` nearest neighbour interchanges.

The proof is by induction on `n`, removing one tip of a cherry of the target. Let `(y, x)` be a
cherry of the target `T'`, and `U'` the target with the cherry replaced by the tip `y`. In the
source `T`, prune the tip `x` and graft it beside `y`: one SPR, or at most `2 (n - 2)` NNIs (move
`x` up to the root, one NNI per vertex passed, and down again beside `y`). Both trees now have the
cherry `(y, x)`; replacing it by `y` gives two topologies on `n - 1` tips, joined by induction,
and the moves that join them act unchanged on the trees with the cherry in place of `y`
(`Shape.subst`).

| Object | Meaning |
|---|---|
| `TreeTopology.Within R k T T'` | `T'` is reached from `T` in at most `k` steps of `R` |
| `Shape.subst y t s` | `s` with every leaf `y` replaced by the shape `t` |
| `Shape.SWithin M k s s'` | `s'` is reached from `s` by swaps of children and at most `k` steps of `M` |

| Theorem | Statement |
|---|---|
| `Shape.exists_cherry` | a well-formed shape with at least two tips is a shape `U'` with one tip `y` replaced by a cherry `(y, x)` |
| `Shape.sWithin_rot_pruneToRoot` | a tip `x` moves to the root in as many rotations as the rest has interior vertices |
| `spr_diameter` | **two rooted topologies on the same `n` tips are joined by at most `n - 2` SPRs** |
| `nni_diameter` | **two rooted topologies on the same `n` tips are joined by at most `(n - 1)(n - 2)` NNIs** |

The SPR bound is the classical one; the rooted SPR diameter is `n - Θ(√n)`. The NNI bound is
quadratic; the rooted NNI diameter is of order `n log n`, which is not proved here.
-/

open Finset

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [DecidableEq ι]

/-! ### Paths of bounded length between topologies -/

namespace TreeTopology

/-- `T'` is reached from `T` in at most `k` steps of `R`. -/
inductive Within (R : TreeTopology ι → TreeTopology ι → Prop) :
    ℕ → TreeTopology ι → TreeTopology ι → Prop
  | refl (k : ℕ) (T : TreeTopology ι) : Within R k T T
  | step {k : ℕ} {T U T' : TreeTopology ι} : R T U → Within R k U T' → Within R (k + 1) T T'

theorem Within.mono {R : TreeTopology ι → TreeTopology ι → Prop} {k m : ℕ}
    {T T' : TreeTopology ι} (h : Within R k T T') (hkm : k ≤ m) : Within R m T T' := by
  induction h generalizing m with
  | refl => exact .refl _ _
  | step h _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .step h (ih (by omega))

/-- A path of bounded length is a path. -/
theorem Within.eqvGen {R : TreeTopology ι → TreeTopology ι → Prop} {k : ℕ}
    {T T' : TreeTopology ι} (h : Within R k T T') : Relation.EqvGen R T T' := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .trans _ _ _ (.rel _ _ h) ih

end TreeTopology

namespace Shape

/-! ### Substituting a shape for a leaf -/

/-- `s` with every leaf `y` replaced by `t`. -/
def subst (y : ι) (t : Shape ι) : Shape ι → Shape ι
  | leaf i => if i = y then t else leaf i
  | node l r => node (subst y t l) (subst y t r)

theorem subst_of_notMem {y : ι} (t : Shape ι) : ∀ {s : Shape ι}, y ∉ tips s → subst y t s = s
  | leaf i, h => by
    have : i ≠ y := fun e => h (by simp [tips, e])
    simp [subst, this]
  | node l r, h => by
    simp only [tips, mem_union, not_or] at h
    simp only [subst, subst_of_notMem t h.1, subst_of_notMem t h.2]

theorem prune_subst (y : ι) (t : Shape ι) {P s r : Shape ι} (h : Prune P s r) :
    Prune (subst y t P) (subst y t s) (subst y t r) := by
  induction h with
  | here_left R => exact .here_left _
  | here_right R => exact .here_right _
  | left r _ ih => exact .left _ ih
  | right l _ ih => exact .right _ ih

theorem graft_subst (y : ι) (t : Shape ι) {P r s : Shape ι} (h : Graft P r s) :
    Graft (subst y t P) (subst y t r) (subst y t s) := by
  induction h with
  | here R => exact .here _
  | left r _ ih => exact .left _ ih
  | right l _ ih => exact .right _ ih

theorem spr_subst (y : ι) (t : Shape ι) {s u : Shape ι} (h : SPR s u) :
    SPR (subst y t s) (subst y t u) := by
  obtain ⟨P, r, hp, hg⟩ := h
  exact ⟨subst y t P, subst y t r, prune_subst y t hp, graft_subst y t hg⟩

theorem rot_subst (y : ι) (t : Shape ι) {s u : Shape ι} (h : RotStep s u) :
    RotStep (subst y t s) (subst y t u) := by
  induction h with
  | rotate A B C => exact .rotate _ _ _
  | left r _ ih => exact .left _ ih
  | right l _ ih => exact .right _ ih

theorem swap_subst (y : ι) (t : Shape ι) {s u : Shape ι} (h : SwapStep s u) :
    SwapStep (subst y t s) (subst y t u) := by
  induction h with
  | swap A B => exact .swap _ _
  | left r _ ih => exact .left _ ih
  | right l _ ih => exact .right _ ih

theorem SwapStep.symm {s u : Shape ι} (h : SwapStep s u) : SwapStep u s := by
  induction h with
  | swap A B => exact .swap _ _
  | left r _ ih => exact .left _ ih
  | right l _ ih => exact .right _ ih

/-! ### Small facts about shapes -/

theorem leafCount_of_prune {P s r : Shape ι} (h : Prune P s r) :
    leafCount s = leafCount P + leafCount r := by
  induction h with
  | here_left R => rfl
  | here_right R => exact Nat.add_comm _ _
  | left r _ ih => simp only [leafCount, ih]; omega
  | right l _ ih => simp only [leafCount, ih]; omega

theorem tips_nonempty (s : Shape ι) : (tips s).Nonempty := ⟨_, someTip_mem s⟩

theorem card_tips_node {l r : Shape ι} (h : WellFormed (node l r)) :
    (tips (node l r)).card = (tips l).card + (tips r).card :=
  card_union_of_disjoint h.1

theorem two_le_card_tips_node {l r : Shape ι} (h : WellFormed (node l r)) :
    2 ≤ (tips (node l r)).card := by
  rw [card_tips_node h]
  have := (tips_nonempty l).card_pos
  have := (tips_nonempty r).card_pos
  omega

theorem exists_prune_leaf {x : ι} : ∀ {s : Shape ι}, x ∈ tips s → (∀ i, s ≠ leaf i) →
    ∃ r, Prune (leaf x) s r
  | leaf i, _, h => absurd rfl (h i)
  | node l r, hx, _ => by
    rcases mem_union.1 hx with hx | hx
    · cases l with
      | leaf i =>
        obtain rfl : i = x := (mem_singleton.1 hx).symm
        exact ⟨r, .here_left r⟩
      | node a b =>
        obtain ⟨l', hl'⟩ := exists_prune_leaf hx (fun _ h => nomatch h)
        exact ⟨node l' r, .left r hl'⟩
    · cases r with
      | leaf i =>
        obtain rfl : i = x := (mem_singleton.1 hx).symm
        exact ⟨l, .here_right l⟩
      | node a b =>
        obtain ⟨r', hr'⟩ := exists_prune_leaf hx (fun _ h => nomatch h)
        exact ⟨node l r', .right l hr'⟩

/-- Grafting the leaf `x` beside the leaf `y` is substituting the cherry `(y, x)` for `y`. -/
theorem graft_cherry (x y : ι) : ∀ {r : Shape ι}, WellFormed r → y ∈ tips r →
    Graft (leaf x) r (subst y (node (leaf y) (leaf x)) r)
  | leaf i, _, hy => by
    obtain rfl : i = y := (mem_singleton.1 hy).symm
    simp only [subst, ite_true]
    exact .here _
  | node l r, ⟨hd, hl, hr⟩, hy => by
    rcases mem_union.1 hy with hy | hy
    · have : y ∉ tips r := disjoint_left.1 hd hy
      simp only [subst, subst_of_notMem _ this]
      exact .left r (graft_cherry x y hl hy)
    · have : y ∉ tips l := disjoint_right.1 hd hy
      simp only [subst, subst_of_notMem _ this]
      exact .right l (graft_cherry x y hr hy)

/-- **A well-formed shape with at least two tips has a cherry**: it is a well-formed shape `U'`
with one tip `y` replaced by a cherry `(y, x)`. -/
theorem exists_cherry : ∀ {s : Shape ι}, WellFormed s → 2 ≤ (tips s).card →
    ∃ x y U', s = subst y (node (leaf y) (leaf x)) U' ∧ WellFormed U' ∧ y ∈ tips U' ∧
      x ∉ tips U' ∧ tips s = insert x (tips U')
  | leaf i, _, h => by simp [tips] at h
  | node (leaf a) (leaf b), ⟨hd, _, _⟩, _ => by
    have hab : b ∉ ({a} : Finset ι) := disjoint_right.1 hd (mem_singleton_self b)
    refine ⟨b, a, leaf a, by simp [subst], trivial, mem_singleton_self a, hab, ?_⟩
    simp only [tips]
    rw [union_comm]
    rfl
  | node (node l₁ l₂) r, ⟨hd, hl, hr⟩, _ => by
    obtain ⟨x, y, U, hU, hwU, hy, hx, ht⟩ := exists_cherry hl (two_le_card_tips_node hl)
    have hyr : y ∉ tips r := disjoint_left.1 hd (by rw [ht]; exact mem_insert_of_mem hy)
    have hxr : x ∉ tips r := disjoint_left.1 hd (by rw [ht]; exact mem_insert_self x _)
    refine ⟨x, y, node U r, ?_, ⟨?_, hwU, hr⟩, mem_union_left _ hy, ?_, ?_⟩
    · simp only [subst, ← hU, subst_of_notMem _ hyr]
    · exact disjoint_of_subset_left (by rw [ht]; exact subset_insert x _) hd
    · simp only [tips, mem_union, not_or]; exact ⟨hx, hxr⟩
    · rw [tips, ht, tips, insert_union]
  | node (leaf a) (node r₁ r₂), ⟨hd, hl, hr⟩, _ => by
    obtain ⟨x, y, U, hU, hwU, hy, hx, ht⟩ := exists_cherry hr (two_le_card_tips_node hr)
    have hyl : y ∉ tips (leaf a : Shape ι) :=
      disjoint_right.1 hd (by rw [ht]; exact mem_insert_of_mem hy)
    have hxl : x ∉ tips (leaf a : Shape ι) :=
      disjoint_right.1 hd (by rw [ht]; exact mem_insert_self x _)
    refine ⟨x, y, node (leaf a) U, ?_, ⟨?_, trivial, hwU⟩, mem_union_right _ hy, ?_, ?_⟩
    · rw [hU]
      simp only [subst]
      have : ¬ a = y := fun e => hyl (by simp [tips, e])
      simp [this]
    · exact disjoint_of_subset_right (by rw [ht]; exact subset_insert x _) hd
    · simp only [tips, mem_union, not_or]; exact ⟨hxl, hx⟩
    · rw [tips, ht, union_insert]; rfl

/-! ### Paths of shapes -/

/-- `s'` is reached from `s` by swaps of children, which do not change the topology, and at most
`k` steps of `M`. -/
inductive SWithin (M : Shape ι → Shape ι → Prop) : ℕ → Shape ι → Shape ι → Prop
  | refl (k : ℕ) (s : Shape ι) : SWithin M k s s
  | swap {k : ℕ} {s u s' : Shape ι} : SwapStep s u → SWithin M k u s' → SWithin M k s s'
  | step {k : ℕ} {s u s' : Shape ι} : M s u → SWithin M k u s' → SWithin M (k + 1) s s'

namespace SWithin

variable {M : Shape ι → Shape ι → Prop}

theorem mono {k m : ℕ} {s s' : Shape ι} (h : SWithin M k s s') (hkm : k ≤ m) :
    SWithin M m s s' := by
  induction h generalizing m with
  | refl => exact .refl _ _
  | swap h _ ih => exact .swap h (ih hkm)
  | step h _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .step h (ih (by omega))

theorem trans {k m : ℕ} {a b c : Shape ι} (h₁ : SWithin M k a b) (h₂ : SWithin M m b c) :
    SWithin M (k + m) a c := by
  induction h₁ with
  | refl k s => exact h₂.mono (by omega)
  | swap h _ ih => exact .swap h (ih h₂)
  | step h _ ih =>
    rw [Nat.add_right_comm]
    exact .step h (ih h₂)

/-- A path lifts through a substitution, when the moves do. -/
theorem subst (y : ι) (t : Shape ι)
    (hM : ∀ s u, M s u → M (Shape.subst y t s) (Shape.subst y t u))
    {k : ℕ} {s s' : Shape ι} (h : SWithin M k s s') :
    SWithin M k (Shape.subst y t s) (Shape.subst y t s') := by
  induction h with
  | refl => exact .refl _ _
  | swap h _ ih => exact .swap (swap_subst y t h) ih
  | step h _ ih => exact .step (hM _ _ h) ih

/-- Paths of shapes are paths of topologies. -/
theorem toTopology {R : TreeTopology ι → TreeTopology ι → Prop}
    (hM : ∀ {s u} (hs : WellFormed s), M s u → ∃ hu : WellFormed u,
      R (TreeTopology.ofShape s hs) (TreeTopology.ofShape u hu))
    {k : ℕ} {s s' : Shape ι} (h : SWithin M k s s') (hs : WellFormed s) (hs' : WellFormed s') :
    TreeTopology.Within R k (TreeTopology.ofShape s hs) (TreeTopology.ofShape s' hs') := by
  induction h with
  | refl => exact .refl _ _
  | swap h _ ih =>
    have hu := (wellFormed_iff_of_swap h).1 hs
    have : TreeTopology.ofShape _ hs = TreeTopology.ofShape _ hu :=
      TreeTopology.ext (clusters_eq_of_swap h)
    rw [this]
    exact ih hu hs'
  | step h _ ih =>
    obtain ⟨hu, hR⟩ := hM hs h
    exact .step hR (ih hu hs')

end SWithin

/-- Two well-formed shapes with the same one or two tips differ by swaps only. -/
theorem sWithin_of_card_le_two {M : Shape ι → Shape ι → Prop} {s s' : Shape ι}
    (hs : WellFormed s) (hs' : WellFormed s') (h : tips s = tips s') (hn : (tips s).card ≤ 2) :
    SWithin M 0 s s' := by
  have leaf_of : ∀ {u : Shape ι}, WellFormed u → (tips u).card ≤ 1 → ∃ i, u = leaf i := by
    intro u hu hc
    cases u with
    | leaf i => exact ⟨i, rfl⟩
    | node l r => have := two_le_card_tips_node hu; omega
  cases s with
  | leaf a =>
    obtain ⟨b, rfl⟩ := leaf_of hs' (by rw [← h]; simp [tips])
    obtain rfl : a = b := by simpa [tips] using h
    exact .refl _ _
  | node l r =>
    cases s' with
    | leaf b => have := two_le_card_tips_node hs; rw [h] at this; simp [tips] at this
    | node l' r' =>
      have c := card_tips_node hs
      have c' := card_tips_node hs'
      have pl := (tips_nonempty l).card_pos
      have pr := (tips_nonempty r).card_pos
      have pl' := (tips_nonempty l').card_pos
      have pr' := (tips_nonempty r').card_pos
      have e := congrArg Finset.card h
      obtain ⟨a, rfl⟩ := leaf_of hs.2.1 (by omega)
      obtain ⟨b, rfl⟩ := leaf_of hs.2.2 (by omega)
      obtain ⟨c, rfl⟩ := leaf_of hs'.2.1 (by omega)
      obtain ⟨d, rfl⟩ := leaf_of hs'.2.2 (by omega)
      have hab : a ≠ b := fun e => disjoint_left.1 hs.1 (mem_singleton_self a) (by simp [tips, e])
      have ha : a = c ∨ a = d := by
        have : a ∈ tips (node (leaf c) (leaf d) : Shape ι) := h ▸ (by simp [tips])
        simpa [tips] using this
      have hb : b = c ∨ b = d := by
        have : b ∈ tips (node (leaf c) (leaf d) : Shape ι) := h ▸ (by simp [tips])
        simpa [tips] using this
      rcases ha with rfl | rfl
      · rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact .refl _ _
      · rcases hb with rfl | rfl
        · exact .swap (.swap _ _) (.refl _ _)
        · exact absurd rfl hab

/-- **The induction on the number of tips.** If the moves `M` commute with substitution, and
moving a tip `x` of a tree with `n` tips beside a tip `y` costs at most `c n` moves, then two
well-formed shapes on the same `n` tips are joined in `d n` moves, for any `d` with
`d (n - 1) + c n ≤ d n` from `n = 3` on. -/
theorem sWithin_of_tips_eq {M : Shape ι → Shape ι → Prop}
    (hM : ∀ (y : ι) (t : Shape ι) (s u : Shape ι), M s u → M (subst y t s) (subst y t u))
    (c d : ℕ → ℕ)
    (hmove : ∀ {s r : Shape ι} {x y : ι}, WellFormed s → Prune (leaf x) s r → y ∈ tips r →
      SWithin M (c (tips s).card) s (subst y (node (leaf y) (leaf x)) r))
    (hd : ∀ n, 3 ≤ n → d (n - 1) + c n ≤ d n) :
    ∀ (n : ℕ) {s s' : Shape ι}, WellFormed s → WellFormed s' → tips s = tips s' →
      (tips s).card = n → SWithin M (d n) s s' := by
  intro n
  induction n with
  | zero => intro s s' hs hs' h hn; exact (sWithin_of_card_le_two hs hs' h (by omega)).mono (by omega)
  | succ n ih =>
    intro s s' hs hs' h hn
    by_cases h2 : n + 1 ≤ 2
    · exact (sWithin_of_card_le_two hs hs' h (by omega)).mono (by omega)
    obtain ⟨x, y, U', rfl, hwU, hy, hx, ht⟩ := exists_cherry hs' (by rw [← h]; omega)
    have hxs : x ∈ tips s := by rw [h, ht]; exact mem_insert_self x _
    have hnl : ∀ i, s ≠ leaf i := by
      rintro i rfl
      simp [tips] at hn
      omega
    obtain ⟨r, hp⟩ := exists_prune_leaf hxs hnl
    obtain ⟨-, hwr, hdr⟩ := wellFormed_of_prune hp hs
    have hts := tips_of_prune hp
    have hxr : x ∉ tips r := disjoint_left.1 hdr (mem_singleton_self x)
    have htr : tips r = tips U' := by
      have e : insert x (tips r) = insert x (tips U') := by
        rw [← ht, ← h, hts]; rfl
      ext i
      by_cases hi : i = x
      · subst hi; simp [hxr, hx]
      · have := congrArg (i ∈ ·) e
        simpa [hi] using this
    have hcr : (tips r).card = n := by
      have := card_insert_of_notMem hxr
      rw [show insert x (tips r) = tips s from by rw [hts]; rfl] at this
      omega
    have hIH := (ih hwr hwU htr hcr).subst y (node (leaf y) (leaf x)) (hM _ _)
    have hm := hmove hs hp (htr ▸ hy)
    rw [hn] at hm
    refine (hm.trans hIH).mono ?_
    have := hd (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    omega

/-! ### Moving a tip with rotations -/

/-- A path of rotations inside the left child. -/
theorem SWithin.node_left {k : ℕ} {l l' : Shape ι} (r : Shape ι) (h : SWithin RotStep k l l') :
    SWithin RotStep k (node l r) (node l' r) := by
  induction h with
  | refl => exact .refl _ _
  | swap h _ ih => exact .swap (.left r h) ih
  | step h _ ih => exact .step (.left r h) ih

/-- A path of rotations inside the right child. -/
theorem SWithin.node_right {k : ℕ} (l : Shape ι) {r r' : Shape ι} (h : SWithin RotStep k r r') :
    SWithin RotStep k (node l r) (node l r') := by
  induction h with
  | refl => exact .refl _ _
  | swap h _ ih => exact .swap (.right l h) ih
  | step h _ ih => exact .step (.right l h) ih

/-- A rotation is undone by one rotation and swaps. -/
theorem sWithin_rot_symm {s u : Shape ι} (h : RotStep u s) : SWithin RotStep 1 s u := by
  induction h with
  | rotate A B C =>
    exact .swap (.swap _ _) (.swap (.left _ (.swap _ _)) (.step (.rotate _ _ _)
      (.swap (.swap _ _) (.swap (.left _ (.swap _ _)) (.refl 0 _)))))
  | left r _ ih => exact ih.node_left r
  | right l _ ih => exact ih.node_right l

/-- Paths of rotations and swaps can be reversed. -/
theorem SWithin.symm_rot {k : ℕ} {a b : Shape ι} (h : SWithin RotStep k a b) :
    SWithin RotStep k b a := by
  induction h with
  | refl => exact .refl _ _
  | swap h _ ih => exact ih.trans (.swap h.symm (.refl 0 _))
  | step h _ ih => exact ih.trans (sWithin_rot_symm h)

/-- **A pruned tip moves to the root** in at most as many rotations as the rest has interior
vertices. -/
theorem sWithin_rot_pruneToRoot {x : ι} {s r : Shape ι} (h : Prune (leaf x) s r) :
    SWithin RotStep (leafCount r - 1) s (node r (leaf x)) := by
  induction h with
  | here_left R => exact .swap (.swap _ _) (.refl _ _)
  | here_right R => exact .refl _ _
  | left rr h ih =>
    rename_i l l'
    have h1 := ih.node_left rr
    have h2 : SWithin RotStep 1 (node (node l' (leaf x)) rr) (node (node l' rr) (leaf x)) :=
      .swap (.left _ (.swap _ _)) (.step (.rotate _ _ _) (.swap (.swap _ _) (.refl 0 _)))
    refine (h1.trans h2).mono ?_
    have := leafCount_pos l'
    have := leafCount_pos rr
    simp only [leafCount]
    omega
  | right ll h ih =>
    rename_i rr rr'
    have h1 := ih.node_right ll
    have h2 := sWithin_rot_symm (RotStep.rotate ll rr' (leaf x))
    refine (h1.trans h2).mono ?_
    have := leafCount_pos rr'
    have := leafCount_pos ll
    simp only [leafCount]
    omega

/-- Moving a tip `x` beside the tip `y` costs at most `2 (n - 2)` rotations. -/
theorem sWithin_rot_move {s r : Shape ι} {x y : ι} (hs : WellFormed s) (hp : Prune (leaf x) s r)
    (hy : y ∈ tips r) :
    SWithin RotStep (2 * ((tips s).card - 2)) s (subst y (node (leaf y) (leaf x)) r) := by
  have hwr := (wellFormed_of_prune hp hs).2.1
  have hp' : Prune (leaf x) (subst y (node (leaf y) (leaf x)) r) r :=
    prune_of_graft (graft_cherry x y hwr hy)
  have h := (sWithin_rot_pruneToRoot hp).trans (sWithin_rot_pruneToRoot hp').symm_rot
  refine h.mono ?_
  rw [card_tips hs, leafCount_of_prune hp]
  simp only [leafCount]
  omega

end Shape

/-! ### The diameter bounds -/

open TreeTopology

/-- **Two rooted topologies on the same `n` tips are joined by at most `n - 2` subtree prune and
regrafts.** -/
theorem spr_diameter {T T' : TreeTopology ι} (h : T.tips = T'.tips) :
    Within SPR (T.tips.card - 2) T T' := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  obtain ⟨s', hs', rfl⟩ := exists_shape T'
  rw [tips_ofShape, tips_ofShape] at h
  rw [tips_ofShape]
  have key := Shape.sWithin_of_tips_eq (M := Shape.SPR) (fun y t _ _ h => Shape.spr_subst y t h)
    (fun _ => 1) (fun n => n - 2)
    (fun hs hp hy => .step ⟨_, _, hp, Shape.graft_cherry _ _ (Shape.wellFormed_of_prune hp hs).2.1 hy⟩
      (.refl _ _))
    (fun n hn => by omega) _ hs hs' h rfl
  exact key.toTopology (fun hs h => ⟨Shape.wellFormed_of_spr h hs, _, hs, _, _, rfl, rfl, h⟩) hs hs'

/-- **Two rooted topologies on the same `n` tips are joined by at most `(n - 1)(n - 2)` nearest
neighbour interchanges.** -/
theorem nni_diameter {T T' : TreeTopology ι} (h : T.tips = T'.tips) :
    Within NNI ((T.tips.card - 1) * (T.tips.card - 2)) T T' := by
  obtain ⟨s, hs, rfl⟩ := exists_shape T
  obtain ⟨s', hs', rfl⟩ := exists_shape T'
  rw [tips_ofShape, tips_ofShape] at h
  rw [tips_ofShape]
  have key := Shape.sWithin_of_tips_eq (M := Shape.RotStep) (fun y t _ _ h => Shape.rot_subst y t h)
    (fun n => 2 * (n - 2)) (fun n => (n - 1) * (n - 2))
    (fun hs hp hy => Shape.sWithin_rot_move hs hp hy)
    (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      show (m + 3 - 1 - 1) * (m + 3 - 1 - 2) + 2 * (m + 3 - 2) ≤ (m + 3 - 1) * (m + 3 - 2)
      rw [show m + 3 - 1 - 1 = m + 1 by omega, show m + 3 - 1 - 2 = m by omega,
        show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      exact le_of_eq (by ring))
    _ hs hs' h rfl
  exact key.toTopology (fun hs h => ⟨(Shape.wellFormed_iff_of_rot h).1 hs, _, hs, _, _, rfl, rfl, h⟩)
    hs hs'

end PhyloLean
