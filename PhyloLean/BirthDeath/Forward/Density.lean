import PhyloLean.Cites
import PhyloLean.BirthDeath.Forward.Root

/-!
# The density of the reconstructed tree

The law of the reconstructed tree of the birth-death-sampling process started from one lineage at
height `h`, on outcomes with `m + 1` tips, is given by an explicit density. Write the tree as its
tip heights `s 0, …, s m` from left to right and the gaps `H 0, …, H (m-1)`, the heights of the most
recent common ancestors of neighbouring tips (`Planar`). With respect to the reference measure

  `∏ᵢ (ρ δ₀ + ψ · Leb on (0, ∞))(d sᵢ) · ∏ⱼ Leb(d Hⱼ)`

(an atom `ρ` at the present or density `ψ` in the past for each tip, Lebesgue for each gap), the
density is

  `g(h) · ∏ⱼ λ g(Hⱼ) · ∏ᵢ 1 / g(sᵢ)`

on valid trees (tips below their neighbouring gaps, gaps in `(0, h)`), for any solution `g` of its
equation (`EdgeSolution`): Stadler's closed form when `c₁ > 0`, and Kendall's for `ψ = 0`
(`ExtantOnly`), `λ = μ` included. This is Stadler's density
(2010): an edge from `t` down to `b` has weight `g(t)/g(b)`, a birth `λ`, a tip `ρ / g(0) = 4ρ` at
the present or `ψ` in the past, and the factors of the internal nodes telescope. Relating it to
`Sampling.bdsDens` on labelled trees, by summing over planar orderings and labellings, is left to
the next step.

The proof is by induction on the number of tips. One tip is the one-sample law (`OneSample`). With
more, the root decomposition (`Root`) puts the root at `x` with density `λ g(h)/g(x)` over two
independent subtrees from `x`. Joining at the root (`PlanarVec.cat`) preserves the reference measure
(`map_cat`), the density at the root telescopes (`edgeTreeDens_cat`), and the root is at the highest gap,
which is unique on valid trees (`Valid.existsUnique_rootAt`).

| Object | Meaning |
|---|---|
| `PlanarVec m` | a tree with `m + 1` tips: tip heights and gaps |
| `PlanarVec.Valid h w` | a valid tree below `h` |
| `PlanarVec.cat m k` | two trees joined at a root, `k + 1` tips on the left |
| `Planar.rt m` | the coordinates of an outcome with `m + 1` tips |
| `vecMeasure rho psi m` | the reference measure |
| `edgeTreeDens lam g m h` | the density, for an edge function `g` |
| `bdsTreeDens lam mu psi rho m h` | the density with Stadler's `g` |

| Theorem | Statement |
|---|---|
| `map_cat` | joining at the root preserves the reference measure |
| `edgeTreeDens_cat` | the root edge `λ g(h)/g(x)` times the two subtree densities is the density of the joined tree |
| `EdgeSolution.bdsLaw_tree_zero` | one tip, from the one-sample law |
| `EdgeSolution.bdsLaw_tree_succ` | the inductive step, from the root decomposition |
| `EdgeSolution.bdsLaw_tree` | **the law of the reconstructed tree with `m + 1` tips has density `edgeTreeDens`** |
| `bdsLaw_tree` | the same with Stadler's closed form: density `bdsTreeDens` |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-- The coordinates of a planar tree with `m + 1` tips: `m + 1` tip heights and `m` gaps. -/
abbrev PlanarIdx (m : ℕ) : Type := Fin (m + 1) ⊕ Fin m

/-- A planar tree with `m + 1` tips, as a vector of tip heights and gaps. -/
abbrev PlanarVec (m : ℕ) : Type := PlanarIdx m → ℝ

theorem Fin.prod_split {M : Type*} [CommMonoid M] {n a b : ℕ} (h : a + b = n) (f : Fin n → M) :
    ∏ i, f i = (∏ i : Fin a, f ⟨i, by omega⟩) * ∏ i : Fin b, f ⟨a + i, by omega⟩ := by
  subst h; rw [Fin.prod_univ_add]; rfl

namespace PlanarVec

/-- The height of tip `i`, or `0` past the last tip. -/
def tipH {m : ℕ} (w : PlanarVec m) (i : ℕ) : ℝ := if h : i < m + 1 then w (.inl ⟨i, h⟩) else 0

/-- The height of gap `j`, or `0` past the last gap. -/
def gapH {m : ℕ} (w : PlanarVec m) (j : ℕ) : ℝ := if h : j < m then w (.inr ⟨j, h⟩) else 0

theorem measurable_tipH (m i : ℕ) : Measurable fun w : PlanarVec m => w.tipH i := by
  unfold tipH; split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem measurable_gapH (m j : ℕ) : Measurable fun w : PlanarVec m => w.gapH j := by
  unfold gapH; split
  · exact measurable_pi_apply _
  · exact measurable_const

/-- A valid planar tree of height at most `h`: tips in `[0, h]`, gaps in `(0, h)`, each tip below
its neighbouring gaps, and two equal gaps separated by a higher one (so that every subtree has a
unique root). -/
def Valid {m : ℕ} (h : ℝ) (w : PlanarVec m) : Prop :=
  (∀ i, i < m + 1 → 0 ≤ w.tipH i ∧ w.tipH i ≤ h) ∧ (∀ j, j < m → 0 < w.gapH j ∧ w.gapH j < h) ∧
  (∀ j, j < m → w.tipH j ≤ w.gapH j ∧ w.tipH (j + 1) ≤ w.gapH j) ∧
  (∀ j j', j < j' → j' < m → w.gapH j = w.gapH j' → ∃ k, j < k ∧ k < j' ∧ w.gapH j < w.gapH k)

theorem measurableSet_valid (m : ℕ) : MeasurableSet {p : ℝ × PlanarVec m | Valid p.1 p.2} := by
  have ht : ∀ i, Measurable fun p : ℝ × PlanarVec m => p.2.tipH i :=
    fun i => (measurable_tipH m i).comp measurable_snd
  have hg : ∀ j, Measurable fun p : ℝ × PlanarVec m => p.2.gapH j :=
    fun j => (measurable_gapH m j).comp measurable_snd
  refine measurableSet_setOfPred.2 ?_
  unfold Valid
  refine Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact Measurable.forall fun i => measurable_const.imp
      ((measurable_const.le' (ht i)).and ((ht i).le' measurable_fst))
  · exact Measurable.forall fun j => measurable_const.imp
      ((measurable_const.lt (hg j)).and ((hg j).lt measurable_fst))
  · exact Measurable.forall fun j => measurable_const.imp
      (((ht j).le' (hg j)).and ((ht (j + 1)).le' (hg j)))
  · refine Measurable.forall fun j => Measurable.forall fun j' => measurable_const.imp
      (measurable_const.imp ((measurableSet_setOfPred.1 (measurableSet_eq_fun (hg j) (hg j'))).imp
        (Measurable.exists fun k => measurable_const.and (measurable_const.and ((hg j).lt (hg k))))))

/-- The gaps have a strict maximum at `k`. -/
def RootAt {m : ℕ} (k : ℕ) (w : PlanarVec m) : Prop := ∀ j, j < m → j ≠ k → w.gapH j < w.gapH k

theorem measurableSet_rootAt (m k : ℕ) : MeasurableSet {w : PlanarVec m | RootAt k w} :=
  measurableSet_setOfPred.2 (Measurable.forall fun j => measurable_const.imp
    (measurable_const.imp ((measurable_gapH m j).lt (measurable_gapH m k))))

/-- A valid tree with at least one gap has a unique root. -/
theorem Valid.existsUnique_rootAt {m : ℕ} {h : ℝ} {w : PlanarVec (m + 1)} (hw : Valid h w) :
    ∃! k, k < m + 1 ∧ RootAt k w := by
  obtain ⟨j₀, hj₀, hmax⟩ := (Finset.range (m + 1)).exists_max_image w.gapH ⟨0, by simp⟩
  have hex : ∃ k, k < m + 1 ∧ w.gapH k = w.gapH j₀ := ⟨j₀, Finset.mem_range.1 hj₀, rfl⟩
  classical
  let k := Nat.find hex
  have hk : k < m + 1 ∧ w.gapH k = w.gapH j₀ := Nat.find_spec hex
  have hroot : RootAt k w := by
    intro j hj hjk
    have hle : w.gapH j ≤ w.gapH k := hk.2 ▸ hmax j (Finset.mem_range.2 hj)
    refine lt_of_le_of_ne hle fun heq => ?_
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · exact Nat.find_min hex hlt ⟨hj, heq.trans hk.2⟩
    · obtain ⟨l, hkl, hlj, hlt'⟩ := hw.2.2.2 k j hlt hj heq.symm
      have := hmax l (Finset.mem_range.2 (by omega))
      rw [← hk.2] at this
      linarith
  refine ⟨k, ⟨hk.1, hroot⟩, fun k' ⟨hk', hr'⟩ => ?_⟩
  by_contra hne
  have h1 := hroot k' hk' hne
  have h2 := hr' k hk.1 (Ne.symm hne)
  linarith

/-- Two trees side by side under a root at height `x`: `k + 1` tips on the left, `m - k + 1` on the
right. -/
def cat (m k : ℕ) (p : ℝ × PlanarVec k × PlanarVec (m - k)) : PlanarVec (m + 1)
  | .inl i => if h : (i : ℕ) < k + 1 then p.2.1 (.inl ⟨i, h⟩)
      else p.2.2 (.inl ⟨i - (k + 1), by omega⟩)
  | .inr j => if h : (j : ℕ) < k then p.2.1 (.inr ⟨j, h⟩)
      else if h' : (j : ℕ) = k then p.1 else p.2.2 (.inr ⟨j - k - 1, by omega⟩)

theorem measurable_cat (m k : ℕ) : Measurable (cat m k) := by
  refine measurable_pi_iff.2 fun i => ?_
  rcases i with i | j
  · simp only [cat]; split
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  · simp only [cat]; split
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · split
      · exact measurable_fst
      · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)

theorem tipH_cat {m k : ℕ} (hk : k ≤ m) (p : ℝ × PlanarVec k × PlanarVec (m - k)) (i : ℕ) :
    (cat m k p).tipH i = if i < k + 1 then p.2.1.tipH i else p.2.2.tipH (i - (k + 1)) := by
  unfold tipH
  by_cases hi : i < m + 1 + 1
  · simp only [hi, ↓reduceDIte]
    by_cases hik : i < k + 1
    · simp [cat, hik]
    · simp only [cat, hik, ↓reduceDIte, ↓reduceIte, show i - (k + 1) < m - k + 1 by omega]
  · simp only [hi, ↓reduceDIte]
    have : ¬ i < k + 1 := by omega
    simp [this, show ¬ i - (k + 1) < m - k + 1 by omega]

theorem gapH_cat {m k : ℕ} (hk : k ≤ m) (p : ℝ × PlanarVec k × PlanarVec (m - k)) (j : ℕ) :
    (cat m k p).gapH j = if j < k then p.2.1.gapH j else if j = k then p.1
      else p.2.2.gapH (j - k - 1) := by
  unfold gapH
  by_cases hj : j < m + 1
  · simp only [hj, ↓reduceDIte]
    by_cases hjk : j < k
    · simp [cat, hjk]
    · by_cases hjk' : j = k
      · simp [cat, hjk']
      · simp only [cat, hjk, hjk', ↓reduceDIte, ↓reduceIte, show j - k - 1 < m - k by omega]
  · simp only [hj, ↓reduceDIte]
    have h1 : ¬ j < k := by omega
    have h2 : ¬ j = k := by omega
    simp [h1, h2, show ¬ j - k - 1 < m - k by omega]

section CatViews

variable {m k : ℕ} (hk : k ≤ m) (x : ℝ) (z1 : PlanarVec k) (z2 : PlanarVec (m - k))
include hk

theorem tipH_cat_left {i : ℕ} (hi : i < k + 1) : (cat m k (x, z1, z2)).tipH i = z1.tipH i := by
  rw [tipH_cat hk]; simp [hi]

theorem tipH_cat_right (i : ℕ) : (cat m k (x, z1, z2)).tipH (k + 1 + i) = z2.tipH i := by
  rw [tipH_cat hk]; simp only [show ¬ k + 1 + i < k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem gapH_cat_left {j : ℕ} (hj : j < k) : (cat m k (x, z1, z2)).gapH j = z1.gapH j := by
  rw [gapH_cat hk]; simp [hj]

theorem gapH_cat_root : (cat m k (x, z1, z2)).gapH k = x := by
  rw [gapH_cat hk]; simp

theorem gapH_cat_right (j : ℕ) : (cat m k (x, z1, z2)).gapH (k + 1 + j) = z2.gapH j := by
  rw [gapH_cat hk]
  simp only [show ¬ k + 1 + j < k by omega, show k + 1 + j ≠ k by omega, ↓reduceIte]
  congr 1; omega

theorem prod_cat_inr {M : Type*} [CommMonoid M] (F : ℝ → M) :
    ∏ j : Fin (m + 1), F (cat m k (x, z1, z2) (.inr j))
      = (∏ j : Fin k, F (z1 (.inr j))) * (F x * ∏ j : Fin (m - k), F (z2 (.inr j))) := by
  rw [Fin.prod_split (show k + (m - k + 1) = m + 1 by omega), Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_)
    (congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ => ?_))
  · simp [cat, j.isLt]
  · simp [cat]
  · simp only [cat, Fin.val_succ, show ¬ k + ((j : ℕ) + 1) < k by omega,
      show ¬ k + ((j : ℕ) + 1) = k by omega, ↓reduceDIte]
    exact congrArg F (congrArg z2 (congrArg Sum.inr (Fin.ext (by simp))))

theorem prod_cat_inl {M : Type*} [CommMonoid M] (F : ℝ → M) :
    ∏ i : Fin (m + 1 + 1), F (cat m k (x, z1, z2) (.inl i))
      = (∏ i : Fin (k + 1), F (z1 (.inl i))) * ∏ i : Fin (m - k + 1), F (z2 (.inl i)) := by
  rw [Fin.prod_split (show (k + 1) + (m - k + 1) = m + 1 + 1 by omega)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun i _ => ?_)
  · simp [cat, i.isLt]
  · simp only [cat, show ¬ k + 1 + (i : ℕ) < k + 1 by omega, ↓reduceDIte]
    exact congrArg F (congrArg z2 (congrArg Sum.inl (Fin.ext (by simp))))

end CatViews

/-- Two valid trees below `x`, joined at `x < h`, give a valid tree with its root at `k`. -/
theorem valid_cat {m k : ℕ} (hk : k ≤ m) {h x : ℝ} {z1 : PlanarVec k} {z2 : PlanarVec (m - k)}
    (hx : x ∈ Ioo 0 h) (h1 : Valid x z1) (h2 : Valid x z2) :
    Valid h (cat m k (x, z1, z2)) ∧ RootAt k (cat m k (x, z1, z2)) := by
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  have T1 := fun {i} (hi : i < k + 1) => tipH_cat_left hk x z1 z2 hi
  have T2 := tipH_cat_right hk x z1 z2
  have G1 := fun {j} (hj : j < k) => gapH_cat_left hk x z1 z2 hj
  have Gk := gapH_cat_root hk x z1 z2
  have G2 := gapH_cat_right hk x z1 z2
  refine ⟨⟨fun i hi => ?_, fun j hj => ?_, fun j hj => ?_, fun j j' hjj' hj' heq => ?_⟩, ?_⟩
  · by_cases hik : i < k + 1
    · rw [T1 hik]; have := a1 i hik; exact ⟨this.1, this.2.trans hx.2.le⟩
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hik)
      rw [T2]; have := a2 i' (by omega); exact ⟨this.1, this.2.trans hx.2.le⟩
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · rw [G1 hjk]; have := b1 j hjk; exact ⟨this.1, this.2.trans hx.2⟩
    · rw [Gk]; exact hx
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hjk)
      rw [G2]; have := b2 j' (by omega); exact ⟨this.1, this.2.trans hx.2⟩
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · rw [G1 hjk, T1 (by omega : j < k + 1), T1 (by omega : j + 1 < k + 1)]; exact c1 j hjk
    · have e := T2 0
      simp only [Nat.add_zero] at e
      rw [Gk, T1 (Nat.lt_succ_self _), e]
      exact ⟨(a1 j (by omega)).2, (a2 0 (by omega)).2⟩
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hjk)
      rw [G2, T2, show k + 1 + j' + 1 = k + 1 + (j' + 1) by ring, T2]; exact c2 j' (by omega)
  · rcases lt_trichotomy j' k with hjk' | rfl | hjk'
    · rw [G1 (hjj'.trans hjk'), G1 hjk'] at heq
      obtain ⟨l, hl1, hl2, hl3⟩ := d1 j j' hjj' hjk' heq
      refine ⟨l, hl1, hl2, ?_⟩
      rw [G1 (hjj'.trans hjk'), G1 (hl2.trans hjk')]; exact hl3
    · rw [G1 hjj', Gk] at heq; exact absurd heq (b1 j hjj').2.ne
    · rcases lt_trichotomy j k with hjk | rfl | hjk
      · refine ⟨k, hjk, hjk', ?_⟩; rw [G1 hjk, Gk]; exact (b1 j hjk).2
      · obtain ⟨j'', rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hjk')
        rw [Gk, G2] at heq; exact absurd heq.symm (b2 j'' (by omega)).2.ne
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hjk)
        obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hjk')
        rw [G2, G2] at heq
        obtain ⟨l, hl1, hl2, hl3⟩ := d2 i i' (by omega) (by omega) heq
        refine ⟨k + 1 + l, by omega, by omega, ?_⟩
        rw [G2, G2]; exact hl3
  · intro j hj hjk
    rw [Gk]
    rcases lt_or_gt_of_ne hjk with hjk | hjk
    · rw [G1 hjk]; exact (b1 j hjk).2
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hjk)
      rw [G2]; exact (b2 j' (by omega)).2

/-- Conversely, a valid tree with its root at `k` splits into two valid trees below the root. -/
theorem of_valid_cat {m k : ℕ} (hk : k ≤ m) {h x : ℝ} {z1 : PlanarVec k} {z2 : PlanarVec (m - k)}
    (hv : Valid h (cat m k (x, z1, z2))) (hr : RootAt k (cat m k (x, z1, z2))) :
    x ∈ Ioo 0 h ∧ Valid x z1 ∧ Valid x z2 := by
  obtain ⟨a, b, c, d⟩ := hv
  have T1 := fun {i} (hi : i < k + 1) => tipH_cat_left hk x z1 z2 hi
  have T2 := tipH_cat_right hk x z1 z2
  have G1 := fun {j} (hj : j < k) => gapH_cat_left hk x z1 z2 hj
  have Gk := gapH_cat_root hk x z1 z2
  have G2 := gapH_cat_right hk x z1 z2
  set w := cat m k (x, z1, z2)
  have hle : ∀ j, j < m + 1 → w.gapH j ≤ x := fun j hj => by
    rw [← Gk]
    by_cases hjk : j = k
    · rw [hjk]
    · exact (hr j hj hjk).le
  refine ⟨Gk ▸ b k (by omega), ⟨fun i hi => ?_, fun j hj => ?_, fun j hj => ?_,
    fun j j' hjj' hj' heq => ?_⟩, ⟨fun i hi => ?_, fun j hj => ?_, fun j hj => ?_,
    fun j j' hjj' hj' heq => ?_⟩⟩
  · rw [← T1 hi]
    exact ⟨(a i (by omega)).1, ((c i (by omega)).1).trans (hle i (by omega))⟩
  · rw [← G1 hj]
    exact ⟨(b j (by omega)).1, Gk ▸ hr j (by omega) (by omega)⟩
  · rw [← G1 hj, ← T1 (by omega : j < k + 1), ← T1 (by omega : j + 1 < k + 1)]
    exact c j (by omega)
  · rw [← G1 (hjj'.trans hj'), ← G1 hj'] at heq
    obtain ⟨l, hl1, hl2, hl3⟩ := d j j' hjj' (by omega) heq
    refine ⟨l, hl1, hl2, ?_⟩
    rw [← G1 (hjj'.trans hj'), ← G1 (hl2.trans hj')]; exact hl3
  · rw [← T2]
    refine ⟨(a (k + 1 + i) (by omega)).1, ?_⟩
    have := (c (k + i) (by omega)).2
    rw [show k + i + 1 = k + 1 + i by ring] at this
    exact this.trans (hle _ (by omega))
  · rw [← G2]
    exact ⟨(b _ (by omega)).1, Gk ▸ hr _ (by omega) (by omega)⟩
  · rw [← G2, ← T2, show j + 1 = j + 1 by rfl, ← T2, show k + 1 + (j + 1) = k + 1 + j + 1 by ring]
    exact c _ (by omega)
  · rw [← G2, ← G2] at heq
    obtain ⟨l, hl1, hl2, hl3⟩ := d _ _ (by omega : k + 1 + j < k + 1 + j') (by omega) heq
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ l by omega)
    refine ⟨l', by omega, by omega, ?_⟩
    rw [← G2, ← G2]; exact hl3

end PlanarVec

namespace Planar

/-- The coordinates of a planar tree with `m + 1` tips. -/
def rt (m : ℕ) (a : Planar) : PlanarVec m
  | .inl i => a.2.1 i
  | .inr j => a.2.2 j

theorem measurable_rt (m : ℕ) : Measurable (rt m) := by
  refine measurable_pi_iff.2 fun i => ?_
  rcases i with i | j
  · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)

theorem rt_join {m k : ℕ} (x : ℝ) {a b : Planar} (ha : a.count = k + 1)
    (hb : b.count = m - k + 1) :
    rt (m + 1) (join x a b) = PlanarVec.cat m k (x, rt k a, rt (m - k) b) := by
  have ha0 : a.1 ≠ 0 := by simp only [count] at ha; omega
  have hb0 : b.1 ≠ 0 := by simp only [count] at hb; omega
  have ha' : a.1 = k + 1 := ha
  funext i
  rcases i with i | j
  · simp only [rt, join, ha0, hb0, ↓reduceIte, PlanarVec.cat]
    simp only [ha']
    split <;> rfl
  · simp only [rt, join, ha0, hb0, ↓reduceIte, PlanarVec.cat]
    simp only [ha']
    by_cases h1 : (j : ℕ) < k
    · simp [h1, show (j : ℕ) + 1 < k + 1 by omega]
    · by_cases h2 : (j : ℕ) = k
      · simp [h2]
      · simp only [h1, h2, ↓reduceDIte, show ¬ (j : ℕ) + 1 < k + 1 by omega,
          show ¬ (j : ℕ) + 1 = k + 1 by omega, ↓reduceIte]
        rw [Nat.sub_sub]

end Planar

/-! ### The reference measure -/

/-- The measure of a tip height: an atom `ρ` at the present and density `ψ` in the past. -/
noncomputable def tipMeasure (rho psi : ℝ) : Measure ℝ :=
  rho.toNNReal • Measure.dirac 0 + psi.toNNReal • volume.restrict (Ioi 0)

instance (rho psi : ℝ) : SigmaFinite (tipMeasure rho psi) := by
  unfold tipMeasure; infer_instance

/-- The measure of each coordinate: `tipMeasure` for the tips, Lebesgue for the gaps. -/
noncomputable def coordMeasure (rho psi : ℝ) (m : ℕ) : PlanarIdx m → Measure ℝ :=
  Sum.elim (fun _ => tipMeasure rho psi) (fun _ => volume)

instance (rho psi : ℝ) (m : ℕ) (i : PlanarIdx m) : SigmaFinite (coordMeasure rho psi m i) := by
  rcases i with i | i <;> (simp only [coordMeasure, Sum.elim_inl, Sum.elim_inr]; infer_instance)

/-- The reference measure on planar trees with `m + 1` tips. -/
noncomputable def vecMeasure (rho psi : ℝ) (m : ℕ) : Measure (PlanarVec m) :=
  Measure.pi (coordMeasure rho psi m)

instance (rho psi : ℝ) (m : ℕ) : SigmaFinite (vecMeasure rho psi m) := by
  unfold vecMeasure; infer_instance

/-- **Joining at the root preserves the reference measure.** -/
theorem map_cat (rho psi : ℝ) {m k : ℕ} (hk : k ≤ m) :
    (volume.prod ((vecMeasure rho psi k).prod (vecMeasure rho psi (m - k)))).map (PlanarVec.cat m k)
      = vecMeasure rho psi (m + 1) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  let s1 : PlanarIdx k → Set ℝ
    | .inl i => s (.inl ⟨i, by omega⟩)
    | .inr j => s (.inr ⟨j, by omega⟩)
  let s2 : PlanarIdx (m - k) → Set ℝ
    | .inl i => s (.inl ⟨k + 1 + i, by omega⟩)
    | .inr j => s (.inr ⟨k + (j + 1), by omega⟩)
  have hpre : PlanarVec.cat m k ⁻¹' univ.pi s
      = s (.inr ⟨k, by omega⟩) ×ˢ (univ.pi s1 ×ˢ univ.pi s2) := by
    ext ⟨x, z1, z2⟩
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro H
      refine ⟨?_, fun i => ?_, fun i => ?_⟩
      · have := H (.inr ⟨k, by omega⟩); simpa [PlanarVec.cat] using this
      · rcases i with i | j
        · have := H (.inl ⟨i, by omega⟩)
          simpa [PlanarVec.cat, show (i : ℕ) < k + 1 from i.isLt, s1] using this
        · have := H (.inr ⟨j, by omega⟩)
          simpa [PlanarVec.cat, show (j : ℕ) < k from j.isLt, s1] using this
      · rcases i with i | j
        · have := H (.inl ⟨k + 1 + i, by omega⟩)
          simp only [PlanarVec.cat, show ¬ k + 1 + (i : ℕ) < k + 1 by omega, ↓reduceDIte] at this
          simpa [s2] using this
        · have := H (.inr ⟨k + (j + 1), by omega⟩)
          simp only [PlanarVec.cat, show ¬ k + ((j : ℕ) + 1) < k by omega,
            show ¬ k + ((j : ℕ) + 1) = k by omega, ↓reduceDIte] at this
          have e : (⟨k + ((j : ℕ) + 1) - k - 1, by omega⟩ : Fin (m - k)) = j := Fin.ext (by simp)
          rw [e] at this
          exact this
    · rintro ⟨hx, h1, h2⟩ i
      rcases i with i | j
      · by_cases hi : (i : ℕ) < k + 1
        · simp only [PlanarVec.cat, hi, ↓reduceDIte]
          exact h1 (.inl ⟨i, hi⟩)
        · simp only [PlanarVec.cat, hi, ↓reduceDIte]
          have := h2 (.inl ⟨i - (k + 1), by omega⟩)
          have e : (⟨k + 1 + (i - (k + 1)), by omega⟩ : Fin (m + 1 + 1)) = i := Fin.ext (by simp; omega)
          simpa [s2, e] using this
      · by_cases hj : (j : ℕ) < k
        · simp only [PlanarVec.cat, hj, ↓reduceDIte]
          exact h1 (.inr ⟨j, hj⟩)
        · by_cases hj' : (j : ℕ) = k
          · have e : j = ⟨k, Nat.lt_succ_of_le hk⟩ := Fin.ext hj'
            subst e
            simpa [PlanarVec.cat] using hx
          · simp only [PlanarVec.cat, hj, hj', ↓reduceDIte]
            have := h2 (.inr ⟨j - k - 1, by omega⟩)
            have e : (⟨k + (j - k - 1 + 1), by omega⟩ : Fin (m + 1)) = j := Fin.ext (by simp; omega)
            simpa [s2, e] using this
  have hT : ∏ i : Fin (m + 1 + 1), tipMeasure rho psi (s (.inl i))
      = (∏ i : Fin (k + 1), tipMeasure rho psi (s (.inl ⟨i, by omega⟩))) *
        ∏ i : Fin (m - k + 1), tipMeasure rho psi (s (.inl ⟨k + 1 + i, by omega⟩)) :=
    Fin.prod_split (show (k + 1) + (m - k + 1) = m + 1 + 1 by omega) _
  have hG : ∏ j : Fin (m + 1), volume (s (.inr j))
      = (∏ j : Fin k, volume (s (.inr ⟨j, by omega⟩))) * (volume (s (.inr ⟨k, by omega⟩)) *
        ∏ j : Fin (m - k), volume (s (.inr ⟨k + (j + 1), by omega⟩))) := by
    rw [Fin.prod_split (show k + (m - k + 1) = m + 1 by omega), Fin.prod_univ_succ]
    rfl
  rw [Measure.map_apply (PlanarVec.measurable_cat m k) (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.prod_prod, vecMeasure, vecMeasure, Measure.pi_pi, Measure.pi_pi,
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [coordMeasure, Sum.elim_inl, Sum.elim_inr]
  rw [hT, hG]
  ring

/-! ### The density -/

/-- The product of the density factors: `g h · ∏ λ g(gap) · ∏ 1 / g(tip)`. -/
noncomputable def edgeTreeProd (lam : ℝ) (g : ℝ → ℝ) (m : ℕ) (p : ℝ × PlanarVec m) : ℝ≥0∞ :=
  ENNReal.ofReal (g p.1) *
    (∏ j : Fin m, ENNReal.ofReal (lam * g (p.2 (.inr j)))) *
    ∏ i : Fin (m + 1), ENNReal.ofReal (1 / g (p.2 (.inl i)))

/-- **The density of the reconstructed tree with `m + 1` tips from a lineage at height `h`**, for an
edge function `g`: `g h · ∏ λ g(gap) · ∏ 1 / g(tip)` on valid trees, with respect to
`vecMeasure`. -/
noncomputable def edgeTreeDens (lam : ℝ) (g : ℝ → ℝ) (m : ℕ) (h : ℝ) (w : PlanarVec m) : ℝ≥0∞ :=
  {p : ℝ × PlanarVec m | PlanarVec.Valid p.1 p.2}.indicator (edgeTreeProd lam g m) (h, w)

theorem measurable_edgeTreeProd {g : ℝ → ℝ} (hg : Measurable g) (lam : ℝ) (m : ℕ) :
    Measurable (edgeTreeProd lam g m) := by
  unfold edgeTreeProd
  refine ((ENNReal.measurable_ofReal.comp (hg.comp measurable_fst)).mul
    (Finset.measurable_prod _ fun j _ => ?_)).mul (Finset.measurable_prod _ fun i _ => ?_)
  · exact ENNReal.measurable_ofReal.comp (measurable_const.mul
      (hg.comp ((measurable_pi_apply _).comp measurable_snd)))
  · exact ENNReal.measurable_ofReal.comp (measurable_const.div
      (hg.comp ((measurable_pi_apply _).comp measurable_snd)))

theorem measurable_edgeTreeDens {g : ℝ → ℝ} (hg : Measurable g) (lam : ℝ) (m : ℕ) :
    Measurable fun p : ℝ × PlanarVec m => edgeTreeDens lam g m p.1 p.2 :=
  (measurable_edgeTreeProd hg lam m).indicator (PlanarVec.measurableSet_valid m)

theorem edgeTreeDens_of_valid {lam : ℝ} {g : ℝ → ℝ} {m : ℕ} {h : ℝ} {w : PlanarVec m}
    (hw : PlanarVec.Valid h w) :
    edgeTreeDens lam g m h w = edgeTreeProd lam g m (h, w) :=
  indicator_of_mem (s := {p : ℝ × PlanarVec m | PlanarVec.Valid p.1 p.2}) hw _

theorem edgeTreeDens_of_not_valid {lam : ℝ} {g : ℝ → ℝ} {m : ℕ} {h : ℝ} {w : PlanarVec m}
    (hw : ¬ PlanarVec.Valid h w) : edgeTreeDens lam g m h w = 0 :=
  indicator_of_notMem (s := {p : ℝ × PlanarVec m | PlanarVec.Valid p.1 p.2}) hw _

/-- **The density at the root**: an edge from `h` down to a root at `x`, of weight
`λ g(h) / g(x)`, over two subtrees from `x`, is the density of the joined tree with its root at
`k`. -/
theorem edgeTreeDens_cat {lam : ℝ} {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ t → 0 < g t)
    (hl : 0 ≤ lam) {m k : ℕ} (hk : k ≤ m) (h x : ℝ)
    (z1 : PlanarVec k) (z2 : PlanarVec (m - k)) :
    (Ioo 0 h).indicator (fun x => ENNReal.ofReal (lam * g h /
        g x)) x *
      (edgeTreeDens lam g k x z1 * edgeTreeDens lam g (m - k) x z2)
      = {w | PlanarVec.RootAt k w}.indicator (edgeTreeDens lam g (m + 1) h)
        (PlanarVec.cat m k (x, z1, z2)) := by
  by_cases H : x ∈ Ioo 0 h ∧ PlanarVec.Valid x z1 ∧ PlanarVec.Valid x z2
  · obtain ⟨hv, hr⟩ := PlanarVec.valid_cat hk H.1 H.2.1 H.2.2
    rw [indicator_of_mem H.1, indicator_of_mem (s := {w | PlanarVec.RootAt k w}) hr,
      edgeTreeDens_of_valid H.2.1, edgeTreeDens_of_valid H.2.2, edgeTreeDens_of_valid hv]
    have hgx : 0 < g x := hg _ H.1.1.le
    have hgh : 0 < g h := hg _ (H.1.1.trans H.1.2).le
    have key : ENNReal.ofReal (lam * g h / g x) *
        ENNReal.ofReal (g x) * ENNReal.ofReal (g x)
        = ENNReal.ofReal (g h) * ENNReal.ofReal (lam * g x) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hgh.le]
      congr 1
      field_simp
    unfold edgeTreeProd
    simp only
    rw [PlanarVec.prod_cat_inr hk x z1 z2 (fun y => ENNReal.ofReal (lam * g y)),
      PlanarVec.prod_cat_inl hk x z1 z2 (fun y => ENNReal.ofReal (1 / g y))]
    generalize ENNReal.ofReal (lam * g h / g x) = A at key ⊢
    generalize ENNReal.ofReal (g x) = B at key ⊢
    generalize ENNReal.ofReal (g h) = C at key ⊢
    generalize ENNReal.ofReal (lam * g x) = D at key ⊢
    calc _ = A * B * B * ((∏ j : Fin k, ENNReal.ofReal (lam * g (z1 (.inr j)))) *
            (∏ i : Fin (k + 1), ENNReal.ofReal (1 / g (z1 (.inl i)))) *
            (∏ j : Fin (m - k), ENNReal.ofReal (lam * g (z2 (.inr j)))) *
            ∏ i : Fin (m - k + 1), ENNReal.ofReal (1 / g (z2 (.inl i)))) := by ring
      _ = _ := by rw [key]; ring
  · have hR : {w | PlanarVec.RootAt k w}.indicator (edgeTreeDens lam g (m + 1) h)
        (PlanarVec.cat m k (x, z1, z2)) = 0 := by
      by_cases hr : PlanarVec.RootAt k (PlanarVec.cat m k (x, z1, z2))
      · rw [indicator_of_mem (s := {w | PlanarVec.RootAt k w}) hr]
        exact edgeTreeDens_of_not_valid fun hv => H (PlanarVec.of_valid_cat hk hv hr)
      · exact indicator_of_notMem (s := {w | PlanarVec.RootAt k w}) hr _
    rw [hR]
    by_cases hx : x ∈ Ioo 0 h
    · rw [indicator_of_mem hx]
      by_cases h1 : PlanarVec.Valid x z1
      · rw [edgeTreeDens_of_not_valid (fun h2 => H ⟨hx, h1, h2⟩)]; simp
      · rw [edgeTreeDens_of_not_valid h1]; simp
    · rw [indicator_of_notMem hx]; simp

/-- Summing over the position of the root. -/
theorem sum_rootAt_edge (lam : ℝ) (g : ℝ → ℝ) (m : ℕ) (h : ℝ) (w : PlanarVec (m + 1)) :
    ∑ k ∈ Finset.range (m + 1), {w | PlanarVec.RootAt k w}.indicator
      (edgeTreeDens lam g (m + 1) h) w = edgeTreeDens lam g (m + 1) h w := by
  by_cases hv : PlanarVec.Valid h w
  · obtain ⟨k, ⟨hk, hr⟩, huniq⟩ := hv.existsUnique_rootAt
    rw [Finset.sum_eq_single k, indicator_of_mem (s := {w | PlanarVec.RootAt k w}) hr]
    · intro b hb hbk
      exact indicator_of_notMem (s := {w | PlanarVec.RootAt b w})
        (fun hr' => hbk (huniq b ⟨Finset.mem_range.1 hb, hr'⟩)) _
    · intro hk'; exact absurd (Finset.mem_range.2 hk) hk'
  · rw [edgeTreeDens_of_not_valid hv]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [indicator_apply_eq_zero]
    exact fun _ => edgeTreeDens_of_not_valid hv

/-! ### One tip -/

/-- The vector of a tree with one tip at height `y`. -/
def PlanarVec.one (y : ℝ) : PlanarVec 0 := fun _ => y

theorem PlanarVec.measurable_one : Measurable PlanarVec.one := measurable_pi_iff.2 fun _ => measurable_id

theorem vecMeasure_zero (rho psi : ℝ) :
    vecMeasure rho psi 0 = (tipMeasure rho psi).map PlanarVec.one := by
  refine Measure.pi_eq fun s hs => ?_
  have hpre : PlanarVec.one ⁻¹' univ.pi s = s (.inl 0) := by
    ext y
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, PlanarVec.one]
    constructor
    · intro H; exact H _
    · intro hy i
      rcases i with i | j
      · rwa [Fin.fin_one_eq_zero i]
      · exact j.elim0
  rw [Measure.map_apply PlanarVec.measurable_one (MeasurableSet.univ_pi hs), hpre,
    Fintype.prod_sum_type, Fin.prod_univ_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rfl

theorem rt_zero (a : Planar) : Planar.rt 0 a = PlanarVec.one (a.2.1 0) := by
  funext i
  rcases i with i | j
  · simp [Planar.rt, PlanarVec.one, Fin.fin_one_eq_zero i]
  · exact j.elim0

theorem valid_one {h y : ℝ} : PlanarVec.Valid h (PlanarVec.one y) ↔ y ∈ Icc 0 h := by
  have : (PlanarVec.one y).tipH 0 = y := by simp [PlanarVec.tipH, PlanarVec.one]
  constructor
  · intro hv; have := hv.1 0 (by omega); rwa [‹(PlanarVec.one y).tipH 0 = y›] at this
  · intro hy
    refine ⟨fun i hi => ?_, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega),
      fun j j' _ hj' => absurd hj' (by omega)⟩
    obtain rfl : i = 0 := by omega
    rw [this]; exact hy

section

variable {lam mu psi rho : ℝ} (hp : BdsParams lam mu psi rho)

omit hp in
theorem edgeTreeDens_one {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ t → 0 ≤ g t) (h y : ℝ) :
    edgeTreeDens lam g 0 h (PlanarVec.one y)
      = (Icc 0 h).indicator (fun y => ENNReal.ofReal (g h / g y)) y := by
  by_cases hy : y ∈ Icc 0 h
  · rw [edgeTreeDens_of_valid (valid_one.2 hy), indicator_of_mem hy, edgeTreeProd]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [Fin.prod_univ_one, ← ENNReal.ofReal_mul (hg h (hy.1.trans hy.2)), mul_one_div]
    rfl
  · rw [edgeTreeDens_of_not_valid (fun hv => hy (valid_one.1 hv)), indicator_of_notMem hy]

theorem measurableSet_count (n : ℕ) : MeasurableSet {a : Planar | a.count = n} :=
  measurable_fst (measurableSet_singleton n)

/-- **The base case**: one tip, by the one-sample law. -/
theorem EdgeSolution.bdsLaw_tree_zero {p₀ g : ℝ → ℝ}
    (sol : EdgeSolution lam mu psi rho p₀ g) (hl : 0 < lam) {h : ℝ} (hh : 0 ≤ h) :
    ((bdsLaw hp h).restrict {a | a.count = 1}).map (Planar.rt 0)
      = (vecMeasure rho psi 0).withDensity (edgeTreeDens lam g 0 h) := by
  ext B hB
  set A := PlanarVec.one ⁻¹' B with hA_def
  have hA : MeasurableSet A := PlanarVec.measurable_one hB
  rw [Measure.map_apply (Planar.measurable_rt 0) hB,
    Measure.restrict_apply (Planar.measurable_rt 0 hB)]
  have hset : Planar.rt 0 ⁻¹' B ∩ {a | a.count = 1} = Planar.oneIn A := by
    ext a
    simp only [mem_inter_iff, mem_preimage, rt_zero, Planar.oneIn, hA_def, mem_ofPred_eq]
    tauto
  have hD : Measurable (edgeTreeDens lam g 0 h) :=
    (measurable_edgeTreeDens sol.measurable_g lam 0).comp (measurable_const.prodMk measurable_id)
  rw [hset, ← bdsOneE, ← ofReal_bdsOne, sol.bdsOne_eq hp hl hA hh,
    withDensity_apply _ hB, vecMeasure_zero, setLIntegral_map hB hD PlanarVec.measurable_one]
  simp_rw [edgeTreeDens_one fun t ht => (sol.g_pos t ht).le]
  rw [← lintegral_indicator hA, tipMeasure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac]
  set F := (Icc 0 h).indicator
    (fun y => ENNReal.ofReal (g h / g y)) with hF
  have hgh : 0 < g h := sol.g_pos _ hh
  have hsplit : edgeOne psi rho g A h = 4 * rho * g h * A.indicator 1 0 +
      ∫ s in (0 : ℝ)..h, g h *
        (A.indicator 1 s * (psi / g s)) := by
    rw [edgeOne, mul_add, intervalIntegral.integral_const_mul]; ring
  have hint : IntegrableOn (fun s => g h *
      (A.indicator 1 s * (psi / g s))) (Ioc 0 h) := by
    obtain ⟨C, hC⟩ := sol.exists_bound_div_g hp (σ := fun s => psi * A.indicator 1 s)
      (Cσ := |psi|) (fun s => by
        rw [abs_mul, abs_of_nonneg (indicator_one_nonneg A s)]
        exact mul_le_of_le_one_right (abs_nonneg _) (indicator_one_le A s)) h
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).1
      (intervalIntegrable_of_bound (C := |g h| * C)
        (measurable_const.mul ((measurable_one.indicator hA).mul
          (measurable_const.div sol.measurable_g))) hh fun s hs => ?_)
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [show g h * (A.indicator 1 s * (psi / g s))
        = g h * (psi * A.indicator 1 s / g s) by ring, abs_mul]
    have := hC s hs
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have hnn : ∀ s ∈ Ioc (0 : ℝ) h, 0 ≤ g h *
      (A.indicator 1 s * (psi / g s)) := fun s hs => by
    have := sol.g_pos _ hs.1.le
    have := indicator_one_nonneg A s
    have := hp.psi_nonneg
    positivity
  rw [hsplit, ENNReal.ofReal_add (by
      have := indicator_one_nonneg A 0; have := hp.rho_nonneg; positivity)
      (intervalIntegral.integral_nonneg hh fun s hs => by
        rcases eq_or_lt_of_le hs.1 with h0 | h0
        · subst h0
          have := sol.g_pos _ (le_refl (0 : ℝ))
          have := indicator_one_nonneg A 0; have := hp.psi_nonneg
          positivity
        · exact hnn s ⟨h0, hs.2⟩),
    intervalIntegral.integral_of_le hh,
    ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
  congr 1
  · rw [ENNReal.smul_def, smul_eq_mul]
    show ENNReal.ofReal _ = ENNReal.ofReal rho * _
    by_cases h0 : (0 : ℝ) ∈ A
    · rw [indicator_of_mem h0, indicator_of_mem h0, hF,
        indicator_of_mem (show (0 : ℝ) ∈ Icc 0 h from ⟨le_rfl, hh⟩),
        ← ENNReal.ofReal_mul hp.rho_nonneg, sol.g_zero]
      congr 1
      simp only [Pi.one_apply]
      field_simp
    · rw [indicator_of_notMem h0, indicator_of_notMem h0]; simp
  · rw [ENNReal.smul_def, smul_eq_mul, show ((psi.toNNReal : ℝ≥0∞)) = ENNReal.ofReal psi from rfl,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Ioc 0 h
    · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ Ioi 0 from hy.1), hF]
      by_cases hyA : y ∈ A
      · rw [indicator_of_mem hyA, indicator_of_mem hyA, indicator_of_mem (Ioc_subset_Icc_self hy),
          ← ENNReal.ofReal_mul hp.psi_nonneg]
        congr 1
        simp only [Pi.one_apply]
        ring
      · rw [indicator_of_notMem hyA, indicator_of_notMem hyA]; simp
    · rw [indicator_of_notMem hy]
      by_cases hy0 : y ∈ Ioi 0
      · rw [indicator_of_mem hy0, hF]
        have : y ∉ Icc 0 h := fun h' => hy ⟨hy0, h'.2⟩
        by_cases hyA : y ∈ A
        · rw [indicator_of_mem hyA, indicator_of_notMem this, mul_zero]
        · rw [indicator_of_notMem hyA, mul_zero]
      · rw [indicator_of_notMem hy0]

/-! ### More tips -/

omit hp in
/-- The outcomes of the two daughters of a birth at `x` giving a tree in `B`, split by the number of
tips on the left. -/
theorem join_preimage_eq {m : ℕ} (B : Set (PlanarVec (m + 1))) (x : ℝ) :
    (fun z : Planar × Planar => Planar.join x z.1 z.2) ⁻¹'
        {a | a.count = m + 2 ∧ Planar.rt (m + 1) a ∈ B} ∩ Planar.both
      = ⋃ k ∈ Finset.range (m + 1), {z : Planar × Planar | z.1.count = k + 1 ∧
          z.2.count = m - k + 1 ∧ PlanarVec.cat m k (x, Planar.rt k z.1, Planar.rt (m - k) z.2) ∈ B} := by
  ext ⟨a, b⟩
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iUnion, Finset.mem_range,
    Planar.both, Planar.count_join]
  constructor
  · rintro ⟨⟨hc, hB⟩, ha, hb⟩
    refine ⟨a.count - 1, by omega, by omega, by omega, ?_⟩
    rw [← Planar.rt_join x (by omega) (by omega)]
    exact hB
  · rintro ⟨k, hk, ha, hb, hB⟩
    refine ⟨⟨by omega, ?_⟩, by omega, by omega⟩
    rw [Planar.rt_join x ha hb]
    exact hB

/-- The two daughters, by their laws with `k + 1` and `m - k + 1` tips. -/
theorem prod_piece_edge {g : ℝ → ℝ} (hg : Measurable g) {m k : ℕ} {x : ℝ}
    {B : Set (PlanarVec (m + 1))} (hB : MeasurableSet B)
    (h1 : ((bdsLaw hp x).restrict {a | a.count = k + 1}).map (Planar.rt k)
      = (vecMeasure rho psi k).withDensity (edgeTreeDens lam g k x))
    (h2 : ((bdsLaw hp x).restrict {a | a.count = m - k + 1}).map (Planar.rt (m - k))
      = (vecMeasure rho psi (m - k)).withDensity (edgeTreeDens lam g (m - k) x)) :
    ((bdsLaw hp x).prod (bdsLaw hp x)) {z : Planar × Planar | z.1.count = k + 1 ∧
        z.2.count = m - k + 1 ∧ PlanarVec.cat m k (x, Planar.rt k z.1, Planar.rt (m - k) z.2) ∈ B}
      = ∫⁻ z, B.indicator 1 (PlanarVec.cat m k (x, z)) *
          (edgeTreeDens lam g k x z.1 * edgeTreeDens lam g (m - k) x z.2)
          ∂((vecMeasure rho psi k).prod (vecMeasure rho psi (m - k))) := by
  set C := {z : PlanarVec k × PlanarVec (m - k) | PlanarVec.cat m k (x, z) ∈ B}
  have hC : MeasurableSet C :=
    ((PlanarVec.measurable_cat m k).comp (measurable_const.prodMk measurable_id)) hB
  have hrr : Measurable (Prod.map (Planar.rt k) (Planar.rt (m - k))) :=
    (Planar.measurable_rt k).prodMap (Planar.measurable_rt (m - k))
  have hset : {z : Planar × Planar | z.1.count = k + 1 ∧ z.2.count = m - k + 1 ∧
      PlanarVec.cat m k (x, Planar.rt k z.1, Planar.rt (m - k) z.2) ∈ B}
      = Prod.map (Planar.rt k) (Planar.rt (m - k)) ⁻¹' C ∩
        ({a | a.count = k + 1} ×ˢ {a | a.count = m - k + 1}) := by
    ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_prod, Prod.map, C]; tauto
  have hD1 : Measurable (edgeTreeDens lam g k x) :=
    (measurable_edgeTreeDens hg lam k).comp (measurable_const.prodMk measurable_id)
  have hD2 : Measurable (edgeTreeDens lam g (m - k) x) :=
    (measurable_edgeTreeDens hg lam (m - k)).comp (measurable_const.prodMk measurable_id)
  rw [hset, ← Measure.restrict_apply (hrr hC), ← Measure.prod_restrict,
    ← Measure.map_apply hrr hC, ← Measure.map_prod_map _ _ (Planar.measurable_rt k)
      (Planar.measurable_rt (m - k)), h1, h2, prod_withDensity hD1 hD2,
    withDensity_apply _ hC, ← lintegral_indicator hC]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ C
  · rw [indicator_of_mem hz, indicator_of_mem (show PlanarVec.cat m k (x, z) ∈ B from hz), Pi.one_apply,
      one_mul]
  · rw [indicator_of_notMem hz, indicator_of_notMem (show PlanarVec.cat m k (x, z) ∉ B from hz), zero_mul]

/-- **The inductive step**: the law with `m + 2` tips, from those with at most `m + 1`, by the root
decomposition. -/
theorem EdgeSolution.bdsLaw_tree_succ {p₀ g : ℝ → ℝ}
    (sol : EdgeSolution lam mu psi rho p₀ g) (hl : 0 < lam) (m : ℕ)
    (IH : ∀ k ≤ m, ∀ x, 0 ≤ x → ((bdsLaw hp x).restrict {a | a.count = k + 1}).map (Planar.rt k)
      = (vecMeasure rho psi k).withDensity (edgeTreeDens lam g k x))
    {h : ℝ} (hh : 0 ≤ h) :
    ((bdsLaw hp h).restrict {a | a.count = m + 1 + 1}).map (Planar.rt (m + 1))
      = (vecMeasure rho psi (m + 1)).withDensity (edgeTreeDens lam g (m + 1) h) := by
  ext B hB
  set S := {a : Planar | a.count = m + 2 ∧ Planar.rt (m + 1) a ∈ B} with hS_def
  have hS : MeasurableSet S := (measurableSet_count _).inter (Planar.measurable_rt _ hB)
  have hS2 : S ⊆ Planar.twoPlus := fun a ha => by
    show 2 ≤ a.count; rw [ha.1]; omega
  rw [Measure.map_apply (Planar.measurable_rt _) hB,
    Measure.restrict_apply (Planar.measurable_rt _ hB),
    show Planar.rt (m + 1) ⁻¹' B ∩ {a | a.count = m + 1 + 1} = S by
      ext a; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, S]; tauto]
  -- the root decomposition, as a lower integral over `(0, h)`
  set w : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (lam * g h / g x) with hw_def
  have hw : Measurable w :=
    ENNReal.measurable_ofReal.comp (measurable_const.div sol.measurable_g)
  have hRm : Measurable (bdsRoot hp S) := (measurable_bdsRootE hp hS).ennreal_toReal
  have hnn : ∀ x ∈ Ioc (0 : ℝ) h,
      0 ≤ lam * g h / g x * bdsRoot hp S x := fun x hx => by
    have := sol.g_pos _ hx.1.le; have := sol.g_pos _ hh
    have := bdsRoot_nonneg hp S x
    positivity
  have hint : IntegrableOn (fun x => lam * g h / g x *
      bdsRoot hp S x) (Ioc 0 h) := by
    obtain ⟨C, hC⟩ := sol.exists_bound_div_g hp
      (σ := fun x => lam * g h * bdsRoot hp S x)
      (Cσ := |lam * g h|) (fun x => by
        rw [abs_mul, abs_of_nonneg (bdsRoot_nonneg hp S x)]
        exact mul_le_of_le_one_right (abs_nonneg _) (bdsRoot_le_one hp S x)) h
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).1
      (intervalIntegrable_of_bound (C := C)
        ((measurable_const.div sol.measurable_g).mul hRm) hh fun x hx => ?_)
    have := hC x hx
    simp only [Pi.mul_apply, Pi.div_apply] at this ⊢
    rwa [show lam * g h / g x * bdsRoot hp S x
      = lam * g h * bdsRoot hp S x / g x by ring]
  rw [← ofReal_bdsProb, sol.bdsLaw_root hp hl hS hS2 hh, intervalIntegral.integral_of_le hh,
    ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
  have e1 : ∫⁻ x in Ioc 0 h, ENNReal.ofReal (lam * g h /
      g x * bdsRoot hp S x)
      = ∫⁻ x, (Ioo 0 h).indicator w x * bdsRootE hp S x := by
    rw [setLIntegral_congr_fun measurableSet_Ioc (fun x hx => by
        rw [ENNReal.ofReal_mul (by
          have := sol.g_pos _ hx.1.le; have := sol.g_pos _ hh; positivity),
          ofReal_bdsRoot]),
      setLIntegral_congr Ioo_ae_eq_Ioc.symm, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioo 0 h
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  rw [e1]
  -- the two daughters
  have hF : ∀ k ≤ m, Measurable fun p : ℝ × PlanarVec k × PlanarVec (m - k) =>
      (Ioo 0 h).indicator w p.1 * (B.indicator 1 (PlanarVec.cat m k p) *
        (edgeTreeDens lam g k p.1 p.2.1 * edgeTreeDens lam g (m - k) p.1 p.2.2)) :=
    fun k _ => ((hw.indicator measurableSet_Ioo).comp measurable_fst).mul
      (((measurable_one.indicator hB).comp (PlanarVec.measurable_cat m k)).mul
        (((measurable_edgeTreeDens sol.measurable_g lam k).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        ((measurable_edgeTreeDens sol.measurable_g lam (m - k)).comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))
  have e2 : ∀ x, (Ioo 0 h).indicator w x * bdsRootE hp S x
      = ∑ k ∈ Finset.range (m + 1), ∫⁻ z, (Ioo 0 h).indicator w x *
        (B.indicator 1 (PlanarVec.cat m k (x, z)) *
          (edgeTreeDens lam g k x z.1 * edgeTreeDens lam g (m - k) x z.2))
        ∂((vecMeasure rho psi k).prod (vecMeasure rho psi (m - k))) := by
    intro x
    by_cases hx : x ∈ Ioo 0 h
    · rw [bdsRootE, join_preimage_eq, measure_biUnion_finset, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ m := by have := Finset.mem_range.1 hk; omega
        rw [prod_piece_edge hp sol.measurable_g hB (IH k hk' x hx.1.le) (IH (m - k) (by omega) x hx.1.le),
          ← lintegral_const_mul]
        exact (((measurable_one.indicator hB).comp ((PlanarVec.measurable_cat m k).comp
          (measurable_const.prodMk measurable_id))).mul
          (((measurable_edgeTreeDens sol.measurable_g lam k).comp
            (measurable_const.prodMk measurable_fst)).mul
          ((measurable_edgeTreeDens sol.measurable_g lam (m - k)).comp
            (measurable_const.prodMk measurable_snd))))
      · intro k _ k' _ hne
        refine Set.disjoint_left.2 fun z h1 h2 => hne ?_
        have := h1.1.symm.trans h2.1
        omega
      · intro k _
        exact ((measurableSet_count _).preimage measurable_fst).inter
          (((measurableSet_count _).preimage measurable_snd).inter
            (((PlanarVec.measurable_cat m k).comp (measurable_const.prodMk
              ((Planar.measurable_rt k).prodMap (Planar.measurable_rt (m - k))))) hB))
    · simp [indicator_of_notMem hx]
  simp_rw [e2]
  rw [lintegral_finsetSum _ fun k hk => (hF k (by
    have := Finset.mem_range.1 hk; omega)).lintegral_prod_right']
  -- Fubini, the density at the root, and joining at the root
  have e3 : ∀ k ∈ Finset.range (m + 1), ∫⁻ x, ∫⁻ z, (Ioo 0 h).indicator w x *
      (B.indicator 1 (PlanarVec.cat m k (x, z)) *
        (edgeTreeDens lam g k x z.1 * edgeTreeDens lam g (m - k) x z.2))
      ∂((vecMeasure rho psi k).prod (vecMeasure rho psi (m - k)))
      = ∫⁻ v, B.indicator 1 v * {v | PlanarVec.RootAt k v}.indicator
          (edgeTreeDens lam g (m + 1) h) v ∂vecMeasure rho psi (m + 1) := by
    intro k hk
    have hk' : k ≤ m := by have := Finset.mem_range.1 hk; omega
    have hG : Measurable fun v : PlanarVec (m + 1) => B.indicator 1 v *
        {v | PlanarVec.RootAt k v}.indicator (edgeTreeDens lam g (m + 1) h) v :=
      (measurable_one.indicator hB).mul
        (((measurable_edgeTreeDens sol.measurable_g lam (m + 1)).comp
          (measurable_const.prodMk measurable_id)).indicator (PlanarVec.measurableSet_rootAt _ k))
    rw [← map_cat rho psi hk', lintegral_map hG (PlanarVec.measurable_cat m k),
      ← lintegral_prod _ (hF k hk').aemeasurable]
    refine lintegral_congr fun p => ?_
    obtain ⟨x, z1, z2⟩ := p
    rw [← edgeTreeDens_cat sol.g_pos hl.le hk' h x z1 z2]
    simp only [hw_def]
    ring
  rw [Finset.sum_congr rfl e3, ← lintegral_finsetSum]
  · rw [withDensity_apply _ hB, ← lintegral_indicator hB]
    refine lintegral_congr fun v => ?_
    rw [← Finset.mul_sum, sum_rootAt_edge]
    by_cases hv : v ∈ B
    · rw [indicator_of_mem hv, indicator_of_mem hv, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hv, indicator_of_notMem hv, zero_mul]
  · intro k _
    exact (measurable_one.indicator hB).mul
      (((measurable_edgeTreeDens sol.measurable_g lam (m + 1)).comp
        (measurable_const.prodMk measurable_id)).indicator (PlanarVec.measurableSet_rootAt _ k))

/-- **The density of the reconstructed tree.** For a lineage at height `h ≥ 0`, the law of its
reconstructed tree with `m + 1` tips, as tip heights and gaps, has density
`g h · ∏ λ g(gap) · ∏ 1 / g(tip)` on valid trees with respect to `vecMeasure`: an atom `ρ` or
density `ψ` for each tip, Lebesgue for each gap. This holds for any solution `g` of its equation. -/
theorem EdgeSolution.bdsLaw_tree {p₀ g : ℝ → ℝ}
    (sol : EdgeSolution lam mu psi rho p₀ g) (hl : 0 < lam) (m : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ((bdsLaw hp h).restrict {a | a.count = m + 1}).map (Planar.rt m)
      = (vecMeasure rho psi m).withDensity (edgeTreeDens lam g m h) := by
  induction m using Nat.strong_induction_on generalizing h with
  | _ m ih =>
    rcases m with _ | m
    · exact sol.bdsLaw_tree_zero hp hl hh
    · exact sol.bdsLaw_tree_succ hp hl m (fun k hk x hx => ih k (by omega) hx) hh

end

/-! ### With Stadler's closed forms -/

/-- The product of the density factors with Stadler's `g`: `g h · ∏ λ g(gap) · ∏ 1 / g(tip)`. -/
noncomputable def bdsTreeProd (lam mu psi rho : ℝ) (m : ℕ) (p : ℝ × PlanarVec m) : ℝ≥0∞ :=
  ENNReal.ofReal (bdsG lam mu psi rho p.1) *
    (∏ j : Fin m, ENNReal.ofReal (lam * bdsG lam mu psi rho (p.2 (.inr j)))) *
    ∏ i : Fin (m + 1), ENNReal.ofReal (1 / bdsG lam mu psi rho (p.2 (.inl i)))

/-- **The density of the reconstructed tree with `m + 1` tips from a lineage at height `h`**, with
Stadler's `g`: `g h · ∏ λ g(gap) · ∏ 1 / g(tip)` on valid trees, with respect to `vecMeasure`. -/
@[cites nee1994
  "the reconstructed process of a birth–death process"]
noncomputable def bdsTreeDens (lam mu psi rho : ℝ) (m : ℕ) (h : ℝ) (w : PlanarVec m) : ℝ≥0∞ :=
  {p : ℝ × PlanarVec m | PlanarVec.Valid p.1 p.2}.indicator (bdsTreeProd lam mu psi rho m) (h, w)

theorem measurable_bdsTreeProd (lam mu psi rho : ℝ) (m : ℕ) :
    Measurable (bdsTreeProd lam mu psi rho m) :=
  measurable_edgeTreeProd measurable_bdsG' lam m

theorem measurable_bdsTreeDens (lam mu psi rho : ℝ) (m : ℕ) :
    Measurable fun p : ℝ × PlanarVec m => bdsTreeDens lam mu psi rho m p.1 p.2 :=
  measurable_edgeTreeDens measurable_bdsG' lam m

theorem bdsTreeDens_of_valid {lam mu psi rho : ℝ} {m : ℕ} {h : ℝ} {w : PlanarVec m} (hw : PlanarVec.Valid h w) :
    bdsTreeDens lam mu psi rho m h w = bdsTreeProd lam mu psi rho m (h, w) :=
  edgeTreeDens_of_valid hw

theorem bdsTreeDens_of_not_valid {lam mu psi rho : ℝ} {m : ℕ} {h : ℝ} {w : PlanarVec m}
    (hw : ¬ PlanarVec.Valid h w) : bdsTreeDens lam mu psi rho m h w = 0 :=
  edgeTreeDens_of_not_valid hw

section

variable {lam mu psi rho : ℝ} (hp : BdsParams lam mu psi rho)

omit hp in
theorem bdsTreeDens_one (h y : ℝ) :
    bdsTreeDens lam mu psi rho 0 h (PlanarVec.one y)
      = (Icc 0 h).indicator (fun y => ENNReal.ofReal (bdsG lam mu psi rho h / bdsG lam mu psi rho y)) y :=
  edgeTreeDens_one (fun t _ => by rw [bdsG]; positivity) h y

/-- **The density of the reconstructed tree**, with Stadler's `g`. For a lineage at height `h ≥ 0`,
the law of its reconstructed tree with `m + 1` tips, as tip heights and gaps, has density
`g h · ∏ λ g(gap) · ∏ 1 / g(tip)` on valid trees with respect to `vecMeasure`: an atom `ρ` or
density `ψ` for each tip, Lebesgue for each gap. -/
@[cites stadler2010 stadler2012
  "the birth–death–sampling model: `p₀`, `g` and the density of the tree with sampling through \
  time"
  "derived here from the forward process; Stadler et al. (2012) is the tree prior in BEAST"
  with PhyloLean.hasDerivAt_bdsP0 PhyloLean.hasDerivAt_bdsG]
theorem bdsLaw_tree (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) (m : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ((bdsLaw hp h).restrict {a | a.count = m + 1}).map (Planar.rt m)
      = (vecMeasure rho psi m).withDensity (bdsTreeDens lam mu psi rho m h) :=
  (edgeSolution_bds hp hl hc1 hc2).bdsLaw_tree hp hl m hh

end

end PhyloLean
