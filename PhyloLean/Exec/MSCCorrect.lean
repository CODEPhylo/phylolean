import PhyloLean.Exec.MSC
import PhyloLean.Exec.DatedCorrect
import PhyloLean.MultiSpecies.GeneTree

/-!
# The program of the multispecies coalescent computes its density

`logMSC S g` (`Exec/MSC.lean`) is, over `ℝ`, the logarithm of `mscDens`
(`MultiSpecies/GeneTree.lean`), the density of the gene tree under the multispecies coalescent with
a constant population size on each branch of the species tree, where every coalescence of the gene
tree is in a branch (`mscFits S g`); elsewhere the density is `0`. The species tree is well formed
(`STree.WF`): positive sizes, each speciation strictly above the bottoms of its daughter branches,
and no gene tip in both daughters. The gene tree is well formed on all the gene tips with distinct
node heights, and its leaves may be at any height. Nothing is assumed of a gene tip that is below no
species, or is sampled below the age of its species: the equality holds there too.

The library writes the density in order of time, one factor `mscStep` for each coalescence; the
program writes it branch by branch. Each factor splits over the branches (`mscStep_eq`), and the
time two lineages are together in a branch splits at each coalescence (`Passes.together_split`), so
the product along the history of the gene tree is a product over the branches (`hist_eq`).

| Object | Meaning |
|---|---|
| `STree.toSpecies`, `STree.WF` | the species tree of the library that `S` stands for, and when it is well formed |
| `STree.InB b U u` | the coalescence of the tips `U` at the height `u` is in the branch `b` |
| `STree.together b G t₀` | the time above `t₀` the pairs of lineages of the gene tree are together in the branch `b` |
| `STree.Passes G 𝒜 T t₀ L` | the gene tree `G` passes through the state `(𝒜, T, t₀)`, the coalescences `L` still to come |

| Theorem | Statement |
|---|---|
| `STree.WF.toSpecies` | `S.toSpecies` is well formed |
| `STree.sum_ind_le_one` | a coalescence is in at most one branch |
| `STree.mscStep_eq` | the density of the next coalescence is its rate `1/N` times the survival of every branch |
| `STree.hist_eq` | the density along the history of a gene tree, branch by branch |
| `HTree.pairTime_eq` | `pairTime` is the time the pairs of lineages are together in the branch |
| `HTree.coalIn_eq` | `coalIn` counts the coalescences in the branch |
| `HTree.mscDens_eq` | **`mscDens S.toSpecies (ages g)` at `g` is `exp (logMSC S g)` when `g` fits in `S`, and `0` otherwise** |
-/

open Finset MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

open HTree (minO minN maxN)

variable {ι : Type} [DecidableEq ι]

/-! ### The species tree -/

/-- The time change of the constant population size `N`; of the size `1` when `N` is not
positive. -/
noncomputable def sizeRate (N : ℝ) : ℝ ≃o ℝ :=
  if h : 0 < N then constRate N h else constRate 1 one_pos

namespace STree

/-- The library's species tree of a species tree given as data, with a constant population size on
each branch (`1` where the size given is not positive). -/
noncomputable def toSpecies : STree ℝ ι → SpeciesTree ι
  | .leaf A b N => .leaf A.toFinset b (sizeRate N)
  | .node h N l r => .node h (sizeRate N) l.toSpecies r.toSpecies

/-- A well-formed species tree: the population sizes are positive, each speciation is strictly above
the bottoms of the branches of its daughters, and the two daughters have no gene tip in common. -/
def WF : STree ℝ ι → Prop
  | .leaf _ _ N => 0 < N
  | .node h N l r =>
    l.bottom < h ∧ r.bottom < h ∧ 0 < N ∧ List.Disjoint l.tips r.tips ∧ l.WF ∧ r.WF

theorem tips_toSpecies : ∀ S : STree ℝ ι, S.toSpecies.tips = S.tips.toFinset
  | .leaf _ _ _ => rfl
  | .node _ _ l r => by
    simp only [toSpecies, SpeciesTree.tips, tips, List.toFinset_append, tips_toSpecies l,
      tips_toSpecies r]

theorem bottom_toSpecies (S : STree ℝ ι) : S.toSpecies.bottom = S.bottom := by
  cases S <;> rfl

theorem disjoint_toFinset {l m : List ι} (h : List.Disjoint l m) :
    Disjoint l.toFinset m.toFinset :=
  Finset.disjoint_left.2 fun _ ha hb => h (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb)

/-- **A well-formed species tree as data is a well-formed species tree of the library.** -/
theorem WF.toSpecies : ∀ {S : STree ℝ ι}, S.WF → S.toSpecies.WellFormed
  | .leaf _ _ _, _ => trivial
  | .node _ _ l r, h => by
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := h
    refine ⟨?_, ?_, ?_, h5.toSpecies, h6.toSpecies⟩
    · rw [bottom_toSpecies]; exact h1
    · rw [bottom_toSpecies]; exact h2
    · rw [tips_toSpecies, tips_toSpecies]; exact disjoint_toFinset h4

/-- A branch of a species tree: the gene tips below it, its bottom, its top and its size. -/
abbrev Branch (ι : Type) : Type := List ι × ℝ × Option ℝ × ℝ

theorem size_pos : ∀ {S : STree ℝ ι}, S.WF → ∀ {top : Option ℝ}, ∀ b ∈ S.branches top, 0 < b.2.2.2
  | .leaf _ _ _, h, top, b, hb => by
    rw [branches, List.mem_singleton] at hb; subst hb; exact h
  | .node _ _ l r, h, top, b, hb => by
    obtain ⟨-, -, h3, -, h5, h6⟩ := h
    rw [branches, List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | hb | hb
    · exact h3
    · exact size_pos h5 b hb
    · exact size_pos h6 b hb

theorem low_le : ∀ (S : STree ℝ ι) {top : Option ℝ}, ∀ b ∈ S.branches top, S.toSpecies.low ≤ b.2.1
  | .leaf _ _ _, top, b, hb => by
    rw [branches, List.mem_singleton] at hb; subst hb; exact le_rfl
  | .node _ _ l r, top, b, hb => by
    rw [branches, List.mem_cons, List.mem_append] at hb
    simp only [STree.toSpecies, SpeciesTree.low]
    rcases hb with rfl | hb | hb
    · exact min_le_left _ _
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (low_le l b hb)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (low_le r b hb)

/-- The branches of a tree hanging from `top` end at or below `top`. -/
theorem top_le : ∀ {S : STree ℝ ι}, S.WF → ∀ {top : ℝ}, S.bottom ≤ top →
    ∀ b ∈ S.branches (some top), ∃ τ, b.2.2.1 = some τ ∧ τ ≤ top
  | .leaf _ _ _, _, top, _, b, hb => by
    rw [branches, List.mem_singleton] at hb; subst hb; exact ⟨top, rfl, le_rfl⟩
  | .node h _ l r, hS, top, ht, b, hb => by
    obtain ⟨h1, h2, -, -, h5, h6⟩ := hS
    have ht' : h ≤ top := ht
    rw [branches, List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | hb | hb
    · exact ⟨top, rfl, le_rfl⟩
    · obtain ⟨τ, e, hτ⟩ := top_le h5 h1.le b hb; exact ⟨τ, e, hτ.trans ht'⟩
    · obtain ⟨τ, e, hτ⟩ := top_le h6 h2.le b hb; exact ⟨τ, e, hτ.trans ht'⟩

theorem subset_tips : ∀ (S : STree ℝ ι) {top : Option ℝ}, ∀ b ∈ S.branches top,
    b.1.toFinset ⊆ S.tips.toFinset
  | .leaf _ _ _, top, b, hb => by
    rw [branches, List.mem_singleton] at hb; subst hb; exact subset_rfl
  | .node _ _ l r, top, b, hb => by
    rw [branches, List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | hb | hb
    · exact subset_rfl
    · rw [tips, List.toFinset_append]
      exact (subset_tips l b hb).trans Finset.subset_union_left
    · rw [tips, List.toFinset_append]
      exact (subset_tips r b hb).trans Finset.subset_union_right

/-! ### A coalescence is in at most one branch -/

/-- A coalescence of the tips `U` at the height `u` is in the branch `b`. -/
def InB (b : Branch ι) (U : Finset ι) (u : ℝ) : Prop :=
  U ⊆ b.1.toFinset ∧ b.2.1 < u ∧ ∀ τ, b.2.2.1 = some τ → u ≤ τ

open Classical in
/-- `1` when the coalescence is in the branch, else `0`. -/
noncomputable def ind (b : Branch ι) (U : Finset ι) (u : ℝ) : ℕ := if InB b U u then 1 else 0

theorem sum_ind_eq_zero {B : List (Branch ι)} {U : Finset ι} {u : ℝ} (h : ∀ b ∈ B, ¬ InB b U u) :
    (B.map fun b => ind b U u).sum = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  exact if_neg (h b hb)

theorem not_inB_of_lt {S : STree ℝ ι} (hS : S.WF) {top : ℝ} (ht : S.bottom ≤ top) {U : Finset ι}
    {u : ℝ} (hu : top < u) : ∀ b ∈ S.branches (some top), ¬ InB b U u := by
  rintro b hb ⟨-, -, h⟩
  obtain ⟨τ, e, hτ⟩ := top_le hS ht b hb
  exact absurd (h τ e) (not_le.2 (hτ.trans_lt hu))

/-- **A coalescence is in at most one branch of a well-formed species tree.** -/
theorem sum_ind_le_one : ∀ {S : STree ℝ ι}, S.WF → ∀ {top : Option ℝ} {U : Finset ι} {u : ℝ},
    U.Nonempty → ((S.branches top).map fun b => ind b U u).sum ≤ 1
  | .leaf _ _ _, _, top, U, u, _ => by
    simp only [branches, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ind]
    split_ifs <;> simp
  | .node h N l r, hS, top, U, u, hU => by
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := hS
    have i1 := sum_ind_le_one h5 (top := some h) (u := u) hU
    have i2 := sum_ind_le_one h6 (top := some h) (u := u) hU
    simp only [branches, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    by_cases hu : h < u
    · rw [sum_ind_eq_zero (not_inB_of_lt h5 h1.le hu), sum_ind_eq_zero (not_inB_of_lt h6 h2.le hu)]
      unfold ind; split_ifs <;> simp
    · have h0 : ind ((tips (node h N l r), h, top, N) : Branch ι) U u = 0 :=
        if_neg fun hb => hu hb.2.1
      rw [h0]
      obtain ⟨a, ha⟩ := hU
      by_cases hl : a ∈ l.tips.toFinset
      · have hr : a ∉ r.tips.toFinset := Finset.disjoint_left.1 (disjoint_toFinset h4) hl
        rw [sum_ind_eq_zero (B := r.branches (some h))
          fun b hb hi => hr (subset_tips r b hb (hi.1 ha))]
        omega
      · rw [sum_ind_eq_zero (B := l.branches (some h))
          fun b hb hi => hl (subset_tips l b hb (hi.1 ha))]
        omega

/-- The rate at which the coalescence happens in the branch: `1 / N` in it, `0` out of it. -/
noncomputable def rt (b : Branch ι) (U : Finset ι) (u : ℝ) : ℝ := ind b U u * b.2.2.2⁻¹

theorem rt_nonneg {B : List (Branch ι)} (hB : ∀ b ∈ B, 0 < b.2.2.2) (U : Finset ι) (u : ℝ) :
    0 ≤ (B.map fun b => rt b U u).sum := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  exact mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (hB b hb).le)

theorem sum_rt_eq_zero {B : List (Branch ι)} {U : Finset ι} {u : ℝ} (h : ∀ b ∈ B, ¬ InB b U u) :
    (B.map fun b => rt b U u).sum = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  rw [rt, ind, if_neg (h b hb)]; simp

/-- When the coalescence is in one branch, of size `N`, its rate is `exp (-log N)`. -/
theorem sum_rt_eq_exp : ∀ {B : List (Branch ι)}, (∀ b ∈ B, 0 < b.2.2.2) → ∀ {U : Finset ι} {u : ℝ},
    (B.map fun b => ind b U u).sum = 1 →
    (B.map fun b => rt b U u).sum
      = Real.exp (-(B.map fun b => (ind b U u : ℝ) * Real.log b.2.2.2).sum)
  | [], _, _, _, h => by simp at h
  | b :: B, hB, U, u, h => by
    have hB' := fun c hc => hB c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons, List.sum_cons] at h ⊢
    by_cases hb : InB b U u
    · have h1 : ind b U u = 1 := if_pos hb
      have h0 : (B.map fun b => ind b U u).sum = 0 := by omega
      have hz : ∀ c ∈ B, ind c U u = 0 := fun c hc =>
        List.sum_eq_zero_iff.1 h0 _ (List.mem_map.2 ⟨c, hc, rfl⟩)
      have e1 : (B.map fun b => rt b U u).sum = 0 := List.sum_eq_zero fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        simp [rt, hz c hc]
      have e2 : (B.map fun b => (ind b U u : ℝ) * Real.log b.2.2.2).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
          simp [hz c hc]
      rw [e1, e2, rt, h1]
      simp [Real.exp_neg, Real.exp_log (hB b List.mem_cons_self)]
    · have h1 : ind b U u = 0 := if_neg hb
      rw [rt, h1, sum_rt_eq_exp hB' (by omega)]
      simp

/-- **The product of the rates of the coalescences `W`**: `∏ N^{-c}` over the branches, `c` the
coalescences in the branch, when each coalescence is in a branch, and `0` otherwise. -/
theorem prod_rt {B : List (Branch ι)} (hB : ∀ b ∈ B, 0 < b.2.2.2) :
    ∀ W : List (Finset ι × ℝ), (∀ w ∈ W, (B.map fun b => ind b w.1 w.2).sum ≤ 1) →
      (B.map fun b => (W.map fun w => ind b w.1 w.2).sum).sum ≤ W.length ∧
      (W.map fun w => (B.map fun b => rt b w.1 w.2).sum).prod
        = if (B.map fun b => (W.map fun w => ind b w.1 w.2).sum).sum = W.length then
            Real.exp (-(B.map fun b =>
              (((W.map fun w => ind b w.1 w.2).sum : ℕ) : ℝ) * Real.log b.2.2.2).sum)
          else 0
  | [], _ => by simp
  | w :: W, hW => by
    obtain ⟨h1, h2⟩ := prod_rt hB W fun v hv => hW v (List.mem_cons_of_mem _ hv)
    have hw := hW w List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons, List.sum_map_add,
      Nat.cast_add, add_mul]
    refine ⟨by omega, ?_⟩
    rw [h2]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hw with h0 | h0
    · have e1 : (B.map fun b => rt b w.1 w.2).sum = 0 := List.sum_eq_zero fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        have := List.sum_eq_zero_iff.1 h0 _ (List.mem_map.2 ⟨c, hc, rfl⟩)
        simp [rt, this]
      rw [e1, zero_mul, if_neg (by omega)]
    · rw [sum_rt_eq_exp hB h0, h0]
      by_cases hc : (B.map fun b => (W.map fun w => ind b w.1 w.2).sum).sum = W.length
      · rw [if_pos hc, if_pos (by omega), ← Real.exp_add, neg_add]
      · rw [if_neg hc, if_neg (by omega), mul_zero]

/-! ### One step of the density, branch by branch -/

section Step

variable [Fintype ι]

theorem minO_some (a b : ℝ) : minO a (some b) = min a b := by
  show minN a b = _
  simp only [minN, ExpLog.ble, min_def, decide_eq_true_eq]

theorem minO_none (a : ℝ) : minO a none = a := rfl

/-- Minus the log of the probability that no pair merges by `σ` in the branch `b`. -/
noncomputable def expo (b : Branch ι) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ σ : ℝ) : ℝ :=
  b.2.2.2⁻¹ * ∑ q ∈ pairsOf (blocksIn 𝒜 b.1.toFinset),
    max (minO σ b.2.2.1 - pairStart T (max t₀ b.2.1) q) 0

theorem survUntil_sizeRate {N : ℝ} (hN : 0 < N) (top : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t : ℝ) : survUntil (sizeRate N) top 𝒜 T t
      = ENNReal.ofReal (Real.exp (-(N⁻¹ * ∑ q ∈ pairsOf 𝒜, max (top - pairStart T t q) 0))) := by
  rw [sizeRate, dif_pos hN, survUntil, Finset.mul_sum]
  congr 3
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [constRate_apply, constRate_apply, ← mul_sub, mul_max_of_nonneg _ _ (inv_nonneg.2 hN.le),
    mul_zero]

/-- **The probability that no pair merges by `σ`, branch by branch.** -/
theorem surv_eq : ∀ {S : STree ℝ ι}, S.WF → ∀ (top : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι)
    (t₀ σ : ℝ), S.toSpecies.surv top 𝒜 T t₀ σ = ENNReal.ofReal
      (Real.exp (-((S.branches (some top)).map fun b => expo b 𝒜 T t₀ σ).sum))
  | .leaf A b N, hS, top, 𝒜, T, t₀, σ => by
    simp only [STree.toSpecies, SpeciesTree.surv, branches, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, expo, minO_some]
    exact survUntil_sizeRate hS _ _ _ _
  | .node h N l r, hS, top, 𝒜, T, t₀, σ => by
    obtain ⟨-, -, hN, -, hl, hr⟩ := hS
    simp only [STree.toSpecies, SpeciesTree.surv, branches, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append]
    rw [surv_eq hl, surv_eq hr, survUntil_sizeRate hN, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add, tips_toSpecies,
      tips_toSpecies, ← List.toFinset_append]
    congr 2
    simp only [expo, minO_some, tips]
    ring

theorem mem_pairsOf_blocksIn {𝒜 : Finset (Finset ι)} {C : Finset ι} {p : Sym2 (Finset ι)} :
    p ∈ pairsOf (blocksIn 𝒜 C) ↔ p ∈ pairsOf 𝒜 ∧ pairUnion p ⊆ C := by
  induction p using Sym2.ind with
  | _ X Y =>
    simp only [mem_pairsOf, isPair_mk_iff, blocksIn, Finset.mem_filter, pairUnion_mk,
      Finset.union_subset_iff]
    tauto

/-- The density of `p` merging at `σ` in the branch `(C, β, top, N)`. -/
theorem branch_step (C : List ι) (β : ℝ) (top : Option ℝ) {N : ℝ} (hN : 0 < N)
    {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ σ : ℝ} {p : Sym2 (Finset ι)} (hp : p ∈ pairsOf 𝒜)
    (hst : ∀ m, pairStart T m p < σ ↔ m < σ) (ht : β < σ → t₀ < σ)
    [Decidable (p ∈ pairsOf (blocksIn 𝒜 C.toFinset) ∧ ∀ τ, top = some τ → σ ≤ τ)] :
    (if p ∈ pairsOf (blocksIn 𝒜 C.toFinset) ∧ ∀ τ, top = some τ → σ ≤ τ then
        varStepDens (sizeRate N) (blocksIn 𝒜 C.toFinset) T (max t₀ β) p σ else 0)
      = ENNReal.ofReal (rt ((C, β, top, N) : Branch ι) (pairUnion p) σ)
        * ENNReal.ofReal (Real.exp (-expo ((C, β, top, N) : Branch ι) 𝒜 T t₀ σ)) := by
  by_cases h : InB ((C, β, top, N) : Branch ι) (pairUnion p) σ
  · obtain ⟨h1, h2, h3⟩ := h
    have hmin : minO σ top = σ := by
      cases top with
      | none => rfl
      | some τ => rw [minO_some]; exact min_eq_left (h3 τ rfl)
    rw [if_pos ⟨mem_pairsOf_blocksIn.2 ⟨hp, h1⟩, h3⟩, sizeRate, dif_pos hN,
      varStepDens_of_isConstRate hN (isConstRate_constRate N hN), stepDens, firstRingDens,
      if_pos ((hst _).2 (max_lt (ht h2) h2)), ENNReal.ofReal_mul (inv_nonneg.2 hN.le),
      rt, ind, if_pos ⟨h1, h2, h3⟩, Nat.cast_one, one_mul, expo]
    simp only [hmin]
    congr 3
    rw [neg_div, div_eq_inv_mul]
  · rw [rt, ind, if_neg h, Nat.cast_zero, zero_mul, ENNReal.ofReal_zero, zero_mul]
    split_ifs with h'
    · have hβ : ¬ β < σ := fun hβ => h ⟨(mem_pairsOf_blocksIn.1 h'.1).2, hβ, h'.2⟩
      rw [sizeRate, dif_pos hN, varStepDens_of_isConstRate hN (isConstRate_constRate N hN),
        stepDens, firstRingDens, if_neg]
      rw [hst]
      exact fun hm => hβ ((le_max_right _ _).trans_lt hm)
    · rfl

theorem node_alg {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : (a = 0 ∧ b = 0) ∨ z = 0) :
    ENNReal.ofReal a * ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (Real.exp (-y))
      + ENNReal.ofReal (Real.exp (-x)) * (ENNReal.ofReal b * ENNReal.ofReal (Real.exp (-y)))
      + ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (Real.exp (-y))
        * (ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-z)))
      = ENNReal.ofReal (c + (a + b)) * ENNReal.ofReal (Real.exp (-(z + (x + y)))) := by
  have e : Real.exp (-(z + (x + y))) = Real.exp (-z) * (Real.exp (-x) * Real.exp (-y)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_add hc (by positivity), ENNReal.ofReal_add ha hb]
  rcases h with ⟨rfl, rfl⟩ | rfl
  · simp only [ENNReal.ofReal_zero]; ring
  · simp only [neg_zero, Real.exp_zero, ENNReal.ofReal_one]; ring

theorem expo_eq_zero (C : List ι) {β : ℝ} (top : Option ℝ) (N : ℝ) (𝒜 : Finset (Finset ι))
    (T : Gen ι) (t₀ : ℝ) {σ : ℝ} (h : σ ≤ β) :
    expo ((C, β, top, N) : Branch ι) 𝒜 T t₀ σ = 0 := by
  rw [expo, Finset.sum_eq_zero, mul_zero]
  intro q _
  refine max_eq_right (sub_nonpos.2 ?_)
  have h1 : minO σ top ≤ σ := by
    cases top with
    | none => exact le_rfl
    | some τ => rw [minO_some]; exact min_le_left _ _
  exact ((h1.trans h).trans (le_max_right _ _)).trans (le_pairStart _ _ _)

/-- **The density of the next coalescence, branch by branch**, below a top. -/
theorem stepUntil_eq : ∀ {S : STree ℝ ι}, S.WF → ∀ {top : ℝ} {𝒜 : Finset (Finset ι)} {T : Gen ι}
    {t₀ σ : ℝ} {p : Sym2 (Finset ι)}, p ∈ pairsOf 𝒜 → (∀ m, pairStart T m p < σ ↔ m < σ) →
    (∀ b ∈ S.branches (some top), b.2.1 < σ → t₀ < σ) →
    S.toSpecies.stepUntil top 𝒜 T t₀ p σ
      = ENNReal.ofReal ((S.branches (some top)).map fun b => rt b (pairUnion p) σ).sum
        * ENNReal.ofReal
          (Real.exp (-((S.branches (some top)).map fun b => expo b 𝒜 T t₀ σ).sum))
  | .leaf A b N, hS, top, 𝒜, T, t₀, σ, p, hp, hst, ht => by
    classical
    have := branch_step A b (some top) hS hp hst (ht (A, b, some top, N) (by simp [branches]))
    simp only [Option.some.injEq, forall_eq'] at this
    simp only [STree.toSpecies, SpeciesTree.stepUntil, branches, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [← this]
  | .node h N l r, hS, top, 𝒜, T, t₀, σ, p, hp, hst, ht => by
    classical
    obtain ⟨h1, h2, hN, -, hl, hr⟩ := hS
    have := branch_step (tips (.node h N l r)) h (some top) hN hp hst
      (ht (tips (.node h N l r), h, some top, N) (by simp [branches]))
    simp only [Option.some.injEq, forall_eq'] at this
    simp only [STree.toSpecies, SpeciesTree.stepUntil, branches, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append]
    rw [tips_toSpecies, tips_toSpecies, ← List.toFinset_append, surv_eq hl, surv_eq hr,
      stepUntil_eq hl hp hst fun b hb => ht b (by simp [branches, hb]),
      stepUntil_eq hr hp hst fun b hb => ht b (by simp [branches, hb]),
      show l.tips ++ r.tips = tips (.node h N l r) from rfl, this]
    refine node_alg (rt_nonneg (size_pos hl) _ _) (rt_nonneg (size_pos hr) _ _)
      (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 hN.le)) ?_
    rcases lt_or_ge h σ with hσ | hσ
    · exact Or.inl ⟨sum_rt_eq_zero (not_inB_of_lt hl h1.le hσ),
        sum_rt_eq_zero (not_inB_of_lt hr h2.le hσ)⟩
    · exact Or.inr (expo_eq_zero _ _ _ _ _ _ hσ)

/-- **The density of the next coalescence, branch by branch**: the rate in the branch the pair is
in, times the probability that no pair of any branch merges before. -/
theorem mscStep_eq {S : STree ℝ ι} (hS : S.WF) {𝒜 : Finset (Finset ι)} {T : Gen ι}
    {t₀ σ : ℝ} {p : Sym2 (Finset ι)} (hp : p ∈ pairsOf 𝒜) (hst : ∀ m, pairStart T m p < σ ↔ m < σ)
    (ht : ∀ b ∈ S.branches none, b.2.1 < σ → t₀ < σ) :
    mscStep S.toSpecies 𝒜 T t₀ p σ
      = ENNReal.ofReal ((S.branches none).map fun b => rt b (pairUnion p) σ).sum
        * ENNReal.ofReal (Real.exp (-((S.branches none).map fun b => expo b 𝒜 T t₀ σ).sum)) := by
  classical
  cases S with
  | leaf A b N =>
    have := branch_step A b none hS hp hst (ht (A, b, none, N) (by simp [branches]))
    simp only [reduceCtorEq, false_imp_iff, implies_true, and_true] at this
    simp only [STree.toSpecies, mscStep, branches, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [← this]
  | node h N l r =>
    obtain ⟨h1, h2, hN, -, hl, hr⟩ := hS
    have := branch_step (tips (.node h N l r)) h none hN hp hst
      (ht (tips (.node h N l r), h, none, N) (by simp [branches]))
    simp only [reduceCtorEq, false_imp_iff, implies_true, and_true] at this
    simp only [STree.toSpecies, mscStep, branches, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append]
    rw [tips_toSpecies, tips_toSpecies, ← List.toFinset_append, surv_eq hl, surv_eq hr,
      stepUntil_eq hl hp hst fun b hb => ht b (by simp [branches, hb]),
      stepUntil_eq hr hp hst fun b hb => ht b (by simp [branches, hb]),
      show l.tips ++ r.tips = tips (.node h N l r) from rfl, this]
    refine node_alg (rt_nonneg (size_pos hl) _ _) (rt_nonneg (size_pos hr) _ _)
      (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 hN.le)) ?_
    rcases lt_or_ge h σ with hσ | hσ
    · exact Or.inl ⟨sum_rt_eq_zero (not_inB_of_lt hl h1.le hσ),
        sum_rt_eq_zero (not_inB_of_lt hr h2.le hσ)⟩
    · exact Or.inr (expo_eq_zero _ _ _ _ _ _ hσ)

end Step

/-! ### The density along a history -/

section History

variable [Fintype ι]

/-- The height at which the lineage of the cluster `X` ends: the lowest height at which a tip of `X`
meets a tip outside. -/
noncomputable def endOf (G : Gen ι) (X : Finset ι) : ℝ :=
  if h : (X ×ˢ Xᶜ).Nonempty then (X ×ˢ Xᶜ).inf' h fun q => G q.1 q.2 else 0

theorem lt_endOf_iff {G : Gen ι} {X : Finset ι} (hne : X.Nonempty) (hu : X ≠ Finset.univ) (x : ℝ) :
    x < endOf G X ↔ ∀ i ∈ X, ∀ j, j ∉ X → x < G i j := by
  have hc : Xᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]; exact hu
  have h : (X ×ˢ Xᶜ).Nonempty := hne.product hc
  rw [endOf, dif_pos h, Finset.lt_inf'_iff]
  constructor
  · intro H i hi j hj
    exact H (i, j) (Finset.mem_product.2 ⟨hi, Finset.mem_compl.2 hj⟩)
  · intro H q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    exact H _ h1 _ (Finset.mem_compl.1 h2)

theorem endOf_le {G : Gen ι} {X : Finset ι} {i j : ι} (hi : i ∈ X) (hj : j ∉ X) :
    endOf G X ≤ G i j := by
  have hm : (i, j) ∈ X ×ˢ Xᶜ := Finset.mem_product.2 ⟨hi, Finset.mem_compl.2 hj⟩
  rw [endOf, dif_pos ⟨_, hm⟩]
  exact Finset.inf'_le (fun q : ι × ι => G q.1 q.2) hm

/-- The height at which the first of two lineages ends. -/
noncomputable def endPair (G : Gen ι) : Sym2 (Finset ι) → ℝ :=
  Sym2.lift ⟨fun X Y => min (endOf G X) (endOf G Y), fun _ _ => min_comm _ _⟩

theorem endPair_mk (G : Gen ι) (X Y : Finset ι) :
    endPair G s(X, Y) = min (endOf G X) (endOf G Y) := rfl

/-- The time, above `t₀`, for which the pairs of lineages of the gene tree `G` are together in the
branch `b`. -/
noncomputable def together (b : Branch ι) (G : Gen ι) (t₀ : ℝ) : ℝ :=
  ∑ q ∈ pairsOf (blocksIn (clustersOfGen G) b.1.toFinset),
    max (minO (endPair G q) b.2.2.1 - pairStart G (max t₀ b.2.1) q) 0

theorem birth_max (T : Gen ι) (X : Finset ι) (a b : ℝ) :
    birth T X (max a b) = max a (birth T X b) :=
  eq_of_forall_ge_iff fun c => by rw [birth_le_iff, max_le_iff, max_le_iff, birth_le_iff, and_assoc]

theorem pairStart_max (T : Gen ι) (a b : ℝ) (q : Sym2 (Finset ι)) :
    pairStart T (max a b) q = max a (pairStart T b q) := by
  induction q using Sym2.ind with
  | _ X Y => rw [pairStart_mk, pairStart_mk, birth_max, birth_max, max_max_max_comm, max_self]

theorem pos_split {H S t σ : ℝ} (h : t ≤ σ) :
    max (H - max t S) 0 = max (min σ H - max t S) 0 + max (H - max σ S) 0 := by
  rcases le_total H σ with h1 | h1
  · rw [min_eq_right h1, max_eq_right (a := H - max σ S), add_zero]
    have := le_max_left σ S
    linarith
  · rw [min_eq_left h1]
    rcases le_total σ S with h2 | h2
    · rw [max_eq_right h2, max_eq_right (h.trans h2), max_eq_right (a := σ - S) (by linarith),
        zero_add]
    · rw [max_eq_left h2, max_eq_left (a := σ - max t S) (sub_nonneg.2 (max_le h h2)),
        max_eq_left (a := H - σ) (by linarith),
        max_eq_left (sub_nonneg.2 ((max_le h h2).trans h1))]
      ring

theorem minO_le (a : ℝ) (top : Option ℝ) : minO a top ≤ a := by
  cases top with
  | none => exact le_rfl
  | some τ => rw [minO_some]; exact min_le_left _ _

/-- The state `(𝒜, T, t₀)` is one the gene tree `G` passes through, with the coalescences `L` still
to come: the matrix agrees with `G` within the blocks, tips in one block have met by `t₀`, and tips
in two blocks meet at a coalescence of `L`; the coalescences of `L` are in order of height. -/
structure Passes (G : Gen ι) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (L : List (Sym2 (Finset ι))) : Prop where
  valid : Valid 𝒜
  within : ∀ Z ∈ 𝒜, ∀ a ∈ Z, ∀ b ∈ Z, T a b = G a b
  met : ∀ Z ∈ 𝒜, ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → G a b ≤ t₀
  cross : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → ∀ a ∈ Z, ∀ b ∈ Z', ∃ p ∈ L, a ∈ pairUnion p ∧
    b ∈ pairUnion p ∧ clusterHeight G (pairUnion p) = G a b
  mono : L.Pairwise fun p q => clusterHeight G (pairUnion p) < clusterHeight G (pairUnion q)

variable {G : Gen ι} {𝒜 : Finset (Finset ι)} {T : Gen ι} {t₀ : ℝ} {L : List (Sym2 (Finset ι))}

/-- A cluster whose tips have all met, and whose lineage has not ended, is a block. -/
theorem Passes.mem_block (h : Passes G 𝒜 T t₀ L) {X : Finset ι} (hX : X.Nonempty)
    (hin : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → ∀ a ∈ Z, ∀ b ∈ Z', a ∈ X → b ∈ X → False)
    (hend : t₀ < endOf G X) : X ∈ 𝒜 := by
  obtain ⟨i, hi⟩ := hX
  obtain ⟨Z, hZ, hiZ⟩ := h.valid.cover i
  have hXZ : X ⊆ Z := fun j hj => by
    obtain ⟨Z', hZ', hjZ'⟩ := h.valid.cover j
    by_contra hjZ
    exact hin Z hZ Z' hZ' (fun e => hjZ (e ▸ hjZ')) i hiZ j hjZ' hi hj
  by_cases hZX : Z ⊆ X
  · rwa [Finset.Subset.antisymm hXZ hZX]
  · obtain ⟨b, hbZ, hbX⟩ := Finset.not_subset.1 hZX
    have h1 := h.met Z hZ i hiZ b hbZ fun e => hbX (e ▸ hi)
    exact absurd ((endOf_le hi hbX).trans h1) (not_le.2 hend)

theorem lt_end_of_ne_zero {b : Branch ι} {X Y : Finset ι} {t₀ : ℝ}
    (h : 0 < minO (endPair G s(X, Y)) b.2.2.1 - pairStart G (max t₀ b.2.1) s(X, Y)) :
    t₀ < endOf G X ∧ t₀ < endOf G Y := by
  have h1 := minO_le (endPair G s(X, Y)) b.2.2.1
  have h2 := le_pairStart G (max t₀ b.2.1) s(X, Y)
  have h3 := le_max_left t₀ b.2.1
  rw [endPair_mk] at h1
  have h4 : t₀ < min (endOf G X) (endOf G Y) := by rw [endPair_mk] at h; linarith
  exact lt_min_iff.1 h4

/-- After the last coalescence no two lineages are together. -/
theorem Passes.together_nil (h : Passes G 𝒜 T t₀ []) (b : Branch ι) : together b G t₀ = 0 := by
  refine Finset.sum_eq_zero fun q hq => ?_
  induction q using Sym2.ind with
  | _ X Y =>
    refine max_eq_right (not_lt.1 fun hpos => ?_)
    obtain ⟨hXY, hX, hY⟩ := isPair_mk_iff.1 (mem_pairsOf.1 hq)
    obtain ⟨h1, h2⟩ := lt_end_of_ne_zero hpos
    have hin : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → ∀ a ∈ Z, ∀ b ∈ Z', False := by
      intro Z hZ Z' hZ' hne a ha b hb
      obtain ⟨p, hp, -⟩ := h.cross Z hZ Z' hZ' hne a ha b hb
      exact absurd hp List.not_mem_nil
    have nX := (mem_clustersOfGen.1 (Finset.mem_filter.1 hX).1).1
    have nY := (mem_clustersOfGen.1 (Finset.mem_filter.1 hY).1).1
    have mX := h.mem_block nX
      (fun Z hZ Z' hZ' hne a ha b hb _ _ => hin Z hZ Z' hZ' hne a ha b hb) h1
    have mY := h.mem_block nY
      (fun Z hZ Z' hZ' hne a ha b hb _ _ => hin Z hZ Z' hZ' hne a ha b hb) h2
    exact hin X mX Y mY hXY _ nX.choose_spec _ nY.choose_spec

/-- Tips in two blocks meet at or above the next coalescence. -/
theorem Passes.le_cross {p : Sym2 (Finset ι)} (h : Passes G 𝒜 T t₀ (p :: L)) {Z Z' : Finset ι}
    (hZ : Z ∈ 𝒜) (hZ' : Z' ∈ 𝒜) (hne : Z ≠ Z') {a b : ι} (ha : a ∈ Z) (hb : b ∈ Z') :
    clusterHeight G (pairUnion p) ≤ G a b := by
  obtain ⟨q, hq, -, -, e⟩ := h.cross Z hZ Z' hZ' hne a ha b hb
  rw [← e]
  rcases List.mem_cons.1 hq with rfl | hq
  · exact le_rfl
  · exact ((List.pairwise_cons.1 h.mono).1 q hq).le

section One

variable {X Y : Finset ι}

theorem Passes.eq_cross (h : Passes G 𝒜 T t₀ (s(X, Y) :: L)) (hP : IsPair 𝒜 s(X, Y)) {a b : ι}
    (ha : a ∈ X) (hb : b ∈ Y) : G a b = clusterHeight G (X ∪ Y) := by
  obtain ⟨hXY, hX, hY⟩ := isPair_mk_iff.1 hP
  refine le_antisymm ?_ (h.le_cross hX hY hXY ha hb)
  refine le_clusterHeight (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb) ?_
  rintro rfl
  exact Finset.disjoint_left.1 (h.valid.disjoint X hX Y hY hXY) ha hb

theorem tri_lt (hG : IsTreeGen Finset.univ G) {a b c : ι} {σ : ℝ} (hac : G a c = σ)
    (hbc : G b c = σ) (hca : a ≠ c) (hcb : b ≠ c) : G a b < σ := by
  by_cases hab : a = b
  · subst hab; rw [← hac]; exact hG.2.1 a (Finset.mem_univ _) c (Finset.mem_univ _) hca
  · rcases hG.2.2 a (Finset.mem_univ _) b (Finset.mem_univ _) c (Finset.mem_univ _) hab hcb hca with
      ⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [hac] at h1
    · rw [h2, hac, hbc] at h1; exact absurd h1 (lt_irrefl _)
    · rw [h2, hac, hbc] at h1; exact absurd h1 (lt_irrefl _)

/-- The next pair can merge at its height as soon as the clock has started. -/
theorem Passes.pairStart_lt_iff (hG : IsTreeGen Finset.univ G)
    (h : Passes G 𝒜 T t₀ (s(X, Y) :: L)) (hP : IsPair 𝒜 s(X, Y)) (m : ℝ) :
    pairStart T m s(X, Y) < clusterHeight G (X ∪ Y) ↔ m < clusterHeight G (X ∪ Y) := by
  obtain ⟨hXY, hX, hY⟩ := isPair_mk_iff.1 hP
  have hd := h.valid.disjoint X hX Y hY hXY
  have hne : ∀ {a c}, a ∈ X → c ∈ Y → a ≠ c := fun ha hc e =>
    Finset.disjoint_left.1 hd ha (e ▸ hc)
  obtain ⟨x, hx⟩ := h.valid.nonempty X hX
  obtain ⟨y, hy⟩ := h.valid.nonempty Y hY
  rw [pairStart_mk, max_lt_iff, birth_lt_iff, birth_lt_iff]
  refine ⟨fun H => H.1.1, fun H => ⟨⟨H, fun a ha b hb => ?_⟩, ⟨H, fun a ha b hb => ?_⟩⟩⟩
  · rw [h.within X hX a ha b hb]
    exact tri_lt hG (h.eq_cross hP ha hy) (h.eq_cross hP hb hy) (hne ha hy) (hne hb hy)
  · rw [h.within Y hY a ha b hb]
    have hs : ∀ c ∈ Y, G c x = clusterHeight G (X ∪ Y) := fun c hc => by
      rw [hG.1 c (Finset.mem_univ _) x (Finset.mem_univ _)]; exact h.eq_cross hP hx hc
    exact tri_lt hG (hs a ha) (hs b hb) (hne hx ha).symm (hne hx hb).symm

/-- The state after the next coalescence. -/
theorem Passes.merge (hG : IsTreeGen Finset.univ G) (h : Passes G 𝒜 T t₀ (s(X, Y) :: L))
    (hP : IsPair 𝒜 s(X, Y)) (ht : t₀ < clusterHeight G (X ∪ Y)) :
    Passes G (mergeBlocks 𝒜 X Y) (mergeGen T (clusterHeight G (X ∪ Y)) X Y)
      (clusterHeight G (X ∪ Y)) L := by
  obtain ⟨hXY, hX, hY⟩ := isPair_mk_iff.1 hP
  have hV := h.valid.mergeBlocks hX hY hXY
  have hsym : ∀ a b, G a b = G b a := fun a b => hG.1 a (Finset.mem_univ _) b (Finset.mem_univ _)
  have key : ∀ Z ∈ mergeBlocks 𝒜 X Y, ∀ a ∈ Z, ∀ b ∈ Z, ((a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)) ∨
      ∃ Z' ∈ 𝒜, a ∈ Z' ∧ b ∈ Z' := by
    intro Z hZ a ha b hb
    rcases mem_mergeBlocks.1 hZ with rfl | ⟨hZ', -, -⟩
    · rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
      · exact Or.inr ⟨X, hX, ha, hb⟩
      · exact Or.inl (Or.inl ⟨ha, hb⟩)
      · exact Or.inl (Or.inr ⟨ha, hb⟩)
      · exact Or.inr ⟨Y, hY, ha, hb⟩
    · exact Or.inr ⟨Z, hZ', ha, hb⟩
  have hcr : ∀ a b, ((a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)) → G a b = clusterHeight G (X ∪ Y) := by
    rintro a b (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact h.eq_cross hP ha hb
    · rw [hsym]; exact h.eq_cross hP hb ha
  refine ⟨hV, fun Z hZ a ha b hb => ?_, fun Z hZ a ha b hb hab => ?_,
    fun Z hZ Z' hZ' hne a ha b hb => ?_, (List.pairwise_cons.1 h.mono).2⟩
  · by_cases hc : (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)
    · rw [mergeGen_of_cross hc, hcr a b hc]
    · rw [mergeGen_of_not hc]
      obtain ⟨Z', hZ', ha', hb'⟩ := (key Z hZ a ha b hb).resolve_left hc
      exact h.within Z' hZ' a ha' b hb'
  · rcases key Z hZ a ha b hb with hc | ⟨Z', hZ', ha', hb'⟩
    · exact (hcr a b hc).le
    · exact (h.met Z' hZ' a ha' b hb' hab).trans ht.le
  · have hab : ∀ W ∈ mergeBlocks 𝒜 X Y, a ∈ W → b ∈ W → False := fun W hW haW hbW => by
      have e1 : Z = W := by
        by_contra hn; exact Finset.disjoint_left.1 (hV.disjoint Z hZ W hW hn) ha haW
      have e2 : Z' = W := by
        by_contra hn; exact Finset.disjoint_left.1 (hV.disjoint Z' hZ' W hW hn) hb hbW
      exact hne (e1.trans e2.symm)
    obtain ⟨W, hW, haW⟩ := h.valid.cover a
    obtain ⟨W', hW', hbW'⟩ := h.valid.cover b
    have hWW : W ≠ W' := by
      rintro rfl
      by_cases h1 : W = X
      · exact hab (X ∪ Y) (mem_mergeBlocks.2 (Or.inl rfl)) (Finset.mem_union_left _ (h1 ▸ haW))
          (Finset.mem_union_left _ (h1 ▸ hbW'))
      by_cases h2 : W = Y
      · exact hab (X ∪ Y) (mem_mergeBlocks.2 (Or.inl rfl)) (Finset.mem_union_right _ (h2 ▸ haW))
          (Finset.mem_union_right _ (h2 ▸ hbW'))
      · exact hab W (mem_mergeBlocks.2 (Or.inr ⟨hW, h1, h2⟩)) haW hbW'
    obtain ⟨p, hp, hap, hbp, e⟩ := h.cross W hW W' hW' hWW a haW b hbW'
    rcases List.mem_cons.1 hp with rfl | hp
    · exact (hab (X ∪ Y) (mem_mergeBlocks.2 (Or.inl rfl)) hap hbp).elim
    · exact ⟨p, hp, hap, hbp, e⟩

/-- The blocks before a coalescence are clusters of the gene tree. -/
theorem Passes.mem_clusters (hG : IsTreeGen Finset.univ G) {p : Sym2 (Finset ι)}
    (h : Passes G 𝒜 T t₀ (p :: L)) (ht : t₀ < clusterHeight G (pairUnion p)) {Z : Finset ι}
    (hZ : Z ∈ 𝒜) : Z ∈ clustersOfGen G := by
  refine mem_clustersOfGen.2 ⟨h.valid.nonempty Z hZ, fun i hi i' hi' k hk j hj => ?_⟩
  have hjZ := (Finset.mem_sdiff.1 hj).2
  obtain ⟨Z', hZ', hjZ'⟩ := h.valid.cover j
  have hlt : t₀ < G k j :=
    ht.trans_le (h.le_cross hZ hZ' (fun e => hjZ (e ▸ hjZ')) hk hjZ')
  by_cases hii : i = i'
  · subst hii
    by_cases hik : i = k
    · subst hik
      exact hG.2.1 i (Finset.mem_univ _) j (Finset.mem_univ _) fun e => hjZ (e ▸ hi)
    · exact ((hG.2.1 i (Finset.mem_univ _) k (Finset.mem_univ _) hik).trans_le
        (h.met Z hZ i hi k hk hik)).trans hlt
  · exact (h.met Z hZ i hi i' hi' hii).trans_lt hlt

theorem pairStart_congr {𝒜 : Finset (Finset ι)} {T G : Gen ι}
    (h : ∀ Z ∈ 𝒜, ∀ a ∈ Z, ∀ b ∈ Z, T a b = G a b) {q : Sym2 (Finset ι)} (hq : IsPair 𝒜 q) (m : ℝ) :
    pairStart T m q = pairStart G m q := by
  induction q using Sym2.ind with
  | _ X Y =>
    obtain ⟨-, hX, hY⟩ := isPair_mk_iff.1 hq
    have e : ∀ Z ∈ 𝒜, birth T Z m = birth G Z m := fun Z hZ =>
      eq_of_forall_ge_iff fun c => by
        rw [birth_le_iff, birth_le_iff]
        refine and_congr_right fun _ => forall₂_congr fun a ha => forall₂_congr fun b hb => ?_
        rw [h Z hZ a ha b hb]
    rw [pairStart_mk, pairStart_mk, e X hX, e Y hY]

/-- **The time the pairs are together in a branch, split at the next coalescence.** -/
theorem Passes.together_split (hG : IsTreeGen Finset.univ G) {p : Sym2 (Finset ι)}
    (h : Passes G 𝒜 T t₀ (p :: L)) (ht : t₀ < clusterHeight G (pairUnion p)) (b : Branch ι) :
    b.2.2.2⁻¹ * together b G t₀
      = expo b 𝒜 T t₀ (clusterHeight G (pairUnion p))
        + b.2.2.2⁻¹ * together b G (clusterHeight G (pairUnion p)) := by
  set σ := clusterHeight G (pairUnion p)
  rw [expo, ← mul_add, together, together]
  congr 1
  rw [Finset.sum_congr rfl fun q _ => by
      rw [pairStart_max, pos_split ht.le, ← pairStart_max, ← pairStart_max],
    Finset.sum_add_distrib]
  congr 1
  symm
  have hsub : pairsOf (blocksIn 𝒜 b.1.toFinset)
      ⊆ pairsOf (blocksIn (clustersOfGen G) b.1.toFinset) := by
    intro q hq
    rw [mem_pairsOf] at hq ⊢
    refine ⟨hq.1, fun Z hZ => ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (hq.2 Z hZ)
    exact Finset.mem_filter.2 ⟨h.mem_clusters hG ht h1, h2⟩
  have hmin : ∀ x : ℝ, σ ≤ x → min σ (minO x b.2.2.1) = minO σ b.2.2.1 := by
    intro x hx
    cases b.2.2.1 with
    | none => exact min_eq_left hx
    | some τ => rw [minO_some, minO_some, ← min_assoc, min_eq_left hx]
  refine (Finset.sum_congr rfl fun q hq => ?_).trans (Finset.sum_subset hsub fun q hq hn => ?_)
  · -- a pair of blocks is together up to `σ`
    have hq𝒜 : IsPair 𝒜 q := mem_pairsOf.1 (mem_pairsOf_blocksIn.1 hq).1
    rw [pairStart_congr h.within hq𝒜]
    congr 2
    symm
    refine hmin _ ?_
    induction q using Sym2.ind with
    | _ X Y =>
      obtain ⟨hXY, hX, hY⟩ := isPair_mk_iff.1 hq𝒜
      have hE : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, Z ≠ Z' → σ ≤ endOf G Z := by
        intro Z hZ Z' hZ' hne
        refine le_of_forall_lt fun x hx => ?_
        have hu : Z ≠ Finset.univ := by
          rintro rfl
          obtain ⟨c, hc⟩ := h.valid.nonempty Z' hZ'
          exact Finset.disjoint_left.1 (h.valid.disjoint _ hZ _ hZ' hne) (Finset.mem_univ c) hc
        refine (lt_endOf_iff (h.valid.nonempty Z hZ) hu x).2 fun i hi j hj => ?_
        obtain ⟨W, hW, hjW⟩ := h.valid.cover j
        exact hx.trans_le (h.le_cross hZ hW (fun e => hj (e ▸ hjW)) hi hjW)
      rw [endPair_mk]
      exact le_min (hE X hX Y hY hXY) (hE Y hY X hX hXY.symm)
  · -- a pair that is not of two blocks is not together between `t₀` and `σ`
    induction q using Sym2.ind with
    | _ X Y =>
      refine max_eq_right (not_lt.1 fun hpos => hn ?_)
      obtain ⟨hXY, hX, hY⟩ := isPair_mk_iff.1 (mem_pairsOf.1 hq)
      obtain ⟨hX, hXb⟩ := Finset.mem_filter.1 hX
      obtain ⟨hY, hYb⟩ := Finset.mem_filter.1 hY
      have l1 := min_le_left σ (minO (endPair G s(X, Y)) b.2.2.1)
      have l2 := min_le_right σ (minO (endPair G s(X, Y)) b.2.2.1)
      obtain ⟨h1, h2⟩ := lt_end_of_ne_zero (b := b) (X := X) (Y := Y) (t₀ := t₀) (G := G)
        (by linarith)
      have hs : pairStart G (max t₀ b.2.1) s(X, Y) < σ := by linarith
      rw [pairStart_mk, max_lt_iff, birth_lt_iff, birth_lt_iff] at hs
      have mX := h.mem_block (mem_clustersOfGen.1 hX).1 (fun Z hZ Z' hZ' hne a ha b hb haX hbX =>
        absurd (hs.1.2 a haX b hbX) (not_lt.2 (h.le_cross hZ hZ' hne ha hb))) h1
      have mY := h.mem_block (mem_clustersOfGen.1 hY).1 (fun Z hZ Z' hZ' hne a ha b hb haX hbX =>
        absurd (hs.2.2 a haX b hbX) (not_lt.2 (h.le_cross hZ hZ' hne ha hb))) h2
      exact mem_pairsOf.2 (isPair_mk_iff.2 ⟨hXY, Finset.mem_filter.2 ⟨mX, hXb⟩,
        Finset.mem_filter.2 ⟨mY, hYb⟩⟩)

end One

/-- **The density along the history of the gene tree `G`, branch by branch**: the product of the
rates of the coalescences, times `exp (-(1/N) ∑ time together)` over the branches. -/
theorem hist_eq {S : STree ℝ ι} (hS : S.WF) (hG : IsTreeGen Finset.univ G) :
    ∀ (L : List (Sym2 (Finset ι))) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ),
      Passes G 𝒜 T t₀ L → IsHistory 𝒜 L →
      (∀ p ∈ L, ∀ b ∈ S.branches none, b.2.1 < clusterHeight G (pairUnion p) →
        t₀ < clusterHeight G (pairUnion p)) →
      histDensOf (mscStep S.toSpecies) L.length 𝒜 T t₀ L (heightsOf G L.length L)
        = ENNReal.ofReal (L.map fun p => ((S.branches none).map fun b =>
            rt b (pairUnion p) (clusterHeight G (pairUnion p))).sum).prod
          * ENNReal.ofReal (Real.exp
            (-((S.branches none).map fun b => b.2.2.2⁻¹ * together b G t₀).sum))
  | [], 𝒜, T, t₀, h, _, _ => by
    have e : ((S.branches none).map fun b => b.2.2.2⁻¹ * together b G t₀).sum = 0 :=
      List.sum_eq_zero fun x hx => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
        rw [h.together_nil, mul_zero]
    rw [e]
    simp [histDensOf]
  | p :: L, 𝒜, T, t₀, h, hH, ht => by
    obtain ⟨hP, hH'⟩ := hH
    show mscStep S.toSpecies 𝒜 T t₀ p (clusterHeight G (pairUnion p))
      * histDensOf (mscStep S.toSpecies) L.length (mergePair 𝒜 p)
        (mergeState 𝒜 T (clusterHeight G (pairUnion p)) p).2.1 (clusterHeight G (pairUnion p)) L
        (heightsOf G L.length L) = _
    have hst : ∀ m, pairStart T m p < clusterHeight G (pairUnion p) ↔
        m < clusterHeight G (pairUnion p) := by
      induction p using Sym2.ind with
      | _ X Y => exact h.pairStart_lt_iff hG hP
    have hpos := rt_nonneg (size_pos hS (top := none)) (pairUnion p) (clusterHeight G (pairUnion p))
    rw [mscStep_eq hS (mem_pairsOf.2 hP) hst (ht p List.mem_cons_self), List.map_cons,
      List.prod_cons, ENNReal.ofReal_mul hpos]
    by_cases hb : ∀ b ∈ S.branches none, ¬ InB b (pairUnion p) (clusterHeight G (pairUnion p))
    · rw [sum_rt_eq_zero hb]; simp
    · push Not at hb
      obtain ⟨b, hb, hin⟩ := hb
      have hlt := ht p List.mem_cons_self b hb hin.2.1
      have hM : Passes G (mergePair 𝒜 p) (mergeState 𝒜 T (clusterHeight G (pairUnion p)) p).2.1
          (clusterHeight G (pairUnion p)) L := by
        induction p using Sym2.ind with
        | _ X Y => exact h.merge hG hP hlt
      rw [hist_eq hS hG L _ _ _ hM hH' fun q hq _ _ _ => (List.pairwise_cons.1 h.mono).1 q hq,
        List.map_congr_left fun b _ => h.together_split hG hlt b, List.sum_map_add, neg_add,
        Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring

end History

end STree

/-! ### The gene tree -/

namespace HTree

open STree (Branch ind rt InB endOf endPair together)

theorem length_verts : ∀ (q : Option ℝ) (t : HTree ℝ ι), (verts q t).length = 2 * leafCount t - 1
  | _, .leaf _ _ => rfl
  | q, .node h l r => by
    have := leafCount_pos l
    have := leafCount_pos r
    simp only [verts, List.length_cons, List.length_append, length_verts, leafCount]
    omega

theorem toFinset_verts {t : HTree ℝ ι} (hw : WF t) :
    ((verts none t).map fun v => v.1.toFinset).toFinset = (toOriented t).clusters := by
  ext X
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (verts_spec none t hw v hv).1
  · exact exists_vert_of_mem_clusters none t

/-- The vertices of a well-formed tree have different sets of tips. -/
theorem nodup_verts {t : HTree ℝ ι} (hw : WF t) :
    ((verts none t).map fun v => v.1.toFinset).Nodup := by
  refine Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 ?_)
  show ((verts none t).map fun v => v.1.toFinset).toFinset.card = List.length _
  rw [toFinset_verts hw, OrientedTimeTree.card_clusters hw, leafCount_toOriented, List.length_map,
    length_verts]

theorem nodup_of_mem_verts : ∀ {q : Option ℝ} {t : HTree ℝ ι}, WF t → ∀ v ∈ verts q t, v.1.Nodup
  | _, .leaf _ _, _, v, hv => by rw [mem_verts_leaf] at hv; subst hv; simp
  | _, .node h l r, hw, v, hv => by
    obtain ⟨-, -, -, hl, hr⟩ := wf_node.1 hw
    rcases mem_verts_node.1 hv with rfl | hv | hv
    · exact nodup_tips hw
    · exact nodup_of_mem_verts hl v hv
    · exact nodup_of_mem_verts hr v hv

section Rank

variable [Fintype ι]

theorem clustersOfGen_gen {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ) :
    clustersOfGen (gen t) = (toOriented t).clusters :=
  OrientedTimeTree.clustersOfGen_toGen hw ht

theorem isTreeGen_gen {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ) :
    IsTreeGen Finset.univ (gen t) :=
  (exists_timeTree_iff.1 ⟨toTime t hw, ht, rfl⟩).2

/-- A lineage of the gene tree starts at the height of its vertex. -/
theorem birth_vert {t : HTree ℝ ι} (hw : WF t) {v : List ι × ℝ × Option ℝ}
    (hv : v ∈ verts none t) (β : ℝ) : birth (gen t) v.1.toFinset β = max β v.2.1 := by
  obtain ⟨-, hle, ⟨a, ha, b, hb, e⟩, -⟩ := verts_spec none t hw v hv
  refine le_antisymm ?_ (max_le (le_birth _ _ _) (e ▸ le_birth_of_mem _ β ha hb))
  rw [birth_le_iff]
  exact ⟨le_max_left _ _, fun i hi j hj => (hle i hi j hj).trans (le_max_right _ _)⟩

/-- A lineage of the gene tree ends at the height of the parent of its vertex; that of the root does
not end. -/
theorem end_vert {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    {v : List ι × ℝ × Option ℝ} (hv : v ∈ verts none t) :
    (v.2.2 = none ∧ v.1.toFinset = Finset.univ) ∨
      (v.1.toFinset ≠ Finset.univ ∧ v.2.2 = some (endOf (gen t) v.1.toFinset)) := by
  obtain ⟨hcl, -, -, h | ⟨hne, p, hp, -, hU⟩⟩ := verts_spec none t hw v hv
  · left; rw [h]; exact ⟨rfl, by rw [← tipSet_eq]; exact ht⟩
  · right
    rw [ht] at hne hU
    refine ⟨hne, ?_⟩
    rw [hp]
    congr 1
    refine eq_of_forall_lt_iff fun x => ?_
    rw [← hU x, STree.lt_endOf_iff (OrientedTimeTree.nonempty_of_mem_clusters hcl) hne]
    simp [Unmerged]

theorem maxN_eq (a b : ℝ) : maxN a b = max a b := by
  simp only [maxN, ExpLog.ble, max_def, decide_eq_true_eq]

theorem minN_eq (a b : ℝ) : minN a b = min a b := by
  simp only [minN, ExpLog.ble, min_def, decide_eq_true_eq]

theorem ite_ble (a b : ℝ) : (if ExpLog.ble a b then 0 else a - b) = max (a - b) 0 := by
  simp only [ExpLog.ble, decide_eq_true_eq]
  split_ifs with h
  · exact (max_eq_right (sub_nonpos.2 h)).symm
  · exact (max_eq_left (sub_nonneg.2 (not_le.1 h).le)).symm

/-- **`overlap` is the time two lineages are together in the branch.** -/
theorem overlap_eq {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    {v w : List ι × ℝ × Option ℝ} (hv : v ∈ verts none t) (hx : w ∈ verts none t)
    (hne : v.1.toFinset ≠ w.1.toFinset) (β : ℝ) (top : Option ℝ) :
    overlap β top v.2.1 v.2.2 w.2.1 w.2.2
      = max (minO (endPair (gen t) s(v.1.toFinset, w.1.toFinset)) top
          - pairStart (gen t) β s(v.1.toFinset, w.1.toFinset)) 0 := by
  have hs : maxN β (maxN v.2.1 w.2.1)
      = pairStart (gen t) β s(v.1.toFinset, w.1.toFinset) := by
    rw [maxN_eq, maxN_eq, pairStart_mk, birth_vert hw hv, birth_vert hw hx, max_max_max_comm,
      max_self]
  -- when one of the two is the root, they are never together
  have hroot : ∀ {v w : List ι × ℝ × Option ℝ}, v ∈ verts none t → w ∈ verts none t →
      v.1.toFinset = Finset.univ → w.1.toFinset ≠ Finset.univ → ∀ β : ℝ,
      endOf (gen t) w.1.toFinset ≤ birth (gen t) v.1.toFinset β := by
    intro v w _ hx hvu hwu β
    obtain ⟨i, hi⟩ := OrientedTimeTree.nonempty_of_mem_clusters (verts_spec none t hw w hx).1
    obtain ⟨j, hj⟩ : ∃ j, j ∉ w.1.toFinset := by
      by_contra hc; push Not at hc; exact hwu (Finset.eq_univ_iff_forall.2 hc)
    rw [hvu]
    exact (STree.endOf_le hi hj).trans
      (le_birth_of_mem _ _ (Finset.mem_univ i) (Finset.mem_univ j))
  rw [STree.endPair_mk]
  rcases end_vert hw ht hv with ⟨e1, u1⟩ | ⟨u1, e1⟩ <;>
    rcases end_vert hw ht hx with ⟨e2, u2⟩ | ⟨u2, e2⟩
  · exact absurd (u1.trans u2.symm) hne
  · have h1 := hroot hv hx u1 u2 β
    simp only [overlap, e1, e2, hs, ite_ble]
    have h2 : birth (gen t) v.1.toFinset β
      ≤ pairStart (gen t) β s(v.1.toFinset, w.1.toFinset) := le_max_left _ _
    rw [max_eq_right, max_eq_right]
    · have := STree.minO_le (min (endOf (gen t) v.1.toFinset) (endOf (gen t) w.1.toFinset)) top
      have := min_le_right (endOf (gen t) v.1.toFinset) (endOf (gen t) w.1.toFinset)
      linarith
    · have := STree.minO_le (endOf (gen t) w.1.toFinset) top
      linarith
  · have h1 := hroot hx hv u2 u1 β
    simp only [overlap, e1, e2, hs, ite_ble]
    have h2 : birth (gen t) w.1.toFinset β
      ≤ pairStart (gen t) β s(v.1.toFinset, w.1.toFinset) := le_max_right _ _
    rw [max_eq_right, max_eq_right]
    · have := STree.minO_le (min (endOf (gen t) v.1.toFinset) (endOf (gen t) w.1.toFinset)) top
      have := min_le_left (endOf (gen t) v.1.toFinset) (endOf (gen t) w.1.toFinset)
      linarith
    · have := STree.minO_le (endOf (gen t) v.1.toFinset) top
      linarith
  · simp only [overlap, e1, e2, hs, ite_ble, minN_eq]

/-- A sum over the pairs of a set with one more block. -/
theorem sum_pairsOf_insert {X : Finset ι} {𝒱 : Finset (Finset ι)} (hX : X ∉ 𝒱)
    (f : Sym2 (Finset ι) → ℝ) :
    ∑ q ∈ pairsOf (insert X 𝒱), f q = ∑ Y ∈ 𝒱, f s(X, Y) + ∑ q ∈ pairsOf 𝒱, f q := by
  have e : pairsOf (insert X 𝒱) = 𝒱.image (fun Y => s(X, Y)) ∪ pairsOf 𝒱 := by
    ext q
    induction q using Sym2.ind with
    | _ A B =>
      simp only [mem_pairsOf, isPair_mk_iff, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Sym2.eq_iff]
      constructor
      · rintro ⟨hAB, rfl | hA, rfl | hB⟩
        · exact absurd rfl hAB
        · exact Or.inl ⟨B, hB, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨A, hA, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨hAB, hA, hB⟩
      · rintro (⟨Y, hY, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hAB, hA, hB⟩)
        · exact ⟨fun h => hX (h ▸ hY), Or.inl rfl, Or.inr hY⟩
        · exact ⟨fun h => hX (h ▸ hY), Or.inr hY, Or.inl rfl⟩
        · exact ⟨hAB, Or.inr hA, Or.inr hB⟩
  rw [e, Finset.sum_union, Finset.sum_image]
  · intro Y _ Y' _ h
    exact Sym2.congr_right.1 h
  · refine Finset.disjoint_left.2 fun q hq hq' => ?_
    obtain ⟨Y, -, rfl⟩ := Finset.mem_image.1 hq
    exact hX (isPair_mk_iff.1 (mem_pairsOf.1 hq')).2.1

/-- `pairTime` is a sum over the pairs of lineages. -/
theorem pairTime_eq_sum {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ) (β : ℝ)
    (top : Option ℝ) : ∀ V : List (List ι × ℝ × Option ℝ), (∀ v ∈ V, v ∈ verts none t) →
      (V.map fun v => v.1.toFinset).Nodup →
      pairTime β top V = ∑ q ∈ pairsOf (V.map fun v => v.1.toFinset).toFinset,
        max (minO (endPair (gen t) q) top - pairStart (gen t) β q) 0
  | [], _, _ => by
    have : pairsOf (∅ : Finset (Finset ι)) = ∅ := by
      rw [← Finset.card_eq_zero, card_pairsOf]; rfl
    simp [pairTime, this]
  | v :: V, hV, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    have hnot : v.1.toFinset ∉ (V.map fun v => v.1.toFinset).toFinset := by
      rw [List.mem_toFinset]; exact hn.1
    rw [List.map_cons, List.toFinset_cons, sum_pairsOf_insert hnot, pairTime,
      pairTime_eq_sum hw ht β top V (fun w hx => hV w (List.mem_cons_of_mem _ hx)) hn.2, sumL_eq,
      List.sum_toFinset _ hn.2, List.map_map]
    congr 2
    refine List.map_congr_left fun w hx => ?_
    refine overlap_eq hw ht (hV v List.mem_cons_self) (hV w (List.mem_cons_of_mem _ hx)) ?_ β top
    intro e
    exact hn.1 (e ▸ List.mem_map.2 ⟨w, hx, rfl⟩)

theorem subList_iff {A C : List ι} : subList A C = true ↔ A.toFinset ⊆ C.toFinset := by
  simp [subList, Finset.subset_iff]

/-- **`pairTime` over the lineages with their tips below the branch is `∫ C(k(u), 2) du` over the
branch**, in the form of the library: the time the pairs of lineages are together in it. -/
theorem pairTime_eq {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ) (b : Branch ι)
    {t₀ : ℝ} (h₀ : t₀ ≤ b.2.1) :
    pairTime b.2.1 b.2.2.1 (lineagesIn (verts none t) b.1) = together b (gen t) t₀ := by
  have hsub : (lineagesIn (verts none t) b.1).Sublist (verts none t) := List.filter_sublist
  rw [pairTime_eq_sum hw ht _ _ _ (fun v hv => hsub.subset hv)
    ((hsub.map _).nodup (nodup_verts hw)), together, max_eq_right h₀]
  congr 2
  ext X
  rw [blocksIn, Finset.mem_filter, clustersOfGen_gen hw ht, ← toFinset_verts hw, List.mem_toFinset,
    List.mem_toFinset, List.mem_map, List.mem_map]
  simp only [lineagesIn, List.mem_filter, subList_iff]
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨v, h1, rfl⟩, h2⟩
  · rintro ⟨⟨v, h1, rfl⟩, h2⟩; exact ⟨v, ⟨h1, h2⟩, rfl⟩

/-! ### The coalescences -/

theorem inBranch_iff {β u : ℝ} {top : Option ℝ} :
    inBranch β top u = true ↔ β < u ∧ ∀ τ, top = some τ → u ≤ τ := by
  cases top <;> simp [inBranch, blt, ExpLog.ble]

/-- The coalescences of a gene tree, as the program lists them: their tips and heights. -/
noncomputable def coals (V : List (List ι × ℝ × Option ℝ)) : List (Finset ι × ℝ) :=
  (V.filter fun v => decide (2 ≤ v.1.length)).map fun v => (v.1.toFinset, v.2.1)

/-- `coalIn` counts the coalescences in the branch. -/
theorem coalIn_eq (b : Branch ι) : ∀ V : List (List ι × ℝ × Option ℝ),
    coalIn V b.1 b.2.1 b.2.2.1 = ((coals V).map fun w => ind b w.1 w.2).sum
  | [] => rfl
  | v :: V => by
    have ih := coalIn_eq b V
    have hi : (subList v.1 b.1 && inBranch b.2.1 b.2.2.1 v.2.1) = true
        ↔ InB b v.1.toFinset v.2.1 := by
      rw [Bool.and_eq_true, subList_iff, inBranch_iff]; rfl
    unfold coalIn coals at ih ⊢
    rw [List.filter_cons, List.filter_cons]
    by_cases h2 : 2 ≤ v.1.length
    · by_cases h : InB b v.1.toFinset v.2.1
      · rw [if_pos (by rw [Bool.and_assoc, hi.2 h]; simpa using h2), if_pos (by simpa using h2)]
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        rw [ih, show ind b v.1.toFinset v.2.1 = 1 from if_pos h, add_comm]
      · rw [if_neg (by
          rw [Bool.and_assoc, Bool.and_eq_true]; exact fun hc => h (hi.1 hc.2)),
          if_pos (by simpa using h2)]
        simp only [List.map_cons, List.sum_cons]
        rw [ih, show ind b v.1.toFinset v.2.1 = 0 from if_neg h, zero_add]
    · rw [if_neg (by simp [h2]), if_neg (by simpa using h2), ih]

/-- The coalescences of the program are the interior clusters of the gene tree with their
heights. -/
theorem coals_perm {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    {L : List (Sym2 (Finset ι))} (hn : (L.map pairUnion).Nodup)
    (hL : (L.map pairUnion).toFinset = interiorClustersOfGen (gen t)) :
    (coals (verts none t)).Perm
      (L.map fun p => (pairUnion p, clusterHeight (gen t) (pairUnion p))) := by
  have hG := isTreeGen_gen hw ht
  set W := (verts none t).filter fun v => decide (2 ≤ v.1.length)
  have hcard : ∀ v ∈ verts none t, v.1.toFinset.card = v.1.length := fun v hv =>
    List.toFinset_card_of_nodup (nodup_of_mem_verts hw v hv)
  have h1 : (W.map fun v => v.1.toFinset).Perm (L.map pairUnion) := by
    refine List.perm_of_nodup_nodup_toFinset_eq
      ((List.filter_sublist.map _).nodup (nodup_verts hw)) hn ?_
    rw [hL]
    ext X
    rw [interiorClustersOfGen, Finset.mem_filter, clustersOfGen_gen hw ht, ← toFinset_verts hw,
      List.mem_toFinset, List.mem_toFinset, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hv, h2⟩ := List.mem_filter.1 hv
      exact ⟨⟨v, hv, rfl⟩, by rw [hcard v hv]; simpa using h2⟩
    · rintro ⟨⟨v, hv, rfl⟩, h2⟩
      exact ⟨v, List.mem_filter.2 ⟨hv, by rw [hcard v hv] at h2; simpa using h2⟩, rfl⟩
  have h2 := h1.map fun X => (X, clusterHeight (gen t) X)
  rw [List.map_map, List.map_map] at h2
  have e : coals (verts none t) = W.map ((fun X => (X, clusterHeight (gen t) X)) ∘
      fun v => v.1.toFinset) := by
    refine List.map_congr_left fun v hv => ?_
    obtain ⟨hv, h2⟩ := List.mem_filter.1 hv
    have h2' : 1 < v.1.toFinset.card := by
      have : 2 ≤ v.1.length := by simpa using h2
      rw [hcard v hv]; omega
    obtain ⟨-, hle, ⟨a, ha, b, hb, hab⟩, -⟩ := verts_spec none t hw v hv
    show (v.1.toFinset, v.2.1) = (v.1.toFinset, clusterHeight (gen t) v.1.toFinset)
    rw [clusterHeight_eq (fun a ha b hb _ => hle a ha b hb) ⟨a, ha, b, hb, ?_, hab⟩]
    rintro rfl
    obtain ⟨c, hc, hca⟩ := Finset.exists_mem_ne h2' a
    have := (hG.2.1 a (Finset.mem_univ _) c (Finset.mem_univ _) hca.symm).trans_le (hle a ha c hc)
    exact absurd hab this.ne
  rw [e]
  exact h2

/-! ### The density -/

/-- The start of the coalescent is a state the gene tree passes through. -/
theorem passes_start {t : HTree ℝ ι} (hw : WF t) (ht : tipSet t = Finset.univ)
    (hd : (toOriented t).DistinctHeights) {L : List (Sym2 (Finset ι))}
    (hlen : L.length = Fintype.card ι - 1)
    (hL : rankedClustersOfGen (gen t) = clustersOfHistory L) (t₀ : ℝ) :
    STree.Passes (gen t) (singletons ι) (startGen (ages t)) t₀ L := by
  have hG := isTreeGen_gen hw ht
  refine ⟨valid_singletons, fun Z hZ a ha b hb => ?_, fun Z hZ a ha b hb hab => ?_,
    fun Z hZ Z' hZ' hne a ha b hb => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := mem_singletons_iff.1 hZ
    rw [Finset.mem_singleton] at ha hb
    subst ha; subst hb
    exact if_pos rfl
  · obtain ⟨i, rfl⟩ := mem_singletons_iff.1 hZ
    rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · have hab : a ≠ b := by
      rintro rfl
      exact Finset.disjoint_left.1 (valid_singletons.disjoint Z hZ Z' hZ' hne) ha hb
    have hm := mem_rankedClustersOfGen_iff.2
      ⟨mem_interiorClustersOfGen_mergeCluster hG hab, rfl⟩
    rw [hL, mem_clustersOfHistory] at hm
    obtain ⟨p, hp, e⟩ := hm
    refine ⟨p, List.mem_of_getElem? hp, ?_, ?_, ?_⟩
    · rw [e]
      exact mem_mergeCluster.2 (hG.2.1 a (Finset.mem_univ a) b (Finset.mem_univ b) hab).le
    · rw [e]; exact mem_mergeCluster.2 le_rfl
    · rw [e]; exact clusterHeight_mergeCluster hG hab
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hm := strictMono_rankHeights hw ht hd
    rw [rankHeights_eq_heightsOf hL hlen] at hm
    have := hm (show (⟨i, hlen ▸ hi⟩ : Fin (Fintype.card ι - 1)) < ⟨j, hlen ▸ hj⟩ from hij)
    rwa [heightsOf_apply _ _ L _ L[i] (List.getElem?_eq_getElem hi),
      heightsOf_apply _ _ L _ L[j] (List.getElem?_eq_getElem hj)] at this

theorem neg_sum_map {β : Type*} (f : β → ℝ) (B : List β) :
    -(B.map f).sum = (B.map fun b => -f b).sum := by
  induction B with
  | nil => simp
  | cons b B ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, neg_add, ih]

/-- **`logMSC` is the log-density of the multispecies coalescent.** For a well-formed species tree
`S` with a constant population size on each branch, and a well-formed gene tree `g` on all the gene
tips with distinct node heights, sampled at the heights of its leaves, the density `mscDens` at `g`
is `exp (logMSC S g)` when every coalescence of `g` is in a branch of `S`, and `0` otherwise. -/
theorem mscDens_eq {S : STree ℝ ι} (hS : S.WF) {g : HTree ℝ ι} (hw : WF g)
    (ht : tipSet g = Finset.univ) (hd : (toOriented g).DistinctHeights) :
    mscDens S.toSpecies (ages g) (toTime g hw)
      = if mscFits S g then ENNReal.ofReal (Real.exp (logMSC S g)) else 0 := by
  have hG := isTreeGen_gen hw ht
  set r := (toTime g hw).toRanked (distinct_toTime hw hd)
  have hr : r.tips = Finset.univ := by rw [TimeTree.tips_toRanked]; exact ht
  obtain ⟨hH, hlen, hrL⟩ := historyOf_spec r hr
  have hR : rankedClustersOfGen (gen g) = clustersOfHistory (historyOf r) :=
    (TimeTree.rankedClustersOfGen_toGen (toTime g hw) ht (distinct_toTime hw hd)).trans hrL
  have h0 : mscDens S.toSpecies (ages g) (toTime g hw)
      = rankDensOf (mscStep S.toSpecies) (ages g) S.toSpecies.low r
        (rankHeights (gen g) (Fintype.card ι - 1)) :=
    rankTreeDens_toTime (rankDensOf (mscStep S.toSpecies) (ages g) S.toSpecies.low) hw ht hd
  rw [h0, rankHeights_eq_heightsOf hR hlen, rankDensOf]
  have hP := passes_start hw ht hd hlen hR S.toSpecies.low
  generalize historyOf r = L at hH hlen hR hP
  -- the coalescences
  have hn : (L.map pairUnion).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hP.mono.imp fun h e => h.ne (by rw [e])
  have hL : (L.map pairUnion).toFinset = interiorClustersOfGen (gen g) := by
    ext X
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hp
      have : (pairUnion p, j) ∈ rankedClustersOfGen (gen g) := by
        rw [hR]; exact mem_clustersOfHistory.2 ⟨p, hj, rfl⟩
      exact (mem_rankedClustersOfGen_iff.1 this).1
    · intro hX
      have := mem_rankedClustersOfGen_iff.2 ⟨hX, rfl⟩
      rw [hR, mem_clustersOfHistory] at this
      obtain ⟨p, hp, e⟩ := this
      exact ⟨p, List.mem_of_getElem? hp, e⟩
  have hperm := coals_perm hw ht hn hL
  have hlenW : (coals (verts none g)).length = leafCount g - 1 := by
    rw [hperm.length_eq, List.length_map, hlen, leafCount_eq_card hw ht]
  have hone : ∀ w ∈ coals (verts none g),
      ((S.branches none).map fun b => ind b w.1 w.2).sum ≤ 1 := by
    intro w hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 hx)
    have hi : pairUnion p ∈ interiorClustersOfGen (gen g) := by
      rw [← hL, List.mem_toFinset]; exact List.mem_map.2 ⟨p, hp, rfl⟩
    exact STree.sum_ind_le_one hS (mem_clustersOfGen.1 (Finset.mem_filter.1 hi).1).1
  have hprod := (STree.prod_rt (STree.size_pos hS (top := none)) _ hone).2
  have hprod' : (L.map fun p => ((S.branches none).map fun b =>
        rt b (pairUnion p) (clusterHeight (gen g) (pairUnion p))).sum).prod
      = ((coals (verts none g)).map fun w => ((S.branches none).map fun b =>
        rt b w.1 w.2).sum).prod := by
    rw [(hperm.map _).prod_eq, List.map_map]; rfl
  have hfit : mscFits S g = true ↔ ((S.branches none).map fun b =>
      ((coals (verts none g)).map fun w => ind b w.1 w.2).sum).sum
        = (coals (verts none g)).length := by
    rw [hlenW]
    unfold mscFits
    simp only [coalIn_eq, ← List.sum_eq_foldr, beq_iff_eq]
  rw [← hlen, STree.hist_eq hS hG L _ _ _ hP hH
    (fun p _ b hb hlt => (STree.low_le S b hb).trans_lt hlt), hprod', hprod]
  by_cases hf : mscFits S g = true
  · rw [if_pos hf, if_pos (hfit.1 hf), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← neg_add, ← List.sum_map_add]
    congr 2
    unfold logMSC
    rw [sumL_eq, neg_sum_map]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    show -(_ + _) = -((coalIn (verts none g) b.1 b.2.1 b.2.2.1 : ℕ) * Real.log b.2.2.2) + _
    rw [coalIn_eq, pairTime_eq hw ht b (STree.low_le S b hb)]
    ring
  · rw [if_neg hf, if_neg fun h => hf (hfit.2 h), ENNReal.ofReal_zero, zero_mul]

end Rank

end HTree

end PhyloLean
