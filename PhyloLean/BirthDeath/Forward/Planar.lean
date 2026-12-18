import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Planar trees with dated tips, as finite sequences

The outcome of a birth-death-sampling process started from one lineage, after reconstruction, is
either nothing (no lineage was sampled) or a planar binary tree with dated tips. A planar tree with
`n` tips is determined by the heights `s 0, …, s (n-1)` of its tips from left to right and the
heights `H 0, …, H (n-2)` of the most recent common ancestors of neighbouring tips: the most recent
common ancestor of tips `i < j` is at height `max (H i, …, H (j-1))`, as in a coalescent point
process (Popovic 2004, Lambert 2010). So the outcomes are triples `(n, s, H)` with `s` and `H`
sequences of which only the first `n` and `n - 1` entries count: a measurable space with no
measurable structure on trees.

Reconstruction is built in. A lineage that dies or is not sampled gives `empty`; a birth at height
`y` puts the two daughter outcomes side by side with `y` between them (`join`), and drops a side
that is `empty`, which is exactly pruning the lineages with no sampled descendant.

| Object | Meaning |
|---|---|
| `Planar` | `ℕ × (ℕ → ℝ) × (ℕ → ℝ)`: the number of tips, their heights, the gaps |
| `Planar.empty` | no sampled tip |
| `Planar.tip y` | one tip, sampled at height `y` |
| `Planar.join y a b` | `a` and `b` side by side, joined at a node at height `y` |

| Theorem | Statement |
|---|---|
| `Planar.measurable_join` | `join` is measurable jointly in the height and the two trees |
| `Planar.count_join` | the tips of `join y a b` are those of `a` and of `b` |
-/

open MeasureTheory Set

namespace PhyloLean

/-- A planar tree with dated tips, or nothing: the number of tips, the heights of the tips from left
to right, and the heights of the most recent common ancestors of neighbouring tips. -/
abbrev Planar : Type := ℕ × (ℕ → ℝ) × (ℕ → ℝ)

namespace Planar

/-- No sampled tip. -/
def empty : Planar := (0, 0, 0)

/-- One tip, sampled at height `y`. -/
noncomputable def tip (y : ℝ) : Planar := (1, fun i => if i = 0 then y else 0, 0)

/-- The number of tips. -/
abbrev count (a : Planar) : ℕ := a.1

/-- `a` and `b` side by side under a node at height `y`; an empty side is dropped. -/
noncomputable def join (y : ℝ) (a b : Planar) : Planar :=
  if a.1 = 0 then b
  else if b.1 = 0 then a
  else (a.1 + b.1,
    fun i => if i < a.1 then a.2.1 i else b.2.1 (i - a.1),
    fun i => if i + 1 < a.1 then a.2.2 i else if i + 1 = a.1 then y else b.2.2 (i - a.1))

@[simp] theorem count_empty : empty.count = 0 := rfl
@[simp] theorem count_tip (y : ℝ) : (tip y).count = 1 := rfl

theorem count_join (y : ℝ) (a b : Planar) : (join y a b).count = a.count + b.count := by
  unfold join; split_ifs with ha hb <;> simp_all

@[simp] theorem join_empty_left (y : ℝ) (b : Planar) : join y empty b = b := by
  simp [join, empty]

theorem join_empty_right (y : ℝ) {a : Planar} (ha : a.count ≠ 0) : join y a empty = a := by
  simp [join, empty, ha]

theorem measurable_tip : Measurable tip := by
  refine Measurable.prodMk measurable_const (Measurable.prodMk ?_ measurable_const)
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i = 0
  · simp only [hi, ite_true]; exact measurable_id
  · simp [hi]

/-- The map `(k, v) ↦ v (i - k)` is measurable. -/
theorem measurable_shift (i : ℕ) : Measurable fun p : ℕ × (ℕ → ℝ) => p.2 (i - p.1) :=
  measurable_from_prod_countable_right fun k => measurable_pi_apply (i - k)

theorem measurable_join :
    Measurable fun z : ℝ × Planar × Planar => join z.1 z.2.1 z.2.2 := by
  have h1 : Measurable fun z : ℝ × Planar × Planar => z.2.1.1 := by fun_prop
  have h2 : Measurable fun z : ℝ × Planar × Planar => z.2.2.1 := by fun_prop
  have hset : ∀ {f : ℝ × Planar × Planar → ℕ}, Measurable f → ∀ p : ℕ → Prop,
      MeasurableSet {z | p (f z)} := fun hf p => hf (Set.to_countable {k | p k}).measurableSet
  have hboth : Measurable fun z : ℝ × Planar × Planar =>
      ((z.2.1.1 + z.2.2.1,
        fun i => if i < z.2.1.1 then z.2.1.2.1 i else z.2.2.2.1 (i - z.2.1.1),
        fun i => if i + 1 < z.2.1.1 then z.2.1.2.2 i
          else if i + 1 = z.2.1.1 then z.1 else z.2.2.2.2 (i - z.2.1.1)) : Planar) := by
    refine Measurable.prodMk (h1.add h2) (Measurable.prodMk ?_ ?_)
    · refine Measurable.of_eval fun i => Measurable.ite (hset h1 (i < ·)) (by fun_prop) ?_
      exact (measurable_shift i).comp (h1.prodMk (by fun_prop))
    · refine Measurable.of_eval fun i => Measurable.ite (hset h1 (i + 1 < ·)) (by fun_prop)
        (Measurable.ite (hset h1 (i + 1 = ·)) measurable_fst ?_)
      exact (measurable_shift i).comp (h1.prodMk (by fun_prop))
  unfold join
  exact Measurable.ite (hset h1 (· = 0)) (by fun_prop)
    (Measurable.ite (hset h2 (· = 0)) (by fun_prop) hboth)

theorem measurable_join_right (y : ℝ) : Measurable fun z : Planar × Planar => join y z.1 z.2 :=
  measurable_join.comp (measurable_const.prodMk measurable_id)

end Planar

end PhyloLean
