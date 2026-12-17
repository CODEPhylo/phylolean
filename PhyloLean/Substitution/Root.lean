import PhyloLean.Substitution.GTR
import PhyloLean.Substitution.Likelihood

/-!
# When the data say where the root is

Felsenstein's pulley principle (`pulley`): if the root distribution `ρ` and the rate matrix `Q`
satisfy detailed balance, the root's two branches enter the likelihood only through their total
length, so sliding the root along the path between its children does not change the likelihood.
This file shows that detailed balance is also necessary: if the likelihood of every pair of dated
tips depends on the root only through the length of the path between them, then `ρ` and `Q` satisfy
detailed balance (`cherry_iff_detailedBalance`). Detailed balance makes `ρ` stationary, so the
root position enters the likelihood under any non-reversible model, and under any model whose root
distribution is not stationary (`not_detailedBalance_of_not_stationary`).

Under detailed balance the root can also move across a node: the root on the branch above a node
with subtrees `a`, `b` below it and `c` on the other side gives the same likelihood as the three
subtrees joined at the node, with `c`'s branch lengthened by the root's other branch
(`reroot_node`). That sum is symmetric in the three subtrees, so the root may sit on any of the three
branches at that node. Under a clock none of this applies as it stands: on a time-tree the branch
lengths are differences of heights, and moving the root changes the tree.

| Object | Meaning |
|---|---|
| `rootLik Q ρ f g u v` | `∑_s ρ s (P(u) f)(s) (P(v) g)(s)`: a root with partial likelihoods `f`, `g` below branches `u`, `v` |
| `cherry i j u v` | the two-tip tree with root at `u + v`, tip `i` sampled at `v` and tip `j` at `u`, so branches `u` and `v` |

| Theorem | Statement |
|---|---|
| `detailedBalance_of_transition_pos` | detailed balance for every transition matrix over a positive time gives detailed balance for `Q` |
| `rootLik_zero_left` | `rootLik Q ρ f g u 0` with indicators is `ρ b P(u) b a` |
| `cherry_iff_detailedBalance` | **for tips `i ≠ j`: the likelihood of every cherry depends only on the length of the path between the tips, for all tip data, iff `ρ`, `Q` satisfy detailed balance** |
| `not_detailedBalance_of_not_stationary` | a root distribution that is not stationary does not satisfy detailed balance |
| `reroot_node` | **under detailed balance, the root above a node is the three subtrees joined at the node** |
-/

open Matrix Finset Filter Topology Set

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Detailed balance over positive times is enough.** The difference
`ρ i P(t) i j - ρ j P(t) j i` vanishes on `[0, ∞)`, so its derivative at `0`, which is
`ρ i Q i j - ρ j Q j i`, vanishes. -/
theorem detailedBalance_of_transition_pos {Q : Matrix S S ℝ} {ρ : S → ℝ}
    (h : ∀ t, 0 < t → ∀ i j, ρ i * transition Q t i j = ρ j * transition Q t j i) (i j : S) :
    ρ i * Q i j = ρ j * Q j i := by
  set g : ℝ → ℝ := fun t => ρ i * transition Q t i j - ρ j * transition Q t j i
  have hd : HasDerivAt g (ρ i * (transition Q 0 * Q) i j - ρ j * (transition Q 0 * Q) j i) 0 :=
    ((hasDerivAt_transition_apply Q 0 i j).const_mul (ρ i)).sub
      ((hasDerivAt_transition_apply Q 0 j i).const_mul (ρ j))
  rw [transition_zero, one_mul] at hd
  have hg : ∀ t ∈ Ici (0 : ℝ), g t = 0 := by
    intro t ht
    rcases (mem_Ici.1 ht).lt_or_eq with ht | ht
    · simp only [g, h t ht i j, sub_self]
    · subst ht
      by_cases hij : i = j
      · subst hij; simp [g]
      · simp [g, hij, Ne.symm hij]
  have h0 : HasDerivWithinAt g 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr hg (hg 0 self_mem_Ici)
  have := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ hd.hasDerivWithinAt h0
  exact sub_eq_zero.1 this

/-- **Detailed balance makes the root distribution stationary**, so one that is not stationary
does not satisfy it. -/
theorem not_detailedBalance_of_not_stationary {Q : Matrix S S ℝ} (hQ : ∀ i, ∑ j, Q i j = 0)
    {ρ : S → ℝ} (hρ : ρ ᵥ* Q ≠ 0) : ¬ ∀ i j, ρ i * Q i j = ρ j * Q j i :=
  fun h => hρ (stationary_of_detailedBalance hQ h)

/-! ### The root's two branches -/

/-- The likelihood at a root with partial likelihoods `f` and `g` below branches of lengths `u` and
`v`, averaged over the root distribution `ρ`. -/
noncomputable def rootLik (Q : Matrix S S ℝ) (ρ : S → ℝ) (f g : S → ℝ) (u v : ℝ) : ℝ :=
  ∑ s, ρ s * ((∑ a, transition Q u s a * f a) * (∑ b, transition Q v s b * g b))

/-- The indicator of a state. -/
def stateInd (a : S) : S → ℝ := fun s => if s = a then 1 else 0

theorem sum_transition_stateInd (Q : Matrix S S ℝ) (u : ℝ) (s a : S) :
    ∑ c, transition Q u s c * stateInd a c = transition Q u s a := by
  simp [stateInd]

theorem rootLik_stateInd (Q : Matrix S S ℝ) (ρ : S → ℝ) (a b : S) (u v : ℝ) :
    rootLik Q ρ (stateInd a) (stateInd b) u v
      = ∑ s, ρ s * (transition Q u s a * transition Q v s b) := by
  simp only [rootLik, sum_transition_stateInd]

/-- With the second branch of length `0`, the state at the root is the state at the second tip. -/
theorem rootLik_zero_left (Q : Matrix S S ℝ) (ρ : S → ℝ) (a b : S) (u : ℝ) :
    rootLik Q ρ (stateInd a) (stateInd b) u 0 = ρ b * transition Q u b a := by
  rw [rootLik_stateInd, transition_zero]
  simp [Matrix.one_apply]

theorem rootLik_zero_right (Q : Matrix S S ℝ) (ρ : S → ℝ) (a b : S) (u : ℝ) :
    rootLik Q ρ (stateInd a) (stateInd b) 0 u = ρ a * transition Q u a b := by
  rw [rootLik_stateInd, transition_zero]
  simp [Matrix.one_apply]

theorem continuous_rootLik_stateInd (Q : Matrix S S ℝ) (ρ : S → ℝ) (a b : S) (t : ℝ) :
    Continuous fun w => rootLik Q ρ (stateInd a) (stateInd b) (t + w) w := by
  have hc : ∀ i j, Continuous fun t => transition Q t i j := fun i j =>
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_transition_apply Q t i j).continuousAt
  simp_rw [rootLik_stateInd]
  exact continuous_finsetSum _ fun s _ => continuous_const.mul
    (((hc s a).comp (continuous_const.add continuous_id)).mul (hc s b))

/-- **If the root may slide along its two branches for all tip data, `ρ` and `Q` satisfy detailed
balance.** Only splits into positive lengths are used: the root at lengths `(t + w, w)` and
`(w, t + w)`, and `w → 0`. -/
theorem detailedBalance_of_rootLik
    {Q : Matrix S S ℝ} {ρ : S → ℝ}
    (h : ∀ (f g : S → ℝ) (u v u' v' : ℝ), 0 < u → 0 < v → 0 < u' → 0 < v' → u + v = u' + v' →
      rootLik Q ρ f g u v = rootLik Q ρ f g u' v') (i j : S) :
    ρ i * Q i j = ρ j * Q j i := by
  refine detailedBalance_of_transition_pos (fun t ht a b => ?_) i j
  -- `φ w = rootLik (t + w) w` and `ψ w = rootLik w (t + w)` agree for `w > 0`
  set φ := fun w => rootLik Q ρ (stateInd b) (stateInd a) (t + w) w
  set ψ := fun w => rootLik Q ρ (stateInd a) (stateInd b) (t + w) w
  have hswap : ∀ (f g : S → ℝ) (u v : ℝ), rootLik Q ρ f g u v = rootLik Q ρ g f v u := by
    intro f g u v
    simp only [rootLik, mul_comm (∑ a, transition Q u _ a * f a)]
  have heq : ∀ w, 0 < w → φ w = ψ w := by
    intro w hw
    simp only [φ, ψ]
    rw [h _ _ (t + w) w w (t + w) (by linarith) hw hw (by linarith) (add_comm _ _), hswap]
  have h1 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) :=
    ((continuous_rootLik_stateInd Q ρ b a t).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0)) :=
    ((continuous_rootLik_stateInd Q ρ a b t).tendsto 0).mono_left nhdsWithin_le_nhds
  have h1' : Tendsto ψ (𝓝[>] 0) (𝓝 (φ 0)) :=
    h1.congr' (eventually_nhdsWithin_of_forall fun w hw => heq w hw)
  have e := tendsto_nhds_unique h1' h2
  simp only [φ, ψ, add_zero, rootLik_zero_left] at e
  linarith

/-- Under detailed balance the root may slide along its two branches. -/
theorem rootLik_eq_of_detailedBalance {Q : Matrix S S ℝ} {ρ : S → ℝ}
    (hρ : ∀ i j, ρ i * Q i j = ρ j * Q j i) (f g : S → ℝ) {u v u' v' : ℝ}
    (huv : u + v = u' + v') : rootLik Q ρ f g u v = rootLik Q ρ f g u' v' := by
  unfold rootLik
  rw [OrientedTimeTree.pulley hρ, OrientedTimeTree.pulley hρ, huv]

/-! ### Two dated tips -/

variable {ι : Type*} [DecidableEq ι]

/-- The two-tip tree with root at height `u + v`, tip `i` sampled at `v` and tip `j` at `u`: the
branch to `i` has length `u` and the branch to `j` has length `v`. -/
def cherry (i j : ι) (u v : ℝ) : OrientedTimeTree ι :=
  .node (u + v) (.leaf i v) (.leaf j u)

theorem cherry_wellFormed {i j : ι} (hij : i ≠ j) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (cherry i j u v).WellFormed :=
  ⟨by simp [OrientedTimeTree.tips, hij], by simp [OrientedTimeTree.height]; linarith,
    by simp [OrientedTimeTree.height]; linarith, trivial, trivial⟩

theorem likelihood_cherry (Q : Matrix S S ℝ) (ρ : S → ℝ) (y : ι → S → ℝ) (i j : ι) (u v : ℝ) :
    OrientedTimeTree.likelihood Q ρ y (cherry i j u v) = rootLik Q ρ (y i) (y j) u v := by
  simp only [OrientedTimeTree.likelihood, cherry, OrientedTimeTree.partialLik,
    OrientedTimeTree.height, rootLik, add_sub_cancel_right, add_sub_cancel_left]

/-- **The root is not identified exactly under detailed balance.** For two tips `i ≠ j`, the
likelihood of the cherry on `i` and `j` depends, for all tip data, only on the length of the path
between the tips, exactly when the root distribution `ρ` and `Q` satisfy detailed balance. -/
theorem cherry_iff_detailedBalance {i j : ι} (hij : i ≠ j) (Q : Matrix S S ℝ) (ρ : S → ℝ) :
    (∀ (y : ι → S → ℝ) (u v u' v' : ℝ), 0 < u → 0 < v → 0 < u' → 0 < v' → u + v = u' + v' →
      OrientedTimeTree.likelihood Q ρ y (cherry i j u v)
        = OrientedTimeTree.likelihood Q ρ y (cherry i j u' v')) ↔
      ∀ a b, ρ a * Q a b = ρ b * Q b a := by
  constructor
  · intro h
    refine detailedBalance_of_rootLik fun f g u v u' v' hu hv hu' hv' huv => ?_
    let y : ι → S → ℝ := fun k => if k = i then f else g
    have hy := h y u v u' v' hu hv hu' hv' huv
    simpa [likelihood_cherry, y, Ne.symm hij] using hy
  · intro hρ y u v u' v' _ _ _ _ huv
    rw [likelihood_cherry, likelihood_cherry, rootLik_eq_of_detailedBalance hρ _ _ huv]

/-! ### Moving the root across a node -/

/-- **The root moves across a node.** Under detailed balance, the root above a node with subtrees
`a` and `b` below it (branches `x`, `y`; partial likelihoods `fa`, `fb`), on a branch of length `u`
to that node and `v` to the subtree `c` (partial likelihood `fc`), gives the likelihood of the three
subtrees joined at the node, `c` at the distance `u + v`. The right side is symmetric in the three
subtrees, so the root may be put on any of the three branches at the node. -/
theorem reroot_node {Q : Matrix S S ℝ} {ρ : S → ℝ} (hρ : ∀ i j, ρ i * Q i j = ρ j * Q j i)
    (fa fb fc : S → ℝ) (x y u v : ℝ) :
    rootLik Q ρ (fun m => (∑ a, transition Q x m a * fa a) * (∑ b, transition Q y m b * fb b))
        fc u v
      = ∑ m, ρ m * (∑ a, transition Q x m a * fa a) * (∑ b, transition Q y m b * fb b) *
          (∑ c, transition Q (u + v) m c * fc c) := by
  unfold rootLik
  rw [OrientedTimeTree.pulley hρ]
  refine Finset.sum_congr rfl fun m _ => ?_
  set A := ∑ a, transition Q x m a * fa a
  set B := ∑ b, transition Q y m b * fb b
  rw [Finset.mul_sum univ (fun c => transition Q (u + v) m c * fc c) (ρ m * A * B)]
  exact Finset.sum_congr rfl fun c _ => by ring

end PhyloLean
