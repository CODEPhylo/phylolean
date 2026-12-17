import PhyloLean.Substitution.Stationary
import PhyloLean.TimeTree.Basic

/-!
# Felsenstein's likelihood

The likelihood of the data at the tips of a time-tree under a substitution model with rate matrix
`Q` and root distribution `π`. Each tip `i` carries a vector `y i : S → ℝ` of tip likelihoods: the
indicator of the observed state, or of a set of states for ambiguous data. A branch from a node at
height `h` to a child at height `h'` has transition matrix `P (h - h')`.

Felsenstein's pruning computes, for each subtree, the partial likelihood of the tips below it given
the state at its root, from the partial likelihoods of its two children:
`L s = (∑_{s'} P_l s s' L_l s') (∑_{s'} P_r s s' L_r s')`. The likelihood is `∑_s π s L_root s`.
It equals the sum, over all labellings of the vertices by states, of the root frequency times the
transition probabilities along every branch times the tip likelihoods.

| Object | Meaning |
|---|---|
| `partialLik Q y t s` | the partial likelihood of the subtree `t` with state `s` at its root, by pruning |
| `likelihood Q π y t` | `∑_s π s * partialLik Q y t s` |
| `Labelling S t` | the labellings of the vertices of `t` by states |
| `labelWeight Q y t a` | the transition probabilities along every branch times the tip likelihoods |
| `alignmentLik Q π y t` | the likelihood of independent sites, the product over the sites |
| `TimeTree.likelihood` | the likelihood of an (unoriented) time-tree |

| Theorem | Statement |
|---|---|
| `partialLik_eq_sum` | the partial likelihood is the sum of `labelWeight` over the labellings with root state `s` |
| `likelihood_eq_sum` | **pruning computes the sum over all labellings of `π (root) * labelWeight`** |
| `Iso.likelihood_eq` | the likelihood does not depend on the order of the children |
| `pulley` | **Felsenstein's pulley principle**: under detailed balance, the root's two branches of lengths `u` and `v` enter only through `u + v` |
| `likelihood_node_eq` | the likelihood of `node h l r` is `∑_{a,b} π a L_l a P(u + v) a b L_r b`, with `u`, `v` the root's branch lengths |
-/

open Matrix Finset

namespace PhyloLean

variable {S : Type*} [Fintype S] [DecidableEq S] {ι : Type*}

namespace OrientedTimeTree

/-! ### Pruning -/

/-- **Felsenstein's pruning**: the partial likelihood of the tips of `t` given the state `s` at the
root of `t`. -/
noncomputable def partialLik (Q : Matrix S S ℝ) (y : ι → S → ℝ) :
    OrientedTimeTree ι → S → ℝ
  | leaf i _, s => y i s
  | node h l r, s =>
    (∑ s', transition Q (h - height l) s s' * partialLik Q y l s') *
      (∑ s', transition Q (h - height r) s s' * partialLik Q y r s')

/-- The likelihood: the partial likelihood at the root, averaged over the root distribution `π`. -/
noncomputable def likelihood (Q : Matrix S S ℝ) (π : S → ℝ) (y : ι → S → ℝ)
    (t : OrientedTimeTree ι) : ℝ :=
  ∑ s, π s * partialLik Q y t s

/-- The likelihood of an alignment of independent sites: `y k` are the tip likelihoods at the site
`k`. -/
noncomputable def alignmentLik {m : ℕ} (Q : Matrix S S ℝ) (π : S → ℝ) (y : Fin m → ι → S → ℝ)
    (t : OrientedTimeTree ι) : ℝ :=
  ∏ k, likelihood Q π (y k) t

/-! ### The sum over labellings -/

variable (S) in
/-- A labelling of the vertices of `t` by states: a state at each leaf, and at a node a state at
the node with labellings of its two subtrees. -/
def Labelling : OrientedTimeTree ι → Type _
  | leaf _ _ => S
  | node _ l r => S × Labelling l × Labelling r

/-- The labellings are finite. -/
@[instance_reducible]
def Labelling.fintype : (t : OrientedTimeTree ι) → Fintype (Labelling S t)
  | leaf _ _ => inferInstanceAs (Fintype S)
  | node _ l r =>
    haveI := Labelling.fintype l
    haveI := Labelling.fintype r
    inferInstanceAs (Fintype (S × Labelling S l × Labelling S r))

attribute [instance] Labelling.fintype

/-- The state at the root. -/
def Labelling.root : {t : OrientedTimeTree ι} → Labelling S t → S
  | leaf _ _, a => a
  | node _ _ _, a => a.1

/-- The weight of a labelling: the transition probability along every branch from the state at its
upper end to the state at its lower end, times the tip likelihood of the state at every leaf. -/
noncomputable def labelWeight (Q : Matrix S S ℝ) (y : ι → S → ℝ) :
    (t : OrientedTimeTree ι) → Labelling S t → ℝ
  | leaf i _, a => y i a
  | node h l r, a =>
    (transition Q (h - height l) a.1 (Labelling.root a.2.1) * labelWeight Q y l a.2.1) *
      (transition Q (h - height r) a.1 (Labelling.root a.2.2) * labelWeight Q y r a.2.2)

/-- Summing over the labellings whose root state is `s'`, then over `s'`. -/
theorem sum_mul_sum_ite {L : Type*} [Fintype L] (f : S → ℝ) (g : L → ℝ) (r : L → S) :
    ∑ s', f s' * ∑ a, (if r a = s' then g a else 0) = ∑ a, f (r a) * g a := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- **The partial likelihood is the sum over the labellings** with the state `s` at the root. -/
theorem partialLik_eq_sum (Q : Matrix S S ℝ) (y : ι → S → ℝ) :
    ∀ (t : OrientedTimeTree ι) (s : S),
      partialLik Q y t s = ∑ a : Labelling S t, if a.root = s then labelWeight Q y t a else 0
  | leaf i _, s => by
    show y i s = ∑ a : S, if a = s then y i a else 0
    rw [Finset.sum_ite_eq']
    simp
  | node h l r, s => by
    show (∑ s', transition Q (h - height l) s s' * partialLik Q y l s') *
        (∑ s', transition Q (h - height r) s s' * partialLik Q y r s') =
      ∑ a : S × Labelling S l × Labelling S r, if a.1 = s then
        (transition Q (h - height l) a.1 (Labelling.root a.2.1) * labelWeight Q y l a.2.1) *
          (transition Q (h - height r) a.1 (Labelling.root a.2.2) * labelWeight Q y r a.2.2)
        else 0
    simp_rw [partialLik_eq_sum Q y l, partialLik_eq_sum Q y r, sum_mul_sum_ite]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
    dsimp only
    simp only [ite_true]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- **Pruning computes the sum over labellings**: the likelihood is the sum, over all labellings of
the vertices, of the root frequency times the transition probabilities along the branches times the
tip likelihoods. -/
theorem likelihood_eq_sum (Q : Matrix S S ℝ) (π : S → ℝ) (y : ι → S → ℝ)
    (t : OrientedTimeTree ι) :
    likelihood Q π y t = ∑ a : Labelling S t, π a.root * labelWeight Q y t a := by
  unfold likelihood
  simp_rw [partialLik_eq_sum Q y t]
  exact sum_mul_sum_ite π (labelWeight Q y t) Labelling.root

/-! ### The order of the children -/

/-- Swapping children does not change the partial likelihoods. -/
theorem Iso.partialLik_eq [DecidableEq ι] {t t' : OrientedTimeTree ι} (h : Iso t t')
    (Q : Matrix S S ℝ) (y : ι → S → ℝ) : partialLik Q y t' = partialLik Q y t := by
  induction h with
  | leaf i s => rfl
  | node h _ _ ihl ihr =>
    rename_i l l' r r' hl hr
    funext s
    simp only [partialLik, ihl, ihr, hl.height_eq, hr.height_eq]
  | swap h _ _ ihl ihr =>
    rename_i l l' r r' hl hr
    funext s
    simp only [partialLik, ihl, ihr, hl.height_eq, hr.height_eq]
    rw [mul_comm]

/-- **The likelihood does not depend on the order of the children.** -/
theorem Iso.likelihood_eq [DecidableEq ι] {t t' : OrientedTimeTree ι} (h : Iso t t')
    (Q : Matrix S S ℝ) (π : S → ℝ) (y : ι → S → ℝ) : likelihood Q π y t' = likelihood Q π y t := by
  unfold likelihood
  rw [h.partialLik_eq]

/-! ### The pulley principle -/

/-- **Felsenstein's pulley principle.** If `π` and `Q` satisfy detailed balance, a root whose two
branches have lengths `u` and `v` contributes only through `u + v`: moving the root along the path
between its children does not change the likelihood. -/
theorem pulley {Q : Matrix S S ℝ} {π : S → ℝ} (hπ : ∀ i j, π i * Q i j = π j * Q j i)
    (f g : S → ℝ) (u v : ℝ) :
    ∑ s, π s * ((∑ a, transition Q u s a * f a) * (∑ b, transition Q v s b * g b))
      = ∑ a, ∑ b, π a * f a * transition Q (u + v) a b * g b := by
  have hdb := (detailedBalance_transition_iff Q π).1 hπ u
  simp_rw [transition_add, Matrix.mul_apply, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  linear_combination (f a * transition Q v s b * g b) * hdb s a

/-- **The likelihood of a tree, through the path between the children of the root.** Under
detailed balance it depends on the root only through the total length of its two branches. -/
theorem likelihood_node_eq {Q : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ i j, π i * Q i j = π j * Q j i) (y : ι → S → ℝ) (h : ℝ)
    (l r : OrientedTimeTree ι) :
    likelihood Q π y (node h l r)
      = ∑ a, ∑ b, π a * partialLik Q y l a *
          transition Q ((h - height l) + (h - height r)) a b * partialLik Q y r b := by
  unfold likelihood
  exact pulley hπ _ _ _ _

/-- Two trees whose roots join the same subtrees by paths of the same total length have the same
likelihood, under detailed balance. -/
theorem likelihood_node_eq_of_add_eq {Q : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ i j, π i * Q i j = π j * Q j i) (y : ι → S → ℝ) {h h' : ℝ}
    {l r l' r' : OrientedTimeTree ι} (hl : partialLik Q y l' = partialLik Q y l)
    (hr : partialLik Q y r' = partialLik Q y r)
    (hd : (h' - height l') + (h' - height r') = (h - height l) + (h - height r)) :
    likelihood Q π y (node h' l' r') = likelihood Q π y (node h l r) := by
  rw [likelihood_node_eq hπ, likelihood_node_eq hπ, hl, hr, hd]

end OrientedTimeTree

namespace TimeTree

variable [DecidableEq ι]

/-- The likelihood of a time-tree: that of any oriented representative. -/
noncomputable def likelihood (Q : Matrix S S ℝ) (π : S → ℝ) (y : ι → S → ℝ) : TimeTree ι → ℝ :=
  Quotient.lift (fun a => OrientedTimeTree.likelihood Q π y a.1)
    fun _ _ (h : OrientedTimeTree.Iso _ _) => (h.likelihood_eq Q π y).symm

theorem likelihood_mk (Q : Matrix S S ℝ) (π : S → ℝ) (y : ι → S → ℝ) (o : OrientedTimeTree ι)
    (ho : o.WellFormed) : likelihood Q π y (mk o ho) = OrientedTimeTree.likelihood Q π y o := rfl

/-- The likelihood of an alignment of independent sites on a time-tree. -/
noncomputable def alignmentLik {m : ℕ} (Q : Matrix S S ℝ) (π : S → ℝ) (y : Fin m → ι → S → ℝ)
    (t : TimeTree ι) : ℝ :=
  ∏ k, likelihood Q π (y k) t

end TimeTree

end PhyloLean
