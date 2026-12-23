import PhyloLean.Cites
import PhyloLean.Substitution.Likelihood
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The substitution process on a tree

The states at the vertices of a time-tree under a substitution model: the state at the root is
drawn from `π`, and the state at each child from the row of `P (branch length)` at the state of its
parent. This is a probability distribution on the labellings of the vertices (`chainPMF`), and the
probability that the leaves show the data `x` is Felsenstein's likelihood of `x`. So the likelihood
is a probability, and the likelihoods of all the possible data sum to `1`.

| Object | Meaning |
|---|---|
| `labelProb Q π t a` | the probability of the labelling `a`: `π (root)` times the transition probabilities along the branches |
| `leavesMatch x a` | every leaf of `a` carries the state `x` gives its tip |
| `leafState a` | the state at the leaf of each tip |
| `chainPMF` | the law of the labelling, for a rate matrix `Q` and a distribution `π` |
| `tipIndicator x` | the tip likelihoods of the observed data `x` |

| Theorem | Statement |
|---|---|
| `sum_labelProb` | the probabilities of the labellings sum to `1` |
| `likelihood_tipIndicator` | the likelihood of `x` is the probability of the labellings whose leaves show `x` |
| `chainPMF_map_leafState` | **the law of the data at the tips is the likelihood: `P(tips = x) = likelihood Q π (tipIndicator x) t`** |
| `sum_likelihood_tipIndicator` | the likelihoods of all the possible data sum to `1` |
-/

open Matrix Finset
open scoped ENNReal

namespace PhyloLean

variable {S : Type*} [Fintype S] [DecidableEq S] {ι : Type*}

/-- The tip likelihoods of the observed states `x`: `1` at the observed state, `0` elsewhere. -/
def tipIndicator (x : ι → S) : ι → S → ℝ := fun i s => if s = x i then 1 else 0

namespace OrientedTimeTree

/-- The probability of the labelling `a` under the substitution process: the root frequency times
the transition probabilities along every branch. -/
noncomputable def labelProb (Q : Matrix S S ℝ) (π : S → ℝ) (t : OrientedTimeTree ι)
    (a : Labelling S t) : ℝ :=
  π a.root * labelWeight Q (fun _ _ => 1) t a

/-- Every leaf of the labelling carries the state that `x` gives its tip. -/
def leavesMatch (x : ι → S) : (t : OrientedTimeTree ι) → Labelling S t → Bool
  | leaf i _, a => decide ((show S from a) = x i)
  | node _ l r, a => leavesMatch x l a.2.1 && leavesMatch x r a.2.2

/-- With no data at the tips, the partial likelihoods are all `1`: the rows of `P` sum to `1`. -/
theorem partialLik_one {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) :
    ∀ (t : OrientedTimeTree ι) (s : S), partialLik Q (fun _ _ => 1) t s = 1
  | leaf _ _, _ => rfl
  | node h l r, s => by
    simp only [partialLik, partialLik_one hQ l, partialLik_one hQ r, mul_one,
      hQ.sum_transition]

/-- **The probabilities of the labellings sum to `1`.** -/
theorem sum_labelProb {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ} (hπ : ∑ s, π s = 1)
    (t : OrientedTimeTree ι) : ∑ a, labelProb Q π t a = 1 := by
  have h := likelihood_eq_sum Q π (fun _ _ => 1) t
  unfold likelihood at h
  simp only [partialLik_one hQ, mul_one, hπ] at h
  exact h.symm

/-- On a well-formed tree the branches have positive lengths, so the weights are nonnegative. -/
theorem labelWeight_one_nonneg [DecidableEq ι] {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) :
    ∀ {t : OrientedTimeTree ι}, t.WellFormed → ∀ a, 0 ≤ labelWeight Q (fun _ _ => 1) t a
  | leaf _ _, _, _ => zero_le_one
  | node h l r, ⟨_, hl, hr, hwl, hwr⟩, a => by
    simp only [labelWeight]
    exact mul_nonneg
      (mul_nonneg (hQ.transition_nonneg (sub_nonneg.2 hl.le) _ _)
        (labelWeight_one_nonneg hQ hwl _))
      (mul_nonneg (hQ.transition_nonneg (sub_nonneg.2 hr.le) _ _)
        (labelWeight_one_nonneg hQ hwr _))

theorem labelProb_nonneg [DecidableEq ι] {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ : ∀ s, 0 ≤ π s) {t : OrientedTimeTree ι} (ht : t.WellFormed) (a : Labelling S t) :
    0 ≤ labelProb Q π t a :=
  mul_nonneg (hπ _) (labelWeight_one_nonneg hQ ht a)

/-- With the observed states at the tips, the weight of a labelling is its weight without data when
its leaves show the observed states, and `0` otherwise. -/
theorem labelWeight_tipIndicator (Q : Matrix S S ℝ) (x : ι → S) :
    ∀ (t : OrientedTimeTree ι) (a : Labelling S t),
      labelWeight Q (tipIndicator x) t a
        = if leavesMatch x t a then labelWeight Q (fun _ _ => 1) t a else 0
  | leaf i _, a => by
    show (if (show S from a) = x i then (1 : ℝ) else 0)
      = if decide ((show S from a) = x i) then labelWeight Q (fun _ _ => 1) (leaf i _) a else 0
    by_cases h : (show S from a) = x i <;> simp [h, labelWeight]
  | node h l r, a => by
    simp only [labelWeight, leavesMatch, labelWeight_tipIndicator Q x l,
      labelWeight_tipIndicator Q x r]
    by_cases h1 : leavesMatch x l a.2.1 = true <;> by_cases h2 : leavesMatch x r a.2.2 = true <;>
      simp [h1, h2]

/-- **The likelihood of the data `x` is the probability of the labellings whose leaves show `x`.** -/
theorem likelihood_tipIndicator (Q : Matrix S S ℝ) (π : S → ℝ) (x : ι → S)
    (t : OrientedTimeTree ι) :
    likelihood Q π (tipIndicator x) t
      = ∑ a, if leavesMatch x t a then labelProb Q π t a else 0 := by
  rw [likelihood_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [labelWeight_tipIndicator, labelProb, mul_ite, mul_zero]

/-! ### The states at the tips -/

/-- The state at the leaf of each tip (for a tip of the tree; arbitrary otherwise). -/
def leafState [DecidableEq ι] : (t : OrientedTimeTree ι) → Labelling S t → ι → S
  | leaf _ _, a => fun _ => a
  | node _ l r, a => fun i => if i ∈ tips l then leafState l a.2.1 i else leafState r a.2.2 i

omit [Fintype S] in
/-- On a well-formed tree, the leaves show `x` exactly when `x` agrees with the leaf states on the
tips. -/
theorem leavesMatch_iff [DecidableEq ι] (x : ι → S) :
    ∀ {t : OrientedTimeTree ι}, t.WellFormed → ∀ a : Labelling S t,
      leavesMatch x t a = true ↔ ∀ i ∈ tips t, x i = leafState t a i
  | leaf j _, _, a => by
    show decide ((show S from a) = x j) = true ↔ ∀ i ∈ ({j} : Finset ι), x i = a
    simp only [decide_eq_true_eq, Finset.mem_singleton, forall_eq]
    exact eq_comm
  | node h l r, ⟨hd, _, _, hwl, hwr⟩, a => by
    simp only [leavesMatch, Bool.and_eq_true, leavesMatch_iff x hwl, leavesMatch_iff x hwr]
    show _ ↔ ∀ i ∈ tips l ∪ tips r, x i = if i ∈ tips l then leafState l a.2.1 i
      else leafState r a.2.2 i
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hil : i ∈ tips l
      · simp only [hil, ↓reduceIte]; exact h1 i hil
      · simp only [hil, ↓reduceIte]; exact h2 i ((Finset.mem_union.1 hi).resolve_left hil)
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have := h i (Finset.mem_union_left _ hi); simpa only [hi, ↓reduceIte] using this
      · have hil : i ∉ tips l := Finset.disjoint_right.1 hd hi
        have := h i (Finset.mem_union_right _ hi); simpa only [hil, ↓reduceIte] using this

omit [Fintype S] in
theorem leavesMatch_iff_eq [Fintype ι] [DecidableEq ι] (x : ι → S) {t : OrientedTimeTree ι}
    (ht : t.WellFormed) (hu : tips t = Finset.univ) (a : Labelling S t) :
    leavesMatch x t a = true ↔ x = leafState t a := by
  rw [leavesMatch_iff x ht, hu, funext_iff]
  simp

/-! ### The law of the labelling -/

/-- **The substitution process on the tree**: the law of the labelling of the vertices. -/
noncomputable def chainPMF [DecidableEq ι] {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) {t : OrientedTimeTree ι} (ht : t.WellFormed) :
    PMF (Labelling S t) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (labelProb Q π t a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => labelProb_nonneg hQ hπ0 ht a,
      sum_labelProb hQ hπ1, ENNReal.ofReal_one])

/-- **The likelihood is the law of the data at the tips.** On a well-formed tree with all the tips,
the probability that the leaves show the states `x` is the likelihood of `x`. -/
@[cites felsenstein1973a felsenstein1981
  "the likelihood is the sum over labellings of the interior vertices, computed by pruning; it \
  is the law of the tip states under the substitution process on the tree"
  with PhyloLean.OrientedTimeTree.partialLik_eq_sum PhyloLean.OrientedTimeTree.likelihood_eq_sum]
theorem chainPMF_map_leafState [Fintype ι] [DecidableEq ι] {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q)
    {π : S → ℝ} (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) {t : OrientedTimeTree ι}
    (ht : t.WellFormed) (hu : tips t = Finset.univ) (x : ι → S) :
    (chainPMF hQ hπ0 hπ1 ht).map (leafState t) x
      = ENNReal.ofReal (likelihood Q π (tipIndicator x) t) := by
  rw [PMF.map_apply, tsum_fintype, likelihood_tipIndicator,
    ENNReal.ofReal_sum_of_nonneg fun a _ => by
      split_ifs
      · exact labelProb_nonneg hQ hπ0 ht a
      · exact le_rfl]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold chainPMF
  rw [PMF.ofFintype_apply]
  by_cases h : x = leafState t a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true ((leavesMatch_iff_eq x ht hu a).2 h))]
  · have h' : leavesMatch x t a = false := by
      rw [Bool.eq_false_iff]; exact fun h'' => h ((leavesMatch_iff_eq x ht hu a).1 h'')
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h']
    simp

/-- **The likelihoods of all the possible data sum to `1`.** -/
theorem sum_likelihood_tipIndicator [Fintype ι] [DecidableEq ι] {Q : Matrix S S ℝ}
    (hQ : IsRateMatrix Q) {π : S → ℝ} (hπ1 : ∑ s, π s = 1) {t : OrientedTimeTree ι}
    (ht : t.WellFormed) (hu : tips t = Finset.univ) :
    ∑ x : ι → S, likelihood Q π (tipIndicator x) t = 1 := by
  simp_rw [likelihood_tipIndicator]
  rw [Finset.sum_comm, ← sum_labelProb hQ hπ1 t]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (leafState t a)]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((leavesMatch_iff_eq _ ht hu a).2 rfl))]
  · intro x _ hx
    have h' : leavesMatch x t a = false := by
      rw [Bool.eq_false_iff]; exact fun h'' => hx ((leavesMatch_iff_eq x ht hu a).1 h'')
    rw [h']
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

end OrientedTimeTree

end PhyloLean
