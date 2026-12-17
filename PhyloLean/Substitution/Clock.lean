import PhyloLean.Substitution.Likelihood

/-!
# A strict clock

Under a strict clock with rate `μ`, a branch of duration `t` carries `μ t` expected substitutions
for a model of mean rate one, and its transition matrix is `exp(t (μ Q)) = exp((μ t) Q)`. So the
likelihood of a time-tree under `μ • Q` is the likelihood under `Q` of the tree with every height,
sampling times included, multiplied by `μ`: the tree measured in substitutions.

| Object | Meaning |
|---|---|
| `OrientedTimeTree.scale μ t`, `TimeTree.scale μ t` | `t` with every height multiplied by `μ` (`μ > 0` for a time-tree) |

| Theorem | Statement |
|---|---|
| `transition_smul` | **`P_{μ Q}(t) = P_Q(μ t)`** |
| `partialLik_smul`, `likelihood_smul` | **the likelihood under `μ • Q` is the likelihood under `Q` of the scaled tree** |
| `TimeTree.likelihood_smul`, `TimeTree.alignmentLik_smul` | the same on time-trees |
-/

open Matrix

set_option linter.deprecated false

namespace PhyloLean

variable {S : Type*} [Fintype S] [DecidableEq S] {ι : Type*}

/-- **A clock rate scales time**: `exp(t (μ Q)) = exp((μ t) Q)`. -/
theorem transition_smul (μ : ℝ) (Q : Matrix S S ℝ) (t : ℝ) :
    transition (μ • Q) t = transition Q (μ * t) := by
  unfold transition
  rw [smul_smul, mul_comm]

namespace OrientedTimeTree

/-- The tree with every height, sampling times included, multiplied by `μ`. -/
def scale (μ : ℝ) : OrientedTimeTree ι → OrientedTimeTree ι
  | leaf i s => leaf i (μ * s)
  | node h l r => node (μ * h) (scale μ l) (scale μ r)

theorem height_scale (μ : ℝ) : ∀ t : OrientedTimeTree ι, height (scale μ t) = μ * height t
  | leaf _ _ => rfl
  | node _ _ _ => rfl

theorem tips_scale [DecidableEq ι] (μ : ℝ) :
    ∀ t : OrientedTimeTree ι, tips (scale μ t) = tips t
  | leaf _ _ => rfl
  | node _ l r => by simp only [scale, tips, tips_scale μ l, tips_scale μ r]

theorem WellFormed.scale [DecidableEq ι] {μ : ℝ} (hμ : 0 < μ) :
    ∀ {t : OrientedTimeTree ι}, WellFormed t → WellFormed (scale μ t)
  | leaf _ _, _ => trivial
  | node _ l r, ⟨hd, hl, hr, hwl, hwr⟩ => by
    refine ⟨?_, ?_, ?_, hwl.scale hμ, hwr.scale hμ⟩
    · rwa [tips_scale, tips_scale]
    · rw [height_scale]; exact mul_lt_mul_of_pos_left hl hμ
    · rw [height_scale]; exact mul_lt_mul_of_pos_left hr hμ

theorem Iso.scale [DecidableEq ι] (μ : ℝ) {t t' : OrientedTimeTree ι} (h : Iso t t') :
    Iso (OrientedTimeTree.scale μ t) (OrientedTimeTree.scale μ t') := by
  induction h with
  | leaf i s => exact Iso.leaf i _
  | node h _ _ ihl ihr => exact Iso.node _ ihl ihr
  | swap h _ _ ihl ihr => exact Iso.swap _ ihl ihr

/-- **The partial likelihoods under a clock rate `μ`** are those of the scaled tree. -/
theorem partialLik_smul (μ : ℝ) (Q : Matrix S S ℝ) (y : ι → S → ℝ) :
    ∀ t : OrientedTimeTree ι, partialLik (μ • Q) y t = partialLik Q y (scale μ t)
  | leaf _ _ => rfl
  | node h l r => by
    funext s
    simp only [partialLik, scale, height_scale, transition_smul, mul_sub,
      partialLik_smul μ Q y l, partialLik_smul μ Q y r]

/-- **The likelihood under a clock rate `μ`** is that of the tree scaled by `μ`. -/
theorem likelihood_smul (μ : ℝ) (Q : Matrix S S ℝ) (π : S → ℝ) (y : ι → S → ℝ)
    (t : OrientedTimeTree ι) : likelihood (μ • Q) π y t = likelihood Q π y (scale μ t) := by
  unfold likelihood
  rw [partialLik_smul]

end OrientedTimeTree

namespace TimeTree

variable [DecidableEq ι]

/-- The time-tree with every height multiplied by `μ`; for `μ ≤ 0`, which does not keep the order
of the heights, `t` itself. -/
noncomputable def scale (μ : ℝ) (t : TimeTree ι) : TimeTree ι :=
  if hμ : 0 < μ then
    Quotient.lift (fun a => mk (a.1.scale μ) (a.2.scale hμ))
      (fun _ _ (h : OrientedTimeTree.Iso _ _) => mk_eq_mk.2 (h.scale μ)) t
  else t

theorem scale_mk {μ : ℝ} (hμ : 0 < μ) (o : OrientedTimeTree ι) (ho : o.WellFormed) :
    scale μ (mk o ho) = mk (o.scale μ) (ho.scale hμ) := by
  rw [scale, dif_pos hμ]
  rfl

/-- **The likelihood of a time-tree under a clock rate `μ > 0`** is that of the tree scaled by
`μ`. -/
theorem likelihood_smul {μ : ℝ} (hμ : 0 < μ) (Q : Matrix S S ℝ) (π : S → ℝ) (y : ι → S → ℝ)
    (t : TimeTree ι) : likelihood (μ • Q) π y t = likelihood Q π y (scale μ t) := by
  obtain ⟨o, ho, rfl⟩ := exists_rep t
  rw [scale_mk hμ, likelihood_mk, likelihood_mk, OrientedTimeTree.likelihood_smul]

theorem alignmentLik_smul {m : ℕ} {μ : ℝ} (hμ : 0 < μ) (Q : Matrix S S ℝ) (π : S → ℝ)
    (y : Fin m → ι → S → ℝ) (t : TimeTree ι) :
    alignmentLik (μ • Q) π y t = alignmentLik Q π y (scale μ t) := by
  unfold alignmentLik
  simp_rw [likelihood_smul hμ]

end TimeTree

end PhyloLean
