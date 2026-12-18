import PhyloLean.BirthDeath.Forward.OneSampleSA
import PhyloLean.BirthDeath.Forward.Density

/-!
# The density of the reconstructed tree with sampled ancestors

The analogue of `Density` for the process with removal probability `r` (`ProcessSA`). A sampled
ancestor at height `y` over the outcome `a` of its continuing lineage is the planar outcome
`Planar.sa y a = join y (tip y) a`: a tip whose height equals the gap to its right. So a planar
tree with `m + 1` tips (tip heights `s 0, …, s m`, gaps `H 0, …, H (m-1)`) carries a set `D` of
positions `k < m` at which tip `k` is a sampled ancestor, `s k = H k`. These are a null set for
the reference measure of `Density`, so the reference measure has one component for each `D`
(`saVec m D`): for `k ∈ D` the tip height is the gap height `H k` (`PlanarVec.tie D`), for `k ∉ D`
it has the law `ρ δ₀ + ψ · Leb` of `tipMeasure`; every gap is Lebesgue. With respect to it the
density is

  `g(h) · ∏_{j ∉ D} λ g(Hⱼ) · ∏_{k ∈ D} ψ (1 - r) · ∏_{i ∉ D} τ(sᵢ) / g(sᵢ)`,

`τ(s) = r + (1 - r) p₀(s)` for `s > 0` and `τ(0) = 1`, on valid trees with `s k = H k` for `k ∈ D`
(`bdsrTreeDens`). A sampled ancestor closes an edge and opens one, and contributes only its
sampling factor `ψ (1 - r)`; a fossil tip is sampled, and then removed or has no further sampled
descendant. At `r = 1` only `D = ∅` has positive density, and it is the density of `Density`
(`bdsrTreeDens_one_empty`, `bdsrTreeDens_one_of_nonempty`).

The proof is the induction of `Density`, on the number of tips. The root decomposition
(`bdsrLaw_root`) has two kinds of root: a birth at `x`, density `λ g(h)/g(x)`, over two independent
subtrees (`map_cat_saVec`, `bdsrTreeDens_cat`), and a sampled ancestor at `x`, density
`ψ (1 - r) g(h)/g(x)`, over one subtree, with its tip at `x` on the left (`map_catSA_saVec`,
`bdsrTreeDens_catSA`). A root at `k ∈ D` with `k > 0` is impossible (`not_rootAt_of_mem`), so the
components `(D, k)` of the reference measure are matched with the pieces of the decomposition by
two bijections of sets of positions (`sum_birth_reindex`, `sum_sa_reindex`).

| Object | Meaning |
|---|---|
| `piVec a b m` | the product measure on planar trees, `a i` on tip `i` and `b j` on gap `j` |
| `PlanarVec.tie D w` | `w` with tip `k` moved to the height of gap `k`, for `k ∈ D` |
| `saVec rho psi m D` | **the reference measure of the component with sampled ancestors at `D`** |
| `PlanarVec.ValidSA D h w` | a valid tree with `s k = H k` for `k ∈ D` |
| `saTipFac` | `τ(s) / g(s)` |
| `bdsrTreeDens lam mu psi rho r m D h` | **the density** |
| `bdsrTreeMeasure lam mu psi rho r m h` | the sum over `D` of `saVec m D` with the density `bdsrTreeDens m D` |

| Theorem | Statement |
|---|---|
| `map_cat_piVec` | joining at the root preserves product measures |
| `map_cat_saVec`, `map_catSA_saVec` | joining at a birth root, and at a sampled-ancestor root, preserves the reference measures |
| `bdsrTreeDens_cat`, `bdsrTreeDens_catSA` | the density at the root telescopes, for each kind of root |
| `bdsrLaw_tree_zero` | one tip, from the one-sample law `bdsrOne_eq_bdsrOneG` |
| `bdsrLaw_tree_succ` | the inductive step, from the root decomposition `bdsrLaw_root` |
| `bdsrLaw_tree` | **the law of the reconstructed tree with `m + 1` samples is `∑_D saVec m D` with the density `bdsrTreeDens m D`** |
| `saVec_empty`, `bdsrTreeDens_one_empty`, `bdsrTreeDens_one_of_nonempty`, `bdsrTreeMeasure_one` | **at `r = 1` this is `bdsLaw_tree`**: `vecMeasure` with the density `bdsTreeDens` |
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### Product measures on planar trees, and joining at the root -/

/-- The product measure on planar trees with `m + 1` tips with the measure `a i` on tip `i` and
`b j` on gap `j`. -/
noncomputable def piVec (a b : ℕ → Measure ℝ) (m : ℕ) : Measure (PlanarVec m) :=
  Measure.pi (Sum.elim (fun i : Fin (m + 1) => a i) (fun j : Fin m => b j))

instance sigmaFinite_sumElim {m : ℕ} (f : Fin (m + 1) → Measure ℝ) (g : Fin m → Measure ℝ)
    [∀ i, SigmaFinite (f i)] [∀ j, SigmaFinite (g j)] (x : PlanarIdx m) :
    SigmaFinite (Sum.elim f g x) := by
  rcases x with i | j
  · simp only [Sum.elim_inl]; infer_instance
  · simp only [Sum.elim_inr]; infer_instance

instance (a b : ℕ → Measure ℝ) [∀ i, SigmaFinite (a i)] [∀ j, SigmaFinite (b j)] (m : ℕ) :
    SigmaFinite (piVec a b m) := by
  unfold piVec; infer_instance

theorem piVec_congr {a a' b b' : ℕ → Measure ℝ} {m : ℕ} (ha : ∀ i, i < m + 1 → a i = a' i)
    (hb : ∀ j, j < m → b j = b' j) : piVec a b m = piVec a' b' m := by
  unfold piVec
  congr 1
  funext x
  rcases x with i | j
  · exact ha i i.isLt
  · exact hb j j.isLt

/-- **Joining at the root preserves product measures**: the root gap from `b k`, the left tree
from the measures at positions `0, …, k`, the right one from those at `k + 1, …`. -/
theorem map_cat_piVec (a b : ℕ → Measure ℝ) [∀ i, SigmaFinite (a i)] [∀ j, SigmaFinite (b j)]
    {m k : ℕ} (hk : k ≤ m) :
    ((b k).prod ((piVec a b k).prod
      (piVec (fun i => a (k + 1 + i)) (fun j => b (k + 1 + j)) (m - k)))).map (PlanarVec.cat m k)
      = piVec a b (m + 1) := by
  unfold piVec
  beta_reduce
  refine (Measure.pi_eq fun s hs => ?_).symm
  let s1 : PlanarIdx k → Set ℝ
    | .inl i => s (.inl ⟨i, by omega⟩)
    | .inr j => s (.inr ⟨j, by omega⟩)
  let s2 : PlanarIdx (m - k) → Set ℝ
    | .inl i => s (.inl ⟨k + 1 + i, by omega⟩)
    | .inr j => s (.inr ⟨k + 1 + j, by omega⟩)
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
        · have := H (.inr ⟨k + 1 + j, by omega⟩)
          simp only [PlanarVec.cat, show ¬ k + 1 + (j : ℕ) < k by omega,
            show ¬ k + 1 + (j : ℕ) = k by omega, ↓reduceDIte] at this
          have e : (⟨k + 1 + (j : ℕ) - k - 1, by omega⟩ : Fin (m - k)) = j :=
            Fin.ext (by simp only; omega)
          rw [e] at this
          exact this
    · rintro ⟨hx, h1, h2⟩ i
      rcases i with i | j
      · by_cases hi : (i : ℕ) < k + 1
        · simp only [PlanarVec.cat, hi, ↓reduceDIte]
          exact h1 (.inl ⟨i, hi⟩)
        · simp only [PlanarVec.cat, hi, ↓reduceDIte]
          have := h2 (.inl ⟨i - (k + 1), by omega⟩)
          have e : (⟨k + 1 + (i - (k + 1)), by omega⟩ : Fin (m + 1 + 1)) = i :=
            Fin.ext (by simp; omega)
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
            have e : (⟨k + 1 + (j - k - 1), by omega⟩ : Fin (m + 1)) = j :=
              Fin.ext (by simp; omega)
            simpa [s2, e] using this
  have hT : ∏ i : Fin (m + 1 + 1), a i (s (.inl i))
      = (∏ i : Fin (k + 1), a i (s (.inl ⟨i, by omega⟩))) *
        ∏ i : Fin (m - k + 1), a (k + 1 + i) (s (.inl ⟨k + 1 + i, by omega⟩)) :=
    Fin.prod_split (show (k + 1) + (m - k + 1) = m + 1 + 1 by omega) _
  have hG' : ∀ n n' (hn : n < m + 1) (hn' : n' < m + 1), n = n' →
      b n (s (.inr ⟨n, hn⟩)) = b n' (s (.inr ⟨n', hn'⟩)) := by
    rintro n n' hn hn' rfl; rfl
  have hG : ∏ j : Fin (m + 1), b j (s (.inr j))
      = (∏ j : Fin k, b j (s (.inr ⟨j, by omega⟩))) * (b k (s (.inr ⟨k, by omega⟩)) *
        ∏ j : Fin (m - k), b (k + 1 + j) (s (.inr ⟨k + 1 + j, by omega⟩))) := by
    rw [Fin.prod_split (show k + (m - k + 1) = m + 1 by omega), Fin.prod_univ_succ]
    congr 2
    refine Finset.prod_congr rfl fun j _ => hG' _ _ _ _ ?_
    simp only [Fin.val_succ]; omega
  rw [Measure.map_apply (PlanarVec.measurable_cat m k) (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hT, hG]
  simp only [s1, s2]
  ring

/-- A product measure on the trees with one tip, a point mass on the tip, is a point mass. -/
theorem piVec_zero_dirac {a b : ℕ → Measure ℝ} [∀ i, SigmaFinite (a i)] [∀ j, SigmaFinite (b j)]
    (ha : a 0 = Measure.dirac 0) : piVec a b 0 = Measure.dirac (fun _ => 0) := by
  unfold piVec
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Fintype.prod_sum_type, Fin.prod_univ_one,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  simp only [Sum.elim_inl, Fin.val_zero, ha, Measure.dirac_apply' _ (hs _)]
  by_cases h0 : (0 : ℝ) ∈ s (.inl 0)
  · rw [indicator_of_mem h0, indicator_of_mem]
    · rfl
    · intro i _
      rcases i with i | j
      · rwa [Fin.fin_one_eq_zero i]
      · exact j.elim0
  · rw [indicator_of_notMem h0, indicator_of_notMem]
    exact fun hm => h0 (hm (.inl 0) (mem_univ _))

/-! ### Sampled ancestors: tying a tip to its gap -/

namespace PlanarVec

/-- `w` with tip `k` moved to the height of gap `k`, for `k ∈ D`: the tips at the positions `D`
are sampled ancestors. -/
noncomputable def tie {m : ℕ} (D : Finset ℕ) (w : PlanarVec m) : PlanarVec m
  | .inl i => if (i : ℕ) ∈ D then w.gapH i else w (.inl i)
  | .inr j => w (.inr j)

theorem measurable_tie (m : ℕ) (D : Finset ℕ) : Measurable (tie (m := m) D) := by
  refine measurable_pi_iff.2 fun x => ?_
  rcases x with i | j
  · simp only [tie]; split
    · exact measurable_gapH m i
    · exact measurable_pi_apply _
  · exact measurable_pi_apply _

theorem tie_empty {m : ℕ} (w : PlanarVec m) : tie ∅ w = w := by
  funext x; rcases x with i | j <;> simp [tie]

theorem gapH_tie {m : ℕ} (D : Finset ℕ) (w : PlanarVec m) (j : ℕ) : (tie D w).gapH j = w.gapH j := by
  unfold gapH; split <;> rfl

/-- Tying commutes with joining at a birth root. -/
theorem cat_tie {m k : ℕ} (hk : k ≤ m) {D1 D2 : Finset ℕ} (hD1 : ∀ i ∈ D1, i < k)
    (x : ℝ) (z1 : PlanarVec k) (z2 : PlanarVec (m - k)) :
    cat m k (x, tie D1 z1, tie D2 z2) = tie (D1 ∪ D2.image (· + (k + 1))) (cat m k (x, z1, z2)) := by
  funext v
  rcases v with i | j
  · by_cases hi : (i : ℕ) < k + 1
    · have hmem : (i : ℕ) ∈ D1 ∪ D2.image (· + (k + 1)) ↔ (i : ℕ) ∈ D1 := by
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (h | ⟨a, -, ha⟩)
          · exact h
          · omega
        · exact Or.inl
      simp only [cat, tie, hi, ↓reduceDIte, hmem]
      split_ifs with h1
      · have := hD1 _ h1
        rw [show (cat m k (x, z1, z2)).gapH i = z1.gapH i from gapH_cat_left hk x z1 z2 this]
      · rfl
    · obtain ⟨i', hi'⟩ : ∃ i', (i : ℕ) = k + 1 + i' := ⟨i - (k + 1), by omega⟩
      have hmem : (i : ℕ) ∈ D1 ∪ D2.image (· + (k + 1)) ↔ i' ∈ D2 := by
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (h | ⟨a, ha, ha'⟩)
          · have := hD1 _ h; omega
          · rwa [show i' = a by omega]
        · intro h; exact Or.inr ⟨i', h, by omega⟩
      simp only [cat, tie, hi, ↓reduceDIte, hmem]
      have hidx : (i : ℕ) - (k + 1) = i' := by omega
      simp only [hidx]
      split_ifs with h1
      · rw [show (i : ℕ) = k + 1 + i' from hi', gapH_cat_right hk x z1 z2]
      · rfl
  · simp only [cat, tie]

/-- Tying commutes with joining at a sampled-ancestor root: the tip on the left is tied to the
root. -/
theorem tie_catSA {m : ℕ} {D2 : Finset ℕ} (x : ℝ) (c : PlanarVec 0) (z2 : PlanarVec m) :
    tie (insert 0 (D2.image (· + 1))) (cat m 0 (x, c, z2)) = cat m 0 (x, one x, tie D2 z2) := by
  funext v
  rcases v with i | j
  · by_cases hi : (i : ℕ) = 0
    · have h0 : (i : ℕ) ∈ insert 0 (D2.image (· + 1)) := by simp [hi]
      simp only [tie, h0, ↓reduceIte, cat, show (i : ℕ) < 0 + 1 by omega, ↓reduceDIte, one]
      rw [hi]
      exact gapH_cat_root (Nat.zero_le m) x c z2
    · obtain ⟨i', hi'⟩ : ∃ i', (i : ℕ) = 0 + 1 + i' := ⟨i - 1, by omega⟩
      have hmem : (i : ℕ) ∈ insert 0 (D2.image (· + 1)) ↔ i' ∈ D2 := by
        simp only [Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro (h | ⟨a, ha, ha'⟩)
          · omega
          · rwa [show i' = a by omega]
        · intro h; exact Or.inr ⟨i', h, by omega⟩
      have hlt : ¬ (i : ℕ) < 0 + 1 := by omega
      have hidx : (i : ℕ) - (0 + 1) = i' := by omega
      simp only [tie, hmem, cat, hlt, ↓reduceDIte, hidx]
      split_ifs with h1
      · rw [show (i : ℕ) = 0 + 1 + i' from hi', gapH_cat_right (Nat.zero_le m) x c z2]
      · rfl
  · simp only [cat, tie]
    split_ifs with h1 h2
    · exact absurd h1 (Nat.not_lt_zero _)
    · rfl
    · rfl

end PlanarVec

/-- The measure of the tip at position `i`: a point mass (a dummy, overwritten by `tie`) for a
sampled ancestor, `tipMeasure` otherwise. -/
noncomputable def tipCoord (rho psi : ℝ) (D : Finset ℕ) (i : ℕ) : Measure ℝ :=
  if i ∈ D then Measure.dirac 0 else tipMeasure rho psi

instance (rho psi : ℝ) (D : Finset ℕ) (i : ℕ) : SigmaFinite (tipCoord rho psi D i) := by
  unfold tipCoord; split <;> infer_instance

/-- **The reference measure of planar trees with `m + 1` tips with sampled ancestors at `D`**: tip
`k ∈ D` at the height of gap `k`, the other tips from `tipMeasure`, the gaps Lebesgue. -/
noncomputable def saVec (rho psi : ℝ) (m : ℕ) (D : Finset ℕ) : Measure (PlanarVec m) :=
  (piVec (tipCoord rho psi D) (fun _ => volume) m).map (PlanarVec.tie D)

instance (rho psi : ℝ) (m : ℕ) (D : Finset ℕ) : SFinite (saVec rho psi m D) := by
  unfold saVec; infer_instance

/-- **With no sampled ancestors the reference measure is that of `Density`.** -/
theorem saVec_empty (rho psi : ℝ) (m : ℕ) : saVec rho psi m ∅ = vecMeasure rho psi m := by
  have e : PlanarVec.tie (m := m) ∅ = id := funext PlanarVec.tie_empty
  rw [saVec, e, Measure.map_id, piVec, vecMeasure]
  congr 1

theorem prod_map_right' {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν] {g : β → γ}
    (hg : Measurable g) : μ.prod (ν.map g) = (μ.prod ν).map (Prod.map id g) := by
  conv_lhs => rw [← Measure.map_id (μ := μ)]
  exact Measure.map_prod_map _ _ measurable_id hg

/-- **Joining at a birth root preserves the reference measures**: sampled ancestors at `D1` on the
left and `D2` on the right give sampled ancestors at `D1 ∪ (D2 + k + 1)`. -/
theorem map_cat_saVec (rho psi : ℝ) {m k : ℕ} (hk : k ≤ m) {D1 D2 : Finset ℕ}
    (hD1 : ∀ i ∈ D1, i < k) :
    (volume.prod ((saVec rho psi k D1).prod (saVec rho psi (m - k) D2))).map (PlanarVec.cat m k)
      = saVec rho psi (m + 1) (D1 ∪ D2.image (· + (k + 1))) := by
  set D := D1 ∪ D2.image (· + (k + 1))
  have hm1 := PlanarVec.measurable_tie k D1
  have hm2 := PlanarVec.measurable_tie (m - k) D2
  have hc := PlanarVec.measurable_cat m k
  have e1 : piVec (tipCoord rho psi D1) (fun _ => volume) k
      = piVec (tipCoord rho psi D) (fun _ => volume) k := by
    refine piVec_congr (fun i hi => ?_) fun _ _ => rfl
    have : i ∈ D1 ↔ i ∈ D := by
      simp only [D, Finset.mem_union, Finset.mem_image]
      constructor
      · exact Or.inl
      · rintro (h | ⟨a, -, ha⟩)
        · exact h
        · omega
    simp only [tipCoord, this]
  have e2 : piVec (tipCoord rho psi D2) (fun _ => volume) (m - k)
      = piVec (fun i => tipCoord rho psi D (k + 1 + i)) (fun _ => volume) (m - k) := by
    refine piVec_congr (fun i _ => ?_) fun _ _ => rfl
    have : i ∈ D2 ↔ k + 1 + i ∈ D := by
      simp only [D, Finset.mem_union, Finset.mem_image]
      constructor
      · intro h; exact Or.inr ⟨i, h, by omega⟩
      · rintro (h | ⟨a, ha, ha'⟩)
        · have := hD1 _ h; omega
        · rwa [show i = a by omega]
    simp only [tipCoord, this]
  rw [saVec, saVec, saVec, Measure.map_prod_map _ _ hm1 hm2, prod_map_right' _ _ (hm1.prodMap hm2),
    Measure.map_map hc (measurable_id.prodMap (hm1.prodMap hm2)), e1, e2]
  have hfun : PlanarVec.cat m k ∘ Prod.map id (Prod.map (PlanarVec.tie D1) (PlanarVec.tie D2))
      = PlanarVec.tie D ∘ PlanarVec.cat m k := by
    funext p
    obtain ⟨x, z1, z2⟩ := p
    exact PlanarVec.cat_tie hk hD1 x z1 z2
  rw [hfun, ← Measure.map_map (PlanarVec.measurable_tie _ D) hc]
  congr 1
  exact map_cat_piVec (tipCoord rho psi D) (fun _ => volume) hk

/-- Joining a sampled ancestor at `x`, on the left, to a tree below it. -/
noncomputable def PlanarVec.catSA (m : ℕ) (p : ℝ × PlanarVec m) : PlanarVec (m + 1) :=
  PlanarVec.cat m 0 (p.1, PlanarVec.one p.1, p.2)

theorem PlanarVec.measurable_catSA (m : ℕ) : Measurable (PlanarVec.catSA m) :=
  (PlanarVec.measurable_cat m 0).comp
    (measurable_fst.prodMk ((PlanarVec.measurable_one.comp measurable_fst).prodMk measurable_snd))

/-- **Joining at a sampled-ancestor root preserves the reference measures**: sampled ancestors at
`D2` below give sampled ancestors at `{0} ∪ (D2 + 1)`. -/
theorem map_catSA_saVec (rho psi : ℝ) {m : ℕ} (D2 : Finset ℕ) :
    (volume.prod (saVec rho psi m D2)).map (PlanarVec.catSA m)
      = saVec rho psi (m + 1) (insert 0 (D2.image (· + 1))) := by
  set D := insert 0 (D2.image (· + 1))
  have hm2 := PlanarVec.measurable_tie m D2
  have hc := PlanarVec.measurable_cat m 0
  have h0 : tipCoord rho psi D 0 = Measure.dirac 0 := by simp [tipCoord, D]
  have e2 : piVec (fun i => tipCoord rho psi D (0 + 1 + i)) (fun _ => volume) (m - 0)
      = piVec (tipCoord rho psi D2) (fun _ => volume) m := by
    refine piVec_congr (fun i _ => ?_) fun _ _ => rfl
    have : 0 + 1 + i ∈ D ↔ i ∈ D2 := by
      simp only [D, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (h | ⟨a, ha, ha'⟩)
        · omega
        · rwa [show i = a by omega]
      · intro h; exact Or.inr ⟨i, h, by omega⟩
    simp only [tipCoord, this]
  set c : PlanarVec 0 := fun _ => 0
  have hmc : Measurable fun p : ℝ × PlanarVec m => (p.1, (c, p.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hpre := map_cat_piVec (tipCoord rho psi D) (fun _ => volume) (Nat.zero_le m)
  rw [piVec_zero_dirac h0, e2, Measure.dirac_prod, prod_map_right' _ _ measurable_prodMk_left,
    Measure.map_map hc (measurable_id.prodMap measurable_prodMk_left)] at hpre
  rw [show saVec rho psi (m + 1) D
      = (piVec (tipCoord rho psi D) (fun _ => volume) (m + 1)).map (PlanarVec.tie D) from rfl,
    ← hpre, Measure.map_map (PlanarVec.measurable_tie _ D)
    (hc.comp (measurable_id.prodMap measurable_prodMk_left)), saVec,
    prod_map_right' _ _ hm2, Measure.map_map (PlanarVec.measurable_catSA m) (measurable_id.prodMap hm2)]
  congr 1
  funext p
  obtain ⟨x, z2⟩ := p
  exact (PlanarVec.tie_catSA x c z2).symm

/-! ### The density -/

/-- The factor of a tip at height `s` that is not a sampled ancestor: `τ(s) / g(s)`, with
`τ(s) = r + (1 - r) p₀(s)` before the present (sampled, then removed or with no further sampled
descendant) and `τ(0) = 1` at the present. -/
noncomputable def saTipFac (lam mu psi rho r s : ℝ) : ℝ :=
  (if s = 0 then 1 else r + (1 - r) * bdsP0 lam mu psi rho s) / bdsG lam mu psi rho s

theorem measurable_saTipFac (lam mu psi rho r : ℝ) : Measurable (saTipFac lam mu psi rho r) :=
  (Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_const.add (measurable_const.mul measurable_bdsP0))).div measurable_bdsG'

/-- The factor of gap `j`: `ψ (1 - r)` for a sampled ancestor, `λ g(v)` for a birth. -/
noncomputable def saGapF (lam mu psi rho r : ℝ) (D : Finset ℕ) (j : ℕ) (v : ℝ) : ℝ≥0∞ :=
  if j ∈ D then ENNReal.ofReal (psi * (1 - r)) else ENNReal.ofReal (lam * bdsG lam mu psi rho v)

/-- The factor of tip `i`: `1` for a sampled ancestor (its factor is that of its gap), `τ / g`
otherwise. -/
noncomputable def saTipF (lam mu psi rho r : ℝ) (D : Finset ℕ) (i : ℕ) (v : ℝ) : ℝ≥0∞ :=
  if i ∈ D then 1 else ENNReal.ofReal (saTipFac lam mu psi rho r v)

theorem measurable_saGapF (lam mu psi rho r : ℝ) (D : Finset ℕ) (j : ℕ) :
    Measurable (saGapF lam mu psi rho r D j) := by
  unfold saGapF; split
  · exact measurable_const
  · exact ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_bdsG')

theorem measurable_saTipF (lam mu psi rho r : ℝ) (D : Finset ℕ) (i : ℕ) :
    Measurable (saTipF lam mu psi rho r D i) := by
  unfold saTipF; split
  · exact measurable_const
  · exact ENNReal.measurable_ofReal.comp (measurable_saTipFac lam mu psi rho r)

namespace PlanarVec

/-- A valid tree below `h` whose tips at the positions `D` are sampled ancestors: at the height of
the gap to their right. -/
def ValidSA {m : ℕ} (D : Finset ℕ) (h : ℝ) (w : PlanarVec m) : Prop :=
  Valid h w ∧ ∀ j, j < m → j ∈ D → w.tipH j = w.gapH j

theorem measurableSet_validSA (m : ℕ) (D : Finset ℕ) :
    MeasurableSet {p : ℝ × PlanarVec m | ValidSA D p.1 p.2} := by
  have e : {p : ℝ × PlanarVec m | ValidSA D p.1 p.2} = {p | Valid p.1 p.2} ∩
      {p | ∀ j, j < m → j ∈ D → p.2.tipH j = p.2.gapH j} := rfl
  rw [e]
  refine (measurableSet_valid m).inter ?_
  refine measurableSet_setOfPred.2 (Measurable.forall fun j => measurable_const.imp
    (measurable_const.imp ?_))
  exact measurableSet_setOfPred.1 (measurableSet_eq_fun ((measurable_tipH m j).comp measurable_snd)
    ((measurable_gapH m j).comp measurable_snd))

/-- A root at a sampled ancestor other than the first tip is impossible: its tip would be above
the gap to its left. -/
theorem not_rootAt_of_mem {m k : ℕ} {D : Finset ℕ} {h : ℝ} {w : PlanarVec m} (hw : ValidSA D h w)
    (hkm : k < m) (hk0 : 0 < k) (hkD : k ∈ D) : ¬ RootAt k w := by
  intro hr
  have h1 := hw.2 k hkm hkD
  have h2 := (hw.1.2.2.1 (k - 1) (by omega)).2
  rw [show k - 1 + 1 = k by omega] at h2
  have h3 := hr (k - 1) (by omega) (by omega)
  linarith

section CatViews'

variable {m k : ℕ} (hk : k ≤ m) (x : ℝ) (z1 : PlanarVec k) (z2 : PlanarVec (m - k))
include hk

theorem prod_cat_inr' {M : Type*} [CommMonoid M] (F : ℕ → ℝ → M) :
    ∏ j : Fin (m + 1), F j (cat m k (x, z1, z2) (.inr j))
      = (∏ j : Fin k, F j (z1 (.inr j))) *
        (F k x * ∏ j : Fin (m - k), F (k + 1 + j) (z2 (.inr j))) := by
  rw [Fin.prod_split (show k + (m - k + 1) = m + 1 by omega), Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_)
    (congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ => ?_))
  · simp [cat, j.isLt]
  · simp [cat]
  · simp only [cat, Fin.val_succ, show ¬ k + ((j : ℕ) + 1) < k by omega,
      show ¬ k + ((j : ℕ) + 1) = k by omega, ↓reduceDIte]
    exact congrArg₂ F (by omega) (congrArg z2 (congrArg Sum.inr (Fin.ext (by simp only; omega))))

theorem prod_cat_inl' {M : Type*} [CommMonoid M] (F : ℕ → ℝ → M) :
    ∏ i : Fin (m + 1 + 1), F i (cat m k (x, z1, z2) (.inl i))
      = (∏ i : Fin (k + 1), F i (z1 (.inl i))) *
        ∏ i : Fin (m - k + 1), F (k + 1 + i) (z2 (.inl i)) := by
  rw [Fin.prod_split (show (k + 1) + (m - k + 1) = m + 1 + 1 by omega)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun i _ => ?_)
  · simp [cat, i.isLt]
  · simp only [cat, show ¬ k + 1 + (i : ℕ) < k + 1 by omega, ↓reduceDIte]
    exact congrArg (F _) (congrArg z2 (congrArg Sum.inl (Fin.ext (by simp))))

end CatViews'

end PlanarVec

theorem mem_shiftUnion_left {k : ℕ} {D1 D2 : Finset ℕ} {i : ℕ} (hi : i < k + 1) :
    i ∈ D1 ∪ D2.image (· + (k + 1)) ↔ i ∈ D1 := by
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, -, ha⟩)
    · exact h
    · omega
  · exact Or.inl

theorem mem_shiftUnion_right {k : ℕ} {D1 D2 : Finset ℕ} (hD1 : ∀ i ∈ D1, i < k) (i : ℕ) :
    k + 1 + i ∈ D1 ∪ D2.image (· + (k + 1)) ↔ i ∈ D2 := by
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, ha, ha'⟩)
    · have := hD1 _ h; omega
    · rwa [show i = a by omega]
  · intro h; exact Or.inr ⟨i, h, by omega⟩

theorem mem_insertShift_zero {D2 : Finset ℕ} : 0 ∈ insert 0 (D2.image (· + 1)) :=
  Finset.mem_insert_self _ _

theorem mem_insertShift {D2 : Finset ℕ} (i : ℕ) :
    0 + 1 + i ∈ insert 0 (D2.image (· + 1)) ↔ i ∈ D2 := by
  simp only [Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, ha, ha'⟩)
    · omega
    · rwa [show i = a by omega]
  · intro h; exact Or.inr ⟨i, h, by omega⟩

/-- The product of the density factors, with sampled ancestors at `D`:
`g h · ∏_{j ∉ D} λ g(Hⱼ) · ∏_{k ∈ D} ψ (1 - r) · ∏_{i ∉ D} τ(sᵢ) / g(sᵢ)`. -/
noncomputable def bdsrTreeProd (lam mu psi rho r : ℝ) (m : ℕ) (D : Finset ℕ)
    (p : ℝ × PlanarVec m) : ℝ≥0∞ :=
  ENNReal.ofReal (bdsG lam mu psi rho p.1) *
    (∏ j : Fin m, saGapF lam mu psi rho r D j (p.2 (.inr j))) *
    ∏ i : Fin (m + 1), saTipF lam mu psi rho r D i (p.2 (.inl i))

/-- **The density of the reconstructed tree with `m + 1` samples, sampled ancestors at `D`, from a
lineage at height `h`**: `bdsrTreeProd` on valid trees with the tips at `D` tied to their gaps,
with respect to `saVec m D`. -/
noncomputable def bdsrTreeDens (lam mu psi rho r : ℝ) (m : ℕ) (D : Finset ℕ) (h : ℝ)
    (w : PlanarVec m) : ℝ≥0∞ :=
  {p : ℝ × PlanarVec m | PlanarVec.ValidSA D p.1 p.2}.indicator
    (bdsrTreeProd lam mu psi rho r m D) (h, w)

section DensityFacts

variable {lam mu psi rho r : ℝ}

theorem measurable_bdsrTreeProd (lam mu psi rho r : ℝ) (m : ℕ) (D : Finset ℕ) :
    Measurable (bdsrTreeProd lam mu psi rho r m D) := by
  unfold bdsrTreeProd
  refine ((ENNReal.measurable_ofReal.comp (measurable_bdsG'.comp measurable_fst)).mul
    (Finset.measurable_prod _ fun j _ => ?_)).mul (Finset.measurable_prod _ fun i _ => ?_)
  · exact (measurable_saGapF lam mu psi rho r D j).comp
      ((measurable_pi_apply _).comp measurable_snd)
  · exact (measurable_saTipF lam mu psi rho r D i).comp
      ((measurable_pi_apply _).comp measurable_snd)

theorem measurable_bdsrTreeDens (lam mu psi rho r : ℝ) (m : ℕ) (D : Finset ℕ) :
    Measurable fun p : ℝ × PlanarVec m => bdsrTreeDens lam mu psi rho r m D p.1 p.2 :=
  (measurable_bdsrTreeProd lam mu psi rho r m D).indicator (PlanarVec.measurableSet_validSA m D)

theorem measurable_bdsrTreeDens_right (lam mu psi rho r : ℝ) (m : ℕ) (D : Finset ℕ) (h : ℝ) :
    Measurable (bdsrTreeDens lam mu psi rho r m D h) :=
  (measurable_bdsrTreeDens lam mu psi rho r m D).comp (measurable_const.prodMk measurable_id)

theorem bdsrTreeDens_of_valid {m : ℕ} {D : Finset ℕ} {h : ℝ} {w : PlanarVec m}
    (hw : PlanarVec.ValidSA D h w) :
    bdsrTreeDens lam mu psi rho r m D h w = bdsrTreeProd lam mu psi rho r m D (h, w) :=
  indicator_of_mem (s := {p : ℝ × PlanarVec m | PlanarVec.ValidSA D p.1 p.2}) hw _

theorem bdsrTreeDens_of_not_valid {m : ℕ} {D : Finset ℕ} {h : ℝ} {w : PlanarVec m}
    (hw : ¬ PlanarVec.ValidSA D h w) : bdsrTreeDens lam mu psi rho r m D h w = 0 :=
  indicator_of_notMem (s := {p : ℝ × PlanarVec m | PlanarVec.ValidSA D p.1 p.2}) hw _

/-- Two valid trees below `x`, joined at a birth `x < h`, give a valid tree with its root at `k`,
and conversely. -/
theorem validSA_cat_iff {m k : ℕ} (hk : k ≤ m) {D1 D2 : Finset ℕ} (hD1 : ∀ i ∈ D1, i < k)
    {h x : ℝ} {z1 : PlanarVec k} {z2 : PlanarVec (m - k)} :
    (PlanarVec.ValidSA (D1 ∪ D2.image (· + (k + 1))) h (PlanarVec.cat m k (x, z1, z2)) ∧
      PlanarVec.RootAt k (PlanarVec.cat m k (x, z1, z2))) ↔
      x ∈ Ioo 0 h ∧ PlanarVec.ValidSA D1 x z1 ∧ PlanarVec.ValidSA D2 x z2 := by
  have T1 := fun {i} (hi : i < k + 1) => PlanarVec.tipH_cat_left hk x z1 z2 hi
  have T2 := PlanarVec.tipH_cat_right hk x z1 z2
  have G1 := fun {j} (hj : j < k) => PlanarVec.gapH_cat_left hk x z1 z2 hj
  have G2 := PlanarVec.gapH_cat_right hk x z1 z2
  constructor
  · rintro ⟨⟨hv, ht⟩, hr⟩
    obtain ⟨hx, h1, h2⟩ := PlanarVec.of_valid_cat hk hv hr
    refine ⟨hx, ⟨h1, fun j hj hjD => ?_⟩, ⟨h2, fun j hj hjD => ?_⟩⟩
    · have := ht j (by omega) ((mem_shiftUnion_left (by omega)).2 hjD)
      rwa [T1 (by omega), G1 hj] at this
    · have := ht (k + 1 + j) (by omega) ((mem_shiftUnion_right hD1 j).2 hjD)
      rwa [T2, G2] at this
  · rintro ⟨hx, ⟨h1, t1⟩, ⟨h2, t2⟩⟩
    obtain ⟨hv, hr⟩ := PlanarVec.valid_cat hk hx h1 h2
    refine ⟨⟨hv, fun j hj hjD => ?_⟩, hr⟩
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · rw [T1 (by omega), G1 hjk]
      exact t1 j hjk ((mem_shiftUnion_left (by omega)).1 hjD)
    · exact absurd ((mem_shiftUnion_left (by omega)).1 hjD) fun h => by
        have := hD1 _ h; omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = k + 1 + j' := ⟨j - (k + 1), by omega⟩
      rw [T2, G2]
      exact t2 j' (by omega) ((mem_shiftUnion_right hD1 j').1 hjD)

/-- **The density at a birth root**: an edge from `h` down to a birth at `x`, of weight
`λ g(h) / g(x)`, over two subtrees from `x`, is the density of the joined tree with its root at
`k`. -/
theorem bdsrTreeDens_cat (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho)
    (hl : 0 ≤ lam) {m k : ℕ} (hk : k ≤ m) {D1 D2 : Finset ℕ} (hD1 : ∀ i ∈ D1, i < k)
    (h x : ℝ) (z1 : PlanarVec k) (z2 : PlanarVec (m - k)) :
    (Ioo 0 h).indicator (fun x => ENNReal.ofReal (lam * bdsG lam mu psi rho h /
        bdsG lam mu psi rho x)) x *
      (bdsrTreeDens lam mu psi rho r k D1 x z1 * bdsrTreeDens lam mu psi rho r (m - k) D2 x z2)
      = {w | PlanarVec.RootAt k w}.indicator
          (bdsrTreeDens lam mu psi rho r (m + 1) (D1 ∪ D2.image (· + (k + 1))) h)
          (PlanarVec.cat m k (x, z1, z2)) := by
  set D := D1 ∪ D2.image (· + (k + 1))
  by_cases H : x ∈ Ioo 0 h ∧ PlanarVec.ValidSA D1 x z1 ∧ PlanarVec.ValidSA D2 x z2
  · obtain ⟨hv, hr⟩ := (validSA_cat_iff hk hD1).2 H
    rw [indicator_of_mem H.1, indicator_of_mem (s := {w | PlanarVec.RootAt k w}) hr,
      bdsrTreeDens_of_valid H.2.1, bdsrTreeDens_of_valid H.2.2, bdsrTreeDens_of_valid hv]
    have hgx : 0 < bdsG lam mu psi rho x := bdsG_pos hc1 hc2 H.1.1.le
    have hgh : 0 < bdsG lam mu psi rho h := bdsG_pos hc1 hc2 (H.1.1.trans H.1.2).le
    have key : ENNReal.ofReal (lam * bdsG lam mu psi rho h / bdsG lam mu psi rho x) *
        ENNReal.ofReal (bdsG lam mu psi rho x) * ENNReal.ofReal (bdsG lam mu psi rho x)
        = ENNReal.ofReal (bdsG lam mu psi rho h) *
          ENNReal.ofReal (lam * bdsG lam mu psi rho x) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hgh.le]
      congr 1
      field_simp
    have hG1 : ∀ j : Fin k, saGapF lam mu psi rho r D j (z1 (.inr j))
        = saGapF lam mu psi rho r D1 j (z1 (.inr j)) := fun j => by
      simp only [D, saGapF, mem_shiftUnion_left (show (j : ℕ) < k + 1 by omega)]
    have hGk : saGapF lam mu psi rho r D k x = ENNReal.ofReal (lam * bdsG lam mu psi rho x) := by
      have : k ∉ D := fun h => by
        have := hD1 _ ((mem_shiftUnion_left (by omega)).1 h); omega
      simp only [D, saGapF, this, ↓reduceIte]
    have hG2 : ∀ j : Fin (m - k), saGapF lam mu psi rho r D (k + 1 + j) (z2 (.inr j))
        = saGapF lam mu psi rho r D2 j (z2 (.inr j)) := fun j => by
      simp only [D, saGapF, mem_shiftUnion_right hD1]
    have hT1 : ∀ i : Fin (k + 1), saTipF lam mu psi rho r D i (z1 (.inl i))
        = saTipF lam mu psi rho r D1 i (z1 (.inl i)) := fun i => by
      simp only [D, saTipF, mem_shiftUnion_left i.isLt]
    have hT2 : ∀ i : Fin (m - k + 1), saTipF lam mu psi rho r D (k + 1 + i) (z2 (.inl i))
        = saTipF lam mu psi rho r D2 i (z2 (.inl i)) := fun i => by
      simp only [D, saTipF, mem_shiftUnion_right hD1]
    unfold bdsrTreeProd
    simp only
    rw [PlanarVec.prod_cat_inr' hk x z1 z2 (saGapF lam mu psi rho r D),
      PlanarVec.prod_cat_inl' hk x z1 z2 (saTipF lam mu psi rho r D),
      Finset.prod_congr rfl fun j _ => hG1 j, hGk, Finset.prod_congr rfl fun j _ => hG2 j,
      Finset.prod_congr rfl fun i _ => hT1 i, Finset.prod_congr rfl fun i _ => hT2 i]
    generalize ENNReal.ofReal (lam * bdsG lam mu psi rho h / bdsG lam mu psi rho x) = A at key ⊢
    generalize ENNReal.ofReal (bdsG lam mu psi rho x) = B at key ⊢
    generalize ENNReal.ofReal (bdsG lam mu psi rho h) = C at key ⊢
    generalize ENNReal.ofReal (lam * bdsG lam mu psi rho x) = E at key ⊢
    calc _ = A * B * B * ((∏ j : Fin k, saGapF lam mu psi rho r D1 j (z1 (.inr j))) *
            (∏ i : Fin (k + 1), saTipF lam mu psi rho r D1 i (z1 (.inl i))) *
            (∏ j : Fin (m - k), saGapF lam mu psi rho r D2 j (z2 (.inr j))) *
            ∏ i : Fin (m - k + 1), saTipF lam mu psi rho r D2 i (z2 (.inl i))) := by ring
      _ = _ := by rw [key]; ring
  · have hR : {w | PlanarVec.RootAt k w}.indicator
        (bdsrTreeDens lam mu psi rho r (m + 1) D h) (PlanarVec.cat m k (x, z1, z2)) = 0 := by
      by_cases hr : PlanarVec.RootAt k (PlanarVec.cat m k (x, z1, z2))
      · rw [indicator_of_mem (s := {w | PlanarVec.RootAt k w}) hr]
        exact bdsrTreeDens_of_not_valid fun hv => H ((validSA_cat_iff hk hD1).1 ⟨hv, hr⟩)
      · exact indicator_of_notMem (s := {w | PlanarVec.RootAt k w}) hr _
    rw [hR]
    by_cases hx : x ∈ Ioo 0 h
    · rw [indicator_of_mem hx]
      by_cases h1 : PlanarVec.ValidSA D1 x z1
      · rw [bdsrTreeDens_of_not_valid (D := D2) (fun h2 => H ⟨hx, h1, h2⟩)]; simp
      · rw [bdsrTreeDens_of_not_valid h1]; simp
    · rw [indicator_of_notMem hx]; simp

/-- A sampled ancestor at `x < h` over a valid tree below `x` gives a valid tree with its root at
`0`, and conversely. -/
theorem validSA_catSA_iff {m : ℕ} {D2 : Finset ℕ} {h x : ℝ} {z2 : PlanarVec m} :
    (PlanarVec.ValidSA (insert 0 (D2.image (· + 1))) h (PlanarVec.catSA m (x, z2)) ∧
      PlanarVec.RootAt 0 (PlanarVec.catSA m (x, z2))) ↔
      x ∈ Ioo 0 h ∧ PlanarVec.ValidSA D2 x z2 := by
  have hk : 0 ≤ m := Nat.zero_le m
  have T1 := fun {i} (hi : i < 0 + 1) => PlanarVec.tipH_cat_left hk x (PlanarVec.one x) z2 hi
  have T2 := PlanarVec.tipH_cat_right hk x (PlanarVec.one x) z2
  have Gk := PlanarVec.gapH_cat_root hk x (PlanarVec.one x) z2
  have G2 := PlanarVec.gapH_cat_right hk x (PlanarVec.one x) z2
  have hone : (PlanarVec.one x).tipH 0 = x := by simp [PlanarVec.tipH, PlanarVec.one]
  unfold PlanarVec.catSA
  constructor
  · rintro ⟨⟨hv, ht⟩, hr⟩
    obtain ⟨hx, -, h2⟩ := PlanarVec.of_valid_cat hk hv hr
    refine ⟨hx, h2, fun j hj hjD => ?_⟩
    have := ht (0 + 1 + j) (by omega) ((mem_insertShift j).2 hjD)
    rwa [T2, G2] at this
  · rintro ⟨hx, h2, t2⟩
    obtain ⟨hv, hr⟩ := PlanarVec.valid_cat hk hx (valid_one.2 ⟨hx.1.le, le_rfl⟩) h2
    refine ⟨⟨hv, fun j hj hjD => ?_⟩, hr⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [T1 (by omega), hone, Gk]
    · obtain ⟨j', rfl⟩ : ∃ j', j = 0 + 1 + j' := ⟨j - 1, by omega⟩
      rw [T2, G2]
      exact t2 j' (by omega) ((mem_insertShift j').1 hjD)

/-- **The density at a sampled-ancestor root**: an edge from `h` down to a sampled ancestor at
`x`, of weight `ψ (1 - r) g(h) / g(x)`, over one subtree from `x`, is the density of the joined
tree with its root at `0`. -/
theorem bdsrTreeDens_catSA (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho)
    (hpr : 0 ≤ psi * (1 - r)) {m : ℕ} {D2 : Finset ℕ} (h x : ℝ) (z2 : PlanarVec m) :
    (Ioo 0 h).indicator (fun x => ENNReal.ofReal (psi * (1 - r) * bdsG lam mu psi rho h /
        bdsG lam mu psi rho x)) x * bdsrTreeDens lam mu psi rho r m D2 x z2
      = {w | PlanarVec.RootAt 0 w}.indicator
          (bdsrTreeDens lam mu psi rho r (m + 1) (insert 0 (D2.image (· + 1))) h)
          (PlanarVec.catSA m (x, z2)) := by
  set D := insert 0 (D2.image (· + 1))
  have hk : 0 ≤ m := Nat.zero_le m
  by_cases H : x ∈ Ioo 0 h ∧ PlanarVec.ValidSA D2 x z2
  · obtain ⟨hv, hr⟩ := validSA_catSA_iff.2 H
    rw [indicator_of_mem H.1, indicator_of_mem (s := {w | PlanarVec.RootAt 0 w}) hr,
      bdsrTreeDens_of_valid H.2, bdsrTreeDens_of_valid hv]
    have hgx : 0 < bdsG lam mu psi rho x := bdsG_pos hc1 hc2 H.1.1.le
    have hgh : 0 < bdsG lam mu psi rho h := bdsG_pos hc1 hc2 (H.1.1.trans H.1.2).le
    have key : ENNReal.ofReal (psi * (1 - r) * bdsG lam mu psi rho h / bdsG lam mu psi rho x) *
        ENNReal.ofReal (bdsG lam mu psi rho x)
        = ENNReal.ofReal (bdsG lam mu psi rho h) * ENNReal.ofReal (psi * (1 - r)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hgh.le]
      congr 1
      field_simp
    have hG0 : saGapF lam mu psi rho r D 0 x = ENNReal.ofReal (psi * (1 - r)) := by
      simp only [D, saGapF, mem_insertShift_zero, ↓reduceIte]
    have hG2 : ∏ j : Fin (m - 0), saGapF lam mu psi rho r D (0 + 1 + j) (z2 (.inr j))
        = ∏ j : Fin m, saGapF lam mu psi rho r D2 j (z2 (.inr j)) :=
      Finset.prod_congr rfl fun j _ => by simp only [D, saGapF, mem_insertShift]
    have hT1 : ∏ i : Fin (0 + 1), saTipF lam mu psi rho r D i (PlanarVec.one x (.inl i)) = 1 := by
      simp [saTipF, D]
    have hT2 : ∏ i : Fin (m - 0 + 1), saTipF lam mu psi rho r D (0 + 1 + i) (z2 (.inl i))
        = ∏ i : Fin (m + 1), saTipF lam mu psi rho r D2 i (z2 (.inl i)) :=
      Finset.prod_congr rfl fun i _ => by simp only [D, saTipF, mem_insertShift]
    unfold bdsrTreeProd PlanarVec.catSA
    simp only
    rw [PlanarVec.prod_cat_inr' hk x (PlanarVec.one x) z2 (saGapF lam mu psi rho r D),
      PlanarVec.prod_cat_inl' hk x (PlanarVec.one x) z2 (saTipF lam mu psi rho r D), hT1, hG0,
      hG2, hT2, Fin.prod_univ_zero]
    generalize ENNReal.ofReal (psi * (1 - r) * bdsG lam mu psi rho h / bdsG lam mu psi rho x) = A
      at key ⊢
    generalize ENNReal.ofReal (bdsG lam mu psi rho x) = B at key ⊢
    generalize ENNReal.ofReal (bdsG lam mu psi rho h) = C at key ⊢
    generalize ENNReal.ofReal (psi * (1 - r)) = E at key ⊢
    calc _ = A * B * ((∏ j : Fin m, saGapF lam mu psi rho r D2 j (z2 (.inr j))) *
            ∏ i : Fin (m + 1), saTipF lam mu psi rho r D2 i (z2 (.inl i))) := by ring
      _ = _ := by rw [key]; ring
  · have hR : {w | PlanarVec.RootAt 0 w}.indicator
        (bdsrTreeDens lam mu psi rho r (m + 1) D h) (PlanarVec.catSA m (x, z2)) = 0 := by
      by_cases hr : PlanarVec.RootAt 0 (PlanarVec.catSA m (x, z2))
      · rw [indicator_of_mem (s := {w | PlanarVec.RootAt 0 w}) hr]
        exact bdsrTreeDens_of_not_valid fun hv => H (validSA_catSA_iff.1 ⟨hv, hr⟩)
      · exact indicator_of_notMem (s := {w | PlanarVec.RootAt 0 w}) hr _
    rw [hR]
    by_cases hx : x ∈ Ioo 0 h
    · rw [indicator_of_mem hx, bdsrTreeDens_of_not_valid (fun h2 => H ⟨hx, h2⟩)]; simp
    · rw [indicator_of_notMem hx]; simp

/-- Summing over the position of the root. -/
theorem sum_rootAt_SA (lam mu psi rho r : ℝ) (m : ℕ) (D : Finset ℕ) (h : ℝ)
    (w : PlanarVec (m + 1)) :
    ∑ k ∈ Finset.range (m + 1), {w | PlanarVec.RootAt k w}.indicator
      (bdsrTreeDens lam mu psi rho r (m + 1) D h) w = bdsrTreeDens lam mu psi rho r (m + 1) D h w := by
  by_cases hv : PlanarVec.ValidSA D h w
  · obtain ⟨k, ⟨hk, hr⟩, huniq⟩ := hv.1.existsUnique_rootAt
    rw [Finset.sum_eq_single k, indicator_of_mem (s := {w | PlanarVec.RootAt k w}) hr]
    · intro b hb hbk
      exact indicator_of_notMem (s := {w | PlanarVec.RootAt b w})
        (fun hr' => hbk (huniq b ⟨Finset.mem_range.1 hb, hr'⟩)) _
    · intro hk'; exact absurd (Finset.mem_range.2 hk) hk'
  · rw [bdsrTreeDens_of_not_valid hv]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [indicator_apply_eq_zero]
    exact fun _ => bdsrTreeDens_of_not_valid hv

/-- A root at a sampled ancestor other than the first has density `0`. -/
theorem rootAt_indicator_eq_zero (m : ℕ) {D : Finset ℕ} {k : ℕ} (hkm : k < m + 1) (hk0 : 0 < k)
    (hkD : k ∈ D) (h : ℝ) (w : PlanarVec (m + 1)) :
    {w | PlanarVec.RootAt k w}.indicator (bdsrTreeDens lam mu psi rho r (m + 1) D h) w = 0 := by
  by_cases hr : PlanarVec.RootAt k w
  · rw [indicator_of_mem (s := {w | PlanarVec.RootAt k w}) hr]
    exact bdsrTreeDens_of_not_valid fun hv => PlanarVec.not_rootAt_of_mem hv hkm hk0 hkD hr
  · exact indicator_of_notMem (s := {w | PlanarVec.RootAt k w}) hr _

end DensityFacts

/-! ### Reindexing the sets of sampled ancestors -/

theorem mem_image_sub_of {E : Finset ℕ} {c : ℕ} (hE : ∀ a ∈ E, c ≤ a) (i : ℕ) :
    i ∈ E.image (· - c) ↔ i + c ∈ E := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [Nat.sub_add_cancel (hE a ha)]
  · intro h; exact ⟨i + c, h, by omega⟩

/-- **The components with a birth at gap `k`**: the sets of sampled ancestors avoiding `k` are the
unions of a set on the left and a shifted set on the right. -/
theorem sum_birth_reindex {M : Type*} [AddCommMonoid M] {m k : ℕ} (hk : k ≤ m)
    (F : Finset ℕ → M) :
    ∑ D ∈ (Finset.range (m + 1)).powerset with k ∉ D, F D
      = ∑ D1 ∈ (Finset.range k).powerset, ∑ D2 ∈ (Finset.range (m - k)).powerset,
          F (D1 ∪ D2.image (· + (k + 1))) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2.image (· + (k + 1))) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨D1, D2⟩ hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx => ?_, fun h => ?_⟩
    · rcases Finset.mem_union.1 hx with h | h
      · have := Finset.mem_range.1 (hp.1 h); exact Finset.mem_range.2 (by omega)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
        have := Finset.mem_range.1 (hp.2 ha); exact Finset.mem_range.2 (by omega)
    · have := (mem_shiftUnion_left (D1 := D1) (D2 := D2) (Nat.lt_succ_self k)).1 h
      have := Finset.mem_range.1 (hp.1 this); omega
  · rintro ⟨D1, D2⟩ hp ⟨E1, E2⟩ hq he
    simp only [Finset.mem_product, Finset.mem_powerset] at hp hq
    have h1 : ∀ i ∈ D1, i < k := fun i hi => Finset.mem_range.1 (hp.1 hi)
    have h1' : ∀ i ∈ E1, i < k := fun i hi => Finset.mem_range.1 (hq.1 hi)
    simp only at he
    refine Prod.ext (Finset.ext fun i => ?_) (Finset.ext fun i => ?_)
    · by_cases hi : i < k
      · rw [← mem_shiftUnion_left (D1 := D1) (D2 := D2) (show i < k + 1 by omega), he,
          mem_shiftUnion_left (show i < k + 1 by omega)]
      · exact ⟨fun h => absurd (h1 i h) hi, fun h => absurd (h1' i h) hi⟩
    · rw [← mem_shiftUnion_right (D2 := D2) h1 i, he, mem_shiftUnion_right h1' i]
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_powerset] at hD
    have h1 : ∀ i ∈ D.filter (· < k), i < k := fun i hi => (Finset.mem_filter.1 hi).2
    have hE : ∀ a ∈ D.filter (k < ·), k + 1 ≤ a := fun a ha => (Finset.mem_filter.1 ha).2
    refine ⟨(D.filter (· < k), (D.filter (k < ·)).image (· - (k + 1))), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_powerset]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · exact Finset.mem_range.2 (Finset.mem_filter.1 hx).2
      · have h2 := (mem_image_sub_of hE x).1 hx
        have := Finset.mem_range.1 (hD.1 (Finset.mem_filter.1 h2).1)
        exact Finset.mem_range.2 (by omega)
    · ext x
      by_cases hx : x < k + 1
      · rw [mem_shiftUnion_left hx, Finset.mem_filter]
        constructor
        · exact fun h => h.1
        · intro h; refine ⟨h, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h' | h'
          · exact h'
          · subst h'; exact absurd h hD.2
      · obtain ⟨i, rfl⟩ : ∃ i, x = k + 1 + i := ⟨x - (k + 1), by omega⟩
        rw [mem_shiftUnion_right h1, mem_image_sub_of hE, Finset.mem_filter,
          show i + (k + 1) = k + 1 + i by ring]
        exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩

/-- **The components with a sampled ancestor at the root**: the sets of sampled ancestors containing
`0` are `{0}` and a shifted set. -/
theorem sum_sa_reindex {M : Type*} [AddCommMonoid M] {m : ℕ} (F : Finset ℕ → M) :
    ∑ D ∈ (Finset.range (m + 1)).powerset with 0 ∈ D, F D
      = ∑ D2 ∈ (Finset.range m).powerset, F (insert 0 (D2.image (· + 1))) := by
  symm
  refine Finset.sum_bij (fun D2 _ => insert 0 (D2.image (· + 1))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro D2 hD2
    simp only [Finset.mem_powerset] at hD2
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx => ?_, Finset.mem_insert_self _ _⟩
    rcases Finset.mem_insert.1 hx with rfl | h
    · exact Finset.mem_range.2 (by omega)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      have := Finset.mem_range.1 (hD2 ha); exact Finset.mem_range.2 (by omega)
  · intro D2 _ E2 _ he
    ext i
    rw [← mem_insertShift (D2 := D2), he, mem_insertShift]
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_powerset] at hD
    have hE : ∀ a ∈ D.erase 0, 1 ≤ a := fun a ha =>
      Nat.one_le_iff_ne_zero.2 (Finset.ne_of_mem_erase ha)
    refine ⟨(D.erase 0).image (· - 1), ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro x hx
      have h2 := (mem_image_sub_of hE x).1 hx
      have := Finset.mem_range.1 (hD.1 (Finset.mem_of_mem_erase h2))
      exact Finset.mem_range.2 (by omega)
    · ext x
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp [hD.2]
      · obtain ⟨i, rfl⟩ : ∃ i, x = 0 + 1 + i := ⟨x - 1, by omega⟩
        rw [mem_insertShift, mem_image_sub_of hE, Finset.mem_erase,
          show i + 1 = 0 + 1 + i by ring]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-! ### One tip -/

section Law

variable {lam mu psi rho r : ℝ} (hp : BdsrParams lam mu psi rho r)

theorem validSA_one {D : Finset ℕ} {h y : ℝ} :
    PlanarVec.ValidSA D h (PlanarVec.one y) ↔ y ∈ Icc 0 h :=
  ⟨fun hv => valid_one.1 hv.1, fun hy => ⟨valid_one.2 hy, fun j hj => absurd hj (by omega)⟩⟩

theorem bdsrTreeDens_one (h y : ℝ) :
    bdsrTreeDens lam mu psi rho r 0 ∅ h (PlanarVec.one y)
      = (Icc 0 h).indicator (fun y => ENNReal.ofReal (bdsG lam mu psi rho h *
          saTipFac lam mu psi rho r y)) y := by
  by_cases hy : y ∈ Icc 0 h
  · rw [bdsrTreeDens_of_valid (validSA_one.2 hy), indicator_of_mem hy, bdsrTreeProd]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, saTipF,
      Finset.notMem_empty, ↓reduceIte]
    rw [Fin.prod_univ_one, ← ENNReal.ofReal_mul (by unfold bdsG; positivity)]
    rfl
  · rw [bdsrTreeDens_of_not_valid (fun hv => hy (validSA_one.1 hv)), indicator_of_notMem hy]

/-- **The base case**: one sample, by the one-sample law. -/
theorem bdsrLaw_tree_zero (hl : 0 < lam) (hpsi : 0 < psi) {h : ℝ} (hh : 0 ≤ h) :
    ((bdsrLaw hp h).restrict {a | a.count = 1}).map (Planar.rt 0)
      = (vecMeasure rho psi 0).withDensity (bdsrTreeDens lam mu psi rho r 0 ∅ h) := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have hr0 := hp.r_nonneg
  have hr1 := sub_nonneg.2 hp.r_le_one
  ext B hB
  set A := PlanarVec.one ⁻¹' B with hA_def
  have hA : MeasurableSet A := PlanarVec.measurable_one hB
  rw [Measure.map_apply (Planar.measurable_rt 0) hB,
    Measure.restrict_apply (Planar.measurable_rt 0 hB)]
  have hset : Planar.rt 0 ⁻¹' B ∩ {a | a.count = 1} = Planar.oneIn A := by
    ext a
    simp only [mem_inter_iff, mem_preimage, rt_zero, Planar.oneIn, hA_def, mem_ofPred_eq]
    tauto
  have hD : Measurable (bdsrTreeDens lam mu psi rho r 0 ∅ h) :=
    measurable_bdsrTreeDens_right lam mu psi rho r 0 ∅ h
  rw [hset, ← bdsrOneE, ← ofReal_bdsrOne, bdsrOne_eq_bdsrOneG hp hl hpsi hA hh,
    withDensity_apply _ hB, vecMeasure_zero, setLIntegral_map hB hD PlanarVec.measurable_one]
  simp_rw [bdsrTreeDens_one]
  rw [← lintegral_indicator hA, tipMeasure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac]
  set F := (Icc 0 h).indicator (fun y => ENNReal.ofReal (bdsG lam mu psi rho h *
    saTipFac lam mu psi rho r y)) with hF
  have hgh : 0 < bdsG lam mu psi rho h := bdsG_pos hc1 hc2 hh
  -- the integrand, with `p₀` bounded through the probability of no sample
  set σ : ℝ → ℝ := fun s => A.indicator 1 s * (psi * (r + (1 - r) * bdsrExt hp s)) with hσ
  have hσ0 : ∀ s, 0 ≤ σ s := fun s => by
    have := indicator_one_nonneg A s; have := bdsrExt_nonneg hp s; have := hp.psi_nonneg
    simp only [hσ]; positivity
  have hσC : ∀ s, |σ s| ≤ psi := fun s => by
    rw [abs_of_nonneg (hσ0 s)]
    have := indicator_one_nonneg A s; have := indicator_one_le A s
    have := bdsrExt_nonneg hp s; have := bdsrExt_le_one hp s; have := hp.psi_nonneg
    have h3 : r + (1 - r) * bdsrExt hp s ≤ 1 := by nlinarith
    have h4 : 0 ≤ r + (1 - r) * bdsrExt hp s := by positivity
    calc A.indicator 1 s * (psi * (r + (1 - r) * bdsrExt hp s)) ≤ 1 * (psi * 1) := by gcongr
      _ = psi := by ring
  have hσp : ∀ s, 0 ≤ s → A.indicator 1 s *
      (psi * (r + (1 - r) * bdsP0 lam mu psi rho s) / bdsG lam mu psi rho s)
        = σ s / bdsG lam mu psi rho s := fun s hs => by
    simp only [hσ, bdsrExt_eq_bdsP0 hp hl hpsi hs]; ring
  have hsplit : bdsrOneG lam mu psi rho r A h
      = 4 * rho * bdsG lam mu psi rho h * A.indicator 1 0 +
        ∫ s in (0 : ℝ)..h, bdsG lam mu psi rho h * (σ s / bdsG lam mu psi rho s) := by
    rw [bdsrOneG, mul_add, ← intervalIntegral.integral_const_mul]
    congr 1
    · ring
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hh] at hs
      rw [hσp s hs.1]
  have hσm : Measurable σ := (measurable_one.indicator hA).mul
    (measurable_const.mul (measurable_const.add (measurable_const.mul (measurable_bdsrExt hp))))
  have hint : IntegrableOn (fun s => bdsG lam mu psi rho h * (σ s / bdsG lam mu psi rho s))
      (Ioc 0 h) := by
    obtain ⟨C, hC⟩ := exists_bound_div_bdsG hp.toBdsParams hl hc1 hc2 hσC h
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).1
      (intervalIntegrable_of_bound (C := |bdsG lam mu psi rho h| * C)
        (measurable_const.mul (hσm.div measurable_bdsG')) hh fun s hs => ?_)
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC s hs) (abs_nonneg _)
  have hnn : ∀ s ∈ Ioc (0 : ℝ) h, 0 ≤ bdsG lam mu psi rho h * (σ s / bdsG lam mu psi rho s) :=
    fun s hs => by have := bdsG_pos hc1 hc2 hs.1.le; have := hσ0 s; positivity
  rw [hsplit, ENNReal.ofReal_add (by
      have := indicator_one_nonneg A 0; have := hp.rho_nonneg; positivity)
      (intervalIntegral.integral_nonneg hh fun s hs => by
        have := bdsG_pos hc1 hc2 hs.1; have := hσ0 s; positivity),
    intervalIntegral.integral_of_le hh,
    ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
  congr 1
  · rw [ENNReal.smul_def, smul_eq_mul]
    show ENNReal.ofReal _ = ENNReal.ofReal rho * _
    by_cases h0 : (0 : ℝ) ∈ A
    · rw [indicator_of_mem h0, indicator_of_mem h0, hF,
        indicator_of_mem (show (0 : ℝ) ∈ Icc 0 h from ⟨le_rfl, hh⟩),
        ← ENNReal.ofReal_mul hp.rho_nonneg, saTipFac, bdsG_zero]
      congr 1
      simp only [Pi.one_apply, ↓reduceIte]
      ring
    · rw [indicator_of_notMem h0, indicator_of_notMem h0]; simp
  · rw [ENNReal.smul_def, smul_eq_mul, show ((psi.toNNReal : ℝ≥0∞)) = ENNReal.ofReal psi from rfl,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Ioc 0 h
    · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ Ioi 0 from hy.1), hF]
      by_cases hyA : y ∈ A
      · rw [indicator_of_mem hyA, indicator_of_mem (Ioc_subset_Icc_self hy),
          ← ENNReal.ofReal_mul hp.psi_nonneg]
        congr 1
        simp only [hσ, indicator_of_mem hyA, Pi.one_apply, saTipFac, hy.1.ne', ↓reduceIte,
          bdsrExt_eq_bdsP0 hp hl hpsi hy.1.le]
        ring
      · rw [indicator_of_notMem hyA]; simp [hσ, indicator_of_notMem hyA]
    · rw [indicator_of_notMem hy]
      by_cases hy0 : y ∈ Ioi 0
      · rw [indicator_of_mem hy0, hF]
        have : y ∉ Icc 0 h := fun h' => hy ⟨hy0, h'.2⟩
        by_cases hyA : y ∈ A
        · rw [indicator_of_mem hyA, indicator_of_notMem this, mul_zero]
        · rw [indicator_of_notMem hyA, mul_zero]
      · rw [indicator_of_notMem hy0]

end Law

/-! ### More samples -/

instance sFinite_finset_sum {α ι : Type*} [MeasurableSpace α] (s : Finset ι) (μ : ι → Measure α)
    [∀ i, SFinite (μ i)] : SFinite (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | insert a s ha ih => rw [Finset.sum_insert ha]; infer_instance

/-- The product of two finite sums of measures. -/
theorem prod_finset_sum {α β ι κ : Type*} [MeasurableSpace α] [MeasurableSpace β] (s : Finset ι)
    (t : Finset κ) (μ : ι → Measure α) (ν : κ → Measure β) [∀ j, SFinite (ν j)] :
    (∑ i ∈ s, μ i).prod (∑ j ∈ t, ν j) = ∑ i ∈ s, ∑ j ∈ t, (μ i).prod (ν j) := by
  ext C hC
  rw [Measure.prod_apply hC, lintegral_finsetSum_measure]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ fun j _ => measurable_measure_prodMk_left hC]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.prod_apply hC]

/-- **The law of the reconstructed tree with `m + 1` samples from a lineage at height `h`**, in
planar coordinates: the sum over the sets `D` of positions of the sampled ancestors of the
reference measure `saVec m D` with the density `bdsrTreeDens m D h`. -/
noncomputable def bdsrTreeMeasure (lam mu psi rho r : ℝ) (m : ℕ) (h : ℝ) : Measure (PlanarVec m) :=
  ∑ D ∈ (Finset.range m).powerset,
    (saVec rho psi m D).withDensity (bdsrTreeDens lam mu psi rho r m D h)

theorem bdsrTreeMeasure_apply (lam mu psi rho r : ℝ) (m : ℕ) (h : ℝ) (B : Set (PlanarVec m)) :
    bdsrTreeMeasure lam mu psi rho r m h B = ∑ D ∈ (Finset.range m).powerset,
      (saVec rho psi m D).withDensity (bdsrTreeDens lam mu psi rho r m D h) B := by
  simp [bdsrTreeMeasure]

theorem bdsrTreeMeasure_zero (lam mu psi rho r : ℝ) (h : ℝ) :
    bdsrTreeMeasure lam mu psi rho r 0 h
      = (vecMeasure rho psi 0).withDensity (bdsrTreeDens lam mu psi rho r 0 ∅ h) := by
  simp [bdsrTreeMeasure, saVec_empty]

namespace Planar

theorem rt_sa {m : ℕ} (x : ℝ) {b : Planar} (hb : b.count = m + 1) :
    rt (m + 1) (sa x b) = PlanarVec.catSA m (x, rt m b) := by
  rw [sa, rt_join (m := m) (k := 0) x (count_tip x) (by simpa using hb), rt_zero]
  rfl

theorem sa_preimage_eq {m : ℕ} (B : Set (PlanarVec (m + 1))) (x : ℝ) :
    sa x ⁻¹' {a | a.count = m + 2 ∧ rt (m + 1) a ∈ B}
      = {b | b.count = m + 1 ∧ PlanarVec.catSA m (x, rt m b) ∈ B} := by
  ext b
  simp only [mem_preimage, mem_ofPred_eq, count_sa]
  constructor
  · rintro ⟨hc, hB⟩
    have hb : b.count = m + 1 := by omega
    exact ⟨hb, by rwa [rt_sa x hb] at hB⟩
  · rintro ⟨hb, hB⟩
    exact ⟨by omega, by rwa [rt_sa x hb]⟩

end Planar

section

variable {lam mu psi rho r : ℝ} (hp : BdsrParams lam mu psi rho r)

/-- The two daughters of a birth, by their laws with `k + 1` and `m - k + 1` samples. -/
theorem prod_pieceSA {m k : ℕ} {x : ℝ} {B : Set (PlanarVec (m + 1))} (hB : MeasurableSet B)
    (h1 : ((bdsrLaw hp x).restrict {a | a.count = k + 1}).map (Planar.rt k)
      = bdsrTreeMeasure lam mu psi rho r k x)
    (h2 : ((bdsrLaw hp x).restrict {a | a.count = m - k + 1}).map (Planar.rt (m - k))
      = bdsrTreeMeasure lam mu psi rho r (m - k) x) :
    ((bdsrLaw hp x).prod (bdsrLaw hp x)) {z : Planar × Planar | z.1.count = k + 1 ∧
        z.2.count = m - k + 1 ∧ PlanarVec.cat m k (x, Planar.rt k z.1, Planar.rt (m - k) z.2) ∈ B}
      = ∑ D1 ∈ (Finset.range k).powerset, ∑ D2 ∈ (Finset.range (m - k)).powerset,
          ∫⁻ z, B.indicator 1 (PlanarVec.cat m k (x, z)) *
            (bdsrTreeDens lam mu psi rho r k D1 x z.1 *
              bdsrTreeDens lam mu psi rho r (m - k) D2 x z.2)
            ∂((saVec rho psi k D1).prod (saVec rho psi (m - k) D2)) := by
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
  rw [hset, ← Measure.restrict_apply (hrr hC), ← Measure.prod_restrict,
    ← Measure.map_apply hrr hC, ← Measure.map_prod_map _ _ (Planar.measurable_rt k)
      (Planar.measurable_rt (m - k)), h1, h2, bdsrTreeMeasure, bdsrTreeMeasure, prod_finset_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun D1 _ => Finset.sum_congr rfl fun D2 _ => ?_
  rw [prod_withDensity (measurable_bdsrTreeDens_right lam mu psi rho r k D1 x)
      (measurable_bdsrTreeDens_right lam mu psi rho r (m - k) D2 x),
    withDensity_apply _ hC, ← lintegral_indicator hC]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ C
  · rw [indicator_of_mem hz, indicator_of_mem (show PlanarVec.cat m k (x, z) ∈ B from hz),
      Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hz, indicator_of_notMem (show PlanarVec.cat m k (x, z) ∉ B from hz),
      zero_mul]

/-- The continuing lineage of a sampled ancestor, by its law with `m + 1` samples. -/
theorem sa_pieceSA {m : ℕ} {x : ℝ} {B : Set (PlanarVec (m + 1))} (hB : MeasurableSet B)
    (h2 : ((bdsrLaw hp x).restrict {a | a.count = m + 1}).map (Planar.rt m)
      = bdsrTreeMeasure lam mu psi rho r m x) :
    bdsrLaw hp x {b : Planar | b.count = m + 1 ∧ PlanarVec.catSA m (x, Planar.rt m b) ∈ B}
      = ∑ D2 ∈ (Finset.range m).powerset,
          ∫⁻ z, B.indicator 1 (PlanarVec.catSA m (x, z)) *
            bdsrTreeDens lam mu psi rho r m D2 x z ∂saVec rho psi m D2 := by
  set C := {z : PlanarVec m | PlanarVec.catSA m (x, z) ∈ B}
  have hC : MeasurableSet C :=
    ((PlanarVec.measurable_catSA m).comp (measurable_const.prodMk measurable_id)) hB
  have hset : {b : Planar | b.count = m + 1 ∧ PlanarVec.catSA m (x, Planar.rt m b) ∈ B}
      = Planar.rt m ⁻¹' C ∩ {a | a.count = m + 1} := by
    ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, C]; tauto
  rw [hset, ← Measure.restrict_apply (Planar.measurable_rt m hC),
    ← Measure.map_apply (Planar.measurable_rt m) hC, h2, bdsrTreeMeasure_apply]
  refine Finset.sum_congr rfl fun D2 _ => ?_
  rw [withDensity_apply _ hC, ← lintegral_indicator hC]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ C
  · rw [indicator_of_mem hz, indicator_of_mem (show PlanarVec.catSA m (x, z) ∈ B from hz),
      Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hz, indicator_of_notMem (show PlanarVec.catSA m (x, z) ∉ B from hz),
      zero_mul]

/-- **The inductive step**: the law with `m + 2` samples, from those with at most `m + 1`, by the
root decomposition: the root is a birth at gap `k ∉ D`, or the sampled ancestor at position `0`. -/
theorem bdsrLaw_tree_succ (hl : 0 < lam) (hpsi : 0 < psi) (m : ℕ)
    (IH : ∀ k ≤ m, ∀ x, 0 ≤ x → ((bdsrLaw hp x).restrict {a | a.count = k + 1}).map (Planar.rt k)
      = bdsrTreeMeasure lam mu psi rho r k x)
    {h : ℝ} (hh : 0 ≤ h) :
    ((bdsrLaw hp h).restrict {a | a.count = m + 1 + 1}).map (Planar.rt (m + 1))
      = bdsrTreeMeasure lam mu psi rho r (m + 1) h := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have h1r : 0 ≤ psi * (1 - r) := mul_nonneg hp.psi_nonneg (sub_nonneg.2 hp.r_le_one)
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
  set wB : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (lam * bdsG lam mu psi rho h / bdsG lam mu psi rho x) with hwB_def
  set wS : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (psi * (1 - r) * bdsG lam mu psi rho h / bdsG lam mu psi rho x) with hwS_def
  have hwB : Measurable wB :=
    ENNReal.measurable_ofReal.comp (measurable_const.div measurable_bdsG')
  have hwS : Measurable wS :=
    ENNReal.measurable_ofReal.comp (measurable_const.div measurable_bdsG')
  have hRm : Measurable (bdsrRoot hp S) := (measurable_bdsrRootE hp hS).ennreal_toReal
  have hAm : Measurable (bdsrSA hp S) := (measurable_bdsrSAE hp hS).ennreal_toReal
  set f : ℝ → ℝ := fun x => bdsG lam mu psi rho h / bdsG lam mu psi rho x *
    (lam * bdsrRoot hp S x + psi * (1 - r) * bdsrSA hp S x) with hf_def
  have hnn : ∀ x ∈ Ioc (0 : ℝ) h, 0 ≤ f x := fun x hx => by
    have := bdsG_pos hc1 hc2 hx.1.le; have := bdsG_pos hc1 hc2 hh
    have := bdsrRoot_nonneg hp S x; have := bdsrSA_nonneg hp S x
    simp only [hf_def]; positivity
  have hint : IntegrableOn f (Ioc 0 h) := by
    obtain ⟨C, hC⟩ := exists_bound_div_bdsG hp.toBdsParams hl hc1 hc2
      (σ := fun x => bdsG lam mu psi rho h *
        (lam * bdsrRoot hp S x + psi * (1 - r) * bdsrSA hp S x))
      (Cσ := |bdsG lam mu psi rho h| * (lam + psi * (1 - r))) (fun x => by
        have := bdsrRoot_nonneg hp S x; have := bdsrSA_nonneg hp S x
        have := bdsrRoot_le_one hp S x; have := bdsrSA_le_one hp S x
        rw [abs_mul, abs_of_nonneg (show 0 ≤ lam * bdsrRoot hp S x +
          psi * (1 - r) * bdsrSA hp S x by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        nlinarith) h
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).1
      (intervalIntegrable_of_bound (C := C)
        ((measurable_const.div measurable_bdsG').mul
          ((measurable_const.mul hRm).add (measurable_const.mul hAm))) hh fun x hx => ?_)
    have := hC x hx
    simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply]
    rwa [show bdsG lam mu psi rho h / bdsG lam mu psi rho x *
        (lam * bdsrRoot hp S x + psi * (1 - r) * bdsrSA hp S x)
      = bdsG lam mu psi rho h * (lam * bdsrRoot hp S x + psi * (1 - r) * bdsrSA hp S x) /
        bdsG lam mu psi rho x by ring]
  rw [← ofReal_bdsrProb, bdsrLaw_root hp hl hpsi hS hS2 hh, intervalIntegral.integral_of_le hh,
    ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
  have e1 : ∫⁻ x in Ioc 0 h, ENNReal.ofReal (f x)
      = (∫⁻ x, (Ioo 0 h).indicator wB x * bdsrRootE hp S x) +
        ∫⁻ x, (Ioo 0 h).indicator wS x * bdsrSAE hp S x := by
    rw [← lintegral_add_left (f := fun x => (Ioo 0 h).indicator wB x * bdsrRootE hp S x)
        ((hwB.indicator measurableSet_Ioo).mul (measurable_bdsrRootE hp hS))
        (fun x => (Ioo 0 h).indicator wS x * bdsrSAE hp S x),
      setLIntegral_congr_fun measurableSet_Ioc (g := fun x => wB x * bdsrRootE hp S x +
        wS x * bdsrSAE hp S x) (fun x hx => by
        have := bdsG_pos hc1 hc2 hx.1.le; have := bdsG_pos hc1 hc2 hh
        have := bdsrRoot_nonneg hp S x; have := bdsrSA_nonneg hp S x
        simp only [hwB_def, hwS_def, hf_def]
        rw [← ofReal_bdsrRoot, ← ofReal_bdsrSA, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1; ring),
      setLIntegral_congr Ioo_ae_eq_Ioc.symm, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioo 0 h
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul,
        zero_mul, add_zero]
  rw [e1]
  -- the pieces of the target
  set I : ℕ → Finset ℕ → ℝ≥0∞ := fun k D => ∫⁻ v, B.indicator 1 v *
    {v | PlanarVec.RootAt k v}.indicator (bdsrTreeDens lam mu psi rho r (m + 1) D h) v
      ∂saVec rho psi (m + 1) D with hI_def
  have hG : ∀ k D, Measurable fun v : PlanarVec (m + 1) => B.indicator 1 v *
      {v | PlanarVec.RootAt k v}.indicator (bdsrTreeDens lam mu psi rho r (m + 1) D h) v :=
    fun k D => (measurable_one.indicator hB).mul
      ((measurable_bdsrTreeDens_right lam mu psi rho r (m + 1) D h).indicator
        (PlanarVec.measurableSet_rootAt _ k))
  -- a birth at the root
  have hF : ∀ k ≤ m, ∀ D1 D2, Measurable fun p : ℝ × PlanarVec k × PlanarVec (m - k) =>
      (Ioo 0 h).indicator wB p.1 * (B.indicator 1 (PlanarVec.cat m k p) *
        (bdsrTreeDens lam mu psi rho r k D1 p.1 p.2.1 *
          bdsrTreeDens lam mu psi rho r (m - k) D2 p.1 p.2.2)) :=
    fun k _ D1 D2 => ((hwB.indicator measurableSet_Ioo).comp measurable_fst).mul
      (((measurable_one.indicator hB).comp (PlanarVec.measurable_cat m k)).mul
        (((measurable_bdsrTreeDens lam mu psi rho r k D1).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        ((measurable_bdsrTreeDens lam mu psi rho r (m - k) D2).comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))
  have eB : ∫⁻ x, (Ioo 0 h).indicator wB x * bdsrRootE hp S x
      = ∑ k ∈ Finset.range (m + 1), ∑ D ∈ (Finset.range (m + 1)).powerset with k ∉ D, I k D := by
    have e2 : ∀ x, (Ioo 0 h).indicator wB x * bdsrRootE hp S x
        = ∑ k ∈ Finset.range (m + 1), ∑ D1 ∈ (Finset.range k).powerset,
          ∑ D2 ∈ (Finset.range (m - k)).powerset, ∫⁻ z, (Ioo 0 h).indicator wB x *
          (B.indicator 1 (PlanarVec.cat m k (x, z)) *
            (bdsrTreeDens lam mu psi rho r k D1 x z.1 *
              bdsrTreeDens lam mu psi rho r (m - k) D2 x z.2))
          ∂((saVec rho psi k D1).prod (saVec rho psi (m - k) D2)) := by
      intro x
      by_cases hx : x ∈ Ioo 0 h
      · rw [bdsrRootE, join_preimage_eq, measure_biUnion_finset, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ m := by have := Finset.mem_range.1 hk; omega
          rw [prod_pieceSA hp hB (IH k hk' x hx.1.le) (IH (m - k) (by omega) x hx.1.le),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun D1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D2 _ => ?_
          rw [← lintegral_const_mul]
          exact (((measurable_one.indicator hB).comp ((PlanarVec.measurable_cat m k).comp
            (measurable_const.prodMk measurable_id))).mul
            (((measurable_bdsrTreeDens lam mu psi rho r k D1).comp
              (measurable_const.prodMk measurable_fst)).mul
            ((measurable_bdsrTreeDens lam mu psi rho r (m - k) D2).comp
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
    rw [lintegral_finsetSum _ fun k hk => Finset.measurable_sum _ fun D1 _ =>
      Finset.measurable_sum _ fun D2 _ => (hF k (by
        have := Finset.mem_range.1 hk; omega) D1 D2).lintegral_prod_right']
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := by have := Finset.mem_range.1 hk; omega
    rw [sum_birth_reindex hk', lintegral_finsetSum _ fun D1 _ =>
      Finset.measurable_sum _ fun D2 _ => (hF k hk' D1 D2).lintegral_prod_right']
    refine Finset.sum_congr rfl fun D1 hD1 => ?_
    have hD1' : ∀ i ∈ D1, i < k := fun i hi =>
      Finset.mem_range.1 (Finset.mem_powerset.1 hD1 hi)
    rw [lintegral_finsetSum _ fun D2 _ => (hF k hk' D1 D2).lintegral_prod_right']
    refine Finset.sum_congr rfl fun D2 _ => ?_
    simp only [hI_def]
    rw [← map_cat_saVec rho psi hk' hD1', lintegral_map (hG k _) (PlanarVec.measurable_cat m k),
      ← lintegral_prod _ (hF k hk' D1 D2).aemeasurable]
    refine lintegral_congr fun p => ?_
    obtain ⟨x, z1, z2⟩ := p
    rw [← bdsrTreeDens_cat hc1 hc2 hl.le hk' hD1' h x z1 z2]
    simp only [hwB_def]
    ring
  -- a sampled ancestor at the root
  have hFS : ∀ D2, Measurable fun p : ℝ × PlanarVec m =>
      (Ioo 0 h).indicator wS p.1 * (B.indicator 1 (PlanarVec.catSA m p) *
        bdsrTreeDens lam mu psi rho r m D2 p.1 p.2) :=
    fun D2 => ((hwS.indicator measurableSet_Ioo).comp measurable_fst).mul
      (((measurable_one.indicator hB).comp (PlanarVec.measurable_catSA m)).mul
        (measurable_bdsrTreeDens lam mu psi rho r m D2))
  have eS : ∫⁻ x, (Ioo 0 h).indicator wS x * bdsrSAE hp S x
      = ∑ D ∈ (Finset.range (m + 1)).powerset with 0 ∈ D, I 0 D := by
    have e2 : ∀ x, (Ioo 0 h).indicator wS x * bdsrSAE hp S x
        = ∑ D2 ∈ (Finset.range m).powerset, ∫⁻ z, (Ioo 0 h).indicator wS x *
          (B.indicator 1 (PlanarVec.catSA m (x, z)) *
            bdsrTreeDens lam mu psi rho r m D2 x z) ∂saVec rho psi m D2 := by
      intro x
      by_cases hx : x ∈ Ioo 0 h
      · rw [bdsrSAE, Planar.sa_preimage_eq, sa_pieceSA hp hB (IH m le_rfl x hx.1.le),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun D2 _ => ?_
        rw [← lintegral_const_mul]
        exact ((measurable_one.indicator hB).comp ((PlanarVec.measurable_catSA m).comp
          (measurable_const.prodMk measurable_id))).mul
          (measurable_bdsrTreeDens_right lam mu psi rho r m D2 x)
      · simp [indicator_of_notMem hx]
    simp_rw [e2]
    rw [sum_sa_reindex, lintegral_finsetSum _ fun D2 _ => (hFS D2).lintegral_prod_right']
    refine Finset.sum_congr rfl fun D2 _ => ?_
    simp only [hI_def]
    rw [← map_catSA_saVec rho psi D2, lintegral_map (hG 0 _) (PlanarVec.measurable_catSA m),
      ← lintegral_prod _ (hFS D2).aemeasurable]
    refine lintegral_congr fun p => ?_
    obtain ⟨x, z2⟩ := p
    rw [← bdsrTreeDens_catSA hc1 hc2 h1r h x z2]
    simp only [hwS_def]
    ring
  rw [eB, eS, bdsrTreeMeasure_apply]
  -- summing over the root
  have hsum : ∀ D ∈ (Finset.range (m + 1)).powerset,
      (saVec rho psi (m + 1) D).withDensity (bdsrTreeDens lam mu psi rho r (m + 1) D h) B
        = (∑ k ∈ Finset.range (m + 1), if k ∉ D then I k D else 0) +
          if 0 ∈ D then I 0 D else 0 := by
    intro D _
    have e : (saVec rho psi (m + 1) D).withDensity (bdsrTreeDens lam mu psi rho r (m + 1) D h) B
        = ∑ k ∈ Finset.range (m + 1), I k D := by
      simp only [hI_def]
      rw [← lintegral_finsetSum _ fun k _ => hG k D, withDensity_apply _ hB,
        ← lintegral_indicator hB]
      refine lintegral_congr fun v => ?_
      rw [← Finset.mul_sum, sum_rootAt_SA]
      by_cases hv : v ∈ B
      · rw [indicator_of_mem hv, indicator_of_mem hv, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hv, indicator_of_notMem hv, zero_mul]
    have e' : ∑ k ∈ Finset.range (m + 1), (if k ∈ D then I k D else 0)
        = if 0 ∈ D then I 0 D else 0 := by
      rw [Finset.sum_eq_single 0]
      · intro k hk hk0
        split_ifs with hkD
        · simp only [hI_def]
          have hz := fun v => rootAt_indicator_eq_zero (lam := lam) (mu := mu) (psi := psi)
            (rho := rho) (r := r) m (Finset.mem_range.1 hk) (Nat.pos_of_ne_zero hk0) hkD h v
          simp [hz]
        · rfl
      · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos m)) h0
    rw [e, ← e', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkD : k ∈ D <;> simp [hkD]
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, Finset.sum_comm,
    ← Finset.sum_filter]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) rfl
  rw [Finset.sum_filter]

/-- **The density of the reconstructed tree with sampled ancestors.** For a lineage at height
`h ≥ 0` of the process with removal probability `r`, the law of its reconstructed tree with
`m + 1` samples, as tip heights and gaps, is the sum over the sets `D` of positions of sampled
ancestors of the reference measure `saVec m D` (tip `k ∈ D` tied to the gap on its right, an atom
`ρ` or density `ψ` for each other tip, Lebesgue for each gap) with the density
`g h · ∏_{j ∉ D} λ g(Hⱼ) · ∏_{k ∈ D} ψ (1 - r) · ∏_{i ∉ D} τ(sᵢ) / g(sᵢ)` on valid trees. -/
theorem bdsrLaw_tree (hl : 0 < lam) (hpsi : 0 < psi) (m : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ((bdsrLaw hp h).restrict {a | a.count = m + 1}).map (Planar.rt m)
      = bdsrTreeMeasure lam mu psi rho r m h := by
  induction m using Nat.strong_induction_on generalizing h with
  | _ m ih =>
    rcases m with _ | m
    · rw [bdsrTreeMeasure_zero]; exact bdsrLaw_tree_zero hp hl hpsi hh
    · exact bdsrLaw_tree_succ hp hl hpsi m (fun k hk x hx => ih k (by omega) hx) hh

end

/-! ### At `r = 1` -/

theorem saTipFac_one (lam mu psi rho s : ℝ) :
    saTipFac lam mu psi rho 1 s = 1 / bdsG lam mu psi rho s := by
  unfold saTipFac; split_ifs <;> simp

/-- **At `r = 1`, with no sampled ancestors, the density is that of `Density`.** -/
theorem bdsrTreeDens_one_empty (lam mu psi rho : ℝ) (m : ℕ) (h : ℝ) (w : PlanarVec m) :
    bdsrTreeDens lam mu psi rho 1 m ∅ h w = bdsTreeDens lam mu psi rho m h w := by
  have hV : PlanarVec.ValidSA ∅ h w ↔ PlanarVec.Valid h w :=
    ⟨fun hv => hv.1, fun hv => ⟨hv, fun j _ hj => absurd hj (Finset.notMem_empty j)⟩⟩
  by_cases hv : PlanarVec.Valid h w
  · rw [bdsrTreeDens_of_valid (hV.2 hv), bdsTreeDens_of_valid hv, bdsrTreeProd, bdsTreeProd]
    simp only [saGapF, saTipF, Finset.notMem_empty, ↓reduceIte, saTipFac_one]
  · rw [bdsrTreeDens_of_not_valid (fun h' => hv (hV.1 h')), bdsTreeDens_of_not_valid hv]

/-- **At `r = 1` a tree with a sampled ancestor has density `0`.** -/
theorem bdsrTreeDens_one_of_nonempty (lam mu psi rho : ℝ) {m : ℕ} {D : Finset ℕ} {k : ℕ}
    (hk : k < m) (hkD : k ∈ D) (h : ℝ) (w : PlanarVec m) :
    bdsrTreeDens lam mu psi rho 1 m D h w = 0 := by
  by_cases hv : PlanarVec.ValidSA D h w
  · rw [bdsrTreeDens_of_valid hv, bdsrTreeProd]
    have : ∏ j : Fin m, saGapF lam mu psi rho 1 D j (w (.inr j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨k, hk⟩ : Fin m)) (by simp [saGapF, hkD])
    simp [this]
  · exact bdsrTreeDens_of_not_valid hv

/-- **At `r = 1` the law of the reconstructed tree is that of `Density`** (`bdsLaw_tree`). -/
theorem bdsrTreeMeasure_one (lam mu psi rho : ℝ) (m : ℕ) (h : ℝ) :
    bdsrTreeMeasure lam mu psi rho 1 m h
      = (vecMeasure rho psi m).withDensity (bdsTreeDens lam mu psi rho m h) := by
  rw [bdsrTreeMeasure, Finset.sum_eq_single ∅]
  · rw [saVec_empty]
    congr 1
    funext w
    exact bdsrTreeDens_one_empty lam mu psi rho m h w
  · intro D hD hne
    obtain ⟨k, hkD⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hk : k < m := Finset.mem_range.1 (Finset.mem_powerset.1 hD hkD)
    rw [show bdsrTreeDens lam mu psi rho 1 m D h = 0 from
      funext fun w => bdsrTreeDens_one_of_nonempty lam mu psi rho hk hkD h w, withDensity_zero]
  · intro h0; exact absurd (Finset.empty_mem_powerset _) h0

end PhyloLean
