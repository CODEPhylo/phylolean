import PhyloLean.BirthDeath.SamplingPositive

/-!
# Sampled-ancestor trees and the fossilized birth-death prior

Stadler's (2010) birth-death-sampling model with removal probability `r`: a lineage sampled
through time (rate `ψ`) is removed with probability `r` and otherwise continues, so a sample can be
a **sampled ancestor**, a degree-two vertex of the tree (Gavryushkina et al. 2014). `r = 1` is the
model of `BirthDeath/Sampling`, every sample a tip; `r = 0` is sampling without removal, the
fossilized birth-death model (here conditioned on the sampling ages).

**The space.** A sampled-ancestor tree is `(A, t) : SATree ι = Finset ι × TimeTree ι`: `A` the
taxa that are sampled ancestors, `t` a time-tree on all the taxa in which the parent of each
`a ∈ A` is the sampled ancestor, at the height `s a`. This is Gavryushkina et al.'s representation
with a zero-length edge from the ancestor to its tip; a time-tree has no zero-length edges, so the
tip of `a` is put at the dummy height `s a - 1` (`saTimes s A`). A ranked tree carries `A`
(`FitsAncestors`) when every ancestor's parent is an interior vertex and no two ancestors share a
parent. The reference measure (`saRef s`) is the sum over `A` and over the ranked trees that carry
`A` of the measure on the heights in order of rank that is Lebesgue on the free heights and the
point mass at `s a` on the height of the parent of each ancestor `a` (`saHeightMeasure`), on the
valid heights, carried to the trees. An ancestor removes one free height. For `A = ∅` this is
`refMeasure s` (`saFiberRef_empty`).

**The density.** In the `g`-form of `BirthDeath/Sampling` (an edge from `top` to `bot` contributes
`g top / g bot`), a sampled ancestor closes one edge and opens one, and contributes only its
sampling factor `ψ (1 - r)`; a fossil tip contributes `ψ (r + (1 - r) p₀ (s i)) / g (s i)` (sampled,
then removed or with no further sampled descendant), a tip at the present `ρ / g 0 = 4 ρ`, each
branching vertex `λ g x`, the origin `g T`. This is the density of the *oriented* tree (Stadler
2010, Theorem 3.5, with `p₁ ∝ g`). A labelled tree with ancestors `A` has `n - 1 - |A|` branching
vertices and so `2 ^ (n - 1 - |A|)` orientations: a sampled ancestor is not a branching and has no
orientation (Gavryushkina et al. 2014, eq. (1): the factor `2 λ q(xᵢ)` on each of the `m - 1`
bifurcations, `(ψ (1 - r))^k` on the `k` ancestors, over `(m + k)!`). With the constant `2 ^ (n - 1)` taken out, as for
`bdsDens`, an ancestor carries the factor `ψ (1 - r) / 2`, and the density here is

  `g T · ∏_{branching j} λ g (x j) · ∏_{a ∈ A} ψ (1 - r) / 2 · ∏_{fossil tips} ψ (r + (1 - r) p₀ (s i)) / g (s i) · ∏_{tips at 0} 4 ρ`.

The factor `1/2` per ancestor depends on the tree, so it matters for the normalised laws. As in
`BirthDeath/Sampling` this is a density of the tree and of its sampling times; the law of the tree
given the sampling times is its normalisation, `saPrior`.

**Derived from the forward process.** `BirthDeath/Forward/LabelledSA` proves that the labelled
reconstructed tree of the forward process with removal probability `r` (`ProcessSA`), summed over
the labellings, has the law `2 ^ (n - 1) · saMeasure` against the sampling times
(`bdsrLaw_labelled`), and that `saPrior` is the conditional law of the tree given the sampling
times (`lintegral_bdsrLabelled_eq_saPrior`).

**Distinct ages.** The laws here are specified for distinct fossil ages. Under the process two
samples before the present have the same age with probability `0`, so the law given the ages is
determined for almost every vector of ages only, and at a tie it is a convention. The heights of
the vertices in order of rank are distinct for a ranked tree, so here a configuration in which two
sampled ancestors have the same sampling time has no mass, and the law at a tie is not the limit of
the laws at distinct ages. That limit keeps those configurations; the recursion for the normaliser
(`fbdAgesNorm_eq_rec`, proved for distinct fossil ages) is a polynomial in the ages and gives its
mass, as do the reference programs and BEAST. Ages that coincide in data are rounded ages, and are
for a law in which the ages are random and observed within a range (`fbdGivenTaxaLaw`).

| Object | Meaning |
|---|---|
| `SATree ι` | sampled-ancestor trees: the ancestors `A` and a time-tree on all the taxa |
| `saTimes s A`, `parentRank τ a`, `FitsAncestors τ A` | the tip heights with the dummy heights of the ancestors; the rank of a tip's parent; ranked trees carrying `A` |
| `saCoord`, `saHeightMeasure s A τ` | Lebesgue on the free heights, point masses at the ancestors' heights |
| `saFiberRef s A`, `saRef s` | the reference measure on the trees with ancestors `A`, and on sampled-ancestor trees |
| `saTip y` | the factor of a tip: `4 ρ` at the present, `ψ (r + (1 - r) p₀ y) / g y` before |
| `saTaxa s A`, `saHeights A τ x` | the factors of the taxa (`ψ (1 - r) / 2` for an ancestor), and of the origin and the branching vertices |
| `saDens s`, `saMeasure s`, `saPrior s` | the density, the measure, and **the fossilized birth-death prior given the sampling times and the origin** |

| Theorem | Statement |
|---|---|
| `saFiberRef_empty` | with no ancestors the reference measure is `refMeasure s` |
| `saMeasure_eq_sum`, `saFiber_apply` | the measure ancestor set by ancestor set, ranked tree by ranked tree |
| `saMeasure_lt_top`, `saMeasure_univ_ne_zero` | the total mass is finite, and positive when every taxon has a positive factor |
| `isProbabilityMeasure_saPrior` | **so the prior is a probability measure** |
| `saTip_one`, `saDens_one_of_nonempty`, `saMeasure_one` | at `r = 1`: the tip factor is `bdsTip`, trees with ancestors have density `0`, the measure is `bdsMeasure` on the trees with no ancestors |
| `saPrior_one` | **at `r = 1` the prior is `bdsPrior`, carried to the trees with no sampled ancestor** |
| `bdsP0_pos`, `saTip_zero_pos` | `p₀ t > 0` for `t > 0` when `μ > 0`; so for `r = 0` every fossil tip has a positive factor |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The space of sampled-ancestor trees and its reference measure -/

/-- Sampled-ancestor trees on the taxa `ι`: the set `A` of the taxa that are sampled ancestors,
and a time-tree on all the taxa in which each `a ∈ A` is a tip whose parent is the sampled
ancestor, at the sampling height of `a`. The edge from that parent down to the tip of `a` stands
for Gavryushkina et al.'s zero-length edge; its tip is placed at the dummy height `s a - 1`
(`saTimes`), as a time-tree has no zero-length edges. -/
abbrev SATree (ι : Type*) [DecidableEq ι] : Type _ := Finset ι × TimeTree ι

/-- The sampling times of the tips of the time-tree of a sampled-ancestor tree with ancestors `A`:
`s i` for a tip, the dummy `s a - 1` for an ancestor `a` (whose sampling time `s a` is the height
of its parent). -/
def saTimes (s : ι → ℝ) (A : Finset ι) (i : ι) : ℝ := if i ∈ A then s i - 1 else s i

/-- The rank of the parent of the tip `a` in the ranked tree `τ`: the smallest rank of an interior
vertex above `a`. -/
noncomputable def parentRank (τ : RankedTree ι) (a : ι) : ℕ := mergeRank τ.rankedClusters a a

/-- A ranked tree on all the taxa carries the ancestors `A`: the parent of each `a ∈ A` is an
interior vertex, and no two ancestors have the same parent (each ancestor's parent has a sampled
descendant other than the ancestor). -/
def FitsAncestors (τ : RankedTree ι) (A : Finset ι) : Prop :=
  (∀ a ∈ A, parentRank τ a < Fintype.card ι - 1) ∧ Set.InjOn (parentRank τ) A

open Classical in
/-- The measure on the height of the interior vertex of rank `j`: the point mass at `s a` when it
is the parent of the ancestor `a`, Lebesgue measure otherwise. -/
noncomputable def saCoord (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι)
    (j : Fin (Fintype.card ι - 1)) : Measure ℝ :=
  if h : ∃ a ∈ A, parentRank τ a = j then Measure.dirac (s h.choose) else volume

instance sigmaFinite_saCoord (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι)
    (j : Fin (Fintype.card ι - 1)) : SigmaFinite (saCoord s A τ j) := by
  unfold saCoord; split <;> infer_instance

/-- The measure on the heights in order of rank, for the ancestors `A` and the ranked tree `τ`:
Lebesgue measure on the free heights, the point mass at `s a` on the height of the parent of each
ancestor `a`. -/
noncomputable def saHeightMeasure (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) :
    Measure (Fin (Fintype.card ι - 1) → ℝ) :=
  Measure.pi (saCoord s A τ)

instance (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι) :
    SigmaFinite (saHeightMeasure s A τ) := by
  unfold saHeightMeasure; infer_instance

theorem saHeightMeasure_empty (s : ι → ℝ) (τ : RankedTree ι) :
    saHeightMeasure s ∅ τ = volume := by
  unfold saHeightMeasure
  rw [volume_pi]
  congr

theorem saTimes_empty (s : ι → ℝ) : saTimes s ∅ = s := by
  funext i; simp [saTimes]

theorem fitsAncestors_empty (τ : RankedTree ι) : FitsAncestors τ ∅ :=
  ⟨by simp, by simp⟩

open Classical in
/-- The reference measure on the time-trees of the sampled-ancestor trees with ancestors `A`: for
each ranked tree that carries `A`, the measure `saHeightMeasure` on the valid heights, carried to
the time-trees. -/
noncomputable def saFiberRef [Nonempty ι] (s : ι → ℝ) (A : Finset ι) : Measure (TimeTree ι) :=
  Measure.sum fun τ : RankedTrees ι => if FitsAncestors τ.1 A then
    ((saHeightMeasure s A τ.1).restrict (validHeights (saTimes s A) τ.1)).map
      (treeOfHeights (saTimes s A) τ.1) else 0

/-- **The reference measure on sampled-ancestor trees** with sampling times `s`: the sum over the
sets of ancestors `A` of `saFiberRef s A`. With `A = ∅` it is `refMeasure s`
(`saFiberRef_empty`). -/
noncomputable def saRef [Nonempty ι] (s : ι → ℝ) : Measure (SATree ι) :=
  Measure.sum fun A : Finset ι => (saFiberRef s A).map (Prod.mk A)

/-- **With no sampled ancestors the reference measure is that of time-trees.** -/
theorem saFiberRef_empty [Nonempty ι] (s : ι → ℝ) : saFiberRef s ∅ = refMeasure s := by
  unfold saFiberRef refMeasure
  congr
  funext τ
  simp only [fitsAncestors_empty τ.1, ↓reduceIte, saHeightMeasure_empty, saTimes_empty]

/-! ### The density -/

/-- A measure carried by `f` and then given the density `g` is the measure given the density
`g ∘ f`, carried by `f`. -/
theorem withDensity_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {f : α → β} {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext S hS
  rw [withDensity_apply _ hS, Measure.map_apply hf hS, withDensity_apply _ (hf hS),
    setLIntegral_map hS hg hf]
  rfl

variable (lam mu psi rho rem T : ℝ)

/-- The factor of a tip sampled at height `y`, for the removal probability `r`: `4 ρ` at the
present, and before it `ψ (r + (1 - r) p₀ y) / g y`: the lineage is sampled, and then removed, or
continues with no sampled descendant. For `r = 1` it is `bdsTip` (`saTip_one`). -/
noncomputable def saTip (y : ℝ) : ℝ :=
  if y = 0 then 4 * rho
  else psi * (rem + (1 - rem) * bdsP0 lam mu psi rho y) / bdsG lam mu psi rho y

/-- The factor of the taxa, for the ancestors `A`: `ψ (1 - r) / 2` for each sampled ancestor and
`saTip (s i)` for each tip. The `1/2` is the orientation that a sampled ancestor does not have: a
labelled tree with ancestors `A` has `2 ^ (n - 1 - |A|)` orientations, and the constant
`2 ^ (n - 1)` is left out as in `bdsDens` (`bdsrLaw_labelled`). -/
noncomputable def saTaxa (s : ι → ℝ) (A : Finset ι) : ℝ≥0∞ :=
  ∏ i, if i ∈ A then ENNReal.ofReal (psi * (1 - rem) / 2)
    else ENNReal.ofReal (saTip lam mu psi rho rem (s i))

/-- The factor of the origin at `T` and of the branching vertices, `g T ∏_j λ g (x j)` over the
interior vertices `j` that are not the parent of an ancestor (a sampled ancestor closes one edge
and opens one, and contributes no factor `g`), on the positive increasing heights below `T`. -/
noncomputable def saHeights (A : Finset ι) (τ : RankedTree ι)
    (x : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  ({x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _).indicator
    (fun x => ENNReal.ofReal (bdsG lam mu psi rho T) *
      ∏ j : Fin (Fintype.card ι - 1), if j.val ∈ A.image (parentRank τ) then 1
        else ENNReal.ofReal (lam * bdsG lam mu psi rho (x j))) x

/-- **The density of the fossilized birth-death model with removal probability `r`** on
sampled-ancestor trees, for the sampling times `s` and the origin `T`. -/
noncomputable def saDens (s : ι → ℝ) (p : SATree ι) : ℝ≥0∞ :=
  rankTreeDens (fun τ x => saTaxa lam mu psi rho rem s p.1 * saHeights lam mu psi rho T p.1 τ x)
    p.2

/-- `saRef s` with the density `saDens s`: a measure on sampled-ancestor trees whose total mass is
the density of the sampling times `s`. -/
noncomputable def saMeasure [Nonempty ι] (s : ι → ℝ) : Measure (SATree ι) :=
  (saRef s).withDensity (saDens lam mu psi rho rem T s)

/-- **The fossilized birth-death prior with removal probability `r`** given the sampling times
and the origin: the normalisation of `saMeasure`. -/
noncomputable def saPrior [Nonempty ι] (s : ι → ℝ) : Measure (SATree ι) :=
  (saMeasure lam mu psi rho rem T s univ)⁻¹ • saMeasure lam mu psi rho rem T s

variable {lam mu psi rho rem T}

theorem measurable_saHeights (A : Finset ι) (τ : RankedTree ι) :
    Measurable (saHeights lam mu psi rho T A τ) := by
  unfold saHeights
  refine Measurable.indicator (measurable_const.mul (Finset.measurable_prod _ fun j _ => ?_)) ?_
  · split_ifs
    · exact measurable_const
    · exact ENNReal.measurable_ofReal.comp (measurable_const.mul
        (measurable_bdsG.comp (measurable_pi_apply j)))
  · have e : {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} = ⋂ j, {x | x j < T} := by
      ext; simp
    rw [e]
    exact (MeasurableSet.iInter fun j => measurableSet_lt (measurable_pi_apply j)
      measurable_const).inter (measurableSet_posIncr _)

theorem measurable_saDens (s : ι → ℝ) : Measurable (saDens lam mu psi rho rem T s) :=
  measurable_from_prod_countable_right fun A =>
    measurable_rankTreeDens (g := fun τ x => saTaxa lam mu psi rho rem s A *
      saHeights lam mu psi rho T A τ x) fun τ => measurable_const.mul (measurable_saHeights A τ)

/-- **`saMeasure` ancestor set by ancestor set**: the sum over `A` of `saFiberRef s A` with the
density at `A`, carried to the sampled-ancestor trees with ancestors `A`. -/
theorem saMeasure_eq_sum [Nonempty ι] (s : ι → ℝ) :
    saMeasure lam mu psi rho rem T s = Measure.sum fun A : Finset ι =>
      ((saFiberRef s A).withDensity fun t => saDens lam mu psi rho rem T s (A, t)).map
        (Prod.mk A) := by
  unfold saMeasure saRef
  rw [withDensity_sum]
  congr
  funext A
  exact withDensity_map_eq measurable_prodMk_left (measurable_saDens s)

open Classical in
/-- The mass of a set of time-trees under the fiber with ancestors `A`, ranked tree by ranked
tree. -/
theorem saFiber_apply [Nonempty ι] (s : ι → ℝ) (A : Finset ι) {S : Set (TimeTree ι)}
    (hS : MeasurableSet S) :
    (saFiberRef s A).withDensity (fun t => saDens lam mu psi rho rem T s (A, t)) S
      = ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ∫⁻ x in validHeights (saTimes s A) τ.1 ∩ treeOfHeights (saTimes s A) τ.1 ⁻¹' S,
            saTaxa lam mu psi rho rem s A * saHeights lam mu psi rho T A τ.1 x
              ∂saHeightMeasure s A τ.1
        else 0 := by
  have hd : Measurable fun t => saDens lam mu psi rho rem T s (A, t) :=
    (measurable_saDens s).comp measurable_prodMk_left
  rw [withDensity_apply _ hS, saFiberRef, Measure.restrict_sum _ hS, lintegral_sum_measure,
    tsum_fintype]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs with hτ
  · rw [setLIntegral_map hS hd (measurable_treeOfHeights _ τ.1),
      Measure.restrict_restrict (measurable_treeOfHeights _ τ.1 hS), Set.inter_comm]
    exact setLIntegral_congr_fun ((measurableSet_validHeights _ τ.1).inter
      (measurable_treeOfHeights _ τ.1 hS)) fun x hx => rankTreeDens_treeOfHeights
        (g := fun τ x => saTaxa lam mu psi rho rem s A * saHeights lam mu psi rho T A τ x) τ hx.1
  · simp

/-- The total mass, ancestor set by ancestor set. -/
theorem saMeasure_univ [Nonempty ι] (s : ι → ℝ) :
    saMeasure lam mu psi rho rem T s univ = ∑ A : Finset ι,
      (saFiberRef s A).withDensity (fun t => saDens lam mu psi rho rem T s (A, t)) univ := by
  rw [saMeasure_eq_sum, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ]

/-! ### Finite and positive mass -/

theorem saCoord_Icc_lt_top (s : ι → ℝ) (A : Finset ι) (τ : RankedTree ι)
    (j : Fin (Fintype.card ι - 1)) (a b : ℝ) : saCoord s A τ j (Icc a b) < ∞ := by
  unfold saCoord
  split_ifs
  · exact measure_lt_top _ _
  · simp

/-- **The total mass is finite.** -/
theorem saMeasure_lt_top [Nonempty ι] (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) (s : ι → ℝ) :
    saMeasure lam mu psi rho rem T s univ < ∞ := by
  set k := Fintype.card ι - 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max T 0)).exists_bound_of_continuousOn
    ((continuous_bdsG_on hc1 hc2).mono fun x hx => hx.1)
  set box := Set.pi Set.univ fun _ : Fin k => Icc (0 : ℝ) (max T 0)
  rw [saMeasure_univ]
  refine ENNReal.sum_lt_top.2 fun A _ => ?_
  set K : ℝ≥0∞ := saTaxa lam mu psi rho rem s A *
    (ENNReal.ofReal (bdsG lam mu psi rho T) * (1 + ENNReal.ofReal (lam * M)) ^ k)
  have hbound : ∀ (τ : RankedTree ι) x, saTaxa lam mu psi rho rem s A *
      saHeights lam mu psi rho T A τ x ≤ box.indicator (fun _ => K) x := by
    intro τ x
    unfold saHeights
    by_cases hx : x ∈ {x : Fin k → ℝ | ∀ j, x j < T} ∩ posIncr k
    · have hxb : x ∈ box := fun j _ =>
        ⟨(hx.2.2 j).le, (hx.1 j).le.trans (le_max_left _ _)⟩
      rw [indicator_of_mem hx, indicator_of_mem hxb]
      refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
      calc (∏ j : Fin k, if j.val ∈ A.image (parentRank τ) then 1
              else ENNReal.ofReal (lam * bdsG lam mu psi rho (x j)))
          ≤ ∏ _j : Fin k, (1 + ENNReal.ofReal (lam * M)) := by
            refine Finset.prod_le_prod fun j _ => ?_
            split_ifs
            · exact le_self_add
            · refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
                (by simpa using hM (x j) (hxb j (mem_univ j)))) hl.le)).trans le_add_self
        _ = _ := by simp
    · rw [indicator_of_notMem hx, mul_zero]; exact bot_le
  rw [saFiber_apply s A MeasurableSet.univ]
  refine ENNReal.sum_lt_top.2 fun τ _ => ?_
  split_ifs
  · calc ∫⁻ x in validHeights (saTimes s A) τ.1 ∩ treeOfHeights (saTimes s A) τ.1 ⁻¹' univ,
          saTaxa lam mu psi rho rem s A * saHeights lam mu psi rho T A τ.1 x
            ∂saHeightMeasure s A τ.1
        ≤ ∫⁻ x, box.indicator (fun _ => K) x ∂saHeightMeasure s A τ.1 :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono (hbound τ.1))
      _ < ∞ := by
        rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
          saHeightMeasure, Measure.pi_pi]
        refine ENNReal.mul_lt_top ?_ (ENNReal.prod_lt_top fun j _ => saCoord_Icc_lt_top _ _ _ _ _ _)
        refine ENNReal.mul_lt_top (ENNReal.prod_lt_top fun i _ => ?_)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.pow_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)))
        split_ifs <;> exact ENNReal.ofReal_lt_top
  · simp

theorem rankTreeDens_const_mul (c : ℝ≥0∞)
    (h : RankedTree ι → (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞) (t : TimeTree ι) :
    rankTreeDens (fun τ x => c * h τ x) t = c * rankTreeDens h t := by
  unfold rankTreeDens
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> simp

theorem saHeights_empty (τ : RankedTree ι) :
    saHeights lam mu psi rho T (∅ : Finset ι) τ = bdsHeights lam mu psi rho T (Fintype.card ι - 1) := by
  funext x
  simp [saHeights, bdsHeights]

theorem saTaxa_empty (s : ι → ℝ) :
    saTaxa lam mu psi rho rem s ∅ = ∏ i, ENNReal.ofReal (saTip lam mu psi rho rem (s i)) := by
  simp [saTaxa]

theorem saTip_zero : saTip lam mu psi rho rem 0 = 4 * rho := by simp [saTip]

/-- A tip has a positive factor when it is at the present and `ρ > 0`, or before the present,
`ψ > 0`, and it is removed or has no sampled descendant with positive probability. -/
theorem saTip_pos (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {y : ℝ}
    (hy : 0 ≤ y) (hr : y = 0 → 0 < rho)
    (hp : 0 < y → 0 < psi ∧ 0 < rem + (1 - rem) * bdsP0 lam mu psi rho y) :
    0 < saTip lam mu psi rho rem y := by
  unfold saTip
  split_ifs with h
  · linarith [hr h]
  · obtain ⟨h1, h2⟩ := hp (lt_of_le_of_ne hy (Ne.symm h))
    exact div_pos (mul_pos h1 h2) (bdsG_pos hc1 hc2 hy)

/-- The mass of the sampled-ancestor trees with no sampled ancestor is that of Stadler's measure
with removal, with the factors of the tips `saTip` in place of `bdsTip`. -/
theorem saFiber_empty_univ [Nonempty ι] (s : ι → ℝ) :
    (saFiberRef s ∅).withDensity (fun t => saDens lam mu psi rho rem T s (∅, t)) univ
      = (∏ i, ENNReal.ofReal (saTip lam mu psi rho rem (s i))) *
        ∫⁻ t, rankTreeDens (fun _ x => bdsHeights lam mu psi rho T (Fintype.card ι - 1) x) t
          ∂refMeasure s := by
  rw [saFiberRef_empty, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_const_mul _ (measurable_rankTreeDens fun _ => measurable_bdsHeights _)]
  refine lintegral_congr fun t => ?_
  rw [← rankTreeDens_const_mul]
  simp only [saDens, saTaxa_empty, saHeights_empty]

theorem bdsMeasure_univ_eq [Nonempty ι] (s : ι → ℝ) :
    bdsMeasure lam mu psi rho T s univ
      = (∏ i, ENNReal.ofReal (bdsTip lam mu psi rho (s i))) *
        ∫⁻ t, rankTreeDens (fun _ x => bdsHeights lam mu psi rho T (Fintype.card ι - 1) x) t
          ∂refMeasure s := by
  rw [bdsMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_const_mul _ (measurable_rankTreeDens fun _ => measurable_bdsHeights _)]
  refine lintegral_congr fun t => ?_
  rw [← rankTreeDens_const_mul]
  rfl

/-- **The total mass is positive**, for sampling times in `[0, T)` that all have a positive
factor, and `ψ > 0`. -/
theorem saMeasure_univ_ne_zero [Nonempty ι] (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) (hp : 0 < psi) {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i)
    (hsT : ∀ i, s i < T) (htip : ∀ i, 0 < saTip lam mu psi rho rem (s i)) :
    saMeasure lam mu psi rho rem T s univ ≠ 0 := by
  have hb := bdsMeasure_univ_ne_zero hl hc1 hc2 hs0 hsT fun i => bdsTip_pos hc1 hc2 (hs0 i)
    (fun h => by have := htip i; rw [h, saTip_zero] at this; linarith) fun _ => hp
  rw [bdsMeasure_univ_eq] at hb
  have hD := right_ne_zero_of_mul hb
  have h0 : (saFiberRef s ∅).withDensity
      (fun t => saDens lam mu psi rho rem T s (∅, t)) univ ≠ 0 := by
    rw [saFiber_empty_univ]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => (ENNReal.ofReal_pos.2 (htip i)).ne') hD
  rw [saMeasure_univ]
  exact fun hz => h0 (le_antisymm (hz ▸ Finset.single_le_sum (f := fun A : Finset ι =>
    (saFiberRef s A).withDensity (fun t => saDens lam mu psi rho rem T s (A, t)) univ)
      (fun _ _ => bot_le) (Finset.mem_univ ∅)) bot_le)

/-- **The fossilized birth-death prior given the sampling times is a probability measure.** -/
theorem isProbabilityMeasure_saPrior [Nonempty ι] (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) (hp : 0 < psi) {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i)
    (hsT : ∀ i, s i < T) (htip : ∀ i, 0 < saTip lam mu psi rho rem (s i)) :
    IsProbabilityMeasure (saPrior lam mu psi rho rem T s) :=
  ⟨by rw [saPrior, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel
    (saMeasure_univ_ne_zero hl hc1 hc2 hp hs0 hsT htip) (saMeasure_lt_top hl hc1 hc2 s).ne]⟩

/-! ### The check `r = 1`: sampling with removal -/

/-- With `r = 1` the factor of a tip is Stadler's `bdsTip`. -/
theorem saTip_one : saTip lam mu psi rho 1 = bdsTip lam mu psi rho := by
  funext y
  unfold saTip bdsTip
  split_ifs
  · rfl
  · rw [sub_self, zero_mul, add_zero, mul_one]

/-- With `r = 1` a tree with a sampled ancestor has density `0`. -/
theorem saDens_one_of_nonempty (s : ι → ℝ) {A : Finset ι} (hA : A.Nonempty) (t : TimeTree ι) :
    saDens lam mu psi rho 1 T s (A, t) = 0 := by
  obtain ⟨a, ha⟩ := hA
  have h0 : saTaxa lam mu psi rho 1 s A = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
  unfold saDens rankTreeDens
  refine Finset.sum_eq_zero fun τ _ => ?_
  simp only [h0, zero_mul, ite_self]

/-- With `r = 1` the density of a tree with no sampled ancestor is Stadler's `bdsDens`. -/
theorem saDens_one_empty (s : ι → ℝ) (t : TimeTree ι) :
    saDens lam mu psi rho 1 T s (∅, t) = bdsDens lam mu psi rho T s t := by
  simp only [saDens, saTaxa_empty, saHeights_empty, saTip_one, bdsDens]

/-- **With `r = 1` the measure is Stadler's measure with removal**, on the trees with no sampled
ancestor. -/
theorem saMeasure_one [Nonempty ι] (s : ι → ℝ) :
    saMeasure lam mu psi rho 1 T s = (bdsMeasure lam mu psi rho T s).map (Prod.mk ∅) := by
  rw [saMeasure_eq_sum, Measure.sum_fintype, Finset.sum_eq_single (∅ : Finset ι)]
  · rw [saFiberRef_empty, bdsMeasure]
    congr 2
    funext t
    exact saDens_one_empty s t
  · intro A _ hA
    have e : (fun t => saDens lam mu psi rho 1 T s (A, t)) = 0 :=
      funext fun t => saDens_one_of_nonempty s (Finset.nonempty_iff_ne_empty.2 hA) t
    rw [e, withDensity_zero, Measure.map_zero]
  · simp

/-- **With `r = 1` the fossilized birth-death prior is the birth-death-sampling prior with
removal** `bdsPrior`, carried to the sampled-ancestor trees with no sampled ancestor. -/
theorem saPrior_one [Nonempty ι] (s : ι → ℝ) :
    saPrior lam mu psi rho 1 T s = (bdsPrior lam mu psi rho T s).map (Prod.mk ∅) := by
  unfold saPrior bdsPrior
  rw [saMeasure_one, Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    Set.preimage_univ, Measure.map_smul]
  exact measurable_prodMk_left.aemeasurable

/-! ### A positive probability of no sampled descendant -/

/-- **With extinction, a lineage before the present has no sampled descendant with positive
probability**: `p₀ t > 0` for `t > 0`, when `λ, μ > 0`, `ψ ≥ 0`, `ρ ≤ 1`, `c₁ > 0`, `c₂ > -1`.
With `E = e^{c₁ t / 2}`, `E (λ + μ + ψ) B - 2 E B' = (λ + μ + ψ - c₁)(1 + c₂)(E² - 1) + 4 λ (1 - ρ)`,
and `λ + μ + ψ > c₁` as `c₁² = (λ + μ + ψ)² - 4 λ μ`. -/
theorem bdsP0_pos (hl : 0 < lam) (hm : 0 < mu) (hp : 0 ≤ psi) (hr : rho ≤ 1)
    (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {t : ℝ} (ht : 0 < t) :
    0 < bdsP0 lam mu psi rho t := by
  have hB := bdsB_pos hc1 hc2 ht.le
  have hsq := bdsC1_sq (lam := lam) (mu := mu) (psi := psi) (mul_nonneg hl.le hp)
  set c := bdsC1 lam mu psi with hc
  set d := bdsC2 lam mu psi rho with hd
  set a := lam + mu + psi
  have hcd : c * d = -(lam - mu - 2 * lam * rho - psi) := by
    rw [hd, bdsC2, ← hc]; field_simp
  have hac : c < a := by nlinarith [mul_pos hl hm]
  set E := Real.exp (c * t / 2) with hE
  set F := Real.exp (-(c * t / 2)) with hF
  have hE1 : 1 < E := Real.one_lt_exp_iff.2 (by positivity)
  have hEF : E * F = 1 := by rw [hE, hF, ← Real.exp_add]; simp
  have hBe : bdsB lam mu psi rho t = F * (1 - d) + E * (1 + d) := by
    rw [bdsB]
  have hB'e : bdsB' lam mu psi rho t = c / 2 * (E * (1 + d) - F * (1 - d)) := rfl
  have key : E * (a * bdsB lam mu psi rho t - 2 * bdsB' lam mu psi rho t)
      = (a - c) * (1 + d) * (E ^ 2 - 1) + 4 * lam * (1 - rho) := by
    rw [hBe, hB'e]
    linear_combination (a + c) * (1 - d) * hEF - 2 * hcd
  have hpos : 0 < a * bdsB lam mu psi rho t - 2 * bdsB' lam mu psi rho t := by
    have h1 : 0 < (a - c) * (1 + d) * (E ^ 2 - 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)
    have h2 : 0 ≤ 4 * lam * (1 - rho) := by nlinarith
    have h3 : 0 < E * (a * bdsB lam mu psi rho t - 2 * bdsB' lam mu psi rho t) := by
      rw [key]; linarith
    exact pos_of_mul_pos_right h3 (by linarith)
  unfold bdsP0
  refine div_pos ?_ (by linarith)
  rw [mul_div_assoc', sub_pos, div_lt_iff₀ hB]
  linarith

/-- For sampling without removal (`r = 0`), a fossil tip has a positive factor when `λ, μ, ψ > 0`
and `0 ≤ ρ ≤ 1`. -/
theorem saTip_zero_pos (hl : 0 < lam) (hm : 0 < mu) (hp : 0 < psi) (hr0 : 0 ≤ rho)
    (hr1 : rho ≤ 1) {y : ℝ} (hy : 0 ≤ y) (hρ : y = 0 → 0 < rho) :
    0 < saTip lam mu psi rho 0 y := by
  have hc1 := bdsC1_pos (mu := mu) hl hp
  have hc2 := bdsC2_gt (mu := mu) hl hp hr0
  refine saTip_pos hc1 hc2 hy hρ fun hy' => ⟨hp, ?_⟩
  rw [zero_add, sub_zero, one_mul]
  exact bdsP0_pos hl hm hp.le hr1 hc1 hc2 hy'

end PhyloLean
