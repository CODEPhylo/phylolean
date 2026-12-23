import PhyloLean.Cites
import PhyloLean.Coalescent.Density

/-!
# The exponent of the coalescent density as an integral over lineage counts

The density of a coalescence (`stepDens`) has the exponent `∑_q (σ - start q)⁺` over the pairs `q`
of blocks present, `start q` being the height from which both blocks of `q` exist. The usual way to
write the density of the coalescent with serially sampled tips is with `∫ C(k(u), 2) du` over the
interval since the last event, `k(u)` being the number of lineages present at height `u`. The two
agree: a pair contributes the time for which both its blocks have been present, and at each height
the pairs present are the pairs of the lineages present.

| Object | Meaning |
|---|---|
| `lineages 𝒜 T t₀ u` | the number of blocks of the state `(𝒜, T, t₀)` present at height `u`: those born by `u` |

| Theorem | Statement |
|---|---|
| `choose_lineages_eq` | at each height, `C(k(u), 2)` is the number of pairs of blocks both present |
| `sum_pairStart_eq_integral` | `∑_q (σ - start q)⁺ = ∫_{(t₀, σ]} C(k(u), 2) du` |
| `stepDens_eq_lineages` | **the density of a coalescence of `p` at `σ` is `(1/θ) exp(-∫_{(t₀, σ]} C(k(u), 2) du / θ)` after the start of `p`** |
-/

open MeasureTheory Finset Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of blocks of the state `(𝒜, T, t₀)` present at height `u`: those born by `u`. -/
noncomputable def lineages (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ u : ℝ) : ℕ :=
  (𝒜.filter fun Z => birth T Z t₀ ≤ u).card

theorem le_pairStart (T : Gen ι) (t₀ : ℝ) (q : Sym2 (Finset ι)) : t₀ ≤ pairStart T t₀ q := by
  induction q using Sym2.ind with
  | _ X Y => rw [pairStart_mk]; exact le_max_of_le_left (le_birth T X t₀)

/-- **At each height, `C(k(u), 2)` is the number of pairs of blocks both present.** -/
theorem choose_lineages_eq (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ u : ℝ) :
    ((lineages 𝒜 T t₀ u).choose 2 : ℝ)
      = ∑ q ∈ pairsOf 𝒜, (Ici (pairStart T t₀ q)).indicator (fun _ => (1 : ℝ)) u := by
  classical
  have e : (pairsOf 𝒜).filter (fun q => pairStart T t₀ q ≤ u)
      = pairsOf (𝒜.filter fun Z => birth T Z t₀ ≤ u) := by
    ext q
    induction q using Sym2.ind with
    | _ X Y =>
      simp only [Finset.mem_filter, mem_pairsOf, isPair_mk_iff, pairStart_mk, max_le_iff]
      tauto
  have hsum : ∑ q ∈ pairsOf 𝒜, (Ici (pairStart T t₀ q)).indicator (fun _ => (1 : ℝ)) u
      = (((pairsOf 𝒜).filter fun q => pairStart T t₀ q ≤ u).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : pairStart T t₀ q ≤ u
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 h), if_pos h, Nat.cast_one]
    · rw [Set.indicator_of_notMem (fun h' => h (Set.mem_Ici.1 h')), if_neg h, Nat.cast_zero]
  rw [hsum, e, card_pairsOf, lineages]

/-- The time in `(t₀, σ]` from a height `m ≥ t₀` on is `(σ - m)⁺`. -/
theorem integral_Ioc_indicator_Ici {t₀ σ m : ℝ} (hm : t₀ ≤ m) :
    ∫ u in Ioc t₀ σ, (Ici m).indicator (fun _ => (1 : ℝ)) u = max (σ - m) 0 := by
  rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one,
    Measure.real_def, Measure.restrict_apply measurableSet_Ici]
  have hvol : volume (Ici m ∩ Ioc t₀ σ) = ENNReal.ofReal (σ - m) := by
    refine le_antisymm ?_ ?_
    · rw [← Real.volume_Icc]
      exact measure_mono fun u ⟨h1, _, h3⟩ => ⟨h1, h3⟩
    · rw [← Real.volume_Ioc]
      exact measure_mono fun u ⟨h1, h2⟩ => ⟨le_of_lt h1, lt_of_le_of_lt hm h1, h2⟩
  rw [hvol, ENNReal.toReal_ofReal']

/-- **The exponent as an integral of the number of pairs of lineages.** -/
theorem sum_pairStart_eq_integral (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ σ : ℝ) :
    ∑ q ∈ pairsOf 𝒜, max (σ - pairStart T t₀ q) 0
      = ∫ u in Ioc t₀ σ, ((lineages 𝒜 T t₀ u).choose 2 : ℝ) := by
  simp_rw [choose_lineages_eq]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun q _ =>
      (integral_Ioc_indicator_Ici (le_pairStart T t₀ q)).symm
  · intro q _
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Ici

/-- **The density of a coalescence, with the number of lineages.** The density at `σ` of "the pair
`p` merges first, at height `σ`" from the state `(𝒜, T, t₀)` is
`(1/θ) exp(-∫_{(t₀, σ]} C(k(u), 2) du / θ)` after the start of `p`, with `k(u)` the number of
lineages present at height `u`. Along a history, `histDens` is the product of these, each from the
state reached by the previous coalescences and over the interval since the previous one. -/
@[cites kingman1982a tavare1984
  "the density of the coalescent, `∏ (1/θ) exp(-C(k, 2) Δt / θ)`"]
theorem stepDens_eq_lineages (θ : ℝ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) (σ : ℝ) :
    stepDens θ 𝒜 T t₀ p σ
      = if pairStart T t₀ p < σ then
          ENNReal.ofReal (θ⁻¹ *
            Real.exp (-(∫ u in Ioc t₀ σ, ((lineages 𝒜 T t₀ u).choose 2 : ℝ)) / θ))
        else 0 := by
  unfold stepDens firstRingDens
  rw [sum_pairStart_eq_integral]

end PhyloLean
