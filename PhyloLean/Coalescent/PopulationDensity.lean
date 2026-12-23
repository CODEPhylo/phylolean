import PhyloLean.Cites
import PhyloLean.Coalescent.PopulationFunction
import PhyloLean.Coalescent.ParamKernel

/-!
# The coalescent with a population function, and its conditioning on completion

For a size `f` (a `SizeFun`) with intensity `I(t) = ∫₀ᵗ du / N(u)`, the coalescence of the pair
`p` first, at height `σ`, has the density `N(σ)⁻¹ exp(-∑_q (I σ - I (start q))⁺)` after the start
of `p` (`popStepDens`), and a time-tree the product of these along its history (`popDens f s t₀`,
`treeDensOf` of the step density). This is the density an engine computes, with `1 / N` where the
general formula of `VaryingDensity.lean` has the derivative of the time change.

When `f` is a `PopFun` (the intensity diverges) it is the density of the coalescent on
`refMeasure s` (`treePrior_eq_withDensity_pop`). When the intensity stays bounded, as for an
exponential size with a negative growth rate (`PopulationFunction.lean`), the lineages may never
all coalesce, and `popDens f` is an **unnormalised** density: its total mass `popNorm f s t₀` is the
probability that the coalescent completes, with `0 < popNorm ≤ 1` (`popNorm_pos`, `popNorm_le_one`),
and `< 1` with two or more tips (`popNorm_lt_one`). Griffiths and Tavaré (1994, p. 404) assume a
diverging intensity so that the coalescent completes with probability one; the bounded case, and its
conditioning, are not theirs.
No defective law is used here: the meaning of the size is **the coalescent conditioned on
completion**, `coalescentCond f s t₀ = (popNorm)⁻¹ • (refMeasure s).withDensity (popDens f s t₀)`, a
probability measure; for a `PopFun` it is the coalescent itself (`coalescentCond_eq_treePrior`).

**Truncation.** The density of a tree uses the size on `[0, root height]` only: for `T` above every
coalescence height it agrees with the density for `f.truncate T`, the size `f` up to `T` and the
constant `N(T)` beyond, which is a `PopFun` (`popDens_truncate`). So the mass of the trees with
every coalescence by `T` is the probability, under the coalescent with `f.truncate T`, of
completing by `T` (`withDensity_heightsLe`), and the conditioned coalescent is the limit, as
`T → ∞`, of the coalescent with the true size on `[0, T]` conditioned on completing by `T`
(**`tendsto_coalescentCond`**).

**Engines.** Engines compute `popDens f` without dividing by `popNorm f`. For a `PopFun` (in
particular any exponential size with `g ≥ 0`) this is exact, `popNorm = 1`. For an exponential size
with `g < 0` it is not a density of a law: it is off by the factor `popNorm`, which is `< 1` and
depends on the parameters `(N₀, g)`, so a posterior over `g` computed from it is not the posterior
of the conditioned coalescent.

| Object | Meaning |
|---|---|
| `popStepDens f` | `N(σ)⁻¹ exp(-∑_q (I σ - I (start q))⁺)` after the start of `p`, else `0` |
| `popDens f s t₀` | `treeDensOf (popStepDens f) s t₀`, the (unnormalised) density on tree space |
| `SizeFun.truncate f T` | the `PopFun` equal to `f` on `[0, T]` and to `N(T)` beyond |
| `heightsLe T` | the trees whose coalescences are all at heights `≤ T` |
| `popNorm f s t₀` | `∫ popDens f s t₀ d(refMeasure s)`, the probability of completion |
| `coalescentCond f s t₀` | the coalescent with the size `f` conditioned on completion |

| Theorem | Statement |
|---|---|
| `isStepDens_popStepDens` | for a `PopFun`, `popStepDens f` is a step density of `f.timeChange` |
| `treePrior_eq_withDensity_pop` | **`treePrior f.timeChange s t₀ = (refMeasure s).withDensity (popDens f s t₀)`** for a `PopFun` |
| `measurable_popDens_param` | the density is measurable jointly in a parameter of the size and the tree |
| `popDens_truncate` | the density of a tree with coalescences by `T` is that of `f.truncate T` |
| `withDensity_heightsLe` | the mass of `A ∩ heightsLe T` is `treePrior (f.truncate T).timeChange s t₀ (A ∩ heightsLe T)` |
| `popNorm_le_one`, `popNorm_pos`, `popNorm_popFun` | `0 < popNorm ≤ 1`, and `= 1` for a `PopFun` |
| `coalescentCond_eq_treePrior` | **for a `PopFun` the conditioned coalescent is `treePrior f.timeChange s t₀`** |
| `tendsto_coalescentCond` | **`coalescentCond f s t₀ A = lim_T P_T(A ∩ heightsLe T) / P_T(heightsLe T)`, `P_T` the coalescent with `f.truncate T`** |
-/

open MeasureTheory ProbabilityTheory Finset Set Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The step density -/

/-- The density at `σ` of "the pair `p` is the first to merge, at height `σ`", for the size `f`:
the rate `1 / N(σ)` times the density of the first clock in the time of the intensity. See
`popStepDens_eq` for it written out. -/
noncomputable def popStepDens (f : SizeFun) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) (σ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (f.rate σ) *
    firstRingDens 1 (fun q => f.intensity (pairStart T t₀ q)) (pairsOf 𝒜) p (f.intensity σ)

/-- **The density of a coalescence for a population size**:
`N(σ)⁻¹ exp(-∑_q (I σ - I (start q))⁺)` after the start of `p`, `I` the intensity. -/
theorem popStepDens_eq (f : SizeFun) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) (σ : ℝ) :
    popStepDens f 𝒜 T t₀ p σ
      = if pairStart T t₀ p < σ then
          ENNReal.ofReal ((f.N (max σ 0))⁻¹ * Real.exp (-∑ q ∈ pairsOf 𝒜,
            max (f.intensity σ - f.intensity (pairStart T t₀ q)) 0))
        else 0 := by
  unfold popStepDens firstRingDens
  simp only [f.strictMono_intensity.lt_iff_lt, inv_one, one_mul, div_one]
  split_ifs
  · rw [← ENNReal.ofReal_mul (f.rate_pos σ).le]
    rfl
  · rw [mul_zero]

theorem popStepDens_ne_zero_iff (f : SizeFun) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) (σ : ℝ) : popStepDens f 𝒜 T t₀ p σ ≠ 0 ↔ pairStart T t₀ p < σ := by
  rw [popStepDens_eq]
  split_ifs with h
  · exact iff_of_true (ENNReal.ofReal_pos.2 (mul_pos (f.rate_pos σ) (Real.exp_pos _))).ne' h
  · exact iff_of_false (fun h' => h' rfl) h

theorem popStepDens_ne_top (f : SizeFun) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) (σ : ℝ) : popStepDens f 𝒜 T t₀ p σ ≠ ∞ := by
  rw [popStepDens_eq]
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

theorem popStepDens_ae_eq (f : PopFun) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ)
    (p : Sym2 (Finset ι)) :
    ∀ᵐ σ, popStepDens f.toSizeFun 𝒜 T t₀ p σ = varStepDens f.timeChange 𝒜 T t₀ p σ := by
  filter_upwards [f.ae_deriv_timeChange] with σ hσ
  rw [popStepDens, varStepDens, hσ]
  rfl

/-! ### Measurability in the parameters -/

section Param

variable {Φ : Type*} [MeasurableSpace Φ]

/-- The rate is measurable jointly in a parameter of the size. -/
theorem measurable_rate_param {F : Φ → SizeFun}
    (hF : Measurable fun z : Φ × ℝ => (F z.1).N z.2) :
    Measurable fun z : Φ × ℝ => (F z.1).rate z.2 :=
  (hF.comp (measurable_fst.prodMk (measurable_snd.max measurable_const))).inv

/-- A set integral over `(lo z, hi z]` is measurable in `z` when the integrand is jointly
measurable. -/
theorem measurable_setIntegral_Ioc_param {Ψ : Type*} [MeasurableSpace Ψ] {G : Ψ × ℝ → ℝ}
    (hG : Measurable G) {lo hi : Ψ → ℝ} (hlo : Measurable lo) (hhi : Measurable hi) :
    Measurable fun z => ∫ u in Ioc (lo z) (hi z), G (z, u) := by
  have hm : Measurable fun w : Ψ × ℝ =>
      (Ioc (lo w.1) (hi w.1)).indicator (fun u => G (w.1, u)) w.2 := by
    have e : (fun w : Ψ × ℝ => (Ioc (lo w.1) (hi w.1)).indicator (fun u => G (w.1, u)) w.2)
        = fun w => if lo w.1 < w.2 ∧ w.2 ≤ hi w.1 then G w else 0 := by
      funext w
      simp only [Set.indicator_apply, Set.mem_Ioc]
    rw [e]
    exact Measurable.ite ((measurableSet_lt (hlo.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hhi.comp measurable_fst))) hG measurable_const
  have h := (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  simpa only [integral_indicator measurableSet_Ioc] using h

/-- The intensity is measurable jointly in a parameter of the size and the time: a parametric
integral. -/
theorem measurable_intensity_param {F : Φ → SizeFun}
    (hF : Measurable fun z : Φ × ℝ => (F z.1).N z.2) :
    Measurable fun z : Φ × ℝ => (F z.1).intensity z.2 := by
  have hr : Measurable fun w : (Φ × ℝ) × ℝ => (F w.1.1).rate w.2 :=
    (measurable_rate_param hF).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have e : (fun z : Φ × ℝ => (F z.1).intensity z.2) = fun z =>
      (∫ u in Ioc (0 : ℝ) z.2, (F z.1).rate u) - ∫ u in Ioc z.2 0, (F z.1).rate u := by
    funext z; rfl
  rw [e]
  exact (measurable_setIntegral_Ioc_param hr measurable_const measurable_snd).sub
    (measurable_setIntegral_Ioc_param hr measurable_snd measurable_const)

/-- `popStepDens` is measurable jointly in a parameter of the size, the genealogy, the time and
the height. -/
theorem measurable_popStepDens_param {F : Φ → SizeFun}
    (hF : Measurable fun z : Φ × ℝ => (F z.1).N z.2) (𝒜 : Finset (Finset ι))
    (p : Sym2 (Finset ι)) :
    Measurable fun y : Φ × (Gen ι × ℝ × ℝ) => popStepDens (F y.1) 𝒜 y.2.1 y.2.2.1 p y.2.2.2 := by
  unfold popStepDens firstRingDens
  have hΛ := measurable_intensity_param hF
  have hps : ∀ q, Measurable fun y : Φ × (Gen ι × ℝ × ℝ) =>
      (F y.1).intensity (pairStart y.2.1 y.2.2.1 q) := fun q =>
    hΛ.comp (f := fun y : Φ × (Gen ι × ℝ × ℝ) => (y.1, pairStart y.2.1 y.2.2.1 q))
      (measurable_fst.prodMk ((measurable_pairStart q).comp
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
  have hσ : Measurable fun y : Φ × (Gen ι × ℝ × ℝ) => (F y.1).intensity y.2.2.2 :=
    hΛ.comp (f := fun y : Φ × (Gen ι × ℝ × ℝ) => (y.1, y.2.2.2))
      (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hr : Measurable fun y : Φ × (Gen ι × ℝ × ℝ) => (F y.1).rate y.2.2.2 :=
    (measurable_rate_param hF).comp (f := fun y : Φ × (Gen ι × ℝ × ℝ) => (y.1, y.2.2.2))
      (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  refine (ENNReal.measurable_ofReal.comp hr).mul ?_
  refine Measurable.ite (measurableSet_lt (hps p) hσ) ?_ measurable_const
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp ?_))
  refine (Measurable.neg ?_).div_const 1
  exact Finset.measurable_sum _ fun q _ => (hσ.sub (hps q)).max measurable_const

theorem measurable_popStepDens (f : SizeFun) (𝒜 : Finset (Finset ι)) (p : Sym2 (Finset ι)) :
    Measurable fun y : Gen ι × ℝ × ℝ => popStepDens f 𝒜 y.1 y.2.1 p y.2.2 :=
  (measurable_popStepDens_param (Φ := Unit) (F := fun _ => f)
    (f.measurable.comp measurable_snd) 𝒜 p).comp
    (f := fun y : Gen ι × ℝ × ℝ => (((), y) : Unit × (Gen ι × ℝ × ℝ)))
    (measurable_const.prodMk measurable_id)

end Param

/-! ### The density on tree space -/

/-- The density of the coalescent with the size `f` on tree space, unnormalised when the intensity
of `f` stays bounded. -/
noncomputable abbrev popDens (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) : TimeTree ι → ℝ≥0∞ :=
  treeDensOf (popStepDens f) s t₀

theorem measurable_popDens (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) :
    Measurable (popDens (ι := ι) f s t₀) :=
  measurable_treeDensOf (measurable_popStepDens f) s t₀

/-- **The density is measurable jointly in a parameter of the size and the tree.** -/
theorem measurable_popDens_param {Φ : Type*} [MeasurableSpace Φ] {F : Φ → SizeFun}
    (hF : Measurable fun z : Φ × ℝ => (F z.1).N z.2) (s : ι → ℝ) (t₀ : ℝ) :
    Measurable fun z : Φ × TimeTree ι => popDens (F z.1) s t₀ z.2 :=
  measurable_treeDensOf_param (D := fun φ => popStepDens (F φ))
    (measurable_popStepDens_param hF) s t₀

theorem popDens_ne_top [Nonempty ι] (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) (t : TimeTree ι) :
    popDens f s t₀ t ≠ ∞ := by
  unfold popDens treeDensOf
  refine ENNReal.sum_ne_top.2 fun r _ => ?_
  split_ifs
  · exact histDensOf_ne_top (popStepDens_ne_top f) _ _ _ _ _ _
  · exact ENNReal.zero_ne_top

/-- `popStepDens f` is a step density of the time change of a population function. -/
theorem isStepDens_popStepDens (f : PopFun) :
    IsStepDens f.timeChange
      (popStepDens f.toSizeFun : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞) := by
  refine ⟨fun 𝒜 T t₀ p hp g hg => ?_, fun 𝒜 p => measurable_popStepDens _ 𝒜 p⟩
  rw [lintegral_firstPair_var f.diffOffCountable_timeChange 𝒜 T t₀ hp hg]
  refine lintegral_congr_ae ?_
  filter_upwards [popStepDens_ae_eq f 𝒜 T t₀ p] with σ hσ
  rw [hσ]

/-- **The coalescent with a population function is a density on tree space**: the law of the
time-tree is the reference measure `refMeasure s` with the density `popDens f s t₀`, built from
the sizes `N` and the intensity alone. -/
theorem treePrior_eq_withDensity_pop [Nonempty ι] (f : PopFun) (s : ι → ℝ) (t₀ : ℝ) :
    treePrior f.timeChange s t₀ = (refMeasure s).withDensity (popDens f.toSizeFun s t₀) :=
  treePrior_eq_withDensity_of (isStepDens_popStepDens f) s t₀

/-! ### Where the density vanishes -/

/-- Two step densities that vanish at the same places give history densities that vanish at the
same places. -/
theorem histDensOf_ne_zero_iff {d₁ d₂ : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (h : ∀ 𝒜 G t p σ, d₁ 𝒜 G t p σ ≠ 0 ↔ d₂ 𝒜 G t p σ ≠ 0) :
    ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (G : Gen ι) (t : ℝ) (L : List (Sym2 (Finset ι)))
      (x : Fin k → ℝ), histDensOf d₁ k 𝒜 G t L x ≠ 0 ↔ histDensOf d₂ k 𝒜 G t L x ≠ 0
  | 0, _, _, _, _, _ => Iff.rfl
  | _ + 1, _, _, _, [], _ => Iff.rfl
  | k + 1, 𝒜, G, t, p :: L, x => by
    simp only [histDensOf]
    rw [mul_ne_zero_iff, mul_ne_zero_iff, h, histDensOf_ne_zero_iff h k]

theorem treeDensOf_ne_zero_iff
    {d₁ d₂ : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞}
    (h : ∀ 𝒜 G t p σ, d₁ 𝒜 G t p σ ≠ 0 ↔ d₂ 𝒜 G t p σ ≠ 0) (s : ι → ℝ) (t₀ : ℝ)
    (t : TimeTree ι) : treeDensOf d₁ s t₀ t ≠ 0 ↔ treeDensOf d₂ s t₀ t ≠ 0 := by
  unfold treeDensOf
  rw [Ne, Ne, Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff]
  refine not_congr (forall_congr' fun r => imp_congr_right fun _ => ?_)
  split_ifs
  · exact not_iff_not.1 (histDensOf_ne_zero_iff h _ _ _ _ _ _)
  · exact Iff.rfl

/-- The density vanishes at the same trees for every size. -/
theorem support_popDens (f f' : SizeFun) (s : ι → ℝ) (t₀ : ℝ) :
    Function.support (popDens (ι := ι) f s t₀) = Function.support (popDens f' s t₀) := by
  ext t
  exact treeDensOf_ne_zero_iff (fun 𝒜 G t p σ => by
    rw [popStepDens_ne_zero_iff, popStepDens_ne_zero_iff]) s t₀ t

/-! ### Truncation -/

/-- The size `f` up to the age `T` (or `0`, if `T < 0`), and the constant `N(T)` beyond. -/
noncomputable def SizeFun.truncSize (f : SizeFun) (T : ℝ) : SizeFun where
  N u := f.N (min u (max T 0))
  measurable := f.measurable.comp (measurable_id.min measurable_const)
  bddBelow _ := by
    obtain ⟨c, hc, h⟩ := f.bddBelow (max T 0)
    exact ⟨c, hc, fun u hu => h _ ⟨le_min hu.1 (le_max_right _ _), min_le_right _ _⟩⟩
  contOff := by
    obtain ⟨S, hS, hc⟩ := f.contOff
    refine ⟨insert (max T 0) S, hS.insert _, fun u hu hnot => ?_⟩
    rcases lt_or_gt_of_ne (fun h : u = max T 0 => hnot (by rw [h]; exact mem_insert _ _))
      with h | h
    · refine (hc u hu fun h' => hnot (mem_insert_of_mem _ h')).congr ?_
      exact (eventually_lt_nhds h).mono fun v hv => by
        show f.N v = f.N (min v (max T 0)); rw [min_eq_left hv.le]
    · refine (continuousAt_const (y := f.N (max T 0))).congr ?_
      exact (eventually_gt_nhds h).mono fun v hv => by
        show f.N (max T 0) = f.N (min v (max T 0)); rw [min_eq_right hv.le]

theorem SizeFun.truncSize_rate (f : SizeFun) {T σ : ℝ} (hσ : σ ≤ max T 0) :
    (f.truncSize T).rate σ = f.rate σ := by
  show (f.N (min (max σ 0) (max T 0)))⁻¹ = (f.N (max σ 0))⁻¹
  rw [min_eq_left (max_le hσ (le_max_right _ _))]

theorem SizeFun.truncSize_intensity (f : SizeFun) {T t : ℝ} (ht : t ≤ max T 0) :
    (f.truncSize T).intensity t = f.intensity t :=
  intervalIntegral.integral_congr fun u hu => by
    refine f.truncSize_rate ?_
    rcases Set.mem_uIcc.1 hu with h | h
    · exact h.2.trans ht
    · exact h.2.trans (le_max_right _ _)

theorem SizeFun.tendsto_truncSize (f : SizeFun) (T : ℝ) :
    Tendsto (f.truncSize T).intensity atTop atTop := by
  set T' := max T 0
  set c := (f.N T')⁻¹
  have hc : 0 < c := inv_pos.2 (f.N_pos (le_max_right _ _))
  have e : ∀ t, T' ≤ t →
      (f.truncSize T).intensity t = (f.truncSize T).intensity T' + (t + -T') * c := by
    intro t ht
    have h1 := (f.truncSize T).intensity_sub T' t
    have h2 : ∫ u in T'..t, (f.truncSize T).rate u = ∫ _ in T'..t, c :=
      intervalIntegral.integral_congr fun u hu => by
        rw [uIcc_of_le ht] at hu
        show (f.N (min (max u 0) T'))⁻¹ = c
        rw [min_eq_right (hu.1.trans (le_max_left _ _))]
    rw [h2, intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  refine Tendsto.congr' ((eventually_ge_atTop T').mono fun t ht => (e t ht).symm) ?_
  exact tendsto_atTop_add_const_left _ _
    ((tendsto_atTop_add_const_right _ (-T') tendsto_id).atTop_mul_const hc)

/-- The truncation of `f` at `T`: `f` up to `T`, the constant `N(T)` beyond, a population
function. -/
noncomputable def SizeFun.truncate (f : SizeFun) (T : ℝ) : PopFun :=
  (f.truncSize T).toPopFun (f.tendsto_truncSize T)

@[simp] theorem SizeFun.truncate_N (f : SizeFun) (T u : ℝ) :
    (f.truncate T).N u = f.N (min u (max T 0)) := rfl

theorem popStepDens_truncate (f : SizeFun) {T σ : ℝ} (hσ : σ ≤ T) (𝒜 : Finset (Finset ι))
    (G : Gen ι) (t₀ : ℝ) (p : Sym2 (Finset ι)) :
    popStepDens (f.truncate T).toSizeFun 𝒜 G t₀ p σ = popStepDens f 𝒜 G t₀ p σ := by
  have hσ' : σ ≤ max T 0 := hσ.trans (le_max_left _ _)
  show popStepDens (f.truncSize T) 𝒜 G t₀ p σ = _
  rw [popStepDens_eq, popStepDens_eq]
  split_ifs with h
  · have hN : (f.truncSize T).N (max σ 0) = f.N (max σ 0) := by
      show f.N (min (max σ 0) (max T 0)) = _
      rw [min_eq_left (max_le hσ' (le_max_right _ _))]
    have hs : ∀ q, max ((f.truncSize T).intensity σ - (f.truncSize T).intensity
        (pairStart G t₀ q)) 0 = max (f.intensity σ - f.intensity (pairStart G t₀ q)) 0 := by
      intro q
      by_cases hq : pairStart G t₀ q ≤ σ
      · rw [f.truncSize_intensity hσ', f.truncSize_intensity (hq.trans hσ')]
      · have h1 := (f.truncSize T).strictMono_intensity (not_le.1 hq)
        have h2 := f.strictMono_intensity (not_le.1 hq)
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    rw [hN, Finset.sum_congr rfl fun q _ => hs q]
  · rfl

/-- Two step densities that agree at heights `≤ T` give the same history density at heights
`≤ T`. -/
theorem histDensOf_congr_le
    {d₁ d₂ : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞} {T : ℝ}
    (h : ∀ 𝒜 G t p σ, σ ≤ T → d₁ 𝒜 G t p σ = d₂ 𝒜 G t p σ) :
    ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (G : Gen ι) (t : ℝ) (L : List (Sym2 (Finset ι)))
      (x : Fin k → ℝ), (∀ i, x i ≤ T) → histDensOf d₁ k 𝒜 G t L x = histDensOf d₂ k 𝒜 G t L x
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, [], _, _ => rfl
  | k + 1, 𝒜, G, t, p :: L, x, hx => by
    simp only [histDensOf]
    rw [h _ _ _ _ _ (hx 0), histDensOf_congr_le h k _ _ _ L _ fun i => hx i.succ]

/-- The trees whose coalescences, in order of rank, are all at heights `≤ T`. -/
def heightsLe (T : ℝ) : Set (TimeTree ι) :=
  {t | ∀ i, rankHeights t.toGen (Fintype.card ι - 1) i ≤ T}

theorem measurableSet_heightsLe (T : ℝ) : MeasurableSet (heightsLe (ι := ι) T) := by
  simp only [heightsLe, Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (((measurable_pi_apply i).comp (measurable_rankHeights _)).comp TimeTree.measurable_toGen)
    measurable_const

theorem monotone_heightsLe : Monotone (heightsLe (ι := ι)) :=
  fun _ _ hab _ ht i => (ht i).trans hab

theorem iUnion_heightsLe : ⋃ T, heightsLe (ι := ι) T = univ := by
  refine eq_univ_of_forall fun t => mem_iUnion.2 ⟨∑ i, |rankHeights t.toGen
    (Fintype.card ι - 1) i|, fun i => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |rankHeights t.toGen (Fintype.card ι - 1) j|)
        (fun j _ => abs_nonneg _) (mem_univ i))⟩

theorem treeDensOf_congr_le
    {d₁ d₂ : Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞} {T : ℝ}
    (h : ∀ 𝒜 G t p σ, σ ≤ T → d₁ 𝒜 G t p σ = d₂ 𝒜 G t p σ) (s : ι → ℝ) (t₀ : ℝ)
    {t : TimeTree ι} (ht : t ∈ heightsLe T) : treeDensOf d₁ s t₀ t = treeDensOf d₂ s t₀ t := by
  unfold treeDensOf
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · exact histDensOf_congr_le h _ _ _ _ _ _ ht
  · rfl

/-- **The density of a tree with its coalescences by `T` uses the size on `[0, T]` only.** -/
theorem popDens_truncate (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) {T : ℝ} {t : TimeTree ι}
    (ht : t ∈ heightsLe T) : popDens (f.truncate T).toSizeFun s t₀ t = popDens f s t₀ t :=
  treeDensOf_congr_le (fun _ _ _ _ _ hσ => popStepDens_truncate f hσ _ _ _ _) s t₀ ht

/-- **The mass of the trees with their coalescences by `T`** is their probability under the
coalescent with the truncated size `f.truncate T`. -/
theorem withDensity_heightsLe [Nonempty ι] (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) {A : Set (TimeTree ι)}
    (hA : MeasurableSet A) (T : ℝ) :
    (refMeasure s).withDensity (popDens f s t₀) (A ∩ heightsLe T)
      = treePrior (f.truncate T).timeChange s t₀ (A ∩ heightsLe T) := by
  have hm := hA.inter (measurableSet_heightsLe T)
  rw [treePrior_eq_withDensity_pop, withDensity_apply _ hm, withDensity_apply _ hm]
  exact setLIntegral_congr_fun hm fun t ht => (popDens_truncate f s t₀ ht.2).symm

/-! ### The probability of completion -/

/-- The total mass of `popDens f s t₀`: the probability that the coalescent with the size `f`
completes. -/
noncomputable def popNorm [Nonempty ι] (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, popDens f s t₀ t ∂refMeasure s

variable [Nonempty ι]

theorem withDensity_univ_popDens (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) :
    (refMeasure s).withDensity (popDens f s t₀) univ = popNorm f s t₀ := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, popNorm]

theorem tendsto_withDensity_heightsLe (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) {A : Set (TimeTree ι)} :
    Tendsto (fun T => (refMeasure s).withDensity (popDens f s t₀) (A ∩ heightsLe T)) atTop
      (𝓝 ((refMeasure s).withDensity (popDens f s t₀) A)) := by
  have h := tendsto_measure_iUnion_atTop (μ := (refMeasure s).withDensity (popDens f s t₀))
    (s := fun T => A ∩ heightsLe T) fun a b hab => inter_subset_inter_right _
      (monotone_heightsLe hab)
  rwa [← inter_iUnion, iUnion_heightsLe, inter_univ] at h

/-- **The probability of completion is at most `1`.** -/
theorem popNorm_le_one (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) : popNorm f s t₀ ≤ 1 := by
  rw [← withDensity_univ_popDens]
  refine le_of_tendsto' (tendsto_withDensity_heightsLe f s t₀ (A := univ)) fun T => ?_
  rw [withDensity_heightsLe f s t₀ MeasurableSet.univ]
  exact prob_le_one

/-- For a population function the probability of completion is `1`. -/
@[cites griffiths1994 griffiths1998
  "the coalescent with a varying size reaches a common ancestor with probability one when the \
  intensity `Λ(∞) = ∫₀^∞ du / N(u)` diverges"
  "Sources: Griffiths and Tavaré 1994 (p. 404, where `Λ(∞) = ∞` is assumed for this reason); \
  Griffiths and Tavaré 1998 (p. 279, the same assumption, for the ancestors of the whole \
  population). both assume the divergence and treat no bounded intensity. For a sample taken at \
  one time the converse follows from Griffiths and Tavaré (1998), eq. (2.2), the law of the \
  number of ancestors at time `t` for any size, by letting `t → ∞` with `Λ(∞) < ∞`, though \
  neither paper writes it down. Added here: tips sampled at different times, where with two or \
  more tips the probability of completion is below `1` exactly when the intensity is bounded \
  (`popNorm_lt_one`, `popNorm_eq_one_iff`), and the size is then read as the coalescent \
  conditioned on completion (`coalescentCond`, `Coalescent/PopulationDensity`), not as a \
  defective law"
  with PhyloLean.PopFun]
theorem popNorm_popFun (f : PopFun) (s : ι → ℝ) (t₀ : ℝ) : popNorm f.toSizeFun s t₀ = 1 := by
  rw [← withDensity_univ_popDens, ← treePrior_eq_withDensity_pop, measure_univ]

/-- **The probability of completion is positive.** -/
theorem popNorm_pos (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) : 0 < popNorm f s t₀ := by
  have h1 := popNorm_popFun (PopFun.constant 1 one_pos) s t₀
  have h2 : 0 < popNorm (PopFun.constant 1 one_pos).toSizeFun s t₀ := by rw [h1]; exact one_pos
  rw [popNorm, lintegral_pos_iff_support (measurable_popDens _ _ _)] at h2 ⊢
  rwa [support_popDens f (PopFun.constant 1 one_pos).toSizeFun]

theorem popNorm_ne_zero (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) : popNorm f s t₀ ≠ 0 :=
  (popNorm_pos f s t₀).ne'

theorem popNorm_ne_top (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) : popNorm f s t₀ ≠ ∞ :=
  ((popNorm_le_one f s t₀).trans_lt ENNReal.one_lt_top).ne

/-! ### The coalescent conditioned on completion -/

/-- **The coalescent with the size `f`, conditioned on completion**: the density `popDens f s t₀`
on `refMeasure s`, divided by its total mass `popNorm f s t₀`. -/
noncomputable def coalescentCond (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) : Measure (TimeTree ι) :=
  (popNorm f s t₀)⁻¹ • (refMeasure s).withDensity (popDens f s t₀)

theorem coalescentCond_apply (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) {A : Set (TimeTree ι)}
    (hA : MeasurableSet A) :
    coalescentCond f s t₀ A = (popNorm f s t₀)⁻¹ * ∫⁻ t in A, popDens f s t₀ t ∂refMeasure s := by
  rw [coalescentCond, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA]

instance (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) : IsProbabilityMeasure (coalescentCond f s t₀) :=
  ⟨by rw [coalescentCond, Measure.smul_apply, smul_eq_mul, withDensity_univ_popDens,
    ENNReal.inv_mul_cancel (popNorm_ne_zero f s t₀) (popNorm_ne_top f s t₀)]⟩

/-- The conditioned coalescent is the density `popDens f s t₀ / popNorm f s t₀` on `refMeasure s`. -/
theorem coalescentCond_eq_withDensity (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) :
    coalescentCond f s t₀
      = (refMeasure s).withDensity fun t => (popNorm f s t₀)⁻¹ * popDens f s t₀ t := by
  rw [coalescentCond, ← withDensity_smul _ (measurable_popDens f s t₀)]
  rfl

/-- **For a population function nothing is conditioned**: the conditioned coalescent is the
coalescent with the time change `f.timeChange`. -/
theorem coalescentCond_eq_treePrior (f : PopFun) (s : ι → ℝ) (t₀ : ℝ) :
    coalescentCond f.toSizeFun s t₀ = treePrior f.timeChange s t₀ := by
  rw [coalescentCond, popNorm_popFun, inv_one, one_smul, treePrior_eq_withDensity_pop]

/-- **The conditioned coalescent is a limit of conditional laws**: the probability of `A` is the
limit, as `T → ∞`, of the probability of `A` given that every coalescence is by `T`, under the
coalescent with the size `f` on `[0, T]` (`f.truncate T`, which agrees with `f` on the event). -/
theorem tendsto_coalescentCond (f : SizeFun) (s : ι → ℝ) (t₀ : ℝ) {A : Set (TimeTree ι)}
    (hA : MeasurableSet A) :
    Tendsto (fun T => treePrior (f.truncate T).timeChange s t₀ (A ∩ heightsLe T) /
        treePrior (f.truncate T).timeChange s t₀ (heightsLe T)) atTop
      (𝓝 (coalescentCond f s t₀ A)) := by
  set ν := (refMeasure s).withDensity (popDens f s t₀)
  have e : (fun T => treePrior (f.truncate T).timeChange s t₀ (A ∩ heightsLe T) /
      treePrior (f.truncate T).timeChange s t₀ (heightsLe T))
      = fun T => ν (A ∩ heightsLe T) / ν (univ ∩ heightsLe T) := by
    funext T
    rw [withDensity_heightsLe f s t₀ hA, withDensity_heightsLe f s t₀ MeasurableSet.univ,
      univ_inter]
  rw [e]
  have hZ : ν univ = popNorm f s t₀ := withDensity_univ_popDens f s t₀
  have hA' : ν A ≠ ∞ := ne_top_of_le_ne_top (by rw [hZ]; exact popNorm_ne_top f s t₀)
    (measure_mono (subset_univ A))
  have h := ENNReal.Tendsto.div (tendsto_withDensity_heightsLe f s t₀ (A := A))
    (Or.inr (by rw [hZ]; exact popNorm_ne_zero f s t₀))
    (tendsto_withDensity_heightsLe f s t₀ (A := univ))
    (Or.inl (by rw [hZ]; exact popNorm_ne_top f s t₀))
  rw [hZ] at h
  rwa [coalescentCond, Measure.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]

end PhyloLean
