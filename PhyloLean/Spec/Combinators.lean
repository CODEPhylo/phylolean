import PhyloLean.Cites
import PhyloLean.Spec.Discrete
import PhyloLean.Spec.PhyloCTMCBranchRates
import PhyloLean.Substitution.SiteRateLaw

/-!
# The combinators: `IID`, `Mixture`, `Truncated`, `Offset`, and `RelaxedClock`

PhyloSpec's combinators take a distribution as an argument. Here each is a function of
`PSDistribution`s, with its law:

* `D.iid n`, **`IID(base, num)`**: `n` independent values from `D`, the density the product of
  the densities on the product reference measure; the law is the product law (`iid_law`), so it
  is unchanged when the positions are permuted (`iid_law_perm`).
* `D.mixture k`, **`Mixture(components, weights)`** for `k` components of one family: the weighted
  sum of their densities (`mixture_law`).
* `D.truncated`, **`Truncated(base, lower, upper)`**: the law of `D` on `[lower, upper]`,
  normalised (`truncated_law`); it needs that interval to have positive probability.
  `D.truncatedOn S` cuts to the set `S b` of a measurable family instead (`truncatedOn_law`):
  `S = Ici` and `S = Iic` are the one-sided forms, without `upper` or without `lower`.
* `D.offset`, **`Offset(base, offset)`**: the law of `D` moved by `offset`, for `D` on Lebesgue
  measure (`offset_law`).
* `D.toReal`: a distribution on the positive reals as one on `ℝ`, the density extended by `0`, so
  that it can be the base of `Offset` and `Truncated`.

The bindings tag instances with the bases phylogenetic models use: `IID(LogNormal(…), num)`,
`Mixture(Normal(…), weights)`, `Truncated(Normal(…), lower, upper)` and its one-sided forms
`Truncated(Normal(…), lower)` and `Truncated(Normal(…), upper)`, `Offset(LogNormal(…), offset)`
(an offset log-normal calibration prior), and **`RelaxedClock(base = LogNormal(mean, logSd),
clockRate, tree)`**: independent branch rates, each the base scaled by `clockRate`, which is
`LogNormal(clockRate · mean, logSd)` (`logNormalMean_scale`). Being independent and identically
distributed, its law does not depend on how the branches are put in order
(CODEPhylo/phylospec#211, `iid_law_perm`).

| Theorem | Statement |
|---|---|
| `iid_law`, `iid_law_perm` | `IID` is the product law; permuting the positions does not change it |
| `mixture_law` | `Mixture` is the weighted sum of the component laws |
| `truncated_law` | `Truncated` is the base law on `[lower, upper]`, divided by its probability |
| `truncatedOn_law` | `Truncated` to `S b` (a half-line `[lower, ∞)` or `(-∞, upper]`) is the base law on it, divided by its probability |
| `offset_law` | `Offset` is the image of the base law under `x ↦ x + offset` |
| `logNormalMean_scale` | `c X` for `X` from `LogNormal(mean = m, logSd = σ)` is `LogNormal(c m, σ)` |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

namespace PSDistribution

variable {A T : Type*} [MeasurableSpace A] [MeasurableSpace T]

theorem lintegral_dens (D : PSDistribution A T) (a : A) : ∫⁻ x, D.dens a x ∂D.ref = 1 := by
  have h := (D.isProb a).measure_univ
  rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

theorem measurable_dens_left (D : PSDistribution A T) (a : A) : Measurable (D.dens a) :=
  D.measurable_dens.comp (measurable_const.prodMk measurable_id)

/-! ### `IID` -/

/-- **`IID(base, num)`**: `n` independent values from `D`. -/
noncomputable def iid (D : PSDistribution A T) [SigmaFinite D.ref] (n : ℕ) :
    PSDistribution A (Fin n → T) where
  ref := Measure.pi fun _ => D.ref
  dens a x := ∏ i, D.dens a (x i)
  measurable_dens := Finset.measurable_prod _ fun i _ =>
    D.measurable_dens.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  dens_ne_top a x := ENNReal.prod_ne_top fun i _ => D.dens_ne_top a (x i)
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_pi_prod D.ref n (fun _ => D.dens a) fun _ => D.measurable_dens_left a]
    simp [D.lintegral_dens]⟩

/-- **`IID` is the product law.** -/
theorem iid_law (D : PSDistribution A T) [SigmaFinite D.ref] (n : ℕ) (a : A) :
    (D.iid n).law a = Measure.pi fun _ => D.law a := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [law, withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs)]
  have e : (univ.pi s).indicator (fun x : Fin n → T => ∏ i, D.dens a (x i))
      = fun x => ∏ i, (s i).indicator (D.dens a) (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      simp only [mem_pi, mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  show ∫⁻ x, (univ.pi s).indicator (fun x : Fin n → T => ∏ i, D.dens a (x i)) x
    ∂(Measure.pi fun _ => D.ref) = _
  rw [e, lintegral_pi_prod D.ref n (fun i => (s i).indicator (D.dens a))
    fun i => (D.measurable_dens_left a).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [law, withDensity_apply _ (hs i), lintegral_indicator (hs i)]

/-- **Permuting the positions does not change the law of `IID`.** -/
theorem iid_law_perm (D : PSDistribution A T) [SigmaFinite D.ref] (n : ℕ) (a : A)
    (σ : Equiv.Perm (Fin n)) :
    ((D.iid n).law a).map (fun x => x ∘ σ) = (D.iid n).law a := by
  have hm : Measurable fun x : Fin n → T => x ∘ σ :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  rw [iid_law]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun x : Fin n → T => x ∘ σ) ⁻¹' univ.pi s = univ.pi fun i => s (σ.symm i) := by
    ext x
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, Function.comp_apply]
    exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => by simpa using h (σ i)⟩
  rw [e, Measure.pi_pi]
  exact Fintype.prod_equiv σ.symm _ _ fun i => rfl

/-! ### `Mixture` -/

/-- **`Mixture(components, weights)`** for `k` components of the family `D`: the density
`∑ᵢ wᵢ fᵢ`. -/
noncomputable def mixture (D : PSDistribution A T) (k : ℕ) :
    PSDistribution ((Fin k → A) × Simplex k) T where
  ref := D.ref
  dens p x := ∑ i, ENNReal.ofReal (p.2.1 i) * D.dens (p.1 i) x
  measurable_dens := Finset.measurable_sum _ fun i _ => by
    have h1 : Measurable fun q : ((Fin k → A) × Simplex k) × T => (q.1.1 i, q.2) :=
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
    have h2 : Measurable fun q : ((Fin k → A) × Simplex k) × T => ENNReal.ofReal (q.1.2.1 i) :=
      ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).comp
        (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)))
    exact h2.mul (D.measurable_dens.comp h1)
  dens_ne_top p x := ENNReal.sum_ne_top.2 fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (D.dens_ne_top _ x)
  isProb p := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_finsetSum _ fun i _ => (D.measurable_dens_left _).const_mul _]
    simp only [lintegral_const_mul _ (D.measurable_dens_left _), D.lintegral_dens, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => p.2.2.1 i, p.2.2.2, ENNReal.ofReal_one]⟩

/-- **`Mixture` is the weighted sum of the component laws.** -/
theorem mixture_law (D : PSDistribution A T) (k : ℕ) (p : (Fin k → A) × Simplex k) :
    (D.mixture k).law p = ∑ i, ENNReal.ofReal (p.2.1 i) • D.law (p.1 i) := by
  ext s hs
  rw [law, withDensity_apply _ hs]
  show ∫⁻ x in s, ∑ i, ENNReal.ofReal (p.2.1 i) * D.dens (p.1 i) x ∂D.ref = _
  rw [_root_.sum_apply,
    lintegral_finsetSum _ fun i _ => (D.measurable_dens_left _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_const_mul _ (D.measurable_dens_left _), _root_.smul_apply, law,
    withDensity_apply _ hs, smul_eq_mul]

/-! ### `Truncated` -/

/-- The arguments of `Truncated(base = D, lower, upper)`: those of `D`, and `lower ≤ upper` with
`[lower, upper]` of positive probability under `D`. -/
abbrev TruncArgs (D : PSDistribution A ℝ) : Type _ :=
  {p : A × ℝ × ℝ // p.2.1 ≤ p.2.2 ∧ 0 < D.law p.1 (Icc p.2.1 p.2.2)}

theorem measurable_law_Icc (D : PSDistribution A ℝ) :
    Measurable fun p : A × ℝ × ℝ => D.law p.1 (Icc p.2.1 p.2.2) := by
  have e : (fun p : A × ℝ × ℝ => D.law p.1 (Icc p.2.1 p.2.2))
      = fun p => ∫⁻ x, (Icc p.2.1 p.2.2).indicator (D.dens p.1) x ∂D.ref := by
    funext p
    rw [law, withDensity_apply _ measurableSet_Icc, lintegral_indicator measurableSet_Icc]
  rw [e]
  have hl : Measurable fun q : (A × ℝ × ℝ) × ℝ => q.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hu : Measurable fun q : (A × ℝ × ℝ) × ℝ => q.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hx : Measurable fun q : (A × ℝ × ℝ) × ℝ => q.2 := measurable_snd
  have hS : MeasurableSet {q : (A × ℝ × ℝ) × ℝ | q.2 ∈ Icc q.1.2.1 q.1.2.2} :=
    (measurableSet_le hl hx).inter (measurableSet_le hx hu)
  have h : Measurable fun q : (A × ℝ × ℝ) × ℝ => D.dens q.1.1 q.2 :=
    D.measurable_dens.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have e2 : (fun q : (A × ℝ × ℝ) × ℝ => (Icc q.1.2.1 q.1.2.2).indicator (D.dens q.1.1) q.2)
      = {q : (A × ℝ × ℝ) × ℝ | q.2 ∈ Icc q.1.2.1 q.1.2.2}.indicator fun q => D.dens q.1.1 q.2 := by
    funext q
    by_cases hq : q.2 ∈ Icc q.1.2.1 q.1.2.2
    · rw [indicator_of_mem (show q ∈ {q : (A × ℝ × ℝ) × ℝ | q.2 ∈ Icc q.1.2.1 q.1.2.2} from hq)]
      exact indicator_of_mem hq _
    · rw [indicator_of_notMem (show q ∉ {q : (A × ℝ × ℝ) × ℝ | q.2 ∈ Icc q.1.2.1 q.1.2.2} from hq)]
      exact indicator_of_notMem hq _
  have h3 : Measurable fun q : (A × ℝ × ℝ) × ℝ => (Icc q.1.2.1 q.1.2.2).indicator (D.dens q.1.1) q.2 :=
    e2 ▸ h.indicator hS
  exact h3.lintegral_prod_right' (ν := D.ref)

/-- **`Truncated(base, lower, upper)`**: the density of `D` on `[lower, upper]`, divided by the
probability of `[lower, upper]`. -/
noncomputable def truncated (D : PSDistribution A ℝ) : PSDistribution (TruncArgs D) ℝ where
  ref := D.ref
  dens p x := (D.law p.1.1 (Icc p.1.2.1 p.1.2.2))⁻¹ * (Icc p.1.2.1 p.1.2.2).indicator (D.dens p.1.1) x
  measurable_dens := by
    refine ((D.measurable_law_Icc.comp (measurable_subtype_coe.comp measurable_fst)).inv).mul ?_
    have hS : MeasurableSet {q : TruncArgs D × ℝ | q.2 ∈ Icc q.1.1.2.1 q.1.1.2.2} :=
      (measurableSet_le (measurable_fst.comp (measurable_snd.comp
        (measurable_subtype_coe.comp measurable_fst))) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp (measurable_snd.comp
        (measurable_subtype_coe.comp measurable_fst))))
    have h : Measurable fun q : TruncArgs D × ℝ => D.dens q.1.1.1 q.2 :=
      D.measurable_dens.comp ((measurable_fst.comp (measurable_subtype_coe.comp
        measurable_fst)).prodMk measurable_snd)
    have e : (fun q : TruncArgs D × ℝ => (Icc q.1.1.2.1 q.1.1.2.2).indicator (D.dens q.1.1.1) q.2)
        = {q : TruncArgs D × ℝ | q.2 ∈ Icc q.1.1.2.1 q.1.1.2.2}.indicator
            fun q => D.dens q.1.1.1 q.2 := by
      funext q
      by_cases hq : q.2 ∈ Icc q.1.1.2.1 q.1.1.2.2
      · rw [indicator_of_mem (show q ∈ {q : TruncArgs D × ℝ | q.2 ∈ Icc q.1.1.2.1 q.1.1.2.2}
          from hq)]
        exact indicator_of_mem hq _
      · rw [indicator_of_notMem (show q ∉ {q : TruncArgs D × ℝ | q.2 ∈ Icc q.1.1.2.1 q.1.1.2.2}
          from hq)]
        exact indicator_of_notMem hq _
    exact e ▸ h.indicator hS
  dens_ne_top p x := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 p.2.2.ne') (by
    by_cases hx : x ∈ Icc p.1.2.1 p.1.2.2
    · rw [indicator_of_mem hx]; exact D.dens_ne_top _ x
    · rw [indicator_of_notMem hx]; exact ENNReal.zero_ne_top)
  isProb p := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_const_mul _ ((D.measurable_dens_left _).indicator measurableSet_Icc),
      lintegral_indicator measurableSet_Icc, ← withDensity_apply _ measurableSet_Icc]
    exact ENNReal.inv_mul_cancel p.2.2.ne' (measure_ne_top _ _)⟩

/-- **`Truncated` is the base law on `[lower, upper]`, divided by its probability.** -/
theorem truncated_law (D : PSDistribution A ℝ) (p : TruncArgs D) :
    D.truncated.law p
      = (D.law p.1.1 (Icc p.1.2.1 p.1.2.2))⁻¹ • (D.law p.1.1).restrict (Icc p.1.2.1 p.1.2.2) := by
  ext s hs
  rw [law, withDensity_apply _ hs, _root_.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  show ∫⁻ x in s, (D.law p.1.1 (Icc p.1.2.1 p.1.2.2))⁻¹
    * (Icc p.1.2.1 p.1.2.2).indicator (D.dens p.1.1) x ∂D.ref = _
  rw [lintegral_const_mul _ ((D.measurable_dens_left _).indicator measurableSet_Icc),
    lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc, law,
    withDensity_apply _ (hs.inter measurableSet_Icc), inter_comm]

/-! ### `Truncated` to a measurable family of sets

`truncated` cuts to `[lower, upper]`; `truncatedOn S` cuts to `S b` for bounds `b` in any measurable
space, `S` jointly measurable in the bounds and the value. A half-line is `S = Ici` (`lower` only)
or `S = Iic` (`upper` only), the forms of `Truncated` that leave out one bound. -/

/-- The arguments of `Truncated(base = D, …)` cutting to `S b`: those of `D` and the bounds `b`,
with `S b` of positive probability under `D`. -/
abbrev TruncOnArgs (D : PSDistribution A ℝ) {B : Type*} (S : B → Set ℝ) : Type _ :=
  {p : A × B // 0 < D.law p.1 (S p.2)}

variable {B : Type*} [MeasurableSpace B]

theorem measurable_law_family (D : PSDistribution A ℝ) (S : B → Set ℝ)
    (hS : MeasurableSet {q : B × ℝ | q.2 ∈ S q.1}) :
    Measurable fun p : A × B => D.law p.1 (S p.2) := by
  have hSb : ∀ b, MeasurableSet (S b) := fun b => measurable_prodMk_left hS
  have e : (fun p : A × B => D.law p.1 (S p.2))
      = fun p => ∫⁻ x, (S p.2).indicator (D.dens p.1) x ∂D.ref := by
    funext p
    rw [law, withDensity_apply _ (hSb p.2), lintegral_indicator (hSb p.2)]
  rw [e]
  have hS' : MeasurableSet {q : (A × B) × ℝ | q.2 ∈ S q.1.2} :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hS
  have h : Measurable fun q : (A × B) × ℝ => D.dens q.1.1 q.2 :=
    D.measurable_dens.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (h.indicator hS').lintegral_prod_right' (ν := D.ref)

/-- **`Truncated(base, …)` to the set `S b`**: the density of `D` on `S b`, divided by the
probability of `S b`. -/
noncomputable def truncatedOn (D : PSDistribution A ℝ) (S : B → Set ℝ)
    (hS : MeasurableSet {q : B × ℝ | q.2 ∈ S q.1}) : PSDistribution (TruncOnArgs D S) ℝ where
  ref := D.ref
  dens p x := (D.law p.1.1 (S p.1.2))⁻¹ * (S p.1.2).indicator (D.dens p.1.1) x
  measurable_dens := by
    refine (((D.measurable_law_family S hS).comp
      (measurable_subtype_coe.comp measurable_fst)).inv).mul ?_
    have hS' : MeasurableSet {q : TruncOnArgs D S × ℝ | q.2 ∈ S q.1.1.2} :=
      ((measurable_snd.comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd) hS
    have h : Measurable fun q : TruncOnArgs D S × ℝ => D.dens q.1.1.1 q.2 :=
      D.measurable_dens.comp ((measurable_fst.comp (measurable_subtype_coe.comp
        measurable_fst)).prodMk measurable_snd)
    exact h.indicator hS'
  dens_ne_top p x := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 p.2.ne') (by
    by_cases hx : x ∈ S p.1.2
    · rw [indicator_of_mem hx]; exact D.dens_ne_top _ x
    · rw [indicator_of_notMem hx]; exact ENNReal.zero_ne_top)
  isProb p := ⟨by
    have hm : MeasurableSet (S p.1.2) := measurable_prodMk_left hS
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_const_mul _ ((D.measurable_dens_left _).indicator hm),
      lintegral_indicator hm, ← withDensity_apply _ hm]
    exact ENNReal.inv_mul_cancel p.2.ne' (measure_ne_top _ _)⟩

/-- **`truncatedOn S` is the base law on `S b`, divided by its probability.** -/
theorem truncatedOn_law (D : PSDistribution A ℝ) (S : B → Set ℝ)
    (hS : MeasurableSet {q : B × ℝ | q.2 ∈ S q.1}) (p : TruncOnArgs D S) :
    (D.truncatedOn S hS).law p = (D.law p.1.1 (S p.1.2))⁻¹ • (D.law p.1.1).restrict (S p.1.2) := by
  have hm : MeasurableSet (S p.1.2) := measurable_prodMk_left hS
  ext s hs
  rw [law, withDensity_apply _ hs, _root_.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  show ∫⁻ x in s, (D.law p.1.1 (S p.1.2))⁻¹ * (S p.1.2).indicator (D.dens p.1.1) x ∂D.ref = _
  rw [lintegral_const_mul _ ((D.measurable_dens_left _).indicator hm), lintegral_indicator hm,
    Measure.restrict_restrict hm, law, withDensity_apply _ (hs.inter hm), inter_comm]

/-! ### `Offset` -/

/-- **`Offset(base, offset)`** for `D` on Lebesgue measure: the density `x ↦ f(x - offset)`. -/
noncomputable def offset (D : PSDistribution A ℝ) (hD : D.ref = volume) :
    PSDistribution (A × ℝ) ℝ where
  ref := volume
  dens p x := D.dens p.1 (x - p.2)
  measurable_dens := D.measurable_dens.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_snd.sub (measurable_snd.comp measurable_fst)))
  dens_ne_top p x := D.dens_ne_top _ _
  isProb p := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [sub_eq_add_neg]
    rw [lintegral_add_right_eq_self (D.dens p.1) (-p.2), ← hD, D.lintegral_dens]⟩

/-- **`Offset` is the image of the base law under `x ↦ x + offset`.** -/
theorem offset_law (D : PSDistribution A ℝ) (hD : D.ref = volume) (p : A × ℝ) :
    (D.offset hD).law p = (D.law p.1).map (· + p.2) := by
  ext s hs
  have hm : Measurable fun x : ℝ => x + p.2 := measurable_id.add_const _
  rw [law, withDensity_apply _ hs, Measure.map_apply hm hs, law, withDensity_apply _ (hm hs), hD,
    ← lintegral_indicator hs, ← lintegral_indicator (hm hs)]
  have e : ∀ x, s.indicator (fun x => D.dens p.1 (x - p.2)) x
      = ((fun x => x + p.2) ⁻¹' s).indicator (D.dens p.1) (x - p.2) := fun x => by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem (show x - p.2 ∈ (fun x => x + p.2) ⁻¹' s by
        simpa using hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x - p.2 ∉ (fun x => x + p.2) ⁻¹' s by
        simpa using hx)]
  show ∫⁻ x, s.indicator (fun x => D.dens p.1 (x - p.2)) x = _
  simp_rw [e, sub_eq_add_neg]
  exact lintegral_add_right_eq_self _ (-p.2)

/-! ### A distribution on the positive reals as one on `ℝ` -/

/-- A distribution on the positive reals (on `posRef`) as one on `ℝ`: the density extended by
`0`. -/
noncomputable def toReal (D : PSDistribution A PositiveReal) (hD : D.ref = posRef) :
    PSDistribution A ℝ where
  ref := volume
  dens a x := if h : 0 < x then D.dens a ⟨x, h⟩ else 0
  measurable_dens := by
    have hs : MeasurableSet {q : A × ℝ | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
    have hf : Measurable fun q : {q : A × ℝ | 0 < q.2} => D.dens q.1.1 ⟨q.1.2, q.2⟩ :=
      D.measurable_dens.comp ((measurable_fst.comp measurable_subtype_coe).prodMk
        (measurable_snd.comp measurable_subtype_coe).subtype_mk)
    exact Measurable.dite (s := {q : A × ℝ | 0 < q.2}) hf measurable_const hs
  dens_ne_top a x := by
    split_ifs
    · exact D.dens_ne_top _ _
    · exact ENNReal.zero_ne_top
  isProb a := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← setLIntegral_eq_of_support_subset (s := Ioi 0), ← lintegral_posRef]
    · rw [← D.lintegral_dens a, hD]
      exact lintegral_congr fun x => dite_eq_left x.2
    · intro x hx
      by_contra h
      exact hx (dite_eq_right (fun h' => absurd h' h))⟩

theorem toReal_dens_coe (D : PSDistribution A PositiveReal) (hD : D.ref = posRef) (a : A)
    (x : PositiveReal) : (D.toReal hD).dens a x = D.dens a x :=
  dite_eq_left x.2

end PSDistribution

open PSDistribution

instance : SigmaFinite logNormal.ref := show SigmaFinite posRef from inferInstance

instance : SigmaFinite logNormalMean.ref := show SigmaFinite posRef from inferInstance

/-! ### Bindings -/

/-- **`IID(base = LogNormal(logMean, logSd), num = n)`**. -/
@[phylospec "phylospec.distributions.IID"
  "base=phylospec.distributions.LogNormal(logMean,logSd)" "num"]
noncomputable def iidLogNormal (n : ℕ) : PSDistribution (ℝ × PositiveReal) (Fin n → PositiveReal) :=
  logNormal.iid n

@[phylospec_law iidLogNormal
  r"$n$ (`num`) independent values, each log-normal with log mean $\mu$ and log standard
    deviation $\sigma$; the law is the product of the base laws (`iid_law`), unchanged when the
    positions are permuted (`iid_law_perm`). `IID` is `PSDistribution.iid` for any base;
    this binding is the log-normal one. Random: the vector; given: $\mu$, $\sigma$; data: $n$."
  r"The product of the base's reference measures (Lebesgue measure on the positive reals)."
  r"None: the product of probability laws is one."]
theorem iidLogNormal_law (n : ℕ) (a : ℝ × PositiveReal) :
    (iidLogNormal n).law a = Measure.pi fun _ => logNormal.law a :=
  iid_law _ n a

/-- **The density of `IID(LogNormal(μ, σ), n)`**: the product of the log-normal densities. -/
@[phylospec_display iidLogNormal]
theorem iidLogNormal_density (n : ℕ) (μ : ℝ) (σ : PositiveReal) (x : Fin n → PositiveReal) :
    (iidLogNormal n).dens (μ, σ) x = ∏ i, ENNReal.ofReal (1 / (x i * σ * Real.sqrt (2 * Real.pi))
      * Real.exp (-(Real.log (x i) - μ) ^ 2 / (2 * σ ^ 2))) :=
  show ∏ i, logNormal.dens (μ, σ) (x i) = _ from
    Finset.prod_congr rfl fun i _ => logNormal_density μ σ (x i)

/-- The arguments of `Mixture(components = Normal(mean, sd), weights)` with `k` components. -/
noncomputable def normalMixArgs (k : ℕ) (p : (Fin k → ℝ) × (Fin k → PositiveReal) × Simplex k) :
    (Fin k → ℝ × PositiveReal) × Simplex k :=
  (fun i => (p.1 i, p.2.1 i), p.2.2)

/-- **`Mixture(components = [Normal(mean₁, sd₁), …], weights)`** with `k` normal components. -/
@[phylospec "phylospec.distributions.Mixture"
  "components=phylospec.distributions.Normal(mean,sd),weights" ""]
noncomputable def normalMixture (k : ℕ) :
    PSDistribution ((Fin k → ℝ) × (Fin k → PositiveReal) × Simplex k) ℝ :=
  (normal.mixture k).comap (normalMixArgs k) (by
    unfold normalMixArgs
    exact (measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))

@[phylospec_law normalMixture
  r"A mixture of $k$ normal laws, the $i$-th of mean $\mu_i$ and standard deviation $\sigma_i$,
    with the weights $w$ (a point of the simplex): the weighted sum of the component laws
    (`mixture_law`). `Mixture` is `PSDistribution.mixture` for $k$ components of any one family;
    this binding is the normal one. Random: the value; given: $\mu$, $\sigma$, $w$."
  r"Lebesgue measure on $\mathbb{R}$."
  r"None: the weights sum to $1$."]
theorem normalMixture_law (k : ℕ) (p : (Fin k → ℝ) × (Fin k → PositiveReal) × Simplex k) :
    (normalMixture k).law p = ∑ i, ENNReal.ofReal (p.2.2.1 i) • normal.law (p.1 i, p.2.1 i) :=
  mixture_law _ k _

/-- **The density of a mixture of normals**. -/
@[phylospec_display normalMixture]
theorem normalMixture_density (k : ℕ) (μ : Fin k → ℝ) (σ : Fin k → PositiveReal) (w : Fin k → ℝ)
    (hw : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) (x : ℝ) :
    (normalMixture k).dens (μ, σ, ⟨w, hw⟩) x = ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal
      (1 / (σ i * Real.sqrt (2 * Real.pi)) * Real.exp (-(x - μ i) ^ 2 / (2 * σ i ^ 2))) :=
  show ∑ i, ENNReal.ofReal (w i) * normal.dens (μ i, σ i) x = _ from
    Finset.sum_congr rfl fun i _ => by rw [normal_density]

/-- The truncation interval has positive probability under a normal law. -/
theorem normal_law_Icc_pos (a : ℝ × PositiveReal) {l u : ℝ} (h : l < u) :
    0 < normal.law a (Icc l u) := by
  rw [law, withDensity_apply _ measurableSet_Icc, setLIntegral_pos_iff
    (normal.measurable_dens_left a)]
  have hs : Function.support (normal.dens a) = univ := by
    ext x
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (ENNReal.ofReal_pos.2 (gaussianPDFReal_pos _ _ _ (sqNN_ne_zero a.2.2.ne'))).ne'
  rw [hs, univ_inter]
  change 0 < (volume : Measure ℝ) (Icc l u)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 h)

/-- **The normal distribution function** `Φ_{μ,σ}(x)`, the probability of `(-∞, x]`. -/
noncomputable def normalCDF (μ : ℝ) (σ : PositiveReal) (x : ℝ) : ℝ := (normal.law (μ, σ) (Iic x)).toReal

theorem normal_law_singleton (a : ℝ × PositiveReal) (x : ℝ) : normal.law a {x} = 0 := by
  rw [law, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ (Real.volume_singleton)

/-- **The probability of `[l, u]` is `Φ(u) - Φ(l)`.** -/
theorem normal_law_Icc (μ : ℝ) (σ : PositiveReal) {l u : ℝ} (h : l ≤ u) :
    normal.law (μ, σ) (Icc l u) = ENNReal.ofReal (normalCDF μ σ u - normalCDF μ σ l) := by
  have e : Icc l u = Ioc l u ∪ {l} := by
    rw [union_comm, ← Icc_sdiff_left, union_sdiff_cancel (singleton_subset_iff.2 (left_mem_Icc.2 h))]
  rw [e, measure_union (by simp) (measurableSet_singleton l), normal_law_singleton, add_zero,
    show Ioc l u = Iic u \ Iic l by ext; simp [and_comm], measure_sdiff (Iic_subset_Iic.2 h) measurableSet_Iic.nullMeasurableSet
    (measure_ne_top _ _), normalCDF, normalCDF, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The arguments of `Truncated(Normal(mean, sd), lower, upper)`: `lower < upper`. -/
abbrev TruncNormalArgs : Type := {p : ℝ × PositiveReal × ℝ × ℝ // p.2.2.1 < p.2.2.2}

/-- The arguments of `Truncated(Normal(mean, sd), lower, upper)` as those of `normal.truncated`. -/
def truncNormalOf (p : TruncNormalArgs) : TruncArgs normal :=
  ⟨((p.1.1, p.1.2.1), p.1.2.2), p.2.le, normal_law_Icc_pos (p.1.1, p.1.2.1) p.2⟩

theorem measurable_truncNormalOf : Measurable truncNormalOf := by
  have h : Measurable fun p : TruncNormalArgs => (p.1 : ℝ × PositiveReal × ℝ × ℝ) :=
    measurable_subtype_coe
  exact ((h.fst.prodMk h.snd.fst).prodMk h.snd.snd).subtype_mk

/-- **`Truncated(base = Normal(mean, sd), lower, upper)`**. -/
@[phylospec "phylospec.distributions.Truncated"
  "base=phylospec.distributions.Normal(mean,sd),lower,upper" ""]
noncomputable def truncatedNormal : PSDistribution TruncNormalArgs ℝ :=
  normal.truncated.comap truncNormalOf measurable_truncNormalOf

@[phylospec_law truncatedNormal
  r"The normal law of mean $\mu$ and standard deviation $\sigma$ on $[a, b]$, $a$ = `lower`
    $<$ $b$ = `upper`, divided by the probability of $[a, b]$ (`truncated_law`). `Truncated` is
    `PSDistribution.truncated` for any base on $\mathbb{R}$, for which $[a, b]$ has positive
    probability; this binding is the normal one. Random: the value; given: $\mu$, $\sigma$, $a$,
    $b$. PhyloSpec allows $a = b$, where the interval has probability $0$."
  r"Lebesgue measure on $\mathbb{R}$."
  r"None: divided by the probability of $[a, b]$, which is positive."]
theorem truncatedNormal_law (μ : ℝ) (σ : PositiveReal) (a b : ℝ) (h : a < b) :
    truncatedNormal.law ⟨(μ, σ, a, b), h⟩
      = (normal.law (μ, σ) (Icc a b))⁻¹ • (normal.law (μ, σ)).restrict (Icc a b) :=
  (law_comap _ _ _ _).trans (truncated_law normal (truncNormalOf ⟨(μ, σ, a, b), h⟩))

/-- **The density of `Truncated(Normal(μ, σ), a, b)`** on `[a, b]`: the normal density divided by
`Φ(b) - Φ(a)`. -/
@[phylospec_display truncatedNormal]
theorem truncatedNormal_density (μ : ℝ) (σ : PositiveReal) (a b : ℝ) (h : a < b) (x : ℝ)
    (hx : a ≤ x ∧ x ≤ b) :
    truncatedNormal.dens ⟨(μ, σ, a, b), h⟩ x
      = ENNReal.ofReal (1 / (σ * Real.sqrt (2 * Real.pi)) * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))
          / (normalCDF μ σ b - normalCDF μ σ a)) := by
  show (normal.law (μ, σ) (Icc a b))⁻¹ * (Icc a b).indicator (normal.dens (μ, σ)) x = _
  have hpos := normal_law_Icc_pos (μ, σ) h
  rw [normal_law_Icc μ σ h.le] at hpos ⊢
  rw [indicator_of_mem hx, normal_density, ENNReal.ofReal_div_of_pos (ENNReal.ofReal_pos.1 hpos),
    ENNReal.div_eq_inv_mul]

/-! #### `Truncated(Normal(…))` on one side: without `upper`, or without `lower` -/

/-- A set of positive Lebesgue measure has positive probability under a normal law: the normal
density is positive everywhere. -/
theorem normal_law_pos_of_volume_pos (a : ℝ × PositiveReal) {s : Set ℝ} (hs : MeasurableSet s)
    (h : 0 < (volume : Measure ℝ) s) : 0 < normal.law a s := by
  rw [law, withDensity_apply _ hs, setLIntegral_pos_iff (normal.measurable_dens_left a)]
  have hsupp : Function.support (normal.dens a) = univ := by
    ext x
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (ENNReal.ofReal_pos.2 (gaussianPDFReal_pos _ _ _ (sqNN_ne_zero a.2.2.ne'))).ne'
  rw [hsupp, univ_inter]
  exact h

/-- **`[lower, ∞)` has positive probability under a normal law.** -/
theorem normal_law_Ici_pos (a : ℝ × PositiveReal) (l : ℝ) : 0 < normal.law a (Ici l) :=
  normal_law_pos_of_volume_pos a measurableSet_Ici (by rw [Real.volume_Ici]; exact ENNReal.zero_lt_top)

/-- **`(-∞, upper]` has positive probability under a normal law.** -/
theorem normal_law_Iic_pos (a : ℝ × PositiveReal) (u : ℝ) : 0 < normal.law a (Iic u) :=
  normal_law_pos_of_volume_pos a measurableSet_Iic (by rw [Real.volume_Iic]; exact ENNReal.zero_lt_top)

/-- **`[lower, ∞)` has probability at most `1`**, as every set under the normal probability law. -/
theorem normal_law_Ici_le_one (a : ℝ × PositiveReal) (l : ℝ) : normal.law a (Ici l) ≤ 1 :=
  prob_le_one

/-- **`(-∞, upper]` has probability at most `1`**, as every set under the normal probability law. -/
theorem normal_law_Iic_le_one (a : ℝ × PositiveReal) (u : ℝ) : normal.law a (Iic u) ≤ 1 :=
  prob_le_one

/-- **The probability of `(-∞, u]` is `Φ(u)`.** -/
theorem normal_law_Iic (μ : ℝ) (σ : PositiveReal) (u : ℝ) :
    normal.law (μ, σ) (Iic u) = ENNReal.ofReal (normalCDF μ σ u) :=
  (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- **The probability of `[l, ∞)` is `1 - Φ(l)`.** -/
theorem normal_law_Ici (μ : ℝ) (σ : PositiveReal) (l : ℝ) :
    normal.law (μ, σ) (Ici l) = ENNReal.ofReal (1 - normalCDF μ σ l) := by
  have hIio : normal.law (μ, σ) (Iio l) = normal.law (μ, σ) (Iic l) := by
    rw [← Iio_union_right, measure_union (by simp) (measurableSet_singleton l),
      normal_law_singleton, add_zero]
  rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ, hIio,
    normalCDF, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem measurableSet_mem_Ici : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ici q.1} :=
  measurableSet_le measurable_fst measurable_snd

theorem measurableSet_mem_Iic : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Iic q.1} :=
  measurableSet_le measurable_snd measurable_fst

/-- The arguments of `Truncated(Normal(mean, sd), lower)` as those of `normal.truncatedOn Ici`. -/
def truncNormalLowerOf (p : ℝ × PositiveReal × ℝ) : TruncOnArgs normal (Ici : ℝ → Set ℝ) :=
  ⟨((p.1, p.2.1), p.2.2), normal_law_Ici_pos (p.1, p.2.1) p.2.2⟩

/-- The arguments of `Truncated(Normal(mean, sd), upper)` as those of `normal.truncatedOn Iic`. -/
def truncNormalUpperOf (p : ℝ × PositiveReal × ℝ) : TruncOnArgs normal (Iic : ℝ → Set ℝ) :=
  ⟨((p.1, p.2.1), p.2.2), normal_law_Iic_pos (p.1, p.2.1) p.2.2⟩

theorem measurable_truncNormalLowerOf : Measurable truncNormalLowerOf :=
  ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd).subtype_mk

theorem measurable_truncNormalUpperOf : Measurable truncNormalUpperOf :=
  ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd).subtype_mk

/-- **`Truncated(base = Normal(mean, sd), lower)`**, `upper` left out (PhyloSpec's default `+Inf`):
the normal law on `[lower, ∞)`. -/
@[phylospec "phylospec.distributions.Truncated"
  "base=phylospec.distributions.Normal(mean,sd),lower" ""]
noncomputable def truncatedNormalLower : PSDistribution (ℝ × PositiveReal × ℝ) ℝ :=
  (normal.truncatedOn Ici measurableSet_mem_Ici).comap truncNormalLowerOf
    measurable_truncNormalLowerOf

/-- **`Truncated(base = Normal(mean, sd), upper)`**, `lower` left out (PhyloSpec's default `-Inf`):
the normal law on `(-∞, upper]`. -/
@[phylospec "phylospec.distributions.Truncated"
  "base=phylospec.distributions.Normal(mean,sd),upper" ""]
noncomputable def truncatedNormalUpper : PSDistribution (ℝ × PositiveReal × ℝ) ℝ :=
  (normal.truncatedOn Iic measurableSet_mem_Iic).comap truncNormalUpperOf
    measurable_truncNormalUpperOf

@[phylospec_law truncatedNormalLower
  r"The normal law of mean $\mu$ and standard deviation $\sigma$ on $[a, \infty)$, $a$ = `lower`,
    divided by the probability $Z$ of $[a, \infty)$ (`truncatedOn_law`), $0 < Z \le 1$
    (`normal_law_Ici_pos`, `normal_law_Ici_le_one`). `upper` is left out, PhyloSpec's default
    $+\infty$. Random: the value; given: $\mu$, $\sigma$, $a$."
  r"Lebesgue measure on $\mathbb{R}$."
  r"None: divided by the probability of $[a, \infty)$, which is positive."]
theorem truncatedNormalLower_law (μ : ℝ) (σ : PositiveReal) (a : ℝ) :
    truncatedNormalLower.law (μ, σ, a)
      = (normal.law (μ, σ) (Ici a))⁻¹ • (normal.law (μ, σ)).restrict (Ici a) :=
  (law_comap _ _ _ _).trans (truncatedOn_law normal _ _ (truncNormalLowerOf (μ, σ, a)))

@[phylospec_law truncatedNormalUpper
  r"The normal law of mean $\mu$ and standard deviation $\sigma$ on $(-\infty, b]$, $b$ = `upper`,
    divided by the probability $Z$ of $(-\infty, b]$ (`truncatedOn_law`), $0 < Z \le 1$
    (`normal_law_Iic_pos`, `normal_law_Iic_le_one`). `lower` is left out, PhyloSpec's default
    $-\infty$. Random: the value; given: $\mu$, $\sigma$, $b$."
  r"Lebesgue measure on $\mathbb{R}$."
  r"None: divided by the probability of $(-\infty, b]$, which is positive."]
theorem truncatedNormalUpper_law (μ : ℝ) (σ : PositiveReal) (b : ℝ) :
    truncatedNormalUpper.law (μ, σ, b)
      = (normal.law (μ, σ) (Iic b))⁻¹ • (normal.law (μ, σ)).restrict (Iic b) :=
  (law_comap _ _ _ _).trans (truncatedOn_law normal _ _ (truncNormalUpperOf (μ, σ, b)))

/-- **`Truncated(Normal(μ, σ), lower = a)` on Lebesgue measure**: the Gaussian density on `[a, ∞)`,
divided by `Z = P(X ≥ a)` for `X ~ N(μ, σ²)`. -/
theorem truncatedNormalLower_law_withDensity (μ : ℝ) (σ : PositiveReal) (a : ℝ) :
    truncatedNormalLower.law (μ, σ, a)
      = (gaussianReal μ (sqNN σ) (Ici a))⁻¹
          • volume.withDensity ((Ici a).indicator (gaussianPDF μ (sqNN σ))) := by
  rw [truncatedNormalLower_law, normal_law, withDensity_indicator measurableSet_Ici]
  congr 1
  conv_lhs => rw [gaussianReal_of_var_ne_zero _ (sqNN_ne_zero σ.2.ne')]
  exact restrict_withDensity measurableSet_Ici _

/-- **`Truncated(Normal(μ, σ), upper = b)` on Lebesgue measure**: the Gaussian density on
`(-∞, b]`, divided by `Z = P(X ≤ b)` for `X ~ N(μ, σ²)`. -/
theorem truncatedNormalUpper_law_withDensity (μ : ℝ) (σ : PositiveReal) (b : ℝ) :
    truncatedNormalUpper.law (μ, σ, b)
      = (gaussianReal μ (sqNN σ) (Iic b))⁻¹
          • volume.withDensity ((Iic b).indicator (gaussianPDF μ (sqNN σ))) := by
  rw [truncatedNormalUpper_law, normal_law, withDensity_indicator measurableSet_Iic]
  congr 1
  conv_lhs => rw [gaussianReal_of_var_ne_zero _ (sqNN_ne_zero σ.2.ne')]
  exact restrict_withDensity measurableSet_Iic _

/-- **The density of `Truncated(Normal(μ, σ), lower = a)`** on `[a, ∞)`: the normal density divided
by `1 - Φ(a)`. -/
@[phylospec_display truncatedNormalLower]
theorem truncatedNormalLower_density (μ : ℝ) (σ : PositiveReal) (a x : ℝ) (hx : a ≤ x) :
    truncatedNormalLower.dens (μ, σ, a) x
      = ENNReal.ofReal (1 / (σ * Real.sqrt (2 * Real.pi)) * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))
          / (1 - normalCDF μ σ a)) := by
  show (normal.law (μ, σ) (Ici a))⁻¹ * (Ici a).indicator (normal.dens (μ, σ)) x = _
  have hpos := normal_law_Ici_pos (μ, σ) a
  rw [normal_law_Ici μ σ a] at hpos ⊢
  rw [indicator_of_mem (show x ∈ Ici a from hx), normal_density,
    ENNReal.ofReal_div_of_pos (ENNReal.ofReal_pos.1 hpos), ENNReal.div_eq_inv_mul]

/-- **The density of `Truncated(Normal(μ, σ), upper = b)`** on `(-∞, b]`: the normal density
divided by `Φ(b)`. -/
@[phylospec_display truncatedNormalUpper]
theorem truncatedNormalUpper_density (μ : ℝ) (σ : PositiveReal) (b x : ℝ) (hx : x ≤ b) :
    truncatedNormalUpper.dens (μ, σ, b) x
      = ENNReal.ofReal (1 / (σ * Real.sqrt (2 * Real.pi)) * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))
          / normalCDF μ σ b) := by
  show (normal.law (μ, σ) (Iic b))⁻¹ * (Iic b).indicator (normal.dens (μ, σ)) x = _
  have hpos := normal_law_Iic_pos (μ, σ) b
  rw [normal_law_Iic μ σ b] at hpos ⊢
  rw [indicator_of_mem (show x ∈ Iic b from hx), normal_density,
    ENNReal.ofReal_div_of_pos (ENNReal.ofReal_pos.1 hpos), ENNReal.div_eq_inv_mul]

/-- `ℝ`-valued `LogNormal(logMean, logSd)`, the density `0` off the positive reals. -/
noncomputable def logNormalReal : PSDistribution (ℝ × PositiveReal) ℝ := logNormal.toReal rfl

/-- **`Offset(base = LogNormal(logMean, logSd), offset)`**: an offset log-normal prior, as used for
fossil calibrations. -/
@[phylospec "phylospec.distributions.Offset"
  "base=phylospec.distributions.LogNormal(logMean,logSd),offset" ""]
noncomputable def offsetLogNormal : PSDistribution (ℝ × PositiveReal × ℝ) ℝ :=
  (logNormalReal.offset rfl).comap (fun p => ((p.1, p.2.1), p.2.2))
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

@[phylospec_law offsetLogNormal
  r"$c + X$ for $X$ log-normal with log mean $\mu$ and log standard deviation $\sigma$, $c$ =
    `offset`: the image of the log-normal law under $x \mapsto x + c$ (`offset_law`). `Offset` is
    `PSDistribution.offset` for any base on Lebesgue measure; this binding is the log-normal one.
    Random: the value; given: $\mu$, $\sigma$, $c$."
  r"Lebesgue measure on $\mathbb{R}$."
  r"None: Lebesgue measure is invariant under translation."]
theorem offsetLogNormal_law (μ : ℝ) (σ : PositiveReal) (c : ℝ) :
    offsetLogNormal.law (μ, σ, c) = (logNormalReal.law (μ, σ)).map (· + c) :=
  (law_comap _ _ _ _).trans (offset_law _ _ ((μ, σ), c))

/-- **The density of `Offset(LogNormal(μ, σ), c)`**, above the offset. -/
@[phylospec_display offsetLogNormal]
theorem offsetLogNormal_density (μ : ℝ) (σ : PositiveReal) (c x : ℝ) (h : c < x) :
    offsetLogNormal.dens (μ, σ, c) x = ENNReal.ofReal (1 / ((x - c) * σ * Real.sqrt (2 * Real.pi))
      * Real.exp (-(Real.log (x - c) - μ) ^ 2 / (2 * σ ^ 2))) := by
  show logNormalReal.dens (μ, σ) (x - c) = _
  exact (toReal_dens_coe logNormal rfl (μ, σ) ⟨x - c, sub_pos.2 h⟩).trans
    (logNormal_density μ σ ⟨x - c, sub_pos.2 h⟩)

/-! ### `RelaxedClock` -/

/-- **Scaling a log-normal value by `c` multiplies its mean by `c`**: the density of
`LogNormal(mean = c m, logSd = σ)` at `x` is that of `LogNormal(mean = m, logSd = σ)` at `x / c`,
divided by `c`. -/
theorem logNormalMean_scale (c m σ x : PositiveReal) :
    logNormalMean.dens (⟨c * m, mul_pos c.2 m.2⟩, σ) x
      = logNormalMean.dens (m, σ) ⟨x / c, div_pos x.2 c.2⟩ / ENNReal.ofReal c := by
  rw [logNormalMean_density, logNormalMean_density, ← ENNReal.ofReal_div_of_pos c.2]
  congr 1
  simp only
  rw [Real.log_mul c.2.ne' m.2.ne', Real.log_div x.2.ne' c.2.ne']
  have hc := c.2.ne'
  have hx := x.2.ne'
  field_simp
  ring_nf

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(mean, logSd, clockRate, tree) ↦ (clockRate · mean, logSd)`, the arguments of each rate's
`LogNormal`. -/
def relaxedArgs (p : PositiveReal × PositiveReal × PositiveReal × FullTree ι) :
    PositiveReal × PositiveReal :=
  (⟨p.2.2.1 * p.1, mul_pos p.2.2.1.2 p.1.2⟩, p.2.1)

theorem measurable_relaxedArgs : Measurable (relaxedArgs (ι := ι)) := by
  have hc : Measurable fun p : PositiveReal × PositiveReal × PositiveReal × FullTree ι =>
      (p.2.2.1 : ℝ) := measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp
        measurable_snd))
  have hm : Measurable fun p : PositiveReal × PositiveReal × PositiveReal × FullTree ι =>
      (p.1 : ℝ) := measurable_subtype_coe.comp measurable_fst
  have hs : Measurable fun p : PositiveReal × PositiveReal × PositiveReal × FullTree ι => p.2.1 :=
    measurable_fst.comp measurable_snd
  exact (hc.mul hm).subtype_mk.prodMk hs

/-- **PhyloSpec's `RelaxedClock(base = LogNormal(mean, logSd), clockRate, tree)`**: independent
branch rates, one for each of the `2n - 2` branches, each `clockRate` times a value from the base,
so each from `LogNormal(clockRate · mean, logSd)` (`logNormalMean_scale`). -/
@[phylospec "phylospec.distributions.clock.RelaxedClock"
  "base=phylospec.distributions.LogNormal(mean,logSd),clockRate,tree" "",
  cites thorne1998 drummond2006
  "branch rates multiply the durations of the branches; the uncorrelated relaxed clock, rates \
  independent and identically distributed across branches"
  "Thorne et al. for rates times durations (their rates are autocorrelated); Drummond et al. for \
  independent rates, lognormal here; a branch is named by its clade, so the law does not depend \
  on an order of the branches"
  with PhyloLean.TimeTree.rateLik,
  cites thorne1998 drummond2006]
noncomputable def relaxedClock :
    PSDistribution (PositiveReal × PositiveReal × PositiveReal × FullTree ι)
      (Fin (numBranches ι) → PositiveReal) :=
  (logNormalMean.iid (numBranches ι)).comap relaxedArgs measurable_relaxedArgs

@[phylospec_law relaxedClock
  r"Independent rates for the $2n - 2$ branches of the tree, each $c X$ with $c$ = `clockRate`
    and $X$ log-normal of mean $m$ (`mean`, $1$ for a mean rate of $c$) and log standard
    deviation $\sigma$, so each log-normal of mean $c m$ (`logNormalMean_scale`). The branch rates
    are the vector `branchRates` of `PhyloCTMC` (`phyloCTMCBranch`); being independent and
    identically distributed, their law does not depend on the order of the branches
    (`iid_law_perm`; CODEPhylo/phylospec#211). The tree gives the number of branches. Random: the
    rates; given: $m$, $\sigma$, $c$ and the tree."
  r"The product of Lebesgue measures on the positive reals."
  r"None: the product of probability laws is one."]
theorem relaxedClock_law (p : PositiveReal × PositiveReal × PositiveReal × FullTree ι) :
    (relaxedClock (ι := ι)).law p
      = Measure.pi fun _ => logNormalMean.law (relaxedArgs p) :=
  (law_comap _ _ _ _).trans (iid_law logNormalMean _ (relaxedArgs p))

/-- **The law of the relaxed clock does not depend on the order of the branches.** -/
theorem relaxedClock_law_perm (p : PositiveReal × PositiveReal × PositiveReal × FullTree ι)
    (σ : Equiv.Perm (Fin (numBranches ι))) :
    ((relaxedClock (ι := ι)).law p).map (fun x => x ∘ σ) = (relaxedClock (ι := ι)).law p := by
  rw [relaxedClock, law_comap]
  exact iid_law_perm logNormalMean _ (relaxedArgs p) σ

/-- **The density of `RelaxedClock(LogNormal(m, σ), c, tree)`**: the product over the branches. -/
@[phylospec_display relaxedClock]
theorem relaxedClock_density (m σ c : PositiveReal) (t : FullTree ι)
    (r : Fin (numBranches ι) → PositiveReal) :
    (relaxedClock (ι := ι)).dens (m, σ, c, t) r = ∏ i, ENNReal.ofReal
      (1 / (r i * σ * Real.sqrt (2 * Real.pi))
        * Real.exp (-(Real.log (r i) - (Real.log (c * m) - σ ^ 2 / 2)) ^ 2 / (2 * σ ^ 2))) :=
  show ∏ i, logNormalMean.dens (relaxedArgs (m, σ, c, t)) (r i) = _ from
    Finset.prod_congr rfl fun i _ => logNormalMean_density _ σ (r i)

end PhyloLean.Spec
