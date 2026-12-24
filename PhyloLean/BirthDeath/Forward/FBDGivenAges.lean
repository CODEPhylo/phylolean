import PhyloLean.Cites
import PhyloLean.BirthDeath.Forward.FossilCountFixed

/-!
# The fossilized birth-death law conditioned on the taxa and the ages

The law PhyloSpec's `FossilizedBirthDeath` is bound to (`Spec/Bindings`: `fbdGivenAges` with the root
age, `fbdGivenAgesTaxa` with the origin integrated out). It is the law conditioned on the taxa
(`FBDGivenTaxa`, `FBDGivenTaxaRoot`, #40) with the fossil ages observed as well: the `n` labelled samples `ι`, the extant labels `E` (`m = card E`),
and the ages `d` of the `k = n - m` fossils are fixed; random are the topology, the branching
times, and which fossils are sampled ancestors. It is the conditional law (the disintegration) of
the law conditioned on the taxa given the ages, in each of the three forms.

**Given the origin `T`.** The density of the law conditioned on the taxa (`lintegral_fbdOriginTaxaLaw`)
is, at the ages `d`, `saMeasure T d` on the ages of the pattern of `E` (`agesPattern E`: age `0`
exactly for the labels in `E`). So the law conditioned on the taxa and the ages is `saPrior T d`,
the normalisation of `saMeasure T d` (`fbdOriginAgesLaw`), with normaliser
`Z_T(d) = saMeasure T d univ` (`fbdOriginAgesNorm`), and **the law conditioned on the taxa is the
law of the ages, with density `2^{n-1}/n! · Z_T(d)` against `δ₀ + Leb` on each age, times the law
conditioned on the taxa and the ages** (`lintegral_fbdOriginTaxaLaw_ages`); the mass of the law
conditioned on the taxa is the integral of the normaliser (`fbdOriginTaxaPiece_univ_eq_lintegral`).

**Given the root age `R`.** Likewise with `saRootMeasure d R` and `saRootPrior d R`
(`fbdRootAgesNorm`, `fbdRootAgesLaw`), the root a bifurcation with a sample on each side, the
density carrying the constant `2^{n-1}/n! · g(R)²` (`lintegral_fbdRootTaxaLaw_ages`,
`fbdRootTaxaPiece_univ_eq_lintegral`).

**The origin integrated out.** `fbdTaxaMass` integrates the origin against Lebesgue measure on
`(0, ∞)`; at fixed ages the measure on the trees is `∫_{T > 0} 1{d ≤ T} saMeasure T d dT`, which is
`saRef d` with the density `∫_{T > 0} 1{d ≤ T} saDens T d dT` (`fbdAgesMeasure`,
`lintegral_fbdAgesMeasure`), normaliser `Z_∞(d)` (`fbdAgesNorm`), law `fbdAgesLaw`
(`lintegral_fbdGivenTaxaLaw_ages`, `fbdGivenTaxaPiece_univ_eq_lintegral`).

**Positivity.** For ages in `[0, X)` (`X = T`, `R`, or any for the origin integrated), `λ, ψ, ρ > 0`,
every normaliser is positive when `ρ < 1` or `μ + r ψ > 0` (the corner condition of
`fbdRootTaxaNorm_one_pos`): then every fossil tip has a positive factor (`saTip_pos_of_corner`),
and the trees with no sampled ancestor have positive mass. In the corner `r = 0, μ = 0, ρ = 1` a
fossil tip has factor `0`, and only sampled-ancestor configurations remain; the normalisers are then
positive with enough samples at the present, and exactly then (`FBDAgesCorner`).

| Object | Meaning |
|---|---|
| `agesPattern E` | the ages with `d i = 0` exactly for `i ∈ E` |
| `fbdOriginAgesNorm … T d`, `fbdOriginAgesLaw … T d` | `Z_T(d) = saMeasure T d univ`; **the law given the origin, the taxa and the ages**, `saPrior T d` |
| `fbdRootAgesNorm … R d`, `fbdRootAgesLaw … R d` | `Z_R(d) = saRootMeasure d R univ`; **the law given the root age, the taxa and the ages**, `saRootPrior d R` |
| `fbdAgesDens … d`, `fbdAgesMeasure … d` | `∫_{T > 0} 1{d ≤ T} saDens T d dT`, and `saRef d` with this density |
| `fbdAgesNorm … d`, `fbdAgesLaw … d` | `Z_∞(d)`; **the law given the taxa and the ages, the origin integrated out** |

| Theorem | Statement |
|---|---|
| `fbdOriginAgesNorm_ne_top`, `fbdRootAgesNorm_ne_top`, `fbdAgesNorm_ne_top` | the normalisers are finite |
| `isProbabilityMeasure_fbdOriginAgesLaw`, `…Root…`, `isProbabilityMeasure_fbdAgesLaw` | **the laws are probability measures** when the normaliser is positive |
| `saTip_pos_of_corner` | every tip factor is positive, for `ρ < 1` or `μ + r ψ > 0` |
| `fbdOriginAgesNorm_pos`, `fbdRootAgesNorm_pos`, `fbdAgesNorm_pos` | **the normalisers are positive** for ages in `[0, X)` |
| `fbdOriginTaxaPiece_univ_eq_lintegral`, `fbdRootTaxaPiece_univ_eq_lintegral`, `fbdGivenTaxaPiece_univ_eq_lintegral` | **the mass of the law conditioned on the taxa is the integral of the normaliser** |
| `lintegral_fbdOriginTaxaLaw_ages`, `lintegral_fbdRootTaxaLaw_ages`, `lintegral_fbdGivenTaxaLaw_ages` | **the factorisation: the law conditioned on the taxa = the law of the ages × the law conditioned on the taxa and the ages** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-! ### The ages of the taxa -/

section Pattern

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ages of the pattern of `taxaSet E`: age `0` exactly for the labels in `E`. -/
def agesPattern (E : Finset ι) : Set (ι → ℝ) := {d | ∀ i, d i = 0 ↔ i ∈ E}

theorem measurableSet_agesPattern (E : Finset ι) : MeasurableSet (agesPattern E) := by
  have h2 : agesPattern E = ⋂ i, {d : ι → ℝ | d i = 0 ↔ i ∈ E} := by
    ext d; simp [agesPattern]
  rw [h2]
  refine MeasurableSet.iInter fun i => ?_
  have hz : MeasurableSet {d : ι → ℝ | d i = 0} :=
    (measurableSet_singleton 0).preimage (measurable_pi_apply i)
  by_cases hi : i ∈ E
  · have h1 : {d : ι → ℝ | d i = 0 ↔ i ∈ E} = {d | d i = 0} := by ext d; simp [hi]
    rw [h1]; exact hz
  · have h1 : {d : ι → ℝ | d i = 0 ↔ i ∈ E} = {d | d i = 0}ᶜ := by ext d; simp [hi]
    rw [h1]; exact hz.compl

/-- The indicator of `taxaSet E` at `(d, t)` is that of `agesPattern E` at `d`. -/
theorem taxaSet_indicator_apply (E : Finset ι) (F : (ι → ℝ) × SATree ι → ℝ≥0∞) (d : ι → ℝ)
    (t : SATree ι) :
    (taxaSet E).indicator F (d, t) = (agesPattern E).indicator (fun d => F (d, t)) d := by
  by_cases h : d ∈ agesPattern E
  · rw [indicator_of_mem (show (d, t) ∈ taxaSet E from h), indicator_of_mem h]
  · rw [indicator_of_notMem (show (d, t) ∉ taxaSet E from h), indicator_of_notMem h]

/-- Integrating the indicator of `taxaSet E` over the trees at the ages `d`. -/
theorem lintegral_taxaSet_indicator (E : Finset ι) (F : (ι → ℝ) × SATree ι → ℝ≥0∞) (d : ι → ℝ)
    (ν : Measure (SATree ι)) :
    ∫⁻ t, (taxaSet E).indicator F (d, t) ∂ν
      = (agesPattern E).indicator (fun d => ∫⁻ t, F (d, t) ∂ν) d := by
  simp_rw [taxaSet_indicator_apply]
  by_cases h : d ∈ agesPattern E
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_notMem h, lintegral_zero]

end Pattern

/-! ### Positive tip factors -/

/-- **Every tip factor is positive** for `λ, ψ, ρ > 0` when `ρ < 1` or `μ + r ψ > 0`: a fossil
tip is removed (`r > 0`) or has no further sample with positive probability (`p₀ > 0`). -/
theorem saTip_pos_of_corner (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {y : ℝ} (hy : 0 ≤ y) :
    0 < saTip lam mu psi rho r y := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hrho.le
  refine saTip_pos hc1 hc2 hy (fun _ => hrho) fun hy' => ⟨hpsi, ?_⟩
  have hnn : 0 ≤ bdsP0 lam mu psi rho y := by
    rw [← bdsrExt_eq_bdsP0 hp hl hpsi hy]; exact ENNReal.toReal_nonneg
  have h1r : 0 ≤ 1 - r := by linarith [hp.r_le_one]
  rcases lt_or_eq_of_le hp.r_nonneg with hr | hr
  · nlinarith
  · subst hr
    have hc' : rho < 1 ∨ 0 < mu := by simpa using hc
    have hpos := bdsrLaw_countExt_zero_zero_pos hp hc' hy'
    rw [Planar.countExt_zero_zero, bdsrLaw_noSample_eq hp hl hpsi hy] at hpos
    have := ENNReal.ofReal_pos.1 hpos
    simpa using this

/-! ### Given the origin -/

section Origin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable (lam mu psi rho r) in
/-- `Z_T(d)`: the normaliser of the law given the origin `T`, the taxa and the ages `d`. -/
noncomputable def fbdOriginAgesNorm (T : ℝ) (d : ι → ℝ) : ℝ≥0∞ :=
  saMeasure lam mu psi rho r T d univ

variable (lam mu psi rho r) in
/-- **The law given the origin `T`, the taxa and the ages `d`**: `saPrior T d`, the normalisation
of `saMeasure T d`. -/
noncomputable def fbdOriginAgesLaw (T : ℝ) (d : ι → ℝ) : Measure (SATree ι) :=
  saPrior lam mu psi rho r T d

theorem fbdOriginAgesNorm_ne_top (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) (T : ℝ)
    (d : ι → ℝ) : fbdOriginAgesNorm lam mu psi rho r T d ≠ ∞ :=
  (saMeasure_lt_top hl (bdsC1_pos hl hpsi) (bdsC2_gt hl hpsi hrho) d).ne

/-- **The law given the origin, the taxa and the ages is a probability measure** when its
normaliser is positive. -/
theorem isProbabilityMeasure_fbdOriginAgesLaw (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho)
    {T : ℝ} {d : ι → ℝ} (hpos : 0 < fbdOriginAgesNorm lam mu psi rho r T d) :
    IsProbabilityMeasure (fbdOriginAgesLaw lam mu psi rho r T d) :=
  ⟨by rw [fbdOriginAgesLaw, saPrior, smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hpos.ne' (fbdOriginAgesNorm_ne_top hl hpsi hrho T d)⟩

/-- **The normaliser given the origin is positive** for ages in `[0, T)`, `λ, ψ, ρ > 0`, when
`ρ < 1` or `μ + r ψ > 0`. -/
theorem fbdOriginAgesNorm_pos (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i, d i < T) : 0 < fbdOriginAgesNorm lam mu psi rho r T d :=
  pos_iff_ne_zero.2 (saMeasure_univ_ne_zero hl (bdsC1_pos hl hpsi) (bdsC2_gt hl hpsi hrho.le)
    hpsi hd0 hdT fun i => saTip_pos_of_corner hp hl hpsi hrho hc (hd0 i))

variable (hp : BdsrParams lam mu psi rho r)

/-- **The mass of the law given the origin and the taxa is the integral of the normaliser**:
`2^{n-1}/n! · ∫_{[0, T]^n ∩ pattern E} Z_T(d)` against `δ₀ + Leb` on each age. -/
theorem fbdOriginTaxaPiece_univ_eq_lintegral (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ} (hT : 0 ≤ T)
    (E : Finset ι) :
    fbdOriginTaxaPiece hp T E univ
      = orientConst ι * ∫⁻ d in univ.pi fun _ => Icc 0 T,
          (agesPattern E).indicator (fbdOriginAgesNorm lam mu psi rho r T) d
            ∂Measure.pi fun _ : ι => bdsTipRef := by
  have hS := measurableSet_taxaSet E
  rw [fbdOriginTaxaPiece, Measure.restrict_apply_univ, ← lintegral_indicator_one hS,
    lintegral_bdsrLabelled hp hl hpsi hT (measurable_one.indicator hS)]
  congr 1
  refine lintegral_congr fun d => ?_
  rw [lintegral_taxaSet_indicator]
  by_cases h : d ∈ agesPattern E <;> simp [h, fbdOriginAgesNorm]

/-- **The factorisation given the origin**: the law conditioned on the taxa is the law of the ages,
with density `2^{n-1}/n! · Z_T(d)` over the mass, times the law conditioned on the taxa and the
ages. -/
theorem lintegral_fbdOriginTaxaLaw_ages (hl : 0 < lam) (hpsi : 0 < psi) {T : ℝ} (hT : 0 ≤ T)
    (E : Finset ι) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdOriginTaxaLaw hp T E
      = (fbdOriginTaxaPiece hp T E univ)⁻¹ * (orientConst ι * ∫⁻ d in univ.pi fun _ => Icc 0 T,
          (agesPattern E).indicator (fun d => fbdOriginAgesNorm lam mu psi rho r T d *
            ∫⁻ t, F (d, t) ∂fbdOriginAgesLaw lam mu psi rho r T d) d
            ∂Measure.pi fun _ : ι => bdsTipRef) := by
  rw [lintegral_fbdOriginTaxaLaw hp hl hpsi hT E hF]
  refine congrArg (fun x => _ * (orientConst ι * x)) (lintegral_congr fun d => ?_)
  rw [lintegral_taxaSet_indicator]
  by_cases h : d ∈ agesPattern E
  · simp only [indicator_of_mem h]
    exact lintegral_saMeasure_eq_mul hl (bdsC1_pos hl hpsi) (bdsC2_gt hl hpsi hp.rho_nonneg) T d _
  · simp only [indicator_of_notMem h]

end Origin

/-! ### Given the root age -/

section Root

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable (lam mu psi rho r) in
/-- `Z_R(d)`: the normaliser of the law given the root age `R`, the taxa and the ages `d`. -/
noncomputable def fbdRootAgesNorm (R : ℝ) (d : ι → ℝ) : ℝ≥0∞ :=
  saRootMeasure lam mu psi rho r d R univ

variable (lam mu psi rho r) in
/-- **The law given the root age `R`, the taxa and the ages `d`**: `saRootPrior d R`. -/
noncomputable def fbdRootAgesLaw (R : ℝ) (d : ι → ℝ) : Measure (SATree ι) :=
  saRootPrior lam mu psi rho r d R

theorem fbdRootAgesNorm_ne_top (hn : 2 ≤ Fintype.card ι) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 ≤ rho) (R : ℝ) (d : ι → ℝ) : fbdRootAgesNorm lam mu psi rho r R d ≠ ∞ :=
  (saRootMeasure_lt_top hn hl (bdsC1_pos hl hpsi) (bdsC2_gt hl hpsi hrho) d R).ne

/-- **The law given the root age, the taxa and the ages is a probability measure** when its
normaliser is positive. -/
theorem isProbabilityMeasure_fbdRootAgesLaw (hn : 2 ≤ Fintype.card ι) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 ≤ rho) {R : ℝ} {d : ι → ℝ}
    (hpos : 0 < fbdRootAgesNorm lam mu psi rho r R d) :
    IsProbabilityMeasure (fbdRootAgesLaw lam mu psi rho r R d) :=
  ⟨by rw [fbdRootAgesLaw, saRootPrior, smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hpos.ne' (fbdRootAgesNorm_ne_top hn hl hpsi hrho R d)⟩

/-- **The normaliser given the root age is positive** for ages in `[0, R)`, `λ, ψ, ρ > 0`, when
`ρ < 1` or `μ + r ψ > 0`. -/
theorem fbdRootAgesNorm_pos (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < R) : 0 < fbdRootAgesNorm lam mu psi rho r R d :=
  pos_iff_ne_zero.2 (saRootMeasure_univ_ne_zero hl (bdsC1_pos hl hpsi) (bdsC2_gt hl hpsi hrho.le)
    hpsi hd0 hdR fun i => saTip_pos_of_corner hp hl hpsi hrho hc (hd0 i))

/-- **The mass of the law given the root age and the taxa is the integral of the normaliser**:
`2^{n-1}/n! · g(R)² · ∫_{[0, R]^n ∩ pattern E} Z_R(d)`. -/
theorem fbdRootTaxaPiece_univ_eq_lintegral (hn : 2 ≤ Fintype.card ι) (R : ℝ) (E : Finset ι) :
    fbdRootTaxaPiece lam mu psi rho r R E univ
      = orientConst ι * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R,
            (agesPattern E).indicator (fbdRootAgesNorm lam mu psi rho r R) d
            ∂Measure.pi fun _ : ι => bdsTipRef := by
  have hS := measurableSet_taxaSet E
  rw [fbdRootTaxaPiece, Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
    ← lintegral_indicator_one hS, lintegral_saRootJoint hn R (measurable_one.indicator hS)]
  congr 1
  refine lintegral_congr fun d => ?_
  rw [lintegral_taxaSet_indicator]
  by_cases h : d ∈ agesPattern E <;> simp [h, fbdRootAgesNorm]

/-- **The factorisation given the root age**: the law conditioned on the taxa is the law of the
ages, with density `2^{n-1}/n! · g(R)² · Z_R(d)` over the mass, times the law conditioned on the
taxa and the ages. -/
theorem lintegral_fbdRootTaxaLaw_ages (hn : 2 ≤ Fintype.card ι) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 ≤ rho) (R : ℝ) (E : Finset ι) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdRootTaxaLaw lam mu psi rho r R E
      = (fbdRootTaxaPiece lam mu psi rho r R E univ)⁻¹ *
        (orientConst ι * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R,
            (agesPattern E).indicator (fun d => fbdRootAgesNorm lam mu psi rho r R d *
              ∫⁻ t, F (d, t) ∂fbdRootAgesLaw lam mu psi rho r R d) d
            ∂Measure.pi fun _ : ι => bdsTipRef) := by
  rw [lintegral_fbdRootTaxaLaw lam mu psi rho r hn R E hF]
  refine congrArg (fun x => _ * (_ * x)) (lintegral_congr fun d => ?_)
  rw [lintegral_taxaSet_indicator]
  by_cases h : d ∈ agesPattern E
  · simp only [indicator_of_mem h]
    exact lintegral_saRootMeasure_eq_mul hn hl (bdsC1_pos hl hpsi) (bdsC2_gt hl hpsi hrho) d R _
  · simp only [indicator_of_notMem h]

end Root

/-! ### The origin integrated out -/

section Integrated

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

open Classical in
instance sFinite_saFiberRef (d : ι → ℝ) (A : Finset ι) : SFinite (saFiberRef d A) := by
  unfold saFiberRef
  have : ∀ τ : RankedTrees ι, SFinite (if FitsAncestors τ.1 A then
      ((saHeightMeasure d A τ.1).restrict (validHeights (saTimes d A) τ.1)).map
        (treeOfHeights (saTimes d A) τ.1) else 0) := fun τ => by split <;> infer_instance
  infer_instance

instance sFinite_saRef (d : ι → ℝ) : SFinite (saRef d) := by
  unfold saRef; infer_instance

/-- The origins above the ages `d`: the `T` with `d ∈ [0, T]^ι`. -/
def originsAbove (d : ι → ℝ) : Set ℝ := {T | d ∈ univ.pi fun _ => Icc (0 : ℝ) T}

theorem measurableSet_originsAbove (d : ι → ℝ) : MeasurableSet (originsAbove d) := by
  have e : originsAbove d = ⋂ i, {T : ℝ | 0 ≤ d i ∧ d i ≤ T} := by
    ext T; simp [originsAbove, Pi.le_def, forall_and]
  rw [e]
  refine MeasurableSet.iInter fun i => ?_
  by_cases h : 0 ≤ d i
  · have : {T : ℝ | 0 ≤ d i ∧ d i ≤ T} = Ici (d i) := by ext T; simp [h]
    rw [this]; exact measurableSet_Ici
  · have : {T : ℝ | 0 ≤ d i ∧ d i ≤ T} = ∅ := by ext T; simp [h]
    rw [this]; exact MeasurableSet.empty

theorem box_indicator_eq (d : ι → ℝ) (f : ℝ → (ι → ℝ) → ℝ≥0∞) (T : ℝ) :
    (univ.pi fun _ => Icc (0 : ℝ) T).indicator (f T) d
      = (originsAbove d).indicator (fun T => f T d) T := by
  by_cases h : T ∈ originsAbove d
  · rw [indicator_of_mem h, indicator_of_mem (show d ∈ univ.pi fun _ => Icc (0 : ℝ) T from h)]
  · rw [indicator_of_notMem h,
      indicator_of_notMem (show d ∉ univ.pi fun _ => Icc (0 : ℝ) T from h)]

/-- `saHeights` is jointly measurable in the origin and the heights. -/
theorem measurable_saHeights_joint (A : Finset ι) (τ : RankedTree ι) :
    Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) =>
      saHeights lam mu psi rho q.1 A τ q.2 := by
  set W := {q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) |
    q.2 ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < q.1} ∩ posIncr _}
  have hW : MeasurableSet W := by
    have : W = (⋂ j, {q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) | q.2 j < q.1}) ∩
        Prod.snd ⁻¹' posIncr _ := by
      ext q; simp [W]
    rw [this]
    exact (MeasurableSet.iInter fun j => measurableSet_lt
      ((measurable_pi_apply j).comp measurable_snd) measurable_fst).inter
      (measurable_snd (measurableSet_posIncr _))
  have e : (fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) => saHeights lam mu psi rho q.1 A τ q.2)
      = W.indicator fun q => ENNReal.ofReal (bdsG lam mu psi rho q.1) *
          saHeightProd lam mu psi rho A τ q.2 := by
    funext q; rfl
  rw [e]
  exact ((ENNReal.measurable_ofReal.comp (measurable_bdsG'.comp measurable_fst)).mul
    ((measurable_saHeightProd A τ).comp measurable_snd)).indicator hW

/-- `saDens` is jointly measurable in the origin and the tree. -/
theorem measurable_saDens_origin (s : ι → ℝ) :
    Measurable fun q : ℝ × SATree ι => saDens lam mu psi rho r q.1 s q.2 := by
  have hA : ∀ A : Finset ι, Measurable fun q : ℝ × TimeTree ι =>
      saDens lam mu psi rho r q.1 s (A, q.2) := fun A => by
    have := measurable_rankTreeDens_param (g := fun (T : ℝ) τ x => saTaxa lam mu psi rho r s A *
      saHeights lam mu psi rho T A τ x) fun τ =>
        measurable_const.mul (measurable_saHeights_joint (lam := lam) (mu := mu) (psi := psi)
          (rho := rho) A τ)
    exact this
  have h2 : Measurable fun z : Finset ι × (ℝ × TimeTree ι) =>
      saDens lam mu psi rho r z.2.1 s (z.1, z.2.2) :=
    measurable_from_prod_countable_right fun A => hA A
  have h3 : Measurable fun q : ℝ × SATree ι => (q.2.1, (q.1, q.2.2)) :=
    measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  have := h2.comp h3
  exact this

variable (lam mu psi rho r) in
/-- The density of the trees at the ages `d`, the origin integrated out:
`∫_{T > 0} 1{d ∈ [0, T]^ι} saDens T d dT`. -/
noncomputable def fbdAgesDens (d : ι → ℝ) (p : SATree ι) : ℝ≥0∞ :=
  ∫⁻ T in Ioi 0, (originsAbove d).indicator (fun T => saDens lam mu psi rho r T d p) T

variable (lam mu psi rho r) in
/-- The measure on the trees at the ages `d`, the origin integrated out: `saRef d` with the density
`fbdAgesDens d`, that is `∫_{T > 0} 1{d ∈ [0, T]^ι} saMeasure T d dT`
(`lintegral_fbdAgesMeasure`). -/
noncomputable def fbdAgesMeasure (d : ι → ℝ) : Measure (SATree ι) :=
  (saRef d).withDensity (fbdAgesDens lam mu psi rho r d)

variable (lam mu psi rho r) in
/-- `Z_∞(d)`: the normaliser of the law given the taxa and the ages, the origin integrated out. -/
noncomputable def fbdAgesNorm (d : ι → ℝ) : ℝ≥0∞ := fbdAgesMeasure lam mu psi rho r d univ

variable (lam mu psi rho r) in
/-- **The law given the taxa and the ages `d`, the origin integrated out**: `fbdAgesMeasure d`
divided by its mass. -/
noncomputable def fbdAgesLaw (d : ι → ℝ) : Measure (SATree ι) :=
  (fbdAgesNorm lam mu psi rho r d)⁻¹ • fbdAgesMeasure lam mu psi rho r d

theorem measurable_fbdAgesDens_joint (d : ι → ℝ) :
    Measurable fun q : ℝ × SATree ι =>
      (originsAbove d).indicator (fun T => saDens lam mu psi rho r T d q.2) q.1 := by
  have e : (fun q : ℝ × SATree ι =>
      (originsAbove d).indicator (fun T => saDens lam mu psi rho r T d q.2) q.1)
      = (Prod.fst ⁻¹' originsAbove d).indicator fun q => saDens lam mu psi rho r q.1 d q.2 := by
    funext q; rfl
  rw [e]
  exact (measurable_saDens_origin d).indicator (measurable_fst (measurableSet_originsAbove d))

theorem measurable_fbdAgesDens (d : ι → ℝ) : Measurable (fbdAgesDens lam mu psi rho r d) :=
  (measurable_fbdAgesDens_joint d).lintegral_prod_left'

/-- **Integrals against the measure at the ages `d`, the origin integrated out**:
`∫ φ ∂fbdAgesMeasure d = ∫_{T > 0} 1{d ∈ [0, T]^ι} ∫ φ ∂saMeasure T d dT`. -/
theorem lintegral_fbdAgesMeasure (d : ι → ℝ) {φ : SATree ι → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t, φ t ∂fbdAgesMeasure lam mu psi rho r d
      = ∫⁻ T in Ioi 0, (originsAbove d).indicator
          (fun T => ∫⁻ t, φ t ∂saMeasure lam mu psi rho r T d) T := by
  have hJ := measurable_fbdAgesDens_joint (lam := lam) (mu := mu) (psi := psi) (rho := rho)
    (r := r) d
  rw [fbdAgesMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_fbdAgesDens d) hφ]
  simp only [Pi.mul_apply, fbdAgesDens]
  have hm : Measurable fun q : SATree ι × ℝ =>
      (originsAbove d).indicator (fun T => saDens lam mu psi rho r T d q.1) q.2 * φ q.1 :=
    (hJ.comp measurable_swap).mul (hφ.comp measurable_fst)
  calc ∫⁻ p, (∫⁻ T in Ioi 0, (originsAbove d).indicator
          (fun T => saDens lam mu psi rho r T d p) T) * φ p ∂saRef d
      = ∫⁻ p, (∫⁻ T in Ioi 0, (originsAbove d).indicator
          (fun T => saDens lam mu psi rho r T d p) T * φ p) ∂saRef d := by
        refine lintegral_congr fun p => ?_
        exact (lintegral_mul_const (f := fun T => (originsAbove d).indicator
          (fun T => saDens lam mu psi rho r T d p) T) _
          (hJ.comp (measurable_id.prodMk measurable_const))).symm
    _ = ∫⁻ T in Ioi 0, ∫⁻ p, (originsAbove d).indicator
          (fun T => saDens lam mu psi rho r T d p) T * φ p ∂saRef d :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun T => ?_
        by_cases hT : T ∈ originsAbove d
        · simp only [indicator_of_mem hT]
          rw [saMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_saDens d) hφ]
          rfl
        · simp only [indicator_of_notMem hT, zero_mul, lintegral_zero]

theorem fbdAgesNorm_eq (d : ι → ℝ) :
    fbdAgesNorm lam mu psi rho r d
      = ∫⁻ T in Ioi 0, (originsAbove d).indicator
          (fun T => fbdOriginAgesNorm lam mu psi rho r T d) T := by
  rw [fbdAgesNorm, ← lintegral_one, lintegral_fbdAgesMeasure d measurable_const]
  simp only [lintegral_one]
  rfl

/-- `T ↦ Z_T(d)` is measurable. -/
theorem measurable_fbdOriginAgesNorm (d : ι → ℝ) :
    Measurable fun T => fbdOriginAgesNorm lam mu psi rho r T d := by
  have e : (fun T => fbdOriginAgesNorm lam mu psi rho r T d)
      = fun T => ∫⁻ p, saDens lam mu psi rho r T d p ∂saRef d := by
    funext T
    rw [fbdOriginAgesNorm, saMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [e]
  exact ((measurable_saDens_origin d).comp measurable_swap).lintegral_prod_left'

/-- `∫_{h > 0} saHeights h ≤ bdsGTail 0 · ∏ⱼ fⱼ(xⱼ)`, `fⱼ = 1` at the parent of an ancestor and
`λ g` on `[0, ∞)` otherwise. -/
theorem lintegral_saHeights_origin_le (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) (A : Finset ι) (τ : RankedTree ι)
    (x : Fin (Fintype.card ι - 1) → ℝ) :
    ∫⁻ T in Ioi 0, saHeights lam mu psi rho T A τ x
      ≤ ENNReal.ofReal (bdsGTail lam mu psi rho 0) *
          ∏ j : Fin (Fintype.card ι - 1), (if j.val ∈ A.image (parentRank τ) then 1
            else (Ici (0 : ℝ)).indicator (fun y => ENNReal.ofReal (lam * bdsG lam mu psi rho y))
              (x j)) := by
  by_cases hx : x ∈ posIncr (Fintype.card ι - 1)
  · have hle : ∀ T, saHeights lam mu psi rho T A τ x
        ≤ ENNReal.ofReal (bdsG lam mu psi rho T) * saHeightProd lam mu psi rho A τ x := by
      intro T
      unfold saHeights
      by_cases h : x ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _
      · rw [indicator_of_mem h]; rfl
      · rw [indicator_of_notMem h]; exact bot_le
    have hP : saHeightProd lam mu psi rho A τ x = ∏ j : Fin (Fintype.card ι - 1),
        (if j.val ∈ A.image (parentRank τ) then 1
          else (Ici (0 : ℝ)).indicator (fun y => ENNReal.ofReal (lam * bdsG lam mu psi rho y))
            (x j)) := by
      unfold saHeightProd
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs
      · rfl
      · rw [indicator_of_mem (mem_Ici.2 (hx.2 j).le)]
    calc ∫⁻ T in Ioi 0, saHeights lam mu psi rho T A τ x
        ≤ ∫⁻ T in Ioi 0, ENNReal.ofReal (bdsG lam mu psi rho T) *
            saHeightProd lam mu psi rho A τ x := lintegral_mono fun T => hle T
      _ = _ := by
          rw [lintegral_mul_const (f := fun T => ENNReal.ofReal (bdsG lam mu psi rho T)) _
              (ENNReal.measurable_ofReal.comp measurable_bdsG'),
            lintegral_bdsG_Ioi hc1 hc2 le_rfl, hP]
  · have h0 : ∀ T, saHeights lam mu psi rho T A τ x = 0 := fun T => by
      unfold saHeights
      exact indicator_of_notMem
        (fun h : x ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _ => hx h.2) _
    simp only [h0, lintegral_zero]
    exact bot_le

/-- **The normaliser with the origin integrated out is finite.** -/
theorem fbdAgesNorm_ne_top (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) (d : ι → ℝ) :
    fbdAgesNorm lam mu psi rho r d ≠ ∞ := by
  classical
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hrho
  set f : Finset ι → RankedTree ι → Fin (Fintype.card ι - 1) → ℝ → ℝ≥0∞ := fun A τ j y =>
    if j.val ∈ A.image (parentRank τ) then 1
      else (Ici (0 : ℝ)).indicator (fun y => ENNReal.ofReal (lam * bdsG lam mu psi rho y)) y
    with hfdef
  have hfm : ∀ A τ j, Measurable (f A τ j) := fun A τ j => by
    simp only [hfdef]
    split_ifs
    · exact measurable_const
    · exact (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_bdsG')).indicator
        measurableSet_Ici
  have hfin : ∀ A τ j, ∫⁻ y, f A τ j y ∂saCoord d A τ j < ∞ := by
    intro A τ j
    unfold saCoord
    split_ifs with h
    · rw [lintegral_dirac' _ (hfm A τ j)]
      have hj : j.val ∈ A.image (parentRank τ) := by
        obtain ⟨a, ha, he⟩ := h; exact Finset.mem_image.2 ⟨a, ha, he⟩
      simp only [hfdef, hj, ↓reduceIte]
      exact ENNReal.one_lt_top
    · have hj : j.val ∉ A.image (parentRank τ) := by
        simp only [Finset.mem_image, not_exists, not_and]
        exact fun a ha he => h ⟨a, ha, he⟩
      simp only [hfdef, hj, ite_false]
      rw [lintegral_indicator measurableSet_Ici, ← setLIntegral_congr Ioi_ae_eq_Ici]
      simp_rw [ENNReal.ofReal_mul hl.le]
      rw [lintegral_const_mul (f := fun x => ENNReal.ofReal (bdsG lam mu psi rho x)) _
        (ENNReal.measurable_ofReal.comp measurable_bdsG'), lintegral_bdsG_Ioi hc1 hc2 le_rfl]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hHm : ∀ A τ, Measurable fun q : ℝ × (Fin (Fintype.card ι - 1) → ℝ) =>
      saTaxa lam mu psi rho r d A * saHeights lam mu psi rho q.1 A τ q.2 := fun A τ =>
    measurable_const.mul (measurable_saHeights_joint A τ)
  rw [fbdAgesNorm_eq, ← lt_top_iff_ne_top]
  calc ∫⁻ T in Ioi 0, (originsAbove d).indicator
          (fun T => fbdOriginAgesNorm lam mu psi rho r T d) T
      ≤ ∫⁻ T in Ioi 0, ∑ A : Finset ι, ∑ τ : RankedTrees ι, ∫⁻ x,
          saTaxa lam mu psi rho r d A * saHeights lam mu psi rho T A τ.1 x
            ∂saHeightMeasure d A τ.1 := by
        refine lintegral_mono fun T => (indicator_le_self _ _ T).trans ?_
        rw [fbdOriginAgesNorm, ← lintegral_one, lintegral_saMeasure T d measurable_const]
        refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun τ _ => ?_
        split_ifs
        · refine lintegral_mono fun x => ?_
          rw [mul_one]
          exact mul_le_of_le_one_left' (Set.indicator_le (fun _ _ => le_rfl) x)
        · exact bot_le
    _ = ∑ A : Finset ι, ∑ τ : RankedTrees ι, ∫⁻ x, saTaxa lam mu psi rho r d A *
          (∫⁻ T in Ioi 0, saHeights lam mu psi rho T A τ.1 x) ∂saHeightMeasure d A τ.1 := by
        rw [lintegral_finsetSum _ fun A _ => Finset.measurable_sum _ fun τ _ =>
          (hHm A τ.1).lintegral_prod_right']
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [lintegral_finsetSum _ fun τ _ => (hHm A τ.1).lintegral_prod_right']
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [lintegral_lintegral_swap (hHm A τ.1).aemeasurable]
        refine lintegral_congr fun x => ?_
        exact lintegral_const_mul (f := fun T => saHeights lam mu psi rho T A τ.1 x) _
          ((measurable_saHeights_joint A τ.1).comp (measurable_id.prodMk measurable_const))
    _ ≤ ∑ A : Finset ι, ∑ τ : RankedTrees ι, ∫⁻ x, saTaxa lam mu psi rho r d A *
          (ENNReal.ofReal (bdsGTail lam mu psi rho 0) * ∏ j, f A τ.1 j (x j))
            ∂saHeightMeasure d A τ.1 := by
        refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun τ _ =>
          lintegral_mono fun x => mul_le_mul_right ?_ _
        exact lintegral_saHeights_origin_le hc1 hc2 A τ.1 x
    _ < ∞ := by
        refine ENNReal.sum_lt_top.2 fun A _ => ENNReal.sum_lt_top.2 fun τ _ => ?_
        have hTx : saTaxa lam mu psi rho r d A ≠ ∞ := by
          unfold saTaxa
          exact ENNReal.prod_ne_top fun i _ => by split_ifs <;> exact ENNReal.ofReal_ne_top
        rw [lintegral_const_mul' _ _ hTx, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          saHeightMeasure, lintegral_pi_prod_fintype _ _ (hfm A τ.1)]
        exact ENNReal.mul_lt_top hTx.lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.prod_lt_top fun j _ => hfin A τ.1 j))

/-- **The law given the taxa and the ages, the origin integrated out, is a probability measure**
when its normaliser is positive. -/
theorem isProbabilityMeasure_fbdAgesLaw (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho)
    {d : ι → ℝ} (hpos : 0 < fbdAgesNorm lam mu psi rho r d) :
    IsProbabilityMeasure (fbdAgesLaw lam mu psi rho r d) :=
  ⟨by rw [fbdAgesLaw, smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hpos.ne' (fbdAgesNorm_ne_top hl hpsi hrho d)⟩

/-- **The normaliser with the origin integrated out is positive** for nonnegative ages,
`λ, ψ, ρ > 0`, when `ρ < 1` or `μ + r ψ > 0`. -/
theorem fbdAgesNorm_pos (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) :
    0 < fbdAgesNorm lam mu psi rho r d := by
  set M : ℝ := 1 + ∑ i, d i
  have hdM : ∀ i, d i < M := fun i => by
    have := Finset.single_le_sum (f := d) (fun j _ => hd0 j) (Finset.mem_univ i)
    simp only [M]; linarith
  have hM : 0 < M := by
    have := Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hd0 j
    simp only [M]; linarith
  have hm : Measurable fun T => (originsAbove d).indicator
      (fun T => fbdOriginAgesNorm lam mu psi rho r T d) T :=
    (measurable_fbdOriginAgesNorm d).indicator (measurableSet_originsAbove d)
  rw [fbdAgesNorm_eq, setLIntegral_pos_iff hm]
  refine lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top)
    (measure_mono fun T (hT : T ∈ Ioi M) => ?_)
  have hTO : T ∈ originsAbove d := fun i _ => ⟨hd0 i, ((hdM i).trans hT).le⟩
  refine ⟨?_, hM.trans hT⟩
  rw [Function.mem_support, indicator_of_mem hTO]
  exact (fbdOriginAgesNorm_pos hp hl hpsi hrho hc hd0 fun i => (hdM i).trans hT).ne'

open Classical in
/-- The box integrand of `saMeasure`, against fixed reference measures on the heights. -/
theorem box_lintegral_saMeasure_eq (h : ℝ) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F)
    (d : ι → ℝ) :
    (univ.pi fun _ : ι => Icc (0 : ℝ) h).indicator
        (fun d => ∫⁻ t, F (d, t) ∂saMeasure lam mu psi rho r h d) d
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ∫⁻ x, saIntegrand lam mu psi rho r h F A τ.1 (d, saFill τ.1 A A d x)
            ∂Measure.pi (saHeightRef τ.1 A) else 0 := by
  have hJ : ∀ (A : Finset ι) (τ : RankedTree ι), Measurable (saIntegrand lam mu psi rho r h F A τ) :=
    fun A τ => measurable_saIntegrand h hF A τ
  have e1 : ∀ (A : Finset ι) (τ : RankedTree ι),
      ∫⁻ x, saIntegrand lam mu psi rho r h F A τ (d, saFill τ A A d x)
          ∂Measure.pi (saHeightRef τ A)
        = ∫⁻ x, saIntegrand lam mu psi rho r h F A τ (d, x) ∂saHeightMeasure d A τ :=
    fun A τ => (lintegral_saHeightMeasure_eq τ A d
      (F := fun x => saIntegrand lam mu psi rho r h F A τ (d, x))
      ((hJ A τ).comp measurable_prodMk_left)).symm
  simp only [e1]
  by_cases hd : d ∈ univ.pi fun _ : ι => Icc (0 : ℝ) h
  · rw [indicator_of_mem hd, lintegral_saMeasure h d (φ := fun t => F (d, t))
      (hF.comp measurable_prodMk_left)]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun τ _ => ?_
    split_ifs
    · refine lintegral_congr fun x => ?_
      rw [saIntegrand, indicator_of_mem hd, Pi.one_apply, one_mul]
    · rfl
  · rw [indicator_of_notMem hd]
    symm
    refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun τ _ => ?_
    split_ifs
    · rw [← lintegral_zero]
      refine lintegral_congr fun x => ?_
      rw [saIntegrand, indicator_of_notMem hd, zero_mul]
    · rfl

/-- The box integrand of `saMeasure` is jointly measurable in the origin and the ages. -/
theorem measurable_box_lintegral_saMeasure {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun q : ℝ × (ι → ℝ) => (univ.pi fun _ : ι => Icc (0 : ℝ) q.1).indicator
        (fun d => ∫⁻ t, F (d, t) ∂saMeasure lam mu psi rho r q.1 d) q.2 := by
  classical
  simp_rw [box_lintegral_saMeasure_eq _ hF]
  refine Finset.measurable_sum _ fun A _ => Finset.measurable_sum _ fun τ _ => ?_
  split_ifs
  · refine Measurable.lintegral_prod_right' (f := fun z : (ℝ × (ι → ℝ)) ×
      (Fin (Fintype.card ι - 1) → ℝ) =>
        saIntegrand lam mu psi rho r z.1.1 F A τ.1 (z.1.2, saFill τ.1 A A z.1.2 z.2)) ?_
    exact (measurable_saIntegrand_origin hF A τ.1).comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk ((measurable_saFill τ.1 A A).comp
        (measurable_fst.snd.prodMk measurable_snd))))
  · exact measurable_const

variable (hp : BdsrParams lam mu psi rho r)

/-- Integrals against the piece conditioned on the taxa, the origin integrated out, as integrals
over the ages of integrals against `fbdAgesMeasure`. -/
theorem lintegral_fbdGivenTaxaPiece_ages (hl : 0 < lam) (hpsi : 0 < psi) {E : Finset ι}
    (hE : E.Nonempty) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdGivenTaxaPiece hp E
      = orientConst ι * ∫⁻ d, (agesPattern E).indicator
          (fun d => ∫⁻ t, F (d, t) ∂fbdAgesMeasure lam mu psi rho r d) d
            ∂Measure.pi fun _ : ι => bdsTipRef := by
  have hS := measurableSet_taxaSet E
  have hG := hF.indicator hS
  have hii : extantSet.indicator ((taxaSet E).indicator F) = (taxaSet E).indicator F := by
    rw [indicator_indicator, inter_eq_right.2 (taxaSet_subset_extantSet hE)]
  have hW := measurable_box_lintegral_saMeasure (lam := lam) (mu := mu) (psi := psi) (rho := rho)
    (r := r) hG
  rw [fbdGivenTaxaPiece, ← lintegral_indicator hS, lintegral_fbdTaxaMass hp hG, hii]
  calc ∫⁻ T in Ioi 0, ∫⁻ p, (taxaSet E).indicator F p ∂bdsrLabelled hp T
      = ∫⁻ T in Ioi 0, orientConst ι * ∫⁻ d, (univ.pi fun _ : ι => Icc (0 : ℝ) T).indicator
          (fun d => ∫⁻ t, (taxaSet E).indicator F (d, t) ∂saMeasure lam mu psi rho r T d) d
            ∂Measure.pi fun _ : ι => bdsTipRef := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
        rw [lintegral_bdsrLabelled hp hl hpsi (mem_Ioi.1 hT).le hG,
          lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
    _ = orientConst ι * ∫⁻ d, (∫⁻ T in Ioi 0, (univ.pi fun _ : ι => Icc (0 : ℝ) T).indicator
          (fun d => ∫⁻ t, (taxaSet E).indicator F (d, t) ∂saMeasure lam mu psi rho r T d) d)
            ∂Measure.pi fun _ : ι => bdsTipRef := by
        have hO : orientConst ι ≠ ∞ := ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
          (by simp [Nat.factorial_ne_zero])
        rw [lintegral_const_mul' _ _ hO, lintegral_lintegral_swap hW.aemeasurable]
    _ = _ := by
        congr 1
        refine lintegral_congr fun d => ?_
        simp_rw [box_indicator_eq d (fun T d => ∫⁻ t, (taxaSet E).indicator F (d, t)
          ∂saMeasure lam mu psi rho r T d)]
        rw [← lintegral_fbdAgesMeasure (φ := fun t => (taxaSet E).indicator F (d, t)) d
            (hG.comp measurable_prodMk_left),
          lintegral_taxaSet_indicator]
        by_cases h : d ∈ agesPattern E
        · simp only [indicator_of_mem h]
        · simp only [indicator_of_notMem h]

/-- **The mass of the law conditioned on the taxa, the origin integrated out, is the integral of
the normaliser**: `2^{n-1}/n! · ∫_{pattern E} Z_∞(d)` against `δ₀ + Leb` on each age. -/
theorem fbdGivenTaxaPiece_univ_eq_lintegral (hl : 0 < lam) (hpsi : 0 < psi) {E : Finset ι}
    (hE : E.Nonempty) :
    fbdGivenTaxaPiece hp E univ
      = orientConst ι * ∫⁻ d, (agesPattern E).indicator (fbdAgesNorm lam mu psi rho r) d
          ∂Measure.pi fun _ : ι => bdsTipRef := by
  rw [← lintegral_one, lintegral_fbdGivenTaxaPiece_ages hp hl hpsi hE measurable_const]
  simp only [lintegral_one]
  rfl

/-- **The factorisation, the origin integrated out**: the law conditioned on the taxa is the law of
the ages, with density `2^{n-1}/n! · Z_∞(d)` over the mass, times the law conditioned on the taxa
and the ages. -/
@[cites gavryushkina2014
  "the law conditioned on the taxa and the fossil ages (PhyloSpec's `FossilizedBirthDeath`, \
  given the root age or with the origin integrated out), in all three forms, finite and positive, and the factorisation: the \
  law conditioned on the taxa is `p(ages)` times the law conditioned on the taxa and ages"
  "Sources: Gavryushkina, Welch, Stadler and Drummond 2014, for the density given the sampling \
  times. derived here: given the origin and the root age these are the existing `saPrior` and \
  `saRootPrior`; the origin-integrated law and the factorisation are new"
  with PhyloLean.fbdAgesLaw PhyloLean.fbdOriginAgesLaw PhyloLean.fbdRootAgesLaw PhyloLean.fbdAgesNorm_pos PhyloLean.lintegral_fbdOriginTaxaLaw_ages PhyloLean.lintegral_fbdRootTaxaLaw_ages]
theorem lintegral_fbdGivenTaxaLaw_ages (hl : 0 < lam) (hpsi : 0 < psi) {E : Finset ι}
    (hE : E.Nonempty) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂fbdGivenTaxaLaw hp E
      = (fbdGivenTaxaPiece hp E univ)⁻¹ * (orientConst ι * ∫⁻ d, (agesPattern E).indicator
          (fun d => fbdAgesNorm lam mu psi rho r d *
            ∫⁻ t, F (d, t) ∂fbdAgesLaw lam mu psi rho r d) d
            ∂Measure.pi fun _ : ι => bdsTipRef) := by
  rw [fbdGivenTaxaLaw, lintegral_smul_measure, smul_eq_mul,
    lintegral_fbdGivenTaxaPiece_ages hp hl hpsi hE hF]
  refine congrArg (fun x => _ * (orientConst ι * x)) (lintegral_congr fun d => ?_)
  by_cases h : d ∈ agesPattern E
  · simp only [indicator_of_mem h]
    rw [fbdAgesLaw, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
    by_cases h0 : fbdAgesNorm lam mu psi rho r d = 0
    · rw [fbdAgesNorm, Measure.measure_univ_eq_zero] at h0
      rw [h0]; simp
    · rw [ENNReal.mul_inv_cancel h0 (fbdAgesNorm_ne_top hl hpsi hp.rho_nonneg d), one_mul]
  · simp only [indicator_of_notMem h]

end Integrated

end PhyloLean
