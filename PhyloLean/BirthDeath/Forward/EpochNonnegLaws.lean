import PhyloLean.BirthDeath.EpochsNonneg
import PhyloLean.BirthDeath.Forward.EpochFBDAgesNorm
import PhyloLean.BirthDeath.Forward.EpochOrientedFBDAges
import PhyloLean.BirthDeath.Forward.EpochOrientedSA

/-!
# The fossilized birth-death laws with rates by epoch, the serial sampling rates nonnegative

The laws `epochSaPrior`, `epochSaRootPrior` and `epochFbdAgesLaw` (given the taxa and their ages,
with an origin, a root age, or the origin integrated out) ask for positive rates in every epoch.
Here the serial sampling rate may be `0` in some epochs, or in all of them, and so may the death
rate. The definitions are those for functions of age (`saPriorOf`, `saRootPriorOf`, `saAgesLawOf`)
at the functions of `BirthDeath/EpochsNonneg`; for positive rates they are the three laws named
(`epochRegSaPrior_eq`, `epochRegSaRootPrior_eq`, `epochRegFbdAgesLaw_eq`).

**What a taxon needs.** A law given the taxa and their ages exists when those ages are possible
(`EpochTaxaSampled`):

* a taxon at the present needs `ρ > 0`;
* a taxon of age `y > 0` needs `ψ > 0` in the epoch of `y`, a change time belonging to the older
  epoch. So with every serial sampling rate `0` all the taxa are at the present, and a fossil in an
  epoch with rate `0` is refused;
* as every taxon is given a positive factor as a tip, a fossil must be able to have no sampled
  descendant: removal on sampling has positive probability, or `ρ < 1`, or the death rates are
  positive. This is sufficient, and not necessary when a fossil can be a sampled ancestor.

**The normalisers** are the values of the recursion over the fossil ages, as for positive rates:
they need nonnegative rates only.

| Object | Meaning |
|---|---|
| `EpochTaxaSampled mu psi c rho rem d` | the three conditions on the taxa |
| `epochRegSaPrior`, `epochRegSaRootPrior` | **the laws given the origin, the root age** |
| `epochRegFbdAgesLaw` | **the law with the origin integrated out** |
| `epochRegSaMeasure`, `epochRegSaRootMeasure` | the measures before division by the mass |
| `epochRegFbdAgesNorm` | the mass with the origin integrated out |
| `epochRegUInf`, `epochRegAgesSum` | `u(∞)`; the sum over the epochs for a polynomial |
| `epochRegFbdAgesRec` | the value of the mass with the origin integrated out |

| Theorem | Statement |
|---|---|
| `isProbabilityMeasure_epochRegSaPrior`, `…SaRootPrior` | **probability measures** |
| `isProbabilityMeasure_epochRegFbdAgesLaw` | **a probability measure** |
| `epochRegSaPrior_eq_withDensity`, … | their densities |
| `integral_epochRegG_mul_eval_epochRegU` | **`∫_{T > a} g P'(u)` is the sum over the epochs** |
| `epochRegSaMeasure_univ_eq_rec` | **the normaliser given the origin** |
| `epochRegSaRootMeasure_univ_eq_rec` | **the normaliser given the root age** |
| `epochRegFbdAgesNorm_eq_rec` | **the normaliser with the origin integrated out** |
| `epochRegSaPrior_eq`, `epochRegSaRootPrior_eq` | **positive rates: the existing laws** |
| `epochRegFbdAgesLaw_eq` | **positive rates: the existing law** |
| `epochRegSaPrior_one`, `epochRegSaPrior_const`, … | one epoch, and the same rates in every epoch |
| `orientLaw_epochRegSaPrior`, `orientLaw_epochRegFbdAgesLaw`, … | the laws on oriented trees |
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Polynomial
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {k : ℕ}

/-! ### The integral over the origin, as a sum over the epochs -/

section Sum

/-- `u(∞) = ∫₀^∞ λ g`, the limit of `epochRegU` (`tendsto_epochRegU`): `v_k + w_k λ_k Ḡ_k(0)`, with
the start values and the rates of the oldest epoch. -/
noncomputable def epochRegUInf (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ) : ℝ :=
  epochRegUStart lam mu psi c rho (Fin.last k) + epochRegWt lam mu psi c rho (Fin.last k) *
    (lam (Fin.last k) * regGTail (lam (Fin.last k)) (mu (Fin.last k)) (psi (Fin.last k))
      (epochRegRho lam mu psi c rho (Fin.last k)) 0)

/-- **The sum over the epochs** for the polynomial `P` above the age `a`: each epoch contributes the
increment of `P ∘ u` over its part above `a`, divided by its birth rate; the oldest epoch runs to
`u(∞)`. -/
noncomputable def epochRegAgesSum (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho a : ℝ)
    (P : ℝ[X]) : ℝ :=
  ∑ i : Fin k, (P.eval (epochRegU lam mu psi c rho (max a (c i)))
      - P.eval (epochRegU lam mu psi c rho (max a (epochStart c i.castSucc)))) / lam i.castSucc
    + (P.eval (epochRegUInf lam mu psi c rho)
      - P.eval (epochRegU lam mu psi c rho (max a (epochStart c (Fin.last k))))) / lam (Fin.last k)

variable {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho : ℝ}

/-- **`u` tends to `epochRegUInf`.** -/
theorem tendsto_epochRegU (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) :
    Tendsto (epochRegU lam mu psi c rho) atTop (𝓝 (epochRegUInf lam mu psi c rho)) := by
  have h1 := ((((tendsto_regI (h.regCK_last_pos hs)).comp
    (tendsto_atTop_add_const_right atTop (-epochStart c (Fin.last k)) tendsto_id)).const_mul
      (lam (Fin.last k))).const_mul (epochRegWt lam mu psi c rho (Fin.last k))).const_add
        (epochRegUStart lam mu psi c rho (Fin.last k))
  refine h1.congr' ((eventually_ge_atTop (epochStart c (Fin.last k))).mono fun t ht => ?_)
  rw [epochRegU, epoch_eq_last fun i => (le_epochStart_last h.strictMono i).trans ht]
  rfl

/-- `0 ≤ u(t) ≤ u(∞)` at ages `t ≥ 0`. -/
theorem epochRegU_mem (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) {t : ℝ} (ht : 0 ≤ t) :
    epochRegU lam mu psi c rho t ∈ Icc 0 (epochRegUInf lam mu psi c rho) :=
  ⟨epochRegU_nonneg h ht, ge_of_tendsto (tendsto_epochRegU h hs)
    ((eventually_ge_atTop t).mono fun _ hs =>
    (strictMonoOn_epochRegU h).monotoneOn ht (ht.trans hs) hs)⟩

/-! ### The integral over the origin -/

/-- `g P'(u)` is integrable above `a ≥ 0`. -/
theorem integrableOn_epochRegG_mul_eval (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) (Q : ℝ[X]) {a : ℝ}
    (ha : 0 ≤ a) : IntegrableOn (fun T => epochRegG lam mu psi c rho T *
      Q.eval (epochRegU lam mu psi c rho T)) (Ioi a) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ))
    (b := epochRegUInf lam mu psi c rho)).exists_bound_of_continuousOn Q.continuous.continuousOn
  have := (integrableOn_epochRegG_Ioi h hs ha).bdd_mul
    (f := fun x => Q.eval (epochRegU lam mu psi c rho x)) (c := C)
    (Q.continuous.measurable.comp (measurable_epochRegU lam mu psi c rho)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      hC _ (epochRegU_mem h hs (ha.trans (mem_Ioi.1 hx).le)))
  rw [IntegrableOn]
  simpa only [mul_comm] using this

/-- `(P ∘ u)' / λ_j = g P'(u)` inside epoch `j`. -/
theorem hasDerivAt_eval_epochRegU (h : EpochRatesNonneg lam mu psi c rho) (P : ℝ[X])
    {t : ℝ} (ht : 0 ≤ t)
    (hct : ∀ i, c i ≠ t) {j : Fin (k + 1)} (hj : epoch c t = j) :
    HasDerivAt (fun T => P.eval (epochRegU lam mu psi c rho T) / lam j)
      (epochRegG lam mu psi c rho t * (derivative P).eval (epochRegU lam mu psi c rho t)) t := by
  have h1 := ((P.hasDerivAt (epochRegU lam mu psi c rho t)).comp t
    (hasDerivAt_epochRegU h ht hct)).div_const (lam j)
  refine h1.congr_deriv ?_
  have hl := (h.lam_pos j).ne'
  rw [epochLam, hj]
  field_simp

theorem continuousOn_eval_epochRegU (h : EpochRatesNonneg lam mu psi c rho) (P : ℝ[X]) (l : ℝ) :
    ContinuousOn (fun T => P.eval (epochRegU lam mu psi c rho T) / l) (Ici 0) :=
  (P.continuous.comp_continuousOn (continuousOn_epochRegU h)).div_const l

/-- The integral over the part of an epoch before the oldest above `a`. -/
theorem integral_epochRegG_mul_eval_piece (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) (P : ℝ[X]) {a : ℝ}
    (ha : 0 ≤ a) (i : Fin k) :
    ∫ T in max a (epochStart c i.castSucc)..max a (c i),
        epochRegG lam mu psi c rho T * (derivative P).eval (epochRegU lam mu psi c rho T)
      = (P.eval (epochRegU lam mu psi c rho (max a (c i)))
        - P.eval (epochRegU lam mu psi c rho (max a (epochStart c i.castSucc))))
          / lam i.castSucc := by
  have hlt := epochStart_castSucc_lt h.strictMono h.time_pos i
  have hx0 : 0 ≤ max a (epochStart c i.castSucc) := ha.trans (le_max_left _ _)
  have hxy : max a (epochStart c i.castSucc) ≤ max a (c i) := max_le_max le_rfl hlt.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    ((continuousOn_eval_epochRegU h P (lam i.castSucc)).mono fun x hx => hx0.trans hx.1)
    (fun x hx => ?_) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2
      ((integrableOn_epochRegG_mul_eval h hs (derivative P) hx0).mono_set Ioc_subset_Ioi_self)),
    sub_div]
  -- inside the epoch
  have h1 : a < x := (le_max_left _ _).trans_lt hx.1
  have h2 : epochStart c i.castSucc < x := (le_max_right _ _).trans_lt hx.1
  have h3 : x < c i := (lt_max_iff.1 hx.2).resolve_left (not_lt.2 h1.le)
  have hmem : x ∈ epochIcc c i.castSucc := ⟨h2.le, fun m hm => by
    rw [← Fin.castSucc_injective _ hm]; exact h3.le⟩
  have hep : epoch c x = i.castSucc := by
    rcases epoch_of_mem_epochIcc h.strictMono hmem with h' | ⟨m, hm, rfl⟩
    · exact h'
    · rw [← Fin.castSucc_injective _ hm] at h3; exact absurd h3 (lt_irrefl _)
  refine hasDerivAt_eval_epochRegU h P (ha.trans h1.le) (fun m hm => ?_) hep
  -- `x` is not a change time
  subst hm
  have h4 : m < i := h.strictMono.lt_iff_lt.1 h3
  have h5 := (le_iff_lt_epoch (t := c m) h.strictMono m).1 le_rfl
  have h6 : c m ≤ epochStart c i.castSucc := by
    rcases Fin.eq_zero_or_eq_succ i.castSucc with h' | ⟨q, hq⟩
    · rw [hep, h'] at h5; simp at h5
    · rw [hq, epochStart_succ]
      refine h.strictMono.monotone (Fin.le_def.2 ?_)
      have := congrArg Fin.val hq
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      have := Fin.lt_def.1 h4
      omega
  exact absurd h2 (not_lt.2 h6)

/-- The integral over the part of the oldest epoch above `a`. -/
theorem integral_epochRegG_mul_eval_last (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) (P : ℝ[X]) {a : ℝ}
    (ha : 0 ≤ a) :
    ∫ T in Ioi (max a (epochStart c (Fin.last k))),
        epochRegG lam mu psi c rho T * (derivative P).eval (epochRegU lam mu psi c rho T)
      = (P.eval (epochRegUInf lam mu psi c rho)
        - P.eval (epochRegU lam mu psi c rho (max a (epochStart c (Fin.last k)))))
          / lam (Fin.last k) := by
  have hx0 : 0 ≤ max a (epochStart c (Fin.last k)) := ha.trans (le_max_left _ _)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto
    (((continuousOn_eval_epochRegU h P (lam (Fin.last k))).mono (Ici_subset_Ici.2 hx0)) _
      self_mem_Ici)
    (fun x hx => ?_) (integrableOn_epochRegG_mul_eval h hs (derivative P) hx0)
    (((P.continuous.tendsto _).comp (tendsto_epochRegU h hs)).div_const _), sub_div]
  have h2 : ∀ i, c i < x := fun i => ((le_epochStart_last h.strictMono i).trans
    (le_max_right _ _)).trans_lt hx
  exact hasDerivAt_eval_epochRegU h P (hx0.trans (mem_Ioi.1 hx).le) (fun i => (h2 i).ne)
    (epoch_eq_last fun i => (h2 i).le)

/-- **The integral over the origin is the sum over the epochs**: for every polynomial `P` and
`a ≥ 0`, `∫_{T > a} g(T) P'(u(T)) dT = epochRegAgesSum a P`. -/
theorem integral_epochRegG_mul_eval_epochRegU (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) (P : ℝ[X]) {a : ℝ}
    (ha : 0 ≤ a) :
    ∫ T in Ioi a, epochRegG lam mu psi c rho T * (derivative P).eval (epochRegU lam mu psi c rho T)
      = epochRegAgesSum lam mu psi c rho a P := by
  set F := fun T => epochRegG lam mu psi c rho T *
    (derivative P).eval (epochRegU lam mu psi c rho T)
  set q : ℕ → ℝ := fun j => max a (if hj : j < k + 1 then epochStart c ⟨j, hj⟩ else 0) with hq
  have hq0 : q 0 = a := by
    simp only [hq, Nat.zero_lt_succ, ↓reduceDIte]
    exact max_eq_left ha
  have hqk : q k = max a (epochStart c (Fin.last k)) := by
    simp only [hq, Nat.lt_succ_self, ↓reduceDIte]; rfl
  have hqge : ∀ j, 0 ≤ q j := fun j => ha.trans (le_max_left _ _)
  have hI : ∀ x y, 0 ≤ x → 0 ≤ y → IntervalIntegrable F volume x y := fun x y hx hy =>
    ⟨(integrableOn_epochRegG_mul_eval h hs _ hx).mono_set Ioc_subset_Ioi_self,
      (integrableOn_epochRegG_mul_eval h hs _ hy).mono_set Ioc_subset_Ioi_self⟩
  rw [← intervalIntegral.integral_interval_add_Ioi (integrableOn_epochRegG_mul_eval h hs _ ha)
      (integrableOn_epochRegG_mul_eval h hs _ (hqge k)), hqk,
    integral_epochRegG_mul_eval_last h hs P ha,
    ← hqk, ← hq0, ← intervalIntegral.sum_integral_adjacent_intervals
      fun j _ => hI _ _ (hqge j) (hqge (j + 1)), Finset.sum_range, hq0, hqk, epochRegAgesSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_epochRegG_mul_eval_piece h hs P ha i]
  have e1 : q i = max a (epochStart c i.castSucc) := by
    simp only [hq, i.2.trans (Nat.lt_succ_self k), ↓reduceDIte]; rfl
  have e2 : q (i + 1) = max a (c i) := by
    simp only [hq, Nat.succ_lt_succ i.2, ↓reduceDIte]; rfl
  rw [e1, e2]

end Sum

/-! ### The laws -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The taxa of ages `d` can be sampled as tips: `ρ > 0` if one is at the present, `ψ > 0` at the
age of each fossil, and a fossil can have no sampled descendant. -/
structure EpochTaxaSampled (mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho rem : ℝ)
    (d : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ d i
  rho_pos : ∀ i, d i = 0 → 0 < rho
  psi_pos : ∀ i, 0 < d i → 0 < epochPsi psi c (d i)
  tip : (∀ i, d i = 0) ∨ 0 < rem ∨ rho < 1 ∨ ∀ j, 0 < mu j

/-- With every taxon at the present the conditions are `ρ > 0`. -/
theorem EpochTaxaSampled.zero (mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) {rho : ℝ} (rem : ℝ)
    (hr : 0 < rho) : EpochTaxaSampled mu psi c rho rem (fun _ : ι => (0 : ℝ)) :=
  ⟨fun _ => le_rfl, fun _ _ => hr, fun _ h => absurd h (lt_irrefl _), Or.inl fun _ => rfl⟩

/-- **With every serial sampling rate `0` the taxa are at the present.** -/
theorem EpochTaxaSampled.eq_zero {mu : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho rem : ℝ} {d : ι → ℝ}
    (h : EpochTaxaSampled mu (fun _ => 0) c rho rem d) (i : ι) : d i = 0 := by
  by_contra h0
  exact absurd (h.psi_pos i (lt_of_le_of_ne (h.nonneg i) (Ne.symm h0))) (lt_irrefl _)

section Defs

variable (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho rem T : ℝ)

/-- The density given the sampling ages `s` and the origin `T`, rates by epoch. -/
noncomputable def epochRegSaDens (s : ι → ℝ) : SATree ι → ℝ≥0∞ :=
  saDensOf (epochLam lam c) (epochPsi psi c) (epochRegP0 lam mu psi c rho)
    (epochRegG lam mu psi c rho) rho rem T s

/-- The density given the sampling ages and the root age, as a function of the tree. -/
noncomputable def epochRegSaRootTreeDens (s : ι → ℝ) : SATree ι → ℝ≥0∞ :=
  saRootTreeDensOf (epochLam lam c) (epochPsi psi c) (epochRegP0 lam mu psi c rho)
    (epochRegG lam mu psi c rho) rho rem s

/-- The density given the ages `d`, the origin integrated out. -/
noncomputable def epochRegFbdAgesDens (d : ι → ℝ) : SATree ι → ℝ≥0∞ :=
  saAgesDensOf (epochLam lam c) (epochPsi psi c) (epochRegP0 lam mu psi c rho)
    (epochRegG lam mu psi c rho) rho rem d

variable [Nonempty ι]

/-- `saRef s` with the density `epochRegSaDens s`. -/
noncomputable def epochRegSaMeasure (s : ι → ℝ) : Measure (SATree ι) :=
  saMeasureOf (epochLam lam c) (epochPsi psi c) (epochRegP0 lam mu psi c rho)
    (epochRegG lam mu psi c rho) rho rem T s

/-- **The fossilized birth-death prior given the sampling ages and the origin, rates by epoch, the
serial sampling rates nonnegative.** -/
noncomputable def epochRegSaPrior (s : ι → ℝ) : Measure (SATree ι) :=
  saPriorOf (epochLam lam c) (epochPsi psi c) (epochRegP0 lam mu psi c rho)
    (epochRegG lam mu psi c rho) rho rem T s

/-- The measure given the sampling ages and the root age `R`. -/
noncomputable def epochRegSaRootMeasure (s : ι → ℝ) (R : ℝ) : Measure (SATree ι) :=
  saRootMeasureOf (epochLam lam c) (epochPsi psi c) (epochRegP0 lam mu psi c rho)
    (epochRegG lam mu psi c rho) rho rem s R

/-- **The fossilized birth-death prior given the sampling ages and the root age, rates by epoch, the
serial sampling rates nonnegative.** -/
noncomputable def epochRegSaRootPrior (s : ι → ℝ) (R : ℝ) : Measure (SATree ι) :=
  saRootPriorOf (epochLam lam c) (epochPsi psi c) (epochRegP0 lam mu psi c rho)
    (epochRegG lam mu psi c rho) rho rem s R

/-- The mass given the taxa and the ages, the origin integrated out. -/
noncomputable def epochRegFbdAgesNorm (d : ι → ℝ) : ℝ≥0∞ :=
  saAgesNormOf (epochLam lam c) (epochPsi psi c) (epochRegP0 lam mu psi c rho)
    (epochRegG lam mu psi c rho) rho rem d

/-- **The fossilized birth-death law given the taxa and the ages `d`, the origin integrated out,
rates by epoch, the serial sampling rates nonnegative.** -/
noncomputable def epochRegFbdAgesLaw (d : ι → ℝ) : Measure (SATree ι) :=
  saAgesLawOf (epochLam lam c) (epochPsi psi c) (epochRegP0 lam mu psi c rho)
    (epochRegG lam mu psi c rho) rho rem d

/-- **The prior given the origin has the density `epochRegSaDens s` over the total mass.** -/
theorem epochRegSaPrior_eq_withDensity (s : ι → ℝ) :
    epochRegSaPrior lam mu psi c rho rem T s = (saRef s).withDensity fun p =>
      epochRegSaDens lam mu psi c rho rem T s p
        / epochRegSaMeasure lam mu psi c rho rem T s univ :=
  saPriorOf_eq_withDensity (measurable_epochLam lam c) (measurable_epochRegG lam mu psi c rho) s

/-- **The prior given the root age has the density `epochRegSaRootTreeDens s` over the total
mass.** -/
theorem epochRegSaRootPrior_eq_withDensity (s : ι → ℝ) (R : ℝ) :
    epochRegSaRootPrior lam mu psi c rho rem s R = (saRootRef s R).withDensity fun p =>
      epochRegSaRootTreeDens lam mu psi c rho rem s p
        / epochRegSaRootMeasure lam mu psi c rho rem s R univ :=
  saRootPriorOf_eq_withDensity (measurable_epochLam lam c)
    (measurable_epochRegG lam mu psi c rho) s R

/-- **The law with the origin integrated out has the density `epochRegFbdAgesDens d` over its
mass.** -/
theorem epochRegFbdAgesLaw_eq_withDensity (d : ι → ℝ) :
    epochRegFbdAgesLaw lam mu psi c rho rem d = (saRef d).withDensity
      ((epochRegFbdAgesNorm lam mu psi c rho rem d)⁻¹ •
        epochRegFbdAgesDens lam mu psi c rho rem d) :=
  saAgesLawOf_eq_withDensity (measurable_epochLam lam c) (measurable_epochRegG lam mu psi c rho) d

end Defs

variable {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho rem T : ℝ}

/-- The birth rate and `g` by epoch satisfy the hypotheses `SARateFns`. -/
theorem EpochRatesNonneg.saRateFns (h : EpochRatesNonneg lam mu psi c rho) :
    SARateFns (epochLam lam c) (epochRegG lam mu psi c rho) where
  measurable_lam := measurable_epochLam lam c
  lam_pos _ _ := h.lam_pos _
  lam_le := ⟨∑ i, lam i, fun _ _ =>
    Finset.single_le_sum (fun i _ => (h.lam_pos i).le) (Finset.mem_univ _)⟩
  measurable_g := measurable_epochRegG lam mu psi c rho
  continuousOn_g := continuousOn_epochRegG h
  g_pos _ hx := epochRegG_pos h hx

/-- `epochRegU` is the integral of `λ g`. -/
theorem EpochRatesNonneg.saClock (h : EpochRatesNonneg lam mu psi c rho) :
    SAClock (epochLam lam c) (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho) where
  zero := epochRegU_zero h
  integral _ _ ha hab := integral_epochLam_mul_epochRegG h ha hab

/-- The factor of a tip is nonnegative at every age. -/
theorem epochRegSaTip_nonneg (h : EpochRatesNonneg lam mu psi c rho) (hr0 : 0 ≤ rem)
    (hr1 : rem ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ saTipOf (epochPsi psi c) (epochRegP0 lam mu psi c rho) (epochRegG lam mu psi c rho)
      rho rem y := by
  unfold saTipOf
  split_ifs
  · linarith [h.rho_nonneg]
  · exact div_nonneg (_root_.mul_nonneg (h.psi_nonneg _) (add_nonneg hr0
      (_root_.mul_nonneg (_root_.sub_nonneg.2 hr1) (epochRegP0_mem_Icc h hy).1)))
      (epochRegG_pos h hy).le

/-- **Every taxon has a positive factor as a tip.** -/
theorem EpochTaxaSampled.tip_pos {d : ι → ℝ} (hd : EpochTaxaSampled mu psi c rho rem d)
    (h : EpochRatesNonneg lam mu psi c rho) (hr0 : 0 ≤ rem) (i : ι) :
    0 < saTipOf (epochPsi psi c) (epochRegP0 lam mu psi c rho) (epochRegG lam mu psi c rho)
      rho rem (d i) := by
  refine saTipOf_pos (hd.nonneg i) (hd.rho_pos i) fun hy =>
    ⟨hd.psi_pos i hy, ?_, epochRegG_pos h hy.le⟩
  have hp := epochRegP0_mem_Icc h hy.le
  rcases hd.tip with h0 | h0 | h0
  · exact absurd (h0 i) hy.ne'
  · rcases hp.1.eq_or_lt with h1 | h1
    · rw [← h1]; linarith
    · nlinarith [_root_.mul_nonneg hr0 (_root_.sub_nonneg.2 hp.2)]
  · have := epochRegP0_pos h hy h0
    nlinarith [_root_.mul_nonneg hr0 (_root_.sub_nonneg.2 hp.2)]

/-- Taxa that can be sampled: some lineage can be. -/
theorem EpochTaxaSampled.sampled [Nonempty ι] {d : ι → ℝ}
    (hd : EpochTaxaSampled mu psi c rho rem d) : EpochSampled psi rho := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rcases (hd.nonneg i).eq_or_lt with h0 | h0
  · exact Or.inl (hd.rho_pos i h0.symm)
  · exact Or.inr ⟨_, hd.psi_pos i h0⟩

section Laws

variable [Nonempty ι]

/-- **The law given the sampling ages and the origin is a probability measure**, for taxa that can
be sampled, of ages below the origin. -/
theorem isProbabilityMeasure_epochRegSaPrior (h : EpochRatesNonneg lam mu psi c rho)
    (hr0 : 0 ≤ rem) {s : ι → ℝ} (hd : EpochTaxaSampled mu psi c rho rem s) (hsT : ∀ i, s i < T) :
    IsProbabilityMeasure (epochRegSaPrior lam mu psi c rho rem T s) :=
  isProbabilityMeasure_saPriorOf h.saRateFns hd.nonneg hsT (hd.tip_pos h hr0)

/-- **The law given the sampling ages and the root age is a probability measure**, for two or more
taxa that can be sampled, of ages below the root. -/
theorem isProbabilityMeasure_epochRegSaRootPrior (hn : 2 ≤ Fintype.card ι)
    (h : EpochRatesNonneg lam mu psi c rho) (hr0 : 0 ≤ rem) {s : ι → ℝ}
    (hd : EpochTaxaSampled mu psi c rho rem s) {R : ℝ} (hsR : ∀ i, s i < R) :
    IsProbabilityMeasure (epochRegSaRootPrior lam mu psi c rho rem s R) :=
  isProbabilityMeasure_saRootPriorOf hn h.saRateFns hd.nonneg hsR (hd.tip_pos h hr0)

/-- The mass with the origin integrated out is finite. -/
theorem epochRegFbdAgesNorm_ne_top (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) (d : ι → ℝ) : epochRegFbdAgesNorm lam mu psi c rho rem d ≠ ∞ :=
  saAgesNormOf_ne_top h.saRateFns (by
    rw [lintegral_epochRegG_Ioi h hs le_rfl]; exact ENNReal.ofReal_ne_top) d

/-- The mass with the origin integrated out is positive. -/
theorem epochRegFbdAgesNorm_pos (h : EpochRatesNonneg lam mu psi c rho) (hr0 : 0 ≤ rem)
    {d : ι → ℝ} (hd : EpochTaxaSampled mu psi c rho rem d) :
    0 < epochRegFbdAgesNorm lam mu psi c rho rem d :=
  saAgesNormOf_pos h.saRateFns hd.nonneg (hd.tip_pos h hr0)

/-- **The law given the taxa and the ages, the origin integrated out, is a probability measure**,
for taxa that can be sampled. -/
theorem isProbabilityMeasure_epochRegFbdAgesLaw (h : EpochRatesNonneg lam mu psi c rho)
    (hr0 : 0 ≤ rem) {d : ι → ℝ} (hd : EpochTaxaSampled mu psi c rho rem d) :
    IsProbabilityMeasure (epochRegFbdAgesLaw lam mu psi c rho rem d) :=
  isProbabilityMeasure_saAgesLawOf h.saRateFns (by
    rw [lintegral_epochRegG_Ioi h hd.sampled le_rfl]; exact ENNReal.ofReal_ne_top)
    (epochRegFbdAgesNorm_pos h hr0 hd)

/-! ### The normalisers -/

/-- **The normaliser given the origin**: `g(T) Ψ'(u(T)) / 2^{n-1}`, for `0 ≤ r ≤ 1`, ages in
`[0, T)` with the nonzero ages distinct, and at least one sample at the present. -/
theorem epochRegSaMeasure_univ_eq_rec (h : EpochRatesNonneg lam mu psi c rho) (hr0 : 0 ≤ rem)
    (hr1 : rem ≤ 1) {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    epochRegSaMeasure lam mu psi c rho rem T d univ
      = ENNReal.ofReal (originAgesRecOf (epochPsi psi c) (epochRegP0 lam mu psi c rho)
          (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho) rho rem T d) :=
  saMeasureOf_univ_eq_rec h.saRateFns h.saClock hr1 (fun _ => h.psi_nonneg _)
    (fun i => epochRegSaTip_nonneg h hr0 hr1 (hd0 i)) hd0 hdT hinj hm

/-- **The normaliser given the root age**: `Ψ''(u(R)) / 2^{n-1}`, for `n ≥ 2`. -/
theorem epochRegSaRootMeasure_univ_eq_rec (h : EpochRatesNonneg lam mu psi c rho) (hr0 : 0 ≤ rem)
    (hr1 : rem ≤ 1) (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < R) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    epochRegSaRootMeasure lam mu psi c rho rem d R univ
      = ENNReal.ofReal (rootAgesRecOf (epochPsi psi c) (epochRegP0 lam mu psi c rho)
          (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho) rho rem R d) :=
  saRootMeasureOf_univ_eq_rec h.saRateFns h.saClock hr1 hn (fun _ => h.psi_nonneg _)
    (fun i => epochRegSaTip_nonneg h hr0 hr1 (hd0 i)) hd0 hdR hinj hm

omit [Nonempty ι] in
/-- The value of the normaliser with the origin integrated out: the sum over the epochs for the
polynomial of the ages, above the oldest age, divided by `2^{n-1}`. -/
noncomputable def epochRegFbdAgesRec (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ)
    (rho rem : ℝ) (d : ι → ℝ) : ℝ :=
  epochRegAgesSum lam mu psi c rho ((fossilAges d).getLastD 0)
    (agesPolyOf (epochPsi psi c) (epochRegP0 lam mu psi c rho) (epochRegG lam mu psi c rho)
      (epochRegU lam mu psi c rho) rho rem (extantNum d) (fossilAges d))
    / 2 ^ (Fintype.card ι - 1)

/-- **The normaliser with the origin integrated out**, for `0 ≤ r ≤ 1`, nonnegative ages with the
nonzero ages distinct, and at least one sample at the present; `ρ > 0`, or serial sampling in some
epoch. -/
theorem epochRegFbdAgesNorm_eq_rec (h : EpochRatesNonneg lam mu psi c rho)
    (hs : EpochSampled psi rho) (hr0 : 0 ≤ rem) (hr1 : rem ≤ 1) {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    epochRegFbdAgesNorm lam mu psi c rho rem d
      = ENNReal.ofReal (epochRegFbdAgesRec lam mu psi c rho rem d) := by
  have hpsi : ∀ i, 0 ≤ epochPsi psi c (d i) := fun _ => h.psi_nonneg _
  have htip := fun i => epochRegSaTip_nonneg h hr0 hr1 (hd0 i)
  have ha0 := getLastD_nonneg _ (fossilAges_nonneg hd0)
  have hint : IntegrableOn (fun T => originAgesRecOf (epochPsi psi c) (epochRegP0 lam mu psi c rho)
      (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho) rho rem T d)
      (Ioi ((fossilAges d).getLastD 0)) :=
    Integrable.div_const (integrableOn_epochRegG_mul_eval h hs _ ha0) _
  have hnn : ∀ T ∈ Ioi ((fossilAges d).getLastD 0), 0 ≤ originAgesRecOf (epochPsi psi c)
      (epochRegP0 lam mu psi c rho) (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho)
      rho rem T d := fun T hT =>
    originAgesRecOf_nonneg h.saRateFns h.saClock hr1 hpsi htip hd0
      (fun i => (le_getLastD_fossilAges hd0 i).trans_lt hT) hinj hm
  have e : ∫ T in Ioi ((fossilAges d).getLastD 0), originAgesRecOf (epochPsi psi c)
      (epochRegP0 lam mu psi c rho) (epochRegG lam mu psi c rho) (epochRegU lam mu psi c rho)
      rho rem T d = epochRegFbdAgesRec lam mu psi c rho rem d := by
    unfold originAgesRecOf epochRegFbdAgesRec
    rw [integral_div, integral_epochRegG_mul_eval_epochRegU h hs _ ha0]
  rw [← e, ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]
  exact saAgesNormOf_eq_lintegral_rec h.saRateFns h.saClock hr1 hpsi htip hd0 hinj hm

/-! ### Positive rates -/

/-- **For positive rates the law given the origin is `epochSaPrior`.** -/
theorem epochRegSaPrior_eq (h : EpochRates lam mu psi c rho) (s : ι → ℝ) :
    epochRegSaPrior lam mu psi c rho rem T s = epochSaPrior lam mu psi c rho rem T s := by
  rw [epochRegSaPrior, epochRegP0_eq_epochP0 h, epochRegG_eq_epochG h]; rfl

/-- **For positive rates the law given the root age is `epochSaRootPrior`.** -/
theorem epochRegSaRootPrior_eq (h : EpochRates lam mu psi c rho) (s : ι → ℝ) (R : ℝ) :
    epochRegSaRootPrior lam mu psi c rho rem s R = epochSaRootPrior lam mu psi c rho rem s R := by
  rw [epochRegSaRootPrior, epochRegP0_eq_epochP0 h, epochRegG_eq_epochG h]; rfl

/-- **For positive rates the law with the origin integrated out is `epochFbdAgesLaw`.** -/
theorem epochRegFbdAgesLaw_eq (h : EpochRates lam mu psi c rho) (d : ι → ℝ) :
    epochRegFbdAgesLaw lam mu psi c rho rem d = epochFbdAgesLaw lam mu psi c rho rem d := by
  rw [epochRegFbdAgesLaw, epochRegP0_eq_epochP0 h, epochRegG_eq_epochG h]; rfl

end Laws

/-! ### One epoch, and the same rates in every epoch -/

section Const

variable [Nonempty ι]

/-- **With the same rates in every epoch the law given the origin is that of one epoch.** -/
theorem epochRegSaPrior_const {l m p : ℝ}
    (h : EpochRatesNonneg (fun _ => l) (fun _ => m) (fun _ => p) c rho) (s : ι → ℝ) :
    epochRegSaPrior (fun _ => l) (fun _ => m) (fun _ => p) c rho rem T s
      = saPriorOf (fun _ => l) (fun _ => p) (regP0 l m p rho) (regG l m p rho) rho rem T s := by
  rw [epochRegSaPrior, epochRegP0_const h, epochRegG_const h]; rfl

/-- **With the same rates in every epoch the law given the root age is that of one epoch.** -/
theorem epochRegSaRootPrior_const {l m p : ℝ}
    (h : EpochRatesNonneg (fun _ => l) (fun _ => m) (fun _ => p) c rho) (s : ι → ℝ) (R : ℝ) :
    epochRegSaRootPrior (fun _ => l) (fun _ => m) (fun _ => p) c rho rem s R
      = saRootPriorOf (fun _ => l) (fun _ => p) (regP0 l m p rho) (regG l m p rho)
          rho rem s R := by
  rw [epochRegSaRootPrior, epochRegP0_const h, epochRegG_const h]; rfl

/-- **With the same rates in every epoch the law with the origin integrated out is that of one
epoch.** -/
theorem epochRegFbdAgesLaw_const {l m p : ℝ}
    (h : EpochRatesNonneg (fun _ => l) (fun _ => m) (fun _ => p) c rho) (d : ι → ℝ) :
    epochRegFbdAgesLaw (fun _ => l) (fun _ => m) (fun _ => p) c rho rem d
      = saAgesLawOf (fun _ => l) (fun _ => p) (regP0 l m p rho) (regG l m p rho) rho rem d := by
  rw [epochRegFbdAgesLaw, epochRegP0_const h, epochRegG_const h]; rfl

/-- **One epoch, given the origin.** -/
theorem epochRegSaPrior_one (lam mu psi : Fin 1 → ℝ) (c : Fin 0 → ℝ) (rho rem T : ℝ) (s : ι → ℝ) :
    epochRegSaPrior lam mu psi c rho rem T s = saPriorOf (fun _ => lam 0) (fun _ => psi 0)
      (regP0 (lam 0) (mu 0) (psi 0) rho) (regG (lam 0) (mu 0) (psi 0) rho) rho rem T s := by
  rw [epochRegSaPrior, epochRegP0_one, epochRegG_one, epochLam_one, epochPsi_one]

/-- **One epoch, given the root age.** -/
theorem epochRegSaRootPrior_one (lam mu psi : Fin 1 → ℝ) (c : Fin 0 → ℝ) (rho rem : ℝ)
    (s : ι → ℝ) (R : ℝ) :
    epochRegSaRootPrior lam mu psi c rho rem s R = saRootPriorOf (fun _ => lam 0)
      (fun _ => psi 0) (regP0 (lam 0) (mu 0) (psi 0) rho) (regG (lam 0) (mu 0) (psi 0) rho)
        rho rem s R := by
  rw [epochRegSaRootPrior, epochRegP0_one, epochRegG_one, epochLam_one, epochPsi_one]

/-- **One epoch, the origin integrated out.** -/
theorem epochRegFbdAgesLaw_one (lam mu psi : Fin 1 → ℝ) (c : Fin 0 → ℝ) (rho rem : ℝ)
    (d : ι → ℝ) :
    epochRegFbdAgesLaw lam mu psi c rho rem d = saAgesLawOf (fun _ => lam 0) (fun _ => psi 0)
      (regP0 (lam 0) (mu 0) (psi 0) rho) (regG (lam 0) (mu 0) (psi 0) rho) rho rem d := by
  rw [epochRegFbdAgesLaw, epochRegP0_one, epochRegG_one, epochLam_one, epochPsi_one]

end Const

/-! ### The oriented tree space -/

namespace OrientedSATree

variable [Nonempty ι] (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho rem T : ℝ)

/-- **The law given the origin, oriented uniformly, has density
`epochRegSaDens ∘ forget / (Z · 2 ^ (n - 1))` against `orientedSARef s`.** -/
theorem orientLaw_epochRegSaPrior {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    orientLaw (epochRegSaPrior lam mu psi c rho rem T s) = (orientedSARef s).withDensity fun o =>
      (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * (epochRegSaDens lam mu psi c rho rem T s (forget o)
        / epochRegSaMeasure lam mu psi c rho rem T s univ) := by
  have hm : Measurable fun p => epochRegSaDens lam mu psi c rho rem T s p
      / epochRegSaMeasure lam mu psi c rho rem T s univ :=
    (measurable_saDensOf (measurable_epochLam lam c) (measurable_epochRegG lam mu psi c rho)
      s).div_const _
  rw [epochRegSaPrior_eq_withDensity, orientLaw_withDensity hs hm]

theorem map_forget_orientLaw_epochRegSaPrior {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    (orientLaw (epochRegSaPrior lam mu psi c rho rem T s)).map forget
      = epochRegSaPrior lam mu psi c rho rem T s := by
  rw [epochRegSaPrior_eq_withDensity]
  exact map_forget_orientLaw_withDensity hs _

/-- **The law given the root age, oriented uniformly, pushes forward to it.** -/
theorem map_forget_orientLaw_epochRegSaRootPrior {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (R : ℝ) :
    (orientLaw (epochRegSaRootPrior lam mu psi c rho rem s R)).map forget
      = epochRegSaRootPrior lam mu psi c rho rem s R := by
  rw [epochRegSaRootPrior_eq_withDensity]
  exact map_forget_orientLaw (withDensity_absolutelyContinuous _ _ (ae_saRootRef_forget hs R))

/-- **The law with the origin integrated out, oriented uniformly, has density
`epochRegFbdAgesDens ∘ forget / (Z · 2 ^ (n - 1))` against `orientedSARef d`.** -/
theorem orientLaw_epochRegFbdAgesLaw {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    orientLaw (epochRegFbdAgesLaw lam mu psi c rho rem d) = (orientedSARef d).withDensity fun o =>
      (2 ^ (Fintype.card ι - 1) : ℝ≥0∞)⁻¹ * ((epochRegFbdAgesNorm lam mu psi c rho rem d)⁻¹ *
        epochRegFbdAgesDens lam mu psi c rho rem d (forget o)) := by
  have hm : Measurable ((epochRegFbdAgesNorm lam mu psi c rho rem d)⁻¹ •
      epochRegFbdAgesDens lam mu psi c rho rem d) :=
    (measurable_saAgesDensOf (measurable_epochLam lam c)
      (measurable_epochRegG lam mu psi c rho) d).const_smul _
  rw [epochRegFbdAgesLaw_eq_withDensity, orientLaw_withDensity hd hm]
  rfl

theorem map_forget_orientLaw_epochRegFbdAgesLaw {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (orientLaw (epochRegFbdAgesLaw lam mu psi c rho rem d)).map forget
      = epochRegFbdAgesLaw lam mu psi c rho rem d := by
  rw [epochRegFbdAgesLaw_eq_withDensity]
  exact map_forget_orientLaw_withDensity hd _

end OrientedSATree

end PhyloLean
