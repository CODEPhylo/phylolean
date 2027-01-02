import PhyloLean.BirthDeath.Forward.EpochFBDGivenAges
import PhyloLean.BirthDeath.Forward.EpochAgesCPP

/-!
# The normaliser of the fossilized birth-death law with rates by epoch, the origin integrated out

The total mass of `epochFbdAgesMeasure` (`EpochFBDGivenAges`), for `n` samples of ages `d`, as a
finite sum. Given the origin `T` the mass is `g(T) Ψ'(u(T)) / 2^{n-1}`, `Ψ = agesPolyOf` the
polynomial of the ages and `u = epochU` (`epochSaMeasure_univ_eq_rec`), so with the origin
integrated out it is

  `2^{-(n-1)} ∫_{T > a} g(T) Ψ'(u(T)) dT`, `a` the oldest age.

**A sum over the epochs.** `u' = λ g`, so where `λ` is constant `g Ψ'(u) = (Ψ ∘ u)' / λ`. With rates
`λ_0, …, λ_k` on the epochs `[t_j, t_{j+1})`, and the part of epoch `j` above `a` from
`max a t_j` to `max a t_{j+1}`,

  `∫_{T > a} g Ψ'(u) = ∑_{j < k} [Ψ(u(max a t_{j+1})) - Ψ(u(max a t_j))] / λ_j`
  `                     + [Ψ(u(∞)) - Ψ(u(max a t_k))] / λ_k`

for every polynomial `Ψ` (`integral_epochG_mul_eval_epochU`). An epoch that ends at or before `a`
contributes `0`. `u(∞) = epochUInf` is the limit of `u` at infinity (`tendsto_epochU`), finite as
`g` is integrable: `v_k + w_k λ_k Ḡ_k(0)`, with the start values and the rates of the oldest epoch.

**One epoch.** The sum is `[Ψ(λ Ḡ(0)) - Ψ(u(a))] / λ`, and `Ψ(u(a)) = 0` as `u(a)` is a root of the
last factor of `Ψ`. This is the value `fbdAgesRec` of the constant-rate law
(`epochFbdAgesRec_one`).

| Object | Meaning |
|---|---|
| `epochUInf` | `u(∞)`, the limit of `epochU` |
| `epochAgesSum … a P` | the sum over the epochs, for the polynomial `P`, above the age `a` |
| `epochFbdAgesRec … d` | `epochAgesSum a Ψ / 2^{n-1}`, `a` the oldest age |

| Theorem | Statement |
|---|---|
| `tendsto_epochU`, `epochU_mem` | `u(t) → u(∞)`, and `0 ≤ u(t) ≤ u(∞)` |
| `integral_epochG_mul_eval_epochU` | **`∫_{T > a} g P'(u)` is the sum over the epochs** |
| `saAgesNormOf_eq_lintegral_rec` | for functions of age: the mass is the integral of its value given the origin, above the oldest age |
| `epochFbdAgesNorm_eq_rec` | **the normaliser is `epochFbdAgesRec`** |
| `agesPolyOf_eval_last` | `Ψ(u(a)) = 0` at the oldest age |
| `epochFbdAgesRec_one` | **one epoch: `fbdAgesRec`** |
-/

open MeasureTheory Set Polynomial Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### The limit of `u` -/

section Sum

variable {k : ℕ}

/-- `u(∞) = ∫₀^∞ λ g`, the limit of `epochU` (`tendsto_epochU`): `v_k + w_k λ_k Ḡ_k(0)`, with the
start values and the rates of the oldest epoch. -/
noncomputable def epochUInf (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho : ℝ) : ℝ :=
  epochUStart lam mu psi c rho (Fin.last k) + epochWt lam mu psi c rho (Fin.last k) *
    (lam (Fin.last k) * bdsGTail (lam (Fin.last k)) (mu (Fin.last k)) (psi (Fin.last k))
      (epochRho lam mu psi c rho (Fin.last k)) 0)

/-- **The sum over the epochs** for the polynomial `P` above the age `a`: each epoch contributes the
increment of `P ∘ u` over its part above `a`, divided by its birth rate; the oldest epoch runs to
`u(∞)`. -/
noncomputable def epochAgesSum (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho a : ℝ)
    (P : ℝ[X]) : ℝ :=
  ∑ i : Fin k, (P.eval (epochU lam mu psi c rho (max a (c i)))
      - P.eval (epochU lam mu psi c rho (max a (epochStart c i.castSucc)))) / lam i.castSucc
    + (P.eval (epochUInf lam mu psi c rho)
      - P.eval (epochU lam mu psi c rho (max a (epochStart c (Fin.last k))))) / lam (Fin.last k)

variable {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho : ℝ}

/-- **`u` tends to `epochUInf`.** -/
theorem tendsto_epochU (h : EpochRates lam mu psi c rho) :
    Tendsto (epochU lam mu psi c rho) atTop (𝓝 (epochUInf lam mu psi c rho)) := by
  have h1 := ((((tendsto_bdsGTail (h.c1_pos (Fin.last k)) (h.c2_gt _)).comp
    (tendsto_atTop_add_const_right atTop (-epochStart c (Fin.last k)) tendsto_id)).const_sub
      (bdsGTail (lam (Fin.last k)) (mu (Fin.last k)) (psi (Fin.last k))
        (epochRho lam mu psi c rho (Fin.last k)) 0)).const_mul (lam (Fin.last k))).const_mul
      (epochWt lam mu psi c rho (Fin.last k)) |>.const_add
      (epochUStart lam mu psi c rho (Fin.last k))
  rw [sub_zero] at h1
  refine h1.congr' ((eventually_ge_atTop (epochStart c (Fin.last k))).mono fun t ht => ?_)
  rw [epochU, epoch_eq_last fun i => (le_epochStart_last h.strictMono i).trans ht]
  rfl

/-- `0 ≤ u(t) ≤ u(∞)` at ages `t ≥ 0`. -/
theorem epochU_mem (h : EpochRates lam mu psi c rho) {t : ℝ} (ht : 0 ≤ t) :
    epochU lam mu psi c rho t ∈ Icc 0 (epochUInf lam mu psi c rho) :=
  ⟨epochU_nonneg h ht, ge_of_tendsto (tendsto_epochU h) ((eventually_ge_atTop t).mono fun _ hs =>
    (strictMonoOn_epochU h).monotoneOn ht (ht.trans hs) hs)⟩

/-! ### The integral over the origin -/

/-- `g P'(u)` is integrable above `a ≥ 0`. -/
theorem integrableOn_epochG_mul_eval (h : EpochRates lam mu psi c rho) (Q : ℝ[X]) {a : ℝ}
    (ha : 0 ≤ a) : IntegrableOn (fun T => epochG lam mu psi c rho T *
      Q.eval (epochU lam mu psi c rho T)) (Ioi a) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ))
    (b := epochUInf lam mu psi c rho)).exists_bound_of_continuousOn Q.continuous.continuousOn
  have := (integrableOn_epochG_Ioi h ha).bdd_mul
    (f := fun x => Q.eval (epochU lam mu psi c rho x)) (c := C)
    (Q.continuous.measurable.comp (measurable_epochU lam mu psi c rho)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      hC _ (epochU_mem h (ha.trans (mem_Ioi.1 hx).le)))
  rw [IntegrableOn]
  simpa only [mul_comm] using this

/-- `(P ∘ u)' / λ_j = g P'(u)` inside epoch `j`. -/
theorem hasDerivAt_eval_epochU (h : EpochRates lam mu psi c rho) (P : ℝ[X]) {t : ℝ} (ht : 0 ≤ t)
    (hct : ∀ i, c i ≠ t) {j : Fin (k + 1)} (hj : epoch c t = j) :
    HasDerivAt (fun T => P.eval (epochU lam mu psi c rho T) / lam j)
      (epochG lam mu psi c rho t * (derivative P).eval (epochU lam mu psi c rho t)) t := by
  have h1 := ((P.hasDerivAt (epochU lam mu psi c rho t)).comp t
    (hasDerivAt_epochU h ht hct)).div_const (lam j)
  refine h1.congr_deriv ?_
  have hl := (h.lam_pos j).ne'
  rw [epochLam, hj]
  field_simp

theorem continuousOn_eval_epochU (h : EpochRates lam mu psi c rho) (P : ℝ[X]) (l : ℝ) :
    ContinuousOn (fun T => P.eval (epochU lam mu psi c rho T) / l) (Ici 0) :=
  (P.continuous.comp_continuousOn (continuousOn_epochU h)).div_const l

/-- The integral over the part of an epoch before the oldest above `a`. -/
theorem integral_epochG_mul_eval_piece (h : EpochRates lam mu psi c rho) (P : ℝ[X]) {a : ℝ}
    (ha : 0 ≤ a) (i : Fin k) :
    ∫ T in max a (epochStart c i.castSucc)..max a (c i),
        epochG lam mu psi c rho T * (derivative P).eval (epochU lam mu psi c rho T)
      = (P.eval (epochU lam mu psi c rho (max a (c i)))
        - P.eval (epochU lam mu psi c rho (max a (epochStart c i.castSucc)))) / lam i.castSucc := by
  have hlt := epochStart_castSucc_lt h.strictMono h.time_pos i
  have hx0 : 0 ≤ max a (epochStart c i.castSucc) := ha.trans (le_max_left _ _)
  have hxy : max a (epochStart c i.castSucc) ≤ max a (c i) := max_le_max le_rfl hlt.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    ((continuousOn_eval_epochU h P (lam i.castSucc)).mono fun x hx => hx0.trans hx.1)
    (fun x hx => ?_) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2
      ((integrableOn_epochG_mul_eval h (derivative P) hx0).mono_set Ioc_subset_Ioi_self)), sub_div]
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
  refine hasDerivAt_eval_epochU h P (ha.trans h1.le) (fun m hm => ?_) hep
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
theorem integral_epochG_mul_eval_last (h : EpochRates lam mu psi c rho) (P : ℝ[X]) {a : ℝ}
    (ha : 0 ≤ a) :
    ∫ T in Ioi (max a (epochStart c (Fin.last k))),
        epochG lam mu psi c rho T * (derivative P).eval (epochU lam mu psi c rho T)
      = (P.eval (epochUInf lam mu psi c rho)
        - P.eval (epochU lam mu psi c rho (max a (epochStart c (Fin.last k)))))
          / lam (Fin.last k) := by
  have hx0 : 0 ≤ max a (epochStart c (Fin.last k)) := ha.trans (le_max_left _ _)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto
    (((continuousOn_eval_epochU h P (lam (Fin.last k))).mono (Ici_subset_Ici.2 hx0)) _ self_mem_Ici)
    (fun x hx => ?_) (integrableOn_epochG_mul_eval h (derivative P) hx0)
    (((P.continuous.tendsto _).comp (tendsto_epochU h)).div_const _), sub_div]
  have h2 : ∀ i, c i < x := fun i => ((le_epochStart_last h.strictMono i).trans
    (le_max_right _ _)).trans_lt hx
  exact hasDerivAt_eval_epochU h P (hx0.trans (mem_Ioi.1 hx).le) (fun i => (h2 i).ne)
    (epoch_eq_last fun i => (h2 i).le)

/-- **The integral over the origin is the sum over the epochs**: for every polynomial `P` and
`a ≥ 0`, `∫_{T > a} g(T) P'(u(T)) dT = epochAgesSum a P`. -/
theorem integral_epochG_mul_eval_epochU (h : EpochRates lam mu psi c rho) (P : ℝ[X]) {a : ℝ}
    (ha : 0 ≤ a) :
    ∫ T in Ioi a, epochG lam mu psi c rho T * (derivative P).eval (epochU lam mu psi c rho T)
      = epochAgesSum lam mu psi c rho a P := by
  set F := fun T => epochG lam mu psi c rho T * (derivative P).eval (epochU lam mu psi c rho T)
  set q : ℕ → ℝ := fun j => max a (if hj : j < k + 1 then epochStart c ⟨j, hj⟩ else 0) with hq
  have hq0 : q 0 = a := by
    simp only [hq, Nat.zero_lt_succ, ↓reduceDIte]
    exact max_eq_left ha
  have hqk : q k = max a (epochStart c (Fin.last k)) := by
    simp only [hq, Nat.lt_succ_self, ↓reduceDIte]; rfl
  have hqge : ∀ j, 0 ≤ q j := fun j => ha.trans (le_max_left _ _)
  have hI : ∀ x y, 0 ≤ x → 0 ≤ y → IntervalIntegrable F volume x y := fun x y hx hy =>
    ⟨(integrableOn_epochG_mul_eval h _ hx).mono_set Ioc_subset_Ioi_self,
      (integrableOn_epochG_mul_eval h _ hy).mono_set Ioc_subset_Ioi_self⟩
  rw [← intervalIntegral.integral_interval_add_Ioi (integrableOn_epochG_mul_eval h _ ha)
      (integrableOn_epochG_mul_eval h _ (hqge k)), hqk, integral_epochG_mul_eval_last h P ha,
    ← hqk, ← hq0, ← intervalIntegral.sum_integral_adjacent_intervals
      fun j _ => hI _ _ (hqge j) (hqge (j + 1)), Finset.sum_range, hq0, hqk, epochAgesSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_epochG_mul_eval_piece h P ha i]
  have e1 : q i = max a (epochStart c i.castSucc) := by
    simp only [hq, i.2.trans (Nat.lt_succ_self k), ↓reduceDIte]; rfl
  have e2 : q (i + 1) = max a (c i) := by
    simp only [hq, Nat.succ_lt_succ i.2, ↓reduceDIte]; rfl
  rw [e1, e2]

end Sum

/-! ### The mass above the oldest age, for functions of age -/

section Generic

variable {lamF psiF p0 g u : ℝ → ℝ} {rho rem : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The recursion's value given the origin is nonnegative above the oldest age. -/
theorem originAgesRecOf_nonneg (h : SARateFns lamF g) (hu : SAClock lamF g u) (hr : rem ≤ 1)
    {T : ℝ} {d : ι → ℝ} (hpsi : ∀ i, 0 ≤ psiF (d i))
    (htip : ∀ i, 0 ≤ saTipOf psiF p0 g rho rem (d i)) (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    0 ≤ originAgesRecOf psiF p0 g u rho rem T d := by
  have hT0 : 0 ≤ T := (hd0 (Classical.arbitrary ι)).trans (hdT _).le
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 := ⟨Fintype.card ι - 1, by
    have := Fintype.card_pos (α := ι); omega⟩
  have key : ∀ N, N = n + 1 → ∀ (e : Fin N ≃ ι) (b : Fin N → Bool),
      0 ≤ (cppWOf psiF p0 g u rho rem (List.ofFn fun k => (d (e k), b k))).eval (u T) := by
    rintro N rfl e b
    exact cppWOf_eval_nonneg (hu.monotoneOn h) _
      (fun k => cppItemOf_nonneg hr (hpsi _) (htip _) _) (fun k => hd0 _) (fun k => (hdT _).le)
  unfold originAgesRecOf
  rw [← cppSumOf_eq_derivative_agesPolyOf_fossilAges hu.zero hd0 hinj hm, cppSumOf,
    eval_finsetSum]
  refine div_nonneg (mul_nonneg (h.g_pos T hT0).le (Finset.sum_nonneg fun e _ => ?_))
    (by positivity)
  rw [eval_finsetSum]
  exact Finset.sum_nonneg fun b _ => key _ hn e b

/-- The origins above the ages are those at or above the oldest age, with a sample at the
present. -/
theorem mem_originsAbove_iff {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hm : 1 ≤ extantNum d) (T : ℝ) :
    T ∈ originsAbove d ↔ (fossilAges d).getLastD 0 ≤ T := by
  obtain ⟨i0, hi0⟩ : ∃ i, d i = 0 := by
    have : (Finset.univ.filter fun i => d i = 0).Nonempty := by
      rw [← Finset.card_pos]; exact hm
    obtain ⟨i, hi⟩ := this
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  simp only [originsAbove, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
    forall_const]
  constructor
  · intro h
    rcases getLastD_fossilAges_eq (d := d) with h0 | ⟨j, hj⟩
    · rw [h0, ← hi0]; exact (h i0).2
    · rw [← hj]; exact (h j).2
  · intro h i; exact ⟨hd0 i, (le_getLastD_fossilAges hd0 i).trans h⟩

/-- **The mass with the origin integrated out is the integral, above the oldest age, of the
recursion's value given the origin**, for functions of age with `u = ∫ λ g`. -/
theorem saAgesNormOf_eq_lintegral_rec (h : SARateFns lamF g) (hu : SAClock lamF g u) (hr : rem ≤ 1)
    {d : ι → ℝ} (hpsi : ∀ i, 0 ≤ psiF (d i))
    (htip : ∀ i, 0 ≤ saTipOf psiF p0 g rho rem (d i)) (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    saAgesNormOf lamF psiF p0 g rho rem d = ∫⁻ T in Ioi ((fossilAges d).getLastD 0),
      ENNReal.ofReal (originAgesRecOf psiF p0 g u rho rem T d) := by
  set a := (fossilAges d).getLastD 0
  have ha0 : 0 ≤ a := getLastD_nonneg _ (fossilAges_nonneg hd0)
  rw [saAgesNormOf_eq h.measurable_lam h.measurable_g, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ T ∂(volume : Measure ℝ), T ≠ a := by rw [ae_iff]; simp
  filter_upwards [hne] with T hT
  rcases lt_or_gt_of_ne hT with hlt | hgt
  · rw [indicator_of_notMem (show T ∉ Ioi a from not_lt.2 hlt.le)]
    by_cases h0 : T ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h0, indicator_of_notMem
        (fun h' => absurd ((mem_originsAbove_iff hd0 hm T).1 h') (not_le.2 hlt))]
    · rw [indicator_of_notMem h0]
  · rw [indicator_of_mem (show T ∈ Ioi a from hgt),
      indicator_of_mem (show T ∈ Ioi (0 : ℝ) from ha0.trans_lt hgt),
      indicator_of_mem ((mem_originsAbove_iff hd0 hm T).2 (le_of_lt hgt))]
    exact saMeasureOf_univ_eq_rec h hu hr hpsi htip hd0
      (fun i => (le_getLastD_fossilAges hd0 i).trans_lt hgt) hinj hm

/-- `Ψ(u(a)) = 0` at the oldest age `a`, with a sample at the present. -/
theorem agesPolyOf_eval_last (hu0 : u 0 = 0) {m : ℕ} (hm : 1 ≤ m) (L : List ℝ) :
    (agesPolyOf psiF p0 g u rho rem m L).eval (u (L.getLastD 0)) = 0 := by
  induction L using List.reverseRecOn with
  | nil =>
    simp only [List.getLastD_nil, hu0, agesPolyOf, List.foldl_nil, eval_mul, eval_C, eval_pow,
      eval_X]
    rw [zero_pow (by omega), mul_zero]
  | append_singleton L s _ =>
    rw [List.getLastD_concat, agesPolyOf_append]
    simp [agesStepOf]

end Generic

/-! ### Rates constant within epochs -/

section Epoch

variable {k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The value of the normaliser with rates by epoch, the origin integrated out**: the sum over the
epochs for the polynomial `Ψ` of the ages, above the oldest age, divided by `2^{n-1}`. -/
noncomputable def epochFbdAgesRec (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (rho rem : ℝ)
    (d : ι → ℝ) : ℝ :=
  epochAgesSum lam mu psi c rho ((fossilAges d).getLastD 0)
    (agesPolyOf (epochPsi psi c) (epochP0 lam mu psi c rho) (epochG lam mu psi c rho)
      (epochU lam mu psi c rho) rho rem (extantNum d) (fossilAges d)) / 2 ^ (Fintype.card ι - 1)

variable {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ} {rho rem : ℝ}

variable [Nonempty ι]

/-- **The integral over the origin of the normaliser's value given the origin is the sum over the
epochs.** -/
theorem integral_epochOriginAgesRec (h : EpochRates lam mu psi c rho) {d : ι → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) :
    ∫ T in Ioi ((fossilAges d).getLastD 0), epochOriginAgesRec lam mu psi c rho rem T d
      = epochFbdAgesRec lam mu psi c rho rem d := by
  unfold epochOriginAgesRec originAgesRecOf epochFbdAgesRec
  rw [integral_div, integral_epochG_mul_eval_epochU h _
    (getLastD_nonneg _ (fossilAges_nonneg hd0))]

/-- **The normaliser of the fossilized birth-death law with rates constant within epochs, given the
taxa and the ages, the origin integrated out**: the sum over the epochs
`2^{-(n-1)} ∑_j [Ψ(u(max a t_{j+1})) - Ψ(u(max a t_j))] / λ_j`, `a` the oldest age and the last term
to `u(∞)`, for `0 ≤ r ≤ 1`, nonnegative ages with the nonzero (fossil) ages distinct, and at least
one sample at the present. -/
theorem epochFbdAgesNorm_eq_rec (h : EpochRates lam mu psi c rho) (hr0 : 0 ≤ rem)
    (hr1 : rem ≤ 1) {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    epochFbdAgesNorm lam mu psi c rho rem d
      = ENNReal.ofReal (epochFbdAgesRec lam mu psi c rho rem d) := by
  have hpsi : ∀ i, 0 ≤ epochPsi psi c (d i) := fun _ => (h.psi_pos _).le
  have htip := fun i => epochSaTip_nonneg h hr0 (hd0 i)
  have ha0 := getLastD_nonneg _ (fossilAges_nonneg hd0)
  have hint : IntegrableOn (fun T => epochOriginAgesRec lam mu psi c rho rem T d)
      (Ioi ((fossilAges d).getLastD 0)) :=
    Integrable.div_const (integrableOn_epochG_mul_eval h _ ha0) _
  have hnn : ∀ T ∈ Ioi ((fossilAges d).getLastD 0),
      0 ≤ epochOriginAgesRec lam mu psi c rho rem T d := fun T hT =>
    originAgesRecOf_nonneg h.saRateFns h.saClock hr1 hpsi htip hd0
      (fun i => (le_getLastD_fossilAges hd0 i).trans_lt hT) hinj hm
  rw [← integral_epochOriginAgesRec h hd0, ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]
  exact saAgesNormOf_eq_lintegral_rec h.saRateFns h.saClock hr1 hpsi htip hd0 hinj hm

/-- With one epoch `u(∞) = λ Ḡ(0)`. -/
theorem epochUInf_one (lam mu psi : Fin 1 → ℝ) (c : Fin 0 → ℝ) (rho : ℝ) :
    epochUInf lam mu psi c rho = lam 0 * bdsGTail (lam 0) (mu 0) (psi 0) rho 0 := by
  have e : Fin.last 0 = 0 := rfl
  rw [epochUInf, e, epochUStart_zero, epochWt_zero, epochRho_zero, zero_add, one_mul]

/-- **With one epoch the value is that of the constant-rate law**, `Ψ(λ Ḡ(0)) / (λ 2^{n-1})`, for
nonnegative ages and a sample at the present. -/
theorem epochFbdAgesRec_one (lam mu psi : Fin 1 → ℝ) (c : Fin 0 → ℝ) (rho rem : ℝ) {d : ι → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hm : 1 ≤ extantNum d) :
    epochFbdAgesRec lam mu psi c rho rem d
      = fbdAgesRec (lam 0) (mu 0) (psi 0) rho rem d := by
  have e : Fin.last 0 = 0 := rfl
  have ha0 := getLastD_nonneg _ (fossilAges_nonneg hd0)
  rw [epochFbdAgesRec, epochAgesSum, epochUInf_one, epochP0_one, epochG_one, epochU_one,
    epochPsi_one, agesPolyOf_const, e, epochStart_zero, max_eq_left ha0, agesPoly_eval_last hm,
    fbdAgesRec]
  simp [div_div]

end Epoch

end PhyloLean
