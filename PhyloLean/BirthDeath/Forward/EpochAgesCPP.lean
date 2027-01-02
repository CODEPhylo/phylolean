import PhyloLean.BirthDeath.Forward.EpochAgesRec
import PhyloLean.BirthDeath.Forward.FossilAgesCPP

/-!
# The normaliser of the fossilized birth-death law for rates that depend on the age

The total mass of the fossilized birth-death measure on sampled-ancestor trees, given the sampling
ages `d` and the origin `T` or the root age `R`, for a birth rate `λ`, a sampling rate `ψ` and
functions `p₀`, `g` of the age (`saMeasureOf`, `saRootMeasureOf`). With `u(t) = ∫₀ᵗ λ g` and the
polynomial `Ψ = agesPolyOf m (fossilAges d)` of `EpochAgesRec`, for `n` samples of which `m ≥ 1` are
at the present, and distinct fossil ages,

  `saMeasureOf T d univ = g(T) Ψ'(u(T)) / 2^{n-1}`, `saRootMeasureOf d R univ = Ψ''(u(R)) / 2^{n-1}`

(`saMeasureOf_univ_eq_rec`, `saRootMeasureOf_univ_eq_rec`). With rates constant within epochs, where
`u = epochU`, these are the total masses of `epochSaMeasure` and `epochSaRootMeasure`
(`epochSaMeasure_univ_eq_rec`, `epochSaRootMeasure_univ_eq_rec`), and so the normalisers of the
priors `epochSaPrior` and `epochSaRootPrior`.

**What is used of the functions.** `SARateFns lamF g`; `SAClock lamF g u`, which says that
`u(0) = 0` and `∫_a^b λ g = u(b) - u(a)`; and that the factors of the samples are nonnegative at
their ages. No relation between `p₀`, `g` and the rates is used. `ρ` may be `0`, and then both sides
are `0`.

**The proof** is that of `FossilAgesCPP`, whose lemmas on the reference measures, which contain no
rates, are used: the mass is a sum over the planar orderings of the samples, each ordering a product
of one integral per gap, and a free gap above the age `L` integrates to `u(T) - u(L)`
(`SAClock.lintegral_Ioo`).

The normaliser with the origin integrated out is not here. For constant `λ` the integral
`∫ g(T) Ψ'(u(T)) dT` is a value of `Ψ` divided by `λ`; for rates by epoch it is a sum of such
values over the epochs (`BirthDeath/Forward/EpochFBDAgesNorm.lean`).

| Object | Meaning |
|---|---|
| `SAClock lamF g u` | `u(0) = 0` and `∫_a^b λ g = u(b) - u(a)` for `0 ≤ a ≤ b` |
| `cppPhiOf`, `cppKOf` | the factor of one gap; the density on the gaps, given the origin |
| `rootFactorOf T R` | `g(T) λ(R) g(R)` for `0 < R < T` |
| `cppKRootOf` | the density on the gaps with the root gap pinned at `R` |
| `epochOriginAgesRec`, `epochRootAgesRec` | the recursion's values with rates by epoch |

| Theorem | Statement |
|---|---|
| `SAClock.monotoneOn`, `SAClock.lintegral_Ioo` | `u` is increasing; the integral over a free gap |
| `cpp_pointwiseOf`, `cpp_pointwise_rootOf` | the integrand at one order of the gaps |
| `lintegral_cppKOf`, `lintegral_cppKRootOf` | the integral for one ordering is its weight |
| `saMeasureOf_univ_eq_cppSumOf` | `2^{n-1}` times the mass given the origin is `g(T) S(u(T))` |
| `saRootMeasureOf_univ_eq_cppSumOf` | `2^{n-1}` times the mass given the root age is `S'(u(R))` |
| `saMeasureOf_univ_eq_rec` | **the mass given the origin is `g(T) Ψ'(u(T)) / 2^{n-1}`** |
| `saRootMeasureOf_univ_eq_rec` | **the mass given the root age is `Ψ''(u(R)) / 2^{n-1}`** |
| `epochSaMeasure_univ_eq_rec` | **rates by epoch, given the origin** |
| `epochSaRootMeasure_univ_eq_rec` | **rates by epoch, given the root age**, `n ≥ 2` |
| `fbdOriginAgesNorm_eq_rec_of_generic` | constant rates: `fbdOriginAgesNorm_eq_rec` again |
| `fbdRootAgesNorm_eq_rec_of_generic` | constant rates: `fbdRootAgesNorm_eq_rec` again |
-/

open MeasureTheory Set Polynomial
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lamF psiF p0 g u : ℝ → ℝ} {rho rem : ℝ}

/-! ### The time change -/

/-- `u` is the integral of `λ g` from the present: `u(0) = 0` and `∫_a^b λ g = u(b) - u(a)` for
`0 ≤ a ≤ b`. -/
structure SAClock (lamF g u : ℝ → ℝ) : Prop where
  zero : u 0 = 0
  integral : ∀ a b, 0 ≤ a → a ≤ b → ∫ t in a..b, lamF t * g t = u b - u a

/-- `u` is increasing at ages `≥ 0`. -/
theorem SAClock.monotoneOn (hu : SAClock lamF g u) (h : SARateFns lamF g) :
    MonotoneOn u (Ici 0) := by
  intro a ha b _ hab
  rw [← sub_nonneg, ← hu.integral a b ha hab]
  exact intervalIntegral.integral_nonneg hab fun x hx =>
    (mul_pos (h.lam_pos x (le_trans ha hx.1)) (h.g_pos x (le_trans ha hx.1))).le

/-- **A free gap**: `∫_{(L, T)} λ g = u(T) - u(L)`, for `0 ≤ L ≤ T`. -/
theorem SAClock.lintegral_Ioo (hu : SAClock lamF g u) (h : SARateFns lamF g) {L T : ℝ}
    (hL : 0 ≤ L) (hLT : L ≤ T) :
    ∫⁻ t in Ioo L T, ENNReal.ofReal (lamF t * g t) = ENNReal.ofReal (u T - u L) := by
  obtain ⟨K, hK⟩ := h.exists_bound T
  have hpos : ∀ t ∈ Ioc L T, 0 ≤ lamF t * g t := fun t ht =>
    (mul_pos (h.lam_pos t (hL.trans ht.1.le)) (h.g_pos t (hL.trans ht.1.le))).le
  have hint : IntegrableOn (fun t => lamF t * g t) (Ioc L T) := by
    refine Measure.integrableOn_of_bounded (M := K) measure_Ioc_lt_top.ne
      (h.measurable_lam.mul h.measurable_g).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    rw [Real.norm_of_nonneg (hpos t ht)]
    exact hK t ⟨hL.trans ht.1.le, ht.2⟩
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc hpos), ← intervalIntegral.integral_of_le hLT,
    hu.integral L T hL hLT]

/-! ### Factors -/

/-- The factor of a sample is nonnegative, of either kind, when `ψ` and the factor of a tip are
nonnegative at its age and `r ≤ 1`. -/
theorem cppItemOf_nonneg (hr : rem ≤ 1) {a : ℝ} (hpsi : 0 ≤ psiF a)
    (htip : 0 ≤ saTipOf psiF p0 g rho rem a) (b : Bool) :
    0 ≤ cppItemOf psiF p0 g rho rem (a, b) := by
  unfold cppItemOf
  split_ifs
  · exact mul_nonneg hpsi (by linarith)
  · exact htip

/-- The weight of an ordering of `n + 1` samples: the samples, the gaps, and the last sample not a
sampled ancestor. -/
theorem cppWOf_ofFn {n : ℕ} (G : Fin (n + 1) → ℝ × Bool) :
    cppWOf psiF p0 g u rho rem (List.ofFn G)
      = (∏ i, C (cppItemOf psiF p0 g rho rem (G i))) *
          (∏ k : Fin n, cppGapOf u (G k.castSucc) (G k.succ)) *
          (if (G (Fin.last n)).2 then 0 else 1) := by
  induction n with
  | zero =>
    simp only [List.ofFn_succ, List.ofFn_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, Fin.last_zero]
    rw [cppWOf]
    split_ifs <;> simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    rw [cppWOf_cons_cons]
    have := ih (fun i => G i.succ)
    rw [List.ofFn_succ] at this
    rw [this]
    simp only [Fin.prod_univ_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_last,
      Fin.succ_castSucc]
    ring

/-! ### The gaps by position -/

section Planar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable (lamF g) in
open Classical in
/-- The factor of the gap at position `k` at height `t`: for a gap pinned by a sampled ancestor,
`1` when the ancestor is in the past and its right neighbour younger; for a free gap the density
`λ g` above both neighbours and below the origin. -/
noncomputable def cppPhiOf (T : ℝ) (d : ι → ℝ) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) (k : Fin (Fintype.card ι - 1)) (t : ℝ) : ℝ≥0∞ :=
  if e k.castSucc ∈ A then (if d (e k.succ) < t ∧ 0 < t ∧ t < T then 1 else 0)
  else (Ioo (max (d (e k.castSucc)) (d (e k.succ))) T).indicator
    (fun t => ENNReal.ofReal (lamF t * g t)) t

variable (lamF psiF p0 g rho rem) in
open Classical in
/-- The density on the gaps by position, for the labelling `e` and the ancestors `A`. -/
noncomputable def cppKOf (T : ℝ) (d : ι → ℝ) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι)
    (z : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  saTaxaOf psiF p0 g rho rem d A * ENNReal.ofReal (g T) *
    ((if e (Fin.last _) ∈ A then 0 else 1) * ∏ k, cppPhiOf lamF g T d e A k (z k))

theorem measurable_cppPhiOf (h : SARateFns lamF g) (T : ℝ) (d : ι → ℝ)
    (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) (k : Fin (Fintype.card ι - 1)) :
    Measurable (cppPhiOf lamF g T d e A k) := by
  unfold cppPhiOf
  split_ifs
  · exact Measurable.ite (measurableSet_Ioi.inter (measurableSet_Ioi.inter measurableSet_Iio) :
      MeasurableSet (Ioi (d (e k.succ)) ∩ (Ioi 0 ∩ Iio T))) measurable_const measurable_const
  · exact (ENNReal.measurable_ofReal.comp (h.measurable_lam.mul h.measurable_g)).indicator
      measurableSet_Ioo

theorem measurable_cppKOf (h : SARateFns lamF g) (T : ℝ) (d : ι → ℝ)
    (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) : Measurable (cppKOf lamF psiF p0 g rho rem T d e A) :=
  measurable_const.mul (measurable_const.mul (Finset.measurable_prod _ fun k _ =>
    (measurable_cppPhiOf h T d e A k).comp (measurable_pi_apply k)))

/-- **One gap**: the neighbour conditions, the origin, and the density of a free gap give the factor
of the gap, away from ties, given that a sampled ancestor on the right is below. -/
theorem cpp_factorOf {T : ℝ} {d : ι → ℝ} (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) (k : Fin (Fintype.card ι - 1)) {t : ℝ} (ht : 0 < t)
    (hpin : e k.castSucc ∈ A → t = d (e k.castSucc))
    (hfree : e k.castSucc ∉ A → ∀ i, t ≠ d i ∧ t ≠ d i - 1)
    (hsucc : e k.succ ∈ A → d (e k.succ) < t) :
    (if saTimes d A (e k.castSucc) ≤ t ∧ saTimes d A (e k.succ) ≤ t then (1 : ℝ≥0∞) else 0) *
        (if t < T then 1 else 0) *
        (if e k.castSucc ∈ A then 1 else ENNReal.ofReal (lamF t * g t))
      = cppPhiOf lamF g T d e A k t := by
  have hne : e k.succ ≠ e k.castSucc := fun h => by
    have := congrArg Fin.val (e.injective h); simp at this
  unfold cppPhiOf
  by_cases ha : e k.castSucc ∈ A
  · have hta := hpin ha
    have hT : t < T := hta ▸ hdT _
    simp only [ha, ↓reduceIte, mul_one, hT, ht, and_true]
    have h1 : saTimes d A (e k.castSucc) ≤ t := by
      simp only [saTimes, ha, ↓reduceIte]; linarith
    by_cases hb : e k.succ ∈ A
    · have hbt := hsucc hb
      have h2 : saTimes d A (e k.succ) ≤ t := by simp only [saTimes, hb, ↓reduceIte]; linarith
      simp [h1, h2, hbt]
    · have hbne : d (e k.succ) ≠ t := fun h =>
        hne (hinj _ _ (h.trans hta) (by rw [h]; exact ht.ne'))
      have e2 : saTimes d A (e k.succ) = d (e k.succ) := by simp [saTimes, hb]
      simp only [h1, e2, true_and]
      by_cases hlt : d (e k.succ) < t
      · simp [hlt, hlt.le]
      · have hle : ¬ d (e k.succ) ≤ t := fun h => hlt (lt_of_le_of_ne h hbne)
        simp [hlt, hle]
  · have hft := hfree ha
    have e1 : saTimes d A (e k.castSucc) = d (e k.castSucc) := by simp [saTimes, ha]
    simp only [ha, ↓reduceIte, e1]
    have hiff : (d (e k.castSucc) ≤ t ∧ saTimes d A (e k.succ) ≤ t) ↔
        max (d (e k.castSucc)) (d (e k.succ)) < t := by
      rw [max_lt_iff]
      have hA1 : d (e k.castSucc) ≤ t ↔ d (e k.castSucc) < t :=
        ⟨fun h => lt_of_le_of_ne h (hft _).1.symm, le_of_lt⟩
      by_cases hb : e k.succ ∈ A
      · have hbt := hsucc hb
        simp only [saTimes, hb, ↓reduceIte]; rw [hA1]
        constructor
        · rintro ⟨h1, -⟩; exact ⟨h1, hbt⟩
        · rintro ⟨h1, -⟩; exact ⟨h1, by linarith⟩
      · simp only [saTimes, hb, ↓reduceIte]; rw [hA1]
        exact and_congr Iff.rfl ⟨fun h => lt_of_le_of_ne h (hft _).1.symm, le_of_lt⟩
    by_cases hm : max (d (e k.castSucc)) (d (e k.succ)) < t
    · by_cases hT : t < T
      · rw [indicator_of_mem (show t ∈ Ioo _ T from ⟨hm, hT⟩)]
        simp [hiff.2 hm, hT]
      · rw [indicator_of_notMem (fun h : t ∈ Ioo _ T => hT h.2)]
        simp [hT]
    · rw [indicator_of_notMem (fun h : t ∈ Ioo _ T => hm h.1)]
      have hn : ¬ (d (e k.castSucc) ≤ t ∧ saTimes d A (e k.succ) ≤ t) := fun h => hm (hiff.1 h)
      simp only [hn, ↓reduceIte, zero_mul]

open PointProcess in
open Classical in
/-- **The integrand at one order of the gaps**: for the labelling `e`, the ancestors `A` and the
order `σ` of the gaps, with the gap heights `z` by position (pinned at the ancestors' ages, the
free ones away from ties), the integrand of `saMeasureOf` at the ranked tree of `(e, σ)`, when every
ancestor is a left child, is the density `cppKOf` when `z` is in the order `σ`, and `0`
otherwise. -/
theorem cpp_pointwiseOf {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) (σ : Equiv.Perm (Fin (Fintype.card ι - 1)))
    (z : Fin (Fintype.card ι - 1) → ℝ)
    (hg1 : ∀ k, e k.castSucc ∈ A → z k = d (e k.castSucc))
    (hg2 : ∀ k, e k.castSucc ∉ A → ∀ i, z k ≠ d i ∧ z k ≠ d i - 1) :
    (if OrientedRankedTree.AncLeft (e, σ) A then
        (validHeights (saTimes d A) (OrientedRankedTree.rankedOfPair (e, σ))).indicator 1
            (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z) *
          (saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g T A
            (OrientedRankedTree.rankedOfPair (e, σ)) (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z))
      else 0)
      = if OrderedAs σ z then cppKOf lamF psiF p0 g rho rem T d e A z else 0 := by
  set x := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι - 1) => ℝ) σ z with hx
  have hxz : ∀ k, x (σ k) = z k := fun k => by
    rw [hx, piCongrLeft_apply_eq, Equiv.symm_apply_apply]
  set τ := OrientedRankedTree.rankedOfPair (e, σ) with hτ
  by_cases hO : OrderedAs σ z
  swap
  · have hns : ¬ StrictMono x := fun h => hO ((orderedAs_iff_strictMono σ z).2 h)
    have h0 : saHeightsOf lamF g T A τ x = 0 := by
      unfold saHeightsOf
      exact indicator_of_notMem (fun hmem : x ∈ {x : Fin (Fintype.card ι - 1) → ℝ |
        ∀ j, x j < T} ∩ posIncr (Fintype.card ι - 1) => hns hmem.2.1) _
    simp [hO, h0]
  have hxs : StrictMono x := (orderedAs_iff_strictMono σ z).1 hO
  simp only [hO, ↓reduceIte]
  by_cases hA : OrientedRankedTree.AncLeft (e, σ) A
  swap
  · -- an ancestor is a right child: the density vanishes
    simp only [hA, ↓reduceIte]
    simp only [OrientedRankedTree.AncLeft, not_forall, not_exists] at hA
    obtain ⟨i, hiA, hi⟩ := hA
    unfold cppKOf
    by_cases hin : (i : ℕ) < Fintype.card ι - 1
    · obtain ⟨hi0, hlt⟩ := hi hin
      obtain ⟨j, hj⟩ : ∃ j : Fin (Fintype.card ι - 1), j = ⟨i, hin⟩ := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k : Fin (Fintype.card ι - 1),
          k = ⟨i - 1, lt_of_le_of_lt (Nat.sub_le _ _) hin⟩ := ⟨_, rfl⟩
      have hjc : j.castSucc = i := Fin.ext (by rw [hj]; rfl)
      have hks : k.succ = i := Fin.ext (by rw [hk]; simp; omega)
      have hzj : z j = d (e i) := by rw [hg1 j (hjc ▸ hiA), hjc]
      have hkj : z k < z j := by
        rw [hk, hj]
        refine (hO _ _).2 (lt_of_le_of_ne (not_lt.1 hlt) fun h => ?_)
        have := congrArg Fin.val (σ.injective h)
        simp only at this; omega
      have hφ : cppPhiOf lamF g T d e A k (z k) = 0 := by
        unfold cppPhiOf
        split_ifs with h1 h2
        · exact absurd h2.1 (by rw [hks, ← hzj]; exact not_lt.2 hkj.le)
        · rfl
        · refine indicator_of_notMem (fun hm => ?_) _
          have := (max_lt_iff.1 hm.1).2
          rw [hks, ← hzj] at this
          exact absurd hkj (not_lt.2 this.le)
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hφ]; simp
    · have hil : i = Fin.last _ := Fin.ext (by have := i.isLt; simp; omega)
      rw [hil] at hiA
      simp [hiA]
  simp only [hA, ↓reduceIte]
  -- every ancestor is a left child
  have hpar : ∀ i : Fin (Fintype.card ι - 1 + 1), e i ∈ A →
      ∃ hi : (i : ℕ) < Fintype.card ι - 1, parentRank τ (e i) = (σ ⟨i, hi⟩ : ℕ) := by
    intro i hi
    obtain ⟨hi', h0⟩ := hA i hi
    exact ⟨hi', OrientedRankedTree.parentRank_rankedOfPair (e, σ) hi' h0⟩
  have himage : ∀ k : Fin (Fintype.card ι - 1),
      ((σ k : ℕ) ∈ A.image (parentRank τ)) ↔ e k.castSucc ∈ A := by
    intro k
    constructor
    · intro hk
      obtain ⟨a, ha, he⟩ := Finset.mem_image.1 hk
      obtain ⟨hi, hpi⟩ := hpar (e.symm a) (by simpa using ha)
      rw [Equiv.apply_symm_apply] at hpi
      have h1 : σ ⟨(e.symm a : ℕ), hi⟩ = σ k := Fin.ext (by rw [← hpi, he])
      have h2 : e.symm a = k.castSucc := Fin.ext (by
        have := congrArg Fin.val (σ.injective h1); simpa using this)
      rw [← h2, Equiv.apply_symm_apply]; exact ha
    · intro hk
      obtain ⟨hi, hpi⟩ := hpar _ hk
      exact Finset.mem_image.2 ⟨_, hk, by rw [hpi]; rfl⟩
  have hlast : e (Fin.last _) ∉ A := fun h => by
    obtain ⟨hi, -⟩ := hA _ h; simp at hi
  -- the ancestor on the right of a gap is below it
  have hsucc : ∀ k : Fin (Fintype.card ι - 1), e k.succ ∈ A → d (e k.succ) < z k := by
    intro k hk
    obtain ⟨hi, h0⟩ := hA _ hk
    have hlt := h0 (by simp)
    set j : Fin (Fintype.card ι - 1) := ⟨k.succ, hi⟩
    have hjc : j.castSucc = k.succ := Fin.ext rfl
    have hk' : (⟨(k.succ : ℕ) - 1, by omega⟩ : Fin (Fintype.card ι - 1)) = k := Fin.ext (by simp)
    rw [hk'] at hlt
    rw [← hjc, ← hg1 j (hjc ▸ hk)]
    exact (hO j k).2 hlt
  unfold cppKOf
  simp only [hlast, ↓reduceIte, one_mul]
  by_cases hpos : ∀ k, 0 < z k
  swap
  · push Not at hpos
    obtain ⟨k, hk⟩ := hpos
    have h0 : saHeightsOf lamF g T A τ x = 0 := by
      unfold saHeightsOf
      exact indicator_of_notMem (fun hmem : x ∈ {x : Fin (Fintype.card ι - 1) → ℝ |
        ∀ j, x j < T} ∩ posIncr (Fintype.card ι - 1) =>
          absurd (hmem.2.2 (σ k)) (by rw [hxz]; exact not_lt.2 hk)) _
    have hφ : cppPhiOf lamF g T d e A k (z k) = 0 := by
      unfold cppPhiOf
      split_ifs with h1 h2
      · exact absurd h2.2.1 (not_lt.2 hk)
      · rfl
      · refine indicator_of_notMem (fun hm => ?_) _
        have := (max_lt_iff.1 hm.1).1
        linarith [hd0 (e k.castSucc)]
    rw [h0, Finset.prod_eq_zero (Finset.mem_univ k) hφ]; simp
  -- validity is the neighbour conditions
  have hties : ∀ k : Fin (Fintype.card ι - 1),
      saTimes d A (e k.castSucc) ≠ z k ∧ saTimes d A (e k.succ) ≠ z k := by
    intro k
    by_cases ha : e k.castSucc ∈ A
    · have hza := hg1 k ha
      refine ⟨by simp only [saTimes, ha, ↓reduceIte]; linarith, ?_⟩
      by_cases hb : e k.succ ∈ A
      · have := hsucc k hb
        simp only [saTimes, hb, ↓reduceIte]; linarith
      · simp only [saTimes, hb, ↓reduceIte]
        intro h
        have hne : e k.succ ≠ e k.castSucc := fun h' => by
          have := congrArg Fin.val (e.injective h'); simp at this
        exact hne (hinj _ _ (h.trans hza) (by rw [h]; exact (hpos k).ne'))
    · have := hg2 k ha
      constructor
      · simp only [saTimes, ha, ↓reduceIte]; exact (this _).1.symm
      · simp only [saTimes]; split_ifs
        · exact (this _).2.symm
        · exact (this _).1.symm
  have hval : x ∈ validHeights (saTimes d A) τ ↔ ∀ k : Fin (Fintype.card ι - 1),
      saTimes d A (e k.castSucc) ≤ z k ∧ saTimes d A (e k.succ) ≤ z k := by
    have hw : ∀ j (hj : j < Fintype.card ι - 1),
        (planarOf (saTimes d A) e (x ∘ σ)).tipH j = saTimes d A (e (⟨j, hj⟩ : Fin _).castSucc) ∧
        (planarOf (saTimes d A) e (x ∘ σ)).tipH (j + 1) = saTimes d A (e (⟨j, hj⟩ : Fin _).succ) ∧
        (planarOf (saTimes d A) e (x ∘ σ)).gapH j = z ⟨j, hj⟩ := by
      intro j hj
      refine ⟨by rw [tipH_planarOf _ e _ (by omega)]; rfl,
        by rw [tipH_planarOf _ e _ (by omega)]; rfl,
        by rw [gapH_planarOf _ e _ hj, Function.comp_apply, hxz]⟩
    rw [← nbr_planarOf_iff (saTimes d A) (e, σ) hxs (fun j hj => by
      obtain ⟨h1, h2, h3⟩ := hw j hj
      simp only at h1 h2 h3 ⊢
      rw [h1, h2, h3]; exact hties ⟨j, hj⟩)]
    constructor
    · intro h k
      obtain ⟨h1, h2, h3⟩ := hw k k.isLt
      have := h k k.isLt
      simp only at h1 h2 h3 this
      rw [h1, h2, h3] at this; exact this
    · intro h j hj
      obtain ⟨h1, h2, h3⟩ := hw j hj
      simp only at h1 h2 h3 ⊢
      rw [h1, h2, h3]; exact h ⟨j, hj⟩
  -- the factors
  have hH : saHeightsOf lamF g T A τ x
      = (if ∀ k, z k < T then 1 else 0) * (ENNReal.ofReal (g T) *
          ∏ k, if e k.castSucc ∈ A then 1 else ENNReal.ofReal (lamF (z k) * g (z k))) := by
    have hprod : (∏ j : Fin (Fintype.card ι - 1), if (j : ℕ) ∈ A.image (parentRank τ) then 1
        else ENNReal.ofReal (lamF (x j) * g (x j)))
        = ∏ k, if e k.castSucc ∈ A then 1 else ENNReal.ofReal (lamF (z k) * g (z k)) := by
      rw [← Equiv.prod_comp σ]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [himage, hxz]
    unfold saHeightsOf
    by_cases hT : ∀ k, z k < T
    · rw [indicator_of_mem (show x ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩
          posIncr (Fintype.card ι - 1)
            from ⟨fun j => by
              rw [← σ.apply_symm_apply j, hxz]; exact hT _,
            hxs, fun j => by rw [← σ.apply_symm_apply j, hxz]; exact hpos _⟩)]
      rw [hprod]
      simp [hT]
    · rw [indicator_of_notMem (fun hm : x ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩
          posIncr (Fintype.card ι - 1) => hT fun k => by rw [← hxz]; exact hm.1 _)]
      simp [hT]
  rw [hH]
  have hV : (validHeights (saTimes d A) τ).indicator
      (1 : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞) x
      = ∏ k : Fin (Fintype.card ι - 1),
          if saTimes d A (e k.castSucc) ≤ z k ∧ saTimes d A (e k.succ) ≤ z k then 1 else 0 := by
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, forall_const]
    by_cases hv : x ∈ validHeights (saTimes d A) τ
    · rw [indicator_of_mem hv]; simp [hval.1 hv]
    · have := mt hval.2 hv
      rw [indicator_of_notMem hv]; simp [this]
  have hT' : (if ∀ k, z k < T then (1 : ℝ≥0∞) else 0) = ∏ k, if z k < T then 1 else 0 := by
    rw [Finset.prod_boole]; simp
  rw [hV, hT']
  have hfac : ∀ k, cppPhiOf lamF g T d e A k (z k)
      = (if saTimes d A (e k.castSucc) ≤ z k ∧ saTimes d A (e k.succ) ≤ z k then 1 else 0) *
        (if z k < T then 1 else 0) *
        (if e k.castSucc ∈ A then 1 else ENNReal.ofReal (lamF (z k) * g (z k))) :=
    fun k => (cpp_factorOf hdT hinj e A k (hpos k) (hg1 k) (hg2 k) (hsucc k)).symm
  simp_rw [hfac, Finset.prod_mul_distrib]
  ring

theorem cppPhiOf_eq_zero_of_nonpos {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι) (k : Fin (Fintype.card ι - 1)) {t : ℝ}
    (ht : t ≤ 0) : cppPhiOf lamF g T d e A k t = 0 := by
  unfold cppPhiOf
  split_ifs with h1 h2
  · exact absurd h2.2.1 (not_lt.2 ht)
  · rfl
  · refine indicator_of_notMem (fun hm => ?_) _
    have := (max_lt_iff.1 hm.1).1
    linarith [hd0 (e k.castSucc)]

open Classical in
/-- **Exactly one order**: almost everywhere, the sum over the orders of the gaps of the density
in that order is the density. -/
theorem ae_sum_orderedAs_cppKOf {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) :
    ∀ᵐ z ∂cppRef d e A, (∑ σ : Equiv.Perm (Fin (Fintype.card ι - 1)),
      if PointProcess.OrderedAs σ z then cppKOf lamF psiF p0 g rho rem T d e A z else 0)
        = cppKOf lamF psiF p0 g rho rem T d e A z := by
  filter_upwards [ae_cppRef d e A] with z ⟨hg1, hg2, hg3⟩
  by_cases hK : cppKOf lamF psiF p0 g rho rem T d e A z = 0
  · rw [hK]; simp
  have hpos : ∀ k, 0 < z k := by
    intro k
    by_contra hk
    refine hK ?_
    unfold cppKOf
    rw [Finset.prod_eq_zero (Finset.mem_univ k)
      (cppPhiOf_eq_zero_of_nonpos hd0 e A k (not_lt.1 hk))]
    simp
  have hzinj : Function.Injective z := by
    intro k l hkl
    by_contra hne
    by_cases hk : e k.castSucc ∈ A
    · by_cases hl : e l.castSucc ∈ A
      · have h1 := hg1 k hk
        have h2 := hg1 l hl
        have := hinj _ _ (h1.symm.trans (hkl.trans h2)) (by rw [← h1]; exact (hpos k).ne')
        exact hne (Fin.castSucc_injective _ (e.injective this))
      · exact hg3 l k (Ne.symm hne) hl hkl.symm
    · exact hg3 k l hne hk hkl
  obtain ⟨σ, hσ⟩ := PointProcess.exists_orderedAs hzinj
  rw [Finset.sum_eq_single σ (fun τ _ hτ => by
    have : ¬ PointProcess.OrderedAs τ z := fun h => hτ (PointProcess.orderedAs_unique h hσ)
    simp only [this, ↓reduceIte]) (by simp)]
  simp [hσ]

theorem cppGapOf_eval_nonneg (hu : MonotoneOn u (Ici 0)) {T : ℝ} {x y : ℝ × Bool} (hx : 0 ≤ x.1)
    (hxT : x.1 ≤ T) (hyT : y.1 ≤ T) :
    0 ≤ (cppGapOf u x y).eval (u T) := by
  unfold cppGapOf
  split_ifs
  · simp
  · simp
  · simp only [eval_sub, eval_X, eval_C, sub_nonneg]
    exact hu (hx.trans (le_max_left _ _)) (hx.trans hxT) (max_le hxT hyT)

/-- The weight of an ordering at the origin is nonnegative. -/
theorem cppWOf_eval_nonneg (hu : MonotoneOn u (Ici 0))
    {T : ℝ} {n : ℕ} (G : Fin (n + 1) → ℝ × Bool)
    (hi : ∀ k, 0 ≤ cppItemOf psiF p0 g rho rem (G k)) (h0 : ∀ k, 0 ≤ (G k).1)
    (hT : ∀ k, (G k).1 ≤ T) :
    0 ≤ (cppWOf psiF p0 g u rho rem (List.ofFn G)).eval (u T) := by
  rw [cppWOf_ofFn, eval_mul, eval_mul, eval_prod, eval_prod]
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => ?_)
    (Finset.prod_nonneg fun k _ => cppGapOf_eval_nonneg hu (h0 _) (hT _) (hT _))) ?_
  · rw [eval_C]; exact hi i
  · split_ifs <;> simp

/-- **The integral of one gap**: pinned, `1` when the ancestor is in the past and its right
neighbour younger; free, `u(T) - u(max)`. -/
theorem lintegral_cppPhiOf (h : SARateFns lamF g) (hu : SAClock lamF g u)
    {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i, d i < T) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι)
    (k : Fin (Fintype.card ι - 1)) :
    ∫⁻ t, cppPhiOf lamF g T d e A k t ∂cppCoord d e A k
      = ENNReal.ofReal ((cppGapOf u (d (e k.castSucc), decide (e k.castSucc ∈ A))
          (d (e k.succ), decide (e k.succ ∈ A))).eval (u T)) := by
  classical
  by_cases ha : e k.castSucc ∈ A
  · have hc : cppCoord d e A k = Measure.dirac (d (e k.castSucc)) := by simp [cppCoord, ha]
    rw [hc, lintegral_dirac]
    have hT := hdT (e k.castSucc)
    simp only [cppPhiOf, ha, ↓reduceIte, cppGapOf, decide_true, hT, and_true]
    split_ifs <;> simp
  · have hc : cppCoord d e A k = volume := by simp [cppCoord, ha]
    rw [hc]
    simp only [cppPhiOf, ha, ↓reduceIte, cppGapOf, decide_false, Bool.false_eq_true]
    rw [lintegral_indicator measurableSet_Ioo,
      hu.lintegral_Ioo h ((hd0 _).trans (le_max_left _ _))
        (max_le (hdT _).le (hdT _).le)]
    simp

/-- **The density integrates to the weight of the ordering**: `2^|A| ∫ cppKOf = g(T) W(u(T))`, for
the ordering of the samples by `e` with the ancestors `A`. -/
theorem lintegral_cppKOf (h : SARateFns lamF g) (hu : SAClock lamF g u)
    {T : ℝ} {d : ι → ℝ}
    (hf : ∀ i b, 0 ≤ cppItemOf psiF p0 g rho rem (d i, b)) (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι) :
    2 ^ A.card * ∫⁻ z, cppKOf lamF psiF p0 g rho rem T d e A z ∂cppRef d e A
      = ENNReal.ofReal (g T * (cppWOf psiF p0 g u rho rem
          (List.ofFn fun k => (d (e k), decide (e k ∈ A)))).eval (u T)) := by
  classical
  have hT0 : 0 ≤ T := (hd0 (e 0)).trans (hdT _).le
  set G : Fin (Fintype.card ι - 1 + 1) → ℝ × Bool := fun k => (d (e k), decide (e k ∈ A)) with hG
  have hitem : ∀ i, 0 ≤ cppItemOf psiF p0 g rho rem (G i) := fun i => hf _ _
  have hgap : ∀ k : Fin (Fintype.card ι - 1),
      0 ≤ (cppGapOf u (G k.castSucc) (G k.succ)).eval (u T) :=
    fun k => cppGapOf_eval_nonneg (hu.monotoneOn h) (hd0 _) (hdT _).le (hdT _).le
  have hg : 0 ≤ g T := (h.g_pos _ hT0).le
  -- the left side
  have hmP : Measurable fun z : Fin (Fintype.card ι - 1) → ℝ =>
      ∏ k, cppPhiOf lamF g T d e A k (z k) :=
    Finset.measurable_prod _ fun k _ =>
      (measurable_cppPhiOf h T d e A k).comp (measurable_pi_apply k)
  unfold cppKOf
  rw [lintegral_const_mul _ (hmP.const_mul _), lintegral_const_mul _ hmP, cppRef,
    lintegral_pi_prod_fintype (cppCoord d e A) _ (fun k => measurable_cppPhiOf h T d e A k)]
  simp_rw [lintegral_cppPhiOf h hu hd0 hdT e A]
  have htaxa : 2 ^ A.card * saTaxaOf psiF p0 g rho rem d A
      = ∏ i, ENNReal.ofReal (cppItemOf psiF p0 g rho rem (G i)) := by
    have h2 : (2 : ℝ≥0∞) ^ A.card = ∏ i, if i ∈ A then 2 else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [h2, saTaxaOf, ← Finset.prod_mul_distrib, ← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [hG, cppItemOf]
    by_cases hk : e k ∈ A
    · simp only [hk, ↓reduceIte, decide_true]
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    · simp [hk]
  rw [cppWOf_ofFn, eval_mul, eval_mul, eval_prod, eval_prod]
  simp only [eval_C]
  have hlast : ((if (G (Fin.last _)).2 then (0 : ℝ[X]) else 1).eval (u T))
      = if e (Fin.last _) ∈ A then 0 else 1 := by
    simp only [hG, decide_eq_true_eq]; split_ifs <;> simp
  rw [hlast, ENNReal.ofReal_mul hg, ENNReal.ofReal_mul (mul_nonneg
      (Finset.prod_nonneg fun i _ => hitem i) (Finset.prod_nonneg fun k _ => hgap k)),
    ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hitem i),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hitem i),
    ENNReal.ofReal_prod_of_nonneg (fun k _ => hgap k), ← htaxa]
  have hl' : ENNReal.ofReal (if e (Fin.last _) ∈ A then 0 else 1)
      = if e (Fin.last _) ∈ A then 0 else 1 := by split_ifs <;> simp
  rw [hl']
  ring

open Classical in
/-- **The orders of the gaps**: for the labelling `e` and the ancestors `A`, the sum over the orders
`σ` of the gaps in which every ancestor is a left child of the integral at the ranked tree of
`(e, σ)` is the integral of `cppKOf`. -/
theorem sum_ancLeft_lintegralOf (h : SARateFns lamF g) {T : ℝ} {d : ι → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) :
    (∑ σ : Equiv.Perm (Fin (Fintype.card ι - 1)), if OrientedRankedTree.AncLeft (e, σ) A then
        ∫⁻ x, (validHeights (saTimes d A) (OrientedRankedTree.rankedOfPair (e, σ))).indicator 1 x *
          (saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g T A
            (OrientedRankedTree.rankedOfPair (e, σ)) x)
          ∂saHeightMeasure d A (OrientedRankedTree.rankedOfPair (e, σ))
      else 0)
      = ∫⁻ z, cppKOf lamF psiF p0 g rho rem T d e A z ∂cppRef d e A := by
  have h1 : ∀ σ : Equiv.Perm (Fin (Fintype.card ι - 1)),
      (if OrientedRankedTree.AncLeft (e, σ) A then
        ∫⁻ x, (validHeights (saTimes d A) (OrientedRankedTree.rankedOfPair (e, σ))).indicator 1 x *
          (saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g T A
            (OrientedRankedTree.rankedOfPair (e, σ)) x)
          ∂saHeightMeasure d A (OrientedRankedTree.rankedOfPair (e, σ))
      else 0)
        = ∫⁻ z, (if PointProcess.OrderedAs σ z then
            cppKOf lamF psiF p0 g rho rem T d e A z else 0)
          ∂cppRef d e A := by
    intro σ
    have h2 : (if OrientedRankedTree.AncLeft (e, σ) A then
        ∫⁻ x, (validHeights (saTimes d A) (OrientedRankedTree.rankedOfPair (e, σ))).indicator 1 x *
          (saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g T A
            (OrientedRankedTree.rankedOfPair (e, σ)) x)
          ∂saHeightMeasure d A (OrientedRankedTree.rankedOfPair (e, σ))
      else 0) = ∫⁻ z, (if OrientedRankedTree.AncLeft (e, σ) A then
        (validHeights (saTimes d A) (OrientedRankedTree.rankedOfPair (e, σ))).indicator 1
            (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z) *
          (saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g T A
            (OrientedRankedTree.rankedOfPair (e, σ)) (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z))
      else 0) ∂cppRef d e A := by
      split_ifs with h
      · exact lintegral_saHeightMeasure_eq_cppRef d e A σ h _
      · simp
    rw [h2]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_cppRef d e A] with z hz
    exact cpp_pointwiseOf hd0 hdT hinj e A σ z hz.1 hz.2.1
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, ← lintegral_finsetSum _ fun σ _ =>
    Measurable.ite (PointProcess.measurableSet_orderedAs σ) (measurable_cppKOf h T d e A)
      measurable_const]
  exact lintegral_congr_ae (ae_sum_orderedAs_cppKOf hd0 hinj e A)

open Classical in
/-- The total mass given the origin, ancestor set by ancestor set and ranked tree by ranked tree. -/
theorem saMeasureOf_univ_eq_sum (h : SARateFns lamF g) (T : ℝ) (d : ι → ℝ) :
    saMeasureOf lamF psiF p0 g rho rem T d univ
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
          ∫⁻ x, (validHeights (saTimes d A) τ.1).indicator 1 x *
            (saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g T A τ.1 x) ∂saHeightMeasure d A τ.1
        else 0 := by
  rw [saMeasureOf_univ h.measurable_lam h.measurable_g]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [saFiberOf_apply h.measurable_lam h.measurable_g d A MeasurableSet.univ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs
  · rw [Set.preimage_univ, Set.inter_univ, ← lintegral_indicator (measurableSet_validHeights _ _)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ validHeights (saTimes d A) τ.1
    · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  · rfl

open Classical in
/-- **The mass is the sum over the planar orderings**: `2^{n-1} Z_T(d) = g(T) S(u(T))`, with `S`
the sum over the labellings and the kinds of the samples (`cppSumOf`), for ages in `[0, T)` with the
nonzero ones distinct. -/
theorem saMeasureOf_univ_eq_cppSumOf (h : SARateFns lamF g) (hu : SAClock lamF g u) {T : ℝ}
    {d : ι → ℝ}
    (hf : ∀ i b, 0 ≤ cppItemOf psiF p0 g rho rem (d i, b))
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) :
    2 ^ (Fintype.card ι - 1) * saMeasureOf lamF psiF p0 g rho rem T d univ
      = ENNReal.ofReal (g T *
          (cppSumOf psiF p0 g u rho rem (Fintype.card ι - 1 + 1) d).eval (u T)) := by
  have hT0 : 0 ≤ T := (hd0 (Classical.arbitrary ι)).trans (hdT _).le
  have hg : 0 ≤ g T := (h.g_pos _ hT0).le
  have hn : Fintype.card ι = Fintype.card ι - 1 + 1 := by
    have := Fintype.card_pos (α := ι); omega
  rw [saMeasureOf_univ_eq_sum h, Finset.mul_sum]
  have hA : ∀ A : Finset ι, (2 : ℝ≥0∞) ^ (Fintype.card ι - 1) *
      (∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
        ∫⁻ x, (validHeights (saTimes d A) τ.1).indicator 1 x *
          (saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g T A τ.1 x)
          ∂saHeightMeasure d A τ.1 else 0)
      = ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι, ENNReal.ofReal (g T *
          (cppWOf psiF p0 g u rho rem (List.ofFn fun k => (d (e k), decide (e k ∈ A)))).eval
            (u T)) := by
    intro A
    have key := OrientedRankedTree.sum_rankedOfPair_ancLeft hn A (fun τ =>
      ∫⁻ x, (validHeights (saTimes d A) τ).indicator 1 x *
        (saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g T A τ x) ∂saHeightMeasure d A τ)
    calc (2 : ℝ≥0∞) ^ (Fintype.card ι - 1) *
          (∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
            ∫⁻ x, (validHeights (saTimes d A) τ.1).indicator 1 x *
              (saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g T A τ.1 x)
              ∂saHeightMeasure d A τ.1 else 0)
        = 2 ^ A.card * (∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
            2 ^ (Fintype.card ι - 1 - A.card) •
              ∫⁻ x, (validHeights (saTimes d A) τ.1).indicator 1 x *
              (saTaxaOf psiF p0 g rho rem d A * saHeightsOf lamF g T A τ.1 x)
              ∂saHeightMeasure d A τ.1 else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          split_ifs with h
          · rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_add,
              Nat.add_sub_cancel' (card_le_of_fitsAncestors h)]
          · simp
      _ = _ := by
          rw [← key, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [sum_ancLeft_lintegralOf h hd0 hdT hinj e A, lintegral_cppKOf h hu hf hd0 hdT e A]
  rw [Finset.sum_congr rfl fun A _ => hA A, Finset.sum_comm]
  have hnn : ∀ (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (b : Fin (Fintype.card ι - 1 + 1) → Bool),
      0 ≤ g T *
        (cppWOf psiF p0 g u rho rem (List.ofFn fun k => (d (e k), b k))).eval (u T) :=
    fun e b => mul_nonneg hg (cppWOf_eval_nonneg (hu.monotoneOn h) _ (fun k => hf _ _)
      (fun k => hd0 _) (fun k => (hdT _).le))
  have hsumA : ∀ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
      (∑ A : Finset ι, ENNReal.ofReal (g T *
          (cppWOf psiF p0 g u rho rem (List.ofFn fun k => (d (e k), decide (e k ∈ A)))).eval
            (u T)))
        = ENNReal.ofReal (∑ b : Fin (Fintype.card ι - 1 + 1) → Bool, g T *
          (cppWOf psiF p0 g u rho rem (List.ofFn fun k => (d (e k), b k))).eval
            (u T)) := by
    intro e
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => hnn e b]
    exact Fintype.sum_equiv (ancEquiv e) _ _ fun A => rfl
  rw [Finset.sum_congr rfl fun e _ => hsumA e,
    ← ENNReal.ofReal_sum_of_nonneg fun e _ => Finset.sum_nonneg fun b _ => hnn e b]
  congr 1
  rw [cppSumOf, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_finsetSum, Finset.mul_sum]

end Planar

/-! ### The root age -/

section Root

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The factor `g(T) λ(R) g(R)` of an origin at `T` and a branching root at `R`, for `0 < R < T`. -/
noncomputable def rootFactorOf (lamF g : ℝ → ℝ) (T R : ℝ) : ℝ≥0∞ :=
  (Ioo 0 T).indicator (fun R => ENNReal.ofReal (g T) * ENNReal.ofReal (lamF R * g R)) R

/-- The factor of the origin and the root times the density below the root is the density of the
heights with the origin at `T`, when the root is not the parent of an ancestor. -/
theorem rootFactorOf_mul_saRootHOf (hn : 2 ≤ Fintype.card ι) (T : ℝ) (A : Finset ι)
    (τ : RankedTree ι) (hne : Fintype.card ι - 2 ∉ A.image (parentRank τ)) (R : ℝ)
    (y : Fin (Fintype.card ι - 2) → ℝ) :
    rootFactorOf lamF g T R * saRootHOf lamF g A τ (rootHeights R y)
      = saHeightsOf lamF g T A τ (rootHeights R y) := by
  have ht : Fintype.card ι - 2 < Fintype.card ι - 1 := by omega
  have htop : rootHeights R y ⟨Fintype.card ι - 2, ht⟩ = R := by simp [rootHeights]
  unfold saHeightsOf saRootHOf
  by_cases hx : rootHeights R y ∈ posIncr (Fintype.card ι - 1)
  · obtain ⟨hR, hP, hyR⟩ := (rootHeights_mem_posIncr_iff hn).1 hx
    by_cases hRT : R < T
    · have hxT : ∀ j, rootHeights R y j < T := by
        intro j
        unfold rootHeights
        split_ifs
        · exact (hyR _).trans hRT
        · exact hRT
      rw [indicator_of_mem hx, indicator_of_mem
        (show rootHeights R y ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _
          from ⟨hxT, hx⟩), rootFactorOf, indicator_of_mem (show R ∈ Ioo 0 T from ⟨hR, hRT⟩),
        prod_split_top (by omega : Fintype.card ι - 1 = Fintype.card ι - 2 + 1)]
      simp only [hne, ↓reduceIte, htop, lowerHeights]
      ring
    · rw [rootFactorOf, indicator_of_notMem (show R ∉ Ioo 0 T from fun h => hRT h.2), zero_mul,
        indicator_of_notMem
        (s := {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _)
        fun h => hRT (htop ▸ h.1 _)]
  · rw [indicator_of_notMem hx, mul_zero, indicator_of_notMem
      (s := {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩ posIncr _) fun h => hx h.2]

/-- **The derivative of the weight of an ordering** is the sum over its free gaps of the weight
without that gap. -/
theorem eval_derivative_cppWOf_ofFn {n : ℕ} (G : Fin (n + 1) → ℝ × Bool) (y : ℝ) :
    (derivative (cppWOf psiF p0 g u rho rem (List.ofFn G))).eval y
      = ∑ k0 : Fin n, (∏ i, cppItemOf psiF p0 g rho rem (G i)) *
          (∏ k ∈ Finset.univ.erase k0, (cppGapOf u (G k.castSucc) (G k.succ)).eval y) *
          (if (G k0.castSucc).2 then 0 else 1) * (if (G (Fin.last n)).2 then 0 else 1) := by
  have hC : (∏ i, C (cppItemOf psiF p0 g rho rem (G i)))
      = C (∏ i, cppItemOf psiF p0 g rho rem (G i)) :=
    (map_prod C _ _).symm
  have hL : (if (G (Fin.last n)).2 then (0 : ℝ[X]) else 1)
      = C (if (G (Fin.last n)).2 then 0 else 1) := by split_ifs <;> simp
  have hg : ∀ k : Fin n, derivative (cppGapOf u (G k.castSucc) (G k.succ))
      = C (if (G k.castSucc).2 then 0 else 1) := by
    intro k; unfold cppGapOf; split_ifs <;> simp
  rw [cppWOf_ofFn, hC, hL, mul_comm, ← mul_assoc, ← C_mul, derivative_C_mul, derivative_prod_finset]
  simp only [hg, eval_mul, eval_C, eval_finsetSum, eval_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k0 _ => ?_
  ring

theorem eval_derivative_cppWOf_nonneg (hu : MonotoneOn u (Ici 0)) {R : ℝ} {n : ℕ}
    (G : Fin (n + 1) → ℝ × Bool)
    (hi : ∀ k, 0 ≤ cppItemOf psiF p0 g rho rem (G k)) (h0 : ∀ k, 0 ≤ (G k).1)
    (hR : ∀ k, (G k).1 ≤ R) :
    0 ≤ (derivative (cppWOf psiF p0 g u rho rem (List.ofFn G))).eval (u R) := by
  rw [eval_derivative_cppWOf_ofFn]
  refine Finset.sum_nonneg fun k0 _ => mul_nonneg (mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun i _ => hi i)
    (Finset.prod_nonneg fun k _ => cppGapOf_eval_nonneg hu (h0 _) (hR _) (hR _))) ?_) ?_
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

variable (lamF psiF p0 g rho rem) in
open Classical in
/-- The density on the gaps by position with the root at position `k0`: the gaps below the root
`R`, the root gap carrying no factor. -/
noncomputable def cppKRootOf (R : ℝ) (d : ι → ℝ) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) (k0 : Fin (Fintype.card ι - 1)) (z : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  saTaxaOf psiF p0 g rho rem d A * ((if e (Fin.last _) ∈ A then 0 else 1) *
    ∏ k, if k = k0 then 1 else cppPhiOf lamF g R d e A k (z k))

/-- **The density with the root pinned integrates to the weight of the ordering without the root
gap.** -/
theorem lintegral_cppKRootOf (h : SARateFns lamF g) (hu : SAClock lamF g u)
    {R : ℝ} {d : ι → ℝ}
    (hf : ∀ i b, 0 ≤ cppItemOf psiF p0 g rho rem (d i, b)) (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < R)
    (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι) (k0 : Fin (Fintype.card ι - 1)) :
    2 ^ A.card * ∫⁻ z, cppKRootOf lamF psiF p0 g rho rem R d e A k0 z ∂cppRefRoot R d e A k0
      = ENNReal.ofReal ((∏ i, cppItemOf psiF p0 g rho rem (d (e i), decide (e i ∈ A))) *
          (∏ k ∈ Finset.univ.erase k0, (cppGapOf u (d (e k.castSucc),
            decide (e k.castSucc ∈ A)) (d (e k.succ), decide (e k.succ ∈ A))).eval
              (u R)) *
          (if decide (e (Fin.last _) ∈ A) then 0 else 1)) := by
  classical
  set f : Fin (Fintype.card ι - 1) → ℝ → ℝ≥0∞ := fun k =>
    if k = k0 then fun _ => 1 else cppPhiOf lamF g R d e A k with hfd
  have hfm : ∀ k, Measurable (f k) := fun k => by
    simp only [hfd]; split_ifs
    · exact measurable_const
    · exact measurable_cppPhiOf h R d e A k
  have hK : ∀ z, cppKRootOf lamF psiF p0 g rho rem R d e A k0 z
      = saTaxaOf psiF p0 g rho rem d A *
        ((if e (Fin.last _) ∈ A then 0 else 1) * ∏ k, f k (z k)) := by
    intro z
    unfold cppKRootOf
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [hfd]; split_ifs <;> rfl
  have hmP : Measurable fun z : Fin (Fintype.card ι - 1) → ℝ => ∏ k, f k (z k) :=
    Finset.measurable_prod _ fun k _ => (hfm k).comp (measurable_pi_apply k)
  simp_rw [hK]
  rw [lintegral_const_mul _ (hmP.const_mul _), lintegral_const_mul _ hmP, cppRefRoot,
    lintegral_pi_prod_fintype _ f hfm]
  have hint : ∀ k, ∫⁻ t, f k t ∂Function.update (cppCoord d e A) k0 (Measure.dirac R) k
      = if k = k0 then 1 else ENNReal.ofReal ((cppGapOf u (d (e k.castSucc),
          decide (e k.castSucc ∈ A)) (d (e k.succ), decide (e k.succ ∈ A))).eval
            (u R)) := by
    intro k
    by_cases hk : k = k0
    · subst hk; simp [hfd]
    · simp only [hfd, hk, ↓reduceIte, Function.update_of_ne hk]
      exact lintegral_cppPhiOf h hu hd0 hdR e A k
  simp_rw [hint]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k0)]
  simp only [↓reduceIte, one_mul]
  rw [Finset.prod_congr rfl fun k hk => (ite_eq_right_iff.2 fun h =>
    absurd h (Finset.ne_of_mem_erase hk) :
      (if k = k0 then (1 : ℝ≥0∞) else ENNReal.ofReal ((cppGapOf u (d (e k.castSucc),
        decide (e k.castSucc ∈ A)) (d (e k.succ), decide (e k.succ ∈ A))).eval
          (u R))) = _)]
  have hitem : ∀ i, 0 ≤ cppItemOf psiF p0 g rho rem (d (e i), decide (e i ∈ A)) :=
    fun i => hf _ _
  have hgap : ∀ k : Fin (Fintype.card ι - 1), 0 ≤ (cppGapOf u (d (e k.castSucc),
      decide (e k.castSucc ∈ A)) (d (e k.succ), decide (e k.succ ∈ A))).eval
        (u R) :=
    fun k => cppGapOf_eval_nonneg (hu.monotoneOn h) (hd0 _) (hdR _).le (hdR _).le
  have htaxa : 2 ^ A.card * saTaxaOf psiF p0 g rho rem d A
      = ∏ i, ENNReal.ofReal (cppItemOf psiF p0 g rho rem (d (e i), decide (e i ∈ A))) := by
    have h2 : (2 : ℝ≥0∞) ^ A.card = ∏ i, if i ∈ A then 2 else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [h2, saTaxaOf, ← Finset.prod_mul_distrib, ← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [cppItemOf]
    by_cases hk : e k ∈ A
    · simp only [hk, ↓reduceIte, decide_true]
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    · simp [hk]
  rw [ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun i _ => hitem i)
      (Finset.prod_nonneg fun k _ => hgap k)),
    ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hitem i),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hitem i),
    ENNReal.ofReal_prod_of_nonneg (fun k _ => hgap k), ← htaxa]
  have hl' : ENNReal.ofReal (if decide (e (Fin.last _) ∈ A) = true then 0 else 1)
      = if e (Fin.last _) ∈ A then 0 else 1 := by split_ifs <;> simp_all
  rw [hl']
  ring

theorem cppPhiOf_of_lt {T R : ℝ} {d : ι → ℝ} (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι)
    (k : Fin (Fintype.card ι - 1)) {t : ℝ} (ht : t < R) (hRT : R ≤ T) :
    cppPhiOf lamF g T d e A k t = cppPhiOf lamF g R d e A k t := by
  unfold cppPhiOf
  split_ifs with h1 h2 h3 h3
  · rfl
  · exact absurd ⟨h2.1, h2.2.1, ht⟩ h3
  · exact absurd ⟨h3.1, h3.2.1, h3.2.2.trans_le hRT⟩ h2
  · rfl
  · by_cases hm : max (d (e k.castSucc)) (d (e k.succ)) < t
    · rw [indicator_of_mem (show t ∈ Ioo _ T from ⟨hm, ht.trans_le hRT⟩),
        indicator_of_mem (show t ∈ Ioo _ R from ⟨hm, ht⟩)]
    · rw [indicator_of_notMem (fun h : t ∈ Ioo _ T => hm h.1),
        indicator_of_notMem (fun h : t ∈ Ioo _ R => hm h.1)]

theorem cppPhiOf_of_le {R : ℝ} {d : ι → ℝ} (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι)
    (k : Fin (Fintype.card ι - 1)) {t : ℝ} (ht : R ≤ t) :
    cppPhiOf lamF g R d e A k t = 0 := by
  unfold cppPhiOf
  split_ifs with h1 h2
  · exact absurd h2.2.2 (not_lt.2 ht)
  · rfl
  · exact indicator_of_notMem (fun h : t ∈ Ioo _ R => absurd h.2 (not_lt.2 ht)) _

open PointProcess in
open Classical in
/-- **The integrand below the root at one order of the gaps**: times the factor `g(T) λ g(R)` of
the origin `T = R + 1` and the root, the density of `saRootMeasureOf` at the ranked tree of `(e, σ)`
is the density `cppKOf` with origin `T` when `z` is in the order `σ`, for the root gap at `R` and
the root not the parent of an ancestor. -/
theorem cpp_pointwise_rootOf (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < R) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι)
    (σ : Equiv.Perm (Fin (Fintype.card ι - 1))) (z : Fin (Fintype.card ι - 1) → ℝ)
    (hk0 : e (σ.symm (rootRank hn)).castSucc ∉ A) (hzR : z (σ.symm (rootRank hn)) = R)
    (hg1 : ∀ k, e k.castSucc ∈ A → z k = d (e k.castSucc))
    (hg2 : ∀ k, e k.castSucc ∉ A → ∀ i, z k ≠ d i ∧ z k ≠ d i - 1) :
    rootFactorOf lamF g (R + 1) R *
        (if OrientedRankedTree.AncLeft (e, σ) A then
          saRootDensOf lamF psiF p0 g rho rem d A (OrientedRankedTree.rankedOfPair (e, σ)) R
            (lowerHeights (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z)) else 0)
      = if OrderedAs σ z then cppKOf lamF psiF p0 g rho rem (R + 1) d e A z else 0 := by
  have hdT : ∀ i, d i < R + 1 := fun i => (hdR i).trans (by linarith)
  have hcp := cpp_pointwiseOf (lamF := lamF) (psiF := psiF) (p0 := p0) (g := g) (rho := rho)
    (rem := rem)    hd0 hdT hinj e A σ z hg1 hg2
  set x := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι - 1) => ℝ) σ z with hx
  set τ := OrientedRankedTree.rankedOfPair (e, σ)
  by_cases hA : OrientedRankedTree.AncLeft (e, σ) A
  swap
  · simp only [hA, ↓reduceIte, mul_zero] at hcp ⊢
    exact hcp
  simp only [hA, ↓reduceIte] at hcp ⊢
  rw [← hcp]
  have hxz : ∀ k, x (σ k) = z k := fun k => by
    rw [hx, piCongrLeft_apply_eq, Equiv.symm_apply_apply]
  have hxtop : x (rootRank hn) = R := by
    rw [← σ.apply_symm_apply (rootRank hn), hxz, hzR]
  have hroot : rootHeights R (lowerHeights x) = x := by
    funext j
    unfold rootHeights lowerHeights
    split_ifs with h
    · rfl
    · have : j = rootRank hn := Fin.ext (by simp only [rootRank]; have := j.isLt; omega)
      rw [this, hxtop]
  have hne : Fintype.card ι - 2 ∉ A.image (parentRank τ) := by
    intro hmem
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 hmem
    obtain ⟨hi, h0⟩ := hA (e.symm a) (by simpa using ha)
    have hpi := OrientedRankedTree.parentRank_rankedOfPair (e, σ) hi h0
    simp only [Equiv.apply_symm_apply] at hpi
    have h1 : σ ⟨(e.symm a : ℕ), hi⟩ = rootRank hn := Fin.ext (by rw [← hpi, he]; rfl)
    have h2 : e.symm a = (σ.symm (rootRank hn)).castSucc := Fin.ext (by
      rw [← h1, Equiv.symm_apply_apply]; rfl)
    rw [Equiv.symm_apply_eq] at h2
    exact hk0 (h2 ▸ ha)
  have hf := rootFactorOf_mul_saRootHOf (lamF := lamF) (g := g) hn
    (R + 1) A τ hne R (lowerHeights x)
  rw [hroot] at hf
  unfold saRootDensOf
  rw [hroot]
  by_cases hv : x ∈ validHeights (saTimes d A) τ
  · rw [indicator_of_mem hv, indicator_of_mem hv, ← hf]
    simp only [Pi.one_apply, one_mul]
    ring
  · rw [indicator_of_notMem hv, indicator_of_notMem hv]
    simp

open Classical in
/-- **The orders with the root at position `k0`**: almost everywhere, the sum over the orders that
put the root gap at `k0` of `cppKOf` with origin `R + 1` in that order is `g(R + 1) λ g(R)` times
the density with the root pinned. -/
theorem ae_sum_fiber_cppKOf (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < R) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι) (k0 : Fin (Fintype.card ι - 1))
    (hk0 : e k0.castSucc ∉ A) :
    ∀ᵐ z ∂cppRefRoot R d e A k0,
      (∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin (Fintype.card ι - 1)) =>
          σ.symm (rootRank hn) = k0,
        if PointProcess.OrderedAs σ z then cppKOf lamF psiF p0 g rho rem (R + 1) d e A z else 0)
        = rootFactorOf lamF g (R + 1) R * cppKRootOf lamF psiF p0 g rho rem R d e A k0 z := by
  have hR0 : 0 < R := (hd0 (Classical.arbitrary ι)).trans_lt (hdR _)
  filter_upwards [ae_cppRefRoot R d e A k0 hk0] with z hz
  obtain ⟨hzR, hg1, hg2, hg3⟩ := hz
  have hc : rootFactorOf lamF g (R + 1) R
      = ENNReal.ofReal (g (R + 1)) *
          ENNReal.ofReal (lamF R * g R) := by
    rw [rootFactorOf, indicator_of_mem (show R ∈ Ioo 0 (R + 1) from ⟨hR0, by linarith⟩)]
  -- a nonpositive gap: both sides vanish
  by_cases hpos : ∀ k, 0 < z k
  swap
  · push Not at hpos
    obtain ⟨k, hk⟩ := hpos
    have hkk : k ≠ k0 := fun h => by rw [h, hzR] at hk; linarith
    have h1 : cppKOf lamF psiF p0 g rho rem (R + 1) d e A z = 0 := by
      unfold cppKOf
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (cppPhiOf_eq_zero_of_nonpos hd0 e A k hk)]
      simp
    have h2 : cppKRootOf lamF psiF p0 g rho rem R d e A k0 z = 0 := by
      unfold cppKRootOf
      rw [Finset.prod_eq_zero (Finset.mem_univ k)
        (by simp only [hkk, ↓reduceIte]; exact cppPhiOf_eq_zero_of_nonpos hd0 e A k hk)]
      simp
    rw [h1, h2]; simp
  have hzinj : Function.Injective z := by
    intro k l hkl
    by_contra hne
    have key : ∀ k l, k ≠ l → z k = z l → k = k0 → False := by
      intro k l hne hkl hk
      subst hk
      by_cases hl : e l.castSucc ∈ A
      · have := hg1 l hl; rw [hzR] at hkl; linarith [hdR (e l.castSucc)]
      · exact (hg2 l (Ne.symm hne) hl (e l.castSucc)).2.2 (by rw [← hkl, hzR])
    by_cases hk : k = k0
    · exact key k l hne hkl hk
    by_cases hl : l = k0
    · exact key l k (Ne.symm hne) hkl.symm hl
    by_cases hkA : e k.castSucc ∈ A
    · by_cases hlA : e l.castSucc ∈ A
      · have h1 := hg1 k hkA
        have h2 := hg1 l hlA
        have := hinj _ _ (h1.symm.trans (hkl.trans h2)) (by rw [← h1]; exact (hpos k).ne')
        exact hne (Fin.castSucc_injective _ (e.injective this))
      · exact hg3 l k (Ne.symm hne) hl hlA hkl.symm
    · exact hg3 k l hne hk hkA hkl
  obtain ⟨σ0, hσ0⟩ := PointProcess.exists_orderedAs hzinj
  rw [Finset.sum_filter, Finset.sum_eq_single σ0 (fun τ _ hτ => by
    have : ¬ PointProcess.OrderedAs τ z := fun h => hτ (PointProcess.orderedAs_unique h hσ0)
    simp only [this, ↓reduceIte, ite_self]) (by simp)]
  simp only [hσ0, ↓reduceIte]
  -- the root is at `k0` exactly when every other gap is below `R`
  have hfib : σ0.symm (rootRank hn) = k0 ↔ ∀ k, k ≠ k0 → z k < R := by
    constructor
    · intro h k hk
      rw [← hzR, hσ0]
      have h1 : σ0 k0 = rootRank hn := by rw [← h, Equiv.apply_symm_apply]
      have h2 : σ0 k ≠ rootRank hn := fun h' => hk (σ0.injective (h'.trans h1.symm))
      rw [h1]
      refine lt_of_le_of_ne ?_ h2
      show ((σ0 k : ℕ)) ≤ Fintype.card ι - 2
      have := (σ0 k).isLt; omega
    · intro h
      by_contra hne
      set k := σ0.symm (rootRank hn)
      have hlt := h k hne
      rw [← hzR, hσ0] at hlt
      have : (σ0 k : ℕ) = Fintype.card ι - 2 := by simp [k, rootRank]
      have := (σ0 k0).isLt
      have : (σ0 k : ℕ) < σ0 k0 := hlt
      omega
  have hφk0 : cppPhiOf lamF g (R + 1) d e A k0 (z k0)
      = ENNReal.ofReal (lamF R * g R) := by
    rw [hzR]
    unfold cppPhiOf
    simp only [hk0, ↓reduceIte]
    rw [indicator_of_mem (show R ∈ Ioo _ (R + 1) from
      ⟨max_lt (hdR _) (hdR _), by linarith⟩)]
  by_cases hall : ∀ k, k ≠ k0 → z k < R
  · simp only [hfib.2 hall, ↓reduceIte]
    rw [hc]
    unfold cppKOf cppKRootOf
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k0),
      ← Finset.mul_prod_erase _ (fun k => if k = k0 then (1 : ℝ≥0∞)
        else cppPhiOf lamF g R d e A k (z k)) (Finset.mem_univ k0), hφk0]
    simp only [↓reduceIte, one_mul]
    rw [Finset.prod_congr rfl fun k hk => (cppPhiOf_of_lt e A k
        (hall k (Finset.ne_of_mem_erase hk)) (by linarith) :
          cppPhiOf lamF g (R + 1) d e A k (z k) = cppPhiOf lamF g R d e A k (z k)),
      Finset.prod_congr rfl fun k hk => (ite_eq_right_iff.2 fun h =>
        absurd h (Finset.ne_of_mem_erase hk) :
          (if k = k0 then (1 : ℝ≥0∞) else cppPhiOf lamF g R d e A k (z k)) = _)]
    ring
  · have hn' : ¬ σ0.symm (rootRank hn) = k0 := fun h => hall (hfib.1 h)
    simp only [hn', ↓reduceIte]
    push Not at hall
    obtain ⟨k, hk, hkR⟩ := hall
    have : cppKRootOf lamF psiF p0 g rho rem R d e A k0 z = 0 := by
      unfold cppKRootOf
      rw [Finset.prod_eq_zero (Finset.mem_univ k)
        (by simp only [hk, ↓reduceIte]; exact cppPhiOf_of_le e A k hkR)]
      simp
    rw [this, mul_zero]

open Classical in
/-- **The orders with the root gap at position `k0`**: the sum of the integrals of `saRootMeasureOf`
at the ranked trees of `(e, σ)` over the orders `σ` with the root gap at `k0` and every ancestor a
left child is the integral of the density with the root pinned. -/
theorem sum_fiber_rootOf (hn : 2 ≤ Fintype.card ι) (h : SARateFns lamF g)
    {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < R)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) (k0 : Fin (Fintype.card ι - 1)) :
    (∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin (Fintype.card ι - 1)) =>
        σ.symm (rootRank hn) = k0,
      if OrientedRankedTree.AncLeft (e, σ) A then
        (if e k0.castSucc ∉ A then ∫⁻ y, saRootDensOf lamF psiF p0 g rho rem d A
          (OrientedRankedTree.rankedOfPair (e, σ)) R y
            ∂saRootHeightMeasure d A (OrientedRankedTree.rankedOfPair (e, σ)) else 0)
      else 0)
      = if e k0.castSucc ∉ A then
          ∫⁻ z, cppKRootOf lamF psiF p0 g rho rem R d e A k0 z ∂cppRefRoot R d e A k0 else 0 := by
  by_cases hk0 : e k0.castSucc ∈ A
  · simp [hk0]
  simp only [hk0, not_false_eq_true, ↓reduceIte]
  have hR0 : 0 < R := (hd0 (Classical.arbitrary ι)).trans_lt (hdR _)
  set c := rootFactorOf lamF g (R + 1) R with hc
  have hc' : c = ENNReal.ofReal (g (R + 1)) *
      ENNReal.ofReal (lamF R * g R) := by
    rw [hc, rootFactorOf, indicator_of_mem (show R ∈ Ioo 0 (R + 1) from ⟨hR0, by linarith⟩)]
  have hc0 : c ≠ 0 := by
    rw [hc']
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (h.g_pos _ (by linarith))).ne'
      (ENNReal.ofReal_pos.2 (mul_pos (h.lam_pos _ hR0.le) (h.g_pos _ hR0.le))).ne'
  have hctop : c ≠ ⊤ := by
    rw [hc']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine (ENNReal.mul_right_inj hc0 hctop).1 ?_
  rw [Finset.mul_sum]
  have hterm : ∀ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin (Fintype.card ι - 1)) =>
      σ.symm (rootRank hn) = k0,
      c * (if OrientedRankedTree.AncLeft (e, σ) A then
          ∫⁻ y, saRootDensOf lamF psiF p0 g rho rem d A
          (OrientedRankedTree.rankedOfPair (e, σ)) R y
            ∂saRootHeightMeasure d A (OrientedRankedTree.rankedOfPair (e, σ)) else 0)
        = ∫⁻ z, (if PointProcess.OrderedAs σ z then
            cppKOf lamF psiF p0 g rho rem (R + 1) d e A z else 0)
            ∂cppRefRoot R d e A k0 := by
    intro σ hσ
    have hσ' : σ.symm (rootRank hn) = k0 := (Finset.mem_filter.1 hσ).2
    have h1 : c * (if OrientedRankedTree.AncLeft (e, σ) A then
          ∫⁻ y, saRootDensOf lamF psiF p0 g rho rem d A
          (OrientedRankedTree.rankedOfPair (e, σ)) R y
            ∂saRootHeightMeasure d A (OrientedRankedTree.rankedOfPair (e, σ)) else 0)
        = ∫⁻ z, c * (if OrientedRankedTree.AncLeft (e, σ) A then
          saRootDensOf lamF psiF p0 g rho rem d A
            (OrientedRankedTree.rankedOfPair (e, σ)) R
              (lowerHeights (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z)) else 0)
            ∂cppRefRoot R d e A k0 := by
      rw [lintegral_const_mul' _ _ hctop]
      congr 1
      split_ifs with hA
      · have := lintegral_saRootHeightMeasure_eq hn R d e A σ hA
          (F := fun x => saRootDensOf lamF psiF p0 g rho rem d A
            (OrientedRankedTree.rankedOfPair (e, σ)) R (lowerHeights x))
          ((measurable_saRootDensOf h.measurable_lam h.measurable_g d A _ R).comp
            measurable_lowerHeights)
        simp only [lowerHeights_rootHeights] at this
        rw [this, hσ']
      · simp
    rw [h1]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_cppRefRoot R d e A k0 hk0] with z hz
    obtain ⟨hzR, hg1, hg2, -⟩ := hz
    have hg2' : ∀ k, e k.castSucc ∉ A → ∀ i, z k ≠ d i ∧ z k ≠ d i - 1 := by
      intro k hk i
      by_cases hkk : k = k0
      · subst hkk; rw [hzR]
        exact ⟨(hdR i).ne', by linarith [hdR i]⟩
      · exact ⟨(hg2 k hkk hk i).1, (hg2 k hkk hk i).2.1⟩
    exact cpp_pointwise_rootOf hn hd0 hdR hinj e A σ z (hσ' ▸ hk0) (hσ' ▸ hzR) hg1 hg2'
  rw [Finset.sum_congr rfl hterm, ← lintegral_finsetSum _ fun σ _ =>
    Measurable.ite (PointProcess.measurableSet_orderedAs σ) (measurable_cppKOf h _ d e A)
      measurable_const, ← lintegral_const_mul' _ _ hctop]
  exact lintegral_congr_ae (ae_sum_fiber_cppKOf hn hd0 hdR hinj e A k0 hk0)

open Classical in
/-- **The mass with the root at `R` is the sum over the planar orderings**:
`2^{n-1} Z_R(d) = S'(u(R))`, for ages in `[0, R)` with the nonzero ones distinct. -/
theorem saRootMeasureOf_univ_eq_cppSumOf (h : SARateFns lamF g) (hu : SAClock lamF g u)
    (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ}
    (hf : ∀ i b, 0 ≤ cppItemOf psiF p0 g rho rem (d i, b)) (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < R) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) :
    2 ^ (Fintype.card ι - 1) * saRootMeasureOf lamF psiF p0 g rho rem d R univ
      = ENNReal.ofReal ((derivative (cppSumOf psiF p0 g u rho rem (Fintype.card ι - 1 + 1) d)).eval
          (u R)) := by
  have hcard : Fintype.card ι = Fintype.card ι - 1 + 1 := by omega
  rw [saRootMeasureOf_apply d R MeasurableSet.univ]
  simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ]
  rw [Finset.mul_sum]
  have hA : ∀ A : Finset ι, (2 : ℝ≥0∞) ^ (Fintype.card ι - 1) *
      (∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
        ∫⁻ y, saRootDensOf lamF psiF p0 g rho rem d A τ.1 R y ∂saRootHeightMeasure d A τ.1 else 0)
      = ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι, ENNReal.ofReal ((derivative
          (cppWOf psiF p0 g u rho rem
          (List.ofFn fun k => (d (e k), decide (e k ∈ A))))).eval (u R)) := by
    intro A
    set G : RankedTree ι → ℝ≥0∞ := fun τ =>
      if ∀ a ∈ A, parentRank τ a < Fintype.card ι - 2 then
        ∫⁻ y, saRootDensOf lamF psiF p0 g rho rem d A τ R y ∂saRootHeightMeasure d A τ
      else 0 with hG
    have key := OrientedRankedTree.sum_rankedOfPair_ancLeft hcard A G
    have hfit : ∀ τ : RankedTrees ι, (if FitsAncestorsRoot τ.1 A then
        ∫⁻ y, saRootDensOf lamF psiF p0 g rho rem d A τ.1 R y ∂saRootHeightMeasure d A τ.1 else 0)
        = if FitsAncestors τ.1 A then G τ.1 else 0 := by
      intro τ
      unfold FitsAncestorsRoot
      by_cases h1 : FitsAncestors τ.1 A
      · simp [h1, hG]
      · simp [h1]
    rw [Finset.sum_congr rfl fun τ _ => hfit τ]
    calc (2 : ℝ≥0∞) ^ (Fintype.card ι - 1) *
          (∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then G τ.1 else 0)
        = 2 ^ A.card * (∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
            2 ^ (Fintype.card ι - 1 - A.card) • G τ.1 else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          split_ifs with h
          · rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_add,
              Nat.add_sub_cancel' (card_le_of_fitsAncestors h)]
          · simp
      _ = _ := by
          rw [← key, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          -- group the orders by the position of the root gap
          rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin (Fintype.card ι - 1)) =>
            σ.symm (rootRank hn))]
          have hgrp : ∀ k0 : Fin (Fintype.card ι - 1),
              (∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin (Fintype.card ι - 1)) =>
                  σ.symm (rootRank hn) = k0,
                if OrientedRankedTree.AncLeft (e, σ) A then
                  G (OrientedRankedTree.rankedOfPair (e, σ)) else 0)
              = if e k0.castSucc ∉ A then
                  ∫⁻ z, cppKRootOf lamF psiF p0 g rho rem R d e A k0 z ∂cppRefRoot R d e A k0
                  else 0 := by
            intro k0
            rw [← sum_fiber_rootOf hn h hd0 hdR hinj e A k0]
            refine Finset.sum_congr rfl fun σ hσ => ?_
            have hσ' : σ.symm (rootRank hn) = k0 := (Finset.mem_filter.1 hσ).2
            by_cases hAL : OrientedRankedTree.AncLeft (e, σ) A
            · simp only [hAL, ↓reduceIte, hG]
              subst hσ'
              by_cases hfr : e (σ.symm (rootRank hn)).castSucc ∈ A
              · have := mt (rootFree_iff hn e A σ hAL).1 (not_not.2 hfr)
                simp [hfr, this]
              · have := (rootFree_iff hn e A σ hAL).2 hfr
                simp only [hfr, not_false_eq_true, ↓reduceIte]
                exact ite_eq_left_iff.2 fun h => absurd this h
            · simp [hAL]
          rw [Finset.sum_congr rfl fun k0 _ => hgrp k0, Finset.mul_sum,
            eval_derivative_cppWOf_ofFn, ENNReal.ofReal_sum_of_nonneg]
          · refine Finset.sum_congr rfl fun k0 _ => ?_
            by_cases hk0 : e k0.castSucc ∈ A
            · simp [hk0]
            · simp only [hk0, not_false_eq_true, ↓reduceIte, decide_false, Bool.false_eq_true,
                mul_one]
              exact lintegral_cppKRootOf h hu hf hd0 hdR e A k0
          · intro k0 _
            refine mul_nonneg (mul_nonneg (mul_nonneg
              (Finset.prod_nonneg fun i _ => hf _ _)
              (Finset.prod_nonneg fun k _ =>
                cppGapOf_eval_nonneg (hu.monotoneOn h) (hd0 _) (hdR _).le (hdR _).le)) ?_) ?_
            · split_ifs <;> norm_num
            · split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun A _ => hA A, Finset.sum_comm]
  have hnn : ∀ (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (b : Fin (Fintype.card ι - 1 + 1) → Bool),
      0 ≤ (derivative (cppWOf psiF p0 g u rho rem (List.ofFn fun k => (d (e k), b k)))).eval
        (u R) :=
    fun e b => eval_derivative_cppWOf_nonneg (hu.monotoneOn h) _ (fun k => hf _ _)
      (fun k => hd0 _) (fun k => (hdR _).le)
  have hsumA : ∀ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
      (∑ A : Finset ι, ENNReal.ofReal ((derivative (cppWOf psiF p0 g u rho rem
          (List.ofFn fun k => (d (e k), decide (e k ∈ A))))).eval (u R)))
        = ENNReal.ofReal (∑ b : Fin (Fintype.card ι - 1 + 1) → Bool, (derivative
          (cppWOf psiF p0 g u rho rem (List.ofFn fun k => (d (e k), b k)))).eval
            (u R)) := by
    intro e
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => hnn e b]
    exact Fintype.sum_equiv (ancEquiv e) _ _ fun A => rfl
  rw [Finset.sum_congr rfl fun e _ => hsumA e,
    ← ENNReal.ofReal_sum_of_nonneg fun e _ => Finset.sum_nonneg fun b _ => hnn e b]
  congr 1
  rw [cppSumOf, derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [derivative_sum, eval_finsetSum]

end Root

/-! ### The recursion for functions of the age -/

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The total mass given the origin is the recursion's value**, `g(T) Ψ'(u(T)) / 2^{n-1}`, for
functions of the age `λ, ψ, p₀, g` with `u = ∫ λ g`: `r ≤ 1`, `ψ` and the factor of a tip
nonnegative at the sampling ages, ages in `[0, T)` with the nonzero (fossil) ages distinct, and at
least one sample at the present. -/
theorem saMeasureOf_univ_eq_rec (h : SARateFns lamF g) (hu : SAClock lamF g u) (hr : rem ≤ 1)
    {T : ℝ} {d : ι → ℝ} (hpsi : ∀ i, 0 ≤ psiF (d i))
    (htip : ∀ i, 0 ≤ saTipOf psiF p0 g rho rem (d i)) (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    saMeasureOf lamF psiF p0 g rho rem T d univ
      = ENNReal.ofReal (originAgesRecOf psiF p0 g u rho rem T d) := by
  have h1 := saMeasureOf_univ_eq_cppSumOf h hu
    (fun i b => cppItemOf_nonneg hr (hpsi i) (htip i) b) hd0 hdT hinj
  have hc : Fintype.card ι - 1 + 1 = Fintype.card ι := by
    have := Fintype.card_pos (α := ι); omega
  rw [hc, cppSumOf_eq_derivative_agesPolyOf_fossilAges hu.zero hd0 hinj hm] at h1
  unfold originAgesRecOf
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, ← h1, mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)]

/-- **The total mass given the root age is the recursion's value**, `Ψ''(u(R)) / 2^{n-1}`, for
functions of the age `λ, ψ, p₀, g` with `u = ∫ λ g` and `n ≥ 2`: `r ≤ 1`, `ψ` and the factor of a
tip nonnegative at the sampling ages, ages in `[0, R)` with the nonzero (fossil) ages distinct, and
at least one sample at the present. -/
theorem saRootMeasureOf_univ_eq_rec (h : SARateFns lamF g) (hu : SAClock lamF g u) (hr : rem ≤ 1)
    (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ} (hpsi : ∀ i, 0 ≤ psiF (d i))
    (htip : ∀ i, 0 ≤ saTipOf psiF p0 g rho rem (d i)) (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < R)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    saRootMeasureOf lamF psiF p0 g rho rem d R univ
      = ENNReal.ofReal (rootAgesRecOf psiF p0 g u rho rem R d) := by
  have h1 := saRootMeasureOf_univ_eq_cppSumOf h hu hn
    (fun i b => cppItemOf_nonneg hr (hpsi i) (htip i) b) hd0 hdR hinj
  have hc : Fintype.card ι - 1 + 1 = Fintype.card ι := by omega
  rw [hc, cppSumOf_eq_derivative_agesPolyOf_fossilAges hu.zero hd0 hinj hm] at h1
  unfold rootAgesRecOf
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, ← h1, mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)]

end Main

/-! ### Rates constant within epochs -/

section Epoch

variable {k : ℕ} {lam mu psi : Fin (k + 1) → ℝ} {c : Fin k → ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The recursion's value of the total mass given the origin, with rates constant within epochs:
`g(T) Ψ'(u(T)) / 2^{n-1}` with `g = epochG`, `u = epochU`. -/
noncomputable def epochOriginAgesRec (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ)
    (rho rem T : ℝ) (d : ι → ℝ) : ℝ :=
  originAgesRecOf (epochPsi psi c) (epochP0 lam mu psi c rho) (epochG lam mu psi c rho)
    (epochU lam mu psi c rho) rho rem T d

/-- The recursion's value of the total mass given the root age, with rates constant within epochs:
`Ψ''(u(R)) / 2^{n-1}` with `u = epochU`. -/
noncomputable def epochRootAgesRec (lam mu psi : Fin (k + 1) → ℝ) (c : Fin k → ℝ)
    (rho rem R : ℝ) (d : ι → ℝ) : ℝ :=
  rootAgesRecOf (epochPsi psi c) (epochP0 lam mu psi c rho) (epochG lam mu psi c rho)
    (epochU lam mu psi c rho) rho rem R d

/-- `epochU` is the integral of `λ g`. -/
theorem EpochRates.saClock (h : EpochRates lam mu psi c rho) :
    SAClock (epochLam lam c) (epochG lam mu psi c rho) (epochU lam mu psi c rho) where
  zero := epochU_zero h
  integral _ _ ha hab := integral_epochLam_mul_epochG h ha hab

/-- The factor of a tip is nonnegative at every age, `ρ = 0` included. -/
theorem epochSaTip_nonneg (h : EpochRates lam mu psi c rho) (hr0 : 0 ≤ rem) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ saTipOf (epochPsi psi c) (epochP0 lam mu psi c rho) (epochG lam mu psi c rho)
      rho rem y := by
  rcases hy.eq_or_lt with rfl | hy'
  · rw [saTipOf_zero]; linarith [h.rho_nonneg]
  · exact (epochSaTip_pos h hr0 hy fun _ => hy').le

/-- **The normaliser of the fossilized birth-death law with rates constant within epochs, given the
origin**: the total mass is `g(T) Ψ'(u(T)) / 2^{n-1}`, for `0 ≤ r ≤ 1`, ages in `[0, T)` with the
nonzero (fossil) ages distinct, and at least one sample at the present. -/
theorem epochSaMeasure_univ_eq_rec (h : EpochRates lam mu psi c rho) (hr0 : 0 ≤ rem)
    (hr1 : rem ≤ 1) {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    epochSaMeasure lam mu psi c rho rem T d univ
      = ENNReal.ofReal (epochOriginAgesRec lam mu psi c rho rem T d) :=
  saMeasureOf_univ_eq_rec h.saRateFns h.saClock hr1 (fun _ => (h.psi_pos _).le)
    (fun i => epochSaTip_nonneg h hr0 (hd0 i)) hd0 hdT hinj hm

/-- **The normaliser of the fossilized birth-death law with rates constant within epochs, given the
root age**: the total mass is `Ψ''(u(R)) / 2^{n-1}`, for `n ≥ 2`, `0 ≤ r ≤ 1`, ages in `[0, R)` with
the nonzero (fossil) ages distinct, and at least one sample at the present. -/
theorem epochSaRootMeasure_univ_eq_rec (h : EpochRates lam mu psi c rho) (hr0 : 0 ≤ rem)
    (hr1 : rem ≤ 1) (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < R) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    epochSaRootMeasure lam mu psi c rho rem d R univ
      = ENNReal.ofReal (epochRootAgesRec lam mu psi c rho rem R d) :=
  saRootMeasureOf_univ_eq_rec h.saRateFns h.saClock hr1 hn (fun _ => (h.psi_pos _).le)
    (fun i => epochSaTip_nonneg h hr0 (hd0 i)) hd0 hdR hinj hm

end Epoch

/-! ### Constant rates -/

section Constant

variable {lam mu psi : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- With constant rates `agesU` is the integral of `λ g`. -/
theorem saClock_const (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) :
    SAClock (fun _ => lam) (bdsG lam mu psi rho) (agesU lam mu psi rho) where
  zero := agesU_zero
  integral a b ha hab := by
    have hsub : uIcc a b ⊆ Ici 0 := by
      rw [uIcc_of_le hab]; exact fun x hx => ha.trans hx.1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hasDerivAt_bdsGTail hc1 hc2 (hsub hx))
      ((continuous_bdsG_on hc1 hc2).mono hsub).intervalIntegrable]
    unfold agesU
    ring

/-- `fbdOriginAgesNorm_eq_rec`, from the theorem for functions of the age. -/
theorem fbdOriginAgesNorm_eq_rec_of_generic (hp : BdsrParams lam mu psi rho rem) (hl : 0 < lam)
    (hpsi : 0 < psi) {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    fbdOriginAgesNorm lam mu psi rho rem T d
      = ENNReal.ofReal (fbdOriginAgesRec lam mu psi rho rem T d) := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have h := saMeasureOf_univ_eq_rec (psiF := fun _ => psi) (p0 := bdsP0 lam mu psi rho)
    (saRateFns_const hl hc1 hc2) (saClock_const hc1 hc2) hp.r_le_one
    (fun _ => hpsi.le) (fun i => saTip_nonneg hp hl hpsi (hd0 i)) hd0 hdT hinj hm
  rw [saMeasureOf_const, originAgesRecOf_const] at h
  exact h

/-- `fbdRootAgesNorm_eq_rec`, from the theorem for functions of the age. -/
theorem fbdRootAgesNorm_eq_rec_of_generic (hp : BdsrParams lam mu psi rho rem) (hl : 0 < lam)
    (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < R) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    fbdRootAgesNorm lam mu psi rho rem R d
      = ENNReal.ofReal (fbdRootAgesRec lam mu psi rho rem R d) := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have h := saRootMeasureOf_univ_eq_rec (psiF := fun _ => psi) (p0 := bdsP0 lam mu psi rho)
    (saRateFns_const hl hc1 hc2) (saClock_const hc1 hc2) hp.r_le_one hn
    (fun _ => hpsi.le) (fun i => saTip_nonneg hp hl hpsi (hd0 i)) hd0 hdR hinj hm
  rw [saRootMeasureOf_const, rootAgesRecOf_const] at h
  exact h

end Constant

end PhyloLean
