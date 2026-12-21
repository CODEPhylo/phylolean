import PhyloLean.BirthDeath.Forward.FossilAgesCount

/-!
# The normaliser as a sum over planar orderings

placeholder
-/

open MeasureTheory Set Polynomial Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-! ### Factors -/

theorem saTip_nonneg (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    {y : ℝ} (hy : 0 ≤ y) : 0 ≤ saTip lam mu psi rho r y := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  unfold saTip
  split_ifs
  · linarith [hp.rho_nonneg]
  · have hnn : 0 ≤ bdsP0 lam mu psi rho y := by
      rw [← bdsrExt_eq_bdsP0 hp hl hpsi hy]; exact ENNReal.toReal_nonneg
    have h1r : 0 ≤ 1 - r := by linarith [hp.r_le_one]
    exact div_nonneg (mul_nonneg hpsi.le (add_nonneg hp.r_nonneg (mul_nonneg h1r hnn)))
      (bdsG_pos hc1 hc2 hy).le

theorem bdsGTail_anti (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : bdsGTail lam mu psi rho b ≤ bdsGTail lam mu psi rho a := by
  have hb : 0 < 1 + bdsC2 lam mu psi rho := by linarith
  have he : exp (bdsC1 lam mu psi * a) ≤ exp (bdsC1 lam mu psi * b) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hpos := bdsGTail_den_pos hc1 hc2 ha
  unfold bdsGTail
  refine one_div_le_one_div_of_le (mul_pos (mul_pos hc1 hb) hpos) ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos hc1 hb).le
  nlinarith

theorem agesU_mono (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi) (hc2 : -1 < bdsC2 lam mu psi rho)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : agesU lam mu psi rho a ≤ agesU lam mu psi rho b := by
  have := bdsGTail_anti hc1 hc2 ha hab
  unfold agesU
  nlinarith

/-- **A free gap**: `∫_{(L, T)} λ g = u(T) - u(L)`, for `0 ≤ L ≤ T`. -/
theorem lintegral_Ioo_lam_bdsG (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {L T : ℝ} (hL : 0 ≤ L) (hLT : L ≤ T) :
    ∫⁻ t in Ioo L T, ENNReal.ofReal (lam * bdsG lam mu psi rho t)
      = ENNReal.ofReal (agesU lam mu psi rho T - agesU lam mu psi rho L) := by
  have hT : 0 ≤ T := hL.trans hLT
  have hm : Measurable fun t => ENNReal.ofReal (bdsG lam mu psi rho t) :=
    ENNReal.measurable_ofReal.comp measurable_bdsG'
  have h1 := lintegral_bdsG_Ioi hc1 hc2 hL
  rw [← Ioc_union_Ioi_eq_Ioi hLT, lintegral_union measurableSet_Ioi
    (Ioc_disjoint_Ioi_same), lintegral_bdsG_Ioi hc1 hc2 hT] at h1
  have hGT := (bdsGTail_pos hc1 hc2 hT).le
  have hioc : ∫⁻ t in Ioc L T, ENNReal.ofReal (bdsG lam mu psi rho t)
      = ENNReal.ofReal (bdsGTail lam mu psi rho L - bdsGTail lam mu psi rho T) := by
    rw [ENNReal.ofReal_sub _ hGT, ← h1, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.ofReal_mul hl.le]
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_const_mul _ hm, hioc,
    ← ENNReal.ofReal_mul hl.le]
  congr 1
  unfold agesU; ring

/-- The weight of an ordering of `n + 1` samples: the samples, the gaps, and the last sample not a
sampled ancestor. -/
theorem cppW_ofFn {n : ℕ} (G : Fin (n + 1) → ℝ × Bool) :
    cppW lam mu psi rho r (List.ofFn G)
      = (∏ i, C (cppItem lam mu psi rho r (G i))) *
          (∏ k : Fin n, cppGap lam mu psi rho (G k.castSucc) (G k.succ)) *
          (if (G (Fin.last n)).2 then 0 else 1) := by
  induction n with
  | zero =>
    simp only [List.ofFn_succ, List.ofFn_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, Fin.last_zero]
    rw [cppW]
    split_ifs <;> simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    rw [cppW_cons_cons]
    have := ih (fun i => G i.succ)
    rw [List.ofFn_succ] at this
    rw [this]
    simp only [Fin.prod_univ_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_last,
      Fin.succ_castSucc]
    ring

/-! ### The gaps by position -/

section Planar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

open Classical in
/-- The reference measure of the gap at position `k`: pinned at the age of a sampled ancestor on
its left, Lebesgue measure otherwise. -/
noncomputable def cppCoord (d : ι → ℝ) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι)
    (k : Fin (Fintype.card ι - 1)) : Measure ℝ :=
  if e k.castSucc ∈ A then Measure.dirac (d (e k.castSucc)) else volume

instance sigmaFinite_cppCoord (d : ι → ℝ) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι)
    (k : Fin (Fintype.card ι - 1)) : SigmaFinite (cppCoord d e A k) := by
  unfold cppCoord; split <;> infer_instance

/-- The reference measure of the gaps by position. -/
noncomputable def cppRef (d : ι → ℝ) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι) :
    Measure (Fin (Fintype.card ι - 1) → ℝ) :=
  Measure.pi (cppCoord d e A)

variable (lam mu psi rho) in
open Classical in
/-- The factor of the gap at position `k` at height `t`: for a gap pinned by a sampled ancestor,
`1` when the ancestor is in the past and its right neighbour younger; for a free gap the density
`λ g` above both neighbours and below the origin. -/
noncomputable def cppPhi (T : ℝ) (d : ι → ℝ) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) (k : Fin (Fintype.card ι - 1)) (t : ℝ) : ℝ≥0∞ :=
  if e k.castSucc ∈ A then (if d (e k.succ) < t ∧ 0 < t ∧ t < T then 1 else 0)
  else (Ioo (max (d (e k.castSucc)) (d (e k.succ))) T).indicator
    (fun t => ENNReal.ofReal (lam * bdsG lam mu psi rho t)) t

variable (lam mu psi rho r) in
open Classical in
/-- The density on the gaps by position, for the labelling `e` and the ancestors `A`. -/
noncomputable def cppK (T : ℝ) (d : ι → ℝ) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι)
    (z : Fin (Fintype.card ι - 1) → ℝ) : ℝ≥0∞ :=
  saTaxa lam mu psi rho r d A * ENNReal.ofReal (bdsG lam mu psi rho T) *
    ((if e (Fin.last _) ∈ A then 0 else 1) * ∏ k, cppPhi lam mu psi rho T d e A k (z k))

theorem measurable_cppPhi (T : ℝ) (d : ι → ℝ) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) (k : Fin (Fintype.card ι - 1)) :
    Measurable (cppPhi lam mu psi rho T d e A k) := by
  unfold cppPhi
  split_ifs
  · exact Measurable.ite (measurableSet_Ioi.inter (measurableSet_Ioi.inter measurableSet_Iio) :
      MeasurableSet (Ioi (d (e k.succ)) ∩ (Ioi 0 ∩ Iio T))) measurable_const measurable_const
  · exact (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_bdsG')).indicator
      measurableSet_Ioo

theorem measurable_cppK (T : ℝ) (d : ι → ℝ) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) : Measurable (cppK lam mu psi rho r T d e A) :=
  measurable_const.mul (measurable_const.mul (Finset.measurable_prod _ fun k _ =>
    (measurable_cppPhi T d e A k).comp (measurable_pi_apply k)))

/-- **One gap**: the neighbour conditions, the origin, and the density of a free gap give the factor
of the gap, away from ties, given that a sampled ancestor on the right is below. -/
theorem cpp_factor {T : ℝ} {d : ι → ℝ} (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) (k : Fin (Fintype.card ι - 1)) {t : ℝ} (ht : 0 < t)
    (hpin : e k.castSucc ∈ A → t = d (e k.castSucc))
    (hfree : e k.castSucc ∉ A → ∀ i, t ≠ d i ∧ t ≠ d i - 1)
    (hsucc : e k.succ ∈ A → d (e k.succ) < t) :
    (if saTimes d A (e k.castSucc) ≤ t ∧ saTimes d A (e k.succ) ≤ t then (1 : ℝ≥0∞) else 0) *
        (if t < T then 1 else 0) *
        (if e k.castSucc ∈ A then 1 else ENNReal.ofReal (lam * bdsG lam mu psi rho t))
      = cppPhi lam mu psi rho T d e A k t := by
  have hne : e k.succ ≠ e k.castSucc := fun h => by
    have := congrArg Fin.val (e.injective h); simp at this
  unfold cppPhi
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
    · have hbne : d (e k.succ) ≠ t := fun h => hne (hinj _ _ (h.trans hta) (by rw [h]; exact ht.ne'))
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
free ones away from ties), the integrand of `saMeasure` at the ranked tree of `(e, σ)`, when every
ancestor is a left child, is the density `cppK` when `z` is in the order `σ`, and `0` otherwise. -/
theorem cpp_pointwise {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) (σ : Equiv.Perm (Fin (Fintype.card ι - 1)))
    (z : Fin (Fintype.card ι - 1) → ℝ)
    (hg1 : ∀ k, e k.castSucc ∈ A → z k = d (e k.castSucc))
    (hg2 : ∀ k, e k.castSucc ∉ A → ∀ i, z k ≠ d i ∧ z k ≠ d i - 1) :
    (if OrientedRankedTree.AncLeft (e, σ) A then
        (validHeights (saTimes d A) (OrientedRankedTree.rankedOfPair (e, σ))).indicator 1
            (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z) *
          (saTaxa lam mu psi rho r d A * saHeights lam mu psi rho T A
            (OrientedRankedTree.rankedOfPair (e, σ)) (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z))
      else 0)
      = if OrderedAs σ z then cppK lam mu psi rho r T d e A z else 0 := by
  set x := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι - 1) => ℝ) σ z with hx
  have hxz : ∀ k, x (σ k) = z k := fun k => by
    rw [hx, piCongrLeft_apply_eq, Equiv.symm_apply_apply]
  set τ := OrientedRankedTree.rankedOfPair (e, σ) with hτ
  by_cases hO : OrderedAs σ z
  swap
  · have hns : ¬ StrictMono x := fun h => hO ((orderedAs_iff_strictMono σ z).2 h)
    have h0 : saHeights lam mu psi rho T A τ x = 0 := by
      unfold saHeights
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
    unfold cppK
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
      have hφ : cppPhi lam mu psi rho T d e A k (z k) = 0 := by
        unfold cppPhi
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
  unfold cppK
  simp only [hlast, ↓reduceIte, one_mul]
  by_cases hpos : ∀ k, 0 < z k
  swap
  · push Not at hpos
    obtain ⟨k, hk⟩ := hpos
    have h0 : saHeights lam mu psi rho T A τ x = 0 := by
      unfold saHeights
      exact indicator_of_notMem (fun hmem : x ∈ {x : Fin (Fintype.card ι - 1) → ℝ |
        ∀ j, x j < T} ∩ posIncr (Fintype.card ι - 1) =>
          absurd (hmem.2.2 (σ k)) (by rw [hxz]; exact not_lt.2 hk)) _
    have hφ : cppPhi lam mu psi rho T d e A k (z k) = 0 := by
      unfold cppPhi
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
      refine ⟨by rw [tipH_planarOf _ e _ (by omega)]; rfl, by rw [tipH_planarOf _ e _ (by omega)]; rfl,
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
  have hH : saHeights lam mu psi rho T A τ x
      = (if ∀ k, z k < T then 1 else 0) * (ENNReal.ofReal (bdsG lam mu psi rho T) *
          ∏ k, if e k.castSucc ∈ A then 1 else ENNReal.ofReal (lam * bdsG lam mu psi rho (z k))) := by
    have hprod : (∏ j : Fin (Fintype.card ι - 1), if (j : ℕ) ∈ A.image (parentRank τ) then 1
        else ENNReal.ofReal (lam * bdsG lam mu psi rho (x j)))
        = ∏ k, if e k.castSucc ∈ A then 1 else ENNReal.ofReal (lam * bdsG lam mu psi rho (z k)) := by
      rw [← Equiv.prod_comp σ]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [himage, hxz]
    unfold saHeights
    by_cases hT : ∀ k, z k < T
    · rw [indicator_of_mem (show x ∈ {x : Fin (Fintype.card ι - 1) → ℝ | ∀ j, x j < T} ∩
          posIncr (Fintype.card ι - 1) from ⟨fun j => by rw [← σ.apply_symm_apply j, hxz]; exact hT _,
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
  have hfac : ∀ k, cppPhi lam mu psi rho T d e A k (z k)
      = (if saTimes d A (e k.castSucc) ≤ z k ∧ saTimes d A (e k.succ) ≤ z k then 1 else 0) *
        (if z k < T then 1 else 0) *
        (if e k.castSucc ∈ A then 1 else ENNReal.ofReal (lam * bdsG lam mu psi rho (z k))) :=
    fun k => (cpp_factor hdT hinj e A k (hpos k) (hg1 k) (hg2 k) (hsucc k)).symm
  simp_rw [hfac, Finset.prod_mul_distrib]
  ring

/-- Almost every gap vector has the pinned gaps at the ancestors' ages, and the free gaps away from
the sampling times, their dummies, and the other gaps. -/
theorem ae_cppRef (d : ι → ℝ) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι) :
    ∀ᵐ z ∂cppRef d e A, (∀ k, e k.castSucc ∈ A → z k = d (e k.castSucc)) ∧
      (∀ k, e k.castSucc ∉ A → ∀ i, z k ≠ d i ∧ z k ≠ d i - 1) ∧
      (∀ k l, k ≠ l → e k.castSucc ∉ A → z k ≠ z l) := by
  classical
  have hfree : ∀ k, e k.castSucc ∉ A → cppCoord d e A k = volume := fun k hk => by
    simp [cppCoord, hk]
  have hpt : ∀ k, e k.castSucc ∉ A → ∀ c : ℝ, ∀ᵐ z ∂cppRef d e A, z k ≠ c := by
    intro k hk c
    refine measure_mono_null (fun z hz => ?_) (Measure.pi_eval_preimage_null (μ := cppCoord d e A)
      (i := k) (s := {c}) (by rw [hfree k hk]; exact Real.volume_singleton))
    simpa using hz
  refine (ae_all_iff.2 fun k => ?_).and ((ae_all_iff.2 fun k => ?_).and (ae_all_iff.2 fun k => ?_))
  · by_cases hk : e k.castSucc ∈ A
    · have hd : cppCoord d e A k = Measure.dirac (d (e k.castSucc)) := by simp [cppCoord, hk]
      refine measure_mono_null (fun z hz => ?_) (Measure.pi_eval_preimage_null (μ := cppCoord d e A)
        (i := k) (s := {d (e k.castSucc)}ᶜ) (by rw [hd]; simp))
      have hz' : ¬ (e k.castSucc ∈ A → z k = d (e k.castSucc)) := hz
      rw [not_imp] at hz'
      simpa using hz'.2
    · exact Filter.Eventually.of_forall fun z h => absurd h hk
  · by_cases hk : e k.castSucc ∈ A
    · exact Filter.Eventually.of_forall fun z h => absurd hk h
    · have : ∀ᵐ z ∂cppRef d e A, ∀ i, z k ≠ d i ∧ z k ≠ d i - 1 :=
        ae_all_iff.2 fun i => (hpt k hk (d i)).and (hpt k hk (d i - 1))
      filter_upwards [this] with z hz _ using hz
  · refine ae_all_iff.2 fun l => ?_
    by_cases hkl : k = l
    · exact Filter.Eventually.of_forall fun z h => absurd hkl h
    by_cases hk : e k.castSucc ∈ A
    · exact Filter.Eventually.of_forall fun z _ h => absurd hk h
    have hS : MeasurableSet {z : Fin (Fintype.card ι - 1) → ℝ | z k = z l} :=
      measurableSet_eq_fun (measurable_pi_apply k) (measurable_pi_apply l)
    have h0 : cppRef d e A {z | z k = z l} = 0 := by
      rw [← lintegral_indicator_one hS, cppRef,
        lintegral_pi_peel (cppCoord d e A) k 0 (measurable_one.indicator hS), hfree k hk]
      have h1 : ∀ x : Fin (Fintype.card ι - 1) → ℝ,
          ∫⁻ t, {z : Fin (Fintype.card ι - 1) → ℝ | z k = z l}.indicator 1
            (Function.update x k t) = 0 := by
        intro x
        have e1 : (fun t => {z : Fin (Fintype.card ι - 1) → ℝ | z k = z l}.indicator 1
            (Function.update x k t)) = ({x l} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) := by
          funext t
          simp only [indicator, mem_ofPred_eq, Function.update_self,
            Function.update_of_ne (Ne.symm hkl), mem_singleton_iff, Pi.one_apply]
        rw [e1, lintegral_indicator_one (measurableSet_singleton _), Real.volume_singleton]
      simp only [h1, lintegral_zero]
    refine measure_mono_null (fun z hz => ?_) h0
    have hz' : ¬ (k ≠ l → e k.castSucc ∉ A → z k ≠ z l) := hz
    simp only [not_imp, not_not] at hz'
    exact hz'.2.2

open Classical in
/-- **The reference measure on the heights in order of rank, read by position**: for every ancestor
a left child, the gap at position `k` has the rank `σ k`, and `saHeightMeasure` is `cppRef` carried
by the order `σ`. -/
theorem lintegral_saHeightMeasure_eq_cppRef (d : ι → ℝ) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) (σ : Equiv.Perm (Fin (Fintype.card ι - 1)))
    (hA : OrientedRankedTree.AncLeft (e, σ) A) (F : (Fin (Fintype.card ι - 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ x, F x ∂saHeightMeasure d A (OrientedRankedTree.rankedOfPair (e, σ))
      = ∫⁻ z, F (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z) ∂cppRef d e A := by
  set τ := OrientedRankedTree.rankedOfPair (e, σ)
  have hpar : ∀ i : Fin (Fintype.card ι - 1 + 1), e i ∈ A →
      ∃ hi : (i : ℕ) < Fintype.card ι - 1, parentRank τ (e i) = (σ ⟨i, hi⟩ : ℕ) := by
    intro i hi
    obtain ⟨hi', h0⟩ := hA i hi
    exact ⟨hi', OrientedRankedTree.parentRank_rankedOfPair (e, σ) hi' h0⟩
  have hiff : ∀ (k : Fin (Fintype.card ι - 1)) (a : ι), a ∈ A →
      (parentRank τ a = (σ k : ℕ) ↔ a = e k.castSucc) := by
    intro k a ha
    obtain ⟨hi, hpi⟩ := hpar (e.symm a) (by simpa using ha)
    rw [Equiv.apply_symm_apply] at hpi
    rw [hpi]
    constructor
    · intro h
      have h1 : σ ⟨(e.symm a : ℕ), hi⟩ = σ k := Fin.ext h
      have h2 : e.symm a = k.castSucc := Fin.ext (by
        have := congrArg Fin.val (σ.injective h1); simpa using this)
      rw [← h2, Equiv.apply_symm_apply]
    · rintro rfl
      simp
  have hcoord : ∀ k, saCoord d A τ (σ k) = cppCoord d e A k := by
    intro k
    unfold saCoord cppCoord
    by_cases hk : e k.castSucc ∈ A
    · have hex : ∃ a ∈ A, parentRank τ a = (σ k : ℕ) := ⟨_, hk, (hiff k _ hk).2 rfl⟩
      simp only [hex, ↓reduceDIte, hk, ↓reduceIte]
      have hc := hex.choose_spec
      rw [(hiff k _ hc.1).1 hc.2]
    · have hex : ¬ ∃ a ∈ A, parentRank τ a = (σ k : ℕ) := by
        rintro ⟨a, ha, he⟩
        rw [(hiff k a ha).1 he] at ha; exact hk ha
      simp only [hex, ↓reduceDIte, hk, ↓reduceIte]
  have hmp := measurePreserving_piCongrLeft (saCoord d A τ) σ
  have hpi : (Measure.pi fun k => saCoord d A τ (σ k)) = cppRef d e A := by
    rw [cppRef]; congr 1; funext k; exact hcoord k
  rw [hpi] at hmp
  rw [saHeightMeasure, ← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]

theorem cppPhi_eq_zero_of_nonpos {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι) (k : Fin (Fintype.card ι - 1)) {t : ℝ}
    (ht : t ≤ 0) : cppPhi lam mu psi rho T d e A k t = 0 := by
  unfold cppPhi
  split_ifs with h1 h2
  · exact absurd h2.2.1 (not_lt.2 ht)
  · rfl
  · refine indicator_of_notMem (fun hm => ?_) _
    have := (max_lt_iff.1 hm.1).1
    linarith [hd0 (e k.castSucc)]

open Classical in
/-- **Exactly one order**: almost everywhere, the sum over the orders of the gaps of the density
in that order is the density. -/
theorem ae_sum_orderedAs_cppK {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) :
    ∀ᵐ z ∂cppRef d e A, (∑ σ : Equiv.Perm (Fin (Fintype.card ι - 1)),
      if PointProcess.OrderedAs σ z then cppK lam mu psi rho r T d e A z else 0)
        = cppK lam mu psi rho r T d e A z := by
  filter_upwards [ae_cppRef d e A] with z ⟨hg1, hg2, hg3⟩
  by_cases hK : cppK lam mu psi rho r T d e A z = 0
  · rw [hK]; simp
  have hpos : ∀ k, 0 < z k := by
    intro k
    by_contra hk
    refine hK ?_
    unfold cppK
    rw [Finset.prod_eq_zero (Finset.mem_univ k)
      (cppPhi_eq_zero_of_nonpos hd0 e A k (not_lt.1 hk))]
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

theorem cppItem_nonneg (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    {x : ℝ × Bool} (hx : 0 ≤ x.1) : 0 ≤ cppItem lam mu psi rho r x := by
  unfold cppItem
  split_ifs
  · exact mul_nonneg hpsi.le (by linarith [hp.r_le_one])
  · exact saTip_nonneg hp hl hpsi hx

theorem cppGap_eval_nonneg (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {T : ℝ} {x y : ℝ × Bool} (hx : 0 ≤ x.1)
    (hxT : x.1 ≤ T) (hyT : y.1 ≤ T) :
    0 ≤ (cppGap lam mu psi rho x y).eval (agesU lam mu psi rho T) := by
  unfold cppGap
  split_ifs
  · simp
  · simp
  · simp only [eval_sub, eval_X, eval_C, sub_nonneg]
    exact agesU_mono hl hc1 hc2 (hx.trans (le_max_left _ _)) (max_le hxT hyT)

/-- The weight of an ordering at the origin is nonnegative. -/
theorem cppW_eval_nonneg (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    {T : ℝ} {n : ℕ} (G : Fin (n + 1) → ℝ × Bool) (h0 : ∀ k, 0 ≤ (G k).1) (hT : ∀ k, (G k).1 ≤ T) :
    0 ≤ (cppW lam mu psi rho r (List.ofFn G)).eval (agesU lam mu psi rho T) := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  rw [cppW_ofFn, eval_mul, eval_mul, eval_prod, eval_prod]
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => ?_)
    (Finset.prod_nonneg fun k _ => cppGap_eval_nonneg hl hc1 hc2 (h0 _) (hT _) (hT _))) ?_
  · rw [eval_C]; exact cppItem_nonneg hp hl hpsi (h0 i)
  · split_ifs <;> simp

/-- **The integral of one gap**: pinned, `1` when the ancestor is in the past and its right
neighbour younger; free, `u(T) - u(max)`. -/
theorem lintegral_cppPhi (hl : 0 < lam) (hc1 : 0 < bdsC1 lam mu psi)
    (hc2 : -1 < bdsC2 lam mu psi rho) {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i, d i < T) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι)
    (k : Fin (Fintype.card ι - 1)) :
    ∫⁻ t, cppPhi lam mu psi rho T d e A k t ∂cppCoord d e A k
      = ENNReal.ofReal ((cppGap lam mu psi rho (d (e k.castSucc), decide (e k.castSucc ∈ A))
          (d (e k.succ), decide (e k.succ ∈ A))).eval (agesU lam mu psi rho T)) := by
  classical
  by_cases ha : e k.castSucc ∈ A
  · have hc : cppCoord d e A k = Measure.dirac (d (e k.castSucc)) := by simp [cppCoord, ha]
    rw [hc, lintegral_dirac]
    have hT := hdT (e k.castSucc)
    simp only [cppPhi, ha, ↓reduceIte, cppGap, decide_true, hT, and_true]
    split_ifs <;> simp
  · have hc : cppCoord d e A k = volume := by simp [cppCoord, ha]
    rw [hc]
    simp only [cppPhi, ha, ↓reduceIte, cppGap, decide_false, Bool.false_eq_true]
    rw [lintegral_indicator measurableSet_Ioo,
      lintegral_Ioo_lam_bdsG hl hc1 hc2 ((hd0 _).trans (le_max_left _ _))
        (max_le (hdT _).le (hdT _).le)]
    simp

/-- **The density integrates to the weight of the ordering**: `2^|A| ∫ cppK = g(T) W(u(T))`, for
the ordering of the samples by `e` with the ancestors `A`. -/
theorem lintegral_cppK (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (A : Finset ι) :
    2 ^ A.card * ∫⁻ z, cppK lam mu psi rho r T d e A z ∂cppRef d e A
      = ENNReal.ofReal (bdsG lam mu psi rho T * (cppW lam mu psi rho r
          (List.ofFn fun k => (d (e k), decide (e k ∈ A)))).eval (agesU lam mu psi rho T)) := by
  classical
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have hT0 : 0 ≤ T := (hd0 (e 0)).trans (hdT _).le
  set G : Fin (Fintype.card ι - 1 + 1) → ℝ × Bool := fun k => (d (e k), decide (e k ∈ A)) with hG
  have hitem : ∀ i, 0 ≤ cppItem lam mu psi rho r (G i) := fun i => cppItem_nonneg hp hl hpsi (hd0 _)
  have hgap : ∀ k : Fin (Fintype.card ι - 1),
      0 ≤ (cppGap lam mu psi rho (G k.castSucc) (G k.succ)).eval (agesU lam mu psi rho T) :=
    fun k => cppGap_eval_nonneg hl hc1 hc2 (hd0 _) (hdT _).le (hdT _).le
  have hg : 0 ≤ bdsG lam mu psi rho T := (bdsG_pos hc1 hc2 hT0).le
  -- the left side
  have hmP : Measurable fun z : Fin (Fintype.card ι - 1) → ℝ =>
      ∏ k, cppPhi lam mu psi rho T d e A k (z k) :=
    Finset.measurable_prod _ fun k _ => (measurable_cppPhi T d e A k).comp (measurable_pi_apply k)
  unfold cppK
  rw [lintegral_const_mul _ (hmP.const_mul _), lintegral_const_mul _ hmP, cppRef,
    lintegral_pi_prod_fintype (cppCoord d e A) _ (fun k => measurable_cppPhi T d e A k)]
  simp_rw [lintegral_cppPhi hl hc1 hc2 hd0 hdT e A]
  have htaxa : 2 ^ A.card * saTaxa lam mu psi rho r d A
      = ∏ i, ENNReal.ofReal (cppItem lam mu psi rho r (G i)) := by
    have h2 : (2 : ℝ≥0∞) ^ A.card = ∏ i, if i ∈ A then 2 else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [h2, saTaxa, ← Finset.prod_mul_distrib, ← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [hG, cppItem]
    by_cases hk : e k ∈ A
    · simp only [hk, ↓reduceIte, decide_true]
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    · simp [hk]
  rw [cppW_ofFn, eval_mul, eval_mul, eval_prod, eval_prod]
  simp only [eval_C]
  have hlast : ((if (G (Fin.last _)).2 then (0 : ℝ[X]) else 1).eval (agesU lam mu psi rho T))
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
`(e, σ)` is the integral of `cppK`. -/
theorem sum_ancLeft_lintegral {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    (A : Finset ι) :
    (∑ σ : Equiv.Perm (Fin (Fintype.card ι - 1)), if OrientedRankedTree.AncLeft (e, σ) A then
        ∫⁻ x, (validHeights (saTimes d A) (OrientedRankedTree.rankedOfPair (e, σ))).indicator 1 x *
          (saTaxa lam mu psi rho r d A * saHeights lam mu psi rho T A
            (OrientedRankedTree.rankedOfPair (e, σ)) x)
          ∂saHeightMeasure d A (OrientedRankedTree.rankedOfPair (e, σ))
      else 0)
      = ∫⁻ z, cppK lam mu psi rho r T d e A z ∂cppRef d e A := by
  have h1 : ∀ σ : Equiv.Perm (Fin (Fintype.card ι - 1)),
      (if OrientedRankedTree.AncLeft (e, σ) A then
        ∫⁻ x, (validHeights (saTimes d A) (OrientedRankedTree.rankedOfPair (e, σ))).indicator 1 x *
          (saTaxa lam mu psi rho r d A * saHeights lam mu psi rho T A
            (OrientedRankedTree.rankedOfPair (e, σ)) x)
          ∂saHeightMeasure d A (OrientedRankedTree.rankedOfPair (e, σ))
      else 0) = ∫⁻ z, (if PointProcess.OrderedAs σ z then cppK lam mu psi rho r T d e A z else 0)
          ∂cppRef d e A := by
    intro σ
    have h2 : (if OrientedRankedTree.AncLeft (e, σ) A then
        ∫⁻ x, (validHeights (saTimes d A) (OrientedRankedTree.rankedOfPair (e, σ))).indicator 1 x *
          (saTaxa lam mu psi rho r d A * saHeights lam mu psi rho T A
            (OrientedRankedTree.rankedOfPair (e, σ)) x)
          ∂saHeightMeasure d A (OrientedRankedTree.rankedOfPair (e, σ))
      else 0) = ∫⁻ z, (if OrientedRankedTree.AncLeft (e, σ) A then
        (validHeights (saTimes d A) (OrientedRankedTree.rankedOfPair (e, σ))).indicator 1
            (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z) *
          (saTaxa lam mu psi rho r d A * saHeights lam mu psi rho T A
            (OrientedRankedTree.rankedOfPair (e, σ)) (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z))
      else 0) ∂cppRef d e A := by
      split_ifs with h
      · exact lintegral_saHeightMeasure_eq_cppRef d e A σ h _
      · simp
    rw [h2]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_cppRef d e A] with z hz
    exact cpp_pointwise hd0 hdT hinj e A σ z hz.1 hz.2.1
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, ← lintegral_finsetSum _ fun σ _ =>
    Measurable.ite (PointProcess.measurableSet_orderedAs σ) (measurable_cppK T d e A)
      measurable_const]
  exact lintegral_congr_ae (ae_sum_orderedAs_cppK hd0 hinj e A)

/-- The ancestors read along a labelling. -/
def ancEquiv {n : ℕ} (e : Fin n ≃ ι) : Finset ι ≃ (Fin n → Bool) where
  toFun A k := decide (e k ∈ A)
  invFun b := Finset.univ.filter fun i => b (e.symm i) = true
  left_inv A := by ext i; simp
  right_inv b := by funext k; simp

open Classical in
/-- **The mass is the sum over the planar orderings**: `2^{n-1} Z_T(d) = g(T) S(u(T))`, with `S`
the sum over the labellings and the kinds of the samples (`cppSum`), for ages in `[0, T)` with the
nonzero ones distinct. -/
theorem saMeasure_univ_eq_cppSum (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) :
    2 ^ (Fintype.card ι - 1) * saMeasure lam mu psi rho r T d univ
      = ENNReal.ofReal (bdsG lam mu psi rho T *
          (cppSum lam mu psi rho r (Fintype.card ι - 1 + 1) d).eval (agesU lam mu psi rho T)) := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have hT0 : 0 ≤ T := (hd0 (Classical.arbitrary ι)).trans (hdT _).le
  have hg : 0 ≤ bdsG lam mu psi rho T := (bdsG_pos hc1 hc2 hT0).le
  have hn : Fintype.card ι = Fintype.card ι - 1 + 1 := by
    have := Fintype.card_pos (α := ι); omega
  rw [← lintegral_one, lintegral_saMeasure T d measurable_const, Finset.mul_sum]
  simp only [mul_one]
  have hA : ∀ A : Finset ι, (2 : ℝ≥0∞) ^ (Fintype.card ι - 1) *
      (∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
        ∫⁻ x, (validHeights (saTimes d A) τ.1).indicator 1 x *
          (saTaxa lam mu psi rho r d A * saHeights lam mu psi rho T A τ.1 x)
          ∂saHeightMeasure d A τ.1 else 0)
      = ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι, ENNReal.ofReal (bdsG lam mu psi rho T *
          (cppW lam mu psi rho r (List.ofFn fun k => (d (e k), decide (e k ∈ A)))).eval
            (agesU lam mu psi rho T)) := by
    intro A
    have key := OrientedRankedTree.sum_rankedOfPair_ancLeft hn A (fun τ =>
      ∫⁻ x, (validHeights (saTimes d A) τ).indicator 1 x *
        (saTaxa lam mu psi rho r d A * saHeights lam mu psi rho T A τ x) ∂saHeightMeasure d A τ)
    calc (2 : ℝ≥0∞) ^ (Fintype.card ι - 1) *
          (∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
            ∫⁻ x, (validHeights (saTimes d A) τ.1).indicator 1 x *
              (saTaxa lam mu psi rho r d A * saHeights lam mu psi rho T A τ.1 x)
              ∂saHeightMeasure d A τ.1 else 0)
        = 2 ^ A.card * (∑ τ : RankedTrees ι, if FitsAncestors τ.1 A then
            2 ^ (Fintype.card ι - 1 - A.card) • ∫⁻ x, (validHeights (saTimes d A) τ.1).indicator 1 x *
              (saTaxa lam mu psi rho r d A * saHeights lam mu psi rho T A τ.1 x)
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
          rw [sum_ancLeft_lintegral hd0 hdT hinj e A, lintegral_cppK hp hl hpsi hd0 hdT e A]
  rw [Finset.sum_congr rfl fun A _ => hA A, Finset.sum_comm]
  have hnn : ∀ (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (b : Fin (Fintype.card ι - 1 + 1) → Bool),
      0 ≤ bdsG lam mu psi rho T *
        (cppW lam mu psi rho r (List.ofFn fun k => (d (e k), b k))).eval (agesU lam mu psi rho T) :=
    fun e b => mul_nonneg hg (cppW_eval_nonneg hp hl hpsi _ (fun k => hd0 _) (fun k => (hdT _).le))
  have hsumA : ∀ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
      (∑ A : Finset ι, ENNReal.ofReal (bdsG lam mu psi rho T *
          (cppW lam mu psi rho r (List.ofFn fun k => (d (e k), decide (e k ∈ A)))).eval
            (agesU lam mu psi rho T)))
        = ENNReal.ofReal (∑ b : Fin (Fintype.card ι - 1 + 1) → Bool, bdsG lam mu psi rho T *
          (cppW lam mu psi rho r (List.ofFn fun k => (d (e k), b k))).eval
            (agesU lam mu psi rho T)) := by
    intro e
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => hnn e b]
    exact Fintype.sum_equiv (ancEquiv e) _ _ fun A => rfl
  rw [Finset.sum_congr rfl fun e _ => hsumA e,
    ← ENNReal.ofReal_sum_of_nonneg fun e _ => Finset.sum_nonneg fun b _ => hnn e b]
  congr 1
  rw [cppSum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_finsetSum, Finset.mul_sum]

end Planar

/-! ### The general step -/

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The recursion for the normaliser given the origin**: `Z_T(d) = g(T) Ψ'(u(T)) / 2^{n-1}`, for
`BdsrParams`, `λ, ψ > 0`, ages in `[0, T)` with the nonzero (fossil) ages distinct, and at least
one sample at the present. -/
theorem fbdOriginAgesNorm_eq_rec (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    fbdOriginAgesNorm lam mu psi rho r T d
      = ENNReal.ofReal (fbdOriginAgesRec lam mu psi rho r T d) := by
  have h := saMeasure_univ_eq_cppSum hp hl hpsi hd0 hdT hinj
  have hc : Fintype.card ι - 1 + 1 = Fintype.card ι := by
    have := Fintype.card_pos (α := ι); omega
  rw [hc, cppSum_eq_derivative_agesPoly_fossilAges hd0 hinj hm] at h
  unfold fbdOriginAgesNorm fbdOriginAgesRec
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, ← h, mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)]

/-- The recursion's value given the origin is nonnegative above the oldest age. -/
theorem fbdOriginAgesRec_nonneg (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) {T : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    0 ≤ fbdOriginAgesRec lam mu psi rho r T d := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have hT0 : 0 ≤ T := (hd0 (Classical.arbitrary ι)).trans (hdT _).le
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 := ⟨Fintype.card ι - 1, by
    have := Fintype.card_pos (α := ι); omega⟩
  have key : ∀ N, N = n + 1 → ∀ (e : Fin N ≃ ι) (b : Fin N → Bool),
      0 ≤ (cppW lam mu psi rho r (List.ofFn fun k => (d (e k), b k))).eval
        (agesU lam mu psi rho T) := by
    rintro N rfl e b
    exact cppW_eval_nonneg hp hl hpsi _ (fun k => hd0 _) (fun k => (hdT _).le)
  unfold fbdOriginAgesRec
  rw [← cppSum_eq_derivative_agesPoly_fossilAges hd0 hinj hm, cppSum, eval_finsetSum]
  refine div_nonneg (mul_nonneg (bdsG_pos hc1 hc2 hT0).le (Finset.sum_nonneg fun e _ => ?_))
    (by positivity)
  rw [eval_finsetSum]
  exact Finset.sum_nonneg fun b _ => key _ hn e b

theorem le_getLastD_fossilAges {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (i : ι) :
    d i ≤ (fossilAges d).getLastD 0 := by
  by_cases hi : d i = 0
  · rw [hi]; exact getLastD_nonneg _ (fossilAges_nonneg hd0)
  have hmem : d i ∈ fossilAges d := by
    rw [fossilAges, Multiset.mem_sort, Multiset.mem_map]
    exact ⟨i, by simpa using hi, rfl⟩
  have hsorted : (fossilAges d).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  revert hmem hsorted
  generalize fossilAges d = L
  induction L using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton L s _ =>
    intro hmem hs
    rw [List.getLastD_concat]
    rw [List.pairwise_append] at hs
    rcases List.mem_append.1 hmem with h | h
    · exact hs.2.2 _ h _ (by simp)
    · simp only [List.mem_singleton] at h; rw [h]

theorem getLastD_fossilAges_eq {d : ι → ℝ} :
    (fossilAges d).getLastD 0 = 0 ∨ ∃ i, d i = (fossilAges d).getLastD 0 := by
  rcases List.eq_nil_or_concat (fossilAges d) with h | ⟨L, s, h⟩
  · left; rw [h]; rfl
  · right
    have hmem : s ∈ fossilAges d := by rw [h]; simp
    rw [fossilAges, Multiset.mem_sort, Multiset.mem_map] at hmem
    obtain ⟨i, -, hi⟩ := hmem
    exact ⟨i, by rw [hi, h, List.concat_eq_append, List.getLastD_concat]⟩

/-- **The recursion for the normaliser with the origin integrated out**:
`Z_∞(d) = Ψ(λ G(0)) / (λ 2^{n-1})`, for `BdsrParams`, `λ, ψ > 0`, nonnegative ages with the nonzero
(fossil) ages distinct, and at least one sample at the present. -/
theorem fbdAgesNorm_eq_rec (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (hm : 1 ≤ extantNum d) :
    fbdAgesNorm lam mu psi rho r d = ENNReal.ofReal (fbdAgesRec lam mu psi rho r d) := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  set a := (fossilAges d).getLastD 0 with ha
  have ha0 : 0 ≤ a := getLastD_nonneg _ (fossilAges_nonneg hd0)
  have hda := le_getLastD_fossilAges hd0
  obtain ⟨i0, hi0⟩ : ∃ i, d i = 0 := by
    have : (Finset.univ.filter fun i => d i = 0).Nonempty := by
      rw [← Finset.card_pos]; exact hm
    obtain ⟨i, hi⟩ := this
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  have hiff : ∀ T, T ∈ originsAbove d ↔ a ≤ T := by
    intro T
    simp only [originsAbove, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_const]
    constructor
    · intro h
      rcases getLastD_fossilAges_eq (d := d) with h0 | ⟨j, hj⟩
      · rw [← ha] at h0; rw [h0, ← hi0]; exact (h i0).2
      · rw [← ha] at hj; rw [← hj]; exact (h j).2
    · intro h i; exact ⟨hd0 i, (hda i).trans h⟩
  -- integrability and nonnegativity of the recursion above `a`
  have hint : IntegrableOn (fun T => fbdOriginAgesRec lam mu psi rho r T d) (Ioi a) := by
    set P := derivative (agesPoly lam mu psi rho r (extantNum d) (fossilAges d))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ))
      (b := lam * bdsGTail lam mu psi rho 0)).exists_bound_of_continuousOn P.continuous.continuousOn
    have := (integrableOn_bdsG_Ioi hc1 hc2 ha0).bdd_mul
      (f := fun x => P.eval (agesU lam mu psi rho x)) (c := C)
      ((P.continuous.measurable.comp measurable_agesU).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        hC _ (agesU_mem hl hc1 hc2 (ha0.trans (le_of_lt hx))))
    unfold fbdOriginAgesRec
    rw [IntegrableOn]
    refine Integrable.div_const ?_ _
    simpa only [mul_comm] using this
  have hnn : ∀ T ∈ Ioi a, 0 ≤ fbdOriginAgesRec lam mu psi rho r T d := fun T hT =>
    fbdOriginAgesRec_nonneg hp hl hpsi hd0 (fun i => (hda i).trans_lt hT) hinj hm
  rw [fbdAgesNorm_eq, ← integral_fbdOriginAgesRec hl hpsi hp.rho_nonneg hd0 hm, ← ha,
    ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi hnn),
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ T ∂(volume : Measure ℝ), T ≠ a := by
    rw [ae_iff]; simp
  filter_upwards [hne] with T hT
  rcases lt_or_gt_of_ne hT with h | h
  · rw [indicator_of_notMem (show T ∉ Ioi a from not_lt.2 h.le)]
    by_cases h0 : T ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h0, indicator_of_notMem (fun hm => absurd ((hiff T).1 hm) (not_le.2 h))]
    · rw [indicator_of_notMem h0]
  · rw [indicator_of_mem (show T ∈ Ioi a from h),
      indicator_of_mem (show T ∈ Ioi (0 : ℝ) from lt_of_le_of_lt ha0 h),
      indicator_of_mem ((hiff T).2 h.le)]
    exact fbdOriginAgesNorm_eq_rec hp hl hpsi hd0 (fun i => (hda i).trans_lt h) hinj hm

end Main

end PhyloLean
