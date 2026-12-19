import PhyloLean.Coalescent.Skyline
import PhyloLean.Coalescent.Support

/-!
# The density of the classic skyline as a sum over intervals

The classic skyline's density along a history (`skyStepDens`, `Coalescent/Skyline.lean`) is the
product over the coalescences of the constant-size step density at the size of each. This file
puts it in the textbook form: with `x_0 < … < x_{n-2}` the coalescence heights, `τ_0 < … < τ_m` the
events (`0`, the sampling ages, the coalescences) and `k_i` the lineages in `(τ_i, τ_{i+1})`,

  `∏_{c<n-1} θ_c⁻¹ · exp(-∑_{i<m} C(k_i, 2) (τ_{i+1} - τ_i) / θ_{c_i})`,

`c_i` the number of coalescences by `τ_i`: each interval has the size of the coalescence that ends
the wait it belongs to.

The route is through the intensity of a size that changes at the coalescence heights
(`skyIntensity`): on `(x_{c-1}, x_c]` it has slope `1/θ_c`, so it is the intensity of every
coalescence, and `histExp_eq_sum_intervals` applies to it.

| Object | Meaning |
|---|---|
| `skyLow x c` | `x_{c-1}`, the height after which the `c`-th coalescence is waited for; `0` for the first |
| `skyIntensity θ x` | the intensity of the size `θ_c` on `(x_{c-1}, x_c]` |
| `skyEpoch x u` | `c_u`, the number of coalescences by `u` |
| `skyTreeDens θ s t₀` | the density on tree space, `treeDensOf (skyStepDens θ) s t₀` |

| Theorem | Statement |
|---|---|
| `histDensIdx_stepDens_eq` | along a history, constant sizes for each step give `∏ θ⁻¹ · exp(-histExp I)` for an `I` of slope `1/θ` over each wait |
| `skyTreeDens_eq_intervals` | **the interval form** at every tree on all the tips with distinct heights sampled at `s ≥ 0` |
| `skyTreeDens_ne_zero_of_sampledAt`, `ae_skyTreeDens_ne_zero` | the density is positive there, so `refMeasure s`-almost everywhere |
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Along a history -/

/-- **The density along a history, for a constant size at each step.** If the `j`-th coalescence,
with `k - 1 - j` more to come, has the size `ϑ (k - 1 - j)`, and `I` has slope `1 / ϑ (k - 1 - j)`
from the previous coalescence to the `j`-th, the density is `∏ ϑ⁻¹ · exp(-histExp I)`. -/
theorem histDensIdx_stepDens_eq {ϑ : ℕ → ℝ} (hϑ : ∀ j, 0 < ϑ j) {I : ℝ → ℝ} (hI : Monotone I) :
    ∀ (k : ℕ) (𝒜 : Finset (Finset ι)) (T : Gen ι) (t₀ : ℝ) (L : List (Sym2 (Finset ι)))
      (x : Fin k → ℝ), histOK k 𝒜 T t₀ L x →
      (∀ (j : Fin k) (a : ℝ), t₀ ≤ a → (∀ i < j, x i ≤ a) → a ≤ x j →
        I (x j) - I a = (x j - a) / ϑ (k - 1 - j)) →
      histDensIdx (fun j => (stepDens (ϑ j) :
          Finset (Finset ι) → Gen ι → ℝ → Sym2 (Finset ι) → ℝ → ℝ≥0∞)) k 𝒜 T t₀ L x
        = ENNReal.ofReal ((∏ j : Fin k, (ϑ (k - 1 - j))⁻¹) *
            Real.exp (-histExp I k 𝒜 T t₀ L x))
  | 0, _, _, _, _, _ => fun _ _ => by simp [histDensIdx, histExp]
  | _ + 1, _, _, _, [], _ => fun h => h.elim
  | k + 1, 𝒜, T, t₀, p :: L, x => fun h hlin => by
    have h0 : t₀ < x 0 := (le_pairStart T t₀ p).trans_lt h.1
    have hlin' : ∀ (j : Fin k) (a : ℝ), x 0 ≤ a → (∀ i < j, x i.succ ≤ a) → a ≤ x j.succ →
        I (x j.succ) - I a = (x j.succ - a) / ϑ (k - 1 - j) := by
      intro j a ha hlt haj
      have e := hlin j.succ a (h0.le.trans ha) (fun i hi => by
        induction i using Fin.cases with
        | zero => exact ha
        | succ i' => exact hlt i' (Fin.succ_lt_succ_iff.1 hi)) haj
      rw [e]
      congr 2
      simp only [Fin.val_succ]
      omega
    have hlin0 : ∀ a, t₀ ≤ a → a ≤ x 0 → I (x 0) - I a = (x 0 - a) / ϑ k := by
      intro a ha hb
      have e := hlin 0 a ha (fun i hi => absurd hi (Fin.not_lt_zero i)) hb
      simpa using e
    simp only [histDensIdx, histExp]
    rw [histDensIdx_stepDens_eq hϑ hI k _ _ _ L _ h.2 hlin', stepDens, firstRingDens, if_pos h.1,
      ← ENNReal.ofReal_mul (by have := hϑ k; positivity)]
    congr 1
    have hsum : ∑ q ∈ pairsOf 𝒜, max (I (x 0) - I (pairStart T t₀ q)) 0
        = (∑ q ∈ pairsOf 𝒜, max (x 0 - pairStart T t₀ q) 0) / ϑ k := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : pairStart T t₀ q ≤ x 0
      · rw [hlin0 _ (le_pairStart T t₀ q) hq,
          max_eq_left (div_nonneg (sub_nonneg.2 hq) (hϑ k).le), max_eq_left (sub_nonneg.2 hq)]
      · push Not at hq
        rw [max_eq_right (sub_nonpos.2 (hI hq.le)), max_eq_right (by linarith), zero_div]
    have hprod : ∏ j : Fin (k + 1), (ϑ (k + 1 - 1 - j))⁻¹
        = (ϑ k)⁻¹ * ∏ j : Fin k, (ϑ (k - 1 - j))⁻¹ := by
      rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun j _ => ?_)
      congr 2
      simp only [Fin.val_succ]
      omega
    rw [hprod, hsum, mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    ring

/-! ### The intensity of a size that changes at the coalescences -/

/-- `x_{c-1}`: the height after which the `c`-th coalescence is waited for; `0` for the first. -/
noncomputable def skyLow {k : ℕ} (x : Fin k → ℝ) (c : Fin k) : ℝ :=
  if h : (c : ℕ) = 0 then 0 else x ⟨c - 1, by omega⟩

/-- The intensity of the size `θ_c` on `(x_{c-1}, x_c]`: slope `1/θ_c` there, flat past the last
coalescence. -/
noncomputable def skyIntensity {k : ℕ} (θ : ℕ → ℝ) (x : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ c : Fin k, (max (skyLow x c) (min t (x c)) - skyLow x c) / θ c

theorem skyIntensity_mono {k : ℕ} {θ : ℕ → ℝ} (hθ : ∀ c, 0 < θ c) (x : Fin k → ℝ) :
    Monotone (skyIntensity θ x) := fun _ _ hab =>
  Finset.sum_le_sum fun c _ => div_le_div_of_nonneg_right
    (sub_le_sub_right (max_le_max le_rfl (min_le_min_right _ hab)) _) (hθ c).le

theorem le_skyLow {k : ℕ} {x : Fin k → ℝ} (hx : Monotone x) {c c' : Fin k} (h : c' < c) :
    x c' ≤ skyLow x c := by
  have hc : (c : ℕ) ≠ 0 := by have := Fin.lt_def.1 h; omega
  unfold skyLow
  rw [dif_neg hc]
  exact hx (Fin.le_def.2 (by simp only; have := Fin.lt_def.1 h; omega))

theorem skyLow_ge {k : ℕ} {x : Fin k → ℝ} (hx : Monotone x) {c c' : Fin k} (h : c < c') :
    x c ≤ skyLow x c' := by
  have hc : (c' : ℕ) ≠ 0 := by have := Fin.lt_def.1 h; omega
  unfold skyLow
  rw [dif_neg hc]
  exact hx (Fin.le_def.2 (by simp only; have := Fin.lt_def.1 h; omega))

/-- **Over a wait the intensity has slope `1/θ_c`**: for `x_{c-1} ≤ a ≤ b ≤ x_c`,
`I b - I a = (b - a) / θ_c`. -/
theorem skyIntensity_sub {k : ℕ} (θ : ℕ → ℝ) {x : Fin k → ℝ} (hx : Monotone x) (c : Fin k)
    {a b : ℝ} (ha : skyLow x c ≤ a) (hab : a ≤ b) (hb : b ≤ x c) :
    skyIntensity θ x b - skyIntensity θ x a = (b - a) / θ c := by
  unfold skyIntensity
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c]
  · rw [min_eq_left hb, min_eq_left (hab.trans hb), max_eq_right (ha.trans hab), max_eq_right ha]
    ring
  · intro c' _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := le_skyLow hx h
      rw [min_eq_right (h1.trans (ha.trans hab)), min_eq_right (h1.trans ha)]
      ring
    · have h1 := skyLow_ge hx h
      rw [max_eq_left ((min_le_left _ _).trans (hb.trans h1)),
        max_eq_left ((min_le_left _ _).trans ((hab.trans hb).trans h1))]
      ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `c_u`: the number of coalescences by the height `u`. -/
noncomputable def skyEpoch {k : ℕ} (x : Fin k → ℝ) (u : ℝ) : ℕ :=
  (Finset.univ.filter fun j => x j ≤ u).card

/-- For increasing heights, the coalescences by `u` are the first `c_u`. -/
theorem le_iff_lt_skyEpoch {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x) (u : ℝ) (j : Fin k) :
    x j ≤ u ↔ (j : ℕ) < skyEpoch x u := by
  unfold skyEpoch
  constructor
  · intro h
    have hsub : Finset.Iic j ⊆ Finset.univ.filter fun i => x i ≤ u := fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hx.monotone (Finset.mem_Iic.1 hi)).trans h⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hn
    push Not at hn
    have hsub : (Finset.univ.filter fun i => x i ≤ u) ⊆ Finset.Iio j := fun i hi => by
      refine Finset.mem_Iio.2 (lt_of_not_ge fun hji => ?_)
      exact absurd ((Finset.mem_filter.1 hi).2) (not_le.2 (hn.trans_le (hx.monotone hji)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-! ### The density on tree space -/

/-- The density of the classic skyline on tree space. -/
noncomputable def skyTreeDens (θ : ℕ → ℝ) (s : ι → ℝ) (t₀ : ℝ) : TimeTree ι → ℝ≥0∞ :=
  treeDensOf (skyStepDens θ) s t₀

/-- **The density of the classic skyline, as a sum over intervals**, at every time-tree on all the
tips with distinct node heights sampled at the ages `s ≥ 0`:
`∏_{c<n-1} θ_c⁻¹ · exp(-∑_{i<m} C(k_i, 2) (τ_{i+1} - τ_i) / θ_{c_i})`. -/
theorem skyTreeDens_eq_intervals [Nonempty ι] {θ : ℕ → ℝ} (hθ : ∀ c, 0 < θ c) {s : ι → ℝ}
    (hs : ∀ a, 0 ≤ s a) {t : TimeTree ι} (h : SampledAt s t) :
    skyTreeDens θ s 0 t = ENNReal.ofReal
      ((∏ j : Fin (Fintype.card ι - 1), (θ j)⁻¹) * Real.exp (-
        ∑ i ∈ Finset.range (eventCount s (rankHeights t.toGen (Fintype.card ι - 1))),
          ((intervalLineages s (rankHeights t.toGen (Fintype.card ι - 1)) i).choose 2 : ℝ) *
            ((eventTime s (rankHeights t.toGen (Fintype.card ι - 1)) (i + 1)
                - eventTime s (rankHeights t.toGen (Fintype.card ι - 1)) i)
              / θ (skyEpoch (rankHeights t.toGen (Fintype.card ι - 1))
                  (eventTime s (rankHeights t.toGen (Fintype.card ι - 1)) i))))) := by
  classical
  obtain ⟨ht, hd, hst⟩ := h
  obtain rfl : s = fun a => t.toGen a a := funext fun a => (hst a).symm
  have hr : (t.toRanked hd).tips = Finset.univ := by rw [TimeTree.tips_toRanked]; exact ht
  have he := rankedOfGen_eq t ht rfl hd
  have hOK := histOK_tree t ht hd hs
  obtain ⟨hL, -, -⟩ := historyOf_spec (t.toRanked hd) hr
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hc : (singletons ι).card = Fintype.card ι - 1 + 1 := by rw [card_singletons_eq]; omega
  set x := rankHeights t.toGen (Fintype.card ι - 1) with hxdef
  set s : ι → ℝ := fun a => t.toGen a a with hsdef
  have hxs : StrictMono x := strictMono_rankHeights_toGen t ht hd
  have hx0 : ∀ j, 0 < x j := histOK_lt _ _ _ _ _ _ hOK
  unfold skyTreeDens treeDensOf
  rw [Finset.sum_eq_single ⟨_, hr⟩]
  rotate_left
  · intro r _ hne
    rw [if_neg]
    rw [he]
    intro h
    exact hne (Subtype.ext (Option.some_inj.1 h).symm)
  · intro h; exact absurd (Finset.mem_univ _) h
  rw [if_pos he]
  unfold rankDensOf
  have hlin : ∀ (j : Fin (Fintype.card ι - 1)) (a : ℝ), 0 ≤ a → (∀ i < j, x i ≤ a) → a ≤ x j →
      skyIntensity θ x (x j) - skyIntensity θ x a
        = (x j - a) / (fun j => θ (Fintype.card ι - 2 - j)) (Fintype.card ι - 1 - 1 - j) := by
    intro j a ha hlt haj
    have hlow : skyLow x j ≤ a := by
      unfold skyLow
      split_ifs with hj
      · exact ha
      · exact hlt _ (Fin.lt_def.2 (by simp only; omega))
    rw [skyIntensity_sub θ hxs.monotone j hlow haj le_rfl]
    have e : Fintype.card ι - 2 - (Fintype.card ι - 1 - 1 - (j : ℕ)) = j := by omega
    simp only [e]
  have hD := histDensIdx_stepDens_eq (ι := ι) (ϑ := fun j => θ (Fintype.card ι - 2 - j))
    (fun j => hθ _) (skyIntensity_mono hθ x) _ _ _ _ _ _ hOK hlin
  have hE := histExp_eq_sum_intervals (skyIntensity_mono hθ x) hs hL hOK
  rw [← histDensIdx_eq_histDensOf (skyStepDens_idx θ) _ _ _ _ _ _ valid_singletons hL hc, hD, hE]
  refine congrArg ENNReal.ofReal (congrArg₂ (· * ·) ?_ (congrArg (fun z => Real.exp (-z)) ?_))
  · refine Finset.prod_congr rfl fun j _ => ?_
    have e : Fintype.card ι - 2 - (Fintype.card ι - 1 - 1 - (j : ℕ)) = j := by omega
    simp only [e]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have him := Finset.mem_range.1 hi
    by_cases h2 : (intervalLineages s x i).choose 2 = 0
    · simp [h2]
    congr 1
    -- the coalescences by `τ_i` are not all of them
    have hlt : skyEpoch x (eventTime s x i) < Fintype.card ι - 1 := by
      by_contra hge
      push Not at hge
      apply h2
      refine Nat.choose_eq_zero_of_lt ?_
      unfold intervalLineages lineagesAfter
      have h1 : (Finset.univ.filter fun a => s a ≤ eventTime s x i).card ≤ Fintype.card ι :=
        Finset.card_filter_le _ _
      change _ - skyEpoch x (eventTime s x i) < 2
      omega
    set c : Fin (Fintype.card ι - 1) := ⟨_, hlt⟩
    have hpt : ∀ v ∈ eventPoints s x, 0 ≤ v := by
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact le_rfl
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv; exact hs a
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv; exact (hx0 j).le
    have hτ0 : 0 ≤ eventTime s x i := by
      rw [eventTime_eq_getElem s x (by omega)]
      exact hpt _ ((Finset.mem_sort _).1 (List.getElem_mem _))
    have hlow : skyLow x c ≤ eventTime s x i := by
      unfold skyLow
      split_ifs with hc0
      · exact hτ0
      · exact (le_iff_lt_skyEpoch hxs _ _).2 (show (c : ℕ) - 1 < (c : ℕ) by omega)
    have hup : eventTime s x (i + 1) ≤ x c := by
      have hgt : eventTime s x i < x c := by
        by_contra hle
        push Not at hle
        have := (le_iff_lt_skyEpoch hxs _ c).1 hle
        simp only [c] at this
        omega
      obtain ⟨p, hp, hpx⟩ := exists_eventTime s x (height_mem_eventPoints s x c)
      rw [← hpx]
      rcases lt_or_ge i p with hip | hip
      · rcases (Nat.succ_le_of_lt hip).lt_or_eq with h' | h'
        · exact (eventTime_lt s x h' hp).le
        · exact le_of_eq (congrArg _ h')
      · rcases hip.lt_or_eq with h' | h'
        · exact absurd (eventTime_lt s x h' (by omega)) (not_lt.2 (by rw [hpx]; exact hgt.le))
        · subst h'; exact absurd hpx hgt.ne
    exact skyIntensity_sub θ hxs.monotone c hlow (eventTime_lt s x (Nat.lt_succ_self i) him).le hup

/-- The classic skyline's density is positive at every tree sampled at `s ≥ 0`. -/
theorem skyTreeDens_ne_zero_of_sampledAt [Nonempty ι] {θ : ℕ → ℝ} (hθ : ∀ c, 0 < θ c) {s : ι → ℝ}
    (hs : ∀ a, 0 ≤ s a) {t : TimeTree ι} (h : SampledAt s t) : skyTreeDens θ s 0 t ≠ 0 := by
  rw [skyTreeDens_eq_intervals hθ hs h]
  exact ENNReal.ofReal_ne_zero_iff.2 (mul_pos (Finset.prod_pos fun j _ => inv_pos.2 (hθ _))
    (Real.exp_pos _))

/-- The classic skyline's density is positive `refMeasure s`-almost everywhere. -/
theorem ae_skyTreeDens_ne_zero [Nonempty ι] {θ : ℕ → ℝ} (hθ : ∀ c, 0 < θ c) {s : ι → ℝ}
    (hs : ∀ a, 0 ≤ s a) : ∀ᵐ t ∂refMeasure s, skyTreeDens θ s 0 t ≠ 0 :=
  (ae_sampledAt_refMeasure s).mono fun _ h => skyTreeDens_ne_zero_of_sampledAt hθ hs h

end PhyloLean
