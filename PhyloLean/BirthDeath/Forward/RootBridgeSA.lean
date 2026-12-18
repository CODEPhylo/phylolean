import PhyloLean.BirthDeath.Forward.RootSA
import PhyloLean.BirthDeath.Forward.RootPlanarSA

/-!
# The fixed-root bridge: two lineages at the root age, labelled

The reconstructed tree of two independent lineages of the process with removal probability `r`,
started at the root age `R`, on the event that both leave samples, `n` in all, labelled uniformly
at random (`bdsrRootLabelled`). The sampling times `d` and the sampled-ancestor tree have the
density `2 ^ (n - 1) / n! · g(R)²` times `saRootMeasure d R` of
`BirthDeath/SampledAncestorsRootAge`, with respect to `δ₀ + Leb` on each sampling time in `[0, R]`
(`lintegral_bdsrRootLabelled`). This holds at every `R > 0`, not for almost every `R`: it is
proved directly from the planar density of the two lineages (`RootPlanarSA`) and the labelled
pipeline of `LabelledSA` with the root gap pinned, rather than by disintegrating the law from an
origin (`RootSA`) over the root age, which determines the conditional law only almost everywhere.

`saRootMeasure d R` carries no factor for the root, so the constant here is `g(R)²`: the product
of the two stems. Conditioning on both sides sampled divides by `(1 - p₀(R))²`
(`RootLawSA`); Gavryushkina et al. (2014) eq. (3) writes the same with a factor `λ` in the density
and in the normaliser.

| Object | Meaning |
|---|---|
| `pinTop x y` | the heights `y` with the top one replaced by `x` |
| `rootPinInt … x h F A τ` | the integrand of `LabelledSA` with the root height pinned at `x` |
| `bdsrRootLabelled hp R` | the labelled law of the sampling times and the tree of two lineages at `R`, both sampled |

| Theorem | Statement |
|---|---|
| `rootPin_planarOf` | the pinned planar density at the planar tree of a ranked tree |
| `bdsrRoot_labelled_aux` | the bridge with the root gap integrated over `[x, x + 1]` |
| `lintegral_bdsrRoot_tips` | the sampling times are in `[0, R]` |
| `lintegral_bdsrRootLabelled` | **the fixed-root bridge: the density is `2 ^ (n - 1) / n! · g(R)² · saRootMeasure d R`** |
| `lintegral_bdsrRootLabelled_eq_saRootPrior` | the same with the tree from the probability law `saRootPrior d R` |
| `bdsrRootLabelled_univ` | the mass is the probability that both lineages leave samples, `n` in all |
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {lam mu psi rho r : ℝ}

/-! ### Heights with the top rank pinned -/

/-- The heights `y` in order of rank with the top one replaced by `x`. -/
def pinTop (x : ℝ) (y : Fin (Fintype.card ι - 1) → ℝ) : Fin (Fintype.card ι - 1) → ℝ :=
  rootHeights x (lowerHeights y)

theorem measurable_pinTop (x : ℝ) : Measurable (pinTop (ι := ι) x) :=
  measurable_rootHeights.comp (measurable_const.prodMk measurable_lowerHeights)

theorem pinTop_rootHeights (x R : ℝ) (y : Fin (Fintype.card ι - 2) → ℝ) :
    pinTop x (rootHeights R y) = rootHeights x y := by
  rw [pinTop, lowerHeights_rootHeights]

theorem pinTop_apply_of_lt (x : ℝ) (y : Fin (Fintype.card ι - 1) → ℝ)
    {j : Fin (Fintype.card ι - 1)} (hj : (j : ℕ) < Fintype.card ι - 2) : pinTop x y j = y j := by
  simp [pinTop, rootHeights, lowerHeights, hj]

theorem pinTop_apply_of_not_lt (x : ℝ) (y : Fin (Fintype.card ι - 1) → ℝ)
    {j : Fin (Fintype.card ι - 1)} (hj : ¬ (j : ℕ) < Fintype.card ι - 2) : pinTop x y j = x := by
  simp [pinTop, rootHeights, hj]

theorem topHeight_eq (y : Fin (Fintype.card ι - 1) → ℝ) {j : Fin (Fintype.card ι - 1)}
    (hj : (j : ℕ) = Fintype.card ι - 2) : topHeight y = y j := by
  have h : Fintype.card ι - 2 < Fintype.card ι - 1 := hj ▸ j.isLt
  simp only [topHeight, h, ↓reduceDIte]
  exact congrArg y (Fin.ext hj.symm)

theorem setGap_planarOf {m : ℕ} (c : ι → ℝ) (e : Fin (m + 1) ≃ ι) (H : Fin m → ℝ) {k : ℕ}
    (hk : k < m) (x : ℝ) :
    PlanarVec.setGap k x (planarOf c e H) = planarOf c e (Function.update H ⟨k, hk⟩ x) := by
  funext i
  rcases i with i | j
  · rfl
  · simp only [PlanarVec.setGap, planarOf, Function.update_apply]
    by_cases hj : (j : ℕ) = k
    · have : j = ⟨k, hk⟩ := Fin.ext hj
      simp [this]
    · have : j ≠ ⟨k, hk⟩ := fun h => hj (congrArg Fin.val h)
      simp [hj, this]

theorem tiedTimes_update {m : ℕ} (e : Fin (m + 1) ≃ ι) {D : Finset ℕ} {k : ℕ} (hk : k < m)
    (hkD : k ∉ D) (d : ι → ℝ) (H : Fin m → ℝ) (x : ℝ) :
    tiedTimes e D d (Function.update H ⟨k, hk⟩ x) = tiedTimes e D d H := by
  funext a
  unfold tiedTimes
  split_ifs with h1 h2
  · have hne : (⟨e.symm a, h2⟩ : Fin m) ≠ ⟨k, hk⟩ := fun h => hkD (by
      have := congrArg Fin.val h
      simp only at this
      rwa [← this])
    rw [Function.update_of_ne hne]
  · rfl
  · rfl

theorem update_comp_eq_pinTop (π : Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)) {k : ℕ}
    (hk : k < Fintype.card ι - 1) (htop : (π ⟨k, hk⟩ : ℕ) = Fintype.card ι - 2) (x : ℝ)
    (y : Fin (Fintype.card ι - 1) → ℝ) :
    Function.update (y ∘ π) ⟨k, hk⟩ x = pinTop x y ∘ π := by
  funext j
  by_cases hj : j = ⟨k, hk⟩
  · subst hj
    rw [Function.update_self, Function.comp_apply, pinTop_apply_of_not_lt _ _ (by omega)]
  · have h1 := (π j).isLt
    have h2 : (π j : ℕ) ≠ Fintype.card ι - 2 := fun h =>
      hj (π.injective (Fin.ext (h.trans htop.symm)))
    rw [Function.update_of_ne hj, Function.comp_apply, Function.comp_apply,
      pinTop_apply_of_lt _ _ (by omega)]

/-! ### The integrand with the root pinned -/

section Integrand

variable [Nonempty ι]

variable (lam mu psi rho r) in
/-- The integrand of `saMeasure` with origin `h` at the heights with the top one replaced by `x`,
on the heights whose top one is in `[x, x + 1]`. -/
noncomputable def rootPinInt (x h : ℝ) (F : (ι → ℝ) × SATree ι → ℝ≥0∞) (A : Finset ι)
    (τ : RankedTree ι) (z : (ι → ℝ) × (Fin (Fintype.card ι - 1) → ℝ)) : ℝ≥0∞ :=
  (Icc x (x + 1)).indicator 1 (topHeight z.2) *
    saIntegrand lam mu psi rho r h F A τ (z.1, pinTop x z.2)

theorem measurable_rootPinInt (x h : ℝ) {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F)
    (A : Finset ι) (τ : RankedTree ι) : Measurable (rootPinInt lam mu psi rho r x h F A τ) :=
  ((measurable_one.indicator measurableSet_Icc).comp (measurable_topHeight.comp measurable_snd)).mul
    ((measurable_saIntegrand h hF A τ).comp
      (measurable_fst.prodMk ((measurable_pinTop x).comp measurable_snd)))

theorem rootPinInt_eq_zero_of_not_strictMono (hn : 2 ≤ Fintype.card ι) (x h : ℝ)
    (F : (ι → ℝ) × SATree ι → ℝ≥0∞) (A : Finset ι) (τ : RankedTree ι) (d : ι → ℝ)
    {y : Fin (Fintype.card ι - 1) → ℝ} (hy : ¬ StrictMono y) :
    rootPinInt lam mu psi rho r x h F A τ (d, y) = 0 := by
  unfold rootPinInt
  by_cases hI : topHeight y ∈ Icc x (x + 1)
  swap
  · rw [indicator_of_notMem hI, zero_mul]
  by_cases hP : pinTop x y ∈ posIncr (Fintype.card ι - 1)
  swap
  · rw [saIntegrand_eq_zero h F A τ (z := (d, pinTop x y)) hP, mul_zero]
  exfalso
  apply hy
  intro i j hij
  have hij' : (i : ℕ) < j := hij
  have hj1 := j.isLt
  by_cases hj : (j : ℕ) < Fintype.card ι - 2
  · have hi : (i : ℕ) < Fintype.card ι - 2 := by omega
    have := hP.1 hij
    rwa [pinTop_apply_of_lt _ _ hi, pinTop_apply_of_lt _ _ hj] at this
  · have hi : (i : ℕ) < Fintype.card ι - 2 := by omega
    have := hP.1 hij
    rw [pinTop_apply_of_lt _ _ hi, pinTop_apply_of_not_lt _ _ hj] at this
    have ht : topHeight y = y j := topHeight_eq y (by omega)
    rw [ht] at hI
    exact this.trans_le hI.1

theorem rootPinInt_eq_zero_of_nonpos {x : ℝ} (hx : 0 < x) (h : ℝ)
    (F : (ι → ℝ) × SATree ι → ℝ≥0∞) (A : Finset ι) (τ : RankedTree ι) (d : ι → ℝ)
    {y : Fin (Fintype.card ι - 1) → ℝ} (hy : ∃ j, y j ≤ 0) :
    rootPinInt lam mu psi rho r x h F A τ (d, y) = 0 := by
  obtain ⟨j, hj0⟩ := hy
  unfold rootPinInt
  have hj1 := j.isLt
  by_cases hj : (j : ℕ) < Fintype.card ι - 2
  · rw [saIntegrand_eq_zero h F A τ (z := (d, pinTop x y)) fun hP => by
      have : 0 < pinTop x y j := hP.2 j
      rw [pinTop_apply_of_lt _ _ hj] at this
      exact absurd this (not_lt.2 hj0), mul_zero]
  · have ht : topHeight y = y j := topHeight_eq y (by omega)
    rw [indicator_of_notMem (by rw [ht]; exact fun hI => absurd (hx.trans_le hI.1) (not_lt.2 hj0)),
      zero_mul]

theorem rootPinInt_rootHeights (hn : 2 ≤ Fintype.card ι) (x h : ℝ)
    (F : (ι → ℝ) × SATree ι → ℝ≥0∞) (A : Finset ι) (τ : RankedTree ι) (d : ι → ℝ) (R : ℝ)
    (y : Fin (Fintype.card ι - 2) → ℝ) :
    rootPinInt lam mu psi rho r x h F A τ (d, rootHeights R y)
      = (Icc x (x + 1)).indicator 1 R *
        saIntegrand lam mu psi rho r h F A τ (d, rootHeights x y) := by
  rw [rootPinInt, topHeight_rootHeights hn, pinTop_rootHeights]

open Classical in
/-- **One ordering of the gaps with the root gap pinned**: the pinned planar density at a labelled
tree with increasing heights `y` is the integrand of `saMeasure` at the heights with the top one
replaced by `x`, when gap `k` has the top rank and `y`'s top height is in `[x, x + 1]`; and `0`
when gap `k` does not have the top rank. -/
theorem rootPin_planarOf (hp : BdsrParams lam mu psi rho r) {x : ℝ} (h : ℝ)
    (F : (ι → ℝ) × SATree ι → ℝ≥0∞)
    (p : (Fin (Fintype.card ι - 1 + 1) ≃ ι) × (Fin (Fintype.card ι - 1) ≃ Fin (Fintype.card ι - 1)))
    {D : Finset ℕ} (hD : ∀ k ∈ D, k < Fintype.card ι - 1) {k : ℕ} (hk : k < Fintype.card ι - 1)
    (hkD : k ∉ D) (d : ι → ℝ) {y : Fin (Fintype.card ι - 1) → ℝ} (hmono : StrictMono y)
    (hy : ∀ a j, d a ≠ y j) (hdx : ∀ a, d a ≠ x) :
    (∏ a, saWeight rho psi (ancImage p.1 D) a (d a)) *
        (rootPin lam mu psi rho r (Fintype.card ι - 1) k D x h
            (planarOf (tiedTimes p.1 D d (y ∘ p.2)) p.1 (y ∘ p.2)) *
          F (tipsOf p.1 (PlanarVec.setGap k x
              (planarOf (tiedTimes p.1 D d (y ∘ p.2)) p.1 (y ∘ p.2))),
            saOf p.1 (PlanarVec.setGap k x
              (planarOf (tiedTimes p.1 D d (y ∘ p.2)) p.1 (y ∘ p.2)))))
      = if (p.2 ⟨k, hk⟩ : ℕ) = Fintype.card ι - 2 then
          (Icc x (x + 1)).indicator 1 (topHeight y) *
            (if OrientedRankedTree.AncLeft p (ancImage p.1 D) then
              2 ^ (ancImage p.1 D).card * saIntegrand lam mu psi rho r h F (ancImage p.1 D)
                (OrientedRankedTree.rankedOfPair p)
                (saSubst (OrientedRankedTree.rankedOfPair p) (ancImage p.1 D) d (pinTop x y),
                  pinTop x y)
            else 0)
        else 0 := by
  have hn2 : Fintype.card ι - 2 < Fintype.card ι - 1 := by omega
  set c := tiedTimes p.1 D d (y ∘ p.2) with hc
  have hgap : (planarOf c p.1 (y ∘ p.2)).gapH k = y (p.2 ⟨k, hk⟩) := by
    rw [gapH_planarOf _ _ _ hk]; rfl
  rw [rootPin, setGap_planarOf c p.1 (y ∘ p.2) hk x, hgap]
  by_cases htop : (p.2 ⟨k, hk⟩ : ℕ) = Fintype.card ι - 2
  · rw [ite_eq_left htop, ← topHeight_eq y htop, update_comp_eq_pinTop p.2 hk htop]
    set y' := pinTop x y with hy'
    have hc' : c = tiedTimes p.1 D d (y' ∘ p.2) := by
      rw [hy', ← update_comp_eq_pinTop p.2 hk htop, tiedTimes_update _ hk hkD]
    by_cases hm' : StrictMono y'
    · have hroot : PlanarVec.RootAt k (planarOf c p.1 (y' ∘ p.2)) := by
        intro j hj hjk
        rw [gapH_planarOf _ _ _ hj, gapH_planarOf _ _ _ hk]
        refine hm' ?_
        rw [Fin.lt_def, htop]
        have h1 := (p.2 ⟨j, hj⟩).isLt
        have h2 : (p.2 ⟨j, hj⟩ : ℕ) ≠ Fintype.card ι - 2 := fun h =>
          hjk (congrArg Fin.val (p.2.injective (Fin.ext (h.trans htop.symm))))
        omega
      rw [indicator_of_mem (s := {w | PlanarVec.RootAt k w}) hroot]
      have hyd : ∀ a j, d a ≠ y' j := by
        intro a j
        by_cases hj : (j : ℕ) < Fintype.card ι - 2
        · rw [hy', pinTop_apply_of_lt _ _ hj]; exact hy a j
        · rw [hy', pinTop_apply_of_not_lt _ _ hj]; exact hdx a
      have key := planarOf_sa_pointwise hp h F p hD d hm' hyd
      rw [← hc'] at key
      rw [← key]
      ring
    · have hz : saIntegrand lam mu psi rho r h F (ancImage p.1 D)
          (OrientedRankedTree.rankedOfPair p)
          (saSubst (OrientedRankedTree.rankedOfPair p) (ancImage p.1 D) d y', y') = 0 :=
        saIntegrand_eq_zero h F _ _ (z := (_, y')) fun hmem => hm' hmem.1
      have hnr : ¬ PlanarVec.RootAt k (planarOf c p.1 (y' ∘ p.2)) := by
        intro hr
        apply hm'
        intro i j hij
        have hij' : (i : ℕ) < j := hij
        have hj1 := j.isLt
        by_cases hj : (j : ℕ) < Fintype.card ι - 2
        · have hi : (i : ℕ) < Fintype.card ι - 2 := by omega
          rw [hy', pinTop_apply_of_lt _ _ hi, pinTop_apply_of_lt _ _ hj]
          exact hmono hij
        · have hjk : j = p.2 ⟨k, hk⟩ := Fin.ext (by omega)
          have hne : ((p.2.symm i : Fin _) : ℕ) ≠ k := fun hk' => by
            have : p.2.symm i = ⟨k, hk⟩ := Fin.ext hk'
            have h3 : i = p.2 ⟨k, hk⟩ := by rw [← this, Equiv.apply_symm_apply]
            rw [h3] at hij'
            omega
          have := hr (p.2.symm i) (p.2.symm i).isLt hne
          rw [gapH_planarOf _ _ _ (p.2.symm i).isLt, gapH_planarOf _ _ _ hk] at this
          simp only [Function.comp_apply, Fin.eta, Equiv.apply_symm_apply] at this
          rw [hjk]
          exact this
      rw [indicator_of_notMem (s := {w | PlanarVec.RootAt k w}) hnr, hz]
      simp
  · rw [ite_eq_right htop]
    by_cases hI : y (p.2 ⟨k, hk⟩) ∈ Icc x (x + 1)
    · have hnr : ¬ PlanarVec.RootAt k (planarOf c p.1 (Function.update (y ∘ p.2) ⟨k, hk⟩ x)) := by
        intro hr
        set j0 := p.2.symm ⟨Fintype.card ι - 2, hn2⟩ with hj0
        have hj0k : (j0 : ℕ) ≠ k := fun h => htop (by
          have : j0 = ⟨k, hk⟩ := Fin.ext h
          rw [← this, hj0, Equiv.apply_symm_apply])
        have hne : j0 ≠ ⟨k, hk⟩ := fun h => hj0k (congrArg Fin.val h)
        have := hr j0 j0.isLt hj0k
        rw [gapH_planarOf _ _ _ j0.isLt, gapH_planarOf _ _ _ hk, Function.update_self,
          Fin.eta, Function.update_of_ne hne, Function.comp_apply, hj0,
          Equiv.apply_symm_apply] at this
        have h1 : y (p.2 ⟨k, hk⟩) ≤ y ⟨Fintype.card ι - 2, hn2⟩ :=
          hmono.monotone (by
            show (p.2 ⟨k, hk⟩ : ℕ) ≤ Fintype.card ι - 2
            have := (p.2 ⟨k, hk⟩).isLt; omega)
        linarith [hI.1]
      rw [indicator_of_notMem (s := {w | PlanarVec.RootAt k w}) hnr]
      simp
    · rw [indicator_of_notMem hI]
      simp

end Integrand

/-! ### The labelled law at a fixed root age -/

section Main

variable [Nonempty ι]

theorem ae_pi_saTipRef_ne (A : Finset ι) {x : ℝ} (hx : 0 < x) :
    ∀ᵐ d ∂Measure.pi (saTipRef A), ∀ a, d a ≠ x := by
  rw [ae_all_iff]
  intro a
  have hd : (Measure.dirac (0 : ℝ)) {x} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton x),
      indicator_of_notMem (by simp [hx.ne])]
  have h0 : saTipRef A a {x} = 0 := by
    unfold saTipRef bdsTipRef
    split_ifs
    · exact hd
    · rw [add_apply, hd, zero_add, Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null inter_subset_left Real.volume_singleton
  have := Measure.pi_eval_preimage_null (saTipRef A) h0
  rw [ae_iff]
  convert this using 2
  ext d
  simp

open Classical in
/-- The labelled law of two lineages at the root age `x`, with the sampling times restricted to
`[0, h]` for any `h > x`. -/
theorem bdsrRoot_labelled_aux (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hn : 2 ≤ Fintype.card ι) {x h : ℝ} (hx : 0 < x) (hxh : x < h)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
        ∫⁻ z in Planar.bothCount (Fintype.card ι - 1 + 1),
          F (saLabelledOf e (Planar.join x z.1 z.2)) ∂((bdsrLaw hp x).prod (bdsrLaw hp x))
      = 2 ^ (Fintype.card ι - 1) * (ENNReal.ofReal (bdsG lam mu psi rho x ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 h,
            ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d x
              ∂Measure.pi fun _ : ι => bdsTipRef) := by
  set m := Fintype.card ι - 1 with hm
  have hcard : Fintype.card ι = m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hn2 : Fintype.card ι - 2 < m := by omega
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have hgx := bdsG_pos hc1 hc2 hx.le
  have hgh := bdsG_pos hc1 hc2 (hx.le.trans hxh.le)
  set κ := ENNReal.ofReal (lam * bdsG lam mu psi rho h / bdsG lam mu psi rho x) with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hκ]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hκtop : κ ≠ ∞ := ENNReal.ofReal_ne_top
  set top : Fin m := ⟨Fintype.card ι - 2, hn2⟩ with htopdef
  set J : Finset ι → RankedTree ι → (ι → ℝ) × (Fin m → ℝ) → ℝ≥0∞ := fun A τ =>
    rootPinInt lam mu psi rho r x h F A τ with hJdef
  have hJ : ∀ A τ, Measurable (J A τ) := fun A τ => measurable_rootPinInt x h hF A τ
  have hJs : ∀ (A : Finset ι) (τ : RankedTree ι),
      Measurable fun z : (ι → ℝ) × (Fin m → ℝ) => J A τ (saSubst τ A z.1 z.2, z.2) :=
    fun A τ => (hJ A τ).comp ((measurable_saSubst τ A).prodMk measurable_snd)
  set Q : Finset ι → RankedTree ι → ℝ≥0∞ := fun A τ =>
    ∫⁻ d, (∫⁻ y : Fin m → ℝ, J A τ (saSubst τ A d y, y)) ∂Measure.pi (saTipRef A) with hQ
  have h2top : ∀ k : ℕ, (2 : ℝ≥0∞) ^ k ≠ ∞ := fun k => ENNReal.pow_ne_top (by norm_num)
  have hΦ : ∀ e : Fin (m + 1) ≃ ι, Measurable fun w : PlanarVec m =>
      F (tipsOf e w, saOf e w) := fun e =>
    hF.comp ((measurable_tipsOf e).prodMk (measurable_saOf e))
  set X : (Fin (m + 1) ≃ ι) → Finset ι → (Fin m ≃ Fin m) → ℝ≥0∞ := fun e A π =>
    if OrientedRankedTree.AncLeft (e, π) A then
      2 ^ A.card * Q A (OrientedRankedTree.rankedOfPair (e, π)) else 0 with hX
  -- one labelling, one position of the root and one set of positions of the ancestors
  have hstep : ∀ (e : Fin (m + 1) ≃ ι), ∀ k ∈ Finset.range m, ∀ D ∈ (Finset.range m).powerset,
      k ∉ D →
      ∫⁻ w, rootPin lam mu psi rho r m k D x h w *
          F (tipsOf e (PlanarVec.setGap k x w), saOf e (PlanarVec.setGap k x w))
          ∂saVec rho psi m D
        = ∑ π : Fin m ≃ Fin m, if ((π.symm top : Fin m) : ℕ) = k then X e (ancImage e D) π
          else 0 := by
    intro e k hk D hDmem hkD
    have hk' : k < m := Finset.mem_range.1 hk
    have hD : ∀ j ∈ D, j < m := fun j hj => Finset.mem_range.1 (Finset.mem_powerset.1 hDmem hj)
    set A := ancImage e D with hA
    have hG : Measurable fun w : PlanarVec m => rootPin lam mu psi rho r m k D x h w *
        F (tipsOf e (PlanarVec.setGap k x w), saOf e (PlanarVec.setGap k x w)) :=
      (measurable_rootPin lam mu psi rho r m k D x h).mul
        ((hΦ e).comp (PlanarVec.measurable_setGap m k x))
    rw [lintegral_saVec rho psi e D hG]
    have hpt : ∀ᵐ d ∂Measure.pi (saTipRef A), (∏ a, saWeight rho psi A a (d a)) *
        (∫⁻ H : Fin m → ℝ, rootPin lam mu psi rho r m k D x h (planarOf (tiedTimes e D d H) e H) *
          F (tipsOf e (PlanarVec.setGap k x (planarOf (tiedTimes e D d H) e H)),
            saOf e (PlanarVec.setGap k x (planarOf (tiedTimes e D d H) e H))))
        = ∑ π : Fin m ≃ Fin m, ∫⁻ y, if ((π.symm top : Fin m) : ℕ) = k then
            (if OrientedRankedTree.AncLeft (e, π) A then
              2 ^ A.card * J A (OrientedRankedTree.rankedOfPair (e, π))
                (saSubst (OrientedRankedTree.rankedOfPair (e, π)) A d y, y) else 0) else 0 := by
      filter_upwards [ae_pi_saTipRef_ne A hx] with d hdx
      have hWtop : (∏ a, saWeight rho psi A a (d a)) ≠ ∞ :=
        ENNReal.prod_ne_top fun a _ => by unfold saWeight tipWeight; split_ifs <;> simp
      rw [lintegral_eq_sum_strictMono, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← lintegral_const_mul' _ _ hWtop]
      set τ := OrientedRankedTree.rankedOfPair (e, π) with hτ
      have hties : ∀ᵐ y ∂(volume : Measure (Fin m → ℝ)), ∀ a j, d a ≠ y j := by
        rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro j
        rw [volume_pi]
        filter_upwards [Measure.ae_eval_ne (μ := fun _ : Fin m => (volume : Measure ℝ)) j (d a)]
          with y hy
        exact fun h => hy h.symm
      have hR : ∀ g : (Fin m → ℝ) → ℝ≥0∞, (∀ y, ¬ StrictMono y → g y = 0) →
          ∫⁻ y, g y = ∫⁻ y in {y : Fin m → ℝ | StrictMono y}, g y := by
        intro g hg
        rw [← lintegral_indicator PointProcess.measurableSet_strictMono]
        refine lintegral_congr fun y => ?_
        by_cases hy : StrictMono y
        · rw [indicator_of_mem (show y ∈ {y : Fin m → ℝ | StrictMono y} from hy)]
        · rw [indicator_of_notMem (show y ∉ {y : Fin m → ℝ | StrictMono y} from hy), hg y hy]
      rw [hR _ fun y hy => by
        rw [hJdef]
        simp only
        rw [rootPinInt_eq_zero_of_not_strictMono hn x h F A τ _ hy]
        simp]
      refine setLIntegral_congr_fun_ae PointProcess.measurableSet_strictMono ?_
      filter_upwards [hties] with y hy hmono
      refine (rootPin_planarOf hp h F (e, π) hD hk' hkD d hmono hy hdx).trans ?_
      by_cases htop : (π ⟨k, hk'⟩ : ℕ) = Fintype.card ι - 2
      · have h1 : ((π.symm top : Fin m) : ℕ) = k := by
          have : π ⟨k, hk'⟩ = top := Fin.ext htop
          rw [← this, Equiv.symm_apply_apply]
        simp only [htop, h1, ↓reduceIte]
        by_cases hAL : OrientedRankedTree.AncLeft (e, π) A
        · have hAL' : OrientedRankedTree.AncLeft (e, π) (ancImage e D) := hAL
          simp only [hAL, hAL', ↓reduceIte]
          have hsub : saSubst τ A d (pinTop x y) = saSubst τ A d y := by
            funext a
            unfold saSubst
            by_cases ha : a ∈ A ∧ parentRank τ a < Fintype.card ι - 1
            · simp only [ha, and_self, ↓reduceDIte]
              refine pinTop_apply_of_lt _ _ ?_
              show parentRank τ a < Fintype.card ι - 2
              obtain ⟨hi, h0⟩ := hAL (e.symm a) (by
                show e (e.symm a) ∈ A
                rw [Equiv.apply_symm_apply]; exact ha.1)
              have hpr := OrientedRankedTree.parentRank_rankedOfPair (e, π) (i := e.symm a) hi h0
              have hea : (e, π).1 (e.symm a) = a := Equiv.apply_symm_apply e a
              rw [hea] at hpr
              have hlt := ha.2
              have hne : parentRank τ a ≠ Fintype.card ι - 2 := by
                intro heq
                have h3 : π ⟨(e.symm a : ℕ), hi⟩ = π ⟨k, hk'⟩ :=
                  Fin.ext ((hpr.symm.trans heq).trans htop.symm)
                have h4 := congrArg Fin.val (π.injective h3)
                simp only at h4
                exact hkD (h4 ▸ mem_ancImage.1 ha.1)
              omega
            · simp only [ha, ↓reduceDIte]
          rw [hsub, hJdef]
          simp only [rootPinInt]
          ring
        · have hAL' : ¬ OrientedRankedTree.AncLeft (e, π) (ancImage e D) := hAL
          simp only [hAL, hAL', ↓reduceIte, mul_zero]
      · have h1 : ¬ ((π.symm top : Fin m) : ℕ) = k := fun h => htop (by
          have : π.symm top = ⟨k, hk'⟩ := Fin.ext h
          rw [← this, Equiv.apply_symm_apply])
        simp only [htop, h1, ↓reduceIte]
    rw [lintegral_congr_ae hpt, lintegral_finsetSum]
    · refine Finset.sum_congr rfl fun π _ => ?_
      rw [hX]
      simp only
      split_ifs with h1 hA'
      · rw [hQ]
        simp only
        rw [← lintegral_const_mul' _ _ (h2top _)]
        refine lintegral_congr fun d => ?_
        rw [lintegral_const_mul' _ _ (h2top _)]
      · simp
      · simp
    · intro π _
      split_ifs with h1 hA'
      · exact Measurable.lintegral_prod_right' (measurable_const.mul (hJs _ _))
      · simp
      · simp
  -- summing over the position of the root
  set Θ : (Fin (m + 1) ≃ ι) → Finset ι → ℝ≥0∞ := fun e A =>
    ∑ π : Fin m ≃ Fin m, if OrientedRankedTree.AncLeft (e, π) A then
      (if ∀ a ∈ A, parentRank (OrientedRankedTree.rankedOfPair (e, π)) a < Fintype.card ι - 2
        then 2 ^ A.card * Q A (OrientedRankedTree.rankedOfPair (e, π)) else 0) else 0 with hΘ
  have hroot : ∀ (e : Fin (m + 1) ≃ ι) (π : Fin m ≃ Fin m) (D : Finset ℕ),
      OrientedRankedTree.AncLeft (e, π) (ancImage e D) →
      (((π.symm top : Fin m) : ℕ) ∉ D ↔ ∀ a ∈ ancImage e D,
        parentRank (OrientedRankedTree.rankedOfPair (e, π)) a < Fintype.card ι - 2) := by
    intro e π D hAL
    constructor
    · intro hj a ha
      obtain ⟨hi, h0⟩ := hAL (e.symm a) (by
        show e (e.symm a) ∈ ancImage e D
        rw [Equiv.apply_symm_apply]; exact ha)
      have hpr := OrientedRankedTree.parentRank_rankedOfPair (e, π) (i := e.symm a) hi h0
      have hea : (e, π).1 (e.symm a) = a := Equiv.apply_symm_apply e a
      rw [hea] at hpr
      have hlt := (π ⟨(e.symm a : ℕ), hi⟩).isLt
      have hne : (π ⟨(e.symm a : ℕ), hi⟩ : ℕ) ≠ Fintype.card ι - 2 := by
        intro heq
        have h3 : π ⟨(e.symm a : ℕ), hi⟩ = top := Fin.ext heq
        have h4 : π.symm top = ⟨(e.symm a : ℕ), hi⟩ := by rw [← h3, Equiv.symm_apply_apply]
        exact hj (by rw [h4]; exact mem_ancImage.1 ha)
      simp only at hpr
      omega
    · intro hr hj
      have hlt := (π.symm top).isLt
      have ha : e ⟨((π.symm top : Fin m) : ℕ), by omega⟩ ∈ ancImage e D :=
        apply_mem_ancImage.2 hj
      obtain ⟨hi, h0⟩ := hAL ⟨((π.symm top : Fin m) : ℕ), by omega⟩ ha
      have hpr := OrientedRankedTree.parentRank_rankedOfPair (e, π)
        (i := ⟨((π.symm top : Fin m) : ℕ), by omega⟩) hi h0
      have h5 : π ⟨((π.symm top : Fin m) : ℕ), hi⟩ = top := by
        rw [Fin.eta, Equiv.apply_symm_apply]
      have := hr _ ha
      simp only [h5] at hpr
      rw [hpr] at this
      simp only [htopdef] at this
      omega
  have hre : ∀ e : Fin (m + 1) ≃ ι,
      ∑ D ∈ (Finset.range m).powerset, Θ e (ancImage e D) = ∑ A : Finset ι, Θ e A := by
    intro e
    rw [← Finset.sum_image (f := fun A => Θ e A) (g := fun D => ancImage e D)
      (s := (Finset.range m).powerset) fun D hD D' hD' hDD' => ancImage_injOn e
        (fun k hk => Finset.mem_range.1 (Finset.mem_powerset.1 hD hk))
        (fun k hk => Finset.mem_range.1 (Finset.mem_powerset.1 hD' hk)) hDD']
    refine Finset.sum_subset (Finset.subset_univ _) fun A _ hA => ?_
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [ite_eq_right_iff]
    intro hAL
    exfalso
    apply hA
    refine Finset.mem_image.2 ⟨A.image fun a => (e.symm a : ℕ), ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨hi, -⟩ := hAL (e.symm a) (by simpa using ha)
      exact Finset.mem_range.2 hi
    · ext a
      rw [mem_ancImage, Finset.mem_image]
      constructor
      · rintro ⟨b, hb, hba⟩
        rwa [← e.symm.injective (Fin.ext hba)]
      · intro ha; exact ⟨a, ha, rfl⟩
  have hL : ∀ e : Fin (m + 1) ≃ ι, κ * ∫⁻ z in Planar.bothCount (m + 1),
      F (saLabelledOf e (Planar.join x z.1 z.2)) ∂((bdsrLaw hp x).prod (bdsrLaw hp x))
      = ∑ A : Finset ι, Θ e A := by
    intro e
    rw [← hre e]
    refine (lintegral_bdsrRoot_tree' hp hl hpsi hm1 hx hxh (hΦ e)).trans ?_
    rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun D hD =>
      hstep e k hk D (Finset.mem_filter.1 hD).1 (Finset.mem_filter.1 hD).2]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D hDmem => ?_
    have e1 : ∀ k : ℕ, (if k ∉ D then ∑ π : Fin m ≃ Fin m,
          (if ((π.symm top : Fin m) : ℕ) = k then X e (ancImage e D) π else 0) else 0)
        = ∑ π : Fin m ≃ Fin m, if k ∉ D then
          (if ((π.symm top : Fin m) : ℕ) = k then X e (ancImage e D) π else 0) else 0 := by
      intro k; split_ifs <;> simp
    simp_rw [e1]
    rw [Finset.sum_comm, hΘ]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_eq_single_of_mem ((π.symm top : Fin m) : ℕ)
      (Finset.mem_range.2 (π.symm top).isLt) fun k _ hne => by simp [Ne.symm hne]]
    rw [hX]
    simp only [↓reduceIte]
    by_cases hAL : OrientedRankedTree.AncLeft (e, π) (ancImage e D)
    · have hiff := hroot e π D hAL
      by_cases hr : ((π.symm top : Fin m) : ℕ) ∉ D
      · rw [ite_eq_left hr, ite_eq_left hAL, ite_eq_left hAL, ite_eq_left (hiff.1 hr)]
      · rw [ite_eq_right hr, ite_eq_left hAL, ite_eq_right fun h' => hr (hiff.2 h')]
    · simp only [hAL, ↓reduceIte, ite_self]
  -- the integral over the heights, in the coordinates of the heights pinned by the ancestors
  set f : Finset ι → RankedTree ι → (ι → ℝ) → ℝ≥0∞ := fun A τ d =>
    ∫⁻ y, J A τ (d, saFill τ A A d y) ∂Measure.pi (saHeightRef τ A) with hf
  have hfm : ∀ A τ, Measurable (f A τ) := fun A τ =>
    Measurable.lintegral_prod_right' ((hJ A τ).comp
      (measurable_fst.prodMk (measurable_saFill τ A A)))
  have hQf : ∀ (A : Finset ι) (τ : RankedTree ι), FitsAncestors τ A →
      Q A τ = ∫⁻ d, f A τ d ∂Measure.pi (fun _ : ι => bdsTipRef) := by
    intro A τ hfit
    rw [hQ]
    simp only
    rw [← lintegral_saHeightMeasure_swap τ A hfit (hJ A τ) fun d y hy =>
      rootPinInt_eq_zero_of_nonpos hx h F A τ d hy]
    refine lintegral_congr fun d => ?_
    exact lintegral_saHeightMeasure_eq τ A d (F := fun y => J A τ (d, y))
      ((hJ A τ).comp measurable_prodMk_left)
  have hne : ∀ (A : Finset ι) (τ : RankedTree ι), FitsAncestorsRoot τ A →
      Fintype.card ι - 2 ∉ A.image (parentRank τ) := fun A τ hfit hmem => by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 hmem
    exact absurd (hfit.2 a ha) (by omega)
  have hfd : ∀ (A : Finset ι) (τ : RankedTree ι), FitsAncestorsRoot τ A → ∀ d,
      f A τ d = ∫⁻ y, saIntegrand lam mu psi rho r h F A τ (d, rootHeights x y)
        ∂saRootHeightMeasure d A τ := by
    intro A τ hfit d
    have hJd : Measurable fun y : Fin m → ℝ => J A τ (d, y) :=
      (hJ A τ).comp measurable_prodMk_left
    have htop : saCoord d A τ ⟨Fintype.card ι - 2, by omega⟩ = volume := by
      have hno : ¬ ∃ a ∈ A, parentRank τ a
          = ((⟨Fintype.card ι - 2, by omega⟩ : Fin (Fintype.card ι - 1)) : ℕ) := by
        rintro ⟨a, ha, he⟩
        exact hne A τ hfit (Finset.mem_image.2 ⟨a, ha, he⟩)
      simp only [saCoord, hno, ↓reduceDIte]
    have hsplit := lintegral_pi_split_top
      (by omega : Fintype.card ι - 1 = Fintype.card ι - 2 + 1) (saCoord d A τ) htop hJd
    rw [hf]
    simp only
    rw [← lintegral_saHeightMeasure_eq τ A d (F := fun y => J A τ (d, y)) hJd]
    refine hsplit.trans ?_
    have e1 : ∀ (R : ℝ) (y : Fin (Fintype.card ι - 2) → ℝ),
        J A τ (d, fun j : Fin (Fintype.card ι - 1) =>
          if h : (j : ℕ) < Fintype.card ι - 2 then y ⟨j, h⟩ else R)
        = (Icc x (x + 1)).indicator 1 R *
          saIntegrand lam mu psi rho r h F A τ (d, rootHeights x y) := fun R y =>
      rootPinInt_rootHeights hn x h F A τ d R y
    rw [lintegral_congr fun R => lintegral_congr fun y => e1 R y,
      lintegral_congr fun R => lintegral_const_mul' _ _ (by
        rw [indicator_apply]; split_ifs <;> simp),
      lintegral_mul_const _ (measurable_one.indicator measurableSet_Icc),
      lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    simp
    rfl
  have hBF : bdsRootFactor lam mu psi rho h x ≠ ∞ := by
    unfold bdsRootFactor
    rw [indicator_of_mem (show x ∈ Ioo 0 h from ⟨hx, hxh⟩)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- the right-hand side
  have hRd : ∀ d : ι → ℝ, (univ.pi fun _ : ι => Icc (0 : ℝ) h).indicator
      (fun d => bdsRootFactor lam mu psi rho h x *
        ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d x) d
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then f A τ.1 d
        else 0 := by
    intro d
    have e0 : ∀ (A : Finset ι) (τ : RankedTrees ι),
        (if FitsAncestorsRoot τ.1 A then f A τ.1 d else 0)
        = if FitsAncestorsRoot τ.1 A then
            ∫⁻ y, saIntegrand lam mu psi rho r h F A τ.1 (d, rootHeights x y)
              ∂saRootHeightMeasure d A τ.1 else 0 := by
      intro A τ
      split_ifs with hfit
      · exact hfd A τ.1 hfit d
      · rfl
    simp only [e0]
    by_cases hd : d ∈ univ.pi fun _ : ι => Icc (0 : ℝ) h
    · rw [indicator_of_mem hd, lintegral_saRootMeasure d x (φ := fun t => F (d, t))
        (hF.comp measurable_prodMk_left), Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs with hfit
      · rw [← lintegral_const_mul' _ _ hBF]
        refine lintegral_congr fun y => ?_
        simp only [saIntegrand, saRootDens, saTreeOfRoot]
        rw [indicator_of_mem hd, Pi.one_apply, one_mul]
        by_cases hv : rootHeights x y ∈ validHeights (saTimes d A) τ.1
        · rw [indicator_of_mem hv, indicator_of_mem hv, Pi.one_apply, one_mul,
            ← bdsRootFactor_mul_saRootH hn h A τ.1 (hne A τ.1 hfit) x y]
          ring
        · rw [indicator_of_notMem hv, indicator_of_notMem hv, zero_mul, zero_mul, mul_zero]
      · rw [mul_zero]
    · rw [indicator_of_notMem hd]
      symm
      refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun τ _ => ?_
      split_ifs
      · rw [← lintegral_zero]
        refine lintegral_congr fun y => ?_
        rw [saIntegrand, indicator_of_notMem hd, zero_mul]
      · rfl
  have hI : ∫⁻ d, (univ.pi fun _ : ι => Icc (0 : ℝ) h).indicator
      (fun d => bdsRootFactor lam mu psi rho h x *
        ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d x) d
        ∂Measure.pi (fun _ : ι => bdsTipRef)
      = ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          ∫⁻ d, f A τ.1 d ∂Measure.pi (fun _ : ι => bdsTipRef) else 0 := by
    rw [lintegral_congr hRd, lintegral_finsetSum]
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [lintegral_finsetSum]
      · refine Finset.sum_congr rfl fun τ _ => ?_
        split_ifs
        · rfl
        · simp
      · intro τ _
        split_ifs
        · exact hfm A τ.1
        · exact measurable_const
    · intro A _
      refine Finset.measurable_sum _ fun τ _ => ?_
      split_ifs
      · exact hfm A τ.1
      · exact measurable_const
  have hA : ∀ A : Finset ι, ∑ e : Fin (m + 1) ≃ ι, Θ e A
      = ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          2 ^ m * ∫⁻ d, f A τ.1 d ∂Measure.pi (fun _ : ι => bdsTipRef) else 0 := by
    intro A
    have hG := OrientedRankedTree.sum_rankedOfPair_ancLeft hcard A
      (fun τ => if ∀ a ∈ A, parentRank τ a < Fintype.card ι - 2 then 2 ^ A.card * Q A τ else 0)
    rw [hΘ]
    simp only
    rw [← Fintype.sum_prod_type' (fun (e : Fin (m + 1) ≃ ι) (π : Fin m ≃ Fin m) =>
      if OrientedRankedTree.AncLeft (e, π) A then
        (if ∀ a ∈ A, parentRank (OrientedRankedTree.rankedOfPair (e, π)) a < Fintype.card ι - 2
          then 2 ^ A.card * Q A (OrientedRankedTree.rankedOfPair (e, π)) else 0) else 0), hG]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hfit : FitsAncestors τ.1 A
    · by_cases hr : ∀ a ∈ A, parentRank τ.1 a < Fintype.card ι - 2
      · have hFR : FitsAncestorsRoot τ.1 A := ⟨hfit, hr⟩
        rw [ite_eq_left hfit, ite_eq_left hr, ite_eq_left hFR, hQf A τ.1 hfit, nsmul_eq_mul, ← mul_assoc]
        congr 1
        push_cast
        rw [← pow_add, Nat.sub_add_cancel (card_le_of_fitsAncestors hfit)]
      · have hFR : ¬ FitsAncestorsRoot τ.1 A := fun h' => hr h'.2
        rw [ite_eq_left hfit, ite_eq_right hr, ite_eq_right hFR, smul_zero]
    · have hFR : ¬ FitsAncestorsRoot τ.1 A := fun h' => hfit h'.1
      rw [ite_eq_right hfit, ite_eq_right hFR]
  have hκg : κ * ENNReal.ofReal (bdsG lam mu psi rho x ^ 2) = bdsRootFactor lam mu psi rho h x := by
    unfold bdsRootFactor
    rw [indicator_of_mem (show x ∈ Ioo 0 h from ⟨hx, hxh⟩), hκ,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hgh.le]
    congr 1
    field_simp
  refine (ENNReal.mul_right_inj hκ0 hκtop).1 ?_
  rw [Finset.mul_sum, Finset.sum_congr rfl fun e _ => hL e, Finset.sum_comm,
    Finset.sum_congr rfl fun A _ => hA A,
    ← lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
  have hRHS : κ * (2 ^ m * (ENNReal.ofReal (bdsG lam mu psi rho x ^ 2) *
      ∫⁻ d, (univ.pi fun _ : ι => Icc (0 : ℝ) h).indicator
        (fun d => ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d x) d
        ∂Measure.pi (fun _ : ι => bdsTipRef)))
      = 2 ^ m * ∑ A : Finset ι, ∑ τ : RankedTrees ι, if FitsAncestorsRoot τ.1 A then
          ∫⁻ d, f A τ.1 d ∂Measure.pi (fun _ : ι => bdsTipRef) else 0 := by
    rw [← hI, ← hκg]
    have e2 : ∀ d : ι → ℝ, (univ.pi fun _ : ι => Icc (0 : ℝ) h).indicator
        (fun d => κ * ENNReal.ofReal (bdsG lam mu psi rho x ^ 2) *
          ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d x) d
        = κ * ENNReal.ofReal (bdsG lam mu psi rho x ^ 2) *
          (univ.pi fun _ : ι => Icc (0 : ℝ) h).indicator
            (fun d => ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d x) d := by
      intro d
      by_cases hd : d ∈ univ.pi fun _ : ι => Icc (0 : ℝ) h
      · rw [indicator_of_mem hd, indicator_of_mem hd]
      · rw [indicator_of_notMem hd, indicator_of_notMem hd, mul_zero]
    rw [lintegral_congr e2, lintegral_const_mul' _ _ (hκg ▸ hBF)]
    ring
  rw [hRHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> simp

end Main

/-! ### The sampling times are below the root -/

/-- Where the pinned density is positive, every tip is in `[0, x]`. -/
theorem tipH_setGap_of_rootPin_ne_zero {m k : ℕ} (hk : k < m) {D : Finset ℕ} {x h : ℝ}
    {w : PlanarVec m} (hw : rootPin lam mu psi rho r m k D x h w ≠ 0) {i : ℕ} (hi : i < m + 1) :
    (PlanarVec.setGap k x w).tipH i ∈ Icc 0 x := by
  set w' := PlanarVec.setGap k x w with hw'
  have hroot : PlanarVec.RootAt k w' := by
    by_contra hr
    exact hw (by rw [rootPin, indicator_of_notMem (s := {w | PlanarVec.RootAt k w}) hr, mul_zero])
  have hval : PlanarVec.Valid h w' := by
    by_contra hv
    exact hw (by
      rw [rootPin, indicator_of_mem (s := {w | PlanarVec.RootAt k w}) hroot,
        bdsrTreeDens_of_not_valid fun hv' => hv hv'.1, mul_zero])
  have hgk : w'.gapH k = x := by
    simp [PlanarVec.gapH, hk, hw', PlanarVec.setGap]
  have hgap : ∀ j, j < m → w'.gapH j ≤ x := by
    intro j hj
    by_cases hjk : j = k
    · rw [hjk, hgk]
    · exact hgk ▸ (hroot j hj hjk).le
  refine ⟨(hval.1 i hi).1, ?_⟩
  by_cases him : i < m
  · exact (hval.2.2.1 i him).1.trans (hgap i him)
  · have h1 := (hval.2.2.1 (m - 1) (by omega)).2
    rw [show m - 1 + 1 = i by omega] at h1
    exact h1.trans (hgap (m - 1) (by omega))

section Law

variable [Nonempty ι]

/-- Two lineages at the root age `x`: the sampling times are in `[0, x]`. -/
theorem lintegral_bdsrRoot_tips (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hn : 2 ≤ Fintype.card ι) {x : ℝ} (hx : 0 < x) (e : Fin (Fintype.card ι - 1 + 1) ≃ ι)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in Planar.bothCount (Fintype.card ι - 1 + 1),
        F (saLabelledOf e (Planar.join x z.1 z.2)) ∂((bdsrLaw hp x).prod (bdsrLaw hp x))
      = ∫⁻ z in Planar.bothCount (Fintype.card ι - 1 + 1),
          (univ.pi fun _ : ι => Icc (0 : ℝ) x).indicator 1
              (saLabelledOf e (Planar.join x z.1 z.2)).1 *
            F (saLabelledOf e (Planar.join x z.1 z.2)) ∂((bdsrLaw hp x).prod (bdsrLaw hp x)) := by
  have hm1 : 1 ≤ Fintype.card ι - 1 := by omega
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  have hgx := bdsG_pos hc1 hc2 hx.le
  have hgh := bdsG_pos hc1 hc2 (hx.le.trans (lt_add_one x).le)
  set κ := ENNReal.ofReal (lam * bdsG lam mu psi rho (x + 1) / bdsG lam mu psi rho x) with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hκ]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hκtop : κ ≠ ∞ := ENNReal.ofReal_ne_top
  have hΦ : Measurable fun w : PlanarVec (Fintype.card ι - 1) => F (tipsOf e w, saOf e w) :=
    hF.comp ((measurable_tipsOf e).prodMk (measurable_saOf e))
  have hΦ' : Measurable fun w : PlanarVec (Fintype.card ι - 1) =>
      (univ.pi fun _ : ι => Icc (0 : ℝ) x).indicator (1 : (ι → ℝ) → ℝ≥0∞) (tipsOf e w) *
        F (tipsOf e w, saOf e w) :=
    ((measurable_one.indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).comp
      (measurable_tipsOf e)).mul hΦ
  refine (ENNReal.mul_right_inj hκ0 hκtop).1 ?_
  refine (lintegral_bdsrRoot_tree' hp hl hpsi hm1 hx (lt_add_one x) hΦ).trans
    (Eq.trans ?_ (lintegral_bdsrRoot_tree' hp hl hpsi hm1 hx (lt_add_one x) hΦ').symm)
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun D _ =>
    lintegral_congr fun w => ?_
  by_cases hw : rootPin lam mu psi rho r (Fintype.card ι - 1) k D x (x + 1) w = 0
  · rw [hw, zero_mul, zero_mul]
  · have hmem : tipsOf e (PlanarVec.setGap k x w) ∈ univ.pi fun _ : ι => Icc (0 : ℝ) x := by
      intro a _
      have hlt := (e.symm a).isLt
      have := tipH_setGap_of_rootPin_ne_zero (Finset.mem_range.1 hk) hw hlt
      rw [PlanarVec.tipH, dite_eq_left hlt] at this
      exact this
    rw [indicator_of_mem hmem, Pi.one_apply, one_mul]

/-- **The law of the sampling times and the labelled sampled-ancestor tree of two lineages at the
root age `R`**: the two daughters of a birth at `R` evolve independently with removal probability
`r`, on the event that both leave samples, `n = card ι` in all, labelled uniformly at random. -/
noncomputable def bdsrRootLabelled (hp : BdsrParams lam mu psi rho r) (R : ℝ) :
    Measure ((ι → ℝ) × SATree ι) :=
  ((Fintype.card ι).factorial : ℝ≥0∞)⁻¹ •
    ∑ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
      (((bdsrLaw hp R).prod (bdsrLaw hp R)).restrict
        (Planar.bothCount (Fintype.card ι - 1 + 1))).map
          (fun z => saLabelledOf e (Planar.join R z.1 z.2))

theorem measurable_saLabelledOf_join (e : Fin (Fintype.card ι - 1 + 1) ≃ ι) (R : ℝ) :
    Measurable fun z : Planar × Planar => saLabelledOf e (Planar.join R z.1 z.2) :=
  (measurable_saLabelledOf e).comp (Planar.measurable_join_right R)

/-- **The fixed-root bridge.** Two independent lineages of the process with removal probability
`r` at the root age `R > 0`, on the event that both leave samples, `n ≥ 2` in all, labelled
uniformly at random: the sampling times `d` and the sampled-ancestor tree have the density
`2 ^ (n - 1) / n! · g(R)²` times `saRootMeasure d R`, with respect to `δ₀ + Leb` on each sampling
time in `[0, R]`. -/
theorem lintegral_bdsrRootLabelled (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ} (hR : 0 < R)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂bdsrRootLabelled hp R
      = orientConst ι * (ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R,
            ∫⁻ t, F (d, t) ∂saRootMeasure lam mu psi rho r d R
              ∂Measure.pi fun _ : ι => bdsTipRef) := by
  set box : Set (ι → ℝ) := univ.pi fun _ : ι => Icc (0 : ℝ) R with hbox
  have hboxm : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  set F' : (ι → ℝ) × SATree ι → ℝ≥0∞ := fun p => box.indicator 1 p.1 * F p with hF'
  have hF'm : Measurable F' :=
    ((measurable_one.indicator hboxm).comp measurable_fst).mul hF
  rw [bdsrRootLabelled, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_map hF (measurable_saLabelledOf_join _ R)]
  rw [Finset.sum_congr rfl fun e _ => lintegral_bdsrRoot_tips hp hl hpsi hn hR e hF,
    bdsrRoot_labelled_aux hp hl hpsi hn hR (lt_add_one R) hF'm, orientConst, smul_eq_mul,
    ← mul_assoc, div_eq_mul_inv, mul_comm (2 ^ _ : ℝ≥0∞)]
  congr 2
  rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
    ← lintegral_indicator hboxm]
  refine lintegral_congr fun d => ?_
  by_cases hd : d ∈ box
  · have hd' : d ∈ univ.pi fun _ : ι => Icc (0 : ℝ) (R + 1) := fun a ha =>
      ⟨(hd a ha).1, (hd a ha).2.trans (lt_add_one R).le⟩
    rw [indicator_of_mem hd, indicator_of_mem hd']
    refine lintegral_congr fun t => ?_
    rw [hF']
    simp only
    rw [indicator_of_mem hd, Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hd]
    have hz : ∫⁻ t, F' (d, t) ∂saRootMeasure lam mu psi rho r d R = 0 := by
      rw [← lintegral_zero]
      refine lintegral_congr fun t => ?_
      rw [hF']
      simp only
      rw [indicator_of_notMem hd, zero_mul]
    by_cases hd' : d ∈ univ.pi fun _ : ι => Icc (0 : ℝ) (R + 1)
    · rw [indicator_of_mem hd', hz]
    · rw [indicator_of_notMem hd']

/-- **The fixed-root bridge, with the conditional law.** Two lineages at the root age `R`, both
sampled, `n` samples labelled uniformly at random: the sampling times have the density
`2 ^ (n - 1) / n! · g(R)² · saRootMeasure d R univ` on `[0, R]ⁿ`, and given them the
sampled-ancestor tree has the law `saRootPrior d R`. -/
theorem lintegral_bdsrRootLabelled_eq_saRootPrior (hp : BdsrParams lam mu psi rho r)
    (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ} (hR : 0 < R)
    {F : (ι → ℝ) × SATree ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂bdsrRootLabelled hp R
      = orientConst ι * (ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R,
            saRootMeasure lam mu psi rho r d R univ *
              ∫⁻ t, F (d, t) ∂saRootPrior lam mu psi rho r d R
              ∂Measure.pi fun _ : ι => bdsTipRef) := by
  rw [lintegral_bdsrRootLabelled hp hl hpsi hn hR hF]
  congr 2
  refine lintegral_congr fun d => ?_
  exact lintegral_saRootMeasure_eq_mul hn hl (bdsC1_pos (mu := mu) hl hpsi)
    (bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg) d R _

/-- The labelled law has the mass of the event: both lineages leave samples, `n` in all. -/
theorem bdsrRootLabelled_univ (hp : BdsrParams lam mu psi rho r) (R : ℝ) :
    bdsrRootLabelled (ι := ι) hp R univ
      = ((bdsrLaw hp R).prod (bdsrLaw hp R)) (Planar.bothCount (Fintype.card ι)) := by
  have hn : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  have hcard : Fintype.card (Fin (Fintype.card ι) ≃ ι) = (Fintype.card ι).factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp)), Fintype.card_fin]
  rw [bdsrRootLabelled, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.map_apply (measurable_saLabelledOf_join _ R) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    smul_eq_mul, hn]
  rw [hcard, ← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp),
    one_mul]

end Law

end PhyloLean
