import PhyloLean.BirthDeath.Forward.Process

/-!
# The forward birth-death-sampling process with removal probability `r`

The birth-death-sampling process of `Process`, except that a lineage sampled through time is
removed only with probability `r`: with probability `1 - r` it continues, independently, from the
height of the sample, and the sample is a **sampled ancestor**. `r = 1` is the process of `Process`
(`bdsrLaw_one`), `r = 0` the fossilized birth-death process.

**The outcome.** A sampled ancestor at height `y` whose continuing lineage has outcome `a` is the
planar outcome `Planar.sa y a = join y (tip y) a`: a tip at `y` hanging from a node at `y` (a
pendant edge of length zero), on the left of the outcome of the continuing lineage. So the
outcome space is still `Planar`; a sampled ancestor is a tip whose height equals the height of the
node to its right, and if the continuing lineage leaves no sampled tip, the sample is a plain tip
(`join` drops an empty side), as reconstruction requires. The number of tips counts every sample,
sampled ancestors included (`Planar.count_sa`). Keeping the type is what makes `r = 1` the law of
`Process` itself, with no push-forward, and what lets the generating function of the number of
samples, `noSample`, `both` and the coefficient lemmas be reused unchanged.

The law is built from the first step exactly as in `Process`: the first clock rings after an
exponential time of rate `λ + μ + ψ`; the event is a birth, a death, a sampling with removal or a
sampling without removal, with probabilities `λ/R`, `μ/R`, `ψ r/R` and `ψ (1 - r)/R`.

| Object | Meaning |
|---|---|
| `Planar.sa y a` | a sampled ancestor at `y` above the outcome `a` of the continuing lineage |
| `BdsrParams lam mu psi rho r` | the rates, `ρ` and `r ∈ [0, 1]` |
| `bdsrSample K` | a sampling without removal at `y`: the continuing lineage drawn from `K y` |
| `bdsrEvent K` | at an event at `y`: birth, death, sampling with or without removal |
| `bdsrStep K` | the first-step operator |
| `bdsrTrunc n` | the law of the outcome with at most `n` events on every line of descent |
| `bdsrLaw hp` | **the law of the reconstructed tree, with sampled ancestors** |

| Theorem | Statement |
|---|---|
| `bdsrStep_apply` | the first-step formula |
| `bdsrTrunc_mono` | the truncations increase |
| `bdsrTrunc_deficit` | **non-explosion**: the truncation at `n` misses mass at most `(2 R h)ⁿ / n!` |
| `isMarkovKernel_bdsrLaw` | so the law is a probability measure at every height |
| `lintegral_bdsrLaw` | integrals against the law are limits of integrals against the truncations |
| `bdsrStep_bdsrLaw` | **the law is the fixed point of the first-step operator** |
| `bdsrLaw_one` | **at `r = 1` the law is `bdsLaw`**, the process with removal |

Non-explosion is the argument of `Process`: a sampling without removal has one daughter, so it
loses at most the deficit of one daughter, and a birth at most twice that.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

namespace Planar

/-- A sampled ancestor at height `y`: a tip at `y` on a pendant edge of length zero, joined at `y`
to the outcome `a` of the continuing lineage. -/
noncomputable def sa (y : ℝ) (a : Planar) : Planar := join y (tip y) a

theorem count_sa (y : ℝ) (a : Planar) : (sa y a).count = a.count + 1 := by
  rw [sa, count_join, count_tip, add_comm]

/-- A sampled ancestor whose continuing lineage leaves no sampled tip is a plain tip. -/
theorem sa_empty (y : ℝ) : sa y empty = tip y := join_empty_right y (by simp)

theorem measurable_sa : Measurable fun z : ℝ × Planar => sa z.1 z.2 :=
  measurable_join.comp (measurable_fst.prodMk ((measurable_tip.comp measurable_fst).prodMk
    measurable_snd))

theorem measurable_sa_right (y : ℝ) : Measurable (sa y) :=
  measurable_sa.comp (measurable_const.prodMk measurable_id)

end Planar

variable (lam mu psi rho r : ℝ)

/-- A sampling without removal at height `y`: a sampled ancestor at `y` above the outcome of the
continuing lineage, drawn from `K y`. -/
noncomputable def bdsrSample (K : Kernel ℝ Planar) : Kernel ℝ Planar :=
  (Kernel.deterministic id measurable_id ×ₖ K).map fun z => Planar.sa z.1 z.2

/-- An event at height `y`: a birth, a death, a sampling with removal or a sampling without
removal, with probabilities `λ/R`, `μ/R`, `ψ r/R` and `ψ (1 - r)/R`. -/
noncomputable def bdsrEvent (K : Kernel ℝ Planar) : Kernel ℝ Planar :=
  Kernel.scale (ENNReal.ofReal (lam / bdsRate lam mu psi)) (bdsBirth K) +
    Kernel.scale (ENNReal.ofReal (mu / bdsRate lam mu psi))
      (Kernel.const ℝ (Measure.dirac Planar.empty)) +
    Kernel.scale (ENNReal.ofReal (psi * r / bdsRate lam mu psi))
      (Kernel.deterministic Planar.tip Planar.measurable_tip) +
    Kernel.scale (ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi)) (bdsrSample K)

/-- After the first clock, at time `u` from the start at height `h`: an event at `h - u`, or the
present. -/
noncomputable def bdsrAfter (K : Kernel ℝ Planar) : Kernel (ℝ × ℝ) Planar :=
  Kernel.piecewise measurableSet_lt_fst
    ((bdsrEvent lam mu psi r K).comap (fun p => p.1 - p.2) (by fun_prop))
    (Kernel.const _ (bdsPresent rho))

/-- **The first-step operator**: the first clock rings after an exponential time of rate
`λ + μ + ψ`. -/
noncomputable def bdsrStep (K : Kernel ℝ Planar) : Kernel ℝ Planar :=
  (Kernel.const ℝ (expMeasure (bdsRate lam mu psi)) ⊗ₖ bdsrAfter lam mu psi rho r K).map Prod.snd

/-- The truncations: `F 0 = 0` and `F (n + 1) = step (F n)`. -/
noncomputable def bdsrTrunc : ℕ → Kernel ℝ Planar
  | 0 => 0
  | n + 1 => bdsrStep lam mu psi rho r (bdsrTrunc n)

variable {lam mu psi rho r}

instance isFiniteKernel_bdsrSample (K : Kernel ℝ Planar) [IsFiniteKernel K] :
    IsFiniteKernel (bdsrSample K) := by
  unfold bdsrSample; infer_instance

instance isFiniteKernel_bdsrEvent (K : Kernel ℝ Planar) [IsFiniteKernel K] :
    IsFiniteKernel (bdsrEvent lam mu psi r K) := by
  unfold bdsrEvent; infer_instance

instance isFiniteKernel_bdsrAfter (K : Kernel ℝ Planar) [IsFiniteKernel K] :
    IsFiniteKernel (bdsrAfter lam mu psi rho r K) := by
  unfold bdsrAfter; infer_instance

theorem bdsrSample_apply (K : Kernel ℝ Planar) [IsFiniteKernel K] (y : ℝ) {s : Set Planar}
    (hs : MeasurableSet s) : bdsrSample K y s = K y (Planar.sa y ⁻¹' s) := by
  rw [bdsrSample, Kernel.map_apply' _ Planar.measurable_sa _ hs, Kernel.prod_apply,
    Kernel.deterministic_apply, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left
      (Planar.measurable_sa hs)]
  rfl

theorem bdsrSample_eq_map (K : Kernel ℝ Planar) [IsFiniteKernel K] (y : ℝ) :
    bdsrSample K y = (K y).map (Planar.sa y) := by
  ext s hs
  rw [bdsrSample_apply K y hs, Measure.map_apply (Planar.measurable_sa_right y) hs]

theorem bdsrEvent_apply (K : Kernel ℝ Planar) (y : ℝ) (s : Set Planar) :
    bdsrEvent lam mu psi r K y s =
      ENNReal.ofReal (lam / bdsRate lam mu psi) * bdsBirth K y s +
        ENNReal.ofReal (mu / bdsRate lam mu psi) * Measure.dirac Planar.empty s +
        ENNReal.ofReal (psi * r / bdsRate lam mu psi) * Measure.dirac (Planar.tip y) s +
        ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) * bdsrSample K y s := by
  simp [bdsrEvent, Kernel.scale_apply, Kernel.deterministic_apply]

/-- **The first-step formula.** -/
theorem bdsrStep_apply (K : Kernel ℝ Planar) [IsFiniteKernel K] (h : ℝ) {s : Set Planar}
    (hs : MeasurableSet s) :
    bdsrStep lam mu psi rho r K h s = ∫⁻ u, (if u < h then bdsrEvent lam mu psi r K (h - u) s
      else bdsPresent rho s) ∂expMeasure (bdsRate lam mu psi) := by
  rw [bdsrStep, Kernel.map_apply' _ measurable_snd _ hs, Kernel.compProd_apply (measurable_snd hs),
    Kernel.const_apply]
  refine lintegral_congr fun u => ?_
  simp only [bdsrAfter, Kernel.piecewise_apply', mem_ofPred_eq, Kernel.comap_apply,
    Kernel.const_apply]
  rfl

/-! ### At `r = 1` the operator is that of `Process` -/

/-- At `r = 1` the event kernel is `bdsEvent`. -/
theorem bdsrEvent_one (K : Kernel ℝ Planar) [IsFiniteKernel K] :
    bdsrEvent lam mu psi 1 K = bdsEvent lam mu psi K := by
  ext y s hs
  rw [bdsrEvent_apply, bdsEvent_apply]
  simp

/-- At `r = 1` the first-step operator is `bdsStep`. -/
theorem bdsrStep_one (K : Kernel ℝ Planar) [IsFiniteKernel K] :
    bdsrStep lam mu psi rho 1 K = bdsStep lam mu psi rho K := by
  ext h s hs
  rw [bdsrStep_apply K h hs, bdsStep_apply K h hs, bdsrEvent_one]

/-! ### The truncations are sub-probability kernels, increasing in `n` -/

/-- The rates are non-negative, with a positive total, `ρ` is a probability and the removal
probability `r` is in `[0, 1]`. -/
structure BdsrParams (lam mu psi rho r : ℝ) : Prop extends BdsParams lam mu psi rho where
  r_nonneg : 0 ≤ r
  r_le_one : r ≤ 1

variable (hp : BdsrParams lam mu psi rho r)
include hp

theorem BdsrParams.coeff_sum :
    ENNReal.ofReal (lam / bdsRate lam mu psi) + ENNReal.ofReal (mu / bdsRate lam mu psi) +
      ENNReal.ofReal (psi * r / bdsRate lam mu psi) +
      ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) = 1 := by
  have hR := hp.rate_pos
  have h1 := div_nonneg hp.lam_nonneg hR.le
  have h2 := div_nonneg hp.mu_nonneg hR.le
  have h3 := div_nonneg (mul_nonneg hp.psi_nonneg hp.r_nonneg) hR.le
  have h4 := div_nonneg (mul_nonneg hp.psi_nonneg (sub_nonneg.2 hp.r_le_one)) hR.le
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg h1 h2) h3) h4, ← ENNReal.ofReal_one]
  congr 1
  field_simp
  unfold bdsRate
  ring

theorem bdsrStep_univ_le {K : Kernel ℝ Planar} (hK : ∀ y, K y univ ≤ 1) (h : ℝ) :
    bdsrStep lam mu psi rho r K h univ ≤ 1 := by
  have := isFiniteKernel_of_le_one hK
  have : Fact (0 < bdsRate lam mu psi) := ⟨hp.rate_pos⟩
  rw [bdsrStep_apply K h MeasurableSet.univ]
  calc ∫⁻ u, (if u < h then bdsrEvent lam mu psi r K (h - u) univ else bdsPresent rho univ)
        ∂expMeasure (bdsRate lam mu psi)
      ≤ ∫⁻ _, 1 ∂expMeasure (bdsRate lam mu psi) := lintegral_mono fun u => ?_
    _ = 1 := by simp
  split_ifs
  · rw [bdsrEvent_apply, bdsBirth_apply K _ MeasurableSet.univ, bdsrSample_apply K _
      MeasurableSet.univ, preimage_univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod,
      ← hp.coeff_sum]
    have h1 : K (h - u) univ * K (h - u) univ ≤ 1 := mul_le_one' (hK _) (hK _)
    gcongr
    · exact mul_le_of_le_one_right' h1
    · exact mul_le_of_le_one_right' prob_le_one
    · exact mul_le_of_le_one_right' prob_le_one
    · exact mul_le_of_le_one_right' (hK _)
  · rw [hp.present_univ]

theorem bdsrTrunc_univ_le (n : ℕ) (h : ℝ) : bdsrTrunc lam mu psi rho r n h univ ≤ 1 := by
  induction n generalizing h with
  | zero => simp [bdsrTrunc]
  | succ n ih => exact bdsrStep_univ_le hp ih h

theorem isFiniteKernel_bdsrTrunc (n : ℕ) : IsFiniteKernel (bdsrTrunc lam mu psi rho r n) :=
  isFiniteKernel_of_le_one (bdsrTrunc_univ_le hp n)

omit hp in
theorem bdsrEvent_mono {K K' : Kernel ℝ Planar} [IsFiniteKernel K] [IsFiniteKernel K']
    (hKK : ∀ y, K y ≤ K' y) (y : ℝ) {s : Set Planar} (hs : MeasurableSet s) :
    bdsrEvent lam mu psi r K y s ≤ bdsrEvent lam mu psi r K' y s := by
  rw [bdsrEvent_apply, bdsrEvent_apply, bdsBirth_apply K _ hs, bdsBirth_apply K' _ hs,
    bdsrSample_apply K _ hs, bdsrSample_apply K' _ hs]
  gcongr
  all_goals exact hKK _

omit hp in
/-- The first-step operator is monotone. -/
theorem bdsrStep_mono {K K' : Kernel ℝ Planar} [IsFiniteKernel K] [IsFiniteKernel K']
    (hKK : ∀ y, K y ≤ K' y) (h : ℝ) :
    bdsrStep lam mu psi rho r K h ≤ bdsrStep lam mu psi rho r K' h := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [bdsrStep_apply K h hs, bdsrStep_apply K' h hs]
  refine lintegral_mono fun u => ?_
  split_ifs
  · exact bdsrEvent_mono hKK _ hs
  · exact le_rfl

/-- **The truncations increase.** -/
theorem bdsrTrunc_mono (n : ℕ) (h : ℝ) :
    bdsrTrunc lam mu psi rho r n h ≤ bdsrTrunc lam mu psi rho r (n + 1) h := by
  induction n generalizing h with
  | zero => exact Measure.zero_le _
  | succ n ih =>
    have := isFiniteKernel_bdsrTrunc hp n
    have := isFiniteKernel_bdsrTrunc hp (n + 1)
    exact bdsrStep_mono ih h

/-! ### Non-explosion -/

omit hp in
/-- With `a + d ≤ 1`, `m ≤ 1` and `1 ≤ m + c`: `a + d ≤ a m² + d m + 2 c`, since
`a (1 - m²) + d (1 - m) ≤ 2 (a + d) (1 - m)`. -/
theorem ennreal_deficit₂ {a d m c : ℝ≥0∞} (had : a + d ≤ 1) (hm : m ≤ 1) (h : 1 ≤ m + c) :
    a + d ≤ a * (m * m) + d * m + 2 * c := by
  by_cases hc : 1 ≤ c
  · calc a + d ≤ 1 := had
      _ ≤ 2 * c := le_trans (by norm_num) (mul_le_mul' le_rfl hc)
      _ ≤ _ := le_add_self
  · push Not at hc
    have ha : a ≤ 1 := le_trans le_self_add had
    have hd : d ≤ 1 := le_trans le_add_self had
    lift a to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top ha
    lift d to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hd
    lift m to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hm
    lift c to NNReal using hc.ne_top
    norm_cast at *
    rw [← NNReal.coe_le_coe] at *
    push_cast at *
    have h0 := NNReal.coe_nonneg a
    have h1 := NNReal.coe_nonneg m
    have h2 := NNReal.coe_nonneg d
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hm), mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hm),
      mul_nonneg h2 (sub_nonneg.2 hm), mul_nonneg (sub_nonneg.2 had) (sub_nonneg.2 hm),
      mul_nonneg (mul_nonneg h0 h1) (sub_nonneg.2 hm)]

/-- **Non-explosion**: the truncation at `n` misses mass at most `(2 R h)ⁿ / n!`. -/
theorem bdsrTrunc_deficit (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    1 ≤ bdsrTrunc lam mu psi rho r n h univ +
      ENNReal.ofReal ((2 * bdsRate lam mu psi * h) ^ n / n.factorial) := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    have := isFiniteKernel_bdsrTrunc hp n
    have : Fact (0 < bdsRate lam mu psi) := ⟨hp.rate_pos⟩
    set R := bdsRate lam mu psi with hR_def
    have hR : 0 ≤ R := hp.rate_pos.le
    set K := bdsrTrunc lam mu psi rho r n with hK
    set c : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal ((2 * R * y) ^ n / n.factorial) with hc
    have hcm : Measurable c := by fun_prop
    set g : ℝ → ℝ≥0∞ := fun u => if u < h then bdsrEvent lam mu psi r K (h - u) univ
      else bdsPresent rho univ with hg
    have hpt : ∀ u, 1 ≤ g u + (Iio h).indicator (fun u => 2 * c (h - u)) u := by
      intro u
      simp only [hg]
      split_ifs with hu
      · rw [indicator_of_mem hu, bdsrEvent_apply, bdsBirth_apply K _ MeasurableSet.univ,
          bdsrSample_apply K _ MeasurableSet.univ, preimage_univ, preimage_univ, ← univ_prod_univ,
          Measure.prod_prod, Measure.dirac_apply_of_mem (mem_univ _),
          Measure.dirac_apply_of_mem (mem_univ _)]
        have hk := ih (h := h - u) (by linarith)
        have had : ENNReal.ofReal (lam / R) + ENNReal.ofReal (psi * (1 - r) / R) ≤ 1 := by
          rw [← hp.coeff_sum]
          calc ENNReal.ofReal (lam / R) + ENNReal.ofReal (psi * (1 - r) / R)
              ≤ ENNReal.ofReal (lam / R) + (ENNReal.ofReal (mu / R) +
                  ENNReal.ofReal (psi * r / R)) + ENNReal.ofReal (psi * (1 - r) / R) := by
                gcongr; exact le_self_add
            _ = _ := by ring
        have key := ennreal_deficit₂ had (bdsrTrunc_univ_le hp n (h - u)) hk
        calc (1 : ℝ≥0∞) = _ := hp.coeff_sum.symm
          _ = (ENNReal.ofReal (lam / R) + ENNReal.ofReal (psi * (1 - r) / R)) +
              ENNReal.ofReal (mu / R) + ENNReal.ofReal (psi * r / R) := by ring
          _ ≤ (ENNReal.ofReal (lam / R) * (K (h - u) univ * K (h - u) univ) +
              ENNReal.ofReal (psi * (1 - r) / R) * K (h - u) univ + 2 * c (h - u)) +
              ENNReal.ofReal (mu / R) + ENNReal.ofReal (psi * r / R) := by gcongr
          _ = _ := by simp only [mul_one]; ring
      · rw [indicator_of_notMem hu, add_zero, hp.present_univ]
    have hgm : Measurable fun u => (Iio h).indicator (fun u => 2 * c (h - u)) u :=
      ((hcm.comp (measurable_const.sub measurable_id)).const_mul 2).indicator measurableSet_Iio
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂expMeasure R := by simp
      _ ≤ ∫⁻ u, (g u + (Iio h).indicator (fun u => 2 * c (h - u)) u) ∂expMeasure R :=
          lintegral_mono hpt
      _ = ∫⁻ u, g u ∂expMeasure R +
            ∫⁻ u, (Iio h).indicator (fun u => 2 * c (h - u)) u ∂expMeasure R :=
          lintegral_add_right _ hgm
      _ ≤ _ := by
          gcongr
          · rw [bdsrTrunc, bdsrStep_apply K h MeasurableSet.univ]
          · refine (lintegral_expMeasure_lt_le hR (f := fun y => 2 * c y) (by fun_prop) h).trans ?_
            rw [← lintegral_deficit hR hh n]
            refine setLIntegral_mono' measurableSet_Ioc fun u hu => le_of_eq ?_
            have : 0 ≤ (2 * R * (h - u)) ^ n / n.factorial := by
              have : 0 ≤ h - u := by linarith [hu.2]
              positivity
            simp only [hc]
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul hR]
            ring_nf

/-- Before the present nothing happens: the truncations at a negative height are the law at the
present. -/
theorem bdsrTrunc_univ_of_neg (n : ℕ) {h : ℝ} (hh : h < 0) :
    bdsrTrunc lam mu psi rho r (n + 1) h univ = 1 := by
  have := isFiniteKernel_bdsrTrunc hp n
  have : Fact (0 < bdsRate lam mu psi) := ⟨hp.rate_pos⟩
  have hnull : expMeasure (bdsRate lam mu psi) (Iio h) = 0 := by
    rw [show expMeasure (bdsRate lam mu psi) = volume.withDensity
      (exponentialPDF (bdsRate lam mu psi)) from rfl, withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos hh.le
  rw [bdsrTrunc, bdsrStep_apply _ h MeasurableSet.univ]
  calc ∫⁻ u, _ ∂expMeasure (bdsRate lam mu psi) = ∫⁻ _, 1 ∂expMeasure (bdsRate lam mu psi) := by
        refine lintegral_congr_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with u hu
        rw [ite_eq_right_iff.2 fun h' => absurd (mem_Iio.2 h') hu, hp.present_univ]
    _ = 1 := by simp

/-- **Non-explosion**: the total mass of the truncations tends to `1`. -/
theorem tendsto_bdsrTrunc_univ (h : ℝ) :
    Filter.Tendsto (fun n => bdsrTrunc lam mu psi rho r n h univ) Filter.atTop (nhds 1) := by
  rcases lt_or_ge h 0 with hh | hh
  · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact bdsrTrunc_univ_of_neg hp m hh
  · have hc := (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * bdsRate lam mu psi * h))
    have h0 := ENNReal.tendsto_ofReal hc
    rw [ENNReal.ofReal_zero] at h0
    have hc' := ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at hc'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hc' tendsto_const_nhds (fun n => ?_)
      (fun n => bdsrTrunc_univ_le hp n h)
    exact tsub_le_iff_right.2 (bdsrTrunc_deficit hp n hh)

/-! ### The law of the process -/

/-- The increments of the truncations. -/
noncomputable def bdsrInc (n : ℕ) : Kernel ℝ Planar where
  toFun h := bdsrTrunc lam mu psi rho r (n + 1) h - bdsrTrunc lam mu psi rho r n h
  measurable' := by
    have := isFiniteKernel_bdsrTrunc hp n
    exact measurable_sub_kernel (bdsrTrunc_mono hp n)

/-- **The law of the reconstructed tree, with sampled ancestors, of the birth-death-sampling process
with removal probability `r`** started from one lineage at height `h`: the limit of the
truncations. -/
noncomputable def bdsrLaw : Kernel ℝ Planar := Kernel.sum (bdsrInc hp)

theorem sum_bdsrInc (N : ℕ) (h : ℝ) :
    ∑ k ∈ Finset.range N, bdsrInc hp k h = bdsrTrunc lam mu psi rho r N h := by
  induction N with
  | zero => simp [bdsrTrunc]
  | succ N ih =>
    have := isFiniteKernel_bdsrTrunc hp N
    rw [Finset.sum_range_succ, ih, add_comm]
    exact Measure.sub_add_cancel_of_le (bdsrTrunc_mono hp N h)

/-- Integrals against the law are limits of integrals against the truncations. -/
theorem lintegral_bdsrLaw (f : Planar → ℝ≥0∞) (h : ℝ) :
    ∫⁻ x, f x ∂bdsrLaw hp h = ⨆ N, ∫⁻ x, f x ∂bdsrTrunc lam mu psi rho r N h := by
  rw [bdsrLaw, Kernel.sum_apply, lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun N => ?_
  rw [← sum_bdsrInc hp N h]
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, lintegral_add_measure, ih]

theorem bdsrLaw_apply {s : Set Planar} (hs : MeasurableSet s) (h : ℝ) :
    bdsrLaw hp h s = ⨆ N, bdsrTrunc lam mu psi rho r N h s := by
  have := lintegral_bdsrLaw hp (s.indicator 1) h
  simp only [lintegral_indicator_one hs] at this
  exact this

theorem bdsrTrunc_le_bdsrLaw (N : ℕ) (h : ℝ) : bdsrTrunc lam mu psi rho r N h ≤ bdsrLaw hp h :=
  Measure.le_iff.2 fun s hs => by
    rw [bdsrLaw_apply hp hs]; exact le_iSup (fun N => bdsrTrunc lam mu psi rho r N h s) N

/-- **The law is a probability measure at every height**: the process does not explode. -/
instance isMarkovKernel_bdsrLaw : IsMarkovKernel (bdsrLaw hp) := by
  refine ⟨fun h => ⟨?_⟩⟩
  rw [bdsrLaw_apply hp MeasurableSet.univ]
  exact le_antisymm (iSup_le fun N => bdsrTrunc_univ_le hp N h)
    (le_of_tendsto' (tendsto_bdsrTrunc_univ hp h)
      fun N => le_iSup (fun N => bdsrTrunc lam mu psi rho r N h univ) N)

/-! ### The law is the fixed point of the first step -/

theorem bdsrTrunc_mono' {N N' : ℕ} (hN : N ≤ N') (h : ℝ) :
    bdsrTrunc lam mu psi rho r N h ≤ bdsrTrunc lam mu psi rho r N' h :=
  (monotone_nat_of_le_succ (f := fun N => bdsrTrunc lam mu psi rho r N h)
    fun n => bdsrTrunc_mono hp n h) hN

/-- The product of the law with itself is the limit of the products of the truncations. -/
theorem prod_bdsrLaw (y : ℝ) {t : Set (Planar × Planar)} (ht : MeasurableSet t) :
    (bdsrLaw hp y).prod (bdsrLaw hp y) t
      = ⨆ n, (bdsrTrunc lam mu psi rho r n y).prod (bdsrTrunc lam mu psi rho r n y) t := by
  have hF := isFiniteKernel_bdsrTrunc hp
  rw [Measure.prod_apply ht, lintegral_bdsrLaw]
  simp_rw [bdsrLaw_apply hp (measurable_prodMk_left ht)]
  have : ∀ M, ∫⁻ x, ⨆ N, bdsrTrunc lam mu psi rho r N y (Prod.mk x ⁻¹' t)
        ∂bdsrTrunc lam mu psi rho r M y
      = ⨆ N, ∫⁻ x, bdsrTrunc lam mu psi rho r N y (Prod.mk x ⁻¹' t)
        ∂bdsrTrunc lam mu psi rho r M y :=
    fun M => lintegral_iSup (fun N => measurable_measure_prodMk_left ht)
      fun N N' hN x => bdsrTrunc_mono' hp hN y _
  simp_rw [this]
  refine (iSup_iSup_diag (f := fun M N => ∫⁻ x, bdsrTrunc lam mu psi rho r N y (Prod.mk x ⁻¹' t)
      ∂bdsrTrunc lam mu psi rho r M y)
    (fun N M M' hM => lintegral_mono' (bdsrTrunc_mono' hp hM y) le_rfl)
    (fun M N N' hN => lintegral_mono fun x => bdsrTrunc_mono' hp hN y _)).trans ?_
  exact iSup_congr fun n => (Measure.prod_apply ht).symm

theorem bdsrEvent_bdsrLaw (y : ℝ) {s : Set Planar} (hs : MeasurableSet s) :
    bdsrEvent lam mu psi r (bdsrLaw hp) y s
      = ⨆ n, bdsrEvent lam mu psi r (bdsrTrunc lam mu psi rho r n) y s := by
  have hF := isFiniteKernel_bdsrTrunc hp
  simp_rw [bdsrEvent_apply, bdsBirth_apply _ _ hs, bdsrSample_apply _ _ hs]
  rw [prod_bdsrLaw hp y (Planar.measurable_join_right y hs),
    bdsrLaw_apply hp (Planar.measurable_sa_right y hs), ENNReal.mul_iSup, ENNReal.mul_iSup,
    ENNReal.iSup_add, ENNReal.iSup_add]
  refine ENNReal.iSup_add_iSup_of_monotone (ι := ℕ)
    (f := fun n => ENNReal.ofReal (lam / bdsRate lam mu psi) *
      ((bdsrTrunc lam mu psi rho r n y).prod (bdsrTrunc lam mu psi rho r n y))
        ((fun z : Planar × Planar => Planar.join y z.1 z.2) ⁻¹' s) +
      ENNReal.ofReal (mu / bdsRate lam mu psi) * Measure.dirac Planar.empty s +
      ENNReal.ofReal (psi * r / bdsRate lam mu psi) * Measure.dirac (Planar.tip y) s)
    (g := fun n => ENNReal.ofReal (psi * (1 - r) / bdsRate lam mu psi) *
      bdsrTrunc lam mu psi rho r n y (Planar.sa y ⁻¹' s)) (fun n n' hn => ?_) (fun n n' hn => ?_)
  · dsimp only
    gcongr
    all_goals exact bdsrTrunc_mono' hp hn y
  · dsimp only
    gcongr
    exact bdsrTrunc_mono' hp hn y

/-- **The law of the process is the fixed point of the first-step operator.** -/
theorem bdsrStep_bdsrLaw : bdsrStep lam mu psi rho r (bdsrLaw hp) = bdsrLaw hp := by
  have hF := isFiniteKernel_bdsrTrunc hp
  ext h s hs
  rw [bdsrStep_apply _ h hs, bdsrLaw_apply hp hs h]
  have hg : ∀ u, (if u < h then bdsrEvent lam mu psi r (bdsrLaw hp) (h - u) s
        else bdsPresent rho s)
      = ⨆ n, (if u < h then bdsrEvent lam mu psi r (bdsrTrunc lam mu psi rho r n) (h - u) s
          else bdsPresent rho s) := by
    intro u
    split_ifs
    · exact bdsrEvent_bdsrLaw hp _ hs
    · exact iSup_const.symm
  simp_rw [hg]
  refine (lintegral_iSup (fun n => Measurable.ite measurableSet_Iio
      ((Kernel.measurable_coe _ hs).comp (measurable_const.sub measurable_id)) measurable_const)
    (fun n n' hn u => by
      dsimp only
      split_ifs
      · exact bdsrEvent_mono (fun y => bdsrTrunc_mono' hp hn y) _ hs
      · exact le_rfl)).trans ?_
  have e : ∀ n, ∫⁻ u, (if u < h then bdsrEvent lam mu psi r (bdsrTrunc lam mu psi rho r n) (h - u) s
      else bdsPresent rho s) ∂expMeasure (bdsRate lam mu psi)
      = bdsrTrunc lam mu psi rho r (n + 1) h s := fun n => (bdsrStep_apply _ h hs).symm
  refine (iSup_congr e).trans ?_
  exact (Monotone.iSup_nat_add (f := fun n => bdsrTrunc lam mu psi rho r n h s)
    (fun n n' hn => bdsrTrunc_mono' hp hn h s) 1)

end PhyloLean

/-! ### At `r = 1`: the process with removal -/

namespace PhyloLean

variable {lam mu psi rho : ℝ}

/-- The parameters with `r = 1`. -/
theorem BdsParams.withRemoval (hp : BdsParams lam mu psi rho) : BdsrParams lam mu psi rho 1 :=
  { hp with r_nonneg := zero_le_one, r_le_one := le_rfl }

theorem bdsrTrunc_one (hp : BdsParams lam mu psi rho) (n : ℕ) :
    bdsrTrunc lam mu psi rho 1 n = bdsTrunc lam mu psi rho n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := isFiniteKernel_bdsTrunc hp n
    rw [bdsrTrunc, bdsTrunc, ih, bdsrStep_one]

/-- **At `r = 1` the law is that of the process with removal**, `bdsLaw`. -/
theorem bdsrLaw_one (hp : BdsrParams lam mu psi rho 1) : bdsrLaw hp = bdsLaw hp.toBdsParams := by
  have e : ∀ n, bdsrInc hp n = bdsInc hp.toBdsParams n := fun n => by
    ext h : 1
    change bdsrTrunc lam mu psi rho 1 (n + 1) h - bdsrTrunc lam mu psi rho 1 n h
      = bdsTrunc lam mu psi rho (n + 1) h - bdsTrunc lam mu psi rho n h
    rw [bdsrTrunc_one hp.toBdsParams, bdsrTrunc_one hp.toBdsParams]
  rw [bdsrLaw, bdsLaw, funext e]

end PhyloLean
