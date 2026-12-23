import PhyloLean.Cites
import PhyloLean.BirthDeath.Forward.RootJointSA
import PhyloLean.BirthDeath.Forward.ExtantSA

/-!
# The fossilized birth-death law of the tree conditioned on the root age

The root-age law (CODEPhylo/phylolean#20): Gavryushkina et al. (2014), eq. (3), the law of BEAST's
`SABirthDeathModel` with `conditionOnRoot`, for a general removal probability `r`. Two independent
lineages of the process start at the root age `R`; the number `n ≥ 2` of samples is random.

The outcomes are the trees with any number of samples (`FBDTree`): `n - 2`, the sampling times of
the samples labelled by `Fin n`, and the sampled-ancestor tree on them, the labelling uniformly
random. The unnormalised law `fbdRootMass` has, for `n` samples, the density
`2 ^ (n - 1) / n! · g(R)²` times `saRootMeasure d R`, with respect to `δ₀ + Leb` on each sampling
time in `[0, R]`; by the fixed-root bridge of `RootBridgeSA` it is the law of the two lineages on
the event that both leave samples (`fbdRootMass_eq_forward`). Two laws:

* `fbdRootLaw`, conditioned on a sample on each side of the root: the mass is `(1 - p₀(R))²`
  (`fbdRootMass_univ`).
* `fbdRootExtantLaw`, conditioned on a sample *at the present* on each side of the root
  (`extantBoth R`: two samples at time `0` whose most recent common ancestor is the root): the mass
  of the event is `(1 - p̂₀(R))²` (`fbdRootMass_extantBoth`), with `p̂₀ = bdsrPHat0` of `ExtantSA`.

Each is a probability measure and a kernel in `(λ, μ, ψ, ρ, r, R)`.

Eq. (3) of the paper has the factor `λ` of the root in the density and `λ (1 - p₀(R))²` (or
`λ (1 - p̂₀(R))²`) as the normaliser; the `λ` cancels, and here neither has it. The paper's density
is of oriented trees; here the samples are labelled at random, which is the factor
`2 ^ (n - 1) / n!` and `ψ (1 - r) / 2` for a sampled ancestor (in `saRootMeasure`), so that the
density of a labelled tree is `1 / n!` times that of BEAST.

That the event `extantBoth R` of labelled trees is the event that both lineages leave a sample at
the present holds almost surely: the labelled tree determines the matrix of heights of the planar
tree (`bdsrRootLabelled_tips`), and no gap of either lineage is at the root age
(`bdsrLaw_gap_ge`).

| Object | Meaning |
|---|---|
| `FBDTree` | sampled-ancestor trees with any number `n ≥ 2` of samples, with their sampling times |
| `fbdRootMass … R` | the unnormalised law of the tree of two lineages at `R`, both sampled |
| `extantBothSet R`, `extantBoth R` | an extant sample on each side of the root |
| `fbdRootLaw … R` | **the law conditioned on the root age, a sample on each side** |
| `fbdRootExtantLaw … R` | **the law conditioned on the root age, an extant sample on each side** |
| `fbdRootKernel`, `fbdRootExtantKernel` | the two laws as kernels in the parameters |

| Theorem | Statement |
|---|---|
| `bdsP0_lt_one` | `p₀(t) < 1` for `t > 0` |
| `bdsrLaw_prod_both` | both lineages leave samples with probability `(1 - p₀(R))²` |
| `bdsrLaw_gap_ge` | no gap of the tree of a lineage at `h` is at `h` or above, almost surely |
| `gapMax_rt_join` | the largest gap between two tips of two joined trees is the root exactly for tips on either side |
| `bdsrRootLabelled_eq_saRootJoint` | the fixed-root bridge as an equality of measures |
| `bdsrRootLabelled_extantBothSet` | **the event of an extant sample on each side, under the labelled law of the two lineages** |
| `fbdRootMass_eq_forward` | the unnormalised law is the law of the forward process |
| `fbdRootMass_univ` | **its mass is `(1 - p₀(R))²`** |
| `fbdRootMass_extantBoth` | **the mass of an extant sample on each side is `(1 - p̂₀(R))²`** |
| `lintegral_fbdRootLaw`, `lintegral_fbdRootExtantLaw` | **the densities** (the shape of eq. (3)) |
| `isProbabilityMeasure_fbdRootLaw` | **the law conditioned on the root age is a probability measure** |
| `isProbabilityMeasure_fbdRootExtantLaw` | **so is the law conditioned on an extant sample on each side**, for `ρ > 0` |
| `measurable_fbdRootLaw`, `measurable_fbdRootExtantLaw` | **the laws are measurable in the parameters** |
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

/-! ### The probability of no sample is less than one -/

private theorem p0_aux {c d a E1 E2 lr : ℝ} (hca : 0 < c + a) (hd : -1 < d)
    (hcd : c * d = -a + lr) (hlr : 0 ≤ lr) (hE1 : 1 < E1) (hE2 : 0 < E2) (hE2' : E2 < 1) :
    -a * (E2 * (1 - d) + E1 * (1 + d)) < c * (E1 * (1 + d) - E2 * (1 - d)) := by
  have hX : 0 < (1 + d) * (c + a) := mul_pos (by linarith) hca
  have hXY : (1 + d) * (c + a) - (1 - d) * (c - a) = 2 * lr := by linear_combination 2 * hcd
  have h1 : (1 + d) * (c + a) < E1 * ((1 + d) * (c + a)) := by nlinarith
  have h2 : E2 * ((1 - d) * (c - a)) ≤ (1 + d) * (c + a) := by
    rcases le_or_gt 0 ((1 - d) * (c - a)) with hY | hY
    · nlinarith [mul_le_of_le_one_left hY hE2'.le]
    · nlinarith [mul_neg_of_pos_of_neg hE2 hY]
  nlinarith [h1, h2]

/-- **A lineage above the present leaves a sample with positive probability**: `p₀(t) < 1` for
`t > 0`. -/
theorem bdsP0_lt_one (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 ≤ rho) {t : ℝ} (ht : 0 < t) :
    bdsP0 lam mu psi rho t < 1 := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hrho
  have hB := bdsB_pos hc1 hc2 ht.le
  have hsq := bdsC1_sq (lam := lam) (mu := mu) (psi := psi) (mul_nonneg hl.le hpsi.le)
  have hcd : bdsC1 lam mu psi * bdsC2 lam mu psi rho = -(lam - mu - psi) + 2 * lam * rho := by
    have := hc1.ne'
    unfold bdsC2
    field_simp
    ring
  have hca : 0 < bdsC1 lam mu psi + (lam - mu - psi) := by
    by_contra hneg
    have h1 : bdsC1 lam mu psi ≤ -(lam - mu - psi) := by linarith
    nlinarith [mul_self_le_mul_self hc1.le h1, mul_pos hl hpsi]
  have hE1 : 1 < Real.exp (bdsC1 lam mu psi * t / 2) := Real.one_lt_exp_iff.2 (by positivity)
  have hE2 : Real.exp (-(bdsC1 lam mu psi * t / 2)) < 1 :=
    (Real.exp_lt_exp.2 (by have : 0 < bdsC1 lam mu psi * t / 2 := by positivity
                           linarith)).trans_eq Real.exp_zero
  have key := p0_aux hca hc2 hcd (by positivity) hE1 (Real.exp_pos _) hE2
  have h2 : (mu + psi - lam) * bdsB lam mu psi rho t < 2 * bdsB' lam mu psi rho t := by
    unfold bdsB bdsB'
    nlinarith [key]
  have h3 : mu + psi - lam < 2 * (bdsB' lam mu psi rho t / bdsB lam mu psi rho t) := by
    rw [← mul_div_assoc, lt_div_iff₀ hB]
    exact h2
  unfold bdsP0
  rw [div_lt_one (by positivity)]
  linarith

/-! ### The two lineages at the root -/

section Forward

variable (hp : BdsrParams lam mu psi rho r)

/-- **Both lineages at the root leave samples with probability `(1 - p₀(R))²`.** -/
theorem bdsrLaw_prod_both (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 ≤ R) :
    ((bdsrLaw hp R).prod (bdsrLaw hp R)) Planar.both
      = ENNReal.ofReal ((1 - bdsP0 lam mu psi rho R) ^ 2) := by
  have e : Planar.both = Planar.noSampleᶜ ×ˢ Planar.noSampleᶜ := Set.ext fun z => Iff.rfl
  have hE : bdsrExtE hp R = ENNReal.ofReal (bdsrExt hp R) :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (bdsrExtE_le_one hp R))).symm
  have h1 : bdsrExt hp R ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (bdsrExtE_le_one hp R)
    show (bdsrExtE hp R).toReal ≤ 1
    simpa using this
  have h1' : 0 ≤ 1 - bdsP0 lam mu psi rho R := by
    rw [← bdsrExt_eq_bdsP0 hp hl hpsi hR]; linarith
  have hA : bdsrLaw hp R Planar.noSampleᶜ = ENNReal.ofReal (1 - bdsrExt hp R) := by
    rw [prob_compl_eq_one_sub Planar.measurableSet_noSample,
      show bdsrLaw hp R Planar.noSample = bdsrExtE hp R from rfl, hE, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (show 0 ≤ bdsrExt hp R from ENNReal.toReal_nonneg)]
  rw [e, Measure.prod_prod, hA, bdsrExt_eq_bdsP0 hp hl hpsi hR, sq, ENNReal.ofReal_mul h1']

/-- A measure of the two lineages on an event on which both leave samples, by the number of
samples. -/
theorem tsum_bothCount_inter (μ : Measure (Planar × Planar)) {T : Set (Planar × Planar)}
    (hT : MeasurableSet T) (hsub : T ⊆ Planar.both) :
    ∑' k : ℕ, μ (Planar.bothCount (k + 2) ∩ T) = μ T := by
  rw [← measure_iUnion]
  · congr 1
    ext z
    simp only [mem_iUnion, mem_inter_iff, exists_and_right, and_iff_right_iff_imp]
    intro hz
    have hb := hsub hz
    have h1 : z.1.1 ≠ 0 := hb.1
    have h2 : z.2.1 ≠ 0 := hb.2
    refine ⟨z.1.1 + z.2.1 - 2, ?_, hb⟩
    show z.1.1 + z.2.1 = z.1.1 + z.2.1 - 2 + 2
    omega
  · intro i j hij
    refine Set.disjoint_left.2 fun z hi hj => hij ?_
    have h1 : z.1.1 + z.2.1 = i + 2 := hi.1.1
    have h2 : z.1.1 + z.2.1 = j + 2 := hj.1.1
    omega
  · exact fun k => (Planar.measurableSet_bothCount _).inter hT

/-- **No gap of the tree of a lineage at height `h` is at `h` or above**, almost surely. -/
theorem bdsrLaw_gap_ge (hl : 0 < lam) (hpsi : 0 < psi) {h : ℝ} (hh : 0 ≤ h) :
    bdsrLaw hp h {a : Planar | ∃ j, j + 1 < a.1 ∧ h ≤ a.2.2 j} = 0 := by
  set B : ∀ m : ℕ, Set (PlanarVec m) := fun m => ⋃ j ∈ Finset.range m, {w | h ≤ w.gapH j} with hBdef
  have hB : ∀ m, MeasurableSet (B m) := fun m =>
    Finset.measurableSet_biUnion _ fun j _ =>
      measurableSet_le measurable_const (PlanarVec.measurable_gapH m j)
  refine measure_mono_null (t := ⋃ m : ℕ, Planar.rt m ⁻¹' B m ∩ {a | a.count = m + 1}) ?_
    (measure_iUnion_null fun m => ?_)
  · rintro a ⟨j, hj, hge⟩
    refine mem_iUnion.2 ⟨a.1 - 1, ?_, ?_⟩
    · refine mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (by omega), ?_⟩
      have hjm : j < a.1 - 1 := by omega
      show h ≤ (Planar.rt (a.1 - 1) a).gapH j
      simpa [PlanarVec.gapH, hjm, Planar.rt] using hge
    · show a.1 = a.1 - 1 + 1
      omega
  · have key := bdsrLaw_tree hp hl hpsi m hh
    have e : bdsrLaw hp h (Planar.rt m ⁻¹' B m ∩ {a | a.count = m + 1})
        = ((bdsrLaw hp h).restrict {a | a.count = m + 1}).map (Planar.rt m) (B m) := by
      rw [Measure.map_apply (Planar.measurable_rt m) (hB m),
        Measure.restrict_apply (Planar.measurable_rt m (hB m))]
    rw [e, key, bdsrTreeMeasure_apply]
    refine Finset.sum_eq_zero fun D _ => ?_
    rw [withDensity_apply _ (hB m), ← lintegral_indicator (hB m)]
    refine (lintegral_congr fun w => ?_).trans lintegral_zero
    by_cases hw : w ∈ B m
    · rw [indicator_of_mem hw]
      refine bdsrTreeDens_of_not_valid fun hv => ?_
      obtain ⟨j, hj, hge⟩ := mem_iUnion₂.1 hw
      have := (hv.1.2.1 j (Finset.mem_range.1 hj)).2
      exact absurd hge (not_le.2 this)
    · rw [indicator_of_notMem hw]

end Forward

/-! ### The gaps and tips of two joined trees -/

theorem PlanarVec.gapMax_dummy {m : ℕ} (w : PlanarVec m) (i j : ℕ) :
    w.dummy.gapMax i j = w.gapMax i j := by
  have e : w.dummy.gapH = w.gapH := by
    funext l
    unfold PlanarVec.gapH
    split <;> rfl
  unfold PlanarVec.gapMax
  rw [e]

theorem Planar.join_eq {R : ℝ} {a b : Planar} (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) :
    Planar.join R a b = (a.1 + b.1,
      fun i => if i < a.1 then a.2.1 i else b.2.1 (i - a.1),
      fun i => if i + 1 < a.1 then a.2.2 i else if i + 1 = a.1 then R else b.2.2 (i - a.1)) := by
  simp only [Planar.join, ha, hb, ↓reduceIte]

/-- **The largest gap between two tips of two trees joined at `R` is `R` exactly when the tips are
on either side**, when the gaps of the two trees are below `R`. -/
theorem gapMax_rt_join {m : ℕ} {R : ℝ} {a b : Planar} (ha : a.1 ≠ 0) (hb : b.1 ≠ 0)
    (hm : a.1 + b.1 = m + 1) (hga : ∀ j, j + 1 < a.1 → a.2.2 j < R)
    (hgb : ∀ j, j + 1 < b.1 → b.2.2 j < R) {i j : ℕ} (hij : i < j) (hj : j < m + 1) :
    (Planar.rt m (Planar.join R a b)).gapMax i j = R ↔ i < a.1 ∧ a.1 ≤ j := by
  have hg : ∀ l, l < m → (Planar.rt m (Planar.join R a b)).gapH l
      = if l + 1 < a.1 then a.2.2 l else if l + 1 = a.1 then R else b.2.2 (l - a.1) := by
    intro l hl
    rw [Planar.join_eq ha hb]
    simp only [PlanarVec.gapH, hl, ↓reduceDIte, Planar.rt]
  have hle : ∀ l ∈ Finset.Ico i j, (Planar.rt m (Planar.join R a b)).gapH l ≤ R ∧
      ((Planar.rt m (Planar.join R a b)).gapH l = R ↔ l + 1 = a.1) := by
    intro l hl
    have hl' := Finset.mem_Ico.1 hl
    rw [hg l (by omega)]
    split_ifs with h1 h2
    · exact ⟨(hga l h1).le, fun h => absurd h (hga l h1).ne, fun h => by omega⟩
    · exact ⟨le_rfl, fun _ => h2, fun _ => rfl⟩
    · have hlt : l - a.1 + 1 < b.1 := by omega
      exact ⟨(hgb _ hlt).le, fun h => absurd h (hgb _ hlt).ne, fun h => absurd h h2⟩
  have hne : (Finset.Ico i j).Nonempty := ⟨i, Finset.mem_Ico.2 ⟨le_rfl, hij⟩⟩
  unfold PlanarVec.gapMax
  rw [dite_eq_left hne]
  constructor
  · intro h
    obtain ⟨l, hl, hl'⟩ := Finset.exists_mem_eq_sup' hne (Planar.rt m (Planar.join R a b)).gapH
    have h1 := (hle l hl).2.1 (hl'.symm.trans h)
    have h2 := Finset.mem_Ico.1 hl
    omega
  · rintro ⟨h1, h2⟩
    refine le_antisymm (Finset.sup'_le hne _ fun l hl => (hle l hl).1) ?_
    have hl : a.1 - 1 ∈ Finset.Ico i j := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    calc R = (Planar.rt m (Planar.join R a b)).gapH (a.1 - 1) :=
          ((hle _ hl).2.2 (by omega)).symm
      _ ≤ _ := Finset.le_sup' _ hl

/-! ### An extant sample on each side of the root -/

section Extant

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **An extant sample on each side of the root at `R`**: two samples at the present whose most
recent common ancestor is at `R`. -/
def extantBothSet (R : ℝ) : Set ((ι → ℝ) × SATree ι) :=
  {p | ∃ a b, p.1 a = 0 ∧ p.1 b = 0 ∧ p.2.2.toGen a b = R}

theorem measurableSet_extantBothSet_comp {Φ : Type*} [MeasurableSpace Φ] {RF : Φ → ℝ}
    (hR : Measurable RF) :
    MeasurableSet {q : Φ × ((ι → ℝ) × SATree ι) | q.2 ∈ extantBothSet (RF q.1)} := by
  have e : {q : Φ × ((ι → ℝ) × SATree ι) | q.2 ∈ extantBothSet (RF q.1)}
      = ⋃ a : ι, ⋃ b : ι, ({q | q.2.1 a = 0} ∩
          ({q | q.2.1 b = 0} ∩ {q | q.2.2.2.toGen a b = RF q.1})) := by
    ext q
    simp only [extantBothSet, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
  rw [e]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
  have hd : ∀ c : ι, Measurable fun q : Φ × ((ι → ℝ) × SATree ι) => q.2.1 c := fun c =>
    (measurable_pi_apply c).comp (measurable_fst.comp measurable_snd)
  have hg : Measurable fun q : Φ × ((ι → ℝ) × SATree ι) => q.2.2.2.toGen a b :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (TimeTree.measurable_toGen.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  exact (measurableSet_eq_fun (hd a) measurable_const).inter
    ((measurableSet_eq_fun (hd b) measurable_const).inter
      (measurableSet_eq_fun hg (hR.comp measurable_fst)))

theorem measurableSet_extantBothSet (R : ℝ) : MeasurableSet (extantBothSet (ι := ι) R) :=
  (measurable_prodMk_left : Measurable (Prod.mk R))
    (measurableSet_extantBothSet_comp (ι := ι) (RF := fun x : ℝ => x) measurable_id)

/-- A matrix whose tree has all the tips is the matrix of its tree. -/
theorem toGen_treeOfGen_of_tips (hn : 2 ≤ Fintype.card ι) {G : Gen ι}
    (h : (treeOfGen G).tips = Finset.univ) : (treeOfGen G).toGen = G := by
  by_contra hne
  have hex : ¬ ∃ t : TimeTree ι, t.tips = Finset.univ ∧ t.toGen = G :=
    fun hex => hne (toGen_treeOfGen hex)
  have e : treeOfGen G = TimeTree.leaf (Classical.arbitrary ι) 0 := by
    unfold treeOfGen
    rw [dite_eq_right hex]
  rw [e] at h
  have hc := congrArg Finset.card h
  rw [TimeTree.card_tips, Finset.card_univ] at hc
  have h1 : (TimeTree.leaf (Classical.arbitrary ι) (0 : ℝ)).leafCount = 1 := rfl
  omega

/-- **The labelled tree of two joined trees has an extant sample on each side of the root exactly
when each of the two trees has an extant sample**, when the gaps of the two are below the root and
the matrix of the labelled tree is that of the planar tree. -/
theorem saLabelledOf_join_mem_extantBothSet {m : ℕ} (e : Fin (m + 1) ≃ ι) {R : ℝ} (hR : 0 < R)
    {a b : Planar} (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hm : a.1 + b.1 = m + 1)
    (hga : ∀ j, j + 1 < a.1 → a.2.2 j < R) (hgb : ∀ j, j + 1 < b.1 → b.2.2 j < R)
    (hG : (saOf e (Planar.rt m (Planar.join R a b))).2.toGen
      = labelGen e (Planar.rt m (Planar.join R a b)).dummy) :
    saLabelledOf e (Planar.join R a b) ∈ extantBothSet R ↔
      a ∉ Planar.noExtant ∧ b ∉ Planar.noExtant := by
  have ht : ∀ c : ι, (saLabelledOf e (Planar.join R a b)).1 c
      = if (e.symm c : ℕ) < a.1 then a.2.1 (e.symm c) else b.2.1 ((e.symm c : ℕ) - a.1) := by
    intro c
    show Planar.rt m (Planar.join R a b) (.inl (e.symm c)) = _
    rw [Planar.join_eq ha hb]
    rfl
  have hdum : ∀ c : ι, (saLabelledOf e (Planar.join R a b)).1 c = 0 →
      (Planar.rt m (Planar.join R a b)).dummy.tipH (e.symm c) ≠ R := by
    intro c hc
    have hc' : Planar.rt m (Planar.join R a b) (.inl (e.symm c)) = 0 := hc
    simp only [PlanarVec.tipH, Fin.is_lt, ↓reduceDIte, Fin.eta, PlanarVec.dummy]
    split_ifs <;> rw [hc'] <;> linarith
  have hgm : ∀ i j, i < j → j < m + 1 →
      ((Planar.rt m (Planar.join R a b)).dummy.gapMax i j = R ↔ i < a.1 ∧ a.1 ≤ j) := by
    intro i j hij hj
    rw [PlanarVec.gapMax_dummy]
    exact gapMax_rt_join ha hb hm hga hgb hij hj
  have hext : ∀ {x : Planar}, x ∉ Planar.noExtant ↔ ∃ i, i < x.1 ∧ x.2.1 i = 0 := by
    intro x
    constructor
    · intro hx
      by_contra hc
      push Not at hc
      exact hx hc
    · rintro ⟨i, hi, h0⟩ hx
      exact hx i hi h0
  constructor
  · rintro ⟨c, c', h1, h2, h3⟩
    have h3' : labelGen e (Planar.rt m (Planar.join R a b)).dummy c c' = R := by
      rw [← hG]; exact h3
    unfold labelGen at h3'
    by_cases hcc : c = c'
    · rw [ite_eq_left hcc] at h3'
      exact absurd h3' (hdum c h1)
    · rw [ite_eq_right hcc] at h3'
      have hne : (e.symm c : ℕ) ≠ (e.symm c' : ℕ) := fun h =>
        hcc (e.symm.injective (Fin.val_injective h))
      have hp := (e.symm c).isLt
      have hq := (e.symm c').isLt
      rw [ht c] at h1
      rw [ht c'] at h2
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at h3'
        obtain ⟨k1, k2⟩ := (hgm _ _ hlt hq).1 h3'
        rw [ite_eq_left k1] at h1
        rw [ite_eq_right (not_lt.2 k2)] at h2
        exact ⟨hext.2 ⟨_, k1, h1⟩, hext.2 ⟨_, by omega, h2⟩⟩
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at h3'
        obtain ⟨k1, k2⟩ := (hgm _ _ hlt hp).1 h3'
        rw [ite_eq_left k1] at h2
        rw [ite_eq_right (not_lt.2 k2)] at h1
        exact ⟨hext.2 ⟨_, k1, h2⟩, hext.2 ⟨_, by omega, h1⟩⟩
  · rintro ⟨hna, hnb⟩
    obtain ⟨i, hi, hi0⟩ := hext.1 hna
    obtain ⟨i', hi', hi0'⟩ := hext.1 hnb
    have hlt : i < a.1 + i' := by omega
    refine ⟨e ⟨i, by omega⟩, e ⟨a.1 + i', by omega⟩, ?_, ?_, ?_⟩
    · rw [ht, Equiv.symm_apply_apply]
      simp only [hi, ↓reduceIte, hi0]
    · rw [ht, Equiv.symm_apply_apply]
      simp only [Nat.not_lt.2 (Nat.le_add_right a.1 i'), ↓reduceIte, Nat.add_sub_cancel_left, hi0']
    · show (saOf e (Planar.rt m (Planar.join R a b))).2.toGen _ _ = R
      rw [hG]
      unfold labelGen
      have hcc : e ⟨i, by omega⟩ ≠ e ⟨a.1 + i', by omega⟩ := fun h => by
        have := congrArg Fin.val (e.injective h)
        simp only at this
        omega
      rw [ite_eq_right hcc]
      simp only [Equiv.symm_apply_apply]
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact (hgm _ _ hlt (by omega)).2 ⟨hi, Nat.le_add_right _ _⟩

variable (hp : BdsrParams lam mu psi rho r)

/-- **The fixed-root bridge, as an equality of measures**: the labelled law of the two lineages at
the root is `2 ^ (n - 1) / n! · g(R)²` times the joint measure `saRootJoint`. -/
theorem bdsrRootLabelled_eq_saRootJoint (hl : 0 < lam) (hpsi : 0 < psi)
    (hn : 2 ≤ Fintype.card ι) {R : ℝ} (hR : 0 < R) :
    bdsrRootLabelled (ι := ι) hp R
      = (orientConst ι * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2)) •
          saRootJoint lam mu psi rho r R := by
  ext S hS
  have h1 := lintegral_bdsrRootLabelled hp hl hpsi hn hR (F := S.indicator 1)
    (measurable_one.indicator hS)
  rw [lintegral_indicator_one hS] at h1
  have h2 := lintegral_saRootJoint (lam := lam) (mu := mu) (psi := psi) (rho := rho) (r := r) hn R
    (F := S.indicator 1) (measurable_one.indicator hS)
  rw [lintegral_indicator_one hS] at h2
  rw [h1, ← h2, smul_apply, smul_eq_mul, mul_assoc]

/-- The labelled tree of the two lineages has all the tips, almost surely. -/
theorem bdsrRootLabelled_tips (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ}
    (hR : 0 < R) :
    bdsrRootLabelled (ι := ι) hp R {p | p.2.2.tips ≠ Finset.univ} = 0 := by
  classical
  have hB : MeasurableSet {p : (ι → ℝ) × SATree ι | p.2.2.tips ≠ Finset.univ} :=
    (measurable_snd.comp measurable_snd) (TimeTree.measurableSet_tips_eq Finset.univ).compl
  rw [bdsrRootLabelled_eq_saRootJoint hp hl hpsi hn hR, smul_apply, saRootJoint_apply R hB,
    smul_eq_mul]
  refine mul_eq_zero.2 (Or.inr (Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun τ _ => ?_))
  split_ifs
  · refine (lintegral_congr fun z => ?_).trans lintegral_zero
    by_cases hz : z ∈ {z | saRootJointMap R A τ.1 z ∈
        {p : (ι → ℝ) × SATree ι | p.2.2.tips ≠ Finset.univ}}
    · rw [indicator_of_mem hz]
      unfold saRootJointDens saRootDens
      by_cases hv : rootHeights R z.2 ∈ validHeights (saTimes (saSubstRoot τ.1 A z.1 z.2) A) τ.1
      · exact absurd (exists_treeOfHeights hv).choose_spec.1 hz
      · rw [indicator_of_notMem hv, mul_zero]
    · rw [indicator_of_notMem hz]
  · rfl

/-- **The event of an extant sample on each side of the root, under the labelled law**: it is the
event that each of the two lineages leaves a sample at the present. -/
theorem bdsrRootLabelled_extantBothSet (hl : 0 < lam) (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι)
    {R : ℝ} (hR : 0 < R) :
    bdsrRootLabelled (ι := ι) hp R (extantBothSet R)
      = ((bdsrLaw hp R).prod (bdsrLaw hp R))
          (Planar.bothCount (Fintype.card ι) ∩ Planar.noExtantᶜ ×ˢ Planar.noExtantᶜ) := by
  have hcardn : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  have hcard : Fintype.card (Fin (Fintype.card ι - 1 + 1) ≃ ι) = (Fintype.card ι).factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hcardn])), Fintype.card_fin, hcardn]
  have hE := measurableSet_extantBothSet (ι := ι) R
  have hB : MeasurableSet {p : (ι → ℝ) × SATree ι | p.2.2.tips ≠ Finset.univ} :=
    (measurable_snd.comp measurable_snd) (TimeTree.measurableSet_tips_eq Finset.univ).compl
  set μ := (bdsrLaw hp R).prod (bdsrLaw hp R) with hμ
  -- the gaps of the two lineages are below the root
  have hN2 : μ ({a : Planar | ∃ j, j + 1 < a.1 ∧ R ≤ a.2.2 j} ×ˢ univ ∪
      univ ×ˢ {a : Planar | ∃ j, j + 1 < a.1 ∧ R ≤ a.2.2 j}) = 0 := by
    refine measure_union_null ?_ ?_
    · rw [hμ, Measure.prod_prod, bdsrLaw_gap_ge hp hl hpsi hR.le, zero_mul]
    · rw [hμ, Measure.prod_prod, bdsrLaw_gap_ge hp hl hpsi hR.le, mul_zero]
  have hnull := bdsrRootLabelled_tips (ι := ι) hp hl hpsi hn hR
  rw [bdsrRootLabelled, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    mul_eq_zero] at hnull
  have hnull' : ∀ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
      (μ.restrict (Planar.bothCount (Fintype.card ι - 1 + 1))).map
        (fun z => saLabelledOf e (Planar.join R z.1 z.2))
        {p | p.2.2.tips ≠ Finset.univ} = 0 := by
    intro e
    rcases hnull with h | h
    · exact absurd (ENNReal.inv_eq_zero.1 h) (ENNReal.natCast_ne_top _)
    · exact Finset.sum_eq_zero_iff.1 h e (Finset.mem_univ e)
  have key : ∀ e : Fin (Fintype.card ι - 1 + 1) ≃ ι,
      (μ.restrict (Planar.bothCount (Fintype.card ι - 1 + 1))).map
        (fun z => saLabelledOf e (Planar.join R z.1 z.2)) (extantBothSet R)
        = μ (Planar.bothCount (Fintype.card ι - 1 + 1) ∩ Planar.noExtantᶜ ×ˢ Planar.noExtantᶜ) := by
    intro e
    have hf := measurable_saLabelledOf_join e R
    have h0 := hnull' e
    rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB)] at h0
    rw [Measure.map_apply hf hE, Measure.restrict_apply (hf hE)]
    refine measure_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, measure_eq_zero_iff_ae_notMem.1 hN2]
      with z hz1 hz2
    have hiff : ∀ hzb : z ∈ Planar.bothCount (Fintype.card ι - 1 + 1),
        (saLabelledOf e (Planar.join R z.1 z.2) ∈ extantBothSet R ↔
          z.1 ∉ Planar.noExtant ∧ z.2 ∉ Planar.noExtant) := by
      intro hzb
      have hga : ∀ j, j + 1 < z.1.1 → z.1.2.2 j < R := fun j hj => by
        by_contra hc
        exact hz2 (Or.inl ⟨⟨j, hj, not_lt.1 hc⟩, mem_univ _⟩)
      have hgb : ∀ j, j + 1 < z.2.1 → z.2.2.2 j < R := fun j hj => by
        by_contra hc
        exact hz2 (Or.inr ⟨mem_univ _, ⟨j, hj, not_lt.1 hc⟩⟩)
      have htips : (saOf e (Planar.rt (Fintype.card ι - 1) (Planar.join R z.1 z.2))).2.tips
          = Finset.univ := by
        by_contra hc
        exact hz1 ⟨hc, hzb⟩
      exact saLabelledOf_join_mem_extantBothSet e hR hzb.2.1 hzb.2.2 hzb.1 hga hgb
        (toGen_treeOfGen_of_tips hn htips)
    constructor
    · rintro ⟨hzE, hzb⟩
      exact ⟨hzb, (hiff hzb).1 hzE⟩
    · rintro ⟨hzb, hzx⟩
      exact ⟨(hiff hzb).2 hzx, hzb⟩
  rw [bdsrRootLabelled, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun e _ => key e]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [hcard, ← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp),
    one_mul, hcardn]

end Extant

/-! ### Trees with any number of samples -/

theorem measurableSet_sigma_iff {α : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)]
    {S : Set (Sigma β)} : MeasurableSet S ↔ ∀ a, MeasurableSet (Sigma.mk a ⁻¹' S) := by
  simp only [MeasurableSpace.measurableSet_iInf, MeasurableSpace.map_def]

theorem measurable_sigmaMk {α : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)] (a : α) :
    Measurable (Sigma.mk a : β a → Sigma β) :=
  fun _ hS => measurableSet_sigma_iff.1 hS a

/-- **Sampled-ancestor trees with any number `n ≥ 2` of samples**: the number `k = n - 2`, the
sampling times of the samples, labelled by `Fin n`, and the sampled-ancestor tree on them. The
labels are those of a uniformly random labelling of the samples. -/
abbrev FBDTree : Type := Σ k : ℕ, (Fin (k + 2) → ℝ) × SATree (Fin (k + 2))

/-- The tree with `k + 2` samples. -/
abbrev FBDTree.mk (k : ℕ) (p : (Fin (k + 2) → ℝ) × SATree (Fin (k + 2))) : FBDTree := ⟨k, p⟩

theorem measurable_fbdTreeMk (k : ℕ) : Measurable (FBDTree.mk k) := measurable_sigmaMk k

/-- **The unnormalised law of the tree of two lineages at the root age `R`, both sampled**: for
`n` samples, `2 ^ (n - 1) / n! · g(R)²` times the joint measure `saRootJoint` of the sampling
times and the tree. -/
noncomputable def fbdRootMass (lam mu psi rho r R : ℝ) : Measure FBDTree :=
  Measure.sum fun k : ℕ =>
    ((orientConst (Fin (k + 2)) * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2)) •
      saRootJoint (ι := Fin (k + 2)) lam mu psi rho r R).map (FBDTree.mk k)

/-- **An extant sample on each side of the root at `R`**, for any number of samples. -/
def extantBoth (R : ℝ) : Set FBDTree := {x | x.2 ∈ extantBothSet R}

theorem measurableSet_extantBoth (R : ℝ) : MeasurableSet (extantBoth R) :=
  measurableSet_sigma_iff.2 fun _ => measurableSet_extantBothSet R

/-- **The fossilized birth-death law of the tree conditioned on the root age `R`**, the root a
birth with a sample on each side: the root-age law (CODEPhylo/phylolean#20), Gavryushkina et al. (2014)
eq. (3), with removal probability `r`. A law of the number of samples, the sampling times and the
sampled-ancestor tree. -/
noncomputable def fbdRootLaw (lam mu psi rho r R : ℝ) : Measure FBDTree :=
  (ENNReal.ofReal ((1 - bdsP0 lam mu psi rho R) ^ 2))⁻¹ • fbdRootMass lam mu psi rho r R

/-- **The fossilized birth-death law of the tree conditioned on the root age `R` and on an extant
sample on each side of the root**: normalised by `(1 - p̂₀(R))²`. -/
noncomputable def fbdRootExtantLaw (lam mu psi rho r R : ℝ) : Measure FBDTree :=
  (ENNReal.ofReal ((1 - bdsrPHat0 lam mu psi rho r R) ^ 2))⁻¹ •
    (fbdRootMass lam mu psi rho r R).restrict (extantBoth R)

section Law

theorem fbdRootMass_apply (lam mu psi rho r R : ℝ) {S : Set FBDTree} (hS : MeasurableSet S) :
    fbdRootMass lam mu psi rho r R S
      = ∑' k : ℕ, orientConst (Fin (k + 2)) * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          saRootJoint (ι := Fin (k + 2)) lam mu psi rho r R (FBDTree.mk k ⁻¹' S) := by
  rw [fbdRootMass, Measure.sum_apply _ hS]
  refine tsum_congr fun k => ?_
  rw [Measure.map_apply (measurable_fbdTreeMk k) hS, smul_apply, smul_eq_mul]

/-- Integrals against the unnormalised law: the density of the sampling times and the tree. -/
theorem lintegral_fbdRootMass (lam mu psi rho r R : ℝ) {F : FBDTree → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂fbdRootMass lam mu psi rho r R
      = ∑' k : ℕ, orientConst (Fin (k + 2)) * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R,
            ∫⁻ t, F ⟨k, (d, t)⟩ ∂saRootMeasure lam mu psi rho r d R
            ∂Measure.pi fun _ : Fin (k + 2) => bdsTipRef := by
  rw [fbdRootMass, lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  have h := lintegral_saRootJoint (lam := lam) (mu := mu) (psi := psi) (rho := rho) (r := r)
    (ι := Fin (k + 2)) (by simp) R (F := fun p => F (FBDTree.mk k p))
    (hF.comp (measurable_fbdTreeMk k))
  rw [lintegral_map hF (measurable_fbdTreeMk k), lintegral_smul_measure, smul_eq_mul, h]

/-- **The density of the law conditioned on the root age** (the shape of Gavryushkina et al. 2014
eq. (3)): for `n` samples, the sampling times `d` in `[0, R]` against `δ₀ + Leb` and the tree
against `saRootMeasure d R` — `ψ (1 - r)` for each sampled ancestor, `ρ` or
`ψ (r + (1 - r) p₀(dᵢ)) / g(dᵢ)` for each other sample, `λ g(x)` for each branching below the
root — times `2 ^ (n - 1) / n! · g(R)² / (1 - p₀(R))²`. -/
@[cites gavryushkina2014
  "the fossilized birth–death law of the tree conditioned on the root age: two lineages at the \
  root age `R`, a random number of samples, conditioned on a sample on each side of the root, \
  normaliser `(1 - p₀(R))²`, or on an extant sample on each side, normaliser `(1 - p̂₀(R))²` \
  with `p̂₀` the probability of no sample at the present (extinction with death rate `μ + r ψ` \
  and sampling `ρ`)"
  "Sources: Gavryushkina, Welch, Stadler and Drummond 2014, eq. (3). derived here from the \
  forward process; the paper's `λ` of the root is in both its density and its normaliser, and is \
  in neither here; the paper states `p̂₀` at `r = 0`, where it does not depend on `ψ`"
  with PhyloLean.fbdRootLaw PhyloLean.fbdRootExtantLaw PhyloLean.lintegral_bdsrRootLabelled PhyloLean.bdsrPHat0 PhyloLean.bdsrExtantNone_eq_bdsrPHat0]
theorem lintegral_fbdRootLaw (lam mu psi rho r R : ℝ) {F : FBDTree → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂fbdRootLaw lam mu psi rho r R
      = (ENNReal.ofReal ((1 - bdsP0 lam mu psi rho R) ^ 2))⁻¹ *
        ∑' k : ℕ, orientConst (Fin (k + 2)) * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R,
            ∫⁻ t, F ⟨k, (d, t)⟩ ∂saRootMeasure lam mu psi rho r d R
            ∂Measure.pi fun _ : Fin (k + 2) => bdsTipRef := by
  rw [fbdRootLaw, lintegral_smul_measure, smul_eq_mul, lintegral_fbdRootMass _ _ _ _ _ _ hF]

/-- **The density of the law conditioned on an extant sample on each side of the root**: the same
density on the event `extantBoth R`, with the normaliser `(1 - p̂₀(R))²`. -/
theorem lintegral_fbdRootExtantLaw (lam mu psi rho r R : ℝ) {F : FBDTree → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x ∂fbdRootExtantLaw lam mu psi rho r R
      = (ENNReal.ofReal ((1 - bdsrPHat0 lam mu psi rho r R) ^ 2))⁻¹ *
        ∑' k : ℕ, orientConst (Fin (k + 2)) * ENNReal.ofReal (bdsG lam mu psi rho R ^ 2) *
          ∫⁻ d in univ.pi fun _ => Icc 0 R,
            ∫⁻ t, (extantBoth R).indicator F ⟨k, (d, t)⟩ ∂saRootMeasure lam mu psi rho r d R
            ∂Measure.pi fun _ : Fin (k + 2) => bdsTipRef := by
  rw [fbdRootExtantLaw, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_indicator (measurableSet_extantBoth R),
    lintegral_fbdRootMass _ _ _ _ _ _ (hF.indicator (measurableSet_extantBoth R))]

variable (hp : BdsrParams lam mu psi rho r)
include hp

/-- **The unnormalised law is the law of the forward process**: two independent lineages at `R`,
both sampled, labelled uniformly at random. -/
theorem fbdRootMass_eq_forward (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 < R)
    {S : Set FBDTree} (hS : MeasurableSet S) :
    fbdRootMass lam mu psi rho r R S
      = ∑' k : ℕ, bdsrRootLabelled (ι := Fin (k + 2)) hp R (FBDTree.mk k ⁻¹' S) := by
  rw [fbdRootMass_apply _ _ _ _ _ _ hS]
  refine tsum_congr fun k => ?_
  rw [bdsrRootLabelled_eq_saRootJoint hp hl hpsi (by simp) hR, smul_apply, smul_eq_mul]

/-- **The mass of the unnormalised law is `(1 - p₀(R))²`**: the probability that both lineages at
the root leave samples. -/
theorem fbdRootMass_univ (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 < R) :
    fbdRootMass lam mu psi rho r R univ = ENNReal.ofReal ((1 - bdsP0 lam mu psi rho R) ^ 2) := by
  rw [fbdRootMass_eq_forward hp hl hpsi hR MeasurableSet.univ]
  have e : ∀ k : ℕ, bdsrRootLabelled (ι := Fin (k + 2)) hp R (FBDTree.mk k ⁻¹' univ)
      = ((bdsrLaw hp R).prod (bdsrLaw hp R)) (Planar.bothCount (k + 2) ∩ Planar.both) := fun k => by
    rw [preimage_univ, bdsrRootLabelled_univ, Fintype.card_fin,
      inter_eq_left.2 (fun z hz => hz.2 : Planar.bothCount (k + 2) ⊆ Planar.both)]
  rw [tsum_congr e, tsum_bothCount_inter _ Planar.measurableSet_both subset_rfl,
    bdsrLaw_prod_both hp hl hpsi hR.le]

/-- **The mass of the event of an extant sample on each side of the root is `(1 - p̂₀(R))²`.** -/
theorem fbdRootMass_extantBoth (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 < R) :
    fbdRootMass lam mu psi rho r R (extantBoth R)
      = ENNReal.ofReal ((1 - bdsrPHat0 lam mu psi rho r R) ^ 2) := by
  rw [fbdRootMass_eq_forward hp hl hpsi hR (measurableSet_extantBoth R)]
  have e : ∀ k : ℕ, bdsrRootLabelled (ι := Fin (k + 2)) hp R (FBDTree.mk k ⁻¹' extantBoth R)
      = ((bdsrLaw hp R).prod (bdsrLaw hp R))
          (Planar.bothCount (k + 2) ∩ Planar.noExtantᶜ ×ˢ Planar.noExtantᶜ) := fun k => by
    have h := bdsrRootLabelled_extantBothSet (ι := Fin (k + 2)) hp hl hpsi (by simp) hR
    rw [Fintype.card_fin] at h
    exact h
  have hsub : Planar.noExtantᶜ ×ˢ Planar.noExtantᶜ ⊆ Planar.both := fun z hz =>
    ⟨fun h0 => hz.1 fun i hi => absurd (lt_of_lt_of_eq hi h0) (Nat.not_lt_zero i),
      fun h0 => hz.2 fun i hi => absurd (lt_of_lt_of_eq hi h0) (Nat.not_lt_zero i)⟩
  rw [tsum_congr e, tsum_bothCount_inter _
    (Planar.measurableSet_noExtant.compl.prod Planar.measurableSet_noExtant.compl) hsub,
    bdsrLaw_prod_extant hp hR.le]

/-- **The law conditioned on the root age is a probability measure.** -/
theorem isProbabilityMeasure_fbdRootLaw (hl : 0 < lam) (hpsi : 0 < psi) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (fbdRootLaw lam mu psi rho r R) := by
  have hx : 0 < 1 - bdsP0 lam mu psi rho R :=
    sub_pos.2 (bdsP0_lt_one hl hpsi hp.rho_nonneg hR)
  refine ⟨?_⟩
  rw [fbdRootLaw, smul_apply, smul_eq_mul, fbdRootMass_univ hp hl hpsi hR]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (pow_pos hx 2)).ne' ENNReal.ofReal_ne_top

/-- **The law conditioned on the root age and an extant sample on each side of the root is a
probability measure**, when `ρ > 0`. -/
theorem isProbabilityMeasure_fbdRootExtantLaw (hl : 0 < lam) (hpsi : 0 < psi) (hrho : 0 < rho)
    {R : ℝ} (hR : 0 < R) : IsProbabilityMeasure (fbdRootExtantLaw lam mu psi rho r R) := by
  have hx : 0 < 1 - bdsrPHat0 lam mu psi rho r R :=
    sub_pos.2 (bdsrPHat0_lt_one hp.lam_nonneg hrho hR.le)
  refine ⟨?_⟩
  rw [fbdRootExtantLaw, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    fbdRootMass_extantBoth hp hl hpsi hR]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (pow_pos hx 2)).ne' ENNReal.ofReal_ne_top

end Law

/-! ### Kernels in the parameters -/

section Kernel

variable {Φ : Type*} [MeasurableSpace Φ] {lamF muF psiF rhoF remF RF : Φ → ℝ}

theorem measurable_tsum_saRootJoint (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF)
    {S : ∀ k : ℕ, Set (Φ × ((Fin (k + 2) → ℝ) × SATree (Fin (k + 2))))}
    (hS : ∀ k, MeasurableSet (S k)) :
    Measurable fun φ => ∑' k : ℕ, orientConst (Fin (k + 2)) *
      ENNReal.ofReal (bdsG (lamF φ) (muF φ) (psiF φ) (rhoF φ) (RF φ) ^ 2) *
      saRootJoint (ι := Fin (k + 2)) (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ)
        {p | (φ, p) ∈ S k} :=
  Measurable.tsum fun k =>
    (measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((measurable_bdsG_comp hl hm hp hr hR).pow_const 2))).mul
      (measurable_saRootJoint_apply hl hm hp hr hrem hR (hS k))

/-- **The law conditioned on the root age is measurable in the parameters**
`φ ↦ (λ, μ, ψ, ρ, r, R)`. -/
theorem measurable_fbdRootLaw (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF)
    {S : Set FBDTree} (hS : MeasurableSet S) :
    Measurable fun φ => fbdRootLaw (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ) S := by
  have e : (fun φ => fbdRootLaw (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ) S)
      = fun φ => (ENNReal.ofReal ((1 - bdsP0 (lamF φ) (muF φ) (psiF φ) (rhoF φ) (RF φ)) ^ 2))⁻¹ *
        ∑' k : ℕ, orientConst (Fin (k + 2)) *
          ENNReal.ofReal (bdsG (lamF φ) (muF φ) (psiF φ) (rhoF φ) (RF φ) ^ 2) *
          saRootJoint (ι := Fin (k + 2)) (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ)
            {p | (φ, p) ∈ (Prod.snd ⁻¹' (FBDTree.mk k ⁻¹' S) :
              Set (Φ × ((Fin (k + 2) → ℝ) × SATree (Fin (k + 2)))))} :=
    funext fun φ => by
      rw [fbdRootLaw, smul_apply, smul_eq_mul, fbdRootMass_apply _ _ _ _ _ _ hS]
      rfl
  rw [e]
  exact (ENNReal.measurable_ofReal.comp ((measurable_const.sub
    (measurable_bdsP0_comp hl hm hp hr hR)).pow_const 2)).inv.mul
    (measurable_tsum_saRootJoint hl hm hp hr hrem hR fun k =>
      measurable_snd (measurable_fbdTreeMk k hS))

/-- **The law conditioned on the root age and an extant sample on each side of the root is
measurable in the parameters** `φ ↦ (λ, μ, ψ, ρ, r, R)`. -/
theorem measurable_fbdRootExtantLaw (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF)
    {S : Set FBDTree} (hS : MeasurableSet S) :
    Measurable fun φ =>
      fbdRootExtantLaw (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ) S := by
  have e : (fun φ => fbdRootExtantLaw (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ) S)
      = fun φ => (ENNReal.ofReal
          ((1 - bdsrPHat0 (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ)) ^ 2))⁻¹ *
        ∑' k : ℕ, orientConst (Fin (k + 2)) *
          ENNReal.ofReal (bdsG (lamF φ) (muF φ) (psiF φ) (rhoF φ) (RF φ) ^ 2) *
          saRootJoint (ι := Fin (k + 2)) (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ)
            {p | (φ, p) ∈ ((Prod.snd ⁻¹' (FBDTree.mk k ⁻¹' S)) ∩ {q | q.2 ∈ extantBothSet (RF q.1)} :
              Set (Φ × ((Fin (k + 2) → ℝ) × SATree (Fin (k + 2)))))} :=
    funext fun φ => by
      rw [fbdRootExtantLaw, smul_apply, smul_eq_mul, Measure.restrict_apply hS,
        fbdRootMass_apply _ _ _ _ _ _ (hS.inter (measurableSet_extantBoth _))]
      rfl
  rw [e]
  exact (ENNReal.measurable_ofReal.comp ((measurable_const.sub
    (measurable_bdsrPHat0_comp hl hm hp hr hrem hR)).pow_const 2)).inv.mul
    (measurable_tsum_saRootJoint hl hm hp hr hrem hR fun k =>
      (measurable_snd (measurable_fbdTreeMk k hS)).inter (measurableSet_extantBothSet_comp hR))

/-- **The fossilized birth-death law conditioned on the root age, as a kernel in its parameters**
`φ ↦ (λ, μ, ψ, ρ, r, R)`. -/
noncomputable def fbdRootKernel (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF) :
    Kernel Φ FBDTree where
  toFun φ := fbdRootLaw (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ)
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hS =>
    measurable_fbdRootLaw hl hm hp hr hrem hR hS

theorem fbdRootKernel_apply (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF)
    (φ : Φ) : fbdRootKernel hl hm hp hr hrem hR φ
      = fbdRootLaw (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ) := rfl

/-- **The fossilized birth-death law conditioned on the root age and an extant sample on each side
of the root, as a kernel in its parameters** `φ ↦ (λ, μ, ψ, ρ, r, R)`. -/
noncomputable def fbdRootExtantKernel (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF) :
    Kernel Φ FBDTree where
  toFun φ := fbdRootExtantLaw (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ)
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hS =>
    measurable_fbdRootExtantLaw hl hm hp hr hrem hR hS

theorem fbdRootExtantKernel_apply (hl : Measurable lamF) (hm : Measurable muF)
    (hp : Measurable psiF) (hr : Measurable rhoF) (hrem : Measurable remF) (hR : Measurable RF)
    (φ : Φ) : fbdRootExtantKernel hl hm hp hr hrem hR φ
      = fbdRootExtantLaw (lamF φ) (muF φ) (psiF φ) (rhoF φ) (remF φ) (RF φ) := rfl

end Kernel

end PhyloLean
