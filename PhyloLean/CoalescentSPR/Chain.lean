import PhyloLean.CoalescentSPR.Invariance
import PhyloLean.Coalescent.Laminar

/-!
# The transition operator of the coalescent subtree prune and regraft

`stepOp Λ t₀ f` is the one-step conditional expectation of `f`: one of the `2n - 2` slots is chosen
uniformly, and if the slot's set of tips is a subtree it is reattached by the rule of the move.
By the heat-bath property, on bounded measurable functions the operator is self-adjoint in `L²` of
the coalescent with dated tips (`stepOp_symm`), preserves the mean (`integral_stepOp`) and is
positive semidefinite (`stepOp_psd`).
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PhyloLean.CoalescentSPR

open PhyloLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The indicator that `B` is a subtree of `G`. -/
noncomputable def ind (B : Finset ι) (G : Gen ι) : ℝ := if IsCluster Finset.univ G B then 1 else 0

/-- The mean of `f` after the coalescent SPR move of `B` from `G`. -/
noncomputable def kf (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (f : Gen ι → ℝ) (B : Finset ι) (G : Gen ι) : ℝ :=
  fibreMean Λ f B G (birth G B t₀)

/-- The transition operator: a slot is chosen uniformly among `2n - 2`; if its set of tips is a
subtree, that subtree is reattached. -/
noncomputable def stepOp (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (f : Gen ι → ℝ) (G : Gen ι) : ℝ :=
  f G + (1 / (2 * (Fintype.card ι : ℝ) - 2)) *
    ∑ B ∈ properSets ι, ind B G * (kf Λ t₀ f B G - f G)

theorem measurable_ind (B : Finset ι) : Measurable (ind (ι := ι) B) := by
  unfold ind
  exact Measurable.ite (measurableSet_isCluster _ B) measurable_const measurable_const

theorem ind_nonneg (B : Finset ι) (G : Gen ι) : 0 ≤ ind B G := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one (B : Finset ι) (G : Gen ι) : ind B G ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem ind_mul_self (B : Finset ι) (G : Gen ι) : ind B G * ind B G = ind B G := by
  unfold ind; split_ifs <;> norm_num

attribute [local irreducible] fibreMean in
theorem measurable_kf (Λ : ℝ ≃o ℝ) (t₀ : ℝ) {f : Gen ι → ℝ} (hf : Measurable f) (B : Finset ι) :
    Measurable (kf Λ t₀ f B) := by
  unfold kf
  have h0 : Measurable fun G : Gen ι => ((G, birth G B t₀) : Gen ι × ℝ) := by
    have h1 : Measurable fun G : Gen ι => ((G, t₀) : Gen ι × ℝ) :=
      measurable_id.prodMk measurable_const
    exact measurable_id.prodMk ((measurable_birth B).comp h1)
  exact (measurable_fibreMean Λ hf B).comp h0

theorem abs_kf_le (Λ : ℝ ≃o ℝ) (t₀ : ℝ) {f : Gen ι → ℝ} {C : ℝ} (hC : ∀ G, |f G| ≤ C) (B : Finset ι)
    (G : Gen ι) : |kf Λ t₀ f B G| ≤ C :=
  abs_fibreMean_le Λ hC B G _

theorem measurable_stepOp (Λ : ℝ ≃o ℝ) (t₀ : ℝ) {f : Gen ι → ℝ} (hf : Measurable f) :
    Measurable (stepOp Λ t₀ f) := by
  unfold stepOp
  exact hf.add ((Finset.measurable_sum _ fun B _ =>
    (measurable_ind B).mul ((measurable_kf Λ t₀ hf B).sub hf)).const_mul _)

/-- The number of subtrees among the slots, as a real number, is at most `2n - 2`. -/
theorem sum_ind_le (hn : 1 ≤ Fintype.card ι) (G : Gen ι) :
    ∑ B ∈ properSets ι, ind B G ≤ 2 * (Fintype.card ι : ℝ) - 2 := by
  classical
  have h1 : ∑ B ∈ properSets ι, ind B G
      = (((properSets ι).filter fun B => IsCluster Finset.univ G B).card : ℝ) := by
    unfold ind
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1]
  have h2 := card_clusters_le G
  have : ((2 * Fintype.card ι - 2 : ℕ) : ℝ) = 2 * (Fintype.card ι : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← this]
  exact_mod_cast h2

/-! ### The heat-bath property with ordinary integrals -/

section HB

variable (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ)

theorem hb_nonneg (hn : 1 ≤ Fintype.card ι) {B : Finset ι} (hB : B ∈ properSets ι)
    {H : Gen ι → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ G, |H G| ≤ C) (h0 : ∀ G, 0 ≤ H G) :
    ∫ G, ind B G * H G ∂prior Λ s t₀ = ∫ G, ind B G * kf Λ t₀ H B G ∂prior Λ s t₀ := by
  classical
  have key := prior_heatBath Λ s t₀ hn hB (F := fun G => ENNReal.ofReal (H G))
    (ENNReal.measurable_ofReal.comp hH)
  have hk0 : ∀ G, 0 ≤ kf Λ t₀ H B G := fun G => integral_nonneg fun E => h0 _
  have hl : ∀ G, (if IsCluster Finset.univ G B then ENNReal.ofReal (H G) else 0)
      = ENNReal.ofReal (ind B G * H G) := by
    intro G; unfold ind; split_ifs <;> simp
  have hr : ∀ G, (if IsCluster Finset.univ G B then
        ∫⁻ E, ENNReal.ofReal (H (reattach Λ Finset.univ B G (birth G B t₀) E)) ∂clocks (Finset ι)
      else 0) = ENNReal.ofReal (ind B G * kf Λ t₀ H B G) := by
    intro G
    unfold ind
    split_ifs
    · rw [one_mul]
      unfold kf fibreMean
      rw [ofReal_integral_eq_lintegral_ofReal]
      · exact Integrable.of_bound
          (hH.comp (measurable_reattach_clocks Λ _ B G _)).aestronglyMeasurable C
          (Filter.Eventually.of_forall fun E => by simpa [Real.norm_eq_abs] using hC _)
      · exact Filter.Eventually.of_forall fun E => h0 _
    · simp
  simp_rw [hl, hr] at key
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun G => mul_nonneg (ind_nonneg B G) (h0 G))
      ((measurable_ind B).mul hH).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun G => mul_nonneg (ind_nonneg B G) (hk0 G))
      ((measurable_ind B).mul (measurable_kf Λ t₀ hH B)).aestronglyMeasurable, key]

theorem integrable_bdd {μ : Measure (Gen ι)} [IsFiniteMeasure μ] {g : Gen ι → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ G, |g G| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun G => by simpa [Real.norm_eq_abs] using hC G)

theorem kf_add_const (Λ : ℝ ≃o ℝ) (t₀ : ℝ) {F : Gen ι → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ G, |F G| ≤ C) (c : ℝ) (B : Finset ι) (G : Gen ι) :
    kf Λ t₀ (fun G => F G + c) B G = kf Λ t₀ F B G + c := by
  unfold kf fibreMean
  rw [integral_add _ (integrable_const _)]
  · simp
  · exact Integrable.of_bound
      (hF.comp (measurable_reattach_clocks Λ _ B G _)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun E => by simpa [Real.norm_eq_abs] using hC _)

/-- The heat-bath property for bounded measurable functions. -/
theorem hb_integral (hn : 1 ≤ Fintype.card ι) {B : Finset ι} (hB : B ∈ properSets ι)
    {F : Gen ι → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ G, |F G| ≤ C) :
    ∫ G, ind B G * F G ∂prior Λ s t₀ = ∫ G, ind B G * kf Λ t₀ F B G ∂prior Λ s t₀ := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (startGen s))
  have key := hb_nonneg Λ s t₀ hn hB (H := fun G => F G + C) (hF.add measurable_const)
    (C := C + C) (fun G => (abs_add_le _ _).trans (add_le_add (hC G) (abs_of_nonneg hC0).le))
    (fun G => by have := neg_le_of_abs_le (hC G); linarith)
  simp_rw [kf_add_const Λ t₀ hF hC, mul_add] at key
  have hi : Integrable (fun G => ind B G * C) (prior Λ s t₀) :=
    integrable_bdd ((measurable_ind B).mul measurable_const) (C := C) fun G => by
      rw [abs_mul, abs_of_nonneg (ind_nonneg B G), abs_of_nonneg hC0]
      exact mul_le_of_le_one_left hC0 (ind_le_one B G)
  have hb : ∀ {g : Gen ι → ℝ}, Measurable g → (∀ G, |g G| ≤ C) →
      Integrable (fun G => ind B G * g G) (prior Λ s t₀) := fun hg hgC =>
    integrable_bdd ((measurable_ind B).mul hg) (C := C) fun G => by
      rw [abs_mul, abs_of_nonneg (ind_nonneg B G)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ind_le_one B G)).trans (hgC G)
  rw [integral_add (hb hF hC) hi,
    integral_add (hb (measurable_kf Λ t₀ hF B) (abs_kf_le Λ t₀ hC B)) hi] at key
  linarith

/-- The move's mean is constant along the fibre. -/
theorem kf_reattach {B : Finset ι} (hB : B ∈ properSets ι) (f : Gen ι → ℝ) (G : Gen ι)
    {E : Finset ι → ℝ} (hE : ∀ C, 0 < E C) :
    kf Λ t₀ f B (reattach Λ Finset.univ B G (birth G B t₀) E) = kf Λ t₀ f B G := by
  obtain ⟨-, -, h3, h4⟩ := reattach_facts Λ hB G (birth G B t₀)
    (fun i hi j hj => le_birth_of_mem G t₀ hi hj) E hE
  unfold kf fibreMean
  rw [h3 t₀]
  exact integral_congr_ae (Filter.Eventually.of_forall fun E' => by simp only [h4])

theorem kf_mul_kf {B : Finset ι} (hB : B ∈ properSets ι) (f g : Gen ι → ℝ) (G : Gen ι) :
    kf Λ t₀ (fun G' => g G' * kf Λ t₀ f B G') B G = kf Λ t₀ g B G * kf Λ t₀ f B G := by
  have h1 : kf Λ t₀ (fun G' => g G' * kf Λ t₀ f B G') B G
      = ∫ E, g (reattach Λ Finset.univ B G (birth G B t₀) E) * kf Λ t₀ f B G
          ∂clocks (Finset ι) := by
    change ∫ E, g (reattach Λ Finset.univ B G (birth G B t₀) E)
      * kf Λ t₀ f B (reattach Λ Finset.univ B G (birth G B t₀) E) ∂clocks (Finset ι) = _
    refine integral_congr_ae ?_
    filter_upwards [clocks_pos_ae (P := Finset ι)] with E hE
    rw [kf_reattach Λ t₀ hB f G hE]
  rw [h1, integral_mul_const]
  rfl

end HB

/-! ### Bounded measurable functions -/

/-- Bounded and measurable. -/
def BM (g : Gen ι → ℝ) : Prop := Measurable g ∧ ∃ C, ∀ G, |g G| ≤ C

namespace BM

variable {f g : Gen ι → ℝ}

theorem integrable (h : BM g) (μ : Measure (Gen ι)) [IsFiniteMeasure μ] : Integrable g μ := by
  obtain ⟨hm, C, hC⟩ := h
  exact integrable_bdd hm hC

theorem const (c : ℝ) : BM fun _ : Gen ι => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem add (hf : BM f) (hg : BM g) : BM fun G => f G + g G := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', D, hD⟩ := hg
  exact ⟨hm.add hm', C + D, fun G => (abs_add_le _ _).trans (add_le_add (hC G) (hD G))⟩

theorem sub (hf : BM f) (hg : BM g) : BM fun G => f G - g G := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', D, hD⟩ := hg
  exact ⟨hm.sub hm', C + D, fun G => (abs_sub _ _).trans (add_le_add (hC G) (hD G))⟩

theorem mul (hf : BM f) (hg : BM g) : BM fun G => f G * g G := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', D, hD⟩ := hg
  refine ⟨hm.mul hm', C * D, fun G => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC G) (hD G) (abs_nonneg _) ((abs_nonneg _).trans (hC G))

theorem const_mul (c : ℝ) (hf : BM f) : BM fun G => c * f G := (const c).mul hf

theorem ind (B : Finset ι) : BM (ind (ι := ι) B) :=
  ⟨measurable_ind B, 1, fun G => by rw [abs_of_nonneg (ind_nonneg B G)]; exact ind_le_one B G⟩

theorem kf (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (hf : BM f) (B : Finset ι) : BM (kf Λ t₀ f B) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact ⟨measurable_kf Λ t₀ hm B, C, abs_kf_le Λ t₀ hC B⟩

theorem sum {α : Type*} (S : Finset α) {F : α → Gen ι → ℝ} (h : ∀ a ∈ S, BM (F a)) :
    BM fun G => ∑ a ∈ S, F a G := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const (ι := ι) 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem stepOp (Λ : ℝ ≃o ℝ) (t₀ : ℝ) (hf : BM f) : BM (stepOp Λ t₀ f) := by
  unfold CoalescentSPR.stepOp
  exact hf.add ((sum _ fun B _ => (ind B).mul ((hf.kf Λ t₀ B).sub hf)).const_mul _)

end BM

/-! ### The operator in `L²` of the prior -/

section Op

variable (Λ : ℝ ≃o ℝ) (s : ι → ℝ) (t₀ : ℝ) {f g : Gen ι → ℝ}

theorem hb_BM (hn : 1 ≤ Fintype.card ι) {B : Finset ι} (hB : B ∈ properSets ι) (hf : BM f) :
    ∫ G, ind B G * f G ∂prior Λ s t₀ = ∫ G, ind B G * kf Λ t₀ f B G ∂prior Λ s t₀ := by
  obtain ⟨hm, C, hC⟩ := hf
  exact hb_integral Λ s t₀ hn hB hm hC

theorem hb_mul (hn : 1 ≤ Fintype.card ι) {B : Finset ι} (hB : B ∈ properSets ι) (hf : BM f)
    (hg : BM g) :
    ∫ G, ind B G * (g G * kf Λ t₀ f B G) ∂prior Λ s t₀
      = ∫ G, ind B G * (kf Λ t₀ g B G * kf Λ t₀ f B G) ∂prior Λ s t₀ := by
  have h := hb_BM Λ s t₀ hn hB (hg.mul (hf.kf Λ t₀ B))
  simp_rw [kf_mul_kf Λ t₀ hB] at h
  exact h

/-- The inner product `⟨g, P f⟩`, in a form symmetric in `f` and `g`. -/
theorem inner_stepOp (hn : 1 ≤ Fintype.card ι) (hf : BM f) (hg : BM g) :
    ∫ G, g G * stepOp Λ t₀ f G ∂prior Λ s t₀
      = ∫ G, g G * f G ∂prior Λ s t₀ + (1 / (2 * (Fintype.card ι : ℝ) - 2)) *
        ∑ B ∈ properSets ι, (∫ G, ind B G * (kf Λ t₀ g B G * kf Λ t₀ f B G) ∂prior Λ s t₀
          - ∫ G, ind B G * (g G * f G) ∂prior Λ s t₀) := by
  have hpt : ∀ G, g G * stepOp Λ t₀ f G = g G * f G + (1 / (2 * (Fintype.card ι : ℝ) - 2)) *
      ∑ B ∈ properSets ι, (ind B G * (g G * kf Λ t₀ f B G) - ind B G * (g G * f G)) := by
    intro G
    unfold stepOp
    rw [mul_add, mul_left_comm, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun B _ => by ring
  have hi1 : ∀ B, Integrable (fun G => ind B G * (g G * kf Λ t₀ f B G)) (prior Λ s t₀) :=
    fun B => ((BM.ind B).mul (hg.mul (hf.kf Λ t₀ B))).integrable _
  have hi2 : ∀ B, Integrable (fun G => ind B G * (g G * f G)) (prior Λ s t₀) :=
    fun B => ((BM.ind B).mul (hg.mul hf)).integrable _
  have hi12 : ∀ B ∈ properSets ι, Integrable (fun G => ind B G * (g G * kf Λ t₀ f B G)
      - ind B G * (g G * f G)) (prior Λ s t₀) := fun B _ => (hi1 B).sub (hi2 B)
  simp_rw [hpt]
  rw [integral_add ((hg.mul hf).integrable _)
      (((BM.sum _ fun B _ => ((BM.ind B).mul (hg.mul (hf.kf Λ t₀ B))).sub
        ((BM.ind B).mul (hg.mul hf))).const_mul _).integrable _),
    integral_const_mul, integral_finsetSum _ hi12]
  congr 2
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [integral_sub (hi1 B) (hi2 B), hb_mul Λ s t₀ hn hB hf hg]

/-- The operator is self-adjoint. -/
theorem stepOp_symm (hn : 1 ≤ Fintype.card ι) (hf : BM f) (hg : BM g) :
    ∫ G, g G * stepOp Λ t₀ f G ∂prior Λ s t₀ = ∫ G, f G * stepOp Λ t₀ g G ∂prior Λ s t₀ := by
  rw [inner_stepOp Λ s t₀ hn hf hg, inner_stepOp Λ s t₀ hn hg hf]
  have e1 : (fun G => g G * f G) = fun G => f G * g G := funext fun G => mul_comm _ _
  have e2 : ∀ B, (fun G => ind B G * (kf Λ t₀ g B G * kf Λ t₀ f B G))
      = fun G => ind B G * (kf Λ t₀ f B G * kf Λ t₀ g B G) :=
    fun B => funext fun G => by ring
  have e3 : ∀ B, (fun G => ind B G * (g G * f G)) = fun G => ind B G * (f G * g G) :=
    fun B => funext fun G => by ring
  simp_rw [e1, e2, e3]

/-- The operator preserves the mean. -/
theorem integral_stepOp (hn : 1 ≤ Fintype.card ι) (hf : BM f) :
    ∫ G, stepOp Λ t₀ f G ∂prior Λ s t₀ = ∫ G, f G ∂prior Λ s t₀ := by
  have hi1 : ∀ B, Integrable (fun G => ind B G * kf Λ t₀ f B G) (prior Λ s t₀) :=
    fun B => ((BM.ind B).mul (hf.kf Λ t₀ B)).integrable _
  have hi2 : ∀ B, Integrable (fun G => ind B G * f G) (prior Λ s t₀) :=
    fun B => ((BM.ind B).mul hf).integrable _
  have hpt : ∀ G, stepOp Λ t₀ f G = f G + (1 / (2 * (Fintype.card ι : ℝ) - 2)) *
      ∑ B ∈ properSets ι, (ind B G * kf Λ t₀ f B G - ind B G * f G) := by
    intro G
    unfold stepOp
    congr 2
    exact Finset.sum_congr rfl fun B _ => by ring
  have hi12 : ∀ B ∈ properSets ι, Integrable (fun G => ind B G * kf Λ t₀ f B G
      - ind B G * f G) (prior Λ s t₀) := fun B _ => (hi1 B).sub (hi2 B)
  simp_rw [hpt]
  rw [integral_add (hf.integrable _)
      (((BM.sum _ fun B _ => ((BM.ind B).mul (hf.kf Λ t₀ B)).sub
        ((BM.ind B).mul hf)).const_mul _).integrable _),
    integral_const_mul, integral_finsetSum _ hi12]
  have : ∑ B ∈ properSets ι, ∫ G, (ind B G * kf Λ t₀ f B G - ind B G * f G) ∂prior Λ s t₀ = 0 :=
    Finset.sum_eq_zero fun B hB => by
      rw [integral_sub (hi1 B) (hi2 B), hb_BM Λ s t₀ hn hB hf, sub_self]
  rw [this, mul_zero, add_zero]

/-- The operator is positive semidefinite. -/
theorem stepOp_psd (hn : 2 ≤ Fintype.card ι) (hf : BM f) :
    0 ≤ ∫ G, f G * stepOp Λ t₀ f G ∂prior Λ s t₀ := by
  rw [inner_stepOp Λ s t₀ (by omega) hf hf]
  have hc : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) - 2 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  have hi2 : ∀ B, Integrable (fun G => ind B G * (f G * f G)) (prior Λ s t₀) :=
    fun B => ((BM.ind B).mul (hf.mul hf)).integrable _
  have h1 : ∀ B, 0 ≤ ∫ G, ind B G * (kf Λ t₀ f B G * kf Λ t₀ f B G) ∂prior Λ s t₀ :=
    fun B => integral_nonneg fun G => mul_nonneg (ind_nonneg B G) (mul_self_nonneg _)
  have h2 : ∑ B ∈ properSets ι, ∫ G, ind B G * (f G * f G) ∂prior Λ s t₀
      ≤ (2 * (Fintype.card ι : ℝ) - 2) * ∫ G, f G * f G ∂prior Λ s t₀ := by
    rw [← integral_finsetSum _ fun B _ => hi2 B, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun B _ => hi2 B)
      (((hf.mul hf).const_mul _).integrable _) fun G => ?_
    change ∑ B ∈ properSets ι, ind B G * (f G * f G) ≤ _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_ind_le (by omega) G) (mul_self_nonneg _)
  have h3 : ∑ B ∈ properSets ι, (∫ G, ind B G * (kf Λ t₀ f B G * kf Λ t₀ f B G) ∂prior Λ s t₀
      - ∫ G, ind B G * (f G * f G) ∂prior Λ s t₀)
      ≥ -((2 * (Fintype.card ι : ℝ) - 2) * ∫ G, f G * f G ∂prior Λ s t₀) := by
    rw [Finset.sum_sub_distrib]
    have := Finset.sum_nonneg fun B (_ : B ∈ properSets ι) => h1 B
    linarith
  have h4 : (1 / (2 * (Fintype.card ι : ℝ) - 2)) *
      -((2 * (Fintype.card ι : ℝ) - 2) * ∫ G, f G * f G ∂prior Λ s t₀)
      = -∫ G, f G * f G ∂prior Λ s t₀ := by
    rw [mul_neg, ← mul_assoc, one_div, inv_mul_cancel₀ hc.ne', one_mul]
  have h5 := mul_le_mul_of_nonneg_left h3 (one_div_pos.2 hc).le
  rw [h4] at h5
  linarith

end Op

end PhyloLean.CoalescentSPR
