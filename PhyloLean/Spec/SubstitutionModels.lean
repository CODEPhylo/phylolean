import PhyloLean.Cites
import PhyloLean.Spec.Bindings
import PhyloLean.Spec.Discrete
import PhyloLean.Spec.Attr
import PhyloLean.Substitution.GTR
import PhyloLean.Substitution.SiteRates

/-!
# PhyloSpec's substitution models: `jc69`, `k80`, `f81`, `hky`, `gtr` and `mk`

PhyloSpec's functions of `phylospec.functions.substitution` build the `qMatrix` of `PhyloCTMC`.
Each binding here is `PhyloCTMC(tree, qMatrix = model(args))`: `phyloCTMC` with the Q-matrix that
the model builds from its arguments (`PSDistribution.comap`).

**The nucleotide models** are reversible on the states `0, 1, 2, 3` = `A, C, G, T`: the rate from
`i` to `j ≠ i` is `s_{ij} π_j`, with the symmetric exchangeabilities `s` and the frequencies `π`,
**scaled to one expected substitution per unit time**: divided by the mean rate
`β = ∑_i ∑_{j ≠ i} π_i s_{ij} π_j` (`revQ`). PhyloSpec's core does not state the scaling; BEAST X and
BEAST 3 both use it, and PhyloSpec's BEAST X tests check it. The transitions are `A ↔ G` and
`C ↔ T`.

| PhyloSpec | Binding | `s_{ij}` | `π` |
|---|---|---|---|
| `jc69()` | `phyloCTMCJC69` | `1` | `1/4` |
| `k80(kappa)` | `phyloCTMCK80` | `κ` for a transition, else `1` (`hkyExch`) | `1/4` |
| `f81(baseFrequencies)` | `phyloCTMCF81` | `1` | `baseFrequencies` |
| `hky(kappa, baseFrequencies)` | `phyloCTMCHKY` | `hkyExch κ` | `baseFrequencies` |
| `gtr(rateAC, …, rateGT, baseFrequencies)` | `phyloCTMCGTR` | the six rates (`gtrExch`) | `baseFrequencies` |
| `gtr(relativeRates, baseFrequencies)` | `phyloCTMCGTRRel` | the six relative rates (`relExch`) | `baseFrequencies` |

At a vertex of the simplex, `π = e_a`, the mean rate is `0`, and so is the scaled matrix (`0⁻¹ = 0`
in Lean). That is the right law: with `π = e_a` the root is in `a`, no rate leads out of `a`, and
every tip is in `a`, with or without the scaling. Engines divide by zero there.

**`mk(rate)`**, the Lewis Mk model on any `K ≥ 2` states (`mkQ`): every rate off the diagonal is
`rate / (K - 1)`, so the expected rate of change is `rate`, and the frequencies are uniform. For
`K = 2` the two rates are `rate`, as in PhyloSpec's BEAST X tests.

| Theorem | Statement |
|---|---|
| `isRateMatrix_revQ`, `revQ_stationary` | the scaled GTR is a rate matrix with the stationary frequencies `π` |
| `meanRate_revQ` | its mean rate is `1` off the vertices of the simplex |
| `revQ_smul` | it forgets the scale of the exchangeabilities: `c • R` and `R` give the same matrix, `c ≠ 0` |
| `gtrRelQM_relRates`, `phyloCTMCGTRRel_relRates` | **the two `gtr` overloads agree**: `relativeRates = x / ∑ x` gives the matrix and the law of the positive rates `x` |
| `jc69Q_apply`, `k80Q_apply`, `f81Q_apply` | the closed forms: `1/3`; `κ/(κ+2)` and `1/(κ+2)`; `π_j / (1 - ∑ π_k²)` |
| `isRateMatrix_mkQ`, `mkQ_stationary`, `meanRate_mkQ` | Mk is a rate matrix, uniform frequencies are stationary, its mean rate is `rate` |
-/

open MeasureTheory Finset Matrix
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

open PhyloLean

/-! ### The scaled reversible model -/

section Reversible

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **The reversible rate matrix** with the exchangeabilities `R` and the frequencies `π`, scaled to
mean rate `1`: `Q i j = R i j π j / β` off the diagonal. -/
noncomputable def revQ (R : S → S → ℝ) (π : S → ℝ) : Matrix S S ℝ := normalize π (gtr R π)

/-- The mean rate of the unscaled matrix, `β = ∑_i ∑_{j ≠ i} π_i R_{ij} π_j`. -/
def revBeta (R : S → S → ℝ) (π : S → ℝ) : ℝ := ∑ i, ∑ j ∈ univ.erase i, π i * R i j * π j

theorem meanRate_gtr_eq_revBeta (R : S → S → ℝ) (π : S → ℝ) :
    meanRate π (gtr R π) = revBeta R π :=
  meanRate_gtr R π

theorem revBeta_nonneg {R : S → S → ℝ} (hR : ∀ i j, 0 ≤ R i j) {π : S → ℝ} (hπ : ∀ j, 0 ≤ π j) :
    0 ≤ revBeta R π :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hπ i) (hR i j)) (hπ j)

theorem revQ_apply (R : S → S → ℝ) (π : S → ℝ) (i j : S) :
    revQ R π i j = if i = j then -(∑ k ∈ univ.erase i, R i k * π k) / revBeta R π
      else R i j * π j / revBeta R π := by
  rw [revQ, normalize, meanRate_gtr_eq_revBeta, Matrix.smul_apply, gtr, ofRates_apply,
    smul_eq_mul]
  split_ifs <;> rw [div_eq_inv_mul]

theorem isRateMatrix_revQ {R : S → S → ℝ} (hR : ∀ i j, 0 ≤ R i j) {π : S → ℝ}
    (hπ : ∀ j, 0 ≤ π j) : IsRateMatrix (revQ R π) := by
  refine (isRateMatrix_gtr (fun i j _ => hR i j) hπ).smul ?_
  rw [meanRate_gtr_eq_revBeta]
  exact inv_nonneg.2 (revBeta_nonneg hR hπ)

theorem revQ_stationary {R : S → S → ℝ} (hR : ∀ i j, R i j = R j i) (π : S → ℝ) :
    π ᵥ* revQ R π = 0 := by
  rw [revQ, normalize, Matrix.vecMul_smul, gtr_stationary hR π, smul_zero]

/-- **The scaled matrix has mean rate `1`** when the unscaled one has a positive mean rate. -/
theorem meanRate_revQ (R : S → S → ℝ) (π : S → ℝ) (h : revBeta R π ≠ 0) :
    meanRate π (revQ R π) = 1 :=
  meanRate_normalize π (by rwa [meanRate_gtr_eq_revBeta])

/-- **The scaled matrix forgets the scale of the exchangeabilities**: `c • R` and `R` give the same
matrix for any `c ≠ 0`. -/
theorem revQ_smul {c : ℝ} (hc : c ≠ 0) (R : S → S → ℝ) (π : S → ℝ) :
    revQ (c • R) π = revQ R π := by
  rw [revQ, revQ, gtr_smul, normalize_smul π hc]

/-- The reversible model as PhyloSpec's `QMatrix`: the scaled matrix with its frequencies. -/
noncomputable def revQMatrix (R : S → S → ℝ) (hRs : ∀ i j, R i j = R j i) (hRn : ∀ i j, 0 ≤ R i j)
    (π : S → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1) : QMatrix S :=
  ⟨(fun i j => revQ R π i j, π), isRateMatrix_revQ hRn hπ, hπ, hsum, revQ_stationary hRs π⟩

theorem measurable_revQ_entry {Φ : Type*} [MeasurableSpace Φ] {R : Φ → S → S → ℝ}
    (hR : ∀ i j, Measurable fun φ => R φ i j) {π : Φ → S → ℝ} (hπ : ∀ j, Measurable fun φ => π φ j)
    (i j : S) : Measurable fun φ => revQ (R φ) (π φ) i j := by
  have hβ : Measurable fun φ => revBeta (R φ) (π φ) :=
    Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      ((hπ a).mul (hR a b)).mul (hπ b)
  simp only [revQ_apply]
  split_ifs
  · exact (Finset.measurable_sum _ fun k _ => (hR i k).mul (hπ k)).neg.div hβ
  · exact ((hR i j).mul (hπ j)).div hβ

theorem measurable_revQMatrix {Φ : Type*} [MeasurableSpace Φ] {R : Φ → S → S → ℝ}
    (hR : ∀ i j, Measurable fun φ => R φ i j) {π : Φ → S → ℝ} (hπ : ∀ j, Measurable fun φ => π φ j)
    (hRs : ∀ φ i j, R φ i j = R φ j i) (hRn : ∀ φ i j, 0 ≤ R φ i j) (hπn : ∀ φ a, 0 ≤ π φ a)
    (hsum : ∀ φ, ∑ a, π φ a = 1) :
    Measurable fun φ => revQMatrix (R φ) (hRs φ) (hRn φ) (π φ) (hπn φ) (hsum φ) := by
  refine Measurable.subtype_mk (Measurable.prodMk ?_ ?_)
  · exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_revQ_entry hR hπ i j
  · exact measurable_pi_iff.2 hπ

end Reversible

/-! ### The nucleotide exchangeabilities, on `A, C, G, T` = `0, 1, 2, 3` -/

/-- The uniform frequencies on the four nucleotides. -/
noncomputable def nucUniform : Fin 4 → ℝ := fun _ => 1 / 4

theorem nucUniform_nonneg (a : Fin 4) : 0 ≤ nucUniform a := by norm_num [nucUniform]

theorem sum_nucUniform : ∑ a, nucUniform a = 1 := by
  norm_num [nucUniform]

/-- Equal exchangeabilities (JC69, F81). -/
def onesExch : Fin 4 → Fin 4 → ℝ := fun _ _ => 1

/-- **The HKY and K80 exchangeabilities**: `κ` for a transition (`A ↔ G`, `C ↔ T`), else `1`. -/
def hkyExch (κ : ℝ) (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then κ else 1

theorem hkyExch_symm (κ : ℝ) (i j : Fin 4) : hkyExch κ i j = hkyExch κ j i := by
  fin_cases i <;> fin_cases j <;> simp [hkyExch]

theorem hkyExch_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (i j : Fin 4) : 0 ≤ hkyExch κ i j := by
  unfold hkyExch; split_ifs <;> norm_num [hκ]

/-- **The GTR exchangeabilities** from PhyloSpec's six rates, in the order `AC, AG, AT, CG, CT, GT`. -/
def gtrExch (ac ag at' cg ct gt : ℝ) (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ac
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then ag
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then at'
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then cg
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then ct
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then gt
  else 0

theorem gtrExch_symm (ac ag at' cg ct gt : ℝ) (i j : Fin 4) :
    gtrExch ac ag at' cg ct gt i j = gtrExch ac ag at' cg ct gt j i := by
  fin_cases i <;> fin_cases j <;> simp [gtrExch]

theorem gtrExch_nonneg {ac ag at' cg ct gt : ℝ} (h1 : 0 ≤ ac) (h2 : 0 ≤ ag) (h3 : 0 ≤ at')
    (h4 : 0 ≤ cg) (h5 : 0 ≤ ct) (h6 : 0 ≤ gt) (i j : Fin 4) :
    0 ≤ gtrExch ac ag at' cg ct gt i j := by
  unfold gtrExch; split_ifs <;> first | assumption | exact le_rfl

/-! ### The bindings -/

section Bindings

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The JC69 Q-matrix: `revQ` with equal exchangeabilities and frequencies. -/
noncomputable def jc69QM : QMatrix (Fin 4) :=
  revQMatrix onesExch (fun _ _ => rfl) (fun _ _ => zero_le_one) nucUniform nucUniform_nonneg
    sum_nucUniform

/-- The K80 Q-matrix. -/
noncomputable def k80QM (κ : PositiveReal) : QMatrix (Fin 4) :=
  revQMatrix (hkyExch κ) (hkyExch_symm κ) (hkyExch_nonneg κ.2.le) nucUniform nucUniform_nonneg
    sum_nucUniform

/-- The F81 Q-matrix. -/
noncomputable def f81QM (π : Simplex 4) : QMatrix (Fin 4) :=
  revQMatrix onesExch (fun _ _ => rfl) (fun _ _ => zero_le_one) π.1 π.2.1 π.2.2

/-- The HKY Q-matrix. -/
noncomputable def hkyQM (κ : PositiveReal) (π : Simplex 4) : QMatrix (Fin 4) :=
  revQMatrix (hkyExch κ) (hkyExch_symm κ) (hkyExch_nonneg κ.2.le) π.1 π.2.1 π.2.2

/-- The parameters of `gtr`: the six rates and the frequencies. -/
abbrev GTRArgs : Type :=
  PositiveReal × PositiveReal × PositiveReal × PositiveReal × PositiveReal × PositiveReal × Simplex 4

/-- The GTR exchangeabilities of the arguments. -/
def GTRArgs.exch (r : GTRArgs) : Fin 4 → Fin 4 → ℝ :=
  gtrExch r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1

/-- The GTR Q-matrix. -/
noncomputable def gtrQM (r : GTRArgs) : QMatrix (Fin 4) :=
  revQMatrix r.exch (gtrExch_symm _ _ _ _ _ _)
    (gtrExch_nonneg r.1.2.le r.2.1.2.le r.2.2.1.2.le r.2.2.2.1.2.le r.2.2.2.2.1.2.le
      r.2.2.2.2.2.1.2.le)
    r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2

/-- The exchangeabilities of the binding are those of `hky`: `κ` on a transition pair, else `1`. -/
theorem hkyExch_eq (κ : ℝ) :
    hkyExch κ = fun i j => if IsTransitionPair i j then κ else 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [hkyExch, IsTransitionPair]

/-- **The HKY matrix of the binding is `hky`, scaled to mean rate `1`**: the two definitions of
the model agree. -/
theorem hkyQM_eq_hky (κ : PositiveReal) (π : Simplex 4) (i j : Fin 4) :
    (hkyQM κ π).1.1 i j = normalize π.1 (hky κ π.1) i j := by
  show revQ (hkyExch κ) π.1 i j = _
  rw [revQ, hkyExch_eq, hky_eq_gtr]

/-- **The K80 matrix of the binding is `k80`, scaled to mean rate `1`.** -/
theorem k80QM_eq_k80 (κ : PositiveReal) (i j : Fin 4) :
    (k80QM κ).1.1 i j = normalize nucUniform (k80 κ) i j := by
  show revQ (hkyExch κ) nucUniform i j = _
  rw [revQ, hkyExch_eq, k80, hky_eq_gtr]
  rfl

theorem measurable_hkyExch_entry {Φ : Type*} [MeasurableSpace Φ] {κ : Φ → ℝ} (hκ : Measurable κ)
    (i j : Fin 4) : Measurable fun φ => hkyExch (κ φ) i j := by
  unfold hkyExch; split_ifs
  · exact hκ
  · exact measurable_const

theorem measurable_simplex_entry {K : ℕ} (j : Fin K) : Measurable fun π : Simplex K => π.1 j :=
  (measurable_pi_apply j).comp measurable_subtype_coe

/-- **`PhyloCTMC(tree, qMatrix = jc69())`**. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC" "tree,qMatrix=phylospec.functions.substitution.jc69()"
  "numSites",
  cites felsenstein1973a felsenstein1981 jukes1969]
noncomputable def phyloCTMCJC69 (m : ℕ) : PSDistribution (FullTree ι) (Fin m → ι → Fin 4) :=
  (phyloCTMC m).comap (fun t => (t, jc69QM)) (measurable_id.prodMk measurable_const)

/-- **`PhyloCTMC(tree, qMatrix = k80(kappa))`**. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,qMatrix=phylospec.functions.substitution.k80(kappa)" "numSites",
  cites felsenstein1973a felsenstein1981 kimura1980]
noncomputable def phyloCTMCK80 (m : ℕ) :
    PSDistribution (FullTree ι × PositiveReal) (Fin m → ι → Fin 4) :=
  (phyloCTMC m).comap (fun a => (a.1, k80QM a.2)) (measurable_fst.prodMk (by
    have h := measurable_revQMatrix (Φ := PositiveReal) (R := fun κ => hkyExch κ)
      (π := fun _ => nucUniform)
      (fun i j => measurable_hkyExch_entry measurable_subtype_coe i j) (fun _ => measurable_const)
      (fun κ => hkyExch_symm κ) (fun κ => hkyExch_nonneg κ.2.le) (fun _ => nucUniform_nonneg)
      (fun _ => sum_nucUniform)
    exact h.comp measurable_snd))

/-- **`PhyloCTMC(tree, qMatrix = f81(baseFrequencies))`**. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,qMatrix=phylospec.functions.substitution.f81(baseFrequencies)" "numSites",
  cites felsenstein1973a felsenstein1981]
noncomputable def phyloCTMCF81 (m : ℕ) :
    PSDistribution (FullTree ι × Simplex 4) (Fin m → ι → Fin 4) :=
  (phyloCTMC m).comap (fun a => (a.1, f81QM a.2)) (measurable_fst.prodMk (by
    have h := measurable_revQMatrix (Φ := Simplex 4) (R := fun _ => onesExch) (π := fun π => π.1)
      (fun _ _ => measurable_const) measurable_simplex_entry (fun _ _ _ => rfl)
      (fun _ _ _ => zero_le_one) (fun π => π.2.1) (fun π => π.2.2)
    exact h.comp measurable_snd))

/-- **`PhyloCTMC(tree, qMatrix = hky(kappa, baseFrequencies))`**. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,qMatrix=phylospec.functions.substitution.hky(kappa,baseFrequencies)" "numSites",
  cites felsenstein1973a felsenstein1981 hasegawa1985]
noncomputable def phyloCTMCHKY (m : ℕ) :
    PSDistribution (FullTree ι × PositiveReal × Simplex 4) (Fin m → ι → Fin 4) :=
  (phyloCTMC m).comap (fun a => (a.1, hkyQM a.2.1 a.2.2)) (measurable_fst.prodMk (by
    have h := measurable_revQMatrix (Φ := PositiveReal × Simplex 4)
      (R := fun a => hkyExch a.1) (π := fun a => a.2.1)
      (fun i j => measurable_hkyExch_entry (measurable_subtype_coe.comp measurable_fst) i j)
      (fun j => (measurable_simplex_entry j).comp measurable_snd)
      (fun a => hkyExch_symm a.1) (fun a => hkyExch_nonneg a.1.2.le) (fun a => a.2.2.1)
      (fun a => a.2.2.2)
    exact h.comp measurable_snd))

theorem measurable_gtrExch_entry (i j : Fin 4) :
    Measurable fun r : GTRArgs => r.exch i j := by
  have c : ∀ f : GTRArgs → PositiveReal, Measurable f → Measurable fun r => (f r : ℝ) :=
    fun f hf => measurable_subtype_coe.comp hf
  have h1 := c _ (measurable_fst (α := PositiveReal))
  have h2 := c _ (measurable_fst.comp (measurable_snd (α := PositiveReal)))
  have h3 := c _ (measurable_fst.comp (measurable_snd.comp (measurable_snd (α := PositiveReal))))
  have h4 := c _ (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd (α := PositiveReal)))))
  have h5 := c _ (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd (α := PositiveReal))))))
  have h6 := c _ (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd (α := PositiveReal)))))))
  unfold GTRArgs.exch gtrExch
  split_ifs
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact measurable_const

theorem measurable_gtrFreq_entry (j : Fin 4) :
    Measurable fun r : GTRArgs => r.2.2.2.2.2.2.1 j :=
  (measurable_simplex_entry j).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd (α := PositiveReal)))))))

/-- **`PhyloCTMC(tree, qMatrix = gtr(rateAC, rateAG, rateAT, rateCG, rateCT, rateGT,
baseFrequencies))`**. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,qMatrix=phylospec.functions.substitution.gtr(rateAC,rateAG,rateAT,rateCG,rateCT,rateGT,baseFrequencies)"
  "numSites",
  cites felsenstein1973a felsenstein1981 lanave1984 tavare1986]
noncomputable def phyloCTMCGTR (m : ℕ) :
    PSDistribution (FullTree ι × GTRArgs) (Fin m → ι → Fin 4) :=
  (phyloCTMC m).comap (fun a => (a.1, gtrQM a.2)) (measurable_fst.prodMk (by
    have h := measurable_revQMatrix (Φ := GTRArgs) (R := fun r => r.exch)
      (π := fun r => r.2.2.2.2.2.2.1) measurable_gtrExch_entry measurable_gtrFreq_entry
      (fun _ => gtrExch_symm _ _ _ _ _ _)
      (fun r => gtrExch_nonneg r.1.2.le r.2.1.2.le r.2.2.1.2.le r.2.2.2.1.2.le r.2.2.2.2.1.2.le
        r.2.2.2.2.2.1.2.le)
      (fun r => r.2.2.2.2.2.2.2.1) (fun r => r.2.2.2.2.2.2.2.2)
    exact h.comp measurable_snd))

theorem sum_erase_four (f : Fin 4 → ℝ) (i : Fin 4) :
    ∑ k ∈ univ.erase i, f k = ∑ k, f k - f i :=
  Finset.sum_erase_eq_sub (mem_univ i)

/-! #### Laws and displays -/

/-- **`PhyloCTMC(tree, jc69())` is `PhyloCTMC(tree, Q)` with the JC69 matrix.** -/
@[phylospec_law phyloCTMCJC69
  r"`PhyloCTMC(tree, qMatrix)` with the Jukes-Cantor matrix on the nucleotides $A, C, G, T$
    (states $0, 1, 2, 3$): every change at the rate $1/3$, so one expected substitution per unit
    time, and uniform root frequencies. Random: the alignment of $m$ sites (`numSites`); given: the
    tree, with all the taxa as tips. The alignment is that of `PhyloCTMC(tree, qMatrix)`
    (`phyloCTMC_law_singleton`): Felsenstein's likelihood, the sites independent."
  r"Counting measure on the alignments $\{A, C, G, T\}^{m \times n}$."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`)."]
theorem phyloCTMCJC69_law (m : ℕ) (t : FullTree ι) :
    (phyloCTMCJC69 m).law t = (phyloCTMC m).law (t, jc69QM) := rfl

/-- **The JC69 rate matrix**: `1/3` off the diagonal, `-1` on it. -/
@[phylospec_display phyloCTMCJC69]
theorem phyloCTMCJC69_q (i j : Fin 4) :
    revQ onesExch nucUniform i j = if i = j then -1 else 1 / 3 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [revQ_apply, revBeta, sum_erase_four, Fin.sum_univ_four, onesExch, nucUniform]

/-- **`PhyloCTMC(tree, k80(kappa))` is `PhyloCTMC(tree, Q)` with the K80 matrix.** -/
@[phylospec_law phyloCTMCK80
  r"`PhyloCTMC(tree, qMatrix)` with Kimura's two-parameter matrix on $A, C, G, T$ (states
    $0, 1, 2, 3$): a transition ($A \leftrightarrow G$, $C \leftrightarrow T$) at the rate
    $\kappa / (\kappa + 2)$, a transversion at $1 / (\kappa + 2)$, so one expected substitution per
    unit time, and uniform root frequencies. Random: the alignment of $m$ sites; given: the tree
    and $\kappa$ (`kappa`), positive. The alignment is that of `PhyloCTMC(tree, qMatrix)`."
  r"Counting measure on the alignments $\{A, C, G, T\}^{m \times n}$."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`)."]
theorem phyloCTMCK80_law (m : ℕ) (a : FullTree ι × PositiveReal) :
    (phyloCTMCK80 m).law a = (phyloCTMC m).law (a.1, k80QM a.2) := rfl

/-- **The K80 rate matrix**: `s_{ij} / (κ + 2)` off the diagonal, `-1` on it. -/
@[phylospec_display phyloCTMCK80]
theorem phyloCTMCK80_q {κ : ℝ} (hκ : 0 < κ) (i j : Fin 4) :
    revQ (hkyExch κ) nucUniform i j = if i = j then -1 else hkyExch κ i j / (κ + 2) := by
  have h : κ + 2 ≠ 0 := by linarith
  have h' : 8 + κ * 4 ≠ 0 := by linarith
  fin_cases i <;> fin_cases j <;>
    simp [revQ_apply, revBeta, sum_erase_four, Fin.sum_univ_four, hkyExch, nucUniform]
  all_goals field_simp
  all_goals (rw [div_eq_iff (ne_of_gt (by linarith))]; ring)

/-- The K80 exchangeabilities: `κ` for a transition. -/
@[phylospec_display phyloCTMCK80]
theorem phyloCTMCK80_exch (κ : ℝ) (i j : Fin 4) :
    hkyExch κ i j
      = if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then κ else 1 :=
  rfl

/-- **`PhyloCTMC(tree, f81(baseFrequencies))` is `PhyloCTMC(tree, Q)` with the F81 matrix.** -/
@[phylospec_law phyloCTMCF81
  r"`PhyloCTMC(tree, qMatrix)` with Felsenstein's 1981 matrix on $A, C, G, T$ (states
    $0, 1, 2, 3$): a change to $j$ at the rate $\pi_j / (1 - \sum_k \pi_k^2)$, so one expected
    substitution per unit time, and the root frequencies $\pi$ (`baseFrequencies`, a point of the
    simplex). Random: the alignment of $m$ sites; given: the tree and $\pi$. At a vertex of the
    simplex, $\pi = e_a$, the mean rate $1 - \sum_k \pi_k^2$ is $0$ and the matrix is $0$: every tip
    is in $a$, as without the scaling. The alignment is that of `PhyloCTMC(tree, qMatrix)`."
  r"Counting measure on the alignments $\{A, C, G, T\}^{m \times n}$."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`)."]
theorem phyloCTMCF81_law (m : ℕ) (a : FullTree ι × Simplex 4) :
    (phyloCTMCF81 m).law a = (phyloCTMC m).law (a.1, f81QM a.2) := rfl

/-- **The F81 rate matrix**: `π_j / (1 - ∑ π_k²)` off the diagonal. -/
@[phylospec_display phyloCTMCF81]
theorem phyloCTMCF81_q (π : Fin 4 → ℝ) (hsum : ∑ k, π k = 1) (i j : Fin 4) :
    revQ onesExch π i j = if i = j then -(1 - π i) / (1 - ∑ k, π k ^ 2)
      else π j / (1 - ∑ k, π k ^ 2) := by
  have hβ : revBeta onesExch π = 1 - ∑ k, π k ^ 2 := by
    simp only [revBeta, onesExch, mul_one, sum_erase_four]
    simp only [← Finset.mul_sum, hsum, mul_sub, mul_one, Finset.sum_sub_distrib, sq]
  rw [revQ_apply, hβ]
  simp only [onesExch, one_mul, sum_erase_four, hsum]

/-- **`PhyloCTMC(tree, hky(kappa, baseFrequencies))` is `PhyloCTMC(tree, Q)` with the HKY
matrix.** -/
@[phylospec_law phyloCTMCHKY
  r"`PhyloCTMC(tree, qMatrix)` with the HKY matrix on $A, C, G, T$ (states $0, 1, 2, 3$): a change
    from $i$ to $j$ at the rate $s_{ij} \pi_j / \beta$, $s_{ij} = \kappa$ for a transition
    ($A \leftrightarrow G$, $C \leftrightarrow T$) and $1$ for a transversion, divided by the mean
    rate $\beta = \sum_i \sum_{j \ne i} \pi_i s_{ij} \pi_j$ so that there is one expected
    substitution per unit time (`meanRate_revQ`), and the root frequencies $\pi$
    (`baseFrequencies`). Random: the alignment of $m$ sites; given: the tree, $\kappa$ (`kappa`),
    positive, and $\pi$. At a vertex of the simplex $\beta = 0$ and the matrix is $0$: every tip is
    in the one state, as without the scaling. The alignment is that of
    `PhyloCTMC(tree, qMatrix)`."
  r"Counting measure on the alignments $\{A, C, G, T\}^{m \times n}$."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`); the matrix is one
    (`isRateMatrix_revQ`), with $\pi$ stationary (`revQ_stationary`: detailed balance)."]
theorem phyloCTMCHKY_law (m : ℕ) (a : FullTree ι × PositiveReal × Simplex 4) :
    (phyloCTMCHKY m).law a = (phyloCTMC m).law (a.1, hkyQM a.2.1 a.2.2) := rfl

/-- **The HKY rate matrix**: `s_{ij} π_j / β` off the diagonal. -/
@[phylospec_display phyloCTMCHKY]
theorem phyloCTMCHKY_q (κ : ℝ) (π : Fin 4 → ℝ) (i j : Fin 4) :
    revQ (hkyExch κ) π i j
      = if i = j then -(∑ k ∈ univ.erase i, hkyExch κ i k * π k) / revBeta (hkyExch κ) π
        else hkyExch κ i j * π j / revBeta (hkyExch κ) π :=
  revQ_apply _ _ _ _

/-- The HKY mean rate. -/
@[phylospec_display phyloCTMCHKY]
theorem phyloCTMCHKY_beta (κ : ℝ) (π : Fin 4 → ℝ) :
    revBeta (hkyExch κ) π = ∑ i, ∑ j ∈ univ.erase i, π i * hkyExch κ i j * π j :=
  rfl

/-- The HKY exchangeabilities: `κ` for a transition. -/
@[phylospec_display phyloCTMCHKY]
theorem phyloCTMCHKY_exch (κ : ℝ) (i j : Fin 4) :
    hkyExch κ i j
      = if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then κ else 1 :=
  rfl

/-- **`PhyloCTMC(tree, gtr(…))` is `PhyloCTMC(tree, Q)` with the GTR matrix.** -/
@[phylospec_law phyloCTMCGTR
  r"`PhyloCTMC(tree, qMatrix)` with the general time-reversible matrix on $A, C, G, T$ (states
    $0, 1, 2, 3$): a change from $i$ to $j$ at the rate $s_{ij} \pi_j / \beta$, $s$ the symmetric
    exchangeabilities `rateAC`, `rateAG`, `rateAT`, `rateCG`, `rateCT`, `rateGT`, divided by the
    mean rate $\beta = \sum_i \sum_{j \ne i} \pi_i s_{ij} \pi_j$ so that there is one expected
    substitution per unit time (`meanRate_revQ`), and the root frequencies $\pi$
    (`baseFrequencies`). Random: the alignment of $m$ sites; given: the tree, the six rates,
    positive, and $\pi$. At a vertex of the simplex $\beta = 0$ and the matrix is $0$: every tip is
    in the one state, as without the scaling. The alignment is that of
    `PhyloCTMC(tree, qMatrix)`."
  r"Counting measure on the alignments $\{A, C, G, T\}^{m \times n}$."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`); the matrix is one
    (`isRateMatrix_revQ`), with $\pi$ stationary (`revQ_stationary`: detailed balance)."]
theorem phyloCTMCGTR_law (m : ℕ) (a : FullTree ι × GTRArgs) :
    (phyloCTMCGTR m).law a = (phyloCTMC m).law (a.1, gtrQM a.2) := rfl

/-- **The GTR rate matrix**: `s_{ij} π_j / β` off the diagonal. -/
@[phylospec_display phyloCTMCGTR]
theorem phyloCTMCGTR_q (rateAC rateAG rateAT rateCG rateCT rateGT : ℝ) (π : Fin 4 → ℝ) (i j : Fin 4) :
    revQ (gtrExch rateAC rateAG rateAT rateCG rateCT rateGT) π i j
      = if i = j then
          -(∑ k ∈ univ.erase i, gtrExch rateAC rateAG rateAT rateCG rateCT rateGT i k * π k) /
            revBeta (gtrExch rateAC rateAG rateAT rateCG rateCT rateGT) π
        else gtrExch rateAC rateAG rateAT rateCG rateCT rateGT i j * π j / revBeta (gtrExch rateAC rateAG rateAT rateCG rateCT rateGT) π :=
  revQ_apply _ _ _ _

/-- The GTR mean rate. -/
@[phylospec_display phyloCTMCGTR]
theorem phyloCTMCGTR_beta (rateAC rateAG rateAT rateCG rateCT rateGT : ℝ) (π : Fin 4 → ℝ) :
    revBeta (gtrExch rateAC rateAG rateAT rateCG rateCT rateGT) π
      = ∑ i, ∑ j ∈ univ.erase i, π i * gtrExch rateAC rateAG rateAT rateCG rateCT rateGT i j * π j :=
  rfl

/-- The GTR exchangeabilities: PhyloSpec's six rates. -/
@[phylospec_display phyloCTMCGTR]
theorem phyloCTMCGTR_exch (rateAC rateAG rateAT rateCG rateCT rateGT : ℝ) (i j : Fin 4) :
    gtrExch rateAC rateAG rateAT rateCG rateCT rateGT i j
      = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then rateAC
        else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then rateAG
        else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then rateAT
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then rateCG
        else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then rateCT
        else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then rateGT
        else 0 :=
  rfl

/-- The GTR exchangeabilities of a point of the simplex of six relative rates, in the order
`AC, AG, AT, CG, CT, GT`. -/
def relExch (r : Simplex 6) : Fin 4 → Fin 4 → ℝ :=
  gtrExch (r.1 0) (r.1 1) (r.1 2) (r.1 3) (r.1 4) (r.1 5)

/-- The GTR Q-matrix from relative rates. -/
noncomputable def gtrRelQM (r : Simplex 6) (π : Simplex 4) : QMatrix (Fin 4) :=
  revQMatrix (relExch r) (gtrExch_symm _ _ _ _ _ _)
    (gtrExch_nonneg (r.2.1 0) (r.2.1 1) (r.2.1 2) (r.2.1 3) (r.2.1 4) (r.2.1 5))
    π.1 π.2.1 π.2.2

theorem measurable_relExch_entry (i j : Fin 4) : Measurable fun r : Simplex 6 => relExch r i j := by
  unfold relExch gtrExch
  split_ifs <;> first | exact measurable_simplex_entry _ | exact measurable_const

/-- **`PhyloCTMC(tree, qMatrix = gtr(relativeRates, baseFrequencies))`**. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,qMatrix=phylospec.functions.substitution.gtr(relativeRates,baseFrequencies)" "numSites",
  cites felsenstein1973a felsenstein1981 lanave1984 tavare1986]
noncomputable def phyloCTMCGTRRel (m : ℕ) :
    PSDistribution (FullTree ι × Simplex 6 × Simplex 4) (Fin m → ι → Fin 4) :=
  (phyloCTMC m).comap (fun a => (a.1, gtrRelQM a.2.1 a.2.2)) (measurable_fst.prodMk (by
    have h := measurable_revQMatrix (Φ := Simplex 6 × Simplex 4)
      (R := fun a => relExch a.1) (π := fun a => a.2.1)
      (fun i j => (measurable_relExch_entry i j).comp measurable_fst)
      (fun j => (measurable_simplex_entry j).comp measurable_snd)
      (fun _ => gtrExch_symm _ _ _ _ _ _)
      (fun a => gtrExch_nonneg (a.1.2.1 0) (a.1.2.1 1) (a.1.2.1 2) (a.1.2.1 3) (a.1.2.1 4)
        (a.1.2.1 5))
      (fun a => a.2.2.1) (fun a => a.2.2.2)
    exact h.comp measurable_snd))

/-- **`PhyloCTMC(tree, gtr(relativeRates, baseFrequencies))` is `PhyloCTMC(tree, Q)` with the GTR
matrix of the relative rates.** -/
@[phylospec_law phyloCTMCGTRRel
  r"`PhyloCTMC(tree, qMatrix)` with the general time-reversible matrix on $A, C, G, T$ (states
    $0, 1, 2, 3$) whose exchangeabilities are the relative rates $r_0, \dots, r_5$
    (`relativeRates`, a point of the simplex) in the order $AC, AG, AT, CG, CT, GT$: a change from
    $i$ to $j$ at the rate $s_{ij} \pi_j / \beta$, divided by the mean rate
    $\beta = \sum_i \sum_{j \ne i} \pi_i s_{ij} \pi_j$ so that there is one expected substitution
    per unit time; the scale of $r$ cancels, so this is `gtr` with the six rates $r$. Random: the
    alignment of $m$ sites; given: the tree, $r$ and $\pi$ (`baseFrequencies`). Where $\beta = 0$
    (a vertex of the simplex of $\pi$, or zero rates between every pair of states of positive
    frequency) the matrix is $0$: the unscaled chain started from $\pi$ never moves either. The
    alignment is that of `PhyloCTMC(tree, qMatrix)`."
  r"Counting measure on the alignments $\{A, C, G, T\}^{m \times n}$."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`); the matrix is one
    (`isRateMatrix_revQ`), with $\pi$ stationary (`revQ_stationary`: detailed balance)."]
theorem phyloCTMCGTRRel_law (m : ℕ) (a : FullTree ι × Simplex 6 × Simplex 4) :
    (phyloCTMCGTRRel m).law a = (phyloCTMC m).law (a.1, gtrRelQM a.2.1 a.2.2) := rfl

/-- **The GTR rate matrix of the relative rates `r`**: `s_{ij} π_j / β` off the diagonal. -/
@[phylospec_display phyloCTMCGTRRel]
theorem phyloCTMCGTRRel_q (r : Fin 6 → ℝ) (π : Fin 4 → ℝ) (i j : Fin 4) :
    revQ (gtrExch (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)) π i j
      = if i = j then
          -(∑ k ∈ univ.erase i, gtrExch (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) i k * π k) /
            revBeta (gtrExch (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)) π
        else gtrExch (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) i j * π j /
          revBeta (gtrExch (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)) π :=
  revQ_apply _ _ _ _

/-- The mean rate. -/
@[phylospec_display phyloCTMCGTRRel]
theorem phyloCTMCGTRRel_beta (r : Fin 6 → ℝ) (π : Fin 4 → ℝ) :
    revBeta (gtrExch (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)) π
      = ∑ i, ∑ j ∈ univ.erase i, π i * gtrExch (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) i j * π j :=
  rfl

/-- The exchangeabilities: the relative rates in the order `AC, AG, AT, CG, CT, GT`. -/
@[phylospec_display phyloCTMCGTRRel]
theorem phyloCTMCGTRRel_exch (r : Fin 6 → ℝ) (i j : Fin 4) :
    gtrExch (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) i j
      = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then r 0
        else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then r 1
        else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then r 2
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then r 3
        else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then r 4
        else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then r 5
        else 0 :=
  rfl

/-! #### The two `gtr` overloads -/

/-- The six rates of `gtr(rateAC, …, rateGT, baseFrequencies)`, in the order
`AC, AG, AT, CG, CT, GT`. -/
def GTRArgs.rates (r : GTRArgs) : Fin 6 → ℝ :=
  ![r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1]

theorem GTRArgs.rates_pos (r : GTRArgs) (i : Fin 6) : 0 < r.rates i := by
  fin_cases i
  exacts [r.1.2, r.2.1.2, r.2.2.1.2, r.2.2.2.1.2, r.2.2.2.2.1.2, r.2.2.2.2.2.1.2]

theorem GTRArgs.sum_rates_pos (r : GTRArgs) : 0 < ∑ i, r.rates i :=
  Finset.sum_pos (fun i _ => r.rates_pos i) Finset.univ_nonempty

/-- **The six rates rescaled to the simplex**, `x / ∑ x`: the `relativeRates` of the rates `x`. -/
noncomputable def GTRArgs.relRates (r : GTRArgs) : Simplex 6 :=
  ⟨fun i => r.rates i / ∑ j, r.rates j,
    fun i => div_nonneg (r.rates_pos i).le r.sum_rates_pos.le,
    by rw [← Finset.sum_div, div_self r.sum_rates_pos.ne']⟩

/-- The exchangeabilities of the rescaled rates are those of the rates, divided by `∑ x`. -/
theorem relExch_relRates (r : GTRArgs) :
    relExch r.relRates = (∑ j, r.rates j)⁻¹ • r.exch := by
  funext i j
  simp only [relExch, GTRArgs.relRates, GTRArgs.exch, Pi.smul_apply, smul_eq_mul, gtrExch]
  split_ifs <;> simp [GTRArgs.rates, div_eq_inv_mul]

/-- **The two `gtr` Q-matrices agree**: the relative rates `x / ∑ x` give the matrix of the rates
`x`, since the scaling to one expected substitution per unit time forgets the scale of the
exchangeabilities (`revQ_smul`). -/
theorem gtrRelQM_relRates (r : GTRArgs) : gtrRelQM r.relRates r.2.2.2.2.2.2 = gtrQM r := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  funext i j
  show revQ (relExch r.relRates) _ i j = revQ r.exch _ i j
  rw [relExch_relRates, revQ_smul (inv_ne_zero r.sum_rates_pos.ne')]

/-- **The two overloads agree**: `PhyloCTMC(tree, gtr(relativeRates = x / ∑ x, baseFrequencies))`
is `PhyloCTMC(tree, gtr(rateAC, …, rateGT, baseFrequencies))` with the rates `x`. Stated for
positive rates, the domain of the six-rate overload; the relative rates may also be `0`, which no
point of `GTRArgs` gives. -/
theorem phyloCTMCGTRRel_relRates (m : ℕ) (a : FullTree ι × GTRArgs) :
    (phyloCTMCGTRRel m).law (a.1, a.2.relRates, a.2.2.2.2.2.2.2) = (phyloCTMCGTR m).law a := by
  rw [phyloCTMCGTRRel_law, phyloCTMCGTR_law, gtrRelQM_relRates]

end Bindings

/-! ### `mk(rate)` -/

section Mk

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **The Mk rate matrix** on `K` states: `-rate` on the diagonal and `rate / (K - 1)` off it. -/
noncomputable def mkQ (r : ℝ) : Matrix S S ℝ :=
  fun i j => if i = j then -r else r / ((Fintype.card S : ℝ) - 1)

/-- The uniform frequencies on the states. -/
noncomputable def mkFreq : S → ℝ := fun _ => 1 / (Fintype.card S : ℝ)

variable [hS : Fact (1 < Fintype.card S)]

theorem card_sub_one_pos : (0 : ℝ) < (Fintype.card S : ℝ) - 1 := by
  have : (1 : ℝ) < Fintype.card S := by exact_mod_cast hS.out
  linarith

theorem mkQ_row_sum (r : ℝ) (i : S) : ∑ j, mkQ r i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  have h : ∀ j ∈ univ.erase i, mkQ (S := S) r i j = r / ((Fintype.card S : ℝ) - 1) :=
    fun j hj => if_neg (Finset.ne_of_mem_erase hj).symm
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i),
    Finset.card_univ, nsmul_eq_mul, mkQ, if_pos rfl]
  have hc := (card_sub_one_pos (S := S)).ne'
  rw [Nat.cast_sub (by have := hS.out; omega), Nat.cast_one]
  field_simp
  ring

theorem isRateMatrix_mkQ {r : ℝ} (hr : 0 ≤ r) : IsRateMatrix (mkQ (S := S) r) :=
  ⟨fun i j h => by
      rw [mkQ, if_neg h]
      exact div_nonneg hr card_sub_one_pos.le,
    mkQ_row_sum r⟩

theorem mkQ_symm (r : ℝ) (i j : S) : mkQ r i j = mkQ r j i := by
  unfold mkQ; by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem mkQ_stationary (r : ℝ) : mkFreq ᵥ* mkQ (S := S) r = 0 := by
  funext j
  simp only [Matrix.vecMul, dotProduct, mkFreq, Pi.zero_apply]
  rw [← Finset.mul_sum, Finset.sum_congr rfl fun i _ => mkQ_symm r i j, mkQ_row_sum, mul_zero]

theorem mkFreq_nonneg (a : S) : 0 ≤ mkFreq a := by
  unfold mkFreq; positivity

theorem sum_mkFreq : ∑ a, mkFreq (S := S) a = 1 := by
  have : (0 : ℝ) < Fintype.card S := by have := hS.out; exact_mod_cast (by omega : 0 < Fintype.card S)
  simp only [mkFreq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **The mean rate of Mk is `rate`**: one expected change per unit time at `rate = 1`. -/
theorem meanRate_mkQ (r : ℝ) : meanRate mkFreq (mkQ (S := S) r) = r := by
  have : (0 : ℝ) < Fintype.card S := by have := hS.out; exact_mod_cast (by omega : 0 < Fintype.card S)
  simp only [meanRate, mkFreq, mkQ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The Mk Q-matrix. -/
noncomputable def mkQM (r : PositiveReal) : QMatrix S :=
  ⟨(fun i j => mkQ r i j, mkFreq), isRateMatrix_mkQ r.2.le, mkFreq_nonneg, sum_mkFreq,
    mkQ_stationary r⟩

theorem measurable_mkQM : Measurable fun r : PositiveReal => (mkQM r : QMatrix S) := by
  unfold mkQM
  refine Measurable.subtype_mk (Measurable.prodMk ?_ measurable_const)
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  simp only [mkQ]
  split_ifs
  · exact measurable_subtype_coe.neg
  · exact measurable_subtype_coe.div_const _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **`PhyloCTMC(tree, qMatrix = mk(rate))`** on any `K ≥ 2` states. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,qMatrix=phylospec.functions.substitution.mk(rate)" "numSites",
  cites lewis2001
  "the Mk model: `K` states, every change at the same rate"
  "scaled to the expected rate `rate`, as in PhyloSpec's BEAST X tests"
  with PhyloLean.Spec.mkQ,
  cites felsenstein1973a felsenstein1981 lewis2001]
noncomputable def phyloCTMCMk (m : ℕ) : PSDistribution (FullTree ι × PositiveReal) (Fin m → ι → S) :=
  (phyloCTMC m).comap (fun a => (a.1, mkQM a.2)) (measurable_fst.prodMk (measurable_mkQM.comp
    measurable_snd))

/-- **`PhyloCTMC(tree, mk(rate))` is `PhyloCTMC(tree, Q)` with the Mk matrix.** -/
@[phylospec_law phyloCTMCMk
  r"`PhyloCTMC(tree, qMatrix)` with the Lewis Mk matrix on $K \ge 2$ states: every change at the
    rate $r / (K - 1)$, $r$ = `rate`, so the expected rate of change is $r$ (`meanRate_mkQ`), and
    uniform root frequencies. Random: the alignment of $m$ sites; given: the tree and $r$,
    positive. PhyloSpec's `rate` is optional, of default $1$. The alignment is that of
    `PhyloCTMC(tree, qMatrix)`."
  r"Counting measure on the alignments $S^{m \times n}$, $S$ the $K$ states."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`); the matrix is one
    (`isRateMatrix_mkQ`) with the uniform frequencies stationary (`mkQ_stationary`)."]
theorem phyloCTMCMk_law (m : ℕ) (a : FullTree ι × PositiveReal) :
    (phyloCTMCMk (S := S) m).law a = (phyloCTMC m).law (a.1, mkQM a.2) := rfl

/-- **The Mk rate matrix**: `r / (K - 1)` off the diagonal, `-r` on it. -/
@[phylospec_display phyloCTMCMk]
theorem phyloCTMCMk_q (r : ℝ) (i j : S) :
    mkQ (S := S) r i j = if i = j then -r else r / ((Fintype.card S : ℝ) - 1) :=
  rfl

end Mk

end PhyloLean.Spec
