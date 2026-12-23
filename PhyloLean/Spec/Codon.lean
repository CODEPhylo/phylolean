import PhyloLean.Cites
import PhyloLean.Spec.SubstitutionModels
import Mathlib.Data.List.FinRange

/-!
# PhyloSpec's codon model `gy94(kappa, omega, baseFrequencies)`

**The codons.** The 64 triplets of nucleotides `A, C, G, T` = `0, 1, 2, 3` are numbered
`16 n₁ + 4 n₂ + n₃` (`AAA = 0`, `AAC = 1`, …, `TTT = 63`), and the universal genetic code gives each
its amino acid, or `*` for a stop (`universalCode`, the table of BEAST's `GeneticCode.UNIVERSAL`,
in this order). The states of the model are the 61 sense codons, **in the same order with the stop
codons `TAA`, `TAG`, `TGA` left out** (`codonOf`): `AAA, AAC, AAG, AAT, ACA, …, TTT`. That is the
order of BEAST X's `Codons.UNIVERSAL` and of BEAST2-Dev/codonsubstmodels; PhyloSpec does not state
one (CODEPhylo/phylospec#190), and `baseFrequencies[k]` is the frequency of the codon `k` in it.

**The model** (Goldman and Yang 1994, M0): codons `i` and `j` that differ at exactly one position
exchange at the rate `s_{ij} = κ^{ts(i,j)} ω^{ns(i,j)}`, `κ` if the change is a transition (`A ↔ G`,
`C ↔ T`) and `ω` if it changes the amino acid; codons that differ at two or three positions do not
exchange. The rate from `i` to `j` is `s_{ij} π_j / β`, scaled to one expected substitution per
unit time: this is `revQ` (`Spec/SubstitutionModels.lean`) on the 61 codons, a rate matrix with the
stationary frequencies `π` (detailed balance), since `s` is symmetric (`gyExch_symm`).

| Theorem | Statement |
|---|---|
| `card_senseCodons`, `stop_codons` | 61 sense codons; the stops are `TAA`, `TAG`, `TGA` |
| `aminoAcid_ATG`, `aminoAcid_TGG`, `card_aminoAcids` | `ATG` is `M`, `TGG` is `W`; 20 amino acids |
| `gyExch_symm` | the exchangeabilities are symmetric |
| `phyloCTMCGY94_law` | `PhyloCTMC(tree, gy94(κ, ω, π))` is `PhyloCTMC(tree, Q)` with the GY94 matrix |
-/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

/-! ### The universal genetic code -/

/-- **The universal genetic code**, the amino acid of each of the 64 codons in the order
`AAA, AAC, AAG, AAT, ACA, …, TTT` (`*` a stop): BEAST's `GeneticCode.UNIVERSAL`. -/
def universalCode : List Char :=
  "KNKNTTTTRSRSIIMIQHQHPPPPRRRRLLLLEDEDAAAAGGGGVVVV*Y*YSSSS*CWCLFLF".toList

/-- The amino acid (or `*`) of the codon numbered `c` among the 64. -/
def aminoAcid64 (c : Fin 64) : Char := universalCode.getD c.val '*'

/-- The 64 codons with the stops left out, in order. -/
def senseCodons : List (Fin 64) := (List.finRange 64).filter fun c => aminoAcid64 c ≠ '*'

/-- **There are 61 sense codons.** -/
theorem card_senseCodons : senseCodons.length = 61 := by decide

/-- **The stop codons are `TAA`, `TAG` and `TGA`** (`48 = 3·16`, `50`, `56`). -/
theorem stop_codons :
    (List.finRange 64).filter (fun c => aminoAcid64 c = '*') = [48, 50, 56] := by decide

/-- **The sense codon number `k`** of the 61, as one of the 64. -/
def codonOf (k : Fin 61) : Fin 64 := senseCodons.get ⟨k.val, by rw [card_senseCodons]; exact k.isLt⟩

/-- The nucleotide at the position `p` (`0, 1, 2`) of the codon numbered `c` among the 64. -/
def nucAt (c : Fin 64) (p : Fin 3) : Fin 4 :=
  ⟨(c.val / 4 ^ (2 - p.val)) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The amino acid of the sense codon `k`. -/
def aminoAcid (k : Fin 61) : Char := aminoAcid64 (codonOf k)

theorem aminoAcid_ATG : aminoAcid ⟨14, by norm_num⟩ = 'M' ∧ codonOf ⟨14, by norm_num⟩ = 14 := by
  decide

theorem aminoAcid_TGG : aminoAcid ⟨55, by norm_num⟩ = 'W' ∧ codonOf ⟨55, by norm_num⟩ = 58 := by
  decide

set_option maxRecDepth 100000 in
/-- **The sense codons code for the 20 amino acids.** -/
theorem card_aminoAcids : ((List.finRange 61).map aminoAcid).dedup.length = 20 := by decide

/-- A transition between nucleotides: `A ↔ G` or `C ↔ T`. -/
def IsTransitionNuc (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)

instance (a b : Fin 4) : Decidable (IsTransitionNuc a b) := by
  unfold IsTransitionNuc; infer_instance

theorem isTransitionNuc_comm (a b : Fin 4) : IsTransitionNuc a b ↔ IsTransitionNuc b a := by
  unfold IsTransitionNuc; tauto

/-- **The number of positions at which the codons `i` and `j` differ.** -/
def codonDiff (i j : Fin 61) : ℕ :=
  (univ.filter fun p : Fin 3 => nucAt (codonOf i) p ≠ nucAt (codonOf j) p).card

/-- **The number of positions at which `i` and `j` differ by a transition.** -/
def codonTs (i j : Fin 61) : ℕ :=
  (univ.filter fun p : Fin 3 => IsTransitionNuc (nucAt (codonOf i) p) (nucAt (codonOf j) p)).card

theorem codonDiff_symm (i j : Fin 61) : codonDiff i j = codonDiff j i := by
  unfold codonDiff; simp_rw [ne_comm]

theorem codonTs_symm (i j : Fin 61) : codonTs i j = codonTs j i := by
  unfold codonTs; simp_rw [isTransitionNuc_comm]

/-- **Whether `i` and `j` code for different amino acids**: `1` if they do, `0` if not. -/
def codonNs (i j : Fin 61) : ℕ := if aminoAcid i = aminoAcid j then 0 else 1

theorem codonNs_symm (i j : Fin 61) : codonNs i j = codonNs j i := by
  simp only [codonNs, eq_comm (a := aminoAcid i)]

/-- A transition is a difference, so `ts(i, j) ≤ d(i, j)`: for codons that differ at one position,
`κ^{ts}` is `κ` for a transition and `1` for a transversion. -/
theorem IsTransitionNuc.ne {a b : Fin 4} (h : IsTransitionNuc a b) : a ≠ b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem codonTs_le_codonDiff (i j : Fin 61) : codonTs i j ≤ codonDiff i j :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => IsTransitionNuc.ne h)

/-! ### The GY94 exchangeabilities -/

/-- **The GY94 exchangeabilities**: `κ^{ts(i, j)} ω^{ns(i, j)}` for codons that differ at one
position, `κ` for a transition and `ω` for a change of amino acid; `0` for codons that differ at
more than one. -/
def gyExch (κ ω : ℝ) (i j : Fin 61) : ℝ :=
  if codonDiff i j = 1 then κ ^ codonTs i j * ω ^ codonNs i j else 0

theorem gyExch_symm (κ ω : ℝ) (i j : Fin 61) : gyExch κ ω i j = gyExch κ ω j i := by
  simp only [gyExch, codonDiff_symm i j, codonTs_symm i j, codonNs_symm i j]

theorem gyExch_nonneg {κ ω : ℝ} (hκ : 0 ≤ κ) (hω : 0 ≤ ω) (i j : Fin 61) : 0 ≤ gyExch κ ω i j := by
  unfold gyExch
  split_ifs
  · positivity
  · exact le_rfl

theorem measurable_gyExch_entry {Φ : Type*} [MeasurableSpace Φ] {κ ω : Φ → ℝ} (hκ : Measurable κ)
    (hω : Measurable ω) (i j : Fin 61) : Measurable fun φ => gyExch (κ φ) (ω φ) i j := by
  unfold gyExch
  split_ifs
  · exact (hκ.pow_const _).mul (hω.pow_const _)
  · exact measurable_const

/-! ### The binding -/

section Binding

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The GY94 Q-matrix on the 61 sense codons. -/
noncomputable def gy94QM (κ ω : PositiveReal) (π : Simplex 61) : QMatrix (Fin 61) :=
  revQMatrix (gyExch κ ω) (gyExch_symm κ ω) (gyExch_nonneg κ.2.le ω.2.le) π.1 π.2.1 π.2.2

/-- **`PhyloCTMC(tree, qMatrix = gy94(kappa, omega, baseFrequencies))`** on alignments of the 61
sense codons. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,qMatrix=phylospec.functions.substitution.gy94(kappa,omega,baseFrequencies)" "numSites",
  cites goldman1994
  "the codon model: single-nucleotide changes between sense codons at `κ^{ts} ω^{ns} π_j`"
  "the M0 form, with the 61 codon frequencies free and the rate matrix scaled to one expected \
  substitution per unit time, as in BEAST",
  cites felsenstein1973a felsenstein1981 goldman1994]
noncomputable def phyloCTMCGY94 (m : ℕ) :
    PSDistribution (FullTree ι × PositiveReal × PositiveReal × Simplex 61) (Fin m → ι → Fin 61) :=
  (phyloCTMC m).comap (fun a => (a.1, gy94QM a.2.1 a.2.2.1 a.2.2.2)) (measurable_fst.prodMk (by
    have h := measurable_revQMatrix (Φ := PositiveReal × PositiveReal × Simplex 61)
      (R := fun a => gyExch a.1 a.2.1) (π := fun a => a.2.2.1)
      (fun i j => measurable_gyExch_entry (measurable_subtype_coe.comp measurable_fst)
        (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)) i j)
      (fun j => (measurable_simplex_entry j).comp (measurable_snd.comp measurable_snd))
      (fun a => gyExch_symm a.1 a.2.1) (fun a => gyExch_nonneg a.1.2.le a.2.1.2.le)
      (fun a => a.2.2.2.1) (fun a => a.2.2.2.2)
    exact h.comp measurable_snd))

/-- **`PhyloCTMC(tree, gy94(kappa, omega, baseFrequencies))` is `PhyloCTMC(tree, Q)` with the GY94
matrix.** -/
@[phylospec_law phyloCTMCGY94
  r"`PhyloCTMC(tree, qMatrix)` with Goldman and Yang's codon matrix (M0) on the 61 sense codons of
    the universal genetic code, numbered in the order $AAA, AAC, AAG, AAT, ACA, \dots, TTT$ with
    the stop codons $TAA, TAG, TGA$ left out (the order of BEAST X and of BEAST 2's
    codonsubstmodels; PhyloSpec does not state one). Codons $i$ and $j$ that differ at exactly one
    position ($d(i, j) = 1$) exchange at $s_{ij} = \kappa^{\mathrm{ts}(i, j)} \omega^{\mathrm{ns}(i, j)}$:
    $\kappa$ (`kappa`) if that change is a transition ($\mathrm{ts}(i, j) = 1$:
    $A \leftrightarrow G$ or $C \leftrightarrow T$; $\mathrm{ts} \le d$, `codonTs_le_codonDiff`)
    and $\omega$ (`omega`) if it changes the amino acid ($\mathrm{ns}(i, j) = 1$:
    $\mathrm{aa}(i) \ne \mathrm{aa}(j)$); codons that differ at more positions do not exchange. The rate from $i$ to $j$ is $s_{ij} \pi_j / \beta$
    with the mean rate $\beta = \sum_i \sum_{j \ne i} \pi_i s_{ij} \pi_j$, so one expected
    substitution per unit time, and $\pi$ (`baseFrequencies`, a point of the simplex on the 61
    codons in that order) are the root frequencies. Random: the alignment of $m$ codon sites; given:
    the tree, $\kappa$ and $\omega$, positive, and $\pi$. Where $\beta = 0$ the matrix is $0$: the
    unscaled chain started from $\pi$ never moves either. The alignment is that of
    `PhyloCTMC(tree, qMatrix)`."
  r"Counting measure on the alignments of sense codons, $C^{m \times n}$ with $|C| = 61$."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`); the matrix is one
    (`isRateMatrix_revQ`), with $\pi$ stationary (`revQ_stationary`: detailed balance, as
    $s$ is symmetric, `gyExch_symm`)."]
theorem phyloCTMCGY94_law (m : ℕ) (a : FullTree ι × PositiveReal × PositiveReal × Simplex 61) :
    (phyloCTMCGY94 m).law a = (phyloCTMC m).law (a.1, gy94QM a.2.1 a.2.2.1 a.2.2.2) := rfl

/-- **The GY94 rate matrix**: `s_{ij} π_j / β` off the diagonal. -/
@[phylospec_display phyloCTMCGY94]
theorem phyloCTMCGY94_q (κ ω : ℝ) (π : Fin 61 → ℝ) (i j : Fin 61) :
    revQ (gyExch κ ω) π i j
      = if i = j then -(∑ k ∈ univ.erase i, gyExch κ ω i k * π k) / revBeta (gyExch κ ω) π
        else gyExch κ ω i j * π j / revBeta (gyExch κ ω) π :=
  revQ_apply _ _ _ _

/-- The GY94 mean rate. -/
@[phylospec_display phyloCTMCGY94]
theorem phyloCTMCGY94_beta (κ ω : ℝ) (π : Fin 61 → ℝ) :
    revBeta (gyExch κ ω) π = ∑ i, ∑ j ∈ univ.erase i, π i * gyExch κ ω i j * π j :=
  rfl

/-- The GY94 exchangeabilities. -/
@[phylospec_display phyloCTMCGY94]
theorem phyloCTMCGY94_exch (κ ω : ℝ) (i j : Fin 61) :
    gyExch κ ω i j = if codonDiff i j = 1 then κ ^ codonTs i j * ω ^ codonNs i j else 0 :=
  rfl

/-- Whether the codons code for different amino acids. -/
@[phylospec_display phyloCTMCGY94]
theorem phyloCTMCGY94_ns (i j : Fin 61) :
    codonNs i j = if aminoAcid i = aminoAcid j then 0 else 1 :=
  rfl

end Binding

end PhyloLean.Spec
