import PhyloLean.Cites
import PhyloLean.Spec.SubstitutionModels

/-!
# PhyloSpec's amino-acid models `wag`, `jtt` and `lg`

Each model is a table of exchangeabilities and frequencies on the 20 amino acids, and its Q-matrix
is the reversible one with those exchangeabilities, scaled to one expected substitution per unit
time (`revQ`, `Spec/SubstitutionModels.lean`).

**The tables** are PAML's (`dat/wag.dat`, `dat/jones.dat`, `dat/lg.dat` in abacus-gene/paml): those
of Whelan and Goldman (2001; the May 2011 version of Goldman's WAG page), Jones, Taylor and
Thornton (1992) and Le and Gascuel (2008). `scripts/gen-aa-tables.py` writes them below exactly,
as natural numbers in a fixed unit (`10^{-d}`), in PAML's order `A R N D C Q E G H I L K M F P S T W
Y V`. BEAST's WAG and JTT tables differ from these (CODEPhylo/phylospec#221); its LG agrees.

**The states** are numbered in the order `A C D E F G H I K L M N P Q R S T V W Y` (alphabetical by
one-letter code), that of BEAST X's `AminoAcids` and BEAST 3's `Aminoacid`, and `baseFrequencies[k]`
belongs to the amino acid `k` in it (PhyloSpec does not state an order, CODEPhylo/phylospec#190).
`pamlIndex` gives the position of each state in PAML's order; the reordering is part of the
definition, checked against BEAST X's LG by the display checker's reference construction.

**The frequencies.** With `baseFrequencies` they are given; without, they are the table's, divided
by their sum (`aaFreq`): PAML's printed frequencies sum to `1 ± 10^{-6}`, not exactly `1`.

| PhyloSpec | Binding | Table |
|---|---|---|
| `wag(baseFrequencies)`, `wag()` | `phyloCTMCWAG`, `phyloCTMCWAGModel` | `wag.dat`, `d = 7` |
| `jtt(baseFrequencies)`, `jtt()` | `phyloCTMCJTT`, `phyloCTMCJTTModel` | `jones.dat`, `d = 0` (`10^{-6}` for the frequencies) |
| `lg(baseFrequencies)`, `lg()` | `phyloCTMCLG`, `phyloCTMCLGModel` | `lg.dat`, `d = 6` |
-/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace PhyloLean.Spec

/-! ### The tables, from PAML -/

/-- PAML's `wag.dat`: the 190 exchangeabilities of the lower triangle in units of `10^-7`, row by row, in the order `A R N D … V`. -/
def wagExchTable : List ℕ := [
    5515710, 5098480, 6353460, 7389980, 1473040, 54294200, 10270400, 5281910, 2652560, 302949,
    9085980, 30355000, 15436400, 6167830, 988179, 15828500, 4391570, 9471980, 61741600, 213520,
    54694700, 14167200, 5846650, 11255600, 8655840, 3066740, 3300520, 5677170, 3169540, 21371500,
    39562900, 9306760, 2489720, 42941100, 5700250, 2494100, 1933350, 1869790, 5542360, 394370,
    1701350, 1139170, 1273950, 304501, 1381900, 3979150, 4976710, 1315280, 848047, 3842870,
    8694890, 1542630, 613037, 4994620, 31709700, 9062650, 53514200, 30120100, 4798550, 740339,
    38949000, 25844300, 3735580, 8904320, 3238320, 2575550, 8934960, 6831620, 1982210, 1037540,
    3904820, 15452600, 3151240, 1741000, 4041410, 42574600, 48540200, 9342760, 2104940, 1027110,
    961621, 467304, 3980200, 999208, 811339, 499310, 6793710, 10594700, 21151700, 888360,
    11906300, 14385500, 6794890, 1950810, 4239840, 1094040, 9333720, 6823550, 2435700, 6961980,
    999288, 4158440, 5568960, 1713290, 1614440, 33707900, 12241900, 39742300, 10717600, 14076600,
    10288700, 7049390, 13418200, 7401690, 3194400, 3447390, 9671300, 4939050, 5459310, 16132800,
    21211100, 5544130, 20300600, 3748660, 5129840, 8579280, 8227650, 2258330, 4733070, 14581600,
    3266220, 13869800, 15161200, 1719030, 7953840, 43780200, 1131330, 11639200, 719167, 1297670,
    7170700, 2157370, 1565570, 3369830, 2625690, 2124830, 6653090, 1375050, 5157060, 15296400,
    1394050, 5237420, 1108640, 2407350, 3815330, 10860000, 3257110, 5438330, 2277100, 1963030,
    1036040, 38734400, 4201700, 3986180, 1332640, 4284370, 64542800, 2160460, 7869930, 2911480,
    24853900, 20060100, 2518490, 1962460, 1523350, 10021400, 3012810, 5887310, 1872470, 1183580,
    78213000, 18003400, 3054340, 20584500, 6498920, 3148870, 2327390, 13882300, 3653690, 3147300]

/-- PAML's `wag.dat`: the 20 frequencies in units of `10^-7`, in the order `A R N D … V`. -/
def wagFreqTable : List ℕ := [
    866279, 439720, 390894, 570451, 193078, 367281, 580589, 832518, 244313, 484660,
    862090, 620286, 195027, 384319, 457631, 695179, 610127, 143859, 352742, 708956]

/-- PAML's `jones.dat`: the 190 exchangeabilities of the lower triangle in whole numbers, row by row, in the order `A R N D … V`. -/
def jttExchTable : List ℕ := [
    58, 54, 45, 81, 16, 528, 56, 113, 34, 10,
    57, 310, 86, 49, 9, 105, 29, 58, 767, 5,
    323, 179, 137, 81, 130, 59, 26, 119, 27, 328,
    391, 112, 69, 597, 26, 23, 36, 22, 47, 11,
    17, 9, 12, 6, 16, 30, 38, 12, 7, 23,
    72, 9, 6, 56, 229, 35, 646, 263, 26, 7,
    292, 181, 27, 45, 21, 14, 54, 44, 30, 15,
    31, 43, 18, 14, 33, 479, 388, 65, 15, 5,
    10, 4, 78, 4, 5, 5, 40, 89, 248, 4,
    43, 194, 74, 15, 15, 14, 164, 18, 24, 115,
    10, 102, 21, 16, 17, 378, 101, 503, 59, 223,
    53, 30, 201, 73, 40, 59, 47, 29, 92, 285,
    475, 64, 232, 38, 42, 51, 32, 33, 46, 245,
    25, 103, 226, 12, 118, 477, 9, 126, 8, 4,
    115, 18, 10, 55, 8, 9, 52, 10, 24, 53,
    6, 35, 12, 11, 20, 70, 46, 209, 24, 7,
    8, 573, 32, 24, 8, 18, 536, 10, 63, 21,
    71, 298, 17, 16, 31, 62, 20, 45, 47, 11,
    961, 180, 14, 323, 62, 23, 38, 112, 25, 16]

/-- PAML's `jones.dat`: the 20 frequencies in units of `10^-6`, in the order `A R N D … V`. -/
def jttFreqTable : List ℕ := [
    76748, 51691, 42645, 51544, 19803, 40752, 61830, 73152, 22944, 53761,
    91904, 58676, 23826, 40126, 50901, 68765, 58565, 14261, 32102, 66005]

/-- PAML's `lg.dat`: the 190 exchangeabilities of the lower triangle in units of `10^-6`, row by row, in the order `A R N D … V`. -/
def lgExchTable : List ℕ := [
    425093, 276818, 751878, 395144, 123954, 5076149, 2489084, 534551, 528768, 62556,
    969894, 2807908, 1695752, 523386, 84808, 1038545, 363970, 541712, 5243870, 3499,
    4128591, 2066040, 390192, 1437645, 844926, 569265, 267959, 348847, 358858, 2426601,
    4509238, 927114, 640543, 4813505, 423881, 311484, 149830, 126991, 191503, 10690,
    320627, 72854, 44265, 8705, 108882, 395337, 301848, 68427, 15076, 594007,
    582457, 69673, 44261, 366317, 4145067, 536518, 6326067, 2145078, 282959, 13266,
    3234294, 1807177, 296636, 697264, 159069, 137500, 1124035, 484133, 371004, 25548,
    893680, 1672569, 173735, 139538, 442472, 4273607, 6312358, 656604, 253701, 52722,
    89525, 17416, 1105251, 35855, 18811, 89586, 682139, 1112727, 2592692, 23918,
    1798853, 1177651, 332533, 161787, 394456, 75382, 624294, 419409, 196961, 508851,
    78281, 249060, 390322, 99849, 94464, 4727182, 858151, 4008358, 1240275, 2784478,
    1223828, 611973, 1739990, 990012, 64105, 182287, 748683, 346960, 361819, 1338132,
    2139501, 578987, 2000679, 425860, 1143480, 1080136, 604545, 129836, 584262, 1033739,
    302936, 1136863, 2020366, 165001, 571468, 6472279, 180717, 593607, 45376, 29890,
    670128, 236199, 77852, 268491, 597054, 111660, 619632, 49906, 696175, 2457121,
    95131, 248862, 140825, 218959, 314440, 612025, 135107, 1165532, 257336, 120037,
    54679, 5306834, 232523, 299648, 131932, 481306, 7803902, 89613, 400547, 245841,
    3151815, 2547870, 170887, 83688, 37967, 1959291, 210332, 245034, 76701, 119013,
    10649107, 1702745, 185202, 1898718, 654683, 296501, 98369, 2188158, 189510, 249313]

/-- PAML's `lg.dat`: the 20 frequencies in units of `10^-6`, in the order `A R N D … V`. -/
def lgFreqTable : List ℕ := [
    79066, 55941, 41977, 53052, 12937, 40767, 71586, 57337, 22355, 62157,
    99081, 64600, 22951, 42302, 44040, 61197, 53287, 12066, 34155, 69147]

/-! ### Reading a table in PhyloSpec's state order -/

/-- **The position in PAML's order `A R N D … V` of the state `i`** of `A C D … Y`. -/
def pamlIndex : Fin 20 → Fin 20 :=
  ![0, 4, 3, 6, 13, 7, 8, 9, 11, 10, 12, 2, 14, 5, 1, 15, 16, 19, 17, 18]

/-- The entry of a lower-triangle table at the row `a` and the column `b < a`. -/
def triIndex (a b : ℕ) : ℕ := a * (a - 1) / 2 + b

/-- **The table entry `e_{ij}`** for the states `i ≠ j`, in the table's unit. -/
def pamlExch (t : List ℕ) (i j : Fin 20) : ℝ :=
  (t.getD (triIndex (max (pamlIndex i).val (pamlIndex j).val)
    (min (pamlIndex i).val (pamlIndex j).val)) 0 : ℝ)

/-- **The exchangeabilities** `s_{ij} = e_{ij} / 10^d`, and `0` on the diagonal. -/
noncomputable def aaExch (t : List ℕ) (d : ℕ) (i j : Fin 20) : ℝ :=
  if i = j then 0 else pamlExch t i j / 10 ^ d

theorem aaExch_symm (t : List ℕ) (d : ℕ) (i j : Fin 20) : aaExch t d i j = aaExch t d j i := by
  unfold aaExch pamlExch
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), max_comm, min_comm]

theorem aaExch_nonneg (t : List ℕ) (d : ℕ) (i j : Fin 20) : 0 ≤ aaExch t d i j := by
  unfold aaExch pamlExch
  split_ifs
  · exact le_rfl
  · positivity

/-- **The table frequency `f_i`** of the state `i`, in the table's unit. -/
def pamlFreq (f : List ℕ) (i : Fin 20) : ℝ := (f.getD (pamlIndex i) 0 : ℝ)

/-- **The model frequencies** `π_i = f_i / ∑_k f_k`. -/
noncomputable def aaFreq (f : List ℕ) (i : Fin 20) : ℝ := pamlFreq f i / ∑ k, pamlFreq f k

theorem aaFreq_nonneg (f : List ℕ) (i : Fin 20) : 0 ≤ aaFreq f i := by
  unfold aaFreq pamlFreq; positivity

theorem sum_pamlFreq_pos {f : List ℕ} (h : 0 < f.getD 0 0) : 0 < ∑ k, pamlFreq f k := by
  have h0 : pamlFreq f 0 = (f.getD 0 0 : ℝ) := rfl
  refine lt_of_lt_of_le ?_ (single_le_sum (f := pamlFreq f) (fun k _ => Nat.cast_nonneg _)
    (mem_univ (0 : Fin 20)))
  rw [h0]; exact_mod_cast h

theorem sum_aaFreq {f : List ℕ} (h : 0 < f.getD 0 0) : ∑ i, aaFreq f i = 1 := by
  unfold aaFreq
  rw [← sum_div, div_self (ne_of_gt (sum_pamlFreq_pos h))]

theorem wagFreq_pos : 0 < wagFreqTable.getD 0 0 := by decide
theorem jttFreq_pos : 0 < jttFreqTable.getD 0 0 := by decide
theorem lgFreq_pos : 0 < lgFreqTable.getD 0 0 := by decide

/-! ### The Q-matrices -/

/-- The amino-acid Q-matrix of a table with the frequencies `baseFrequencies`. -/
noncomputable def aaQM (t : List ℕ) (d : ℕ) (π : Simplex 20) : QMatrix (Fin 20) :=
  revQMatrix (aaExch t d) (aaExch_symm t d) (aaExch_nonneg t d) π.1 π.2.1 π.2.2

/-- The amino-acid Q-matrix of a table with its own frequencies. -/
noncomputable def aaModelQM (t : List ℕ) (d : ℕ) (f : List ℕ) (hf : 0 < f.getD 0 0) :
    QMatrix (Fin 20) :=
  revQMatrix (aaExch t d) (aaExch_symm t d) (aaExch_nonneg t d) (aaFreq f) (aaFreq_nonneg f)
    (sum_aaFreq hf)

theorem measurable_aaQM (t : List ℕ) (d : ℕ) : Measurable (aaQM t d) :=
  measurable_revQMatrix (Φ := Simplex 20) (R := fun _ => aaExch t d) (π := fun π => π.1)
    (fun _ _ => measurable_const) (fun j => measurable_simplex_entry j) (fun _ => aaExch_symm t d)
    (fun _ => aaExch_nonneg t d) (fun π => π.2.1) (fun π => π.2.2)

/-! ### The bindings -/

section Binding

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **`PhyloCTMC(tree, qMatrix = wag(baseFrequencies))`**. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,qMatrix=phylospec.functions.substitution.wag(baseFrequencies)" "numSites",
  cites felsenstein1973a felsenstein1981 whelan2001]
noncomputable def phyloCTMCWAG (m : ℕ) :
    PSDistribution (FullTree ι × Simplex 20) (Fin m → ι → Fin 20) :=
  (phyloCTMC m).comap (fun a => (a.1, aaQM wagExchTable 7 a.2))
    (measurable_fst.prodMk ((measurable_aaQM _ _).comp measurable_snd))

/-- **`PhyloCTMC(tree, qMatrix = wag())`**: WAG with its own frequencies. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,qMatrix=phylospec.functions.substitution.wag()" "numSites",
  cites felsenstein1973a felsenstein1981 whelan2001]
noncomputable def phyloCTMCWAGModel (m : ℕ) : PSDistribution (FullTree ι) (Fin m → ι → Fin 20) :=
  (phyloCTMC m).comap (fun t => (t, aaModelQM wagExchTable 7 wagFreqTable wagFreq_pos))
    (measurable_id.prodMk measurable_const)

/-- **`PhyloCTMC(tree, qMatrix = jtt(baseFrequencies))`**. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,qMatrix=phylospec.functions.substitution.jtt(baseFrequencies)" "numSites",
  cites felsenstein1973a felsenstein1981 jones1992]
noncomputable def phyloCTMCJTT (m : ℕ) :
    PSDistribution (FullTree ι × Simplex 20) (Fin m → ι → Fin 20) :=
  (phyloCTMC m).comap (fun a => (a.1, aaQM jttExchTable 0 a.2))
    (measurable_fst.prodMk ((measurable_aaQM _ _).comp measurable_snd))

/-- **`PhyloCTMC(tree, qMatrix = jtt())`**: JTT with its own frequencies. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,qMatrix=phylospec.functions.substitution.jtt()" "numSites",
  cites felsenstein1973a felsenstein1981 jones1992]
noncomputable def phyloCTMCJTTModel (m : ℕ) : PSDistribution (FullTree ι) (Fin m → ι → Fin 20) :=
  (phyloCTMC m).comap (fun t => (t, aaModelQM jttExchTable 0 jttFreqTable jttFreq_pos))
    (measurable_id.prodMk measurable_const)

/-- **`PhyloCTMC(tree, qMatrix = lg(baseFrequencies))`**. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,qMatrix=phylospec.functions.substitution.lg(baseFrequencies)" "numSites",
  cites whelan2001 jones1992 le2008
  "the empirical amino-acid models WAG, JTT and LG"
  "the tables are PAML's; BEAST's WAG and JTT tables differ (CODEPhylo/phylospec#221)"
  with PhyloLean.Spec.phyloCTMCWAG PhyloLean.Spec.phyloCTMCJTT,
  cites felsenstein1973a felsenstein1981 le2008]
noncomputable def phyloCTMCLG (m : ℕ) :
    PSDistribution (FullTree ι × Simplex 20) (Fin m → ι → Fin 20) :=
  (phyloCTMC m).comap (fun a => (a.1, aaQM lgExchTable 6 a.2))
    (measurable_fst.prodMk ((measurable_aaQM _ _).comp measurable_snd))

/-- **`PhyloCTMC(tree, qMatrix = lg())`**: LG with its own frequencies. -/
@[phylospec "phylospec.distributions.sequence.PhyloCTMC"
  "tree,qMatrix=phylospec.functions.substitution.lg()" "numSites",
  cites felsenstein1973a felsenstein1981 le2008]
noncomputable def phyloCTMCLGModel (m : ℕ) : PSDistribution (FullTree ι) (Fin m → ι → Fin 20) :=
  (phyloCTMC m).comap (fun t => (t, aaModelQM lgExchTable 6 lgFreqTable lgFreq_pos))
    (measurable_id.prodMk measurable_const)

/-- **`PhyloCTMC(tree, wag(baseFrequencies))` is `PhyloCTMC(tree, Q)` with the WAG matrix.** -/
@[phylospec_law phyloCTMCWAG
  r"`PhyloCTMC(tree, qMatrix)` with Whelan and Goldman's (2001) model, PAML's `wag.dat` (the May 2011 version of Goldman's WAG page). The 20 states are the amino acids in the order $A, C, D, E, F, G, H, I, K, L, M, N, P, Q, R, S,
    T, V, W, Y$ (BEAST's; PhyloSpec does not state one); $e_{ij}$ is the table's entry for the pair
    $i \ne j$, read from PAML's order $A, R, N, D, \dots, V$. The exchangeabilities are
    $s_{ij} = e_{ij} \cdot 10^{-7}$, the rate from $i$ to $j$ is $s_{ij} \pi_j / \beta$ with the mean
    rate $\beta = \sum_i \sum_{j \ne i} \pi_i s_{ij} \pi_j$, so one expected substitution per unit
    time, and $\pi$ (`baseFrequencies`, a point of the simplex on the 20 amino acids in that order)
    are the root frequencies. Random: the alignment of $m$ sites; given: the tree and $\pi$. Where
    $\beta = 0$ (at a vertex of the simplex) the matrix is $0$: the unscaled chain started from
    $\pi$ never moves either. The alignment is that of `PhyloCTMC(tree, qMatrix)`."
  r"Counting measure on the alignments, $A^{m \times n}$ with $|A| = 20$."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`); the matrix is one
    (`isRateMatrix_revQ`), with $\pi$ stationary (`revQ_stationary`, as $s$ is symmetric,
    `aaExch_symm`)."]
theorem phyloCTMCWAG_law (m : ℕ) (a : FullTree ι × Simplex 20) :
    (phyloCTMCWAG m).law a = (phyloCTMC m).law (a.1, aaQM wagExchTable 7 a.2) := rfl

/-- **`PhyloCTMC(tree, wag())` is `PhyloCTMC(tree, Q)` with the WAG matrix and frequencies.** -/
@[phylospec_law phyloCTMCWAGModel
  r"`PhyloCTMC(tree, qMatrix)` with Whelan and Goldman's (2001) model, PAML's `wag.dat` (the May 2011 version of Goldman's WAG page), and its own frequencies: those of the table, $f_i$,
    divided by their sum, $\pi_i = f_i / \sum_k f_k$ (PAML's printed frequencies do not sum exactly
    to $1$). The 20 states are the amino acids in the order $A, C, D, E, F, G, H, I, K, L, M, N, P, Q, R, S,
    T, V, W, Y$ (BEAST's; PhyloSpec does not state one); $e_{ij}$ is the table's entry for the pair
    $i \ne j$, read from PAML's order $A, R, N, D, \dots, V$. The exchangeabilities are $s_{ij} = e_{ij} \cdot 10^{-7}$, the rate from $i$
    to $j$ is $s_{ij} \pi_j / \beta$ with the mean rate
    $\beta = \sum_i \sum_{j \ne i} \pi_i s_{ij} \pi_j$, so one expected substitution per unit time,
    and $\pi$ are the root frequencies. Random: the alignment of $m$ sites; given: the tree. The
    alignment is that of `PhyloCTMC(tree, qMatrix)`."
  r"Counting measure on the alignments, $A^{m \times n}$ with $|A| = 20$."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`); the matrix is one
    (`isRateMatrix_revQ`), with $\pi$ stationary (`revQ_stationary`), and $\pi$ is a point of the
    simplex (`sum_aaFreq`: the table's first frequency is positive, `wagFreq_pos`)."]
theorem phyloCTMCWAGModel_law (m : ℕ) (t : FullTree ι) :
    (phyloCTMCWAGModel m).law t
      = (phyloCTMC m).law (t, aaModelQM wagExchTable 7 wagFreqTable wagFreq_pos) := rfl

/-- The WAG rate matrix. -/
@[phylospec_display phyloCTMCWAG]
theorem phyloCTMCWAG_q (π : Fin 20 → ℝ) (i j : Fin 20) :
    revQ (aaExch wagExchTable 7) π i j
      = if i = j then -(∑ k ∈ univ.erase i, aaExch wagExchTable 7 i k * π k)
          / revBeta (aaExch wagExchTable 7) π
        else aaExch wagExchTable 7 i j * π j / revBeta (aaExch wagExchTable 7) π :=
  revQ_apply _ _ _ _

/-- The WAG mean rate. -/
@[phylospec_display phyloCTMCWAG]
theorem phyloCTMCWAG_beta (π : Fin 20 → ℝ) :
    revBeta (aaExch wagExchTable 7) π
      = ∑ i, ∑ j ∈ univ.erase i, π i * aaExch wagExchTable 7 i j * π j :=
  rfl

/-- The WAG exchangeabilities. -/
@[phylospec_display phyloCTMCWAG]
theorem phyloCTMCWAG_exch (i j : Fin 20) :
    aaExch wagExchTable 7 i j = if i = j then 0 else pamlExch wagExchTable i j / 10 ^ 7 :=
  rfl

/-- The WAG rate matrix with the model frequencies. -/
@[phylospec_display phyloCTMCWAGModel]
theorem phyloCTMCWAGModel_q (i j : Fin 20) :
    revQ (aaExch wagExchTable 7) (aaFreq wagFreqTable) i j
      = if i = j then -(∑ k ∈ univ.erase i, aaExch wagExchTable 7 i k * aaFreq wagFreqTable k)
          / revBeta (aaExch wagExchTable 7) (aaFreq wagFreqTable)
        else aaExch wagExchTable 7 i j * aaFreq wagFreqTable j
          / revBeta (aaExch wagExchTable 7) (aaFreq wagFreqTable) :=
  revQ_apply _ _ _ _

/-- The WAG model frequencies. -/
@[phylospec_display phyloCTMCWAGModel]
theorem phyloCTMCWAGModel_freq (i : Fin 20) :
    aaFreq wagFreqTable i = pamlFreq wagFreqTable i / ∑ k, pamlFreq wagFreqTable k :=
  rfl

/-- **`PhyloCTMC(tree, jtt(baseFrequencies))` is `PhyloCTMC(tree, Q)` with the JTT matrix.** -/
@[phylospec_law phyloCTMCJTT
  r"`PhyloCTMC(tree, qMatrix)` with Jones, Taylor and Thornton's (1992) model, PAML's `jones.dat`. The 20 states are the amino acids in the order $A, C, D, E, F, G, H, I, K, L, M, N, P, Q, R, S,
    T, V, W, Y$ (BEAST's; PhyloSpec does not state one); $e_{ij}$ is the table's entry for the pair
    $i \ne j$, read from PAML's order $A, R, N, D, \dots, V$. The exchangeabilities are
    $s_{ij} = e_{ij}$, the rate from $i$ to $j$ is $s_{ij} \pi_j / \beta$ with the mean
    rate $\beta = \sum_i \sum_{j \ne i} \pi_i s_{ij} \pi_j$, so one expected substitution per unit
    time, and $\pi$ (`baseFrequencies`, a point of the simplex on the 20 amino acids in that order)
    are the root frequencies. Random: the alignment of $m$ sites; given: the tree and $\pi$. Where
    $\beta = 0$ (at a vertex of the simplex) the matrix is $0$: the unscaled chain started from
    $\pi$ never moves either. The alignment is that of `PhyloCTMC(tree, qMatrix)`."
  r"Counting measure on the alignments, $A^{m \times n}$ with $|A| = 20$."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`); the matrix is one
    (`isRateMatrix_revQ`), with $\pi$ stationary (`revQ_stationary`, as $s$ is symmetric,
    `aaExch_symm`)."]
theorem phyloCTMCJTT_law (m : ℕ) (a : FullTree ι × Simplex 20) :
    (phyloCTMCJTT m).law a = (phyloCTMC m).law (a.1, aaQM jttExchTable 0 a.2) := rfl

/-- **`PhyloCTMC(tree, jtt())` is `PhyloCTMC(tree, Q)` with the JTT matrix and frequencies.** -/
@[phylospec_law phyloCTMCJTTModel
  r"`PhyloCTMC(tree, qMatrix)` with Jones, Taylor and Thornton's (1992) model, PAML's `jones.dat`, and its own frequencies: those of the table, $f_i$,
    divided by their sum, $\pi_i = f_i / \sum_k f_k$ (PAML's printed frequencies do not sum exactly
    to $1$). The 20 states are the amino acids in the order $A, C, D, E, F, G, H, I, K, L, M, N, P, Q, R, S,
    T, V, W, Y$ (BEAST's; PhyloSpec does not state one); $e_{ij}$ is the table's entry for the pair
    $i \ne j$, read from PAML's order $A, R, N, D, \dots, V$. The exchangeabilities are $s_{ij} = e_{ij}$, the rate from $i$
    to $j$ is $s_{ij} \pi_j / \beta$ with the mean rate
    $\beta = \sum_i \sum_{j \ne i} \pi_i s_{ij} \pi_j$, so one expected substitution per unit time,
    and $\pi$ are the root frequencies. Random: the alignment of $m$ sites; given: the tree. The
    alignment is that of `PhyloCTMC(tree, qMatrix)`."
  r"Counting measure on the alignments, $A^{m \times n}$ with $|A| = 20$."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`); the matrix is one
    (`isRateMatrix_revQ`), with $\pi$ stationary (`revQ_stationary`), and $\pi$ is a point of the
    simplex (`sum_aaFreq`: the table's first frequency is positive, `jttFreq_pos`)."]
theorem phyloCTMCJTTModel_law (m : ℕ) (t : FullTree ι) :
    (phyloCTMCJTTModel m).law t
      = (phyloCTMC m).law (t, aaModelQM jttExchTable 0 jttFreqTable jttFreq_pos) := rfl

/-- The JTT rate matrix. -/
@[phylospec_display phyloCTMCJTT]
theorem phyloCTMCJTT_q (π : Fin 20 → ℝ) (i j : Fin 20) :
    revQ (aaExch jttExchTable 0) π i j
      = if i = j then -(∑ k ∈ univ.erase i, aaExch jttExchTable 0 i k * π k)
          / revBeta (aaExch jttExchTable 0) π
        else aaExch jttExchTable 0 i j * π j / revBeta (aaExch jttExchTable 0) π :=
  revQ_apply _ _ _ _

/-- The JTT mean rate. -/
@[phylospec_display phyloCTMCJTT]
theorem phyloCTMCJTT_beta (π : Fin 20 → ℝ) :
    revBeta (aaExch jttExchTable 0) π
      = ∑ i, ∑ j ∈ univ.erase i, π i * aaExch jttExchTable 0 i j * π j :=
  rfl

/-- The JTT exchangeabilities. -/
@[phylospec_display phyloCTMCJTT]
theorem phyloCTMCJTT_exch (i j : Fin 20) :
    aaExch jttExchTable 0 i j = if i = j then 0 else pamlExch jttExchTable i j := by
  simp only [aaExch, pow_zero, div_one]

/-- The JTT rate matrix with the model frequencies. -/
@[phylospec_display phyloCTMCJTTModel]
theorem phyloCTMCJTTModel_q (i j : Fin 20) :
    revQ (aaExch jttExchTable 0) (aaFreq jttFreqTable) i j
      = if i = j then -(∑ k ∈ univ.erase i, aaExch jttExchTable 0 i k * aaFreq jttFreqTable k)
          / revBeta (aaExch jttExchTable 0) (aaFreq jttFreqTable)
        else aaExch jttExchTable 0 i j * aaFreq jttFreqTable j
          / revBeta (aaExch jttExchTable 0) (aaFreq jttFreqTable) :=
  revQ_apply _ _ _ _

/-- The JTT model frequencies. -/
@[phylospec_display phyloCTMCJTTModel]
theorem phyloCTMCJTTModel_freq (i : Fin 20) :
    aaFreq jttFreqTable i = pamlFreq jttFreqTable i / ∑ k, pamlFreq jttFreqTable k :=
  rfl

/-- **`PhyloCTMC(tree, lg(baseFrequencies))` is `PhyloCTMC(tree, Q)` with the LG matrix.** -/
@[phylospec_law phyloCTMCLG
  r"`PhyloCTMC(tree, qMatrix)` with Le and Gascuel's (2008) model, PAML's `lg.dat`. The 20 states are the amino acids in the order $A, C, D, E, F, G, H, I, K, L, M, N, P, Q, R, S,
    T, V, W, Y$ (BEAST's; PhyloSpec does not state one); $e_{ij}$ is the table's entry for the pair
    $i \ne j$, read from PAML's order $A, R, N, D, \dots, V$. The exchangeabilities are
    $s_{ij} = e_{ij} \cdot 10^{-6}$, the rate from $i$ to $j$ is $s_{ij} \pi_j / \beta$ with the mean
    rate $\beta = \sum_i \sum_{j \ne i} \pi_i s_{ij} \pi_j$, so one expected substitution per unit
    time, and $\pi$ (`baseFrequencies`, a point of the simplex on the 20 amino acids in that order)
    are the root frequencies. Random: the alignment of $m$ sites; given: the tree and $\pi$. Where
    $\beta = 0$ (at a vertex of the simplex) the matrix is $0$: the unscaled chain started from
    $\pi$ never moves either. The alignment is that of `PhyloCTMC(tree, qMatrix)`."
  r"Counting measure on the alignments, $A^{m \times n}$ with $|A| = 20$."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`); the matrix is one
    (`isRateMatrix_revQ`), with $\pi$ stationary (`revQ_stationary`, as $s$ is symmetric,
    `aaExch_symm`)."]
theorem phyloCTMCLG_law (m : ℕ) (a : FullTree ι × Simplex 20) :
    (phyloCTMCLG m).law a = (phyloCTMC m).law (a.1, aaQM lgExchTable 6 a.2) := rfl

/-- **`PhyloCTMC(tree, lg())` is `PhyloCTMC(tree, Q)` with the LG matrix and frequencies.** -/
@[phylospec_law phyloCTMCLGModel
  r"`PhyloCTMC(tree, qMatrix)` with Le and Gascuel's (2008) model, PAML's `lg.dat`, and its own frequencies: those of the table, $f_i$,
    divided by their sum, $\pi_i = f_i / \sum_k f_k$ (PAML's printed frequencies do not sum exactly
    to $1$). The 20 states are the amino acids in the order $A, C, D, E, F, G, H, I, K, L, M, N, P, Q, R, S,
    T, V, W, Y$ (BEAST's; PhyloSpec does not state one); $e_{ij}$ is the table's entry for the pair
    $i \ne j$, read from PAML's order $A, R, N, D, \dots, V$. The exchangeabilities are $s_{ij} = e_{ij} \cdot 10^{-6}$, the rate from $i$
    to $j$ is $s_{ij} \pi_j / \beta$ with the mean rate
    $\beta = \sum_i \sum_{j \ne i} \pi_i s_{ij} \pi_j$, so one expected substitution per unit time,
    and $\pi$ are the root frequencies. Random: the alignment of $m$ sites; given: the tree. The
    alignment is that of `PhyloCTMC(tree, qMatrix)`."
  r"Counting measure on the alignments, $A^{m \times n}$ with $|A| = 20$."
  r"None: `PhyloCTMC`'s likelihoods sum to $1$ for any Q-matrix (`sum_seqLik`); the matrix is one
    (`isRateMatrix_revQ`), with $\pi$ stationary (`revQ_stationary`), and $\pi$ is a point of the
    simplex (`sum_aaFreq`: the table's first frequency is positive, `lgFreq_pos`)."]
theorem phyloCTMCLGModel_law (m : ℕ) (t : FullTree ι) :
    (phyloCTMCLGModel m).law t
      = (phyloCTMC m).law (t, aaModelQM lgExchTable 6 lgFreqTable lgFreq_pos) := rfl

/-- The LG rate matrix. -/
@[phylospec_display phyloCTMCLG]
theorem phyloCTMCLG_q (π : Fin 20 → ℝ) (i j : Fin 20) :
    revQ (aaExch lgExchTable 6) π i j
      = if i = j then -(∑ k ∈ univ.erase i, aaExch lgExchTable 6 i k * π k)
          / revBeta (aaExch lgExchTable 6) π
        else aaExch lgExchTable 6 i j * π j / revBeta (aaExch lgExchTable 6) π :=
  revQ_apply _ _ _ _

/-- The LG mean rate. -/
@[phylospec_display phyloCTMCLG]
theorem phyloCTMCLG_beta (π : Fin 20 → ℝ) :
    revBeta (aaExch lgExchTable 6) π
      = ∑ i, ∑ j ∈ univ.erase i, π i * aaExch lgExchTable 6 i j * π j :=
  rfl

/-- The LG exchangeabilities. -/
@[phylospec_display phyloCTMCLG]
theorem phyloCTMCLG_exch (i j : Fin 20) :
    aaExch lgExchTable 6 i j = if i = j then 0 else pamlExch lgExchTable i j / 10 ^ 6 :=
  rfl

/-- The LG rate matrix with the model frequencies. -/
@[phylospec_display phyloCTMCLGModel]
theorem phyloCTMCLGModel_q (i j : Fin 20) :
    revQ (aaExch lgExchTable 6) (aaFreq lgFreqTable) i j
      = if i = j then -(∑ k ∈ univ.erase i, aaExch lgExchTable 6 i k * aaFreq lgFreqTable k)
          / revBeta (aaExch lgExchTable 6) (aaFreq lgFreqTable)
        else aaExch lgExchTable 6 i j * aaFreq lgFreqTable j
          / revBeta (aaExch lgExchTable 6) (aaFreq lgFreqTable) :=
  revQ_apply _ _ _ _

/-- The LG model frequencies. -/
@[phylospec_display phyloCTMCLGModel]
theorem phyloCTMCLGModel_freq (i : Fin 20) :
    aaFreq lgFreqTable i = pamlFreq lgFreqTable i / ∑ k, pamlFreq lgFreqTable k :=
  rfl

end Binding

end PhyloLean.Spec
