import PhyloLean.BirthDeath.Forward.FossilAgesChain

/-!
# The chain of the simulator of the fossilized birth-death tree given the root age

As `FossilAgesChain`, with the root at `R` in place of the origin at `T`: after the last fossil
the lineages bifurcate down to two, which join at `R`. The table `agesBackRoot` has the same
recursion over the fossils, started from `W(j, 2, u(R) - x)`, the bifurcation at the root being of
the one pair left.

| Object | Meaning |
|---|---|
| `agesBackRoot uR L x j` | the total weight of the ways from `j` lineages at the time `x`, with the fossil ages `L` left, to two lineages at the root |
| `agesPathProbRoot`, `agesPathWeightRoot` | the probability density of a path given the root age, and the weight of its tree without the `2` of the root |
| `AgesPathFitsRoot P j` | the numbers of lineages of a path fit, with at least two after the last fossil |

| Theorem | Statement |
|---|---|
| `agesBackRoot_eq` | `2 G_L(x, j) = (Ψ_L[E_j^x])''(uR)` |
| `fbdRootAgesNorm_eq_agesBackRoot` | **`Z_R(d) = (4 ρ)^m · 2 G(0, m) / 2^{n-1}`** |
| `agesBackRoot_nonneg`, `agesBackRoot_pos`, `agesBackRoot_present_pos` | the weights are nonnegative, positive where two lineages can be reached, and positive at the present |
| `agesPathProbRoot_eq_weight` | **the probability density of a path given the root age is the weight of its tree over `G`** |
| `agesPathWeightRoot_eq`, `agesPathFitsRoot_of_append` | the weight is half that of `agesPathWeight`; a path that fits with the root age put last as a fossil fits given the root age |
-/

open MeasureTheory Polynomial
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

variable {lam mu psi rho r : ℝ}

variable (lam mu psi rho r) in
/-- `G`: the total weight of the ways from `j` lineages at the time `x`, with the fossil ages `L`
left, youngest first, to one lineage at the time `uR` of the origin. The sum is over `l = i + 1`
lineages just younger than the fossil. -/
noncomputable def agesBackRoot (uR : ℝ) : List ℝ → ℝ → ℕ → ℝ
  | [], x, j => agesW j 2 (uR - x)
  | s :: L, x, j =>
      ∑ i ∈ Finset.range j, agesW j (i + 1) (agesU lam mu psi rho s - x) *
        (saTip lam mu psi rho r s * agesBackRoot uR L (agesU lam mu psi rho s) (i + 2)
          + psi * (1 - r) * (i + 1 : ℕ) * agesBackRoot uR L (agesU lam mu psi rho s) (i + 1))


theorem agesBackRoot_cons (uR s : ℝ) (L : List ℝ) (x : ℝ) (j : ℕ) :
    agesBackRoot lam mu psi rho r uR (s :: L) x j
      = ∑ i ∈ Finset.range j, agesW j (i + 1) (agesU lam mu psi rho s - x) *
          (saTip lam mu psi rho r s * agesBackRoot lam mu psi rho r uR L (agesU lam mu psi rho s) (i + 2)
            + psi * (1 - r) * (i + 1 : ℕ)
              * agesBackRoot lam mu psi rho r uR L (agesU lam mu psi rho s) (i + 1)) := rfl


/-- **The weights are nonnegative**: from an age `a ≥ 0`, with the fossil ages left in increasing
order below the origin. -/
theorem agesBackRoot_nonneg (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    {T : ℝ} (L : List ℝ) {a : ℝ} (ha : 0 ≤ a) (h : AgesOrdered T L a) (j : ℕ) :
    0 ≤ agesBackRoot lam mu psi rho r (agesU lam mu psi rho T) L (agesU lam mu psi rho a) j := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  induction L generalizing a j with
  | nil =>
    exact agesW_nonneg _ _ (sub_nonneg.2 (agesU_mono hl hc1 hc2 ha h))
  | cons s L ih =>
    obtain ⟨has, hL⟩ := h
    have hs : 0 ≤ s := ha.trans has
    rw [agesBackRoot_cons]
    refine Finset.sum_nonneg fun i _ => mul_nonneg
      (agesW_nonneg _ _ (sub_nonneg.2 (agesU_mono hl hc1 hc2 ha has))) (add_nonneg ?_ ?_)
    · exact mul_nonneg (saTip_nonneg hp hl hpsi hs) (ih hs hL _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg hpsi.le (sub_nonneg.2 hp.r_le_one))
        (Nat.cast_nonneg _)) (ih hs hL _)


variable (lam mu psi rho r) in
/-- The weight of what follows the fossil at the age `s` reached with `i + 1` lineages: a tip, to
`i + 2` lineages, or a sampled ancestor on one of the `i + 1`. -/
noncomputable def agesNextRoot (uR s : ℝ) (L : List ℝ) (i : ℕ) : ℝ :=
  saTip lam mu psi rho r s * agesBackRoot lam mu psi rho r uR L (agesU lam mu psi rho s) (i + 2)
    + psi * (1 - r) * (i + 1 : ℕ)
      * agesBackRoot lam mu psi rho r uR L (agesU lam mu psi rho s) (i + 1)

variable (lam mu psi rho r) in
/-- **The probability density of a path of the simulator**, from `j` lineages at the time `x`. A
path lists, for each fossil in order of age, its age `s`, the number `i + 1` of lineages just
younger than it, and whether it is a sampled ancestor. Its density, in the time `u` of the
bifurcations, is the product of the probabilities of the choices:

* `i + 1` lineages, with probability `W(j, i + 1, δ) next / G`;
* the `j - i - 1` bifurcations at given times in increasing order, uniform on the interval, with
  density `(j - i - 1)! / δ^{j-i-1}`, each of a given pair, uniform, with probability `1 / C(c, 2)`;
* the fossil a tip, with probability `w(s) G(i + 2) / next`, or a sampled ancestor, with
  probability `ψ (1 - r) (i + 1) G(i + 1) / next`, on a given lineage, uniform;

and after the last fossil the `j - 1` bifurcations to the origin. -/
noncomputable def agesPathProbRoot (uR : ℝ) : List (ℝ × ℕ × Bool) → ℝ → ℕ → ℝ
  | [], x, j => (j - 2).factorial / (uR - x) ^ (j - 2) / agesPairs j 2
  | (s, i, b) :: P, x, j =>
      agesW j (i + 1) (agesU lam mu psi rho s - x)
          * agesNextRoot lam mu psi rho r uR s (P.map Prod.fst) i
          / agesBackRoot lam mu psi rho r uR (s :: P.map Prod.fst) x j
        * ((j - (i + 1)).factorial / (agesU lam mu psi rho s - x) ^ (j - (i + 1))
            / agesPairs j (i + 1))
        * (if b then
            psi * (1 - r) * (i + 1 : ℕ)
                * agesBackRoot lam mu psi rho r uR (P.map Prod.fst) (agesU lam mu psi rho s) (i + 1)
                / agesNextRoot lam mu psi rho r uR s (P.map Prod.fst) i * (1 / (i + 1 : ℕ))
          else
            saTip lam mu psi rho r s
                * agesBackRoot lam mu psi rho r uR (P.map Prod.fst) (agesU lam mu psi rho s) (i + 2)
                / agesNextRoot lam mu psi rho r uR s (P.map Prod.fst) i)
        * agesPathProbRoot uR P (agesU lam mu psi rho s) (if b then i + 1 else i + 2)

variable (lam mu psi rho r) in
/-- **The weight of the tree a path builds**: `2` for each bifurcation, `ψ (1 - r)` for each
sampled ancestor and `w(s)` for each fossil tip. -/
noncomputable def agesPathWeightRoot : List (ℝ × ℕ × Bool) → ℕ → ℝ
  | [], j => 2 ^ (j - 2)
  | (s, i, b) :: P, j =>
      2 ^ (j - (i + 1)) * (if b then psi * (1 - r) else saTip lam mu psi rho r s)
        * agesPathWeightRoot P (if b then i + 1 else i + 2)

variable (lam mu psi rho r) in
/-- A path the simulator can take from `j` lineages at the time `x`: no more lineages after the
bifurcations than before, the times of the fossils apart, and the weights it divides by not zero. -/
def AgesPathOKRoot (uR : ℝ) : List (ℝ × ℕ × Bool) → ℝ → ℕ → Prop
  | [], x, j => 2 ≤ j ∧ uR - x ≠ 0
  | (s, i, b) :: P, x, j =>
      i < j ∧ agesU lam mu psi rho s - x ≠ 0
        ∧ agesNextRoot lam mu psi rho r uR s (P.map Prod.fst) i ≠ 0
        ∧ agesBackRoot lam mu psi rho r uR (P.map Prod.fst) (agesU lam mu psi rho s)
            (if b then i + 1 else i + 2) ≠ 0
        ∧ AgesPathOKRoot uR P (agesU lam mu psi rho s) (if b then i + 1 else i + 2)

/-- **The probability density of a path is the weight of its tree over `G`**: the probabilities
of the choices telescope. -/
theorem agesPathProbRoot_eq (uR : ℝ) : ∀ (P : List (ℝ × ℕ × Bool)) (x : ℝ) (j : ℕ),
    AgesPathOKRoot lam mu psi rho r uR P x j →
    agesPathProbRoot lam mu psi rho r uR P x j
      = agesPathWeightRoot lam mu psi rho r P j
        / agesBackRoot lam mu psi rho r uR (P.map Prod.fst) x j
  | [], x, j, h => by
    obtain ⟨hj, hδ⟩ := h
    obtain ⟨k, rfl⟩ : ∃ k, j = 1 + 1 + k := ⟨j - 2, by omega⟩
    have hW := agesW_mul_factorial 1 (uR - x) k
    have hpp := agesPairs_pos (j := 1 + 1 + k) (l := 1 + 1) (by omega)
    have hk : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have e : 1 + 1 + k - 2 = k := by omega
    simp only [agesPathProbRoot, agesPathWeightRoot, List.map_nil, agesBackRoot, e]
    have hWv : agesW (1 + 1 + k) (1 + 1) (uR - x)
        = (uR - x) ^ k * 2 ^ k * agesPairs (1 + 1 + k) (1 + 1) / k.factorial := by
      rw [eq_div_iff hk]; exact hW
    rw [show agesW (1 + 1 + k) 2 (uR - x) = agesW (1 + 1 + k) (1 + 1) (uR - x) from rfl, hWv]
    have hδk : (uR - x) ^ k ≠ 0 := pow_ne_zero _ hδ
    rw [show agesPairs (1 + 1 + k) 2 = agesPairs (1 + 1 + k) (1 + 1) from rfl]
    field_simp
  | (s, i, b) :: P, x, j, h => by
    obtain ⟨hij, hδ, hN, hG', hP⟩ := h
    obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - (i + 1), by omega⟩
    have ih := agesPathProbRoot_eq uR P (agesU lam mu psi rho s) (if b then i + 1 else i + 2) hP
    have hW := agesW_mul_factorial i (agesU lam mu psi rho s - x) k
    have hpp := agesPairs_pos (j := i + 1 + k) (l := i + 1) (by omega)
    have e : i + 1 + k - (i + 1) = k := by omega
    have hδk : (agesU lam mu psi rho s - x) ^ k ≠ 0 := pow_ne_zero _ hδ
    have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [agesPathProbRoot, agesPathWeightRoot, List.map_cons, e]
    rw [ih]
    set W := agesW (i + 1 + k) (i + 1) (agesU lam mu psi rho s - x)
    set N := agesNextRoot lam mu psi rho r uR s (P.map Prod.fst) i
    set Gc := agesBackRoot lam mu psi rho r uR (s :: P.map Prod.fst) x (i + 1 + k)
    set wt := agesPathWeightRoot lam mu psi rho r P (if b then i + 1 else i + 2)
    set pr := agesPairs (i + 1 + k) (i + 1)
    set δ := agesU lam mu psi rho s - x
    have hW2 : W * ((k.factorial : ℝ) / δ ^ k / pr) = 2 ^ k := by
      have : W * (k.factorial : ℝ) = δ ^ k * 2 ^ k * pr := hW
      field_simp
      linarith
    by_cases hGc : Gc = 0
    · simp [hGc]
    · cases b with
      | true =>
        simp only [ite_true] at hG' ⊢
        set G1 := agesBackRoot lam mu psi rho r uR (P.map Prod.fst) (agesU lam mu psi rho s) (i + 1)
        have : W * N / Gc * ((k.factorial : ℝ) / δ ^ k / pr)
              * (psi * (1 - r) * ((i + 1 : ℕ) : ℝ) * G1 / N * (1 / ((i + 1 : ℕ) : ℝ))) * (wt / G1)
            = W * ((k.factorial : ℝ) / δ ^ k / pr) * (psi * (1 - r)) * wt / Gc := by
          field_simp
        rw [this, hW2]
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hG' ⊢
        set G2 := agesBackRoot lam mu psi rho r uR (P.map Prod.fst) (agesU lam mu psi rho s) (i + 2)
        have : W * N / Gc * ((k.factorial : ℝ) / δ ^ k / pr)
              * (saTip lam mu psi rho r s * G2 / N) * (wt / G2)
            = W * ((k.factorial : ℝ) / δ ^ k / pr) * saTip lam mu psi rho r s * wt / Gc := by
          field_simp
        rw [this, hW2]


theorem agesOrdered_of_agesStrict {T : ℝ} : ∀ (L : List ℝ) {a : ℝ}, AgesStrict T L a →
    AgesOrdered T L a
  | [], _, h => le_of_lt h
  | _ :: L, _, h => ⟨h.1.le, agesOrdered_of_agesStrict L h.2⟩

/-- **The weights are positive** from at least one lineage, for `λ, ψ, ρ > 0` with `ρ < 1` or
`μ + r ψ > 0`, the fossil ages left in strictly increasing order below the origin. -/
theorem agesBackRoot_pos (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {T : ℝ} (L : List ℝ) {a : ℝ}
    (ha : 0 ≤ a) (h : AgesStrict T L a) {j : ℕ} (hj : 1 ≤ j) (hj2 : L = [] → 2 ≤ j) :
    0 < agesBackRoot lam mu psi rho r (agesU lam mu psi rho T) L (agesU lam mu psi rho a) j := by
  have hc1 := bdsC1_pos (mu := mu) hl hpsi
  have hc2 := bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg
  induction L generalizing a j with
  | nil =>
    have hδ : 0 < agesU lam mu psi rho T - agesU lam mu psi rho a :=
      sub_pos.2 (agesU_lt hl hc1 hc2 ha h)
    have hj' := hj2 rfl
    have hch : (0 : ℝ) < ((j - 1).choose (2 - 1) : ℕ) := by
      have : 0 < (j - 1).choose (2 - 1) := Nat.choose_pos (by omega)
      exact_mod_cast this
    show 0 < agesW j 2 _
    unfold agesW
    exact mul_pos (div_pos (mul_pos (by positivity) hch) (by positivity)) (pow_pos hδ _)
  | cons s L ih =>
    obtain ⟨has, hL⟩ := h
    have hs : 0 ≤ s := ha.trans has.le
    have hδ : 0 ≤ agesU lam mu psi rho s - agesU lam mu psi rho a :=
      sub_nonneg.2 (agesU_lt hl hc1 hc2 ha has).le
    have hw : 0 < saTip lam mu psi rho r s := saTip_pos_of_corner hp hl hpsi hrho hc hs
    have ha' : 0 ≤ psi * (1 - r) := mul_nonneg hpsi.le (sub_nonneg.2 hp.r_le_one)
    have hterm : ∀ i : ℕ, 0 < saTip lam mu psi rho r s
          * agesBackRoot lam mu psi rho r (agesU lam mu psi rho T) L (agesU lam mu psi rho s) (i + 2)
        + psi * (1 - r) * (i + 1 : ℕ)
          * agesBackRoot lam mu psi rho r (agesU lam mu psi rho T) L (agesU lam mu psi rho s) (i + 1) :=
      fun i => add_pos_of_pos_of_nonneg (mul_pos hw (ih hs hL (by omega) (fun _ => by omega)))
        (mul_nonneg (mul_nonneg ha' (Nat.cast_nonneg _))
          (agesBackRoot_nonneg hp hl hpsi L hs (agesOrdered_of_agesStrict L hL) _))
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [agesBackRoot_cons]
    refine Finset.sum_pos' (fun i _ => mul_nonneg (agesW_nonneg _ _ hδ) (hterm i).le)
      ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), ?_⟩
    rw [agesW_self, one_mul]
    exact hterm n

/-- The numbers of lineages of a path fit: after the bifurcations there are no more lineages than
before, and at least one. -/
def AgesPathFitsRoot : List (ℝ × ℕ × Bool) → ℕ → Prop
  | [], j => 2 ≤ j
  | (_, i, b) :: P, j => i < j ∧ AgesPathFitsRoot P (if b then i + 1 else i + 2)

theorem agesPathOKRoot_of (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {T : ℝ} :
    ∀ (P : List (ℝ × ℕ × Bool)) {a : ℝ} {j : ℕ}, 0 ≤ a → AgesStrict T (P.map Prod.fst) a →
      AgesPathFitsRoot P j →
      AgesPathOKRoot lam mu psi rho r (agesU lam mu psi rho T) P (agesU lam mu psi rho a) j
  | [], a, j, ha, h, hf =>
    ⟨hf, (sub_pos.2 (agesU_lt hl (bdsC1_pos (mu := mu) hl hpsi)
      (bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg) ha h)).ne'⟩
  | (s, i, b) :: P, a, j, ha, h, hf => by
    obtain ⟨has, hL⟩ := h
    obtain ⟨hij, hfP⟩ := hf
    have hs : 0 ≤ s := ha.trans has.le
    have hw : 0 < saTip lam mu psi rho r s := saTip_pos_of_corner hp hl hpsi hrho hc hs
    have ha' : 0 ≤ psi * (1 - r) := mul_nonneg hpsi.le (sub_nonneg.2 hp.r_le_one)
    have hG : ∀ n : ℕ, 1 ≤ n → (P.map Prod.fst = [] → 2 ≤ n) →
        0 < agesBackRoot lam mu psi rho r (agesU lam mu psi rho T)
          (P.map Prod.fst) (agesU lam mu psi rho s) n :=
      fun n hn hn2 => agesBackRoot_pos hp hl hpsi hrho hc _ hs hL hn hn2
    have hfin : P.map Prod.fst = [] → 2 ≤ (if b then i + 1 else i + 2) := by
      intro hP
      have : P = [] := List.map_eq_nil_iff.1 hP
      subst this
      exact hfP
    refine ⟨hij, (sub_pos.2 (agesU_lt hl (bdsC1_pos (mu := mu) hl hpsi)
      (bdsC2_gt (mu := mu) hl hpsi hp.rho_nonneg) ha has)).ne', ?_, ?_,
      agesPathOKRoot_of hp hl hpsi hrho hc P hs hL hfP⟩
    · exact (add_pos_of_pos_of_nonneg (mul_pos hw (hG _ (by omega) (fun _ => by omega)))
        (mul_nonneg (mul_nonneg ha' (Nat.cast_nonneg _))
          (agesBackRoot_nonneg hp hl hpsi _ hs (agesOrdered_of_agesStrict _ hL) _))).ne'
    · exact (hG _ (by split_ifs <;> omega) hfin).ne'

/-- **The probability density of a path of the simulator is the weight of the tree it builds over
`G`**, for `λ, ψ, ρ > 0` with `ρ < 1` or `μ + r ψ > 0`, from the age `a ≥ 0`, the fossil ages in
strictly increasing order below the origin: from the present, `2^b (ψ (1 - r))^{|A|} ∏ w(s) /
G(0, m)` with `b` bifurcations, the sampled ancestors `A` and the product over the fossil tips. -/
theorem agesPathProbRoot_eq_weight (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi) {T : ℝ} (P : List (ℝ × ℕ × Bool))
    {a : ℝ} {j : ℕ} (ha : 0 ≤ a) (h : AgesStrict T (P.map Prod.fst) a) (hf : AgesPathFitsRoot P j) :
    agesPathProbRoot lam mu psi rho r (agesU lam mu psi rho T) P (agesU lam mu psi rho a) j
      = agesPathWeightRoot lam mu psi rho r P j
        / agesBackRoot lam mu psi rho r (agesU lam mu psi rho T) (P.map Prod.fst)
            (agesU lam mu psi rho a) j :=
  agesPathProbRoot_eq _ P _ j (agesPathOKRoot_of hp hl hpsi hrho hc P ha h hf)


/-! ### The table given the root age is the normaliser -/

/-- **`G` given the root age is the recursion started from the state of `j` lineages**:
`2 G_L(x, j) = (Ψ_L[E_j^x])''(uR)`, the `2` the weight of the bifurcation at the root. -/
theorem agesBackRoot_eq (uR : ℝ) (L : List ℝ) (x : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    2 * agesBackRoot lam mu psi rho r uR L x j
      = (derivative (derivative (agesFold lam mu psi rho r L (agesE x j)))).eval uR := by
  induction L generalizing x j with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    cases n with
    | zero => simp [agesBackRoot, agesFold, agesE, agesW]
    | succ m =>
      simp [agesBackRoot, agesFold, agesE, agesW, derivative_X_sub_C_pow, Nat.factorial_succ]
      ring
  | cons s L ih =>
    have hfold : agesFold lam mu psi rho r (s :: L) (agesE x j)
        = agesFold lam mu psi rho r L (agesStep lam mu psi rho r s (agesE x j)) := rfl
    rw [hfold, agesStep_agesE s x hj, agesFold_sum, derivative_sum, derivative_sum,
      eval_finsetSum, agesBackRoot_cons, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [agesFold_C_mul, agesFold_add, agesFold_C_mul, agesFold_C_mul]
    simp only [derivative_C_mul, derivative_add, eval_mul, eval_add, eval_C]
    rw [← ih _ (by omega : 1 ≤ i + 2), ← ih _ (by omega : 1 ≤ i + 1)]
    ring

/-- `Ψ''(uR) = (4 ρ)^m · 2 G(0, m)`, for `m ≥ 1` extant taxa. -/
theorem derivative2_agesPoly_eval_eq_agesBackRoot (uR : ℝ) (L : List ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (derivative (derivative (agesPoly lam mu psi rho r m L))).eval uR
      = (4 * rho) ^ m * (2 * agesBackRoot lam mu psi rho r uR L 0 m) := by
  have h0 : (C (((m - 1).factorial : ℝ) * (4 * rho) ^ m) * X ^ m : ℝ[X])
      = C ((4 * rho) ^ m) * agesE 0 m := by
    simp only [agesE, C_0, sub_zero, map_mul]; ring
  rw [agesBackRoot_eq uR L 0 hm]
  unfold agesPoly
  rw [h0]
  change (derivative (derivative
    (agesFold lam mu psi rho r L (C ((4 * rho) ^ m) * agesE 0 m)))).eval uR = _
  rw [agesFold_C_mul, derivative_C_mul, derivative_C_mul, eval_mul, eval_C]

section Labelled

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The normaliser given the root age is the table at the present**:
`Z_R(d) = (4 ρ)^m · 2 G(0, m) / 2^{n-1}`. -/
theorem fbdRootAgesNorm_eq_agesBackRoot (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdR : ∀ i, d i < R) (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    fbdRootAgesNorm lam mu psi rho r R d
      = ENNReal.ofReal ((4 * rho) ^ extantNum d
          * (2 * agesBackRoot lam mu psi rho r (agesU lam mu psi rho R) (fossilAges d) 0
              (extantNum d)) / 2 ^ (Fintype.card ι - 1)) := by
  rw [fbdRootAgesNorm_eq_rec hp hl hpsi hn hd0 hdR hinj hm, fbdRootAgesRec,
    derivative2_agesPoly_eval_eq_agesBackRoot _ _ hm]

/-- **The weight at the present given the root age is positive**. -/
theorem agesBackRoot_present_pos (hp : BdsrParams lam mu psi rho r) (hl : 0 < lam)
    (hpsi : 0 < psi) (hrho : 0 < rho) (hc : rho < 1 ∨ 0 < mu + r * psi)
    (hn : 2 ≤ Fintype.card ι) {R : ℝ} {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < R)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    0 < agesBackRoot lam mu psi rho r (agesU lam mu psi rho R) (fossilAges d) 0 (extantNum d) := by
  have hpos := fbdRootAgesNorm_pos hp hl hpsi hrho hc hd0 hdR
  rw [fbdRootAgesNorm_eq_agesBackRoot hp hl hpsi hn hd0 hdR hinj hm, ENNReal.ofReal_pos] at hpos
  by_contra hneg
  rw [not_lt] at hneg
  have h4 : 0 ≤ (4 * rho) ^ extantNum d := by positivity
  have : (4 * rho) ^ extantNum d
      * (2 * agesBackRoot lam mu psi rho r (agesU lam mu psi rho R) (fossilAges d) 0
          (extantNum d)) / 2 ^ (Fintype.card ι - 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos h4 (by linarith)) (by positivity)
  linarith

end Labelled

/-- A path whose numbers of lineages fit with the root age put last as a fossil has, after its
last fossil, at least the two lineages that join at the root. -/
theorem agesPathFitsRoot_of_append (R : ℝ) {c : ℕ} (hc : 1 ≤ c) (b : Bool) :
    ∀ (P : List (ℝ × ℕ × Bool)) (j : ℕ),
    AgesPathFits (P ++ [(R, c, b)]) j → AgesPathFitsRoot P j
  | [], j, h => by have : c < j := h.1; show 2 ≤ j; omega
  | (_, _, _) :: P, _, h => ⟨h.1, agesPathFitsRoot_of_append R hc b P _ h.2⟩

/-- The weight given the root age leaves out the `2` of the bifurcation at the root. -/
theorem agesPathWeightRoot_eq : ∀ (P : List (ℝ × ℕ × Bool)) (j : ℕ), AgesPathFitsRoot P j →
    2 * agesPathWeightRoot lam mu psi rho r P j = agesPathWeight lam mu psi rho r P j
  | [], j, h => by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by have : 2 ≤ j := h; omega⟩
    simp only [agesPathWeightRoot, agesPathWeight, Nat.add_sub_cancel,
      show k + 2 - 1 = k + 1 by omega, pow_succ]
    ring
  | (_, _, _) :: P, _, h => by
    have ih := agesPathWeightRoot_eq P _ h.2
    simp only [agesPathWeightRoot, agesPathWeight]
    rw [← ih]; ring

theorem agesPathFits_of_root : ∀ (P : List (ℝ × ℕ × Bool)) (j : ℕ), AgesPathFitsRoot P j →
    AgesPathFits P j
  | [], j, h => by have h2 : 2 ≤ j := h; show 1 ≤ j; omega
  | (_, _, _) :: P, _, h => ⟨h.1, agesPathFits_of_root P _ h.2⟩

end PhyloLean
