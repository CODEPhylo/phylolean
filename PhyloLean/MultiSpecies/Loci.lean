import PhyloLean.Cites
import PhyloLean.MultiSpecies.Model
import PhyloLean.Substitution.Posterior

/-!
# Several loci

The genes of `m` loci evolve on one species tree. Each locus has its own gene tips `ι l`, assigned to
the species by `a l`, and its own sampling heights; given the species tree, the genealogies of the
loci are independent, each with the law of the multispecies coalescent. With an alignment at each
locus and Felsenstein's likelihood on each gene tree, the likelihood of all the data is the product
over the loci, and so is the evidence, and the posterior of the gene trees is the product of the
posteriors of the loci: given the species tree, the loci stay independent a posteriori.

| Object | Meaning |
|---|---|
| `SpeciesTree.genes a t` | the species tree `t` with each species carrying the gene tips `a` assigns to it |
| `mscLoci t a s` | the joint law of the genealogies of the loci: the product of the multispecies coalescents |
| `lociLik Q π x G` | `∏_l seqLik (Q l) (π l) (x l) (G l)`: the likelihood of the alignments of all the loci |

| Theorem | Statement |
|---|---|
| `lintegral_pi_prod_dep` | the integral of a product of functions of the coordinates against a product measure is the product of the integrals |
| `evidence_pi`, `posterior_pi` | for independent parameters with a likelihood that is a product, the evidence and the posterior are products |
| `lintegral_mscLoci_prod` | **the genealogies of the loci are independent given the species tree** |
| `evidence_mscLoci` | **the evidence of all the loci is the product of the evidences of the loci** |
| `posterior_mscLoci` | **the posterior of the gene trees of all the loci is the product of the posteriors of the loci** |
-/

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PhyloLean

/-! ### Products over the loci -/

/-- **The integral of a product of functions of the coordinates against a product measure is the
product of the integrals**, for coordinates of different types. -/
theorem lintegral_pi_prod_dep : ∀ (n : ℕ) {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)] (f : ∀ i, X i → ℝ≥0∞),
    (∀ i, Measurable (f i)) →
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi ν = ∏ i, ∫⁻ y, f i y ∂ν i
  | 0, X, _, ν, _, f, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    rw [Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty]
  | n + 1, X, _, ν, _, f, hf => by
    have hG : Measurable fun p : X 0 × (∀ j : Fin n, X (Fin.succAbove 0 j)) =>
        f 0 p.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j) :=
      ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod _ fun j _ => (hf _).comp ((measurable_pi_apply j).comp
          measurable_snd))
    have e1 : ∀ x : ∀ i, X i, ∏ i, f i (x i)
        = (fun p : X 0 × (∀ j : Fin n, X (Fin.succAbove 0 j)) =>
            f 0 p.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j))
          (MeasurableEquiv.piFinSuccAbove X 0 x) := fun x =>
      Fin.prod_univ_succAbove (fun i => f i (x i)) 0
    have hg : Measurable fun y : ∀ j : Fin n, X (Fin.succAbove 0 j) =>
        ∏ j, f (Fin.succAbove 0 j) (y j) :=
      Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
    simp_rw [e1]
    rw [(measurePreserving_piFinSuccAbove ν 0).lintegral_comp hG,
      lintegral_prod_mul (f := f 0) (g := fun y : ∀ j : Fin n, X (Fin.succAbove 0 j) =>
        ∏ j, f (Fin.succAbove 0 j) (y j)) (hf 0).aemeasurable hg.aemeasurable,
      lintegral_pi_prod_dep n (fun j => ν (Fin.succAbove 0 j)) (fun j => f (Fin.succAbove 0 j))
        fun j => hf _,
      Fin.prod_univ_succAbove (fun i => ∫⁻ y, f i y ∂ν i) 0]

section Bayes

variable {m : ℕ} {X : Fin m → Type*} [∀ l, MeasurableSpace (X l)]
  {D : Fin m → Type*} [∀ l, Fintype (D l)] [∀ l, MeasurableSpace (D l)]
  [∀ l, MeasurableSingletonClass (D l)]

/-- **The evidence of independent parts with a product likelihood is the product of the
evidences.** -/
theorem evidence_pi (μ : ∀ l, Measure (X l)) [∀ l, SigmaFinite (μ l)]
    (lik : ∀ l, D l → X l → ℝ≥0∞) (hlik : ∀ l y, Measurable (lik l y)) (x : ∀ l, D l) :
    evidence (Measure.pi μ) (fun y G => ∏ l, lik l (y l) (G l)) x
      = ∏ l, evidence (μ l) (lik l) (x l) := by
  unfold evidence
  exact lintegral_pi_prod_dep m μ (fun l => lik l (x l)) fun l => hlik l (x l)

/-- **The posterior of independent parts with a product likelihood is the product of the
posteriors**: the parts stay independent given the data. -/
theorem posterior_pi (μ : ∀ l, Measure (X l)) [∀ l, SigmaFinite (μ l)]
    (lik : ∀ l, D l → X l → ℝ≥0∞) (hlik : ∀ l y, Measurable (lik l y)) (x : ∀ l, D l)
    (h0 : ∀ l, evidence (μ l) (lik l) (x l) ≠ 0) (htop : ∀ l, evidence (μ l) (lik l) (x l) ≠ ∞) :
    posterior (Measure.pi μ) (fun y G => ∏ l, lik l (y l) (G l)) x
      = Measure.pi fun l => posterior (μ l) (lik l) (x l) := by
  have : ∀ l, IsProbabilityMeasure (posterior (μ l) (lik l) (x l)) := fun l =>
    isProbabilityMeasure_posterior (h0 l) (htop l)
  refine (Measure.pi_eq (μ := fun l => posterior (μ l) (lik l) (x l)) fun s hs => ?_).symm
  have hbox : ∀ l, posterior (μ l) (lik l) (x l) (s l)
      = (evidence (μ l) (lik l) (x l))⁻¹ * ∫⁻ y, (s l).indicator (lik l (x l)) y ∂μ l := by
    intro l
    rw [posterior, smul_apply, withDensity_apply _ (hs l), lintegral_indicator (hs l), smul_eq_mul]
  simp_rw [hbox]
  rw [posterior, smul_apply, withDensity_apply _ (MeasurableSet.univ_pi hs), smul_eq_mul,
    evidence_pi μ lik hlik x, ← lintegral_indicator (MeasurableSet.univ_pi hs),
    Finset.prod_mul_distrib, ENNReal.prod_inv_distrib (fun _ _ j _ _ => Or.inr (htop j))]
  congr 1
  have hind : ∀ G : ∀ l, X l, (Set.univ.pi s).indicator
      (fun G => ∏ l, lik l (x l) (G l)) G = ∏ l, (s l).indicator (lik l (x l)) (G l) := by
    intro G
    by_cases hG : G ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hG]
      exact Finset.prod_congr rfl fun l _ => (Set.indicator_of_mem (hG l (Set.mem_univ l)) _).symm
    · rw [Set.indicator_of_notMem hG]
      obtain ⟨l, hl⟩ : ∃ l, G l ∉ s l := by
        by_contra h
        push Not at h
        exact hG fun l _ => h l
      exact (Finset.prod_eq_zero (Finset.mem_univ l) (Set.indicator_of_notMem hl _)).symm
  simp_rw [hind]
  exact lintegral_pi_prod_dep m μ (fun l => (s l).indicator (lik l (x l)))
    fun l => (hlik l (x l)).indicator (hs l)

end Bayes

/-! ### The loci on one species tree -/

namespace SpeciesTree

variable {σ ι : Type*} [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- The species tree `t`, over the species `σ`, with each species carrying the gene tips that `a`
assigns to it. -/
def genes (a : ι → σ) : SpeciesTree σ → SpeciesTree ι
  | leaf A b Λ => leaf (Finset.univ.filter fun i => a i ∈ A) b Λ
  | node h Λ l r => node h Λ (genes a l) (genes a r)

@[simp] theorem rate_genes (a : ι → σ) (t : SpeciesTree σ) : (t.genes a).rate = t.rate := by
  cases t <;> rfl

@[simp] theorem bottom_genes (a : ι → σ) (t : SpeciesTree σ) : (t.genes a).bottom = t.bottom := by
  cases t <;> rfl

end SpeciesTree

variable {σ : Type*} [DecidableEq σ] {m : ℕ} {ι : Fin m → Type*} [∀ l, Fintype (ι l)]
  [∀ l, DecidableEq (ι l)]

/-- **The genealogies of several loci on one species tree**: independent given the species tree,
each with the law of the multispecies coalescent for the gene tips of its locus. -/
@[cites pamilo1988 rannala2003
  "the multispecies coalescent, with branch-specific population sizes and several loci"
  with PhyloLean.msc]
noncomputable def mscLoci (t : SpeciesTree σ) (a : ∀ l, ι l → σ) (s : ∀ l, ι l → ℝ) :
    Measure (∀ l, Gen (ι l)) :=
  Measure.pi fun l => msc (t.genes (a l)) (s l)

instance (t : SpeciesTree σ) (a : ∀ l, ι l → σ) (s : ∀ l, ι l → ℝ) :
    IsProbabilityMeasure (mscLoci t a s) := by
  unfold mscLoci; infer_instance

/-- **The genealogies of the loci are independent given the species tree.** -/
theorem lintegral_mscLoci_prod (t : SpeciesTree σ) (a : ∀ l, ι l → σ) (s : ∀ l, ι l → ℝ)
    (f : ∀ l, Gen (ι l) → ℝ≥0∞) (hf : ∀ l, Measurable (f l)) :
    ∫⁻ G, ∏ l, f l (G l) ∂mscLoci t a s = ∏ l, ∫⁻ G, f l G ∂msc (t.genes (a l)) (s l) :=
  lintegral_pi_prod_dep m _ f hf

variable [∀ l, Nonempty (ι l)] {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {k : Fin m → ℕ}

/-- The likelihood of the alignment of a locus on its genealogy. -/
noncomputable def locusLik (Q : Matrix S S ℝ) (π : S → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {n : ℕ} (x : Fin n → ι → S) (G : Gen ι) : ℝ≥0∞ :=
  seqLik Q π x (treeOfGen G)

theorem measurable_locusLik (Q : Matrix S S ℝ) (π : S → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {n : ℕ} (x : Fin n → ι → S) : Measurable (locusLik Q π x) :=
  (measurable_seqLik Q π x).comp measurable_treeOfGen

/-- The likelihood of the alignments `x l` of all the loci, each locus with its own substitution
model: the product over the loci. -/
noncomputable def lociLik (Q : Fin m → Matrix S S ℝ) (π : Fin m → S → ℝ)
    (x : ∀ l, Fin (k l) → ι l → S) (G : ∀ l, Gen (ι l)) : ℝ≥0∞ :=
  ∏ l, locusLik (Q l) (π l) (x l) (G l)

/-- **The evidence of all the loci is the product of the evidences of the loci.** -/
theorem evidence_mscLoci (t : SpeciesTree σ) (a : ∀ l, ι l → σ) (s : ∀ l, ι l → ℝ)
    (Q : Fin m → Matrix S S ℝ) (π : Fin m → S → ℝ) (x : ∀ l, Fin (k l) → ι l → S) :
    evidence (mscLoci t a s) (lociLik Q π) x
      = ∏ l, evidence (msc (t.genes (a l)) (s l)) (locusLik (Q l) (π l)) (x l) :=
  evidence_pi (D := fun l => Fin (k l) → ι l → S) _ (fun l => locusLik (Q l) (π l))
    (fun _ y => measurable_locusLik _ _ y) x

/-- **The posterior of the gene trees of all the loci is the product of the posteriors of the
loci**: given the species tree, the loci stay independent once their alignments are seen. -/
theorem posterior_mscLoci (t : SpeciesTree σ) (a : ∀ l, ι l → σ) (s : ∀ l, ι l → ℝ)
    (Q : Fin m → Matrix S S ℝ) (π : Fin m → S → ℝ) (x : ∀ l, Fin (k l) → ι l → S)
    (h0 : ∀ l, evidence (msc (t.genes (a l)) (s l)) (locusLik (Q l) (π l)) (x l) ≠ 0)
    (htop : ∀ l, evidence (msc (t.genes (a l)) (s l)) (locusLik (Q l) (π l)) (x l) ≠ ∞) :
    posterior (mscLoci t a s) (lociLik Q π) x
      = Measure.pi fun l => posterior (msc (t.genes (a l)) (s l)) (locusLik (Q l) (π l)) (x l) :=
  posterior_pi (D := fun l => Fin (k l) → ι l → S) _ (fun l => locusLik (Q l) (π l))
    (fun _ y => measurable_locusLik _ _ y) x h0 htop

end PhyloLean
