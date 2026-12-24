import PhyloLean.Spec.Bindings
import PhyloLean.Exec.FBDTreeCorrect
import PhyloLean.Exec.FBDStableCorrect

/-!
# The stable fossilized birth-death programs are the densities of the laws

`Exec/FBDStable` computes the densities of `Exec/FBD` without cancellation, and
`Exec/FBDStableCorrect` proves that over the real numbers the two have the same values. With
`Exec/FBDTreeCorrect`, the values of the stable programs are the densities of the three laws given
the taxa and their ages, at the tree the program is given. These are the theorems `phylospec-ref`
names for its values. They assume `ρ < 1` or `μ > 0`: at `μ = 0`, `ρ = 1` a fossil tip has factor `0`,
which has no log; the normalisers are right there too (`logFBDOriginNormS_eq` and the others).

| Theorem | Statement |
|---|---|
| `fbdOriginAgesS_eq` | `exp (logFBDOriginAgesS λ μ ψ ρ T t) = saDens … T d p / saMeasure … T d univ`, the density of `saPrior` |
| `fbdRootAgesS_eq` | `exp (logFBDRootAgesS λ μ ψ ρ t) = saRootTreeDens … d p / saRootMeasure … d R univ`, the density of `saRootPrior` against `saRootRef d R`, `R` the height of `t` |
| `fbdGivenAgesTaxa_dens_eq` | the same as the density of the PhyloSpec binding `fbdGivenAgesTaxa` |
| `fbdAgesS_eq` | `exp (logFBDAgesS λ μ ψ ρ t) = fbdAgesDens … d p / fbdAgesMeasure … d univ`, the density of `fbdAgesLaw` |
-/

open MeasureTheory
open scoped ENNReal

namespace PhyloLean

namespace HTree

variable {ι : Type} [DecidableEq ι] [Fintype ι] {lam mu psi rho T : ℝ}

/-- **The stable program given the origin is the density of `saPrior`** against `saRef d`
(`fbdOriginAges_eq`). -/
theorem fbdOriginAgesS_eq [Nonempty ι] (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hcr : rho < 1 ∨ 0 < mu) (hpsi : 0 < psi)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ} (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, d p.1 = p.2)
    (hd0 : ∀ i, 0 ≤ d i) (hdT : ∀ i, d i < T) (hT : height t < T)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logFBDOriginAgesS lam mu psi rho T t))
      = saDens lam mu psi rho 0 T d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / saMeasure lam mu psi rho 0 T d Set.univ := by
  have ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d := by
    rw [leafHeights_eq_map_tips hl.2 hage, hl.1]
  rw [logFBDOriginAgesS_eq hlam hmu hpsi hrho hrho1 ht hd0 hdT hinj hm]
  exact fbdOriginAges_eq hlam hmu hcr hpsi hrho hrho1 hl hdist hage hd0 hdT hT hinj hm

/-- **The stable program given the root age is the density of `saRootPrior`** against
`saRootRef d R`, `R` the height of the tree (`fbdRootAges_eq`, `saRootPrior_eq_withDensity`). -/
theorem fbdRootAgesS_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hcr : rho < 1 ∨ 0 < mu)
    (hpsi : 0 < psi) (hrho : 0 < rho) (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i < height t)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logFBDRootAgesS lam mu psi rho t))
      = saRootTreeDens lam mu psi rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / saRootMeasure lam mu psi rho 0 d (height t) Set.univ := by
  have ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d := by
    rw [leafHeights_eq_map_tips hl.2 hage, hl.1]
  rw [logFBDRootAgesS_eq hlam hmu hpsi hrho hrho1 hn ht hd0 hdR hinj hm (Or.inl hcr)]
  exact fbdRootAges_eq hn hlam hmu hcr hpsi hrho hrho1 hl hdist hage hd0 hdR hinj hm

/-- **The stable program with the origin integrated out is the density of `fbdAgesLaw`** against
`saRef d` (`fbdAges_eq`). -/
theorem fbdAgesS_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hcr : rho < 1 ∨ 0 < mu)
    (hpsi : 0 < psi) (hrho : 0 < rho) (hrho1 : rho ≤ 1) {t : HTree ℝ ι} {d : ι → ℝ}
    (hl : Legal (toOriented t)) (hdist : (toOriented t).DistinctHeights)
    (hage : ∀ p ∈ leafPairs t, d p.1 = p.2) (hd0 : ∀ i, 0 ≤ d i) (hdR : ∀ i, d i ≤ height t)
    (hinj : ∀ i j, d i = d j → d i ≠ 0 → i = j) (hm : 1 ≤ extantNum d) :
    ENNReal.ofReal (Real.exp (logFBDAgesS lam mu psi rho t))
      = fbdAgesDens lam mu psi rho 0 d (OrientedSATree.forget ⟨toOriented t, hl⟩)
          / fbdAgesMeasure lam mu psi rho 0 d Set.univ := by
  have ht : (leafHeights t : Multiset ℝ) = Finset.univ.val.map d := by
    rw [leafHeights_eq_map_tips hl.2 hage, hl.1]
  rw [logFBDAgesS_eq hlam hmu hpsi hrho hrho1 ht hd0 hinj hm]
  exact fbdAges_eq hn hlam hmu hcr hpsi hrho hrho1 hl hdist hage hd0 hdR hinj hm

/-- **The stable program with the origin integrated out is the density of PhyloSpec's
`FossilizedBirthDeath` without a root age**, `fbdGivenAgesTaxa` (`fbdAgesS_eq`). -/
theorem fbdGivenAgesTaxa_dens_eq [Nonempty ι] (hn : 2 ≤ Fintype.card ι) («λ» μ ψ : Spec.PositiveReal)
    (ρ : Spec.PosProbability) {t : HTree ℝ ι} {d : ι → Spec.NonNegativeReal}
    (h0 : ∃ i, (d i : ℝ) = 0) (hl : Legal (toOriented t))
    (hdist : (toOriented t).DistinctHeights) (hage : ∀ p ∈ leafPairs t, (d p.1 : ℝ) = p.2)
    (hdR : ∀ i, (d i : ℝ) ≤ height t)
    (hinj : ∀ i j, (d i : ℝ) = d j → (d i : ℝ) ≠ 0 → i = j) :
    (Spec.fbdGivenAgesTaxa d h0).dens («λ», μ, ψ, ρ) (OrientedSATree.forget ⟨toOriented t, hl⟩)
      = ENNReal.ofReal (Real.exp (logFBDAgesS («λ» : ℝ) μ ψ ρ t)) := by
  have hm : 1 ≤ extantNum fun i => (d i : ℝ) := by
    obtain ⟨i, hi⟩ := h0
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  exact (fbdAgesS_eq hn «λ».2 μ.2.le (Or.inr μ.2) ψ.2 ρ.2.1 ρ.2.2 hl hdist hage
    (fun i => (d i).2) hdR hinj hm).symm

end HTree

end PhyloLean
