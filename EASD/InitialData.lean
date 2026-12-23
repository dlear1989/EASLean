import EASD.HomogeneousMollification
import EASD.HomogeneousMembership
import EASD.SobolevMembership

open MeasureTheory SobolevSpace SobolevSpace.Approximation Set Filter
open scoped ENNReal Topology

namespace EAS.DataApproximation

/-- The density assumptions Hm ∩ W11 supply both finite derivative families.
The two Sobolev packages store the same representative. -/
theorem density_intersection {n m : ℕ} (μ : Mollifier n)
    (ρH : GlobalSobolevSpace n m 2) (ρW : GlobalSobolevSpace n 1 1)
    (heq : ρW.toFun = ρH.toFun) (hpos : ∀ x, 0 ≤ ρH.toFun x) :
    ∃ (gH : JetIndex n m → EuclideanSpace ℝ (Fin n) → ℝ)
      (gW : JetIndex n 1 → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ a, MemLp (gH a) 2 volume ∧
        HasWeakDerivativeOn univ (jetWord a) ρH.toFun (gH a)) ∧
      (∀ a, MemLp (gW a) 1 volume ∧
        HasWeakDerivativeOn univ (jetWord a) ρH.toFun (gW a)) ∧
      (∀ ε : ℝ, 0 < ε → ContDiff ℝ (⊤ : ℕ∞) (mollify μ ε ρH.toFun) ∧
        ∀ x, 0 ≤ mollify μ ε ρH.toFun x) ∧
      Tendsto (fun ε => jetError 2 (mollify μ ε ρH.toFun) gH +
        jetError 1 (mollify μ ε ρH.toFun) gW)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  obtain ⟨gH, hgH, hs, _, hH⟩ := sobolev_approximation μ (p := 2) (by norm_num) ρH
  obtain ⟨gW, hgW, _, _, hW⟩ := sobolev_approximation μ (p := 1) (by norm_num) ρW
  refine ⟨gH, gW, hgH, ?_, ?_, ?_⟩
  · simpa only [heq] using hgW
  · intro ε hε
    exact ⟨hs ε hε, EAS.DensityApproximation.mollify_density_nonneg μ hε ρH.toFun hpos⟩
  · simpa only [heq, add_zero] using hH.add hW

/-- Simultaneous regularization of the article's density and vector velocity data.
The chosen velocity representative is uniformly continuous; obtaining it solely
from L∞ ∩ dotH(m+1) is an outstanding homogeneous embedding step. -/
theorem initial_data_approximation {n m : ℕ} (μ : Mollifier n)
    (ρH : GlobalSobolevSpace n m 2) (ρW : GlobalSobolevSpace n 1 1)
    (heq : ρW.toFun = ρH.toFun) (hpos : ∀ x, 0 ≤ ρH.toFun x)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hu : UniformContinuous u) {B : ℝ} (hB : ∀ᵐ x ∂volume, ‖u x‖ ≤ B)
    (htop : ∀ a : Fin (m + 1) → Fin n, ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      MemLp g 2 volume ∧
      SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.ofFn a) u g) :
    ∃ (gH : JetIndex n m → EuclideanSpace ℝ (Fin n) → ℝ)
      (gW : JetIndex n 1 → EuclideanSpace ℝ (Fin n) → ℝ)
      (gU : (Fin (m + 1) → Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ a, MemLp (gH a) 2 volume ∧ HasWeakDerivativeOn univ (jetWord a) ρH.toFun (gH a)) ∧
      (∀ a, MemLp (gW a) 1 volume ∧ HasWeakDerivativeOn univ (jetWord a) ρH.toFun (gW a)) ∧
      (∀ a, MemLp (gU a) 2 volume ∧
        SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.ofFn a) u (gU a)) ∧
      (∀ ε : ℝ, 0 < ε →
        ContDiff ℝ (⊤ : ℕ∞) (mollify μ ε ρH.toFun) ∧
        ContDiff ℝ (⊤ : ℕ∞) (mollifyVector μ ε u) ∧
        eLpNorm (mollifyVector μ ε u) ⊤ volume ≤ ENNReal.ofReal B ∧
        ∀ x, 0 ≤ mollify μ ε ρH.toFun x) ∧
      Tendsto (fun ε =>
        (jetError 2 (mollify μ ε ρH.toFun) gH + jetError 1 (mollify μ ε ρH.toFun) gW) +
        (eLpNorm (fun x => mollifyVector μ ε u x - u x) ⊤ volume +
          homogeneousError (mollifyVector μ ε u) gU))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  obtain ⟨gH, gW, hgH, hgW, hρs, hρconv⟩ := density_intersection μ ρH ρW heq hpos
  obtain ⟨gU, hgU, hus, _, huconv⟩ := homogeneous_approximation μ u hu htop
  exact ⟨gH, gW, gU, hgH, hgW, hgU,
    fun ε hε => ⟨(hρs ε hε).1, hus ε hε,
      mollifyVector_Linfty_bound μ hε hu.continuous.locallyIntegrable hB, (hρs ε hε).2⟩,
    by simpa using hρconv.add huconv⟩

/-- At every positive scale both regularized data belong to the spaces of the article.
This membership statement does not require uniform continuity of the velocity. -/
theorem regularized_data_membership {n m : ℕ} (μ : Mollifier n)
    (ρH : GlobalSobolevSpace n m 2) (ρW : GlobalSobolevSpace n 1 1)
    (heq : ρW.toFun = ρH.toFun)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hu : LocallyIntegrable u volume) {B : ℝ} (hB : ∀ᵐ x ∂volume, ‖u x‖ ≤ B)
    (htop : ∀ a : Fin (m + 1) → Fin n, ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      MemLp g 2 volume ∧
      SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.ofFn a) u g)
    {ε : ℝ} (hε : 0 < ε) :
    (∃ v : GlobalSobolevSpace n m 2, v.toFun = mollify μ ε ρH.toFun) ∧
    (∃ v : GlobalSobolevSpace n 1 1, v.toFun = mollify μ ε ρH.toFun) ∧
    MemLp (mollifyVector μ ε u) ⊤ volume ∧
    ∀ a : Fin (m + 1) → Fin n, ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      MemLp g 2 volume ∧ SobolevSpace.VectorValued.HasWeakDerivativeOn
        ⊤ (List.ofFn a) (mollifyVector μ ε u) g := by
  refine ⟨mollify_mem_sobolev μ (by norm_num) ρH hε, ?_,
    mollify_mem_homogeneous μ u hu hB htop hε⟩
  obtain ⟨v, hv⟩ := mollify_mem_sobolev μ (by norm_num) ρW hε
  exact ⟨v, by simpa only [heq] using hv⟩

end EAS.DataApproximation

#print axioms EAS.DataApproximation.density_intersection
#print axioms EAS.DataApproximation.initial_data_approximation

#print axioms EAS.DataApproximation.regularized_data_membership
