import EASD.DensityGradientEmbedding

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Q is the Sobolev graph of the physical product rho div u. -/
def DensityDivergenceProduct {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (U : VelocitySpace n (m+1) (Point n)) (S Q : W^{m,2}(ℝ^n)) : Prop :=
  baseRepresentative Q =ᵐ[volume] (fun x => baseRepresentative S x *
    ∑ j : Fin n, (divergenceCoefficient hm U j).val.1 x)

/-- The density energy has a linear differential upper bound with a coefficient
built only from the actual velocity. The embedding uses precisely m>n/2+1. -/
theorem physical_density_energy_deriv_le {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VelocitySpace n (k+2) (Point n))
      (R : ℝ → W^{(k+1)+2,2}(ℝ^n)) (V : W^{(k+1)+2,2}(ℝ^n))
      (Q : W^{k+1,2}(ℝ^n)) (t ε : ℝ), 0 ≤ ε → HasDerivAt R V t →
      DensityDivergenceProduct (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U
        (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)) Q →
      RegularizedDensityPDE (densityVelocityCoefficients (by push_cast; linarith) U) (R t) V Q ε →
      deriv (fun s => densityJetEnergy (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R s))) t ≤
        C * (weakJacobianSize (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U + topWordEnergy U) *
          densityJetEnergy (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)) := by
  have hm : (n : ℝ) < 2 * (k+1 : ℕ) := by push_cast; linarith
  obtain ⟨Ct, hCt, ht⟩ := regularized_density_tame_energy_from_pde (n := n) hk
  obtain ⟨Cs, hCs, hs⟩ := density_gradient_embedding_bound (n := n) hk
  refine ⟨Ct * (1+Cs), mul_nonneg hCt (by positivity), fun U R V Q t ε hε hR hQ hpde => ?_⟩
  let S : W^{k+1,2}(ℝ^n) := lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)
  let J := weakJacobianSize hm U
  let B := topWordEnergy U
  have hJ : 0 ≤ J := weakJacobianSize_nonneg hm U
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have he := ht U R V Q t ε hε hR hQ hpde
  have hn := norm_sq_le_densityJetEnergy S
  have hE := densityJetEnergy_nonneg S
  calc
    _ ≤ Ct * (J * densityJetEnergy S +
      (densityGradientSize hk S + ‖densityBoundedClass hm S‖) * B * ‖S‖) := he
    _ ≤ Ct * (J * densityJetEnergy S + (Cs * ‖S‖) * B * ‖S‖) := by
      gcongr
      exact hs S
    _ = Ct * (J * densityJetEnergy S + Cs * B * ‖S‖ ^ 2) := by ring
    _ ≤ Ct * (J * densityJetEnergy S + Cs * B * densityJetEnergy S) := by gcongr
    _ = Ct * (J + Cs*B) * densityJetEnergy S := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hE
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hCt
      nlinarith only [mul_nonneg hCs hJ, hB]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.physical_density_energy_deriv_le
