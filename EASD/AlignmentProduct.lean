import EASD.AlignmentTranslation
import EASD.VelocityRowSource

open MeasureTheory EAS.MixedSobolev SobolevSpace.Approximation SobolevSpace
open scoped ENNReal Sobolev
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

def shiftedGradientDensity (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) (y z : Point n) : VelocitySpace n k ℝ :=
  homogeneousProductCLM hk0 hk (standardMollifier n)
    (shiftGraph y (homogeneousGradientCLM hk i (mapHomogeneous (EuclideanSpace.proj j) U)))
    (shiftGraph z (densityHomogeneousGraph R (densityBoundedClass hk R) (densityBoundedClass_ae hk R)))

def nearDataRate (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n)) : ℝ :=
  weakJacobianSize hk U * ‖R‖ + ‖densityBoundedClass hk R‖ * topWordEnergy U

set_option maxHeartbeats 800000 in
theorem shiftedGradientDensity_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
      (i j : Fin n) (y z : Point n) (a : Fin k → Fin n),
      ‖(shiftedGradientDensity hk0 hk U R i j y z).val.2 a‖ ≤ C * nearDataRate hk U R := by
  obtain ⟨C,hC,hb⟩ := homogeneousProductCLM_top_tame hk0 hk (standardMollifier n)
  refine ⟨C,hC,fun U R i j y z a => ?_⟩
  let G := homogeneousGradientCLM hk i (mapHomogeneous (EuclideanSpace.proj j) U)
  let D := densityHomogeneousGraph R (densityBoundedClass hk R) (densityBoundedClass_ae hk R)
  have hg (b : Fin k → Fin n) : ‖(shiftGraph y G).val.2 b‖ ≤ topWordEnergy U := by
    rw [shiftGraph_top]
    unfold G
    rw [homogeneousGradientCLM_top]
    apply (mapHomogeneous_top_norm _ U _).trans
    apply (mul_le_mul_of_nonneg_right (euclidean_projection_norm_le_one j) (norm_nonneg _)).trans
    rw [one_mul]
    exact EAS.HomogeneousEmbedding.velocityWord_le U _
  have hd (b : Fin k → Fin n) : ‖(shiftGraph z D).val.2 b‖ ≤ ‖R‖ := by
    rw [shiftGraph_top]
    exact densityHomogeneousGraph_top_bound _ _ _ _
  apply (hb _ _ _ _ (Real.sqrt_nonneg _) (norm_nonneg R) hg hd a).trans
  rw [shiftGraph_base, shiftGraph_base]
  have hj : ‖G.val.1‖ ≤ weakJacobianSize hk U := by
    unfold G
    rw [homogeneousGradientCLM_base]
    exact weakJacobianSize_coordinate hk U i j
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_right hj (norm_nonneg _)) _) (zero_le_one.trans hC)

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.shiftedGradientDensity_bound
