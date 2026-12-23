import EASD.VelocityRegularityBridge
import EASD.DensityPhiFieldRegularity
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

def manuscriptVelocityRate (U : VField n k) (R : W^{k,2}(ℝ^n))
    (r : Lp ℝ 1 (volume : Measure (Point n))) :=
  (weakJacobianSize hk U + ‖densityBoundedClass hk R‖ + ‖r‖) * topWordEnergy U +
    weakJacobianSize hk U * ‖R‖ + ‖r‖ * ‖U.val.1‖

theorem manuscriptVelocityRate_continuous {U : ℝ → VField n k} {R : ℝ → W^{k,2}(ℝ^n)}
    {r : ℝ → Lp ℝ 1 (volume : Measure (Point n))} {I : Set ℝ}
    (hu : ContinuousOn U I) (hR : ContinuousOn R I) (hr : ContinuousOn r I) :
    ContinuousOn (fun s => manuscriptVelocityRate hk (U s) (R s) (r s)) I := by
  have hj := (weakJacobianSize_continuous hk).comp_continuousOn hu
  have hc : ContinuousOn (fun s => ‖(U s).val.1‖) I :=
    ((continuous_fst.comp continuous_subtype_val).comp_continuousOn hu).norm
  unfold manuscriptVelocityRate
  simp only [densityBoundedClass_eq_operator]
  exact ((((hj.add ((sobolevBoundedBaseCLM hk).continuous.comp_continuousOn hR).norm).add hr.norm).mul
    (topWordEnergy_continuous.comp_continuousOn hu)).add (hj.mul hR.norm)).add (hr.norm.mul hc)

theorem physicalVelocityRate_le (U : VField n k) (R : W^{k,2}(ℝ^n))
    (r : Lp ℝ 1 (volume : Measure (Point n)))
    (hr : (r : Point n → ℝ) =ᵐ[volume] baseRepresentative R) (C K : ℝ) :
    physicalVelocityRate hk C K U R ≤
      max C (velocityForceFactor n k * K) * manuscriptVelocityRate hk U R r := by
  have he : manuscriptVelocityRate hk U R r =
      weakJacobianSize hk U * topWordEnergy U + alignmentRate hk U R := by
    unfold manuscriptVelocityRate alignmentRate nearDataRate farDataRate
    rw [(density_L1_representative r _ hr).2]
    ring
  have ht : 0 ≤ alignmentRate hk U R :=
    add_nonneg (nearDataRate_nonneg _ _ _) (farDataRate_nonneg _ _)
  rw [he, mul_add, physicalVelocityRate, mul_assoc C, ← mul_assoc (velocityForceFactor n k)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (mul_nonneg (weakJacobianSize_nonneg hk U) (Real.sqrt_nonneg _)))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)

theorem physicalVelocityRate_continuous {U : ℝ → VField n k} {R : ℝ → W^{k,2}(ℝ^n)}
    {I : Set ℝ} (C K : ℝ) (hu : ContinuousOn U I) (hR : ContinuousOn R I)
    (hm : ContinuousOn (fun s => ∫ y, |baseRepresentative (R s) y|) I) :
    ContinuousOn (fun s => physicalVelocityRate hk C K (U s) (R s)) I := by
  unfold physicalVelocityRate
  exact ((continuousOn_const.mul ((weakJacobianSize_continuous hk).comp_continuousOn hu)).mul
    (topWordEnergy_continuous.comp_continuousOn hu)).add
      (continuousOn_const.mul (continuousOn_const.mul (alignmentRate_continuousOn hk hu hR hm)))

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.manuscriptVelocityRate_continuous
#print axioms EAS.HomogeneousEmbedding.physicalVelocityRate_le
#print axioms EAS.HomogeneousEmbedding.physicalVelocityRate_continuous
