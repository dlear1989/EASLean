import EASD.AlignmentKernel
import PDE.Analysis.Integration.WeightedEnergyLimit
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Norm

open MeasureTheory Metric Set SobolevSpace.Approximation
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} [NeZero n] {σ : ℝ}

theorem singular_compact_integrable (hs : 0 ≤ σ) (hd : σ < n)
    {f : Point n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun z => ‖z‖ ^ (-σ) * f z) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Point n) 1).exists_bound_of_continuousOn
    hf.continuousOn
  have hm := ((nearKernel_integrable hd).mul_const C).add
    (hf.integrable_of_hasCompactSupport hc).norm
  refine hm.mono' (((measurable_id.norm.pow_const (-σ)).mul hf.measurable).aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro z
  change ‖‖z‖ ^ (-σ) * f z‖ ≤ nearKernel σ z * C + ‖f z‖
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  unfold nearKernel
  by_cases h : z ∈ ball (0 : Point n) 1
  · rw [indicator_of_mem h]
    exact (mul_le_mul_of_nonneg_left (hC z (ball_subset_closedBall h))
      (Real.rpow_nonneg (norm_nonneg _) _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  · rw [indicator_of_notMem h, zero_mul, zero_add]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by simpa [mem_ball, dist_zero_right] using h)
        (neg_nonpos.mpr hs))

theorem singular_weighted_derivative (hs : 0 ≤ σ) {z : Point n} (hz : z ≠ 0) :
    ‖z‖ * ‖fderiv ℝ (fun y : Point n => ‖y‖ ^ (-σ)) z‖ = σ * ‖z‖ ^ (-σ) := by
  have h : DifferentiableAt ℝ (fun y : Point n => ‖y‖) z := differentiableAt_id.norm ℝ hz
  have hn := norm_ne_zero_iff.mpr hz
  rw [(h.hasFDerivAt.rpow_const (p := -σ) (Or.inl hn)).fderiv, norm_smul,
    norm_fderiv_norm h, mul_one, norm_mul, norm_neg, Real.norm_of_nonneg hs,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), Real.rpow_sub_one hn]
  field_simp

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.singular_compact_integrable
#print axioms EAS.HomogeneousInterpolation.singular_weighted_derivative
