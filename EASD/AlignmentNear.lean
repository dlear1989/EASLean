import EASD.AlignmentWeighted

open MeasureTheory Metric Set SobolevSpace.Approximation
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} [NeZero n] {σ : ℝ}

def smoothNear (σ : ℝ) (z : Point n) := ‖z‖ ^ (-σ) * radialCutoff 1 z

theorem smoothNear_weighted_le (hs : 0 ≤ σ) (z : Point n) :
    ‖z‖ * ‖fderiv ℝ (smoothNear σ) z‖ ≤
      ‖z‖ ^ (-σ) * (‖z‖ * ‖fderiv ℝ (radialCutoff 1) z‖) +
        σ * (‖z‖ ^ (-σ) * ‖radialCutoff 1 z‖) := by
  by_cases hz : z = 0
  · rw [hz, norm_zero, zero_mul]
    positivity
  have hn : DifferentiableAt ℝ (fun y : Point n => ‖y‖) z := differentiableAt_id.norm ℝ hz
  have hk := (hn.hasFDerivAt.rpow_const (p := -σ)
    (Or.inl (norm_ne_zero_iff.mpr hz))).differentiableAt
  have hc : DifferentiableAt ℝ (radialCutoff 1) z :=
    (radialCutoff_contDiff _).differentiable (by simp) z
  change ‖z‖ * ‖fderiv ℝ ((fun y : Point n => ‖y‖ ^ (-σ)) * radialCutoff 1) z‖ ≤ _
  rw [(hk.hasFDerivAt.mul hc.hasFDerivAt).fderiv]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg z)).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  have he := singular_weighted_derivative hs hz
  apply le_of_eq
  linear_combination ‖radialCutoff 1 z‖ * he

/-- The weighted-kernel estimate for the actual smooth near cutoff. -/
theorem smoothNear_integrable (hs : 0 ≤ σ) (hd : σ < n) :
    Integrable (smoothNear (n := n) σ) ∧
    Integrable (fun z : Point n => ‖z‖ * ‖fderiv ℝ (smoothNear σ) z‖) := by
  have hc : ContDiff ℝ 1 (radialCutoff (n := n) 1) :=
    (radialCutoff_contDiff _).of_le (by simp)
  have hp := radialCutoff_hasCompactSupport (n := n) zero_lt_one
  have hi := singular_compact_integrable hs hd hc.continuous hp
  have hj := singular_compact_integrable hs hd
    (continuous_norm.mul (hc.continuous_fderiv one_ne_zero).norm) (hp.fderiv ℝ).norm.mul_left
  have hl := singular_compact_integrable hs hd hc.continuous.norm hp.norm
  refine ⟨hi, (hj.add (hl.const_mul σ)).mono' ?_ ?_⟩
  · exact (measurable_id.norm.mul (measurable_fderiv ℝ (smoothNear σ)).norm).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact smoothNear_weighted_le hs z

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.smoothNear_weighted_le
#print axioms EAS.HomogeneousInterpolation.smoothNear_integrable
