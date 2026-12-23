import EASD.DensityGradientL1Limit

open MeasureTheory EAS.MixedSobolev
open scoped InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The derivative functional of the gradient regularization. -/
def densityGradientPhiCLM {n : ℕ} (δ : ℝ) (z : Point n) : Point n →L[ℝ] ℝ :=
  (Real.sqrt (‖z‖^2+δ^2))⁻¹ • innerSL ℝ z

/-- Differentiation gives DPhi_delta(z)h=<z,h>/sqrt(|z|²+delta²),
including z=0. -/
theorem densityGradientPhi_hasFDerivAt {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (z : Point n) :
    HasFDerivAt (densityGradientPhi δ) (densityGradientPhiCLM δ z) z := by
  have hp : 0 < ‖z‖^2+δ^2 := by nlinarith only [sq_nonneg ‖z‖, sq_pos_of_pos hδ]
  have hs := densityGradientPhi_den_pos hδ z
  convert! (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (δ^2)).sqrt (ne_of_gt hp)).sub_const δ using 1
  ext h
  simp only [densityGradientPhiCLM, smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The derivative functional is a contraction uniformly in positive delta. -/
theorem densityGradientPhi_deriv_norm_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (z : Point n) :
    ‖fderiv ℝ (densityGradientPhi δ) z‖ ≤ 1 := by
  rw [(densityGradientPhi_hasFDerivAt hδ z).fderiv]
  have hs := densityGradientPhi_den_pos hδ z
  simp only [densityGradientPhiCLM, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, innerSL_apply_norm]
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_one hs).2 (Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg δ]))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_hasFDerivAt
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_deriv_norm_le
