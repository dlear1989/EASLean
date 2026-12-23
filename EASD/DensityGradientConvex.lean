import EASD.DensityRateContinuity

open MeasureTheory EAS.MixedSobolev
open scoped InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The manuscript's integrable convex regularization of the gradient norm. -/
def densityGradientPhi {n : ℕ} (δ : ℝ) (z : Point n) : ℝ :=
  Real.sqrt (‖z‖^2+δ^2)-δ

theorem densityGradientPhi_nonneg {n : ℕ} (δ : ℝ) (z : Point n) :
    0 ≤ densityGradientPhi δ z := by
  have hh : δ ≤ Real.sqrt (‖z‖^2+δ^2) := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg ‖z‖])
  exact sub_nonneg.mpr hh

theorem densityGradientPhi_le_norm {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (z : Point n) :
    densityGradientPhi δ z ≤ ‖z‖ := by
  have hh := Real.sqrt_le_sqrt (show ‖z‖^2+δ^2 ≤ (‖z‖+δ)^2 by nlinarith only [mul_nonneg (norm_nonneg z) hδ])
  rw [Real.sqrt_sq (add_nonneg (norm_nonneg z) hδ)] at hh
  exact sub_le_iff_le_add.mpr hh

theorem densityGradientPhi_den_pos {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (z : Point n) :
    0 < Real.sqrt (‖z‖^2+δ^2) := by
  apply Real.sqrt_pos.2
  nlinarith only [sq_nonneg ‖z‖, sq_pos_of_pos hδ]

/-- The key algebraic identity controlling the quadratic gradient term by
Phi, uniformly in delta. -/
theorem densityGradientPhi_ratio_identity {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (z : Point n) :
    ‖z‖^2 / Real.sqrt (‖z‖^2+δ^2) =
      densityGradientPhi δ z * (1+δ/Real.sqrt (‖z‖^2+δ^2)) := by
  have hs := densityGradientPhi_den_pos hδ z
  have hsq := Real.sq_sqrt (show 0 ≤ ‖z‖^2+δ^2 from add_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold densityGradientPhi
  field_simp
  nlinarith only [hsq]

/-- Both quadratic gradient terms are controlled without a delta-dependent
constant, which is essential before passing to the L1 limit. -/
theorem densityGradientPhi_ratio_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (z : Point n) :
    ‖z‖^2 / Real.sqrt (‖z‖^2+δ^2) ≤ 2*densityGradientPhi δ z := by
  have hs := densityGradientPhi_den_pos hδ z
  have hd : δ / Real.sqrt (‖z‖^2+δ^2) ≤ 1 :=
    (div_le_one hs).2 (Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg ‖z‖]))
  rw [densityGradientPhi_ratio_identity hδ z]
  nlinarith only [mul_le_mul_of_nonneg_left hd (densityGradientPhi_nonneg δ z)]

/-- The divergence correction has a favorable exact cancellation. -/
theorem densityGradientPhi_remainder {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (z : Point n) :
    densityGradientPhi δ z - ‖z‖^2 / Real.sqrt (‖z‖^2+δ^2) =
      -(δ/Real.sqrt (‖z‖^2+δ^2))*densityGradientPhi δ z := by
  rw [densityGradientPhi_ratio_identity hδ z]
  ring

/-- Pointwise convergence of the integrable regularization to the norm. -/
theorem densityGradientPhi_tendsto_zero {n : ℕ} (z : Point n) :
    Filter.Tendsto (fun δ : ℝ => densityGradientPhi δ z) (nhds 0) (nhds ‖z‖) := by
  have hh : Continuous (fun δ : ℝ => densityGradientPhi δ z) := by unfold densityGradientPhi; fun_prop
  simpa only [densityGradientPhi, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, sub_zero, Real.sqrt_sq (norm_nonneg z)] using hh.tendsto (0 : ℝ)

/-- Cauchy-Schwarz proves positivity of the manuscript's Hessian numerator.
The separate identification with D2 Phi and the spatial chain rule remain to prove. -/
theorem densityGradientPhi_hessian_numerator {n : ℕ} (δ : ℝ) (z h : Point n) :
    δ^2*‖h‖^2 ≤ (‖z‖^2+δ^2)*‖h‖^2 - (⟪z,h⟫_ℝ)^2 := by
  have hh := real_inner_mul_inner_self_le z h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  nlinarith only [hh]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_nonneg
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_le_norm
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_den_pos
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_ratio_identity
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_ratio_le
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_remainder
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_tendsto_zero
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_hessian_numerator
