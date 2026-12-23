import EASD.DensityGradientEquation

open MeasureTheory EAS.MixedSobolev PDE
open scoped InnerProductSpace Gradient Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The Phi derivative is the true radial contraction functional. -/
theorem densityGradientPhiCLM_apply {n : ℕ} (δ : ℝ) (z c : Point n) :
    densityGradientPhiCLM δ z c = inner ℝ z c / Real.sqrt (‖z‖^2+δ^2) := by
  simp only [densityGradientPhiCLM, smul_apply, smul_eq_mul, innerSL_apply_apply, div_eq_mul_inv]
  ring

/-- The quadratic Jacobian term is controlled by Phi itself, with no
constant deteriorating as delta tends to zero. -/
theorem densityGradientPhi_matrix_abs_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (L : Point n →L[ℝ] Point n) (z : Point n) :
    |densityGradientPhiCLM δ z (L z)| ≤ 2*‖L‖*densityGradientPhi δ z := by
  have hs := densityGradientPhi_den_pos hδ z
  have hi := abs_real_inner_le_norm z (L z)
  have hl := mul_le_mul_of_nonneg_left (L.le_opNorm z) (norm_nonneg z)
  rw [densityGradientPhiCLM_apply, abs_div, abs_of_pos hs]
  calc
    _ ≤ (‖z‖*(‖L‖*‖z‖)) / Real.sqrt (‖z‖^2+δ^2) :=
      div_le_div_of_nonneg_right (hi.trans hl) hs.le
    _ = ‖L‖*(‖z‖^2 / Real.sqrt (‖z‖^2+δ^2)) := by ring
    _ ≤ ‖L‖*(2*densityGradientPhi δ z) :=
      mul_le_mul_of_nonneg_left (densityGradientPhi_ratio_le hδ z) (norm_nonneg L)
    _ = _ := by ring

/-- Exact substitution of the physical gradient source gives the manuscript's
pointwise estimate in divergence form. q will be the actual div u. -/
theorem densityGradientPhi_source_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (L : Point n →L[ℝ] Point n) (z c : Point n) (q r : ℝ) :
    densityGradientPhiCLM δ z (-(L z) - q • z - r • c) + q*densityGradientPhi δ z ≤
      (2*‖L‖+|q|)*densityGradientPhi δ z + |r| * ‖c‖ := by
  have hm := densityGradientPhi_matrix_abs_le hδ L z
  have hrem := densityGradientPhi_remainder_abs_le hδ z
  have hs := densityGradientPhiCLM_apply_abs_le hδ z c
  have hz : densityGradientPhiCLM δ z z = ‖z‖^2 / Real.sqrt (‖z‖^2+δ^2) := by
    rw [densityGradientPhiCLM_apply, real_inner_self_eq_norm_sq]
  have hq : q*(densityGradientPhi δ z - densityGradientPhiCLM δ z z) ≤ |q| * densityGradientPhi δ z := by
    calc
      _ ≤ |q*(densityGradientPhi δ z - densityGradientPhiCLM δ z z)| := le_abs_self _
      _ = |q| * |densityGradientPhi δ z - densityGradientPhiCLM δ z z| := abs_mul _ _
      _ ≤ _ := by rw [hz]; exact mul_le_mul_of_nonneg_left hrem (abs_nonneg q)
  have hr : -r*densityGradientPhiCLM δ z c ≤ |r| * ‖c‖ := by
    calc
      _ ≤ |-r*densityGradientPhiCLM δ z c| := le_abs_self _
      _ = |r| * |densityGradientPhiCLM δ z c| := by rw [abs_mul, abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (abs_nonneg r)
  have hL : -densityGradientPhiCLM δ z (L z) ≤ 2*‖L‖*densityGradientPhi δ z :=
    (neg_le_abs _).trans hm
  simp only [map_sub, map_neg, map_smul, smul_eq_mul]
  nlinarith only [hL, hq, hr]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityGradientPhiCLM_apply
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_matrix_abs_le
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_source_le
