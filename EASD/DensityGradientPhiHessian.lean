import EASD.DensityGradientPhiDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv

open MeasureTheory EAS.MixedSobolev
open scoped InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The real inner product bundled with linear scalar homomorphisms. -/
def densityInnerBilinearCLM {n : ℕ} : Point n →L[ℝ] Point n →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (innerₗ (F := Point n)) 1 (fun z h => by
    change ‖inner ℝ z h‖ ≤ 1*‖z‖*‖h‖
    simpa only [one_mul] using norm_inner_le_norm z h)

/-- The actual second derivative of Phi_delta as a continuous bilinear form. -/
def densityGradientPhiHessian {n : ℕ} (δ : ℝ) (z : Point n) :
    Point n →L[ℝ] Point n →L[ℝ] ℝ :=
  (Real.sqrt (‖z‖^2+δ^2))⁻¹ • (densityInnerBilinearCLM (n := n)) -
    ((Real.sqrt (‖z‖^2+δ^2))⁻¹)^3 • (innerSL ℝ z).smulRight (innerSL ℝ z)

/-- Differentiation of DPhi identifies the Hessian, including at z=0. -/
theorem densityGradientPhiCLM_hasFDerivAt {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (z : Point n) :
    HasFDerivAt (densityGradientPhiCLM δ) (densityGradientPhiHessian δ z) z := by
  have hp : 0 < ‖z‖^2+δ^2 := by nlinarith only [sq_nonneg ‖z‖, sq_pos_of_pos hδ]
  have hs := densityGradientPhi_den_pos hδ z
  have hr : HasFDerivAt (fun w : Point n => Real.sqrt (‖w‖^2+δ^2)) (densityGradientPhiCLM δ z) z := by
    convert! ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (δ^2)).sqrt (ne_of_gt hp) using 1
    ext h
    simp only [densityGradientPhiCLM, smul_apply, smul_eq_mul]
    field_simp
    ring
  convert! ((hasDerivAt_inv (ne_of_gt hs)).comp_hasFDerivAt z hr).smul
    (densityInnerBilinearCLM (n := n)).hasFDerivAt using 1
  ext h k
  simp [densityGradientPhiCLM, densityGradientPhiHessian, smul_smul, densityInnerBilinearCLM]
  field_simp
  ring

/-- Closed diagonal formula for the genuine Hessian. -/
theorem densityGradientPhiHessian_apply_self {n : ℕ} (δ : ℝ) (z h : Point n) :
    densityGradientPhiHessian δ z h h =
      ‖h‖^2 / Real.sqrt (‖z‖^2+δ^2) -
        (⟪z,h⟫_ℝ)^2 / (Real.sqrt (‖z‖^2+δ^2))^3 := by
  simp [densityGradientPhiHessian, div_eq_mul_inv, densityInnerBilinearCLM]
  ring

/-- Convex diffusion sign, now for the true Hessian rather than a formal
numerator. This is the sign used in the W11 chain rule. -/
theorem densityGradientPhiHessian_nonneg {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (z h : Point n) :
    0 ≤ densityGradientPhiHessian δ z h h := by
  have hs := densityGradientPhi_den_pos hδ z
  have hsq := Real.sq_sqrt (show 0 ≤ ‖z‖^2+δ^2 from add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hn := densityGradientPhi_hessian_numerator δ z h
  have hn0 : 0 ≤ (‖z‖^2+δ^2)*‖h‖^2-(⟪z,h⟫_ℝ)^2 :=
    (mul_nonneg (sq_nonneg δ) (sq_nonneg ‖h‖)).trans hn
  rw [densityGradientPhiHessian_apply_self]
  have hid : ‖h‖^2 / Real.sqrt (‖z‖^2+δ^2) -
      (⟪z,h⟫_ℝ)^2 / (Real.sqrt (‖z‖^2+δ^2))^3 =
      ((‖z‖^2+δ^2)*‖h‖^2-(⟪z,h⟫_ℝ)^2) / (Real.sqrt (‖z‖^2+δ^2))^3 := by
    field_simp
    have he := congrArg (fun q : ℝ => q*‖h‖^2) hsq
    nlinarith only [he]
  rw [hid]
  exact div_nonneg hn0 (pow_pos hs 3).le

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityGradientPhiCLM_hasFDerivAt
#print axioms EAS.HomogeneousEmbedding.densityGradientPhiHessian_apply_self
#print axioms EAS.HomogeneousEmbedding.densityGradientPhiHessian_nonneg
