import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.WeakDerivative
import EASD.StrongDQTime
import EASD.MildDerivativePath
import EASD.NearRepresentatives
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution



open SobolevSpace.GraphSpace.DifferenceQuotient

open scoped NNReal
theorem sourceDQ_le (i : Fin n) {h : ℝ} (hh : 0 < h) (f : Pt n → ℝ)
    {u : Pt n → Pt n} {A B : ℝ≥0} (hu : LipschitzWith A u)
    (hd : LipschitzWith B (PDE.divergence u)) (x : Pt n) :
    let y := x + coordinateStep i h
    ‖sourceDQ i h f u x‖ ≤ ‖fderiv ℝ f y‖ * A + ‖f y‖ * B := by
  dsimp only
  let y := x + coordinateStep i h
  have he : dist y x = h := by
    rw [dist_eq_norm,show y - x = coordinateStep i h by unfold y; abel]
    simp [coordinateStep,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  have hv := hu.dist_le_mul y x
  have hw := hd.dist_le_mul y x
  rw [he,dist_eq_norm] at hv hw
  change ‖(-h⁻¹) * (fderiv ℝ f y (u y - u x) + f y * (PDE.divergence u y - PDE.divergence u x))‖ ≤ _
  rw [norm_mul,norm_neg,norm_inv,Real.norm_eq_abs,abs_of_pos hh,inv_mul_le_iff₀ hh]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply (add_le_add (((fderiv ℝ f y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (mul_le_mul_of_nonneg_left hw
      (norm_nonneg (f y)))).trans
  exact le_of_eq (by dsimp only [y]; ring)

end
end EAS.Mild
#print axioms EAS.Mild.sourceDQ_le

