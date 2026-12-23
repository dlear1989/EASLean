import EASD.StrongSoft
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

open scoped NNReal
variable {T : ℝ}

variable {δ : ℝ}
theorem soft_balance (hδ : 0 < δ) {q : Pt n → ℝ} (hq : ContDiff ℝ 1 q)
    (u : Pt n → Pt n) (x : Pt n) (D G L : ℝ)
    (he : ‖D - driftR q u x‖ ≤ G) (hl : ‖PDE.divergence u x‖ ≤ L) :
    ‖softD δ (q x) * D + (fderiv ℝ (soft δ ∘ q) x (u x) +
      PDE.divergence u x * soft δ (q x))‖ ≤ G + 2 * L * ‖q x‖ := by
  have hc : fderiv ℝ (soft δ ∘ q) x (u x) =
      softD δ (q x) * fderiv ℝ q x (u x) := by
    rw [((soft_deriv hδ _).hasFDerivAt.comp x
      (hq.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp [mul_comm]
  rw [hc]
  have hid : softD δ (q x) * D + (softD δ (q x) * fderiv ℝ q x (u x) +
      PDE.divergence u x * soft δ (q x)) =
      softD δ (q x) * (D - driftR q u x) + PDE.divergence u x *
      (soft δ (q x) - softD δ (q x) * q x) := by unfold driftR; ring
  rw [hid]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  have hL := (norm_nonneg _).trans hl
  have ha (r : ℝ) : ‖softD δ (q x)‖ * ‖r‖ ≤ ‖r‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (softD_le hδ _)
  apply add_le_add ((ha _).trans he)
  apply (mul_le_mul hl (norm_sub_le _ _) (norm_nonneg _) hL).trans
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add (soft_le hδ.le _) (ha _)) hL).trans
    (le_of_eq (by ring))

end
end EAS.Mild
#print axioms EAS.Mild.soft_balance

