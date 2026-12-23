import EASD.MomentumConservation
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

def momentWeight (δ : ℝ) (x : Pt n) :=
  densityGradientPhi δ x / (1 + δ * densityGradientPhi δ x)

variable {δ : ℝ}
theorem moment_bounds (h : 0 < δ) (x : Pt n) :
    0 ≤ momentWeight δ x ∧ momentWeight δ x ≤ ‖x‖ ∧ momentWeight δ x ≤ δ⁻¹ := by
  have hp := densityGradientPhi_nonneg δ x
  have hd : 0 < 1 + δ * densityGradientPhi δ x := by positivity
  unfold momentWeight
  refine ⟨by positivity,(div_le_self hp (le_add_of_nonneg_right (by positivity))).trans
    (densityGradientPhi_le_norm h.le x),?_⟩
  rw [div_le_iff₀ hd,← one_div,div_mul_eq_mul_div,le_div_iff₀ h]
  linarith

theorem moment_reg (h : 0 < δ) :
    ContDiff ℝ 1 (momentWeight (n:=n) δ) ∧ ∀ x : Pt n, ‖fderiv ℝ (momentWeight δ) x‖ ≤ 1 := by
  let f := densityGradientPhi (n:=n) δ
  have hf : ContDiff ℝ 1 f := densityGradientPhi_contDiff h
  have hp (x) : 1 ≤ 1 + δ * f x :=
    le_add_of_nonneg_right (mul_nonneg h.le (densityGradientPhi_nonneg δ x))
  have hd (x) := (zero_lt_one.trans_le (hp x)).ne'
  refine ⟨hf.div (contDiff_const.add (contDiff_const.mul hf)) hd,?_⟩
  have hl : LipschitzWith 1 (momentWeight (n:=n) δ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hb := (densityGradientPhi_lipschitz h).dist_le_mul x y
    rw [Real.dist_eq] at hb ⊢
    have e : momentWeight δ x - momentWeight δ y =
        (f x - f y) / ((1 + δ*f x)*(1 + δ*f y)) := by
      change f x / (1+δ*f x) - f y / (1+δ*f y) = _
      rw [div_sub_div _ _ (hd x) (hd y)]
      ring
    rw [e,abs_div,abs_of_pos (zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le (hp x) (hp y)))]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le (hp x) (hp y))).trans hb
  intro x
  exact norm_fderiv_le_of_lipschitz ℝ hl

end
end EAS.Mild
#print axioms EAS.Mild.moment_bounds
#print axioms EAS.Mild.moment_reg

