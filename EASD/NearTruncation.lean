import EASD.FarScaling
import PDE.Analysis.Integration.CompactByParts
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}

open Filter

def cutNear (σ r : ℝ) (z : Point n) := (1 - radialCutoff r z) * smoothNear σ z

theorem cutNear_smooth (σ : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 1 (cutNear (n := n) σ r) := by
  have he : cutNear (n := n) σ r = fun z : Point n =>
      ((1 - radialCutoff r z) * ‖z‖ ^ (-σ)) * radialCutoff 1 z := by
    funext z
    rw [cutNear, smoothNear, mul_assoc]
  rw [he]
  exact ((offCenterCut_smooth σ hr).mul (radialCutoff_contDiff _)).of_le (by simp)

theorem cutNear_compact (σ r : ℝ) : HasCompactSupport (cutNear (n := n) σ r) :=
  ((radialCutoff_hasCompactSupport (n := n) zero_lt_one).mul_left
    (f := fun z : Point n => ‖z‖ ^ (-σ))).mul_left

theorem cutNear_eventually (σ : ℝ) {r : ℝ} (hr : 0 < r) {z : Point n} (hz : 2*r < ‖z‖) :
    cutNear σ r =ᶠ[𝓝 z] smoothNear σ := by
  filter_upwards [(isOpen_lt (continuous_const (y := 2*r)) continuous_norm).mem_nhds hz] with y hy
  rw [cutNear, radialCutoff_eq_zero_of_le_norm hr (le_of_lt (show 2*r < ‖y‖ from hy)),
    sub_zero, one_mul]

theorem cutNear_bound (σ r : ℝ) (z : Point n) :
    ‖cutNear σ r z‖ ≤ ‖smoothNear σ z‖ := by
  obtain ⟨hl,hu⟩ := radialCutoff_mem_Icc r z
  rw [cutNear, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hu)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hl)

theorem cutNear_weighted (σ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 < r → ∀ z : Point n,
      ‖z‖ * ‖fderiv ℝ (cutNear σ r) z‖ ≤
      ‖z‖ * ‖fderiv ℝ (smoothNear σ) z‖ + B * ‖smoothNear σ z‖ := by
  obtain ⟨B,hB,hb⟩ := PDE.Analysis.exists_norm_fderiv_radialCutoff_le n
  refine ⟨2*B, by positivity, fun r hr z => ?_⟩
  by_cases hz : 2*r < ‖z‖
  · rw [(cutNear_eventually σ hr hz).fderiv_eq]
    exact le_add_of_nonneg_right (by positivity)
  by_cases hn : z = 0
  · subst z
    simp only [norm_zero, zero_mul, zero_add]
    positivity
  have hK : DifferentiableAt ℝ (smoothNear σ) z :=
    (((differentiableAt_id.norm ℝ hn).hasFDerivAt.rpow_const (p := -σ)
      (Or.inl (norm_ne_zero_iff.mpr hn))).differentiableAt).mul
        ((radialCutoff_contDiff 1).differentiable (by simp) z)
  have hc : DifferentiableAt ℝ (radialCutoff r) z :=
    (radialCutoff_contDiff r).differentiable (by simp) z
  change ‖z‖ * ‖fderiv ℝ ((fun x : Point n => 1 - radialCutoff r x) * smoothNear σ) z‖ ≤ _
  rw [((hc.hasFDerivAt.const_sub 1).mul hK.hasFDerivAt).fderiv]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg z)).trans
  obtain ⟨hl,hu⟩ := radialCutoff_mem_Icc r z
  rw [mul_add, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr hu)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hl)) (norm_nonneg _)
  · apply (mul_le_mul (le_of_not_gt hz) (mul_le_mul_of_nonneg_left (hb r hr z) (norm_nonneg _))
      (by positivity) (by positivity)).trans
    exact le_of_eq (by field_simp)

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.cutNear_smooth
#print axioms EAS.HomogeneousInterpolation.cutNear_compact
#print axioms EAS.HomogeneousInterpolation.cutNear_eventually
#print axioms EAS.HomogeneousInterpolation.cutNear_bound
#print axioms EAS.HomogeneousInterpolation.cutNear_weighted
