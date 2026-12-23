import EASD.AlignmentFarConvolution
import PDE.FDeriv.PartialDeriv.Dilation
import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoffBounds

open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}

theorem offCenterCut_smooth (σ : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Point n => (1 - radialCutoff r z) * ‖z‖ ^ (-σ)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : Point n) hr] with y hy
    rw [radialCutoff_eq_one hr (by simpa [dist_zero_right] using (mem_ball.mp hy).le),
      sub_self, zero_mul]
  · have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Point n => ‖x‖) z :=
      contDiffAt_id.norm ℝ hz
    exact (contDiffAt_const.sub (radialCutoff_contDiff r).contDiffAt).mul
      ((Real.contDiffAt_rpow_const_of_ne (norm_ne_zero_iff.mpr hz)).comp z hn)

theorem far_smooth (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothFar (n := n) σ) :=
  offCenterCut_smooth σ zero_lt_one

theorem far_outside (σ : ℝ) {z : Point n} (hz : 2 < ‖z‖) :
    smoothFar σ z = ‖z‖ ^ (-σ) := by
  rw [smoothFar, radialCutoff_eq_zero_of_le_norm zero_lt_one (by simpa using hz.le),
    sub_zero, one_mul]

theorem far_scale (σ : ℝ) (a : List (Fin n)) {z : Point n} {t : ℝ}
    (ht : 0 < t) (hz : 2 < ‖z‖) (hw : 2 < ‖t • z‖) :
    iteratedPartialDeriv a (smoothFar σ) (t • z) =
      t ^ (-σ - a.length) * iteratedPartialDeriv a (smoothFar σ) z := by
  have he : (fun y : Point n => smoothFar σ (t • y)) =ᶠ[𝓝 z]
      (t ^ (-σ)) • (smoothFar (n := n) σ) := by
    filter_upwards [(isOpen_lt (continuous_const (y := (2:ℝ))) continuous_norm).mem_nhds hz,
      (isOpen_lt (continuous_const (y := (2:ℝ))) (show Continuous (fun x : Point n => t • x) by fun_prop).norm).mem_nhds hw]
      with y hy hy'
    change 2 < ‖y‖ at hy
    change 2 < ‖t • y‖ at hy'
    rw [Pi.smul_apply, far_outside σ hy', far_outside σ hy, norm_smul,
      Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg _), smul_eq_mul]
  have h := (he.iteratedPartialDeriv a).eq_of_nhds
  rw [iteratedPartialDeriv_comp_const_smul a (far_smooth σ)] at h
  have hg := congrFun (iteratedPartialDeriv_const_smul (t ^ (-σ)) a (smoothFar σ)) z
  rw [Real.rpow_sub ht, Real.rpow_natCast, div_mul_eq_mul_div]
  apply (eq_div_iff (pow_ne_zero _ ht.ne')).mpr
  rw [mul_comm]
  exact h.trans hg

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.offCenterCut_smooth
#print axioms EAS.HomogeneousInterpolation.far_smooth
#print axioms EAS.HomogeneousInterpolation.far_outside
#print axioms EAS.HomogeneousInterpolation.far_scale
