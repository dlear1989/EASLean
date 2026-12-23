import EASD.NearSingularParts
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}

theorem near_compact_parts [NeZero n] (hs : 0 < σ) (hd : σ < n)
    (g : Point n → ℝ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hz : g 0 = 0) (v : Point n) :
    (∫ z, smoothNear σ z * fderiv ℝ g z v) =
      -∫ z, fderiv ℝ (smoothNear σ) z v * g z := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport (fderiv ℝ g)) from hc.fderiv ℝ).exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  have hb (x : Point n) : ‖fderiv ℝ g x‖ ≤ |B| := by
    by_cases h : x ∈ tsupport (fderiv ℝ g)
    · exact (hB x h).trans (le_abs_self _)
    · rw [image_eq_zero_of_notMem_tsupport h, norm_zero]
      exact abs_nonneg _
  apply near_singular_parts hs hd g hg v (M := |B| + |B| * ‖v‖) (by positivity)
  · intro z
    have hh := (convex_univ (𝕜 := ℝ) (E := Point n)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hg.differentiable one_ne_zero x) (fun x _ => hb x) (mem_univ 0) (mem_univ z)
    rw [hz, sub_zero, sub_zero, mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
  · intro z
    exact ((fderiv ℝ g z).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right (hb z) (norm_nonneg v)).trans (le_add_of_nonneg_left (abs_nonneg _)))

theorem near_increment_parts [NeZero n] (hs : 0 < σ) (hd : σ < n)
    (φ u : Point n → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hu : ContDiff ℝ 1 u) (y v : Point n) :
    (∫ z, smoothNear σ z * fderiv ℝ (fun w => φ (y+w) * (u y - u (y+w))) z v) =
      -∫ z, fderiv ℝ (smoothNear σ) z v * (φ (y+z) * (u y - u (y+z))) := by
  have ht : ContDiff ℝ 1 (fun w : Point n => y+w) := contDiff_const.add contDiff_id
  exact near_compact_parts hs hd _ ((hφ.comp ht).mul (contDiff_const.sub (hu.comp ht)))
    (hc.comp_homeomorph (Homeomorph.addLeft y)).mul_right (by simp) v

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.near_compact_parts
#print axioms EAS.HomogeneousInterpolation.near_increment_parts
