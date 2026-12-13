import EAS.ClassicalSpatialBounds

namespace EAS.SpatialOperatorProduct

open scoped NNReal BoundedContinuousFunction

/-- The spatial product estimate needed for the advective difference.
The small factor is the uniform/Lipschitz error of the transported field. -/
theorem lipschitz {d : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Kf Kg : ℝ≥0}
    (f : OriginSpace d →ᵇ (F →L[ℝ] G)) (g : OriginSpace d →ᵇ F)
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) :
    LipschitzWith (Real.toNNReal ((Kf : ℝ) * ‖g‖ + ‖f‖ * (Kg : ℝ)))
      (fun x => f x (g x)) := by
  have hnf : 0 ≤ ‖f‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
  have hng : 0 ≤ ‖g‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (by positivity)]
  have hfd : ‖f x - f y‖ ≤ (Kf : ℝ) * dist x y := by simpa only [dist_eq_norm] using hf.dist_le_mul x y
  have hgd : ‖g x - g y‖ ≤ (Kg : ℝ) * dist x y := by simpa only [dist_eq_norm] using hg.dist_le_mul x y
  have heq : f x (g x) - f y (g y) = (f x - f y) (g x) + f y (g x - g y) := by
    simp only [ContinuousLinearMap.sub_apply, map_sub]
    abel
  calc
    _ = ‖f x (g x) - f y (g y)‖ := dist_eq_norm _ _
    _ = ‖(f x - f y) (g x) + f y (g x - g y)‖ := congrArg norm heq
    _ ≤ ‖(f x - f y) (g x)‖ + ‖f y (g x - g y)‖ := norm_add_le _ _
    _ ≤ ‖f x - f y‖ * ‖g x‖ + ‖f y‖ * ‖g x - g y‖ :=
      add_le_add ((f x - f y).le_opNorm _) ((f y).le_opNorm _)
    _ ≤ ((Kf : ℝ) * dist x y) * ‖g‖ + ‖f‖ * ((Kg : ℝ) * dist x y) := by
      gcongr <;> first | exact g.norm_coe_le_norm x | exact f.norm_coe_le_norm y
    _ = _ := by ring

end EAS.SpatialOperatorProduct

#print axioms EAS.SpatialOperatorProduct.lipschitz
