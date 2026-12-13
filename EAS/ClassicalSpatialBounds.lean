import EAS.OriginLongitudinalFields

namespace EAS.ClassicalSpatialBounds

open scoped NNReal

/-- The mean-value bound for a genuine uniformly bounded Fréchet derivative. -/
theorem lipschitz_of_derivative_bound {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : OriginSpace d → F) (Df : OriginSpace d → OriginSpace d →L[ℝ] F)
    (hDf : ∀ y, HasFDerivAt f (Df y) y) {K : ℝ≥0}
    (hK : ∀ y, ‖Df y‖ ≤ (K : ℝ)) : LipschitzWith K f := by
  apply lipschitzWith_of_nnnorm_fderiv_le (fun y => (hDf y).differentiableAt)
  intro y
  rw [← NNReal.coe_le_coe, coe_nnnorm, (hDf y).fderiv]
  exact hK y

/-- The coordinate axis has Lipschitz constant one. -/
theorem axis_lipschitz (d : ℕ) : LipschitzWith 1 (EAS.OriginLongitudinalFields.axis (d := d)) := by
  have h := EAS.AlignmentGradient.axis_lipschitz (0 : Fin (d + 1)) (0 : OriginSpace d)
  convert h using 1
  ext s k
  simp [EAS.RegularizedAlignment.axis, EAS.OriginLongitudinalFields.axis]

/-- Evaluating a matrix-valued derivative on unit coordinate vectors
and taking a component preserves its Lipschitz constant. -/
theorem derivative_component_lipschitz {d : ℕ}
    (A : OriginSpace d → (OriginSpace d →L[ℝ] OriginSpace d))
    {K : ℝ≥0} (hA : LipschitzWith K A) (i j : Fin (d + 1)) :
    LipschitzWith K (fun y => (A y (EuclideanSpace.single i 1)) j) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ = ‖((A x - A y) (EuclideanSpace.single i 1)) j‖ := by
      simp only [Real.dist_eq, Real.norm_eq_abs, ContinuousLinearMap.sub_apply, PiLp.sub_apply]
    _ ≤ ‖(A x - A y) (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖A x - A y‖ * ‖(EuclideanSpace.single i (1 : ℝ) : OriginSpace d)‖ :=
      (A x - A y).le_opNorm _
    _ ≤ _ := by
      simpa [dist_eq_norm] using hA.dist_le_mul x y

theorem derivative_component_bound {d : ℕ}
    (A : OriginSpace d →L[ℝ] OriginSpace d) (i j : Fin (d + 1)) :
    |(A (EuclideanSpace.single i 1)) j| ≤ ‖A‖ := by
  have h := (PiLp.norm_apply_le (A (EuclideanSpace.single i (1 : ℝ))) j).trans (A.le_opNorm _)
  simpa only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one] using h

end EAS.ClassicalSpatialBounds

#print axioms EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound
#print axioms EAS.ClassicalSpatialBounds.derivative_component_lipschitz
