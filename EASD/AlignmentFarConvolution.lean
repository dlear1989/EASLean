import EASD.AlignmentPhysicalSplit
open MeasureTheory Metric Set SobolevSpace.Approximation
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} [NeZero n] {σ : ℝ}

omit [NeZero n] in
theorem far_convolution_identity {V : ℝ} (hs : 0 ≤ σ)
    {ρ : Point n → ℝ} {u : Point n → Point n}
    (hi : Integrable ρ) (hc : Continuous u) (hu : ∀ y, ‖u y‖ ≤ V) (x : Point n) :
    Integrable (fun y => smoothFar σ (x-y) * ρ y) ∧
    Integrable (fun y => smoothFar σ (x-y) • (ρ y • u y)) ∧
    (∫ y, kernelForce (smoothFar σ) ρ u x y) =
      (∫ y, smoothFar σ (x-y) • (ρ y • u y)) - (∫ y, smoothFar σ (x-y) * ρ y) • u x := by
  have hk : Measurable (smoothFar (n := n) σ) :=
    (measurable_const.sub (radialCutoff_contDiff _).continuous.measurable).mul
      (measurable_id.norm.pow_const _)
  have h : Integrable (fun y => smoothFar σ (x-y) * ρ y) := by
    refine hi.mono ((hk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (smoothFar_bound hs _)
  have h2 := h.smul_const (u x)
  have h1 := (far_force_zero hs hi hc hu x).1
  have he : (fun y => smoothFar σ (x-y) • (ρ y • u y)) =
      fun y => kernelForce (smoothFar σ) ρ u x y + (smoothFar σ (x-y) * ρ y) • u x := by
    funext y
    rw [kernelForce, smul_sub, sub_add_cancel, mul_smul]
  rw [he, integral_add h1 h2, integral_smul_const, add_sub_cancel_right]
  exact ⟨h,h1.add h2,rfl⟩

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.far_convolution_identity
