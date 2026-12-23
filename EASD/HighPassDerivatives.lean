import EASD.HighPassL2
import EASD.ScaledFrequencySplit

open MeasureTheory FourierTransform SobolevSpace
open scoped ENNReal SchwartzMap Distributions

namespace EAS.HomogeneousEmbedding
noncomputable section

set_option maxHeartbeats 800000 in
/-- Every weak derivative of the actual high-pass part is the same high-pass
filter applied to the original derivative, and its L2 norm is contractive.
The original datum itself is allowed to be only LInfinity. -/
theorem highpass_weak_derivative_bound {n : ℕ} (R : ℝ)
    (u : Lp ℂ ∞ (volume : Measure (Point n)))
    (g h : Lp ℂ 2 (volume : Measure (Point n))) (α : List (Fin n))
    (hu : VectorValued.HasWeakDerivativeOn ⊤ α u g)
    (hh : (h : 𝓢'(Point n, ℂ)) =
      𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - (scaledCutoff R ξ : ℂ))
        (𝓕 (u : 𝓢'(Point n, ℂ))))) :
    ∃ w : Lp ℂ 2 (volume : Measure (Point n)),
      HasComplexWeakDerivativeOn Set.univ α h w ∧ ‖w‖ ≤ ‖g‖ := by
  let P : Point n → ℂ := fun ξ => ∏ j : Fin α.length,
    (2 * Real.pi * Complex.I) * (ξ (α.get j) : ℂ)
  have hP : P.HasTemperateGrowth := by
    apply Function.HasTemperateGrowth.prod
    intro j _
    exact (Function.HasTemperateGrowth.const _).mul
      (Complex.ofRealCLM.hasTemperateGrowth.comp (coordinate_temperate (α.get j)))
  obtain ⟨q, hq, hqnorm⟩ := scaled_highpass_L2_contraction R (𝓕 g)
  let w : Lp ℂ 2 (volume : Measure (Point n)) := 𝓕⁻ q
  refine ⟨w, (hasComplexWeakDerivativeOn_iff_temperedDerivative α h w).mpr ?_, ?_⟩
  · apply (fourierCLE ℂ 𝓢'(Point n, ℂ)).injective
    change 𝓕 (LineDeriv.iteratedLineDerivOp
      (fun j : Fin α.length => EuclideanSpace.single (α.get j) (1 : ℝ))
      (h : 𝓢'(Point n, ℂ))) = 𝓕 (w : 𝓢'(Point n, ℂ))
    have hder : 𝓕 (LineDeriv.iteratedLineDerivOp
        (fun j : Fin α.length => EuclideanSpace.single (α.get j) (1 : ℝ))
        (h : 𝓢'(Point n, ℂ))) =
        TemperedDistribution.smulLeftCLM ℂ P (𝓕 (h : 𝓢'(Point n, ℂ))) := by
      simpa [P, EuclideanSpace.inner_single_right] using
        TemperedDistribution.fourier_iteratedLineDerivOp_eq
          (fun j : Fin α.length => EuclideanSpace.single (α.get j) (1 : ℝ))
          (h : 𝓢'(Point n, ℂ))
    rw [hder, hh, fourier_fourierInv_eq]
    rw [tempered_multipliers_commute P _ hP (scaled_highpass_temperate R)]
    rw [fourier_weak_derivative_mixed α u g hu]
    rw [← hq]
    change (q : 𝓢'(Point n, ℂ)) = 𝓕 ((𝓕⁻ q : Lp ℂ 2 volume) : 𝓢'(Point n, ℂ))
    rw [← Lp.fourierInv_toTemperedDistribution_eq, fourier_fourierInv_eq]
  · calc
      ‖w‖ = ‖q‖ := (Lp.fourierTransformₗᵢ (Point n) ℂ).symm.norm_map q
      _ ≤ ‖𝓕 g‖ := hqnorm
      _ = ‖g‖ := Lp.norm_fourier_eq g

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.highpass_weak_derivative_bound
