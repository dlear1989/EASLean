import EASD.SchwartzConvolutionTest
import Mathlib.Analysis.Distribution.TemperedDistribution

open MeasureTheory FourierTransform
open scoped ENNReal Convolution SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The Fourier low part of an L∞ datum is represented by the physical Schwartz
convolution. The assertion is expressed on every Schwartz test, without L¹ or L² of u. -/
theorem low_part_pairing {n : ℕ} (χ : 𝓢(Euclid n, ℂ))
    (u : Lp ℂ ⊤ (volume : Measure (Euclid n))) (φ : 𝓢(Euclid n, ℂ)) :
    (𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ (χ : Euclid n → ℂ)
      (𝓕 (u : 𝓢'(Euclid n, ℂ))))) φ =
      ∫ x, φ x * ((𝓕⁻ χ : 𝓢(Euclid n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) x := by
  have heq : SchwartzMap.smulLeftCLM ℂ χ (𝓕⁻ φ) =
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ (𝓕⁻ φ) := by
    ext x
    simp only [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth,
      SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
  rw [TemperedDistribution.fourierInv_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    heq, TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  simp only [smul_eq_mul, schwartz_multiplier_test]
  exact (bounded_convolution_test (𝓕⁻ χ) φ u).symm

/-- Uniform continuity of the same low part appearing in the distribution identity. -/
theorem low_part_uniform {n : ℕ} (χ : 𝓢(Euclid n, ℂ))
    (u : Lp ℂ ⊤ (volume : Measure (Euclid n))) :
    UniformContinuous ((𝓕⁻ χ : 𝓢(Euclid n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) := by
  have heq : ((𝓕⁻ χ : 𝓢(Euclid n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) =
      ((𝓕⁻ χ : 𝓢(Euclid n, ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] u) := by
    funext x
    rfl
  rw [heq]
  exact
    EAS.FrequencyDecomposition.schwartz_convolution_uniform
      (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ) u

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.low_part_pairing
#print axioms EAS.HomogeneousEmbedding.low_part_uniform
