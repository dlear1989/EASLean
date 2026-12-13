import EAS.AlignmentGradientStability
import EAS.CoordinateLipschitz
import EAS.ClassicalForceDifferenceBound

namespace EAS.AlignmentDifferenceLipschitz

open MeasureTheory
open scoped NNReal

/-- The singular gradient difference gives a full spatial Lipschitz
bound, using actual coordinate derivatives and finite coordinate paths.
No differentiability of a moving singular kernel is assumed. -/
theorem bound {d : ℕ} {σ M₁ M₀ MD U₁ U₀ : ℝ} {K₁ K₀ KD : ℝ≥0}
    (ρ₁ ρ₀ v₁ v₀ : OriginSpace d → ℝ)
    (dv₁ dv₀ : Fin (d + 1) → OriginSpace d → ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ₁ : Integrable ρ₁) (hρ₀ : Integrable ρ₀)
    (hM₁ : ∀ y, |ρ₁ y| ≤ M₁) (hM₀ : ∀ y, |ρ₀ y| ≤ M₀)
    (hMD : ∀ y, |ρ₁ y - ρ₀ y| ≤ MD)
    (hv₁ : LipschitzWith K₁ v₁) (hv₀ : LipschitzWith K₀ v₀)
    (hvD : LipschitzWith KD (fun y => v₁ y - v₀ y))
    (hU₁ : ∀ y, |v₁ y| ≤ U₁) (hU₀ : ∀ y, |v₀ y| ≤ U₀)
    (hdv₁ : ∀ i x r, HasDerivAt (fun q => v₁ (EAS.RegularizedAlignment.axis i x q))
      (dv₁ i (EAS.RegularizedAlignment.axis i x r)) r)
    (hdv₀ : ∀ i x r, HasDerivAt (fun q => v₀ (EAS.RegularizedAlignment.axis i x q))
      (dv₀ i (EAS.RegularizedAlignment.axis i x r)) r)
    (hD₁ : ∀ i x, |dv₁ i x| ≤ (K₁ : ℝ))
    (hDD : ∀ i x, |dv₁ i x - dv₀ i x| ≤ (KD : ℝ)) :
    LipschitzWith (((d + 1 : ℕ) : ℝ≥0) * Real.toNNReal
      ((σ + 1) * (K₁ : ℝ) * (MD * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₁ y - ρ₀ y|) +
        (σ + 1) * (KD : ℝ) * (M₀ * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₀ y|)))
      (fun x => EAS.AlignmentIntegrability.alignment σ ρ₁ v₁ x -
        EAS.AlignmentIntegrability.alignment σ ρ₀ v₀ x) := by
  let B : ℝ := (σ + 1) * (K₁ : ℝ) * (MD * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₁ y - ρ₀ y|) +
    (σ + 1) * (KD : ℝ) * (M₀ * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₀ y|)
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  have hMD0 : 0 ≤ MD := (abs_nonneg _).trans (hMD 0)
  have hQ := EAS.ClassicalForceDifferenceBound.kernelMass_nonneg d σ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  apply EAS.CoordinateLipschitz.of_axes
  intro i x
  have h₁ (r : ℝ) := EAS.AlignmentGradient.derivative_along_axis i hσ hdim hρ₁ hM₁ hv₁ hU₁ x
    (fun q => dv₁ i (EAS.RegularizedAlignment.axis i x q)) (hdv₁ i x) r
  have h₀ (r : ℝ) := EAS.AlignmentGradient.derivative_along_axis i hσ hdim hρ₀ hM₀ hv₀ hU₀ x
    (fun q => dv₀ i (EAS.RegularizedAlignment.axis i x q)) (hdv₀ i x) r
  have hd (r : ℝ) : HasDerivAt
      (fun q => EAS.AlignmentIntegrability.alignment σ ρ₁ v₁ (EAS.RegularizedAlignment.axis i x q) -
        EAS.AlignmentIntegrability.alignment σ ρ₀ v₀ (EAS.RegularizedAlignment.axis i x q))
      (EAS.AlignmentDerivativeLimit.gradient i σ ρ₁ v₁ (EAS.RegularizedAlignment.axis i x r)
          (dv₁ i (EAS.RegularizedAlignment.axis i x r)) -
        EAS.AlignmentDerivativeLimit.gradient i σ ρ₀ v₀ (EAS.RegularizedAlignment.axis i x r)
          (dv₀ i (EAS.RegularizedAlignment.axis i x r))) r := (h₁ r).sub (h₀ r)
  apply lipschitzWith_of_nnnorm_deriv_le (fun r => (hd r).differentiableAt)
  intro r
  rw [← NNReal.coe_le_coe, coe_nnnorm, (hd r).deriv, Real.norm_eq_abs, Real.coe_toNNReal _ hB]
  exact EAS.AlignmentGradientStability.sub_bound i ρ₁ ρ₀ v₁ v₀ hσ hdim hρ₁ hρ₀ hM₁ hM₀ hMD hv₁ hv₀ hvD
    (EAS.RegularizedAlignment.axis i x r) _ _ (hD₁ i _) (hDD i _)

end EAS.AlignmentDifferenceLipschitz

#print axioms EAS.AlignmentDifferenceLipschitz.bound
