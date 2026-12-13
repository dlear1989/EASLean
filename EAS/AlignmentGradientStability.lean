import EAS.AlignmentGradientBound
import EAS.AlignmentContinuity

namespace EAS.AlignmentGradientStability

open MeasureTheory
open scoped NNReal

/-- Bilinear difference identity for the actual singular gradient formula.
The velocity increment remains inside each singular derivative integral. -/
theorem sub_eq {d : ℕ} {σ M₁ M₀ MD : ℝ} {K₁ K₀ KD : ℝ≥0}
    (i : Fin (d + 1)) (ρ₁ ρ₀ v₁ v₀ : OriginSpace d → ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ₁ : Integrable ρ₁) (hρ₀ : Integrable ρ₀)
    (hM₁ : ∀ y, |ρ₁ y| ≤ M₁) (hM₀ : ∀ y, |ρ₀ y| ≤ M₀)
    (hMD : ∀ y, |ρ₁ y - ρ₀ y| ≤ MD)
    (hv₁ : LipschitzWith K₁ v₁) (hv₀ : LipschitzWith K₀ v₀)
    (hvD : LipschitzWith KD (fun y => v₁ y - v₀ y))
    (x : OriginSpace d) (dv₁ dv₀ : ℝ) :
    EAS.AlignmentDerivativeLimit.gradient i σ ρ₁ v₁ x dv₁ -
      EAS.AlignmentDerivativeLimit.gradient i σ ρ₀ v₀ x dv₀ =
    EAS.AlignmentDerivativeLimit.gradient i σ (fun y => ρ₁ y - ρ₀ y) v₁ x dv₁ +
      EAS.AlignmentDerivativeLimit.gradient i σ ρ₀ (fun y => v₁ y - v₀ y) x (dv₁ - dv₀) := by
  have h1 := EAS.AlignmentIntegrability.gradientTerm_integrable i hσ hdim hρ₁ hM₁ hv₁ x
  have h0 := EAS.AlignmentIntegrability.gradientTerm_integrable i hσ hdim hρ₀ hM₀ hv₀ x
  have hD := EAS.AlignmentIntegrability.gradientTerm_integrable i hσ hdim (hρ₁.sub hρ₀) hMD hv₁ x
  have hV := EAS.AlignmentIntegrability.gradientTerm_integrable i hσ hdim hρ₀ hM₀ hvD x
  have heq : (fun y => EAS.AlignmentIntegrability.gradientTerm i σ ρ₁ v₁ x y -
      EAS.AlignmentIntegrability.gradientTerm i σ ρ₀ v₀ x y) =
      (fun y => EAS.AlignmentIntegrability.gradientTerm i σ (fun z => ρ₁ z - ρ₀ z) v₁ x y +
        EAS.AlignmentIntegrability.gradientTerm i σ ρ₀ (fun z => v₁ z - v₀ z) x y) := by
    funext y
    unfold EAS.AlignmentIntegrability.gradientTerm
    ring
  have hgrad : (∫ y, EAS.AlignmentIntegrability.gradientTerm i σ ρ₁ v₁ x y) -
      (∫ y, EAS.AlignmentIntegrability.gradientTerm i σ ρ₀ v₀ x y) =
      (∫ y, EAS.AlignmentIntegrability.gradientTerm i σ (fun z => ρ₁ z - ρ₀ z) v₁ x y) +
        ∫ y, EAS.AlignmentIntegrability.gradientTerm i σ ρ₀ (fun z => v₁ z - v₀ z) x y := by
    rw [← integral_sub h1 h0, heq]
    exact integral_add hD hV
  have hk1 := EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ₁ hM₁ x
  have hk0 := EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ₀ hM₀ x
  have hconv : EAS.SingularConvolution.convolution σ (fun y => ρ₁ y - ρ₀ y) x =
      EAS.SingularConvolution.convolution σ ρ₁ x - EAS.SingularConvolution.convolution σ ρ₀ x := by
    unfold EAS.SingularConvolution.convolution
    rw [← integral_sub hk1 hk0]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by ring)
  unfold EAS.AlignmentDerivativeLimit.gradient
  rw [hconv]
  linear_combination -σ * hgrad

/-- The uniform derivative part of the force-difference estimate used by
classical uniqueness. The small quantities are the density difference in
L1 and L∞ and the Lipschitz norm of the velocity difference. -/
theorem sub_bound {d : ℕ} {σ M₁ M₀ MD : ℝ} {K₁ K₀ KD : ℝ≥0}
    (i : Fin (d + 1)) (ρ₁ ρ₀ v₁ v₀ : OriginSpace d → ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ₁ : Integrable ρ₁) (hρ₀ : Integrable ρ₀)
    (hM₁ : ∀ y, |ρ₁ y| ≤ M₁) (hM₀ : ∀ y, |ρ₀ y| ≤ M₀)
    (hMD : ∀ y, |ρ₁ y - ρ₀ y| ≤ MD)
    (hv₁ : LipschitzWith K₁ v₁) (hv₀ : LipschitzWith K₀ v₀)
    (hvD : LipschitzWith KD (fun y => v₁ y - v₀ y))
    (x : OriginSpace d) (dv₁ dv₀ : ℝ)
    (hdv₁ : |dv₁| ≤ (K₁ : ℝ)) (hdvD : |dv₁ - dv₀| ≤ (KD : ℝ)) :
    |EAS.AlignmentDerivativeLimit.gradient i σ ρ₁ v₁ x dv₁ -
      EAS.AlignmentDerivativeLimit.gradient i σ ρ₀ v₀ x dv₀| ≤
      (σ + 1) * (K₁ : ℝ) * (MD * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₁ y - ρ₀ y|) +
      (σ + 1) * (KD : ℝ) * (M₀ * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₀ y|) := by
  rw [sub_eq i ρ₁ ρ₀ v₁ v₀ hσ hdim hρ₁ hρ₀ hM₁ hM₀ hMD hv₁ hv₀ hvD]
  exact (abs_add_le _ _).trans (add_le_add
    (EAS.AlignmentGradientBound.gradient_abs_le i hσ hdim (hρ₁.sub hρ₀) hMD hv₁ x dv₁ hdv₁)
    (EAS.AlignmentGradientBound.gradient_abs_le i hσ hdim hρ₀ hM₀ hvD x (dv₁ - dv₀) hdvD))

end EAS.AlignmentGradientStability

#print axioms EAS.AlignmentGradientStability.sub_eq
#print axioms EAS.AlignmentGradientStability.sub_bound
