import EAS.AlignmentGradient

namespace EAS.AlignmentGradientBound

open MeasureTheory
open scoped NNReal

/-- The expected uniform W¹,∞ bound for each coordinate derivative. -/
theorem gradient_abs_le {d : ℕ} {σ M : ℝ} {K : ℝ≥0}
    (i : Fin (d + 1)) {ρ v : OriginSpace d → ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) (hv : LipschitzWith K v)
    (x : OriginSpace d) (dv : ℝ) (hDv : |dv| ≤ (K : ℝ)) :
    |EAS.AlignmentDerivativeLimit.gradient i σ ρ v x dv| ≤
      (σ + 1) * (K : ℝ) *
        (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|) := by
  have hG := EAS.AlignmentIntegrability.gradient_integral_bound i hσ hdim hρ hM hv x
  have hB := EAS.SingularConvolution.norm_convolution_le hσ hdim hρ hM x
  dsimp only [EAS.AlignmentDerivativeLimit.gradient]
  calc
    _ ≤ |-σ * ∫ y, EAS.AlignmentIntegrability.gradientTerm i σ ρ v x y| +
        |dv * EAS.SingularConvolution.convolution σ ρ x| := abs_sub _ _
    _ = σ * |∫ y, EAS.AlignmentIntegrability.gradientTerm i σ ρ v x y| +
        |dv| * |EAS.SingularConvolution.convolution σ ρ x| := by
      simp only [abs_mul, abs_neg, abs_of_nonneg hσ]
    _ ≤ σ * ((K : ℝ) * (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|)) +
        (K : ℝ) * (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|) :=
      add_le_add (mul_le_mul_of_nonneg_left hG hσ) (mul_le_mul hDv hB (abs_nonneg _) K.coe_nonneg)
    _ = _ := by ring

/-- The singular alignment is uniformly Lipschitz on each coordinate
line, providing the local spatial Lipschitz input in the origin assembly. -/
theorem alignment_axis_lipschitz {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
    (i : Fin (d + 1)) {ρ v : OriginSpace d → ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hv : LipschitzWith K v) (hU : ∀ y, |v y| ≤ U)
    (x : OriginSpace d) (dv : ℝ → ℝ)
    (hvD : ∀ s, HasDerivAt (fun r => v (EAS.RegularizedAlignment.axis i x r)) (dv s) s) :
    LipschitzWith (Real.toNNReal ((σ + 1) * (K : ℝ) *
      (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|)))
      (fun s => EAS.AlignmentIntegrability.alignment σ ρ v (EAS.RegularizedAlignment.axis i x s)) := by
  have hLip : LipschitzWith K (fun s => v (EAS.RegularizedAlignment.axis i x s)) := by
    simpa only [mul_one, Function.comp_def] using hv.comp (EAS.AlignmentGradient.axis_lipschitz i x)
  have hDv (s : ℝ) : |dv s| ≤ (K : ℝ) := by
    simpa only [Real.norm_eq_abs] using (hvD s).le_of_lipschitz hLip
  have hB0 : 0 ≤ M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y| :=
    (abs_nonneg _).trans (EAS.SingularConvolution.norm_convolution_le hσ hdim hρ hM x)
  have hL0 : 0 ≤ (σ + 1) * (K : ℝ) *
      (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|) := by positivity
  have hd (s : ℝ) := EAS.AlignmentGradient.derivative_along_axis i hσ hdim hρ hM hv hU x dv hvD s
  apply lipschitzWith_of_nnnorm_deriv_le (fun s => (hd s).differentiableAt)
  intro s
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hL0, (hd s).deriv, Real.norm_eq_abs]
  exact gradient_abs_le i hσ hdim hρ hM hv (EAS.RegularizedAlignment.axis i x s) (dv s) (hDv s)

end EAS.AlignmentGradientBound

#print axioms EAS.AlignmentGradientBound.gradient_abs_le
#print axioms EAS.AlignmentGradientBound.alignment_axis_lipschitz
