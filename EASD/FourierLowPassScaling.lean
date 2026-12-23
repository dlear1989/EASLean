import EASD.LowPassConvolution
import EASD.FrequencyGraphSplit

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap Convolution

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Fourier inversion under dilation, with the dimension-dependent Jacobian.
No integrability of the original velocity is used. -/
theorem fourierInv_comp_dilation {n : ℕ} (f : Point n → ℂ)
    {R : ℝ} (hR : 0 < R) (x : Point n) :
    𝓕⁻ (fun ξ => f (R • ξ)) x = (R⁻¹ ^ n : ℝ) • 𝓕⁻ f (R⁻¹ • x) := by
  have hin (ξ : Point n) :
      inner ℝ (R • ξ) (R⁻¹ • x) = inner ℝ ξ x := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ hR.ne', one_mul]
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  calc
    _ = ∫ ξ : Point n, 𝐞 (inner ℝ (R • ξ) (R⁻¹ • x)) • f (R • ξ) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ξ => by simp only [hin])
    _ = |(R ^ Module.finrank ℝ (Point n))⁻¹| •
        ∫ ξ : Point n, 𝐞 (inner ℝ ξ (R⁻¹ • x)) • f ξ :=
      Measure.integral_comp_smul volume
        (fun ξ : Point n => 𝐞 (inner ℝ ξ (R⁻¹ • x)) • f ξ) R
    _ = _ := by
      rw [finrank_euclideanSpace_fin, abs_of_nonneg (by positivity), ← inv_pow]

/-- Frequency dilation as an actual Schwartz function. -/
def frequencyDilate {n : ℕ} (χ : 𝓢(Point n, ℂ)) {R : ℝ} (hR : 0 < R) :
    𝓢(Point n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.smulOfNeZero ℝ (Point n) R hR.ne')) χ

theorem frequencyDilate_apply {n : ℕ} (χ : 𝓢(Point n, ℂ))
    {R : ℝ} (hR : 0 < R) (ξ : Point n) :
    frequencyDilate χ hR ξ = χ (R • ξ) := rfl

/-- The inverse Fourier transform of the dilated cutoff is exactly the normalized
physical low-pass kernel, after taking the real part. -/
theorem frequencyDilate_inverse_real {n : ℕ} (χ : 𝓢(Point n, ℂ))
    {R : ℝ} (hR : 0 < R) :
    (fun x => ((𝓕⁻ (frequencyDilate χ hR) : 𝓢(Point n, ℂ)) x).re) =
      lowPassKernel ((𝓕⁻ χ : 𝓢(Point n, ℂ)).postcompCLM Complex.reCLM) R := by
  funext x
  change ((𝓕⁻ (frequencyDilate χ hR) : 𝓢(Point n, ℂ)) x).re =
    R⁻¹ ^ n * ((𝓕⁻ χ : 𝓢(Point n, ℂ)) (R⁻¹ • x)).re
  simp only [SchwartzMap.fourierInv_coe]
  change (𝓕⁻ (fun ξ => χ (R • ξ)) x).re = _
  rw [fourierInv_comp_dilation χ hR x]
  exact Complex.reCLM.map_smul (R⁻¹ ^ n : ℝ) _

/-- Taking the real part of a Schwartz convolution of a real datum commutes
with the convolution, without requiring the datum to be integrable. -/
theorem real_schwartz_convolution {n : ℕ} (K : 𝓢(Point n, ℂ))
    (u : Lp ℝ ∞ (volume : Measure (Point n))) :
    (fun x => ((K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (Complex.ofRealCLM.compLp u)) x).re) =
      (K.postcompCLM Complex.reCLM) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u := by
  have hw := PDE.integrable_polynomialWeight_smul_of_memLp le_top
    (Lp.memLp (Complex.ofRealCLM.compLp u))
  funext x
  rw [convolution_eq_swap, convolution_eq_swap]
  change Complex.reCLM (∫ y, K (x - y) * (Complex.ofRealCLM.compLp u) y) = _
  have hint : Integrable (fun y => K (x - y) * (Complex.ofRealCLM.compLp u) y) :=
    SchwartzMap.integrable_kernel (ContinuousLinearMap.mul ℝ ℂ) K hw x
  rw [← Complex.reCLM.integral_comp_comm hint]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp u] with y hy
  change (K (x - y) * (Complex.ofRealCLM.compLp u) y).re = (K (x - y)).re * u y
  rw [hy]
  simp

/-- The actual Fourier low part at scale R, on a bounded real datum, is the
physical convolution whose derivative decay was proved independently. -/
theorem scaled_low_convolution_real {n : ℕ} (χ : 𝓢(Point n, ℂ))
    (u : Lp ℝ ∞ (volume : Measure (Point n))) {R : ℝ} (hR : 0 < R) :
    (fun x => (((𝓕⁻ (frequencyDilate χ hR) : 𝓢(Point n, ℂ))
      ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (Complex.ofRealCLM.compLp u)) x).re) =
      (lowPassKernel ((𝓕⁻ χ : 𝓢(Point n, ℂ)).postcompCLM Complex.reCLM) R)
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u := by
  rw [real_schwartz_convolution]
  exact congrArg (fun f : Point n → ℝ => f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u)
    (frequencyDilate_inverse_real χ hR)

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.fourierInv_comp_dilation
#print axioms EAS.HomogeneousInterpolation.frequencyDilate_inverse_real

#print axioms EAS.HomogeneousInterpolation.real_schwartz_convolution
#print axioms EAS.HomogeneousInterpolation.scaled_low_convolution_real
