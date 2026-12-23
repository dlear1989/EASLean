import EASD.BoundedConvolutionDuality

open MeasureTheory FourierTransform
open scoped ENNReal Convolution SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

lemma schwartz_inverse_at {n : ℕ} (f : 𝓢(Euclid n, ℂ)) (x : Euclid n) :
    (𝓕⁻ f : 𝓢(Euclid n, ℂ)) x = (𝓕 f : 𝓢(Euclid n, ℂ)) (-x) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]
  exact Real.fourierInv_eq_fourier_neg f x

lemma schwartz_fourier_twice {n : ℕ} (f : 𝓢(Euclid n, ℂ)) (x : Euclid n) :
    (𝓕 (𝓕 f) : 𝓢(Euclid n, ℂ)) x = f (-x) := by
  have h := congrArg (fun g : 𝓢(Euclid n, ℂ) => g (-x)) (fourierInv_fourier_eq (F := 𝓢(Euclid n, ℂ)) f)
  simpa only [schwartz_inverse_at, neg_neg] using h

/-- The transpose convolution kernel for a Fourier multiplier, including its reflection. -/
theorem schwartz_multiplier_test {n : ℕ} (χ φ : 𝓢(Euclid n, ℂ)) (y : Euclid n) :
    (𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ (𝓕⁻ φ)) :
      𝓢(Euclid n, ℂ)) y = ∫ x, φ x * (𝓕⁻ χ : 𝓢(Euclid n, ℂ)) (x - y) := by
  let ψ := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ (𝓕⁻ φ)
  have hp : ((SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
      (𝓕 (𝓕 χ)) (𝓕 φ)) : Euclid n → ℂ) = fun x => ψ (-x) := by
    funext x
    simp only [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
      schwartz_fourier_twice, ψ, schwartz_inverse_at, neg_neg]
  have hc : SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 χ) φ = 𝓕 ψ := by
    ext x
    change (𝓕⁻ (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
      (𝓕 (𝓕 χ)) (𝓕 φ)) : 𝓢(Euclid n, ℂ)) x = (𝓕 ψ : 𝓢(Euclid n, ℂ)) x
    rw [SchwartzMap.fourierInv_coe, hp, Real.fourierInv_eq_fourier_comp_neg]
    simp only [neg_neg]
    rw [SchwartzMap.fourier_coe]
  rw [← hc, SchwartzMap.convolution_apply, convolution_eq_swap]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ContinuousLinearMap.mul_apply', schwartz_inverse_at]
  rw [mul_comm]
  congr 2
  abel

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.schwartz_multiplier_test
