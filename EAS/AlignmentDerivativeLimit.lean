import EAS.RegularizedAlignment
import EAS.AlignmentDerivativeError

namespace EAS.AlignmentDerivativeLimit

open MeasureTheory Set Metric
open scoped NNReal

noncomputable def gradient {d : ℕ} (i : Fin (d + 1)) (σ : ℝ)
    (ρ v : OriginSpace d → ℝ) (x : OriginSpace d) (dv : ℝ) : ℝ :=
  -σ * (∫ y, EAS.AlignmentIntegrability.gradientTerm i σ ρ v x y) -
    dv * EAS.SingularConvolution.convolution σ ρ x

/-- The regularized derivative splits into the cutoff error, the main
singular derivative integral, and the damping term. -/
theorem regularized_derivative_eq {d : ℕ} {σ M C ε : ℝ} {K : ℝ≥0}
    (i : Fin (d + 1)) {ρ v : OriginSpace d → ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hε : 0 < ε) (hC0 : 0 ≤ C)
    (hC : ∀ z : OriginSpace d, ‖fderiv ℝ (EAS.AlignmentCutoffs.profile d) z‖ ≤ C)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) (hv : LipschitzWith K v)
    (x : OriginSpace d) (dv : ℝ) :
    (∫ y, EAS.RegularizedAlignment.derivativeIntegrand i ε σ ρ v x dv y) =
      (∫ y, EAS.AlignmentDerivativeError.errorTerm i ε σ ρ v x y) -
      σ * (∫ y, EAS.AlignmentCutoffs.cutoff ε (x - y) *
        EAS.AlignmentIntegrability.gradientTerm i σ ρ v x y) -
      dv * (∫ y, EAS.AlignmentCutoffs.cutoff ε (x - y) * (‖x - y‖ ^ (-σ) * ρ y)) := by
  have hχ : Continuous (fun y : OriginSpace d => EAS.AlignmentCutoffs.cutoff ε (x - y)) :=
    (EAS.AlignmentCutoffs.cutoff_smooth ε).continuous.comp (continuous_const.sub continuous_id)
  have hb : ∀ᵐ y ∂volume, ‖EAS.AlignmentCutoffs.cutoff ε (x - y)‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (EAS.AlignmentCutoffs.cutoff_bounds ε (x - y)).1]
      exact (EAS.AlignmentCutoffs.cutoff_bounds ε (x - y)).2)
  have hG := (EAS.AlignmentIntegrability.gradientTerm_integrable i hσ hdim hρ hM hv x).bdd_mul
    hχ.aestronglyMeasurable hb
  have hB := (EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ hM x).bdd_mul
    hχ.aestronglyMeasurable hb
  have hE := (EAS.AlignmentDerivativeError.integral_error_bound i hdim hε hC0 hC hρ hM hv x).1
  have heq : EAS.RegularizedAlignment.derivativeIntegrand i ε σ ρ v x dv = fun y =>
      EAS.AlignmentDerivativeError.errorTerm i ε σ ρ v x y -
      σ * (EAS.AlignmentCutoffs.cutoff ε (x - y) *
        EAS.AlignmentIntegrability.gradientTerm i σ ρ v x y) -
      dv * (EAS.AlignmentCutoffs.cutoff ε (x - y) * (‖x - y‖ ^ (-σ) * ρ y)) := by
    funext y
    dsimp only [EAS.RegularizedAlignment.derivativeIntegrand,
      EAS.RegularizedKernel.directionalDerivative, EAS.RegularizedKernel.kernel,
      EAS.AlignmentDerivativeError.errorTerm, EAS.AlignmentIntegrability.gradientTerm]
    simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, PiLp.sub_apply]
    ring
  rw [heq]
  dsimp only
  have hs1 := integral_sub (hE.sub (hG.const_mul σ)) (hB.const_mul dv)
  have hs2 := integral_sub hE (hG.const_mul σ)
  simp only [Pi.sub_apply, integral_const_mul] at hs1 hs2
  rw [hs2] at hs1
  exact hs1

/-- All three regularization errors vanish uniformly at order ε^(n-σ). -/
theorem derivative_error_bound {d : ℕ} {σ M C ε : ℝ} {K : ℝ≥0}
    (i : Fin (d + 1)) {ρ v : OriginSpace d → ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hε : 0 < ε) (hC0 : 0 ≤ C)
    (hC : ∀ z : OriginSpace d, ‖fderiv ℝ (EAS.AlignmentCutoffs.profile d) z‖ ≤ C)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) (hv : LipschitzWith K v)
    (x : OriginSpace d) (dv : ℝ) (hDv : |dv| ≤ (K : ℝ)) :
    |(∫ y, EAS.RegularizedAlignment.derivativeIntegrand i ε σ ρ v x dv y) -
      gradient i σ ρ v x dv| ≤
      ((2 * C + σ + 1) * (K : ℝ) * M) * ε ^ (((d + 1 : ℕ) : ℝ) - σ) *
        (∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ)) := by
  have hE := (EAS.AlignmentDerivativeError.integral_error_bound i hdim hε hC0 hC hρ hM hv x).2
  have hG := EAS.AlignmentCutoffErrors.gradient_error i hσ hdim hε hρ hM hv x
  have hB := EAS.AlignmentCutoffErrors.convolution_error hσ hdim hε hρ hM x
  rw [regularized_derivative_eq i hσ hdim hε hC0 hC hρ hM hv x dv]
  dsimp only [gradient]
  have heq :
      (∫ y, EAS.AlignmentDerivativeError.errorTerm i ε σ ρ v x y) -
      σ * (∫ y, EAS.AlignmentCutoffs.cutoff ε (x - y) *
        EAS.AlignmentIntegrability.gradientTerm i σ ρ v x y) -
      dv * (∫ y, EAS.AlignmentCutoffs.cutoff ε (x - y) * (‖x - y‖ ^ (-σ) * ρ y)) -
      (-σ * (∫ y, EAS.AlignmentIntegrability.gradientTerm i σ ρ v x y) -
        dv * EAS.SingularConvolution.convolution σ ρ x) =
      (∫ y, EAS.AlignmentDerivativeError.errorTerm i ε σ ρ v x y) -
      σ * ((∫ y, EAS.AlignmentCutoffs.cutoff ε (x - y) *
        EAS.AlignmentIntegrability.gradientTerm i σ ρ v x y) -
        ∫ y, EAS.AlignmentIntegrability.gradientTerm i σ ρ v x y) -
      dv * ((∫ y, EAS.AlignmentCutoffs.cutoff ε (x - y) * (‖x - y‖ ^ (-σ) * ρ y)) -
        EAS.SingularConvolution.convolution σ ρ x) := by ring
  rw [heq]
  have hab (A B D : ℝ) : |A - σ * B - dv * D| ≤ |A| + σ * |B| + |dv| * |D| := by
    calc
      _ ≤ |A - σ * B| + |dv * D| := abs_sub _ _
      _ ≤ (|A| + |σ * B|) + |dv * D| := add_le_add (abs_sub _ _) le_rfl
      _ = _ := by simp only [abs_mul, abs_of_nonneg hσ]
  apply (hab _ _ _).trans
  have hmul := mul_le_mul hDv hB (abs_nonneg _) K.coe_nonneg
  have hsum := add_le_add (add_le_add hE (mul_le_mul_of_nonneg_left hG hσ)) hmul
  convert hsum using 1
  ring

end EAS.AlignmentDerivativeLimit

#print axioms EAS.AlignmentDerivativeLimit.regularized_derivative_eq
#print axioms EAS.AlignmentDerivativeLimit.derivative_error_bound
