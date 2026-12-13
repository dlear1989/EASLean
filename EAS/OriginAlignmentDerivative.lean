import EAS.AlignmentGradient
import EAS.OriginAssembly

namespace EAS.OriginAlignmentDerivative

open MeasureTheory
open scoped NNReal

/-- The singular alignment-gradient formula evaluated at the stationary
origin. This is the analytic alignment input in the longitudinal identity. -/
theorem scalar_at_origin {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
    (i : Fin (d + 1)) {ρ v : OriginSpace d → ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hv : LipschitzWith K v) (hv0 : v 0 = 0) (hU : ∀ y, |v y| ≤ U)
    (dv : ℝ → ℝ)
    (hvD : ∀ s, HasDerivAt (fun r : ℝ => v (r • EuclideanSpace.single i 1)) (dv s) s) :
    HasDerivAt (fun s : ℝ => EAS.AlignmentIntegrability.alignment σ ρ v
      (s • EuclideanSpace.single i 1))
      (σ * (∫ y : OriginSpace d, (y i * v y) * ρ y / (‖y‖ ^ (σ + 2))) -
        dv 0 * EAS.originConvolution σ ρ) 0 := by
  have hvD' (s : ℝ) : HasDerivAt
      (fun r => v (EAS.RegularizedAlignment.axis i (0 : OriginSpace d) r)) (dv s) s := by
    simpa only [EAS.RegularizedAlignment.axis, zero_add] using hvD s
  have h := EAS.AlignmentGradient.derivative_along_axis i hσ hdim hρ hM hv hU 0 dv hvD' 0
  have hgrad : EAS.AlignmentDerivativeLimit.gradient i σ ρ v 0 (dv 0) =
      σ * (∫ y : OriginSpace d, (y i * v y) * ρ y / (‖y‖ ^ (σ + 2))) -
        dv 0 * EAS.originConvolution σ ρ := by
    have heq : EAS.AlignmentIntegrability.gradientTerm i σ ρ v 0 =
        fun y => -((y i * v y) * ρ y / (‖y‖ ^ (σ + 2))) := by
      funext y
      dsimp only [EAS.AlignmentIntegrability.gradientTerm]
      simp only [PiLp.zero_apply, zero_sub, hv0, sub_zero, norm_neg]
      ring
    have hb : EAS.SingularConvolution.convolution σ ρ 0 = EAS.originConvolution σ ρ := by
      simp only [EAS.SingularConvolution.convolution, EAS.originConvolution, zero_sub, norm_neg]
    dsimp only [EAS.AlignmentDerivativeLimit.gradient]
    rw [heq, integral_neg, hb]
    ring
  have ha0 : EAS.RegularizedAlignment.axis i (0 : OriginSpace d) 0 = 0 := by
    simp only [EAS.RegularizedAlignment.axis, zero_smul, add_zero]
  rw [ha0, hgrad] at h
  simpa only [EAS.RegularizedAlignment.axis, zero_add] using h

/-- A vector Lipschitz bound supplies the same bound on each component. -/
theorem component_lipschitz {d : ℕ} (j : Fin (d + 1))
    {u : OriginSpace d → OriginSpace d} {K : ℝ≥0} (hu : LipschitzWith K u) :
    LipschitzWith K (fun y => (u y) j) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ = ‖(u x - u y) j‖ := by simp only [Real.dist_eq, PiLp.sub_apply, Real.norm_eq_abs]
    _ ≤ ‖u x - u y‖ := PiLp.norm_apply_le _ _
    _ ≤ _ := by simpa only [dist_eq_norm] using hu.dist_le_mul x y

/-- First-coordinate version using the actual vector velocity and the
coordinate flux already used by the Riccati assembly. -/
theorem longitudinal_at_origin {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
    {ρ : OriginSpace d → ℝ} {u : OriginSpace d → OriginSpace d}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hu : LipschitzWith K u) (hu0 : u 0 = 0) (hU : ∀ y, ‖u y‖ ≤ U)
    (dv : ℝ → ℝ)
    (hD : ∀ s, HasDerivAt
      (fun r : ℝ => (u (r • EuclideanSpace.single (0 : Fin (d + 1)) 1)) 0) (dv s) s) :
    HasDerivAt (fun s : ℝ => EAS.AlignmentIntegrability.alignment σ ρ
      (fun y => (u y) 0) (s • EuclideanSpace.single (0 : Fin (d + 1)) 1))
      (σ * EAS.OriginAssembly.coordinateFlux σ ρ u 0 -
        dv 0 * EAS.originConvolution σ ρ) 0 := by
  have hUb (y : OriginSpace d) : |(u y) 0| ≤ U := by
    have hc : |(u y) 0| ≤ ‖u y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u y) 0
    exact hc.trans (hU y)
  exact scalar_at_origin 0 hσ hdim hρ hM (component_lipschitz 0 hu)
    (by simp only [hu0, PiLp.zero_apply]) hUb dv hD

end EAS.OriginAlignmentDerivative

#print axioms EAS.OriginAlignmentDerivative.scalar_at_origin
#print axioms EAS.OriginAlignmentDerivative.longitudinal_at_origin
