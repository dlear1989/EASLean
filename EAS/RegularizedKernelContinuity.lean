import EAS.OriginDensityTest
import EAS.RegularizedKernelBounds

namespace EAS.RegularizedKernel

open MeasureTheory Set Metric Filter
open scoped Topology RealInnerProductSpace

/-- The existing smooth regularization includes continuity at zero. -/
theorem kernel_continuous {d : ℕ} {ε σ : ℝ} (hε : 0 < ε) :
    Continuous (kernel (d := d) ε σ) :=
  (EAS.OriginDensityTest.kernel_smooth hε σ).continuous

/-- Identify the explicit directional formula with the actual Frechet
 derivative of the smooth regularized kernel. -/
theorem fderiv_apply {d : ℕ} {ε σ : ℝ} (hε : 0 < ε) (z h : OriginSpace d) :
    fderiv ℝ (kernel ε σ) z h = directionalDerivative ε σ z h := by
  let f : ℝ → OriginSpace d := fun t => z + t • h
  have hf : HasDerivAt f h 0 := by
    convert (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const h) using 1 <;>
      simp only [f, zero_add, one_smul, id_eq]
    ext t i
    rfl
  have hs : ContDiff ℝ 1 (kernel (d := d) ε σ) := (EAS.OriginDensityTest.kernel_smooth hε σ).of_le (by simp)
  have h₁ := (hs.differentiable one_ne_zero (f 0)).hasFDerivAt.comp_hasDerivAt 0 hf
  have h₂ := along_curve (σ := σ) hε hf
  simpa only [f, zero_smul, add_zero] using h₁.unique h₂

/-- Continuity of the explicit regularized directional derivative follows
from smoothness and the verified Frechet derivative identity. -/
theorem directionalDerivative_continuous {d : ℕ} {ε σ : ℝ} (hε : 0 < ε)
    (h : OriginSpace d) : Continuous (fun z => directionalDerivative ε σ z h) := by
  have hs : ContDiff ℝ 1 (kernel (d := d) ε σ) := (EAS.OriginDensityTest.kernel_smooth hε σ).of_le (by simp)
  have hc := (hs.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := h))
  simpa only [fderiv_apply hε] using hc

/-- The full regularized derivative has the same uniform operator bound
as its explicit directional formula. -/
theorem fderiv_norm_le {d : ℕ} {ε σ C : ℝ} (hε : 0 < ε) (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (hb : ∀ z : OriginSpace d, ‖fderiv ℝ (EAS.AlignmentCutoffs.profile d) z‖ ≤ C)
    (z : OriginSpace d) :
    ‖fderiv ℝ (kernel ε σ) z‖ ≤ derivativeBound ε σ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold derivativeBound; positivity)
  intro h
  rw [fderiv_apply hε, Real.norm_eq_abs]
  exact directionalDerivative_abs_le hε hσ hC hb z h

end EAS.RegularizedKernel

#print axioms EAS.RegularizedKernel.fderiv_apply
#print axioms EAS.RegularizedKernel.directionalDerivative_continuous
