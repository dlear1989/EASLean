import EAS.AlignmentCutoffs
import EAS.SingularKernelDerivative

namespace EAS.RegularizedKernel

open MeasureTheory Set Metric Filter
open scoped Topology RealInnerProductSpace

noncomputable def kernel {d : ℕ} (ε σ : ℝ) (z : OriginSpace d) : ℝ :=
  EAS.AlignmentCutoffs.cutoff ε z * ‖z‖ ^ (-σ)

noncomputable def directionalDerivative {d : ℕ} (ε σ : ℝ) (z h : OriginSpace d) : ℝ :=
  EAS.AlignmentCutoffs.cutoffDeriv ε z h * ‖z‖ ^ (-σ) -
    σ * EAS.AlignmentCutoffs.cutoff ε z * ⟪z, h⟫ / (‖z‖ ^ (σ + 2))

/-- The regularized kernel vanishes near the origin. -/
theorem kernel_inner {d : ℕ} {ε : ℝ} (hε : 0 < ε) (σ : ℝ)
    {z : OriginSpace d} (hz : ‖z‖ ≤ ε) : kernel ε σ z = 0 := by
  simp only [kernel, EAS.AlignmentCutoffs.cutoff_inner hε hz, zero_mul]

/-- Removing the singularity produces an everywhere differentiable kernel,
including at zero, with the explicit cutoff-error term. -/
theorem along_curve {d : ℕ} {ε σ t : ℝ} (hε : 0 < ε)
    {f : ℝ → OriginSpace d} {f' : OriginSpace d} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => kernel ε σ (f s)) (directionalDerivative ε σ (f t) f') t := by
  by_cases hz : f t = 0
  · have hχ0 : EAS.AlignmentCutoffs.cutoff ε (f t) = 0 :=
      EAS.AlignmentCutoffs.cutoff_inner hε (by simpa only [hz, norm_zero] using hε.le)
    have hD0 : EAS.AlignmentCutoffs.cutoffDeriv ε (f t) = 0 :=
      EAS.AlignmentCutoffs.cutoffDeriv_inner hε (by simpa only [hz, norm_zero] using hε.le)
    have hvalue : directionalDerivative ε σ (f t) f' = 0 := by
      simp only [directionalDerivative, hχ0, hD0, zero_apply,
        zero_mul, mul_zero, zero_div, sub_self]
    rw [hvalue]
    have heq : (fun s => kernel ε σ (f s)) =ᶠ[𝓝 t] (fun _ => 0) := by
      have hball : ball (f t) ε ∈ 𝓝 (f t) := ball_mem_nhds _ hε
      filter_upwards [hf.continuousAt.tendsto.eventually hball] with s hs
      have hnorm : ‖f s‖ ≤ ε := by
        simpa only [hz, mem_ball, dist_zero_right] using hs.le
      exact kernel_inner hε σ hnorm
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · have hχ := (EAS.AlignmentCutoffs.cutoff_hasFDerivAt ε (f t)).comp_hasDerivAt t hf
    have hk := EAS.SingularKernelDerivative.kernel_along_curve (σ := σ) hf hz
    have h := hχ.mul hk
    convert h using 1
    · ext s
      rfl
    · dsimp only [directionalDerivative, Function.comp_apply]
      ring

/-- Fixed-ε bound for the regularized kernel, independent of z. -/
theorem kernel_abs_le {d : ℕ} {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 ≤ σ)
    (z : OriginSpace d) : |kernel ε σ z| ≤ ε ^ (-σ) := by
  have hχ := EAS.AlignmentCutoffs.cutoff_bounds ε z
  by_cases hz : EAS.AlignmentCutoffs.cutoff ε z = 0
  · simp only [kernel, hz, zero_mul, abs_zero]
    exact Real.rpow_nonneg hε.le _
  · have hr : ε < ‖z‖ := by
      by_contra! h
      exact hz (EAS.AlignmentCutoffs.cutoff_inner hε h)
    rw [kernel, abs_mul, abs_of_nonneg hχ.1,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg z) _) hχ.2).trans
      (Real.rpow_le_rpow_of_nonpos hε hr.le (neg_nonpos.mpr hσ))

/-- Measurability of the explicit regularized kernel. -/
theorem kernel_measurable {d : ℕ} (ε σ : ℝ) :
    Measurable (kernel (d := d) ε σ) := by
  have hp : Measurable (fun z : OriginSpace d => ‖z‖ ^ (-σ)) := by fun_prop
  exact (EAS.AlignmentCutoffs.cutoff_smooth ε).continuous.measurable.mul hp

theorem directionalDerivative_measurable {d : ℕ} (ε σ : ℝ) (h : OriginSpace d) :
    Measurable (fun z : OriginSpace d => directionalDerivative ε σ z h) := by
  have hD : Continuous (fun z : OriginSpace d => EAS.AlignmentCutoffs.cutoffDeriv ε z h) :=
    (EAS.AlignmentCutoffs.cutoffDeriv_continuous ε).clm_apply continuous_const
  have hp : Measurable (fun z : OriginSpace d => ‖z‖ ^ (-σ)) := by fun_prop
  have hden : Measurable (fun z : OriginSpace d => ‖z‖ ^ (σ + 2)) := by fun_prop
  exact (hD.measurable.mul hp).sub
    (((measurable_const.mul (EAS.AlignmentCutoffs.cutoff_smooth ε).continuous.measurable).mul
      (continuous_id.inner continuous_const).measurable).div hden)

end EAS.RegularizedKernel

#print axioms EAS.RegularizedKernel.along_curve
#print axioms EAS.RegularizedKernel.kernel_abs_le
