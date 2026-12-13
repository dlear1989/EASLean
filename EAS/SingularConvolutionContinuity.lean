import EAS.OriginDensityTest
import EAS.AlignmentGradient

namespace EAS.SingularConvolutionContinuity

open MeasureTheory Set Metric Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- A bounded continuous regularized kernel has a continuous convolution
against L1 density, by a genuine integrable dominated-convergence bound. -/
theorem bounded_kernel_continuous {d : ℕ} (φ ρ : OriginSpace d → ℝ) {C : ℝ}
    (hφ : Continuous φ) (hC : ∀ z, |φ z| ≤ C) (hρ : Integrable ρ) :
    Continuous (fun x => ∫ y, φ (x - y) * ρ y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_of_dominated (bound := fun y => C * |ρ y|)
  · apply Filter.Eventually.of_forall
    intro z
    exact ((hφ.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable).mul hρ.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    exact Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hC (z - y)) (abs_nonneg _))
  · exact hρ.abs.const_mul C
  · exact Filter.Eventually.of_forall (fun y =>
      ((hφ.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousAt)

/-- Continuity of the actual singular convolution in the whole range
0<=sigma<n. The regularized convolutions converge uniformly in space. -/
theorem continuous_convolution {d : ℕ} {σ M : ℝ} {ρ : OriginSpace d → ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) :
    Continuous (EAS.SingularConvolution.convolution σ ρ) := by
  let F : ℝ → OriginSpace d → ℝ := fun ε x =>
    ∫ y, EAS.RegularizedKernel.kernel ε σ (x - y) * ρ y
  have hp : 0 < (((d + 1 : ℕ) : ℝ) - σ) := by
    apply sub_pos.mpr
    simpa only [Nat.cast_add, Nat.cast_one] using hdim
  have ht : TendstoUniformly F (EAS.SingularConvolution.convolution σ ρ) (𝓝[>] (0 : ℝ)) := by
    apply EAS.AlignmentGradient.uniformly_of_power_bound
      (D := M * (∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ))) hp
    intro ε hε x
    have h := EAS.AlignmentCutoffErrors.convolution_error hσ hdim hε hρ hM x
    have heq : F ε x = ∫ y, EAS.AlignmentCutoffs.cutoff ε (x - y) * (‖x - y‖ ^ (-σ) * ρ y) := by
      apply integral_congr_ae
      filter_upwards with y
      dsimp only [F, EAS.RegularizedKernel.kernel]
      ring
    rw [← heq] at h
    convert h using 1
    ring
  apply ht.continuous
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact bounded_kernel_continuous (EAS.RegularizedKernel.kernel ε σ) ρ
    (EAS.OriginDensityTest.kernel_smooth hε σ).continuous
    (EAS.RegularizedKernel.kernel_abs_le hε hσ) hρ

end EAS.SingularConvolutionContinuity

#print axioms EAS.SingularConvolutionContinuity.continuous_convolution
