import EAS.RegularizedKernelContinuity
import EAS.AlignmentGradient

namespace EAS.AlignmentGradientContinuity

open MeasureTheory Set Metric Filter
open scoped NNReal Topology

/-- The actual singular coordinate derivative is continuous. Its
regularized versions converge uniformly, with a genuine L1 domination
for each positive regularization scale. Density may be signed. -/
theorem continuous {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
    (i : Fin (d + 1)) (ρ v dv : OriginSpace d → ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hρ : Integrable ρ)
    (hM : ∀ y, |ρ y| ≤ M) (hv : LipschitzWith K v) (hU : ∀ y, |v y| ≤ U)
    (hdv : Continuous dv) (hDv : ∀ y, |dv y| ≤ (K : ℝ)) :
    Continuous (fun x => EAS.AlignmentDerivativeLimit.gradient i σ ρ v x (dv x)) := by
  obtain ⟨C, hC, hprofile⟩ := EAS.AlignmentCutoffs.profile_derivative_bound d
  let F : ℝ → OriginSpace d → ℝ := fun ε x =>
    ∫ y, EAS.RegularizedAlignment.derivativeIntegrand i ε σ ρ v x (dv x) y
  have hcont {ε : ℝ} (hε : 0 < ε) : Continuous (F ε) := by
    have hk := EAS.RegularizedKernel.kernel_continuous (d := d) (σ := σ) hε
    have hD := EAS.RegularizedKernel.directionalDerivative_continuous (σ := σ) hε
      (EuclideanSpace.single i (1 : ℝ))
    apply continuous_of_dominated (bound := fun y =>
      (EAS.RegularizedKernel.derivativeBound ε σ C * (2 * U) + ε ^ (-σ) * (K : ℝ)) * |ρ y|)
    · intro x
      exact ((((hD.comp (continuous_const.sub continuous_id)).mul
        (hv.continuous.sub continuous_const)).sub
        ((hk.comp (continuous_const.sub continuous_id)).mul continuous_const)).aestronglyMeasurable).mul hρ.aestronglyMeasurable
    · intro x
      exact Filter.Eventually.of_forall (fun y => EAS.RegularizedAlignment.derivativeIntegrand_bound
        i hε hσ hC.le K.coe_nonneg hprofile ρ v hU x y (dv x) (hDv x))
    · exact hρ.abs.const_mul _
    · filter_upwards with y
      exact ((((hD.comp (continuous_id.sub continuous_const)).mul
        (continuous_const.sub hv.continuous)).sub
        ((hk.comp (continuous_id.sub continuous_const)).mul hdv)).mul continuous_const)
  have hp : 0 < (((d + 1 : ℕ) : ℝ) - σ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using sub_pos.mpr hdim
  have ht : TendstoUniformly F
      (fun x => EAS.AlignmentDerivativeLimit.gradient i σ ρ v x (dv x)) (𝓝[>] (0 : ℝ)) := by
    apply EAS.AlignmentGradient.uniformly_of_power_bound
      (D := ((2 * C + σ + 1) * (K : ℝ) * M) * (∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ))) hp
    intro ε hε x
    have h := EAS.AlignmentDerivativeLimit.derivative_error_bound i hσ hdim hε hC.le hprofile
      hρ hM hv x (dv x) (hDv x)
    convert h using 1 <;> (try dsimp only [F]) <;> ring
  apply ht.continuous
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hcont hε

end EAS.AlignmentGradientContinuity

#print axioms EAS.AlignmentGradientContinuity.continuous
