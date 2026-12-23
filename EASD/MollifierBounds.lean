import EASD.UniformMollification

open MeasureTheory SobolevSpace.Approximation Set Filter
open scoped ENNReal Topology Convolution

namespace EAS.DataApproximation

/-- A nonnegative mass-one kernel preserves an almost-everywhere bound in the
original Banach norm, in particular the Euclidean velocity norm. -/
theorem mollifyVector_bound {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) → F} {B : ℝ}
    (hB : ∀ᵐ x ∂volume, ‖f x‖ ≤ B) (x : EuclideanSpace ℝ (Fin n)) :
    ‖mollifyVector μ ε f x‖ ≤ B := by
  have hshift : ∀ᵐ y ∂volume, ‖f (x - y)‖ ≤ B :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      (p := fun z : EuclideanSpace ℝ (Fin n) => ‖f z‖ ≤ B) hB
  have hk : Integrable (scaled μ ε) volume :=
    (scaled_contDiff μ).continuous.integrable_of_hasCompactSupport
      (scaled_hasCompactSupport μ hε)
  have hbound : ∀ᵐ y ∂volume, ‖scaled μ ε y • f (x - y)‖ ≤ scaled μ ε y * B := by
    filter_upwards [hshift] with y hy
    rw [norm_smul, Real.norm_of_nonneg (scaled_nonneg μ hε y)]
    exact mul_le_mul_of_nonneg_left hy (scaled_nonneg μ hε y)
  have h := norm_integral_le_of_norm_le (hk.mul_const B) hbound
  simpa only [mollifyVector, convolution_def, ContinuousLinearMap.lsmul_apply,
    integral_mul_const, scaled_integral_one μ hε, one_mul] using h

/-- Essential-supremum bound for the regularized vector initial data. -/
theorem mollifyVector_Linfty_bound {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : LocallyIntegrable f volume) {B : ℝ}
    (hB : ∀ᵐ x ∂volume, ‖f x‖ ≤ B) :
    eLpNorm (mollifyVector μ ε f) ⊤ volume ≤ ENNReal.ofReal B := by
  rw [eLpNorm_exponent_top (mollifyVector_contDiff_of_pos μ hε f hf).continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ (mollifyVector_bound μ hε hB))

end EAS.DataApproximation

#print axioms EAS.DataApproximation.mollifyVector_bound
#print axioms EAS.DataApproximation.mollifyVector_Linfty_bound
