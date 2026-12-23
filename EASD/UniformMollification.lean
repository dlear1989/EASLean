import EASD.DensityW11

open MeasureTheory SobolevSpace.Approximation Set Filter
open scoped ENNReal Topology Convolution

namespace EAS.DataApproximation

/-- The actual positive-scale mollifier converges globally uniformly for uniformly
continuous data. Compact support of the data is not required. -/
theorem mollifyVector_uniform {n : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Mollifier n) {f : EuclideanSpace ℝ (Fin n) → X} (hf : UniformContinuous f) :
    TendstoUniformly (fun ε => mollifyVector μ ε f) f (nhdsWithin 0 (Ioi 0)) := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  obtain ⟨r, hr, hfr⟩ := Metric.uniformContinuous_iff.mp hf (δ / 2) (by positivity)
  obtain ⟨R, hR⟩ := μ.compactSupport.isCompact.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin n))
  have hscale : Tendsto (fun ε : ℝ => ε * R) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa using (tendsto_id.mono_right nhdsWithin_le_nhds :
      Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0)).mul_const R
  filter_upwards [self_mem_nhdsWithin, hscale.eventually (Iio_mem_nhds hr)] with ε hε hsmall
  intro x
  have hsupp : Function.support (scaled μ ε) ⊆ Metric.ball 0 r := by
    intro y hy
    have hb := support_scaled_subset_closedBall μ hε hR hy
    exact lt_of_le_of_lt hb hsmall
  have hbound := MeasureTheory.dist_convolution_le (μ := volume)
    (f := scaled μ ε) (g := f) (x₀ := x) (z₀ := f x) (by positivity : 0 ≤ δ / 2)
    hsupp (scaled_nonneg μ hε) (scaled_integral_one μ hε)
    hf.continuous.aestronglyMeasurable
    (fun y hy => (hfr (by simpa [dist_comm] using hy)).le)
  exact lt_of_le_of_lt (by simpa [mollifyVector, dist_comm] using hbound) (by linarith)

/-- Uniform convergence controls the essential-supremum norm on the whole space,
including infinite-measure spaces. -/
theorem mollifyVector_Linfty {n : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Mollifier n) {f : EuclideanSpace ℝ (Fin n) → X} (hf : UniformContinuous f) :
    Tendsto (fun ε => eLpNorm (fun x => mollifyVector μ ε f x - f x) ⊤ volume)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro δ hδ
  obtain ⟨r, hr, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hu := Metric.tendstoUniformly_iff.mp (mollifyVector_uniform μ hf) r (ENNReal.ofReal_pos.mp hrδ.1)
  filter_upwards [hu, self_mem_nhdsWithin] with ε hε hpos
  refine le_trans (b := ENNReal.ofReal r) ?_ hrδ.2.le
  rw [eLpNorm_exponent_top]
  · apply eLpNormEssSup_le_of_ae_bound
    exact ae_of_all _ fun x => (by simpa [dist_eq_norm, norm_sub_rev] using (hε x).le)
  · exact ((mollifyVector_contDiff_of_pos μ hpos f hf.continuous.locallyIntegrable).continuous.sub
      hf.continuous).aestronglyMeasurable

/-- Scalar specialization of global uniform approximation. -/
theorem mollify_uniform {n : ℕ} (μ : Mollifier n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : UniformContinuous f) :
    TendstoUniformly (fun ε => mollify μ ε f) f (nhdsWithin 0 (Ioi 0)) := by
  simpa [mollify, mollifyVector] using mollifyVector_uniform μ hf

/-- Scalar specialization of essential-supremum convergence. -/
theorem mollify_Linfty {n : ℕ} (μ : Mollifier n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : UniformContinuous f) :
    Tendsto (fun ε => eLpNorm (fun x => mollify μ ε f x - f x) ⊤ volume)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  simpa [mollify, mollifyVector] using mollifyVector_Linfty μ hf

end EAS.DataApproximation

#print axioms EAS.DataApproximation.mollifyVector_uniform
#print axioms EAS.DataApproximation.mollifyVector_Linfty
