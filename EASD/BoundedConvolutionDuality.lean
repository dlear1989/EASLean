import EASD.SchwartzLowFrequency
import Mathlib.Analysis.Fourier.Convolution

open MeasureTheory
open scoped ENNReal Convolution SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The extra Schwartz test makes the convolution pairing integrable even for an
L∞ datum that is not globally integrable or square integrable. -/
theorem bounded_convolution_test_integrable {n : ℕ} (K φ : 𝓢(Euclid n, ℂ))
    (f : Lp ℂ ⊤ (volume : Measure (Euclid n))) :
    Integrable (fun p : Euclid n × Euclid n => φ p.1 * K (p.1 - p.2) * f p.2)
      (volume.prod volume) := by
  have hneg : MeasurePreserving (fun p : Euclid n × Euclid n => (p.1, -p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hs : MeasurePreserving (fun p : Euclid n × Euclid n => (p.1, p.1 - p.2))
      (volume.prod volume) (volume.prod volume) := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_prod_add volume volume).comp hneg
  have hbase : Integrable (fun p : Euclid n × Euclid n => ‖φ p.1‖ * ‖K (p.1 - p.2)‖)
      (volume.prod volume) :=
    hs.integrable_comp_of_integrable (φ.integrable.norm.mul_prod K.integrable.norm)
  have hf : ∀ᵐ p : Euclid n × Euclid n ∂volume.prod volume, ‖f p.2‖ ≤ ‖f‖ :=
    Measure.quasiMeasurePreserving_snd.ae (p := fun y : Euclid n => ‖f y‖ ≤ ‖f‖)
      (EAS.MixedSobolev.base_ae_bound f)
  have hm : AEStronglyMeasurable
      (fun p : Euclid n × Euclid n => φ p.1 * K (p.1 - p.2) * f p.2)
      (volume.prod volume) :=
    ((φ.continuous.comp continuous_fst).aestronglyMeasurable.mul
      (K.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  apply (hbase.const_mul ‖f‖).mono' hm
  filter_upwards [hf] with p hp
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (‖φ p.1‖ * ‖K (p.1 - p.2)‖) * ‖f‖ :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The physical convolution satisfies the dual pairing formula at the L∞ endpoint. -/
theorem bounded_convolution_test {n : ℕ} (K φ : 𝓢(Euclid n, ℂ))
    (f : Lp ℂ ⊤ (volume : Measure (Euclid n))) :
    (∫ x, φ x * (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x) =
      ∫ y, (∫ x, φ x * K (x - y)) * f y := by
  calc
    _ = ∫ x, ∫ y, φ x * K (x - y) * f y := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [convolution_eq_swap, ← integral_const_mul]
      simp only [ContinuousLinearMap.mul_apply', mul_assoc]
    _ = ∫ y, ∫ x, φ x * K (x - y) * f y :=
      integral_integral_swap (bounded_convolution_test_integrable K φ f)
    _ = _ := by simp_rw [integral_mul_const]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.bounded_convolution_test
