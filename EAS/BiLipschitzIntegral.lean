import EAS.BiLipschitzVolume

namespace EAS.BiLipschitzIntegral

open MeasureTheory
open scoped NNReal ENNReal

/-- An integrable function remains integrable when composed with a
bi-Lipschitz homeomorphism. -/
theorem integrable_comp {d : ℕ} {K : ℝ≥0} (e : OriginSpace d ≃ₜ OriginSpace d)
    (he : LipschitzWith K e.symm) {f : OriginSpace d → ℝ} (hf : Integrable f) :
    Integrable (fun x => f (e x)) := by
  have hfinite : (K : ℝ≥0∞) ^ (d + 1) ≠ ⊤ := by finiteness
  have h := (hf.smul_measure hfinite).mono_measure (EAS.BiLipschitzVolume.map_volume_le e he)
  exact e.measurableEmbedding.integrable_map_iff.mp h

/-- Quantitative L1 pullback estimate, requiring no differentiability or
Jacobian assumption on the homeomorphism. -/
theorem integral_comp_le {d : ℕ} {K : ℝ≥0} (e : OriginSpace d ≃ₜ OriginSpace d)
    (he : LipschitzWith K e.symm) {f : OriginSpace d → ℝ} (hf : Integrable f)
    (hnonneg : ∀ x, 0 ≤ f x) :
    (∫ x, f (e x)) ≤ (K : ℝ) ^ (d + 1) * ∫ x, f x := by
  have hfinite : (K : ℝ≥0∞) ^ (d + 1) ≠ ⊤ := by finiteness
  have h := integral_mono_measure (EAS.BiLipschitzVolume.map_volume_le e he)
    (Filter.Eventually.of_forall hnonneg) (hf.smul_measure hfinite)
  rw [e.measurableEmbedding.integral_map, integral_smul_measure] at h
  simpa only [ENNReal.toReal_pow, ENNReal.coe_toReal, smul_eq_mul] using h

end EAS.BiLipschitzIntegral

#print axioms EAS.BiLipschitzIntegral.integral_comp_le
