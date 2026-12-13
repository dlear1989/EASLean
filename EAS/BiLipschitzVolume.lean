import EAS.OriginIntegral
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace EAS.BiLipschitzVolume

open MeasureTheory Set
open scoped NNReal ENNReal

/-- A Lipschitz map distorts Euclidean volume by at most the nth power
of its Lipschitz constant. This avoids assuming a differentiable flow. -/
theorem volume_image_le {d : ℕ} {K : ℝ≥0} (f : OriginSpace d → OriginSpace d)
    (hf : LipschitzWith K f) (s : Set (OriginSpace d)) :
    volume (f '' s) ≤ (K : ℝ≥0∞) ^ (d + 1) * volume s := by
  let μ : Measure (OriginSpace d) := Measure.hausdorffMeasure (Module.finrank ℝ (OriginSpace d))
  let c := Measure.addHaarScalarFactor (volume : Measure (OriginSpace d)) μ
  have heq : (volume : Measure (OriginSpace d)) = c • μ :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have h := hf.hausdorffMeasure_image_le (by positivity : 0 ≤ (Module.finrank ℝ (OriginSpace d) : ℝ)) s
  have hdim : Module.finrank ℝ (OriginSpace d) = d + 1 := by simp [OriginSpace]
  change μ (f '' s) ≤ (K : ℝ≥0∞) ^ (Module.finrank ℝ (OriginSpace d) : ℝ) * μ s at h
  rw [hdim, ENNReal.rpow_natCast] at h
  rw [heq, Measure.smul_apply, Measure.smul_apply]
  change (c : ℝ≥0∞) * μ (f '' s) ≤ (K : ℝ≥0∞) ^ (d + 1) * ((c : ℝ≥0∞) * μ s)
  calc
    _ ≤ (c : ℝ≥0∞) * ((K : ℝ≥0∞) ^ (d + 1) * μ s) := by gcongr
    _ = _ := by ring

/-- Pullback volume under a bi-Lipschitz homeomorphism is dominated by
Lebesgue volume. The inverse bound is the one needed for transport in L1. -/
theorem map_volume_le {d : ℕ} {K : ℝ≥0} (e : OriginSpace d ≃ₜ OriginSpace d)
    (he : LipschitzWith K e.symm) :
    Measure.map e (volume : Measure (OriginSpace d)) ≤ (K : ℝ≥0∞) ^ (d + 1) • volume := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply e.continuous.measurable hs, Measure.smul_apply]
  have heq : e ⁻¹' s = e.symm '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y) ∈ s
      simpa only [e.apply_symm_apply] using hy
  rw [heq]
  exact volume_image_le e.symm he s

end EAS.BiLipschitzVolume

#print axioms EAS.BiLipschitzVolume.volume_image_le
#print axioms EAS.BiLipschitzVolume.map_volume_le
