import Mathlib
import EAS.Reflection

open MeasureTheory

namespace EAS.HalfSpaceSign

/-- Pair the contributions of a point and its reflection. -/
theorem reflected_alignment_pair (k₁ k₂ ρ vx vy : ℝ) :
    k₁ * (vy - vx) * ρ + k₂ * (-vy - vx) * ρ =
      ((k₁ - k₂) * ρ) * vy - ((k₁ + k₂) * ρ) * vx := by
  ring

/-- The reflected source coefficient is nonnegative and is bounded
by the coefficient of the damping term. -/
theorem reflected_weight_bounds {k₁ k₂ ρ : ℝ}
    (hk : k₂ ≤ k₁) (hk₂ : 0 ≤ k₂) (hρ : 0 ≤ ρ) :
    0 ≤ (k₁ - k₂) * ρ ∧ (k₁ - k₂) * ρ ≤ (k₁ + k₂) * ρ := by
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hk) hρ
  · exact mul_le_mul_of_nonneg_right (by linarith) hρ

section Integral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Upper bound on the source by a nonnegative upper envelope.
The measure can already be restricted to the half-space. -/
theorem source_le_envelope {A v : X → ℝ} {S b : ℝ}
    (hA : Integrable A μ)
    (hAv : Integrable (fun y => A y * v y) μ)
    (hpos : ∀ᵐ y ∂μ, 0 ≤ A y)
    (hv : ∀ᵐ y ∂μ, v y ≤ S)
    (hS : 0 ≤ S)
    (hmass : (∫ y, A y ∂μ) ≤ b) :
    (∫ y, A y * v y ∂μ) ≤ b * S := by
  calc
    (∫ y, A y * v y ∂μ) ≤ ∫ y, S * A y ∂μ := by
      apply integral_mono_ae hAv (hA.const_mul S)
      filter_upwards [hpos, hv] with y hy hyv
      calc
        A y * v y ≤ A y * S := mul_le_mul_of_nonneg_left hyv hy
        _ = S * A y := mul_comm _ _
    _ = S * (∫ y, A y ∂μ) := by rw [integral_const_mul]
    _ ≤ b * S := by
      rw [mul_comm b S]
      exact mul_le_mul_of_nonneg_left hmass hS

/-- If the velocity attains its nonnegative upper envelope at the
observation point, the alignment contribution there is nonpositive. -/
theorem alignment_nonpos_at_max {A v : X → ℝ} {vx b : ℝ}
    (hA : Integrable A μ)
    (hAv : Integrable (fun y => A y * v y) μ)
    (hpos : ∀ᵐ y ∂μ, 0 ≤ A y)
    (hv : ∀ᵐ y ∂μ, v y ≤ vx)
    (hvx : 0 ≤ vx)
    (hmass : (∫ y, A y ∂μ) ≤ b) :
    (∫ y, A y * v y ∂μ) - b * vx ≤ 0 := by
  exact sub_nonpos.mpr (source_le_envelope hA hAv hpos hv hvx hmass)

end Integral
end EAS.HalfSpaceSign

#print axioms EAS.HalfSpaceSign.reflected_alignment_pair
#print axioms EAS.HalfSpaceSign.reflected_weight_bounds
#print axioms EAS.HalfSpaceSign.source_le_envelope
#print axioms EAS.HalfSpaceSign.alignment_nonpos_at_max
