import EAS.ClassicalVelocityDifferenceIntegral

namespace EAS.ClassicalVelocityZeroIntegral

open MeasureTheory Set

/-- Equal initial velocities remove the initial term from the genuine
characteristic difference identity. -/
theorem identity {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hinit : ∀ x, sol₁.fields.velocity ⟨0, le_rfl, hT⟩ x = sol₀.fields.velocity ⟨0, le_rfl, hT⟩ x)
    (k : Fin (d + 1)) (γ : ℝ → OriginSpace d) (hγc : ContinuousOn γ (Icc 0 T))
    (hγd : ∀ s ∈ Ioo 0 T, HasDerivAt γ
      (EAS.ClassicalDensityCharacteristics.velocity sol₁ s (γ s)) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (EAS.ClassicalDensityCharacteristics.velocity sol₁ t (γ t)) k -
      (EAS.ClassicalDensityCharacteristics.velocity sol₀ t (γ t)) k =
      ∫ s in (0 : ℝ)..t, EAS.ClassicalVelocityDifferenceIntegral.source sol₁ sol₀ k (s, γ s) := by
  have h := EAS.ClassicalVelocityDifferenceIntegral.integral_identity sol₁ sol₀ hσ hdim k γ hγc hγd ht
  have hz : EAS.ClassicalDensityCharacteristics.velocity sol₁ 0 (γ 0) =
      EAS.ClassicalDensityCharacteristics.velocity sol₀ 0 (γ 0) := by
    simpa only [EAS.ClassicalDensityCharacteristics.velocity,
      EAS.ClassicalInterval.extend_of_mem hT _ ⟨le_rfl, hT⟩] using hinit (γ 0)
  simpa only [hz, sub_self, zero_add] using h

end EAS.ClassicalVelocityZeroIntegral
