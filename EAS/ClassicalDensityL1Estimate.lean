import EAS.ClassicalDensityL1Transport
import EAS.ClassicalDensitySourceBound

namespace EAS.ClassicalDensityL1Estimate

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The actual L1 source is bounded by the total uniqueness error, with
all constants deduced from compact-time classical and W11 bounds. -/
theorem uniform_source {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hr₀ : EAS.ClassicalDensityW11.Regular sol₀.fields) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T,
      (∫ x, |EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀ (s, x)|) ≤
        C * EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s := by
  have hD₁ := EAS.ClassicalInterval.extend_continuous hT sol₁.fields.velocityDeriv_continuous
  obtain ⟨K, hK⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv) hD₁.continuousOn
  have hDr := (EAS.ClassicalDensitySourceL1.densityDerivative sol₀ hr₀).continuous_mass
  obtain ⟨G, hG⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (fun s => ∫ x, ‖EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv s x‖) hDr.continuousOn
  have hρ := (EAS.ClassicalDensitySourceL1.density sol₀).continuous_mass
  simp only [Real.norm_eq_abs] at hρ
  obtain ⟨M, hM⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (fun s => ∫ x, |EAS.ClassicalDensityCharacteristics.density sol₀ s x|) hρ.continuousOn
  let C : ℝ := ((d : ℝ) + 1) * (K : ℝ) + (G : ℝ) + ((d : ℝ) + 1) * (M : ℝ)
  refine ⟨C, by positivity, ?_⟩
  intro s hs
  have hk := hK s hs
  have hg : (∫ x, ‖EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv s x‖) ≤ (G : ℝ) :=
    (le_abs_self _).trans (hG s hs)
  have hm : (∫ x, |EAS.ClassicalDensityCharacteristics.density sol₀ s x|) ≤ (M : ℝ) :=
    (le_abs_self _).trans (hM s hs)
  obtain ⟨hρe, hρs, hue, hDue⟩ := EAS.ClassicalDifferenceNorms.nonneg sol₁ sol₀ s
  obtain ⟨hρle, _, hule, hDule⟩ := EAS.ClassicalDifferenceNorms.components_le_total sol₁ sol₀ s
  calc
    _ ≤ ((d : ℝ) + 1) * ‖EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv s‖ *
          EAS.ClassicalDifferenceNorms.densityL1 sol₁ sol₀ s +
        (∫ x, ‖EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv s x‖) *
          EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ s +
        ((d : ℝ) + 1) * EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s *
          ∫ x, |EAS.ClassicalDensityCharacteristics.density sol₀ s x| :=
      EAS.ClassicalDensitySourceBound.mass sol₁ sol₀ hr₀ s
    _ ≤ ((d : ℝ) + 1) * (K : ℝ) * EAS.ClassicalDifferenceNorms.densityL1 sol₁ sol₀ s +
        (G : ℝ) * EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ s +
        ((d : ℝ) + 1) * EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s * (M : ℝ) := by
      gcongr <;> assumption
    _ ≤ ((d : ℝ) + 1) * (K : ℝ) * EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s +
        (G : ℝ) * EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s +
        ((d : ℝ) + 1) * EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s * (M : ℝ) := by
      gcongr <;> assumption
    _ = _ := by dsimp only [C]; ring

/-- The L1 density part of the uniqueness Grönwall system, proved from
the actual classical PDEs, W11 regularity and equal initial densities. -/
theorem estimate {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hr₀ : EAS.ClassicalDensityW11.Regular sol₀.fields)
    (hinit : ∀ x, sol₁.fields.density ⟨0, le_rfl, hT⟩ x = sol₀.fields.density ⟨0, le_rfl, hT⟩ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T,
      EAS.ClassicalDifferenceNorms.densityL1 sol₁ sol₀ t ≤
        C * ∫ s in (0 : ℝ)..t, EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s := by
  obtain ⟨Cf, hCf, hf⟩ := EAS.ClassicalDensityL1Transport.estimate sol₁ sol₀ hr₀ hinit
  obtain ⟨Cs, hCs, hs⟩ := uniform_source sol₁ sol₀ hr₀
  refine ⟨Cf * Cs, mul_nonneg hCf hCs, ?_⟩
  intro t ht
  have hmass := (EAS.ClassicalDensitySourceL1.continuous sol₁ sol₀ hr₀).continuous_mass
  simp only [Real.norm_eq_abs] at hmass
  have hsi := hmass.intervalIntegrable (μ := volume) (a := 0) (b := t)
  have hei := ((EAS.ClassicalDifferenceNorms.continuous_total sol₁ sol₀).const_mul Cs).intervalIntegrable
    (μ := volume) (a := 0) (b := t)
  have hm := intervalIntegral.integral_mono_on ht.1 hsi hei
    (fun s hs' => hs s ⟨hs'.1, hs'.2.trans ht.2⟩)
  rw [intervalIntegral.integral_const_mul] at hm
  exact (hf t ht).trans ((mul_le_mul_of_nonneg_left hm hCf).trans_eq (by ring))

end EAS.ClassicalDensityL1Estimate

#print axioms EAS.ClassicalDensityL1Estimate.estimate
