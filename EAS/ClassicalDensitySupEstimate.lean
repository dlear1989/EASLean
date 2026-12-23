import EAS.ClassicalDensityL1Transport
import EAS.ClassicalDensitySourceBound

namespace EAS.ClassicalDensitySupEstimate

set_option maxHeartbeats 1500000

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The density-difference source is bounded pointwise by the total
uniqueness error; constants come from the actual compact classical norms. -/
theorem uniform_source {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ x,
      |EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀ (s, x)| ≤
        C * EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s := by
  obtain ⟨K, hK⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv)
    (EAS.ClassicalInterval.extend_continuous hT sol₁.fields.velocityDeriv_continuous).continuousOn
  obtain ⟨G, hG⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv)
    (EAS.ClassicalInterval.extend_continuous hT sol₀.fields.densityDeriv_continuous).continuousOn
  obtain ⟨M, hM⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (EAS.ClassicalDensityCharacteristics.density sol₀)
    (EAS.ClassicalInterval.extend_continuous hT sol₀.fields.density_continuous).continuousOn
  let C : ℝ := ((d : ℝ) + 1) * (K : ℝ) + (G : ℝ) + (M : ℝ) * ((d : ℝ) + 1)
  refine ⟨C, by positivity, ?_⟩
  intro s hs x
  have hk := hK s hs
  have hg := ((EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv s).norm_coe_le_norm x).trans (hG s hs)
  have hm := ((EAS.ClassicalDensityCharacteristics.density sol₀ s).norm_coe_le_norm x).trans (hM s hs)
  have hδ : |EAS.ClassicalDensityCharacteristics.density sol₁ s x -
      EAS.ClassicalDensityCharacteristics.density sol₀ s x| ≤ EAS.ClassicalDifferenceNorms.densitySup sol₁ sol₀ s := by
    simpa only [Real.norm_eq_abs, BoundedContinuousFunction.sub_apply, EAS.ClassicalDifferenceNorms.densitySup] using
      (EAS.ClassicalDensityCharacteristics.density sol₁ s -
        EAS.ClassicalDensityCharacteristics.density sol₀ s).norm_coe_le_norm x
  obtain ⟨hρe, hρs, hue, hDue⟩ := EAS.ClassicalDifferenceNorms.nonneg sol₁ sol₀ s
  obtain ⟨_, hρle, hule, hDule⟩ := EAS.ClassicalDifferenceNorms.components_le_total sol₁ sol₀ s
  calc
    _ ≤ ((d : ℝ) + 1) * ‖EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv s‖ *
          |EAS.ClassicalDensityCharacteristics.density sol₁ s x - EAS.ClassicalDensityCharacteristics.density sol₀ s x| +
        ‖EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv s x‖ * EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ s +
        |EAS.ClassicalDensityCharacteristics.density sol₀ s x| * ((d : ℝ) + 1) *
          EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s :=
      EAS.ClassicalDensitySourceBound.pointwise sol₁ sol₀ s x
    _ ≤ ((d : ℝ) + 1) * (K : ℝ) * EAS.ClassicalDifferenceNorms.densitySup sol₁ sol₀ s +
        (G : ℝ) * EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ s +
        (M : ℝ) * ((d : ℝ) + 1) * EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s := by
      gcongr <;> assumption
    _ ≤ ((d : ℝ) + 1) * (K : ℝ) * EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s +
        (G : ℝ) * EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s +
        (M : ℝ) * ((d : ℝ) + 1) * EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s := by
      gcongr <;> assumption
    _ = _ := by dsimp only [C]; ring

/-- The Linf density part of the uniqueness Grönwall system, deduced from
transport along the actual onto flow and equal initial densities. -/
theorem estimate {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hinit : ∀ x, sol₁.fields.density ⟨0, le_rfl, hT⟩ x = sol₀.fields.density ⟨0, le_rfl, hT⟩ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T,
      EAS.ClassicalDifferenceNorms.densitySup sol₁ sol₀ t ≤
        C * ∫ s in (0 : ℝ)..t, EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s := by
  obtain ⟨C, hC, hsource⟩ := uniform_source sol₁ sol₀
  obtain ⟨e, L, he0, hec, hed, _, _⟩ := EAS.ClassicalTransportFlow.exists_flow sol₁
  refine ⟨C, hC, ?_⟩
  intro t ht
  change ‖EAS.ClassicalDensityCharacteristics.density sol₁ t - EAS.ClassicalDensityCharacteristics.density sol₀ t‖ ≤ _
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  obtain ⟨a, rfl⟩ := (e t).surjective x
  have hγc : Continuous (fun s => e s a) := hec.comp (continuous_id.prodMk continuous_const)
  have h := EAS.ClassicalDensityDifferenceIntegral.integral_identity sol₁ sol₀
    (fun s => e s a) hγc.continuousOn (hed a) ht
  rw [he0] at h
  have hz : EAS.ClassicalDensityCharacteristics.density sol₁ 0 a =
      EAS.ClassicalDensityCharacteristics.density sol₀ 0 a := by
    simpa only [EAS.ClassicalDensityCharacteristics.density,
      EAS.ClassicalInterval.extend_of_mem hT _ ⟨le_rfl, hT⟩] using hinit a
  simp only [hz, sub_self, zero_add] at h
  simp only [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs]
  rw [h]
  have hsc : Continuous (fun s => EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀ (s, e s a)) :=
    (EAS.ClassicalDensityL1Transport.continuous_source sol₁ sol₀).comp (continuous_id.prodMk hγc)
  have hsi := hsc.norm.intervalIntegrable (μ := volume) (a := 0) (b := t)
  simp only [Real.norm_eq_abs] at hsi
  have hei := ((EAS.ClassicalDifferenceNorms.continuous_total sol₁ sol₀).const_mul C).intervalIntegrable
    (μ := volume) (a := 0) (b := t)
  calc
    _ ≤ ∫ s in (0 : ℝ)..t, |EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀ (s, e s a)| := by
      simp only [intervalIntegral.integral_of_le ht.1]
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm
          (fun s : ℝ => EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀ (s, e s a))
          (μ := volume.restrict (Ioc 0 t)))
    _ ≤ ∫ s in (0 : ℝ)..t, C * EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s :=
      intervalIntegral.integral_mono_on ht.1 hsi hei
        (fun s hs => hsource s ⟨hs.1, hs.2.trans ht.2⟩ (e s a))
    _ = _ := intervalIntegral.integral_const_mul _ _

end EAS.ClassicalDensitySupEstimate

#print axioms EAS.ClassicalDensitySupEstimate.estimate
