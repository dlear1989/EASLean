import EAS.ClassicalDensitySourceL1
import EAS.ClassicalTransportFlow
import EAS.FlowL1Transport

namespace EAS.ClassicalDensityL1Transport

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The clamped classical fields make the density-difference source
jointly continuous even outside the physical time interval. No PDE is
asserted outside the interval. -/
theorem continuous_source {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ) :
    Continuous (EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀) := by
  have hr₁ := EAS.ClassicalInterval.extend_continuous hT sol₁.fields.density_continuous
  have hr₀ := EAS.ClassicalInterval.extend_continuous hT sol₀.fields.density_continuous
  have hu₁ := EAS.ClassicalInterval.extend_continuous hT sol₁.fields.velocity_continuous
  have hu₀ := EAS.ClassicalInterval.extend_continuous hT sol₀.fields.velocity_continuous
  have hD₁ := EAS.ClassicalInterval.extend_continuous hT sol₁.fields.velocityDeriv_continuous
  have hD₀ := EAS.ClassicalInterval.extend_continuous hT sol₀.fields.velocityDeriv_continuous
  have hDr₀ := EAS.ClassicalInterval.extend_continuous hT sol₀.fields.densityDeriv_continuous
  unfold EAS.ClassicalDensityDifferenceIntegral.source EAS.ClassicalDensityCharacteristics.density
    EAS.ClassicalDensityCharacteristics.velocity EAS.ClassicalDensityCharacteristics.divergence
  fun_prop

/-- Actual L1 transport stability for two classical densities with the
same initial data. Flow existence, volume bounds and all source
integrability are deduced from the PDE class and W11 regularity. -/
theorem estimate {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hr₀ : EAS.ClassicalDensityW11.Regular sol₀.fields)
    (hinit : ∀ x, sol₁.fields.density ⟨0, le_rfl, hT⟩ x = sol₀.fields.density ⟨0, le_rfl, hT⟩ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T,
      (∫ x, |EAS.ClassicalDensityCharacteristics.density sol₁ t x -
        EAS.ClassicalDensityCharacteristics.density sol₀ t x|) ≤
      C * ∫ s in (0 : ℝ)..t, ∫ x, |EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀ (s, x)| := by
  obtain ⟨e, L, he0, hec, hed, hforward, hback⟩ := EAS.ClassicalTransportFlow.exists_flow sol₁
  have hsource := EAS.ClassicalDensitySourceL1.continuous sol₁ sol₀ hr₀
  let C : ℝ := ((L : ℝ) ^ (d + 1)) ^ 2
  refine ⟨C, by positivity, ?_⟩
  intro t ht
  have hc : Continuous (fun p : ℝ × OriginSpace d =>
      EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀ (p.1, e p.1 p.2)) :=
    (continuous_source sol₁ sol₀).comp (continuous_fst.prodMk hec)
  have hm := hc.aestronglyMeasurable (μ := (volume.restrict (Ioc 0 t)).prod volume)
  have hmass := hsource.continuous_mass
  simp only [Real.norm_eq_abs] at hmass
  have htime : IntegrableOn (fun s => ∫ x,
      |EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀ (s, x)|) (Ioc 0 t) :=
    hmass.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp := EAS.FlowL1Transport.integrable_pullback e
    (fun s x => EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀ (s, x))
    (fun s _ => hback s) hm (fun s _ => hsource.integrable s) htime
  apply EAS.FlowL1Transport.norm_integral_le ht.1 e _ _ (hforward t)
    (fun s _ => hback s)
    (((EAS.ClassicalDensitySourceL1.density sol₁).integrable t).sub
      ((EAS.ClassicalDensitySourceL1.density sol₀).integrable t)) hp
    (fun s _ => hsource.integrable s) htime
  intro a
  have hγc : Continuous (fun s => e s a) := hec.comp (continuous_id.prodMk continuous_const)
  have h := EAS.ClassicalDensityDifferenceIntegral.integral_identity sol₁ sol₀
    (fun s => e s a) hγc.continuousOn (hed a) ht
  rw [he0] at h
  have hz : EAS.ClassicalDensityCharacteristics.density sol₁ 0 a =
      EAS.ClassicalDensityCharacteristics.density sol₀ 0 a := by
    simpa only [EAS.ClassicalDensityCharacteristics.density,
      EAS.ClassicalInterval.extend_of_mem hT _ ⟨le_rfl, hT⟩] using hinit a
  simpa only [Pi.sub_apply, hz, sub_self, zero_add] using h

end EAS.ClassicalDensityL1Transport

#print axioms EAS.ClassicalDensityL1Transport.estimate
