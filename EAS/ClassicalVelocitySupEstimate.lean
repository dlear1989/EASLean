import EAS.ClassicalForceDifferenceBound
import EAS.FlowSupTransport
import EAS.CoordinateLipschitz

namespace EAS.ClassicalVelocitySupEstimate

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The uniform velocity part of the uniqueness Grönwall system, derived
from the actual velocity difference equation on the onto flow. -/
theorem estimate {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hinit : ∀ x, sol₁.fields.velocity ⟨0, le_rfl, hT⟩ x = sol₀.fields.velocity ⟨0, le_rfl, hT⟩ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T,
      EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ t ≤
        C * ∫ s in (0 : ℝ)..t, EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s := by
  obtain ⟨C, hC, hsource⟩ := EAS.ClassicalForceDifferenceBound.uniform_source sol₁ sol₀ hσ hdim
  obtain ⟨e, L, he0, hec, hed, _, _⟩ := EAS.ClassicalTransportFlow.exists_flow sol₁
  refine ⟨((d : ℝ) + 1) * C, by positivity, ?_⟩
  intro t ht
  have hE := (EAS.ClassicalDifferenceNorms.continuous_total sol₁ sol₀).intervalIntegrable
    (μ := volume) (a := 0) (b := t)
  have hcomp (k : Fin (d + 1)) : ∀ x,
      |(EAS.ClassicalDensityCharacteristics.velocity sol₁ t x) k -
        (EAS.ClassicalDensityCharacteristics.velocity sol₀ t x) k| ≤
      C * ∫ s in (0 : ℝ)..t, EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s := by
    apply EAS.FlowSupTransport.pointwise ht.1 e
      (fun x => (EAS.ClassicalDensityCharacteristics.velocity sol₁ t x) k -
        (EAS.ClassicalDensityCharacteristics.velocity sol₀ t x) k)
      (fun s x => EAS.ClassicalVelocityDifferenceIntegral.source sol₁ sol₀ k (s, x))
      (EAS.ClassicalDifferenceNorms.total sol₁ sol₀) hE
    · intro a
      have hγc : Continuous (fun s => e s a) := hec.comp (continuous_id.prodMk continuous_const)
      have hc := (EAS.ClassicalVelocityDifferenceIntegral.continuousOn_source sol₁ sol₀ hσ hdim k).comp
        (continuousOn_id.prodMk hγc.continuousOn) (fun s hs => ⟨hs, mem_univ _⟩)
      exact (hc.mono (by rw [uIcc_of_le ht.1]; exact fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable (μ := volume)
    · intro s hs x
      exact hsource s ⟨hs.1, hs.2.trans ht.2⟩ k x
    · intro a
      have hγc : Continuous (fun s => e s a) := hec.comp (continuous_id.prodMk continuous_const)
      have h := EAS.ClassicalVelocityDifferenceIntegral.integral_identity sol₁ sol₀ hσ hdim k
        (fun s => e s a) hγc.continuousOn (hed a) ht
      rw [he0] at h
      have hz : EAS.ClassicalDensityCharacteristics.velocity sol₁ 0 a =
          EAS.ClassicalDensityCharacteristics.velocity sol₀ 0 a := by
        simpa only [EAS.ClassicalDensityCharacteristics.velocity,
          EAS.ClassicalInterval.extend_of_mem hT _ ⟨le_rfl, hT⟩] using hinit a
      simpa only [hz, sub_self, zero_add] using h
  change ‖EAS.ClassicalDensityCharacteristics.velocity sol₁ t - EAS.ClassicalDensityCharacteristics.velocity sol₀ t‖ ≤ _
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  change ‖EAS.ClassicalDensityCharacteristics.velocity sol₁ t x - EAS.ClassicalDensityCharacteristics.velocity sol₀ t x‖ ≤ _
  calc
    _ ≤ ∑ k : Fin (d + 1), |(EAS.ClassicalDensityCharacteristics.velocity sol₁ t x -
        EAS.ClassicalDensityCharacteristics.velocity sol₀ t x) k| := EAS.CoordinateLipschitz.norm_le_sum_abs _
    _ ≤ ∑ _k : Fin (d + 1), C * ∫ s in (0 : ℝ)..t, EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [PiLp.sub_apply] using hcomp k x
    _ = _ := by simp; ring

end EAS.ClassicalVelocitySupEstimate

#print axioms EAS.ClassicalVelocitySupEstimate.estimate
