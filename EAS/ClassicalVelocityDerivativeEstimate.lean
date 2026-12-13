import EAS.ClassicalVelocitySourceLipschitz
import EAS.ClassicalVelocityZeroIntegral
import EAS.FlowSupTransport
import EAS.CoordinateLipschitz

namespace EAS.ClassicalVelocityDerivativeEstimate

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The derivative part of the uniqueness Grönwall system. Spatial
increments are compared on actual characteristics, then the genuine
Frechet derivative is bounded by the resulting Lipschitz constant. -/
theorem estimate {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hinit : ∀ x, sol₁.fields.velocity ⟨0, le_rfl, hT⟩ x = sol₀.fields.velocity ⟨0, le_rfl, hT⟩ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T,
      EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ t ≤
        C * ∫ s in (0 : ℝ)..t, EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s := by
  obtain ⟨C, hC, hsource⟩ := EAS.ClassicalVelocitySourceLipschitz.uniform_source sol₁ sol₀ hσ hdim
  obtain ⟨e, L, he0, hec, hed, hforward, hback⟩ := EAS.ClassicalTransportFlow.exists_flow sol₁
  refine ⟨((d : ℝ) + 1) * C * (L : ℝ) ^ 2, by positivity, ?_⟩
  intro t ht
  let E := EAS.ClassicalDifferenceNorms.total sol₁ sol₀
  have hE := (EAS.ClassicalDifferenceNorms.continuous_total sol₁ sol₀).intervalIntegrable
    (μ := volume) (a := 0) (b := t)
  have hEn (s : ℝ) (_ : s ∈ Icc 0 t) : 0 ≤ E s :=
    (EAS.ClassicalDifferenceNorms.nonneg sol₁ sol₀ s).1.trans
      (EAS.ClassicalDifferenceNorms.components_le_total sol₁ sol₀ s).1
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, E s := by
    rw [intervalIntegral.integral_of_le ht.1]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hEn s ⟨hs.1.le, hs.2⟩
  have hcomp (k : Fin (d + 1)) :
      LipschitzWith (Real.toNNReal (C * (L : ℝ) ^ 2 * ∫ s in (0 : ℝ)..t, E s))
      (fun x => (EAS.ClassicalDensityCharacteristics.velocity sol₁ t x) k -
        (EAS.ClassicalDensityCharacteristics.velocity sol₀ t x) k) := by
    refine EAS.FlowSupTransport.lipschitz ht.1 hC e
      (fun x => (EAS.ClassicalDensityCharacteristics.velocity sol₁ t x) k -
        (EAS.ClassicalDensityCharacteristics.velocity sol₀ t x) k)
      (fun s x => EAS.ClassicalVelocityDifferenceIntegral.source sol₁ sol₀ k (s, x)) E hE hEn
      ?_ (fun s _ => hforward s) (hback t) ?_ ?_
    · intro a
      have hγc : Continuous (fun s => e s a) := hec.comp (continuous_id.prodMk continuous_const)
      have hc := (EAS.ClassicalVelocityDifferenceIntegral.continuousOn_source sol₁ sol₀ hσ hdim k).comp
        (continuousOn_id.prodMk hγc.continuousOn) (fun s hs => ⟨hs, mem_univ _⟩)
      exact (hc.mono (by rw [uIcc_of_le ht.1]; exact fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable
    · intro s hs x y
      exact hsource s ⟨hs.1, hs.2.trans ht.2⟩ k x y
    · intro a
      have hγc : Continuous (fun s => e s a) := hec.comp (continuous_id.prodMk continuous_const)
      exact EAS.ClassicalVelocityZeroIntegral.identity sol₁ sol₀ hσ hdim hinit k
        (fun s => e s a) hγc.continuousOn (hed a) ht
  have hvec := EAS.CoordinateLipschitz.of_components
    (fun x => EAS.ClassicalDensityCharacteristics.velocity sol₁ t x -
      EAS.ClassicalDensityCharacteristics.velocity sol₀ t x)
    (fun k => by simpa only [PiLp.sub_apply] using hcomp k)
  change dist (EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv t)
    (EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv t) ≤ _
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro x
  rw [dist_eq_norm]
  have hd := (sol₁.fields.velocity_hasFDerivAt (projIcc 0 T hT t) x).sub
    (sol₀.fields.velocity_hasFDerivAt (projIcc 0 T hT t) x)
  have hb := hd.le_of_lipschitz hvec
  have hcoef : (((((d + 1 : ℕ) : ℝ≥0) * Real.toNNReal
      (C * (L : ℝ) ^ 2 * ∫ s in (0 : ℝ)..t, E s)) : ℝ≥0) : ℝ) =
      (((d : ℝ) + 1) * C * (L : ℝ) ^ 2) * ∫ s in (0 : ℝ)..t, E s := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  simpa only [hcoef, E, EAS.ClassicalInterval.extend] using hb

end EAS.ClassicalVelocityDerivativeEstimate

#print axioms EAS.ClassicalVelocityDerivativeEstimate.estimate
