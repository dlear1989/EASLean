import EAS.BoundedClassicalFlow
import EAS.ClassicalDensityCharacteristics
import EAS.CompactClassicalBounds
import EAS.CoordinateFlowGeometry

namespace EAS.ClassicalFlow

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The actual classical velocity constructs an onto flow on the whole
compact interval. Neither characteristics nor surjectivity are assumed. -/
theorem exists_flow_onto {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) :
    ∃ X : ℝ → OriginSpace d → OriginSpace d,
      (∀ a, X 0 a = a) ∧ (∀ a, ContinuousOn (fun s => X s a) (Icc 0 T)) ∧
      (∀ a s, s ∈ Icc 0 T → HasDerivWithinAt (fun r => X r a)
        (EAS.ClassicalDensityCharacteristics.velocity sol s (X s a)) (Icc 0 T) s) ∧
      (∀ t ∈ Icc 0 T, Function.Surjective (X t)) := by
  let u := EAS.ClassicalDensityCharacteristics.velocity sol
  let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
  have huc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocity_continuous
  have hDuc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous
  obtain ⟨U, hU⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound u huc.continuousOn
  obtain ⟨K, hK⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound Du hDuc.continuousOn
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) : LipschitzWith K (u s) :=
    EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound (u s) (Du s)
      (sol.fields.velocity_hasFDerivAt (projIcc 0 T hT s))
      (fun y => ((Du s).norm_coe_le_norm y).trans (hK s hs))
  have hc (x : OriginSpace d) : ContinuousOn (fun s => u s x) (Icc 0 T) :=
    (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp_continuousOn huc.continuousOn
  exact EAS.BoundedClassicalFlow.exists_flow_onto hT (fun s => u s) hu hc
    (fun s hs y => ((u s).norm_coe_le_norm y).trans (hU s hs))

/-- Positivity of the density is now obtained from initial positivity and
the classical PDE alone, using the constructed onto characteristic flow. -/
theorem density_nonneg {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hinit : ∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, hT⟩ x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ EAS.ClassicalDensityCharacteristics.density sol t x := by
  obtain ⟨X, hX0, hXc, hXd, honto⟩ := exists_flow_onto sol
  apply EAS.ClassicalDensityCharacteristics.nonneg_of_onto_characteristics sol X hXc
    (fun a s hs => (hXd a s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) honto
  intro x
  simpa only [EAS.ClassicalDensityCharacteristics.density,
    EAS.ClassicalInterval.extend_of_mem hT _ ⟨le_rfl, hT⟩] using hinit x


/-- Connect density transport back to A: only initial nonnegative density
is needed for the lifespan estimate. Propagated velocity parity and the
transverse sign remain the explicit B inputs. -/
theorem time_bound {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1)
    (hu0 : ∀ t, sol.fields.velocity t 0 = 0)
    (heven : ∀ t, ∀ j : Fin d, ∀ s,
      (sol.fields.velocity t (EAS.OriginLongitudinalFields.axis (-s))) j.succ =
        (sol.fields.velocity t (EAS.OriginLongitudinalFields.axis s)) j.succ)
    (hinit : ∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (hout : ∀ t, ∀ j : Fin d, ∀ y, 0 ≤ y j.succ * (sol.fields.velocity t y) j.succ)
    (hzero : EAS.ClassicalInterval.longitudinal sol.fields ⟨0, le_rfl, hT⟩ +
      EAS.originConvolution σ (sol.fields.density ⟨0, le_rfl, hT⟩) < 0) :
    T < 1 / (-(EAS.ClassicalInterval.longitudinal sol.fields ⟨0, le_rfl, hT⟩ +
      EAS.originConvolution σ (sol.fields.density ⟨0, le_rfl, hT⟩))) := by
  have hpos := density_nonneg sol hinit
  have hp (t : Icc (0 : ℝ) T) (y : OriginSpace d) : 0 ≤ sol.fields.density t y := by
    simpa only [EAS.ClassicalDensityCharacteristics.density,
      EAS.ClassicalInterval.extend_of_mem hT _ t.property] using hpos t.val t.property y
  exact (EAS.ClassicalInterval.compression hT hσ hdim sol hu0 heven hp hout hzero).1


/-- The constructed global characteristic family covers each positive
halfspace when the classical velocity vanishes on its boundary plane.
No surjectivity or flow-reflection covariance is assumed. -/
theorem exists_halfspace_onto {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) (j : Fin (d + 1))
    (hz : ∀ t, ∀ x, x j = 0 → (sol.fields.velocity t x) j = 0) :
    ∃ X : ℝ → OriginSpace d → OriginSpace d,
      (∀ a, X 0 a = a) ∧ (∀ a, ContinuousOn (fun s => X s a) (Icc 0 T)) ∧
      (∀ a s, s ∈ Ioo 0 T → HasDerivAt (fun r => X r a)
        (EAS.ClassicalDensityCharacteristics.velocity sol s (X s a)) s) ∧
      (∀ t ∈ Icc 0 T, ∀ y, 0 < y j → ∃ a, 0 < a j ∧ X t a = y) := by
  obtain ⟨X, hX0, hXc, hXd, honto⟩ := exists_flow_onto sol
  let u := EAS.ClassicalDensityCharacteristics.velocity sol
  let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
  have hDuc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous
  obtain ⟨K, hK⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound Du
    (hDuc.continuousOn (s := Icc 0 T))
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) : LipschitzWith K (u s) :=
    EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound (u s) (Du s)
      (sol.fields.velocity_hasFDerivAt (projIcc 0 T hT s))
      (fun y => ((Du s).norm_coe_le_norm y).trans (hK s hs))
  have hd (a : OriginSpace d) (s : ℝ) (hs : s ∈ Ioo 0 T) :=
    (hXd a s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  exact ⟨X, hX0, hXc, hd, EAS.CoordinateFlowGeometry.positive_halfspace_onto j X
    (fun s => u s) hXc hd hX0 hu (fun s _ => hz (projIcc 0 T hT s)) honto⟩

end EAS.ClassicalFlow

#print axioms EAS.ClassicalFlow.exists_flow_onto
#print axioms EAS.ClassicalFlow.density_nonneg

#print axioms EAS.ClassicalFlow.time_bound

#print axioms EAS.ClassicalFlow.exists_halfspace_onto
