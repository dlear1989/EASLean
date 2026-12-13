import EAS.ClassicalFlow
import EAS.BoundedFlowHomeomorph

namespace EAS.ClassicalFlowHomeomorph

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The actual classical velocity constructs a flow of bi-Lipschitz
homeomorphisms on the whole compact interval. Differentiability in the
initial particle and the Jacobian are deliberately separate results. -/
theorem exists_flow {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) :
    ∃ (X : ℝ → OriginSpace d → OriginSpace d) (K : ℝ≥0),
      (∀ a, X 0 a = a) ∧
      (∀ a, ContinuousOn (fun s => X s a) (Icc 0 T)) ∧
      (∀ a s, s ∈ Icc 0 T → HasDerivWithinAt (fun r => X r a)
        (EAS.ClassicalDensityCharacteristics.velocity sol s (X s a)) (Icc 0 T) s) ∧
      (∀ t ∈ Icc 0 T, ∃ e : OriginSpace d ≃ₜ OriginSpace d,
        (∀ a, e a = X t a) ∧
        LipschitzWith (Real.toNNReal (Real.exp ((K : ℝ) * t))) e ∧
        LipschitzWith (Real.toNNReal (Real.exp ((K : ℝ) * t))) e.symm) := by
  obtain ⟨X, hX0, hXc, hXd, honto⟩ := EAS.ClassicalFlow.exists_flow_onto sol
  let u := EAS.ClassicalDensityCharacteristics.velocity sol
  let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
  have hDuc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous
  obtain ⟨K, hK⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound Du
    (hDuc.continuousOn (s := Icc 0 T))
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) : LipschitzWith K (u s) :=
    EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound (u s) (Du s)
      (sol.fields.velocity_hasFDerivAt (projIcc 0 T hT s))
      (fun y => ((Du s).norm_coe_le_norm y).trans (hK s hs))
  exact ⟨X, K, hX0, hXc, hXd, fun t ht =>
    EAS.BoundedFlowHomeomorph.homeomorph (fun s => u s) hu X hX0 hXc hXd honto ht⟩

end EAS.ClassicalFlowHomeomorph

#print axioms EAS.ClassicalFlowHomeomorph.exists_flow
