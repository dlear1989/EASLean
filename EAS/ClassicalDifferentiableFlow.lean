import EAS.ClassicalFlowHomeomorph
import EAS.ClassicalVariationalFlow
import EAS.FlowFrechetCriterion

set_option maxHeartbeats 800000

namespace EAS.ClassicalDifferentiableFlow

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The classical PDE fields construct a flow and its genuine derivative
in the initial particle. The derivative solves the variational equation;
none of those properties is assumed of the flow. -/
theorem exists_flow {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) :
    ∃ (X : ℝ → OriginSpace d → OriginSpace d)
      (J : OriginSpace d → ℝ → (OriginSpace d →L[ℝ] OriginSpace d)),
      (∀ a, X 0 a = a) ∧
      (∀ a, ContinuousOn (fun s => X s a) (Icc 0 T)) ∧
      (∀ a s, s ∈ Icc 0 T → HasDerivWithinAt (fun r => X r a)
        (EAS.ClassicalDensityCharacteristics.velocity sol s (X s a)) (Icc 0 T) s) ∧
      (∀ a s, s ∈ Icc 0 T → HasFDerivAt (X s) (J a s) a) ∧
      (∀ a, J a 0 = ContinuousLinearMap.id ℝ (OriginSpace d)) ∧
      (∀ a, ContinuousOn (J a) (Icc 0 T)) ∧
      (∀ a s, s ∈ Icc 0 T → HasDerivWithinAt (J a)
        ((EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv s (X s a)).comp (J a s)) (Icc 0 T) s) ∧
      (∀ s ∈ Icc 0 T, Function.Bijective (X s)) := by
  obtain ⟨X, K₀, hX0, hXc, hXd, he⟩ := EAS.ClassicalFlowHomeomorph.exists_flow sol
  let u := EAS.ClassicalDensityCharacteristics.velocity sol
  let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
  have hDuc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous
  have hDDuc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocitySecond_continuous
  obtain ⟨K, hK⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound Du hDuc.continuousOn
  obtain ⟨H, hH⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (EAS.ClassicalInterval.extend hT sol.fields.velocitySecond) hDDuc.continuousOn
  let L : ℝ≥0 := Real.toNNReal (Real.exp ((K₀ : ℝ) * T))
  have hXLip (s : ℝ) (hs : s ∈ Icc 0 T) : LipschitzWith L (X s) := by
    obtain ⟨e, heq, hforward, _⟩ := he s hs
    have hl : Real.toNNReal (Real.exp ((K₀ : ℝ) * s)) ≤ L :=
      Real.toNNReal_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K₀.coe_nonneg))
    have heq' : (fun a => e a) = X s := funext heq
    simpa only [heq'] using hforward.weaken hl
  have hDu (s : ℝ) (hs : s ∈ Icc 0 T) (x : OriginSpace d) : ‖Du s x‖ ≤ (K : ℝ) :=
    ((Du s).norm_coe_le_norm x).trans (hK s hs)
  have hDuLip (s : ℝ) (hs : s ∈ Icc 0 T) : LipschitzWith H (Du s) :=
    EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound (Du s)
      (fun x => EAS.ClassicalInterval.extend hT sol.fields.velocitySecond s x)
      (sol.fields.velocityDeriv_hasFDerivAt (projIcc 0 T hT s))
      (fun x => ((EAS.ClassicalInterval.extend hT sol.fields.velocitySecond s).norm_coe_le_norm x).trans (hH s hs))
  have huDeriv (r : ℝ) (_hr : r ∈ Icc 0 T) (x : OriginSpace d) :
      HasFDerivAt (fun y => u r y) (Du r x) x := by
    change HasFDerivAt (sol.fields.velocity (projIcc 0 T hT r))
      (sol.fields.velocityDeriv (projIcc 0 T hT r) x) x
    exact sol.fields.velocity_hasFDerivAt (projIcc 0 T hT r) x
  have hex (a : OriginSpace d) := EAS.ClassicalVariationalFlow.exists_variation sol (fun s => X s a) (hXc a)
  choose J hJ0 hJc hJd using hex
  refine ⟨X, J, hX0, hXc, hXd, ?_, hJ0, hJc, hJd, ?_⟩
  · intro a s hs
    exact EAS.FlowFrechetCriterion.hasFDerivAt (E := OriginSpace d) (K := K) (H := H) (L := L) (fun r x => u r x) (fun r x => Du r x) X hX0 hXc hXd hXLip
      huDeriv hDu hDuLip
      a (J a) (hJ0 a) (hJc a) (hJd a) hs
  · intro s hs
    obtain ⟨e, heq, _⟩ := he s hs
    have heq' : X s = fun a => e a := funext (fun a => (heq a).symm)
    rw [heq']
    exact e.bijective

end EAS.ClassicalDifferentiableFlow

#print axioms EAS.ClassicalDifferentiableFlow.exists_flow
