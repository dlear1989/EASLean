import EAS.FiniteLinearODE
import EAS.ClassicalDensityCharacteristics

namespace EAS.ClassicalVariationalFlow

open Set
open scoped Topology BoundedContinuousFunction

/-- Construct the full operator-valued variational solution along a
classical characteristic, on the whole compact interval. -/
theorem exists_variation {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (γ : ℝ → OriginSpace d) (hγ : ContinuousOn γ (Icc 0 T)) :
    ∃ J : ℝ → (OriginSpace d →L[ℝ] OriginSpace d),
      J 0 = ContinuousLinearMap.id ℝ (OriginSpace d) ∧ ContinuousOn J (Icc 0 T) ∧
      ∀ s ∈ Icc 0 T, HasDerivWithinAt J
        ((EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv s (γ s)).comp (J s)) (Icc 0 T) s := by
  let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
  have hDu := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous
  have he : Continuous (fun p : (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)) × OriginSpace d =>
      p.1 p.2) := continuous_eval
  have hc : ContinuousOn (fun s => Du s (γ s)) (Icc 0 T) :=
    he.comp_continuousOn (hDu.continuousOn.prodMk hγ)
  let A : ℝ → (OriginSpace d →L[ℝ] OriginSpace d) →L[ℝ] (OriginSpace d →L[ℝ] OriginSpace d) :=
    fun s => ContinuousLinearMap.compL ℝ (OriginSpace d) (OriginSpace d) (OriginSpace d) (Du s (γ s))
  have hAc : ContinuousOn A (Icc 0 T) :=
    (ContinuousLinearMap.compL ℝ (OriginSpace d) (OriginSpace d) (OriginSpace d)).continuous.comp_continuousOn hc
  exact EAS.FiniteLinearODE.exists_solution hT A hAc (ContinuousLinearMap.id ℝ (OriginSpace d))

end EAS.ClassicalVariationalFlow

#print axioms EAS.ClassicalVariationalFlow.exists_variation
