import EAS.OriginAnalyticSource
import EAS.OriginClassicalFlux

namespace EAS.OriginLongitudinalFields

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

noncomputable def axis {d : ℕ} (s : ℝ) : OriginSpace d :=
  s • EuclideanSpace.single (0 : Fin (d + 1)) 1

/-- Coordinate derivatives on the first axis are obtained directly from
the Fréchet derivative of the classical velocity. -/
theorem axis_component_derivative {d : ℕ} (u : OriginSpace d → OriginSpace d)
    (Du : OriginSpace d → OriginSpace d →L[ℝ] OriginSpace d)
    (hDu : ∀ y, HasFDerivAt u (Du y) y) (k : Fin (d + 1)) (s : ℝ) :
    HasDerivAt (fun r => (u (axis r)) k)
      ((Du (axis s) (EuclideanSpace.single (0 : Fin (d + 1)) 1)) k) s := by
  have ha : HasDerivAt (axis (d := d)) (EuclideanSpace.single (0 : Fin (d + 1)) 1) s := by
    convert (hasDerivAt_id s).smul_const
      (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) using 1 <;>
      simp only [one_smul, id_eq]
    ext r k
    rfl
  have hv := (hDu (axis s)).comp_hasDerivAt s ha
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s hv
  simpa only [Function.comp_def, PiLp.proj_apply] using hc

/-- Derivatives of the gradient components on the same axis come from
the actual second Fréchet derivative, not from an assumed mixed identity. -/
theorem axis_gradient_derivative {d : ℕ}
    (Du : OriginSpace d → OriginSpace d →L[ℝ] OriginSpace d)
    (DDu : OriginSpace d → OriginSpace d →L[ℝ] (OriginSpace d →L[ℝ] OriginSpace d))
    (hDDu : ∀ y, HasFDerivAt Du (DDu y) y) (k : Fin (d + 1)) (s : ℝ) :
    HasDerivAt (fun r => (Du (axis r) (EuclideanSpace.single k 1)) 0)
      ((DDu (axis s) (EuclideanSpace.single (0 : Fin (d + 1)) 1)
        (EuclideanSpace.single k 1)) 0) s := by
  have ha : HasDerivAt (axis (d := d)) (EuclideanSpace.single (0 : Fin (d + 1)) 1) s := by
    convert (hasDerivAt_id s).smul_const
      (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) using 1 <;>
      simp only [one_smul, id_eq]
    ext r k
    rfl
  have hv := ((hDDu (axis s)).comp_hasDerivAt s ha).clm_apply
    (hasDerivAt_const s (EuclideanSpace.single k (1 : ℝ)))
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).hasFDerivAt.comp_hasDerivAt s hv
  simpa only [Function.comp_def, PiLp.proj_apply, map_zero, add_zero] using hc

/-- The coefficient a is continuous in time from C_t C_b^1 velocity. -/
theorem coefficient_continuousOn {d : ℕ} {T : ℝ}
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (hDu : ContinuousOn Du (Icc 0 T)) :
    ContinuousOn (fun s => (Du s 0 (EuclideanSpace.single (0 : Fin (d + 1)) 1)) 0) (Icc 0 T) := by
  have he := (BoundedContinuousFunction.evalCLM ℝ (0 : OriginSpace d)).continuous.comp_continuousOn hDu
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).continuous.comp_continuousOn
    (he.clm_apply continuousOn_const)

end EAS.OriginLongitudinalFields

#print axioms EAS.OriginLongitudinalFields.axis_component_derivative
#print axioms EAS.OriginLongitudinalFields.axis_gradient_derivative
#print axioms EAS.OriginLongitudinalFields.coefficient_continuousOn
