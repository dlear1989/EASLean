import EAS.ReflectedIntegration
import EAS.AlignmentIntegrability

namespace EAS.AlignmentReflection

open MeasureTheory

/-- The singular alignment operator commutes with coordinate reflection.
This is a change of variables in the real full-space integral; no parity
of the fields is assumed. -/
theorem reflection {d : ℕ} (j : Fin (d + 1)) (σ : ℝ)
    (ρ v : OriginSpace d → ℝ) (x : OriginSpace d) :
    EAS.AlignmentIntegrability.alignment σ
      (fun y => ρ (EAS.reflectCoord j y)) (fun y => v (EAS.reflectCoord j y)) x =
    EAS.AlignmentIntegrability.alignment σ ρ v (EAS.reflectCoord j x) := by
  let R := EAS.ReflectedIntegration.reflection j
  have hn (y : OriginSpace d) : ‖x - y‖ = ‖EAS.reflectCoord j x - EAS.reflectCoord j y‖ := by
    exact (R.norm_map (x - y)).symm.trans (congrArg norm (R.map_sub x y))
  unfold EAS.AlignmentIntegrability.alignment
  simp_rw [hn]
  exact (EAS.ReflectedIntegration.reflection_measurePreserving j).integral_comp
    R.toHomeomorph.measurableEmbedding
      (fun y => ‖EAS.reflectCoord j x - y‖ ^ (-σ) * (v y - v (EAS.reflectCoord j x)) * ρ y)

/-- Scalar linearity in velocity, useful for the sign of a reflected
vector component. No extra integrability hypothesis is needed. -/
theorem const_mul {d : ℕ} (σ c : ℝ) (ρ v : OriginSpace d → ℝ)
    (x : OriginSpace d) :
    EAS.AlignmentIntegrability.alignment σ ρ (fun y => c * v y) x =
      c * EAS.AlignmentIntegrability.alignment σ ρ v x := by
  unfold EAS.AlignmentIntegrability.alignment
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by ring)

/-- Covariance of each component of the vector-valued alignment force. -/
theorem component {d : ℕ} (j k : Fin (d + 1)) (σ : ℝ)
    (ρ : OriginSpace d → ℝ) (u : OriginSpace d → OriginSpace d) (x : OriginSpace d) :
    EAS.AlignmentIntegrability.alignment σ (fun y => ρ (EAS.reflectCoord j y))
      (fun y => (EAS.reflectCoord j (u (EAS.reflectCoord j y))) k) x =
      (if k = j then -1 else 1) *
        EAS.AlignmentIntegrability.alignment σ ρ (fun y => (u y) k) (EAS.reflectCoord j x) := by
  have heq : (fun y => (EAS.reflectCoord j (u (EAS.reflectCoord j y))) k) =
      (fun y => (if k = j then -1 else 1) * (u (EAS.reflectCoord j y)) k) := by
    funext y
    by_cases h : k = j <;> simp [h]
  rw [heq, const_mul]
  exact congrArg (fun z => (if k = j then -1 else 1) * z)
    (reflection j σ ρ (fun y => (u y) k) x)

end EAS.AlignmentReflection

#print axioms EAS.AlignmentReflection.reflection
#print axioms EAS.AlignmentReflection.component
