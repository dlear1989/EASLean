import EAS.ClassicalReflectionFields

namespace EAS.ClassicalReflection

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The actual classical Euler–alignment equations are invariant under
coordinate reflection, with vector reflection on velocity. -/
noncomputable def solution {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (j : Fin (d + 1)) (sol : EAS.ClassicalInterval.Solution d T hT σ) :
    EAS.ClassicalInterval.Solution d T hT σ where
  fields := EAS.ClassicalReflectionFields.fields j sol.fields
  density_equation := by
    intro s hs y
    let ρ := EAS.ClassicalInterval.extend hT sol.fields.density
    let Dρ := EAS.ClassicalInterval.extend hT sol.fields.densityDeriv
    let u := EAS.ClassicalInterval.extend hT sol.fields.velocity
    let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
    change HasDerivAt (fun z => ρ z (EAS.reflectCoord j y))
      (-(EAS.ReflectionCalculus.scalarDerivative j (Dρ s (EAS.reflectCoord j y))
          (EAS.reflectCoord j (u s (EAS.reflectCoord j y)))) - ρ s (EAS.reflectCoord j y) *
        ∑ k : Fin (d + 1),
          (EAS.ReflectionCalculus.vectorDerivative j (Du s (EAS.reflectCoord j y))
            (EuclideanSpace.single k 1)) k) s
    rw [EAS.ReflectionCalculus.density_source]
    exact sol.density_equation s hs (EAS.reflectCoord j y)
  velocity_equation := by
    intro s hs x k
    let ρ := EAS.ClassicalInterval.extend hT sol.fields.density
    let u := EAS.ClassicalInterval.extend hT sol.fields.velocity
    let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
    change HasDerivAt (fun z => (EAS.reflectCoord j (u z (EAS.reflectCoord j x))) k)
      (EAS.AlignmentIntegrability.alignment σ (fun y => ρ s (EAS.reflectCoord j y))
          (fun y => (EAS.reflectCoord j (u s (EAS.reflectCoord j y))) k) x -
        (EAS.ReflectionCalculus.vectorDerivative j (Du s (EAS.reflectCoord j x))
          (EAS.reflectCoord j (u s (EAS.reflectCoord j x)))) k) s
    rw [EAS.AlignmentReflection.component, EAS.ReflectionCalculus.advection]
    have h := sol.velocity_equation s hs (EAS.reflectCoord j x) k
    change HasDerivAt (fun z => (u z (EAS.reflectCoord j x)) k)
      (EAS.AlignmentIntegrability.alignment σ (ρ s) (fun y => (u s y) k)
        (EAS.reflectCoord j x) - (Du s (EAS.reflectCoord j x) (u s (EAS.reflectCoord j x))) k) s at h
    by_cases hk : k = j
    · subst k
      convert h.neg using 1 <;> simp only [EAS.reflectCoord_apply, if_true, neg_one_mul]
      · rfl
      · ring
    · simpa only [EAS.reflectCoord_apply, if_neg hk, one_mul] using h

end EAS.ClassicalReflection

#print axioms EAS.ClassicalReflection.solution
