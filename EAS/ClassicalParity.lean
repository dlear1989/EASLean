import EAS.ClassicalReflection
import EAS.ClassicalDensityW11

namespace EAS.ClassicalParity

open Set

/-- The PDE uniqueness property used by the conditional parity interface.
This definition adds no axiom. ClassicalUniqueness.unique proves the property
in the manuscript's W^{1,1} density class. -/
def Unique {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) : Prop :=
  ∀ other : EAS.ClassicalInterval.Solution d T hT σ,
    EAS.ClassicalDensityW11.Regular other.fields →
    (∀ x, other.fields.density ⟨0, le_rfl, hT⟩ x = sol.fields.density ⟨0, le_rfl, hT⟩ x) →
    (∀ x, other.fields.velocity ⟨0, le_rfl, hT⟩ x = sol.fields.velocity ⟨0, le_rfl, hT⟩ x) →
    ∀ t x, other.fields.density t x = sol.fields.density t x ∧
      other.fields.velocity t x = sol.fields.velocity t x

/-- Initial parity propagates by actual PDE reflection covariance and
uniqueness. ClassicalInitialSign.parity supplies this uniqueness from
the actual classical PDE class. -/
theorem from_uniqueness {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hregular : EAS.ClassicalDensityW11.Regular sol.fields) (huniq : Unique sol)
    (j : Fin (d + 1))
    (hρ : ∀ x, sol.fields.density ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) =
      sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (hu : ∀ x, sol.fields.velocity ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) =
      EAS.reflectCoord j (sol.fields.velocity ⟨0, le_rfl, hT⟩ x)) :
    ∀ t x, sol.fields.density t (EAS.reflectCoord j x) = sol.fields.density t x ∧
      sol.fields.velocity t (EAS.reflectCoord j x) = EAS.reflectCoord j (sol.fields.velocity t x) := by
  have h := huniq (EAS.ClassicalReflection.solution j sol)
    (EAS.ClassicalDensityW11.reflection j sol.fields hregular) hρ (by
    intro x
    change EAS.reflectCoord j (sol.fields.velocity ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x)) = _
    rw [hu, EAS.reflectCoord_twice])
  intro t x
  refine ⟨(h t x).1, ?_⟩
  have hv := congrArg (EAS.reflectCoord j) (h t x).2
  change EAS.reflectCoord j (EAS.reflectCoord j (sol.fields.velocity t (EAS.reflectCoord j x))) = _ at hv
  simpa only [EAS.reflectCoord_twice] using hv

end EAS.ClassicalParity

#print axioms EAS.ClassicalParity.from_uniqueness
