import EAS.ClassicalUniqueness
import EAS.ClassicalSignFromParity

namespace EAS.ClassicalInitialSign

open MeasureTheory Set

/-- Initial reflection symmetries propagate in the actual classical
class. PDE covariance and uniqueness are proved, not assumed. -/
theorem parity {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hr : EAS.ClassicalDensityW11.Regular sol.fields)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (j : Fin (d + 1))
    (hρ : ∀ x, sol.fields.density ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) = sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (hu : ∀ x, sol.fields.velocity ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) =
      EAS.reflectCoord j (sol.fields.velocity ⟨0, le_rfl, hT⟩ x)) :
    ∀ t x, sol.fields.density t (EAS.reflectCoord j x) = sol.fields.density t x ∧
      sol.fields.velocity t (EAS.reflectCoord j x) = EAS.reflectCoord j (sol.fields.velocity t x) :=
  EAS.ClassicalParity.from_uniqueness sol hr (EAS.ClassicalUniqueness.unique sol hr hσ hdim) j hρ hu

/-- Block B from the manuscript's initial conditions and classical PDE
class: transverse outward sign persists. No propagated parity, spatial
infimum minimizer, flow, source estimate or PDE uniqueness is assumed. -/
theorem outward_sign {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hr : EAS.ClassicalDensityW11.Regular sol.fields)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (j : Fin (d + 1))
    (hρinit : ∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (hρsym : ∀ x, sol.fields.density ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) = sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (husym : ∀ x, sol.fields.velocity ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) =
      EAS.reflectCoord j (sol.fields.velocity ⟨0, le_rfl, hT⟩ x))
    (houtinit : ∀ x, 0 ≤ x j * (sol.fields.velocity ⟨0, le_rfl, hT⟩ x) j) :
    ∀ t x, 0 ≤ x j * (sol.fields.velocity t x) j := by
  have hp := parity sol hr hσ hdim j hρsym husym
  have hodd t x : (sol.fields.velocity t (EAS.reflectCoord j x)) j = -(sol.fields.velocity t x) j := by
    simpa only [EAS.reflectCoord_apply, if_true] using congrArg (fun v : OriginSpace d => v j) (hp t x).2
  have h := EAS.ClassicalSignFromParity.outward_sign sol hσ hdim j hρinit
    (fun t x => (hp t x).1) hodd houtinit
  intro t x
  simpa only [EAS.ClassicalDensityCharacteristics.velocity,
    EAS.ClassicalInterval.extend_of_mem hT _ t.property] using h t.val t.property x

end EAS.ClassicalInitialSign

#print axioms EAS.ClassicalInitialSign.parity
#print axioms EAS.ClassicalInitialSign.outward_sign
