import EAS.ClassicalParity
import EAS.ClassicalSymmetricBlowup

namespace EAS.ClassicalInitialBlowup

open MeasureTheory Set

/-- The a priori time bound from initial reflection symmetry and sign.
This conditional interface states uniqueness explicitly. ClassicalBlowup
derives that property and gives the result directly from the classical
class and initial data. -/
theorem time_bound {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hregular : EAS.ClassicalDensityW11.Regular sol.fields)
    (huniq : EAS.ClassicalParity.Unique sol)
    (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1)
    (hρinit : ∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (hρsym : ∀ j x, sol.fields.density ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) =
      sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (husym : ∀ j x, sol.fields.velocity ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) =
      EAS.reflectCoord j (sol.fields.velocity ⟨0, le_rfl, hT⟩ x))
    (houtinit : ∀ j : Fin d, ∀ x,
      0 ≤ x j.succ * (sol.fields.velocity ⟨0, le_rfl, hT⟩ x) j.succ)
    (hzero : EAS.ClassicalInterval.initialCompression hT σ sol.fields < 0) :
    T < 1 / (-EAS.ClassicalInterval.initialCompression hT σ sol.fields) := by
  have hp (j : Fin (d + 1)) :=
    EAS.ClassicalParity.from_uniqueness sol hregular huniq j (hρsym j) (husym j)
  exact EAS.ClassicalSymmetricBlowup.time_bound sol hσ hdim hρinit
    (fun t j x => (hp j t x).1) (fun t j x => (hp j t x).2) houtinit hzero

end EAS.ClassicalInitialBlowup

#print axioms EAS.ClassicalInitialBlowup.time_bound
