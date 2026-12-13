import EAS.ClassicalInitialSign
import EAS.ClassicalComponentBounds
import EAS.Parity

namespace EAS.ClassicalSymmetryDerivatives

open MeasureTheory Set

/-- The off-diagonal velocity derivatives vanish at the origin, derived
from initial reflection symmetry and the genuine classical derivative. -/
theorem off_diagonal_zero {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hr : EAS.ClassicalDensityW11.Regular sol.fields)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (i j : Fin (d + 1)) (hij : i ≠ j)
    (hρsym : ∀ x, sol.fields.density ⟨0, le_rfl, hT⟩ (EAS.reflectCoord i x) = sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (husym : ∀ x, sol.fields.velocity ⟨0, le_rfl, hT⟩ (EAS.reflectCoord i x) =
      EAS.reflectCoord i (sol.fields.velocity ⟨0, le_rfl, hT⟩ x)) :
    ∀ t, (sol.fields.velocityDeriv t 0 (EuclideanSpace.single j 1)) i = 0 := by
  have hp := EAS.ClassicalInitialSign.parity sol hr hσ hdim i hρsym husym
  intro t
  have hz (r : ℝ) : (sol.fields.velocity t (EAS.RegularizedAlignment.axis j 0 r)) i = 0 := by
    apply EAS.reflection_boundary_zero i (fun x => (hp t x).2)
    simp [EAS.RegularizedAlignment.axis, hij]
  have hd := EAS.ClassicalComponentBounds.axis_derivative (sol.fields.velocity t)
    (fun x => sol.fields.velocityDeriv t x) (sol.fields.velocity_hasFDerivAt t) j i 0 0
  have heq : (fun r => (sol.fields.velocity t (EAS.RegularizedAlignment.axis j 0 r)) i) =
      (fun _ : ℝ => 0) := funext hz
  rw [heq] at hd
  simpa only [EAS.RegularizedAlignment.axis, zero_smul, add_zero] using
    hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

end EAS.ClassicalSymmetryDerivatives

#print axioms EAS.ClassicalSymmetryDerivatives.off_diagonal_zero
