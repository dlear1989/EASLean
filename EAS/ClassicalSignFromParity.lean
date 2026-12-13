import EAS.ClassicalHalfSpaceFlow
import EAS.ClassicalHalfSpaceSign

namespace EAS.ClassicalSignFromParity

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The reflected classical PDE preserves the outward coordinate sign.
Only propagated parity and initial density/sign conditions are supplied:
characteristics, halfspace surjectivity and density positivity are derived. -/
theorem outward_sign {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (j : Fin (d + 1))
    (hρinit : ∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (heven : ∀ t, ∀ y, sol.fields.density t (EAS.reflectCoord j y) = sol.fields.density t y)
    (hodd : ∀ t, ∀ y, (sol.fields.velocity t (EAS.reflectCoord j y)) j = -(sol.fields.velocity t y) j)
    (hinit : ∀ x, 0 ≤ x j * (sol.fields.velocity ⟨0, le_rfl, hT⟩ x) j) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ x j * (EAS.ClassicalDensityCharacteristics.velocity sol t x) j := by
  have hz (t : Icc (0 : ℝ) T) (x : OriginSpace d) (hx : x j = 0) :
      (sol.fields.velocity t x) j = 0 := by
    have hfix : EAS.reflectCoord j x = x := by
      ext i
      by_cases hi : i = j
      · subst i
        simp [EAS.reflectCoord, hx]
      · simp [EAS.reflectCoord, hi]
    have h := hodd t x
    rw [hfix] at h
    linarith
  obtain ⟨X, hXc, hXd, honto⟩ := EAS.ClassicalHalfSpaceFlow.exists_flow sol j hz
  have hp := EAS.ClassicalFlow.density_nonneg sol hρinit
  apply EAS.ClassicalHalfSpaceSign.outward_sign sol hσ hdim j X hXc hXd honto
    ?_ heven hodd hinit
  intro t y
  simpa only [EAS.ClassicalDensityCharacteristics.density,
    EAS.ClassicalInterval.extend_of_mem hT _ t.property] using hp t.val t.property y

end EAS.ClassicalSignFromParity

#print axioms EAS.ClassicalSignFromParity.outward_sign
