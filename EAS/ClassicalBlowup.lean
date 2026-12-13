import EAS.ClassicalOriginConditions

namespace EAS.ClassicalBlowup

open MeasureTheory Set

/-- The compact-interval pointwise compression and lifespan estimate
from the manuscript's INITIAL assumptions. Every propagated B–C input,
including PDE uniqueness, is derived from the genuine classical class. -/
theorem compression {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hr : EAS.ClassicalDensityW11.Regular sol.fields)
    (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1)
    (hρinit : ∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (hρsym : ∀ j x, sol.fields.density ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) = sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (husym : ∀ j x, sol.fields.velocity ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) =
      EAS.reflectCoord j (sol.fields.velocity ⟨0, le_rfl, hT⟩ x))
    (houtinit : ∀ j : Fin d, ∀ x, 0 ≤ x j.succ * (sol.fields.velocity ⟨0, le_rfl, hT⟩ x) j.succ)
    (hzero : EAS.ClassicalInterval.initialCompression hT σ sol.fields < 0) :
    T < 1 / (-(EAS.ClassicalInterval.longitudinal sol.fields ⟨0, le_rfl, hT⟩ +
      EAS.originConvolution σ (sol.fields.density ⟨0, le_rfl, hT⟩))) ∧
      0 < 1 + T * (EAS.ClassicalInterval.longitudinal sol.fields ⟨0, le_rfl, hT⟩ +
        EAS.originConvolution σ (sol.fields.density ⟨0, le_rfl, hT⟩)) ∧
      EAS.ClassicalInterval.longitudinal sol.fields ⟨T, hT, le_rfl⟩ ≤
        EAS.ClassicalInterval.longitudinal sol.fields ⟨T, hT, le_rfl⟩ + EAS.originConvolution σ (sol.fields.density ⟨T, hT, le_rfl⟩) ∧
      EAS.ClassicalInterval.longitudinal sol.fields ⟨T, hT, le_rfl⟩ + EAS.originConvolution σ (sol.fields.density ⟨T, hT, le_rfl⟩) ≤
        (EAS.ClassicalInterval.longitudinal sol.fields ⟨0, le_rfl, hT⟩ + EAS.originConvolution σ (sol.fields.density ⟨0, le_rfl, hT⟩)) /
          (1 + T * (EAS.ClassicalInterval.longitudinal sol.fields ⟨0, le_rfl, hT⟩ + EAS.originConvolution σ (sol.fields.density ⟨0, le_rfl, hT⟩))) := by
  have hcond := EAS.ClassicalOriginConditions.from_initial sol hr hσ.le hdim hρinit hρsym husym houtinit
  exact EAS.ClassicalInterval.compression hT hσ hdim sol hcond.velocity_zero hcond.transverse_even
    hcond.density_nonneg hcond.transverse_outward hzero

/-- The compact classical interval lies strictly before the reciprocal
negative initial compression. No propagated property is assumed. -/
theorem time_bound {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hr : EAS.ClassicalDensityW11.Regular sol.fields)
    (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1)
    (hρinit : ∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (hρsym : ∀ j x, sol.fields.density ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) = sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (husym : ∀ j x, sol.fields.velocity ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) =
      EAS.reflectCoord j (sol.fields.velocity ⟨0, le_rfl, hT⟩ x))
    (houtinit : ∀ j : Fin d, ∀ x, 0 ≤ x j.succ * (sol.fields.velocity ⟨0, le_rfl, hT⟩ x) j.succ)
    (hzero : EAS.ClassicalInterval.initialCompression hT σ sol.fields < 0) :
    T < 1 / (-EAS.ClassicalInterval.initialCompression hT σ sol.fields) :=
  (compression sol hr hσ hdim hρinit hρsym husym houtinit hzero).1

/-- Finite-time breakdown in the manuscript's full range 0<sigma<n.
A classical solution on every compact subinterval is assumed, as in the
article's a priori theorem. Local existence is a separate block D task.
The endpoint may initially be infinite. -/
theorem lifespan_le {d : ℕ} {σ g₀ : ℝ} {Tstar : WithTop ℝ}
    (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1) (hnegative : g₀ < 0)
    (hsol : ∀ t : ℝ, ∀ ht : 0 ≤ t, (t : WithTop ℝ) < Tstar →
      ∃ sol : EAS.ClassicalInterval.Solution d t ht σ,
        EAS.ClassicalDensityW11.Regular sol.fields ∧
        (∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, ht⟩ x) ∧
        (∀ j x, sol.fields.density ⟨0, le_rfl, ht⟩ (EAS.reflectCoord j x) = sol.fields.density ⟨0, le_rfl, ht⟩ x) ∧
        (∀ j x, sol.fields.velocity ⟨0, le_rfl, ht⟩ (EAS.reflectCoord j x) =
          EAS.reflectCoord j (sol.fields.velocity ⟨0, le_rfl, ht⟩ x)) ∧
        (∀ j : Fin d, ∀ x, 0 ≤ x j.succ * (sol.fields.velocity ⟨0, le_rfl, ht⟩ x) j.succ) ∧
        EAS.ClassicalInterval.initialCompression ht σ sol.fields = g₀) :
    Tstar ≤ ((1 / (-g₀) : ℝ) : WithTop ℝ) := by
  apply EAS.ClassicalInterval.lifespan_le hσ hdim hnegative
  intro t ht htT
  obtain ⟨sol, hr, hρinit, hρsym, husym, houtinit, hinit⟩ := hsol t ht htT
  exact ⟨sol, EAS.ClassicalOriginConditions.from_initial sol hr hσ.le hdim hρinit hρsym husym houtinit, hinit⟩

end EAS.ClassicalBlowup

#print axioms EAS.ClassicalBlowup.compression
#print axioms EAS.ClassicalBlowup.time_bound
#print axioms EAS.ClassicalBlowup.lifespan_le
