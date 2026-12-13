import EAS.ClassicalSignFromParity
import EAS.Parity
import EAS.ClassicalLifespan

namespace EAS.ClassicalSymmetricBlowup

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The compact-interval blowup bound for a classical solution with
propagated reflection symmetry. The outward sign, density positivity,
characteristic flow and halfspace surjectivity are all consequences.
ClassicalBlowup derives propagated parity from the initial symmetry
and the actual classical PDE class. -/
theorem time_bound {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1)
    (hρinit : ∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (hρsym : ∀ t j x, sol.fields.density t (EAS.reflectCoord j x) = sol.fields.density t x)
    (husym : ∀ t j x, sol.fields.velocity t (EAS.reflectCoord j x) =
      EAS.reflectCoord j (sol.fields.velocity t x))
    (houtinit : ∀ j : Fin d, ∀ x,
      0 ≤ x j.succ * (sol.fields.velocity ⟨0, le_rfl, hT⟩ x) j.succ)
    (hzero : EAS.ClassicalInterval.longitudinal sol.fields ⟨0, le_rfl, hT⟩ +
      EAS.originConvolution σ (sol.fields.density ⟨0, le_rfl, hT⟩) < 0) :
    T < 1 / (-(EAS.ClassicalInterval.longitudinal sol.fields ⟨0, le_rfl, hT⟩ +
      EAS.originConvolution σ (sol.fields.density ⟨0, le_rfl, hT⟩))) := by
  have hu0 (t : Icc (0 : ℝ) T) : sol.fields.velocity t 0 = 0 :=
    EAS.reflection_origin_zero (husym t)
  have heven (t : Icc (0 : ℝ) T) (j : Fin d) (s : ℝ) :
      (sol.fields.velocity t (EAS.OriginLongitudinalFields.axis (-s))) j.succ =
        (sol.fields.velocity t (EAS.OriginLongitudinalFields.axis s)) j.succ := by
    have haxis : EAS.reflectCoord (0 : Fin (d + 1)) (EAS.OriginLongitudinalFields.axis s) =
        EAS.OriginLongitudinalFields.axis (-s) := by
      ext i
      by_cases hi : i = 0
      · subst i
        simp [EAS.OriginLongitudinalFields.axis]
      · simp [EAS.OriginLongitudinalFields.axis, hi, Ne.symm hi]
    have h := congrArg (fun v : OriginSpace d => v j.succ)
      (husym t 0 (EAS.OriginLongitudinalFields.axis s))
    simpa only [haxis, EAS.reflectCoord_apply, Fin.succ_ne_zero, if_false] using h
  have hout (t : Icc (0 : ℝ) T) (j : Fin d) (y : OriginSpace d) :
      0 ≤ y j.succ * (sol.fields.velocity t y) j.succ := by
    have hodd (r : Icc (0 : ℝ) T) (x : OriginSpace d) :
        (sol.fields.velocity r (EAS.reflectCoord j.succ x)) j.succ =
          -(sol.fields.velocity r x) j.succ := by
      simpa only [EAS.reflectCoord_apply, if_true] using
        congrArg (fun v : OriginSpace d => v j.succ) (husym r j.succ x)
    have h := EAS.ClassicalSignFromParity.outward_sign sol hσ.le hdim j.succ hρinit
      (fun r => hρsym r j.succ) hodd (houtinit j) t.val t.property y
    simpa only [EAS.ClassicalDensityCharacteristics.velocity,
      EAS.ClassicalInterval.extend_of_mem hT _ t.property] using h
  exact EAS.ClassicalFlow.time_bound sol hσ hdim hu0 heven hρinit hout hzero

/-- The maximal endpoint is finite and bounded by the initial compression,
provided every compact classical restriction has the propagated symmetries.
This includes an initially infinite endpoint and does not assume local PDE
existence or a continuation theorem. -/
theorem lifespan_le {d : ℕ} {σ g₀ : ℝ} {Tstar : WithTop ℝ}
    (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1) (hnegative : g₀ < 0)
    (hsol : ∀ t : ℝ, ∀ ht : 0 ≤ t, (t : WithTop ℝ) < Tstar →
      ∃ sol : EAS.ClassicalInterval.Solution d t ht σ,
        (∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, ht⟩ x) ∧
        (∀ r j x, sol.fields.density r (EAS.reflectCoord j x) = sol.fields.density r x) ∧
        (∀ r j x, sol.fields.velocity r (EAS.reflectCoord j x) =
          EAS.reflectCoord j (sol.fields.velocity r x)) ∧
        (∀ j : Fin d, ∀ x, 0 ≤ x j.succ * (sol.fields.velocity ⟨0, le_rfl, ht⟩ x) j.succ) ∧
        EAS.ClassicalInterval.initialCompression ht σ sol.fields = g₀) :
    Tstar ≤ ((1 / (-g₀) : ℝ) : WithTop ℝ) := by
  apply EAS.MaximalLifespan.lifespan_le_reciprocal hnegative
  intro t ht htT
  obtain ⟨sol, hρinit, hρsym, husym, houtinit, hinit⟩ := hsol t ht htT
  have hzero : EAS.ClassicalInterval.initialCompression ht σ sol.fields < 0 := by
    rw [hinit]
    exact hnegative
  have h := time_bound sol hσ hdim hρinit hρsym husym houtinit hzero
  change t < 1 / (-EAS.ClassicalInterval.initialCompression ht σ sol.fields) at h
  rwa [hinit] at h

end EAS.ClassicalSymmetricBlowup

#print axioms EAS.ClassicalSymmetricBlowup.time_bound

#print axioms EAS.ClassicalSymmetricBlowup.lifespan_le
