import EAS.ClassicalInitialSign
import EAS.ClassicalLifespan
import EAS.Parity

namespace EAS.ClassicalOriginConditions

open MeasureTheory Set

/-- All the propagated B–C properties needed by A are consequences of
the manuscript's initial symmetry/sign assumptions and classical class. -/
theorem from_initial {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hr : EAS.ClassicalDensityW11.Regular sol.fields)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρinit : ∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (hρsym : ∀ j x, sol.fields.density ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) = sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (husym : ∀ j x, sol.fields.velocity ⟨0, le_rfl, hT⟩ (EAS.reflectCoord j x) =
      EAS.reflectCoord j (sol.fields.velocity ⟨0, le_rfl, hT⟩ x))
    (houtinit : ∀ j : Fin d, ∀ x, 0 ≤ x j.succ * (sol.fields.velocity ⟨0, le_rfl, hT⟩ x) j.succ) :
    EAS.ClassicalInterval.OriginConditions sol.fields := by
  have hp (j : Fin (d + 1)) := EAS.ClassicalInitialSign.parity sol hr hσ hdim j (hρsym j) (husym j)
  have hus (t : Icc (0 : ℝ) T) (j : Fin (d + 1)) (x : OriginSpace d) := (hp j t x).2
  refine ⟨fun t => EAS.reflection_origin_zero (hus t), ?_, ?_, ?_⟩
  · intro t j s
    have haxis : EAS.reflectCoord (0 : Fin (d + 1)) (EAS.OriginLongitudinalFields.axis s) =
        EAS.OriginLongitudinalFields.axis (-s) := by
      ext i
      by_cases hi : i = 0
      · subst i
        simp [EAS.OriginLongitudinalFields.axis]
      · simp [EAS.OriginLongitudinalFields.axis, hi]
    have h := congrArg (fun v : OriginSpace d => v j.succ) (hus t 0 (EAS.OriginLongitudinalFields.axis s))
    simpa only [haxis, EAS.reflectCoord_apply, Fin.succ_ne_zero, if_false] using h
  · intro t x
    have h := EAS.ClassicalFlow.density_nonneg sol hρinit t.val t.property x
    simpa only [EAS.ClassicalDensityCharacteristics.density,
      EAS.ClassicalInterval.extend_of_mem hT _ t.property] using h
  · intro t j x
    exact EAS.ClassicalInitialSign.outward_sign sol hr hσ hdim j.succ hρinit
      (hρsym j.succ) (husym j.succ) (houtinit j) t x

end EAS.ClassicalOriginConditions

#print axioms EAS.ClassicalOriginConditions.from_initial
