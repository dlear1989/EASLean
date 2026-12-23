import EAS.ClassicalReflectionFields

namespace EAS.ClassicalDensityW11

set_option maxHeartbeats 1500000

open MeasureTheory Set Filter
open scoped Topology

/-- The extra density regularity in the manuscript's uniqueness class.
The density itself is already continuously L1 in Fields; this property
adds the corresponding conditions for its genuine spatial derivative. -/
structure Regular {d : ℕ} {T : ℝ} (f : EAS.ClassicalInterval.Fields d T) : Prop where
  integrable : ∀ t, Integrable (fun y => ‖f.densityDeriv t y‖)
  continuous_L1 : ∀ t, Tendsto (fun r => ∫ y, ‖f.densityDeriv r y - f.densityDeriv t y‖)
    (𝓝 t) (𝓝 0)

/-- Reflection is an isometry also for scalar derivative operator norms. -/
theorem norm_precompose {d : ℕ} (j : Fin (d + 1))
    (D : OriginSpace d →L[ℝ] ℝ) :
    ‖EAS.ClassicalReflectionFields.precompose j ℝ D‖ = ‖D‖ :=
  D.opNorm_comp_linearIsometryEquiv (EAS.ReflectedIntegration.reflection j)

/-- Reflection preserves precisely the missing W^{1,1} regularity. -/
theorem reflection {d : ℕ} {T : ℝ} (j : Fin (d + 1))
    (f : EAS.ClassicalInterval.Fields d T) (hf : Regular f) :
    Regular (EAS.ClassicalReflectionFields.fields j f) := by
  have hn (t : Icc (0 : ℝ) T) (y : OriginSpace d) :
      ‖(EAS.ClassicalReflectionFields.fields j f).densityDeriv t y‖ =
        ‖f.densityDeriv t (EAS.reflectCoord j y)‖ := norm_precompose j _
  have hd (r t : Icc (0 : ℝ) T) (y : OriginSpace d) :
      ‖(EAS.ClassicalReflectionFields.fields j f).densityDeriv r y -
        (EAS.ClassicalReflectionFields.fields j f).densityDeriv t y‖ =
        ‖f.densityDeriv r (EAS.reflectCoord j y) - f.densityDeriv t (EAS.reflectCoord j y)‖ := by
    change ‖EAS.ClassicalReflectionFields.precompose j ℝ _ -
      EAS.ClassicalReflectionFields.precompose j ℝ _‖ = _
    rw [← map_sub, norm_precompose]
    rfl
  constructor
  · intro t
    simp_rw [hn]
    exact ((EAS.ReflectedIntegration.reflection_measurePreserving j).integrable_comp_emb
      (EAS.ReflectedIntegration.reflection j).toHomeomorph.measurableEmbedding).mpr (hf.integrable t)
  · intro t
    simp_rw [hd]
    have heq (r : Icc (0 : ℝ) T) :
        (∫ y, ‖f.densityDeriv r (EAS.reflectCoord j y) - f.densityDeriv t (EAS.reflectCoord j y)‖) =
          ∫ y, ‖f.densityDeriv r y - f.densityDeriv t y‖ :=
      (EAS.ReflectedIntegration.reflection_measurePreserving j).integral_comp
        (EAS.ReflectedIntegration.reflection j).toHomeomorph.measurableEmbedding
        (fun y => ‖f.densityDeriv r y - f.densityDeriv t y‖)
    simpa only [heq] using hf.continuous_L1 t

end EAS.ClassicalDensityW11

#print axioms EAS.ClassicalDensityW11.reflection
