import EAS.AlignmentReflection

namespace EAS.ReflectionCalculus

open MeasureTheory

noncomputable def linear {d : ℕ} (j : Fin (d + 1)) : OriginSpace d →L[ℝ] OriginSpace d :=
  (EAS.ReflectedIntegration.reflection j).toContinuousLinearMap

noncomputable def scalarDerivative {d : ℕ} (j : Fin (d + 1))
    (D : OriginSpace d →L[ℝ] ℝ) : OriginSpace d →L[ℝ] ℝ := D.comp (linear j)

noncomputable def vectorDerivative {d : ℕ} (j : Fin (d + 1))
    (D : OriginSpace d →L[ℝ] OriginSpace d) : OriginSpace d →L[ℝ] OriginSpace d :=
  (linear j).comp (D.comp (linear j))

@[simp] theorem linear_apply {d : ℕ} (j : Fin (d + 1)) (x : OriginSpace d) :
    linear j x = EAS.reflectCoord j x := rfl

/-- The actual spatial derivative of a reflected scalar field. -/
theorem scalar_hasFDerivAt {d : ℕ} (j : Fin (d + 1))
    (f : OriginSpace d → ℝ) (D : OriginSpace d →L[ℝ] ℝ) (x : OriginSpace d)
    (hf : HasFDerivAt f D (EAS.reflectCoord j x)) :
    HasFDerivAt (fun y => f (EAS.reflectCoord j y)) (scalarDerivative j D) x :=
  hf.comp x (linear j).hasFDerivAt

/-- The actual spatial derivative of a reflected vector field. -/
theorem vector_hasFDerivAt {d : ℕ} (j : Fin (d + 1))
    (u : OriginSpace d → OriginSpace d) (D : OriginSpace d →L[ℝ] OriginSpace d)
    (x : OriginSpace d) (hu : HasFDerivAt u D (EAS.reflectCoord j x)) :
    HasFDerivAt (fun y => EAS.reflectCoord j (u (EAS.reflectCoord j y)))
      (vectorDerivative j D) x :=
  (linear j).hasFDerivAt.comp x (hu.comp x (linear j).hasFDerivAt)

/-- Conjugating the velocity derivative by the reflection preserves every
coordinate contribution to its trace. -/
theorem diagonal {d : ℕ} (j k : Fin (d + 1))
    (D : OriginSpace d →L[ℝ] OriginSpace d) :
    (vectorDerivative j D (EuclideanSpace.single k 1)) k =
      (D (EuclideanSpace.single k 1)) k := by
  have hb : EAS.reflectCoord j (EuclideanSpace.single k (1 : ℝ)) =
      if k = j then -EuclideanSpace.single k 1 else EuclideanSpace.single k 1 := by
    by_cases hk : k = j
    · subst j
      ext i
      by_cases hi : i = k <;> simp [hi]
    · ext i
      by_cases hi : i = k
      · subst i
        simp [hk]
      · simp [hk, hi]
  change (EAS.reflectCoord j (D (EAS.reflectCoord j (EuclideanSpace.single k 1)))) k = _
  rw [hb]
  by_cases hk : k = j
  · simp [hk, EAS.reflectCoord_apply, map_neg]
  · simp [hk, EAS.reflectCoord_apply]

/-- The continuity-equation source is covariant under reflection. -/
theorem density_source {d : ℕ} (j : Fin (d + 1)) (ρ : ℝ)
    (Dρ : OriginSpace d →L[ℝ] ℝ) (u : OriginSpace d)
    (Du : OriginSpace d →L[ℝ] OriginSpace d) :
    -(scalarDerivative j Dρ (EAS.reflectCoord j u)) - ρ *
      ∑ k : Fin (d + 1), (vectorDerivative j Du (EuclideanSpace.single k 1)) k =
    -Dρ u - ρ * ∑ k : Fin (d + 1), (Du (EuclideanSpace.single k 1)) k := by
  simp only [diagonal, scalarDerivative, ContinuousLinearMap.comp_apply, linear_apply,
    EAS.reflectCoord_twice]

/-- The advective term transforms as a vector. -/
theorem advection {d : ℕ} (j : Fin (d + 1))
    (Du : OriginSpace d →L[ℝ] OriginSpace d) (u : OriginSpace d) :
    vectorDerivative j Du (EAS.reflectCoord j u) = EAS.reflectCoord j (Du u) := by
  simp only [vectorDerivative, ContinuousLinearMap.comp_apply, linear_apply,
    EAS.reflectCoord_twice]

end EAS.ReflectionCalculus

#print axioms EAS.ReflectionCalculus.vector_hasFDerivAt
#print axioms EAS.ReflectionCalculus.density_source
