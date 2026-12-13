import EAS.ClassicalDifferenceNorms

namespace EAS.ClassicalComponentBounds

open MeasureTheory Set
open scoped NNReal BoundedContinuousFunction

theorem component_norm_le {d : ℕ} (u : OriginSpace d →ᵇ OriginSpace d) (k : Fin (d + 1)) :
    ‖EAS.AlignmentTime.component k u‖ ≤ ‖u‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  exact (PiLp.norm_apply_le (u x) k).trans (u.norm_coe_le_norm x)

theorem component_sub_norm_le {d : ℕ} (u v : OriginSpace d →ᵇ OriginSpace d) (k : Fin (d + 1)) :
    ‖EAS.AlignmentTime.component k u - EAS.AlignmentTime.component k v‖ ≤ ‖u - v‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  change ‖(u x) k - (v x) k‖ ≤ ‖u - v‖
  have h := (PiLp.norm_apply_le (u x - v x) k).trans ((u - v).norm_coe_le_norm x)
  exact h

theorem component_lipschitz {d : ℕ} {K : ℝ≥0} (u : OriginSpace d → OriginSpace d)
    (hu : LipschitzWith K u) (k : Fin (d + 1)) : LipschitzWith K (fun x => (u x) k) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ = ‖(u x - u y) k‖ := by simp only [Real.dist_eq, PiLp.sub_apply, Real.norm_eq_abs]
    _ ≤ ‖u x - u y‖ := PiLp.norm_apply_le _ _
    _ ≤ _ := by simpa only [dist_eq_norm] using hu.dist_le_mul x y

/-- The actual difference of velocity derivatives controls the global
Lipschitz constant of the velocity difference. -/
theorem difference_lipschitz {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ) (s : ℝ) :
    LipschitzWith (Real.toNNReal (EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s))
      (fun x => EAS.ClassicalDensityCharacteristics.velocity sol₁ s x -
        EAS.ClassicalDensityCharacteristics.velocity sol₀ s x) := by
  apply EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound _
    (fun x => EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv s x -
      EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv s x)
    (fun x => (sol₁.fields.velocity_hasFDerivAt (projIcc 0 T hT s) x).sub
      (sol₀.fields.velocity_hasFDerivAt (projIcc 0 T hT s) x))
  intro x
  unfold EAS.ClassicalDifferenceNorms.derivativeSup
  rw [Real.coe_toNNReal _ dist_nonneg, ← dist_eq_norm]
  exact BoundedContinuousFunction.dist_coe_le_dist (f := EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv s)
    (g := EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv s) x

/-- Coordinate-line derivatives follow from the real Frechet derivative. -/
theorem axis_derivative {d : ℕ} (u : OriginSpace d → OriginSpace d)
    (Du : OriginSpace d → OriginSpace d →L[ℝ] OriginSpace d)
    (hu : ∀ x, HasFDerivAt u (Du x) x) (i k : Fin (d + 1)) (x : OriginSpace d) (r : ℝ) :
    HasDerivAt (fun q => (u (EAS.RegularizedAlignment.axis i x q)) k)
      ((Du (EAS.RegularizedAlignment.axis i x r) (EuclideanSpace.single i 1)) k) r := by
  have ha : HasDerivAt (EAS.RegularizedAlignment.axis i x) (EuclideanSpace.single i 1) r := by
    convert (hasDerivAt_const r x).add ((hasDerivAt_id r).smul_const
      (EuclideanSpace.single i (1 : ℝ))) using 1 <;>
      simp only [EAS.RegularizedAlignment.axis, zero_add, one_smul, id_eq]
    ext q j
    rfl
  have h := (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt r ((hu _).comp_hasDerivAt r ha)
  simpa only [Function.comp_def, PiLp.proj_apply] using h

end EAS.ClassicalComponentBounds

#print axioms EAS.ClassicalComponentBounds.difference_lipschitz
