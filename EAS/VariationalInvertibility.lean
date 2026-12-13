import EAS.BoundedFlowStability

namespace EAS.VariationalInvertibility

open Set
open scoped NNReal

/-- Backward uniqueness makes the constructed variational map injective;
no determinant or invertibility hypothesis is assumed. -/
theorem injective {d : ℕ} {T : ℝ} {K : ℝ≥0}
    (D : ℝ → OriginSpace d →L[ℝ] OriginSpace d)
    (J : ℝ → OriginSpace d →L[ℝ] OriginSpace d)
    (hK : ∀ s ∈ Icc 0 T, ‖D s‖ ≤ (K : ℝ))
    (hJ0 : J 0 = ContinuousLinearMap.id ℝ (OriginSpace d))
    (hJc : ContinuousOn J (Icc 0 T))
    (hJd : ∀ s ∈ Icc 0 T, HasDerivWithinAt J ((D s).comp (J s)) (Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Function.Injective (J t) := by
  intro v w hvw
  let f := fun s => J s (v-w)
  have hf (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt f (D s (f s)) (Icc 0 T) s := by
    have h := (hJd s hs).clm_apply (hasDerivAt_const s (v-w)).hasDerivWithinAt
    simpa only [map_zero, add_zero, ContinuousLinearMap.comp_apply] using h
  have hz (s : ℝ) (_hs : s ∈ Icc 0 T) : HasDerivWithinAt (fun _ : ℝ => (0 : OriginSpace d))
      (D s 0) (Icc 0 T) s := by simpa only [map_zero] using hasDerivWithinAt_const s (Icc 0 T) (0 : OriginSpace d)
  have h := EAS.BoundedFlowStability.distance_backward (fun s => D s)
    (fun s hs => (D s).lipschitzWith_of_opNorm_le (hK s hs)) f (fun _ => 0)
    (hJc.clm_apply continuousOn_const) continuousOn_const hf hz ht
  have he : f t = 0 := by dsimp only [f]; rw [map_sub, hvw, sub_self]
  simp only [he, dist_self, zero_mul, f, hJ0, ContinuousLinearMap.id_apply, dist_zero_right] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end EAS.VariationalInvertibility

#print axioms EAS.VariationalInvertibility.injective
