import EAS.ClassicalSpatialBounds

namespace EAS.SpatialTaylorRemainder

open Set Metric
open scoped NNReal

/-- A Lipschitz spatial derivative gives the quadratic remainder needed
to differentiate characteristics in their initial point. -/
theorem quadratic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : ℝ≥0}
    (f : E → F) (Df : E → E →L[ℝ] F)
    (hd : ∀ x, HasFDerivAt f (Df x) x) (hLip : LipschitzWith H Df) (x y : E) :
    ‖f y - f x - Df x (y - x)‖ ≤ (H : ℝ) * ‖y - x‖ ^ 2 := by
  let g : E → F := fun z => f z - Df x z
  have hg (z : E) : HasFDerivAt g (Df z - Df x) z := (hd z).sub (Df x).hasFDerivAt
  have hb (z : E) (hz : z ∈ closedBall x ‖y - x‖) :
      ‖Df z - Df x‖ ≤ (H : ℝ) * ‖y - x‖ := by
    have h := hLip.dist_le_mul z x
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall, dist_eq_norm] using hz) H.coe_nonneg)
  have he := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hg z).hasFDerivWithinAt) hb
    (mem_closedBall_self (norm_nonneg _)) (show y ∈ closedBall x ‖y - x‖ by rw [mem_closedBall, dist_eq_norm])
  have heq : g y - g x = f y - f x - Df x (y - x) := by
    dsimp only [g]
    rw [map_sub]
    abel
  rw [heq] at he
  simpa only [pow_two, mul_assoc] using he

end EAS.SpatialTaylorRemainder

#print axioms EAS.SpatialTaylorRemainder.quadratic
