import Mathlib

namespace EAS.OutwardProduct

/-- Oddness transfers the velocity sign from the positive to the negative side. -/
theorem velocity_nonpos_on_negative_side
    {X : Type*} (R : X → X) (q v : X → ℝ)
    (hq : ∀ x, q (R x) = -q x)
    (hv : ∀ x, v (R x) = -v x)
    (hpos : ∀ x, 0 < q x → 0 ≤ v x)
    {x : X} (hx : q x < 0) : v x ≤ 0 := by
  have hr : 0 < q (R x) := by rw [hq]; linarith
  have h := hpos (R x) hr
  rw [hv] at h
  linarith

/-- The coordinate times its velocity component is nonnegative everywhere. -/
theorem coordinate_mul_velocity_nonneg
    {X : Type*} (R : X → X) (q v : X → ℝ)
    (hq : ∀ x, q (R x) = -q x)
    (hv : ∀ x, v (R x) = -v x)
    (hpos : ∀ x, 0 < q x → 0 ≤ v x) :
    ∀ x, 0 ≤ q x * v x := by
  intro x
  rcases lt_trichotomy (q x) 0 with hn | hz | hp
  · exact mul_nonneg_of_nonpos_of_nonpos hn.le
      (velocity_nonpos_on_negative_side R q v hq hv hpos hn)
  · simp [hz]
  · exact mul_nonneg hp.le (hpos x hp)

/-- Multiplication by a nonnegative density retains the outward sign. -/
theorem outward_numerator_nonneg
    {X : Type*} (R : X → X) (q v ρ : X → ℝ)
    (hq : ∀ x, q (R x) = -q x)
    (hv : ∀ x, v (R x) = -v x)
    (hpos : ∀ x, 0 < q x → 0 ≤ v x)
    (hρ : ∀ x, 0 ≤ ρ x) :
    ∀ x, 0 ≤ (q x * v x) * ρ x := by
  intro x
  exact mul_nonneg (coordinate_mul_velocity_nonneg R q v hq hv hpos x) (hρ x)

end EAS.OutwardProduct

#print axioms EAS.OutwardProduct.velocity_nonpos_on_negative_side
#print axioms EAS.OutwardProduct.coordinate_mul_velocity_nonneg
#print axioms EAS.OutwardProduct.outward_numerator_nonneg
