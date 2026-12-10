import Mathlib

namespace EAS

/-- Two powers of the radius in the numerator of the origin integral. -/
theorem origin_numerator_bound
    {xj uj density r L M : ℝ}
    (hx : |xj| ≤ r)
    (hu : |uj| ≤ L * r)
    (hρ : |density| ≤ M) :
    |xj * uj * density| ≤ L * M * r ^ 2 := by
  calc
    |xj * uj * density| = |xj| * |uj| * |density| := by
      simp only [abs_mul]
    _ ≤ r * (L * r) * M := by
      have hr : 0 ≤ r := (abs_nonneg xj).trans hx
      have hLr : 0 ≤ L * r := (abs_nonneg uj).trans hu
      exact mul_le_mul
        (mul_le_mul hx hu (abs_nonneg uj) hr)
        hρ (abs_nonneg density) (mul_nonneg hr hLr)
    _ = L * M * r ^ 2 := by ring

end EAS
