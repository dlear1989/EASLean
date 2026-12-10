import Mathlib

namespace EAS

/-- Two powers of the radius in the numerator of the origin integral. -/
theorem origin_numerator_bound
    {xj uj density r L M : ℝ}
    (hx : |xj| ≤ r)
    (hu : |uj| ≤ L * r)
    (hρ : |density| ≤ M) :
    |xj * uj * density| ≤ L * M * r ^ 2 := by
  have hr : 0 ≤ r := (abs_nonneg xj).trans hx
  have hLr : 0 ≤ L * r := (abs_nonneg uj).trans hu
  calc
    |xj * uj * density| = |xj| * |uj| * |density| := by
      simp only [abs_mul]
    _ ≤ r * (L * r) * M := by
      exact mul_le_mul
        (mul_le_mul hx hu (abs_nonneg uj) hr)
        hρ (abs_nonneg density) (mul_nonneg hr hLr)
    _ = L * M * r ^ 2 := by ring

/-- Near the origin, the numerator cancels two powers of the radius. -/
theorem origin_integrand_near_bound
    {xj uj density r L M σ : ℝ}
    (hr : 0 < r)
    (hx : |xj| ≤ r)
    (hu : |uj| ≤ L * r)
    (hρ : |density| ≤ M) :
    |xj * uj * density / r ^ (σ + 2)| ≤
      (L * M) * r ^ (-σ) := by
  have hnum := origin_numerator_bound hx hu hρ
  have hden : 0 < r ^ (σ + 2) := Real.rpow_pos_of_pos hr _
  have hσ : 0 < r ^ σ := Real.rpow_pos_of_pos hr _
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  calc
    |xj * uj * density| ≤ L * M * r ^ 2 := hnum
    _ = (L * M * r ^ (-σ)) * r ^ (σ + 2) := by
      rw [Real.rpow_add hr, Real.rpow_two, Real.rpow_neg hr.le]
      field_simp [ne_of_gt hσ] <;> ring

/-- Outside the unit ball, bounded velocity leaves an L¹ density tail. -/
theorem origin_integrand_far_bound
    {xj uj density r U σ : ℝ}
    (hr : 1 ≤ r)
    (hσ : 0 ≤ σ)
    (hx : |xj| ≤ r)
    (hu : |uj| ≤ U) :
    |xj * uj * density / r ^ (σ + 2)| ≤ U * |density| := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hden : 0 < r ^ (σ + 2) := Real.rpow_pos_of_pos hrpos _
  have hrden : r ≤ r ^ (σ + 2) := by
    calc
      r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ (σ + 2) :=
        Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  calc
    |xj * uj * density| = (|xj| * |uj|) * |density| := by
      simp only [abs_mul]
    _ ≤ (r ^ (σ + 2) * U) * |density| := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hx.trans hrden) hu (abs_nonneg uj) hden.le)
        (abs_nonneg density)
    _ = (U * |density|) * r ^ (σ + 2) := by ring

end EAS
