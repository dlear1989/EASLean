import EAS.Reflection

namespace EAS

open MeasureTheory

/-- Pair the two contributions after the change of variables by reflection.
The measure can be volume restricted to the positive half-space. -/
theorem paired_alignment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (k l v ρ : X → ℝ) (c : ℝ)
    (hg : Integrable (fun y => (k y - l y) * v y * ρ y) μ)
    (hb : Integrable (fun y => (k y + l y) * ρ y) μ) :
    (∫ y, (k y * (v y - c) + l y * (-v y - c)) * ρ y ∂μ) +
      (∫ y, (k y + l y) * ρ y ∂μ) * c =
    ∫ y, (k y - l y) * v y * ρ y ∂μ := by
  have heq : (fun y => (k y * (v y - c) + l y * (-v y - c)) * ρ y) =
      fun y => (k y - l y) * v y * ρ y - c * ((k y + l y) * ρ y) := by
    funext y
    ring
  rw [heq, integral_sub hg (hb.const_mul c), integral_const_mul]
  ring

/-- The nonnegative reflected weight controls the negative part of the source. -/
theorem halfspace_source_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w v : X → ℝ} {m C : ℝ} (hm : m ≤ 0)
    (hw : Integrable w μ) (hv : Integrable (fun y => w y * v y) μ)
    (hpos : ∀ᵐ y ∂μ, 0 ≤ w y) (hmin : ∀ᵐ y ∂μ, m ≤ v y)
    (hC : (∫ y, w y ∂μ) ≤ C) :
    C * m ≤ ∫ y, w y * v y ∂μ := by
  calc
    C * m ≤ (∫ y, w y ∂μ) * m := mul_le_mul_of_nonpos_right hC hm
    _ = ∫ y, m * w y ∂μ := by rw [integral_const_mul, mul_comm]
    _ ≤ _ := by
      apply integral_mono_ae (hw.const_mul m) hv
      filter_upwards [hpos, hmin] with y hy hmy
      rw [mul_comm m]
      exact mul_le_mul_of_nonneg_left hmy hy

/-- Integrate the reflected weight comparison. The exceptional diagonal
can be discarded using the almost-everywhere hypotheses. -/
theorem halfspace_weight_integral {n : ℕ} (j : Fin n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hx : 0 ≤ x j)
    (hae : ∀ᵐ y ∂μ, 0 ≤ y j ∧ x ≠ y ∧ 0 ≤ ρ y)
    (hi : Integrable (fun y =>
      (dist x y ^ (-σ) - dist x (reflectCoord j y) ^ (-σ)) * ρ y) μ)
    (hs : Integrable (fun y =>
      (dist x y ^ (-σ) + dist x (reflectCoord j y) ^ (-σ)) * ρ y) μ) :
    0 ≤ (∫ y, (dist x y ^ (-σ) - dist x (reflectCoord j y) ^ (-σ)) * ρ y ∂μ) ∧
    (∫ y, (dist x y ^ (-σ) - dist x (reflectCoord j y) ^ (-σ)) * ρ y ∂μ) ≤
      ∫ y, (dist x y ^ (-σ) + dist x (reflectCoord j y) ^ (-σ)) * ρ y ∂μ := by
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hae] with y hy
    exact (reflected_weight_bounds j hσ hx hy.1 hy.2.1 hy.2.2).1
  · apply integral_mono_ae hi hs
    filter_upwards [hae] with y hy
    exact (reflected_weight_bounds j hσ hx hy.1 hy.2.1 hy.2.2).2

end EAS
