import Mathlib

namespace EAS.OriginExteriorMass

open Set MeasureTheory

/-- On the exterior of radius R, the singular kernel is bounded by R⁻σ. -/
theorem exterior_kernel_le {R r σ : ℝ}
    (hR : 0 < R) (hr : R ≤ r) (hσ : 0 ≤ σ) :
    r ^ (-σ) ≤ R ^ (-σ) := by
  have hrpos : 0 < r := hR.trans_le hr
  rw [Real.rpow_neg hrpos.le, Real.rpow_neg hR.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hR σ)
    (Real.rpow_le_rpow hR.le hr hσ)

/-- A nonnegative density controls the integral over any exterior region. -/
theorem exterior_mass_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (r ρ : X → ℝ) {R σ : ℝ} (hR : 0 < R) (hσ : 0 ≤ σ)
    (hρ : Integrable ρ μ) (hpos : ∀ᵐ y ∂μ, 0 ≤ ρ y)
    (hi : Integrable
      (({y | R ≤ r y} : Set X).indicator
        (fun y => (r y) ^ (-σ) * ρ y)) μ) :
    (∫ y, ({z | R ≤ r z} : Set X).indicator
        (fun z => (r z) ^ (-σ) * ρ z) y ∂μ) ≤
      R ^ (-σ) * ∫ y, ρ y ∂μ := by
  calc
    _ ≤ ∫ y, R ^ (-σ) * ρ y ∂μ := by
      apply integral_mono_ae hi (hρ.const_mul _)
      filter_upwards [hpos] with y hy
      by_cases hyr : R ≤ r y
      · rw [Set.indicator_of_mem (show y ∈ {z | R ≤ r z} from hyr)]
        exact mul_le_mul_of_nonneg_right (exterior_kernel_le hR hyr hσ) hy
      · rw [Set.indicator_of_notMem (show y ∉ {z | R ≤ r z} from hyr)]
        exact mul_nonneg (Real.rpow_pos_of_pos hR _).le hy
    _ = _ := by rw [integral_const_mul]

end EAS.OriginExteriorMass

#print axioms EAS.OriginExteriorMass.exterior_kernel_le
#print axioms EAS.OriginExteriorMass.exterior_mass_bound
