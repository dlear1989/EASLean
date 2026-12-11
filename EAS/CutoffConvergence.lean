import Mathlib

namespace EAS

open MeasureTheory Filter
open scoped Topology

/-- Applies also on a product space with a time-restricted measure. -/
theorem integral_cutoff_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) {w : ℕ → X → ℝ}
    (hm : ∀ k, Measurable (w k)) (hb : ∀ k x, |w k x| ≤ 1)
    (hl : ∀ᵐ x ∂μ, f x ≠ 0 → ∀ᶠ k in atTop, w k x = 1) :
    Tendsto (fun k => ∫ x, w k x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (F := fun k x => w k x * f x) ?_ hf.abs ?_ ?_
  · intro k
    exact (hm k).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro k
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb k x)
  · filter_upwards [hl] with x hx
    by_cases hz : f x = 0
    · simp [hz]
    · apply tendsto_const_nhds.congr'
      filter_upwards [hx hz] with k hk
      rw [hk, one_mul]

end EAS
