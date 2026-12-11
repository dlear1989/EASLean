import EAS.SmoothCutoffs
import EAS.CutoffConvergence
import EAS.OriginIntegral

namespace EAS

open MeasureTheory Filter
open scoped Topology NNReal

variable {d : ℕ} {e r : ℕ → ℝ}
    (ep : ∀ k, 0 < e k) (rp : ∀ k, 0 < r k)
    (ez : Tendsto e atTop (𝓝 0)) (ri : Tendsto r atTop atTop)

include ez ri in
theorem origin_truncation_limit {f : OriginSpace d → ℝ}
    (hf : Integrable f) (h0 : f 0 = 0) :
    Tendsto (fun k => ∫ y, cutoffPair (ep k) (rp k) y * f y)
      atTop (𝓝 (∫ y, f y)) := by
  refine integral_cutoff_limit hf (w := fun k y => cutoffPair (ep k) (rp k) y)
    (fun k => (cutoffPair_smooth (ep k) (rp k)).continuous.measurable) ?_ ?_
  · intro k y
    have h := cutoffPair_bounds (ep k) (rp k) y
    rw [abs_of_nonneg h.1]
    exact h.2
  · filter_upwards with y
    intro hy
    exact cutoffPair_eventually_one ep rp ez ri (show y ≠ 0 from
      fun h => hy ((congrArg f h).trans h0))

include ez ri in
theorem origin_coordinate_truncation {σ M U : ℝ} {K : ℝ≥0}
    {ρ : OriginSpace d → ℝ} {u : OriginSpace d → OriginSpace d}
    (j : Fin (d + 1)) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hu : LipschitzWith K u) (hu0 : u 0 = 0) (hU : ∀ y, ‖u y‖ ≤ U) :
    Tendsto (fun k => ∫ y : OriginSpace d, cutoffPair (ep k) (rp k) y *
      (y j * (u y) j * ρ y / (‖y‖ ^ (σ + 2)))) atTop
      (𝓝 (∫ y : OriginSpace d, y j * (u y) j * ρ y / (‖y‖ ^ (σ + 2)))) := by
  exact origin_truncation_limit ep rp ez ri
    (origin_coordinate_integrable j hσ hdim hρ hM hu hu0 hU) (by simp)

end EAS
