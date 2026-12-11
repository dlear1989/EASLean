import Mathlib

namespace EAS

open Filter Metric
open scoped Topology ContDiff

/-- A smooth cutoff with inner radius r and outer radius 2r. -/
noncomputable def originBump (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) : ContDiffBump (0 : E) :=
  ⟨r, 2 * r, hr, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def cutoffPair {ε R : ℝ} (he : 0 < ε) (hR : 0 < R) (y : E) : ℝ :=
  (1 - originBump E he y) * originBump E hR y

variable {ε R : ℝ} (he : 0 < ε) (hR : 0 < R)

theorem originBump_inside {y : E} (hy : ‖y‖ ≤ ε) : originBump E he y = 1 := by
  apply (originBump E he).one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right]
  exact hy

theorem originBump_outside {y : E} (hy : 2 * ε ≤ ‖y‖) : originBump E he y = 0 := by
  apply (originBump E he).zero_of_le_dist
  rw [dist_zero_right]
  exact hy

theorem cutoffPair_smooth : ContDiff ℝ ∞ (cutoffPair he hR : E → ℝ) :=
  (contDiff_const.sub (originBump E he).contDiff).mul (originBump E hR).contDiff

theorem cutoffPair_bounds (y : E) : cutoffPair he hR y ∈ Set.Icc (0 : ℝ) 1 := by
  have ha : originBump E he y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(originBump E he).nonneg, (originBump E he).le_one⟩
  have hb : originBump E hR y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(originBump E hR).nonneg, (originBump E hR).le_one⟩
  exact ⟨mul_nonneg (sub_nonneg.mpr ha.2) hb.1,
    (mul_le_of_le_one_left hb.1 (sub_le_self 1 ha.1)).trans hb.2⟩

theorem cutoffPair_inner {y : E} (hy : ‖y‖ ≤ ε) : cutoffPair he hR y = 0 := by
  rw [cutoffPair, originBump_inside he hy, sub_self, zero_mul]

theorem cutoffPair_outer {y : E} (hy : 2 * R ≤ ‖y‖) : cutoffPair he hR y = 0 := by
  rw [cutoffPair, originBump_outside hR hy, mul_zero]

theorem cutoffPair_middle {y : E} (h1 : 2 * ε ≤ ‖y‖) (h2 : ‖y‖ ≤ R) :
    cutoffPair he hR y = 1 := by
  rw [cutoffPair, originBump_outside he h1, originBump_inside hR h2, sub_zero, one_mul]

theorem cutoffPair_eventually_one {e r : ℕ → ℝ}
    (ep : ∀ k, 0 < e k) (rp : ∀ k, 0 < r k)
    (ez : Tendsto e atTop (𝓝 0)) (ri : Tendsto r atTop atTop)
    {y : E} (hy : y ≠ 0) :
    ∀ᶠ k in atTop, cutoffPair (ep k) (rp k) y = 1 := by
  have hp : 0 < ‖y‖ / 2 := half_pos (norm_pos_iff.mpr hy)
  filter_upwards [ez.eventually (gt_mem_nhds hp), ri.eventually (eventually_ge_atTop ‖y‖)]
    with k hk hkr
  exact cutoffPair_middle (ep k) (rp k) (by linarith) hkr

end EAS
