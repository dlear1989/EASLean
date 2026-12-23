import EASD.FarDecay

open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}

theorem far_derivative_L2 [NeZero n] (a : List (Fin n))
    (h : (n : ℝ) < 2 * (σ + a.length)) :
    MemLp (iteratedPartialDeriv a (smoothFar σ)) 2 volume := by
  let f := iteratedPartialDeriv a (smoothFar σ)
  have hc : Continuous f := (contDiff_top_iteratedPartialDeriv (far_smooth σ) a).continuous
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  let p := -σ - (a.length : ℝ)
  obtain ⟨C,hC,hb⟩ := far_decay σ a
  have hp : p+p < -(n : ℝ) := by unfold p; linarith
  have ht := (radial_tail_integrable hp).const_mul (C^2)
  have hi : Integrable ((closedBall (0 : Point n) 2).indicator (fun z => ‖f z‖ ^ 2)) := (integrable_indicator_iff measurableSet_closedBall).mpr
    ((hc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point n) 2))
  apply (hi.add ht).mono' (hc.norm.pow 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  change ‖‖f x‖ ^ 2‖ ≤ (closedBall (0 : Point n) 2).indicator (fun z => ‖f z‖ ^ 2) x +
    C ^ 2 * (Ioi (2:ℝ)).indicator (fun r => r ^ (p+p)) ‖x‖
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : 2 < ‖x‖
  · have hn : x ∉ closedBall (0 : Point n) 2 := by simpa [mem_closedBall] using hx
    rw [indicator_of_notMem hn, zero_add, indicator_of_mem (show ‖x‖ ∈ Ioi 2 from hx),
      Real.rpow_add (by linarith : 0 < ‖x‖), ← sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2
  · have hm : x ∈ closedBall (0 : Point n) 2 := by simpa [mem_closedBall] using le_of_not_gt hx
    rw [indicator_of_mem hm, indicator_of_notMem (show ‖x‖ ∉ Ioi 2 from hx), mul_zero, add_zero]

theorem far_top_L2 [NeZero n] {k : ℕ} (hs : 0 < σ) (hk : (n : ℝ) < 2 * k)
    (a : Fin (k+1) → Fin n) : MemLp (iteratedPartialDeriv (List.ofFn a) (smoothFar σ)) 2 volume := by
  apply far_derivative_L2
  rw [List.length_ofFn]
  push_cast
  linarith

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.far_derivative_L2
#print axioms EAS.HomogeneousInterpolation.far_top_L2
