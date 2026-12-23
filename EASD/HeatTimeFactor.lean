-- Port of the verified main-project auxiliary to the isolated Lean 4.36 experiment.
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

namespace EAS.HeatTimeFactor

open MeasureTheory Set

/-- The integrable heat-gradient time singularity in the manuscript's
viscous fixed-point construction has exactly the factor 2 sqrt(t/eps). -/
theorem integral {t eps : ℝ} (ht : 0 ≤ t) (heps : 0 < eps) :
    (∫ s in (0 : ℝ)..t, (eps * (t-s)) ^ (-(1/2 : ℝ))) = 2 * Real.sqrt (t/eps) := by
  rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => (eps*r)^(-(1/2 : ℝ))) t]
  simp only [sub_self, sub_zero]
  have heq : (∫ r in (0 : ℝ)..t, (eps*r)^(-(1/2 : ℝ))) =
      ∫ r in (0 : ℝ)..t, eps^(-(1/2 : ℝ)) * r^(-(1/2 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht] at hr
    exact Real.mul_rpow heps.le hr.1
  rw [heq, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1/2 : ℝ)))]
  norm_num only [show (-(1/2 : ℝ))+1 = (1/2 : ℝ) by norm_num,
    Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0), sub_zero]
  rw [Real.rpow_neg heps.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div ht eps]
  ring

/-- For each fixed positive viscosity, the nonlinear time factor becomes
arbitrarily small at the initial time. This does not assume a heat
semigroup estimate or a PDE fixed-point map. -/
theorem tendsto_zero {eps C : ℝ} (_heps : 0 < eps) :
    Filter.Tendsto (fun T : ℝ => C * (T + Real.sqrt (T/eps))) (nhds 0) (nhds 0) := by
  have h : Continuous (fun T : ℝ => C * (T + Real.sqrt (T/eps))) := by fun_prop
  simpa using h.continuousAt.tendsto (x := (0 : ℝ))

/-- The small-time choice needed for the viscous contraction argument
exists for each fixed positive viscosity and finite estimate constant. -/
theorem exists_contraction_time {eps C : ℝ} (heps : 0 < eps) :
    ∃ T : ℝ, 0 < T ∧ C * (T + Real.sqrt (T/eps)) < (1/2 : ℝ) := by
  have h := (tendsto_zero (C := C) heps).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  obtain ⟨r, hr, hsmall⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r/2, half_pos hr, hsmall ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
  linarith

end EAS.HeatTimeFactor

#print axioms EAS.HeatTimeFactor.integral
#print axioms EAS.HeatTimeFactor.tendsto_zero

#print axioms EAS.HeatTimeFactor.exists_contraction_time
