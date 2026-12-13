import EAS.Continuation

namespace EAS.TrajectoryWeight

open Set MeasureTheory

/-- Continuity of the damping primitive on the classical interval. -/
theorem damping_primitive_continuousOn
    {T : ℝ} (hT : 0 ≤ T) {b : ℝ → ℝ}
    (hc : ContinuousOn b (Icc 0 T)) :
    ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, b r) (Icc 0 T) := by
  obtain ⟨B, hBc, hBeq, _⟩ := EAS.continuation_primitive hT hc
  exact hBc.continuousOn.congr (fun t ht => (hBeq t ht).symm)

/-- The time primitive of a nonnegative continuous damping rate is increasing. -/
theorem damping_primitive_mono
    {T : ℝ} {b : ℝ → ℝ}
    (hc : ContinuousOn b (Icc 0 T))
    (hb : ∀ r ∈ Icc 0 T, 0 ≤ b r) :
    MonotoneOn (fun t => ∫ r in (0 : ℝ)..t, b r) (Icc 0 T) := by
  intro s hs t ht hst
  have h0s : ContinuousOn b (uIcc 0 s) := by
    rw [uIcc_of_le hs.1]
    exact hc.mono (fun x hx => ⟨hx.1, hx.2.trans hs.2⟩)
  have hst' : ContinuousOn b (uIcc s t) := by
    rw [uIcc_of_le hst]
    exact hc.mono (fun x hx => ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩)
  have hsplit :
      (∫ r in (0 : ℝ)..s, b r ∂volume) + (∫ r in s..t, b r ∂volume) =
        ∫ r in (0 : ℝ)..t, b r ∂volume :=
    intervalIntegral.integral_add_adjacent_intervals
      h0s.intervalIntegrable hst'.intervalIntegrable
  have hnon : 0 ≤ ∫ r in s..t, b r := by
    apply intervalIntegral.integral_nonneg hst
    intro x hx
    exact hb x ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
  linarith

/-- The time weight in Duhamel's formula lies in (0,1]. -/
theorem weight_bounds {B : ℝ → ℝ} {s t : ℝ} (h : B s ≤ B t) :
    0 < Real.exp (B s - B t) ∧ Real.exp (B s - B t) ≤ 1 := by
  exact ⟨Real.exp_pos _, by
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (sub_nonpos.mpr h))⟩

/-- Put the observation-time denominator inside the signed time integral. -/
theorem normalized_integral
    (B f : ℝ → ℝ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (B s) * f s) / Real.exp (B t) =
      ∫ s in (0 : ℝ)..t, Real.exp (B s - B t) * f s := by
  have hfun :
      (fun s => Real.exp (B s - B t) * f s) =
      (fun s => (Real.exp (B t))⁻¹ * (Real.exp (B s) * f s)) := by
    funext s
    rw [Real.exp_sub]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

/-- Normalize the initial-data term and the source in one identity. -/
theorem normalized_duhamel
    (B f : ℝ → ℝ) (z₀ t : ℝ) :
    (z₀ + ∫ s in (0 : ℝ)..t, Real.exp (B s) * f s) / Real.exp (B t) =
      z₀ / Real.exp (B t) +
        ∫ s in (0 : ℝ)..t, Real.exp (B s - B t) * f s := by
  rw [add_div, normalized_integral]

end EAS.TrajectoryWeight

#print axioms EAS.TrajectoryWeight.damping_primitive_continuousOn
#print axioms EAS.TrajectoryWeight.damping_primitive_mono
#print axioms EAS.TrajectoryWeight.weight_bounds
#print axioms EAS.TrajectoryWeight.normalized_integral
#print axioms EAS.TrajectoryWeight.normalized_duhamel
