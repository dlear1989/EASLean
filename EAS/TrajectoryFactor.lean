import Mathlib

namespace EAS.TrajectoryFactor

open Set

/-- Along one trajectory, z' + b z ≥ f makes exp(B) z - J
nondecreasing, where B' = b and J' = exp(B) f. -/
theorem weighted_comparison
    {T : ℝ} {z dz B b J f : ℝ → ℝ}
    (hz : ContinuousOn z (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T))
    (hJ : ContinuousOn J (Icc 0 T))
    (hdz : ∀ s ∈ Ioo 0 T, HasDerivAt z (dz s) s)
    (hdB : ∀ s ∈ Ioo 0 T, HasDerivAt B (b s) s)
    (hdJ : ∀ s ∈ Ioo 0 T, HasDerivAt J (Real.exp (B s) * f s) s)
    (hsource : ∀ s ∈ Ioo 0 T, f s ≤ dz s + b s * z s) :
    MonotoneOn (fun s => Real.exp (B s) * z s - J s) (Icc 0 T) := by
  let Q : ℝ → ℝ := fun s => Real.exp (B s) * z s - J s
  have hc : ContinuousOn Q (Icc 0 T) :=
    ((Real.continuous_exp.comp_continuousOn hB).mul hz).sub hJ
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt Q
        ((Real.exp (B s) * b s) * z s +
          Real.exp (B s) * dz s - Real.exp (B s) * f s) s :=
    (((hdB s hs).exp.mul (hdz s hs)).sub (hdJ s hs))
  change MonotoneOn Q (Icc 0 T)
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc
  · intro s hs
    rw [interior_Icc] at hs
    exact (hd s hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    rw [(hd s hs).deriv]
    have h := mul_nonneg (Real.exp_pos (B s)).le
      (sub_nonneg.mpr (hsource s hs))
    linarith only [show 0 ≤
      (Real.exp (B s) * b s) * z s +
        Real.exp (B s) * dz s - Real.exp (B s) * f s by
          convert h using 1 <;> ring]

/-- Recover the explicit lower bound with primitives normalized at zero. -/
theorem trajectory_lower
    {T t : ℝ} {z B J : ℝ → ℝ}
    (ht : t ∈ Icc 0 T) (hB0 : B 0 = 0) (hJ0 : J 0 = 0)
    (hmono : MonotoneOn (fun s => Real.exp (B s) * z s - J s)
      (Icc 0 T)) :
    (z 0 + J t) / Real.exp (B t) ≤ z t := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h := hmono h0 ht ht.1
  change Real.exp (B 0) * z 0 - J 0 ≤ Real.exp (B t) * z t - J t at h
  rw [hB0, Real.exp_zero, one_mul, hJ0, sub_zero] at h
  apply (div_le_iff₀ (Real.exp_pos _)).2
  rw [mul_comm (z t)]
  linarith

end EAS.TrajectoryFactor

#print axioms EAS.TrajectoryFactor.weighted_comparison
#print axioms EAS.TrajectoryFactor.trajectory_lower
