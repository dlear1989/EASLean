import EAS.TrajectoryFactor
import EAS.Continuation

namespace EAS.TrajectoryDuhamel

open Set MeasureTheory

/-- Duhamel lower bound from continuous coefficients and a differential inequality.
No primitive or trajectory integral estimate is assumed. -/
theorem trajectory_duhamel_lower
    {T t : ℝ} {z dz b f : ℝ → ℝ}
    (ht : t ∈ Icc 0 T)
    (hz : ContinuousOn z (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T))
    (hf : ContinuousOn f (Icc 0 T))
    (hdz : ∀ s ∈ Ioo 0 T, HasDerivAt z (dz s) s)
    (hsource : ∀ s ∈ Ioo 0 T, f s ≤ dz s + b s * z s) :
    (z 0 + ∫ s in (0 : ℝ)..t,
      Real.exp (∫ r in (0 : ℝ)..s, b r) * f s) /
      Real.exp (∫ r in (0 : ℝ)..t, b r) ≤ z t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  obtain ⟨B, hBc, hBeq, hBd⟩ := EAS.continuation_primitive hT hb
  have hFc : ContinuousOn (fun s => Real.exp (B s) * f s) (Icc 0 T) :=
    (Real.continuous_exp.comp hBc).continuousOn.mul hf
  obtain ⟨J, hJc, hJeq, hJd⟩ := EAS.continuation_primitive hT hFc
  have hB0 : B 0 = 0 := by simp [hBeq 0 h0]
  have hJ0 : J 0 = 0 := by simp [hJeq 0 h0]
  have hmono := EAS.TrajectoryFactor.weighted_comparison
    hz hBc.continuousOn hJc.continuousOn hdz hBd hJd hsource
  have h := EAS.TrajectoryFactor.trajectory_lower ht hB0 hJ0 hmono
  have hJt : J t = ∫ s in (0 : ℝ)..t,
      Real.exp (∫ r in (0 : ℝ)..s, b r) * f s := by
    rw [hJeq t ht]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact congrArg (fun q : ℝ => Real.exp q * f s)
      (hBeq s ⟨hs.1, hs.2.trans ht.2⟩)
  rw [hJt, hBeq t ht] at h
  exact h

end EAS.TrajectoryDuhamel

#print axioms EAS.TrajectoryDuhamel.trajectory_duhamel_lower
