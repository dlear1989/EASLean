import EAS.SingularConvolution

namespace EAS.SingularBallMass

open MeasureTheory Set Metric

/-- Local integrability at any positive radius, rather than only radius one. -/
theorem kernel_integrableOn_ball {d : ℕ} {σ r : ℝ}
    (hdim : σ < (d : ℝ) + 1) (hr : 0 < r) :
    IntegrableOn (fun y : OriginSpace d => ‖y‖ ^ (-σ)) (ball 0 r) := by
  apply (integrableOn_fun_norm_addHaar (E := OriginSpace d) volume
    (f := fun s : ℝ => s ^ (-σ)) (r := r)).2
  have hrad := (intervalIntegral.integrableOn_Ioo_rpow_iff
    (s := (d : ℝ) - σ) (t := r) hr).2 (show -1 < (d : ℝ) - σ by linarith)
  apply hrad.congr_fun _ measurableSet_Ioo
  intro s hs
  change s ^ ((d : ℝ) - σ) =
    s ^ (Module.finrank ℝ (OriginSpace d) - 1) • s ^ (-σ)
  simp only [OriginSpace, finrank_euclideanSpace_fin, Nat.add_sub_cancel,
    smul_eq_mul, sub_eq_add_neg, Real.rpow_add hs.1, Real.rpow_natCast]

/-- The singular mass scales as r^(n-σ); this is the exponent needed to
remove regularization errors throughout the range σ<n. -/
theorem kernel_ball_scale {d : ℕ} (σ : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y in ball (0 : OriginSpace d) (2 * r), ‖y‖ ^ (-σ)) =
      r ^ (((d + 1 : ℕ) : ℝ) - σ) *
        (∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ)) := by
  let f : OriginSpace d → ℝ :=
    (ball (0 : OriginSpace d) (2 * r)).indicator (fun y => ‖y‖ ^ (-σ))
  have heq : (fun y : OriginSpace d => f (r • y)) =
      fun y => r ^ (-σ) * (ball (0 : OriginSpace d) 2).indicator
        (fun z => ‖z‖ ^ (-σ)) y := by
    funext y
    have hm : r • y ∈ ball (0 : OriginSpace d) (2 * r) ↔
        y ∈ ball (0 : OriginSpace d) 2 := by
      simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mul_comm 2 r, mul_lt_mul_iff_right₀ hr]
    dsimp only [f]
    by_cases hy : y ∈ ball (0 : OriginSpace d) 2
    · rw [Set.indicator_of_mem (hm.mpr hy), Set.indicator_of_mem hy]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        Real.mul_rpow hr.le (norm_nonneg y)]
    · rw [Set.indicator_of_notMem (mt hm.mp hy), Set.indicator_of_notMem hy, mul_zero]
  have h := Measure.integral_comp_smul volume f r
  rw [heq, integral_const_mul] at h
  simp only [f, integral_indicator measurableSet_ball, OriginSpace,
    finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos hr, smul_eq_mul] at h
  calc
    _ = r ^ (d + 1) * ((r ^ (d + 1))⁻¹ *
        (∫ y in ball (0 : OriginSpace d) (2 * r), ‖y‖ ^ (-σ))) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
    _ = r ^ (d + 1) * (r ^ (-σ) *
        (∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ))) := by rw [← h]
    _ = _ := by
      rw [Real.rpow_sub hr, Real.rpow_natCast, Real.rpow_neg hr.le]
      simp only [div_eq_mul_inv]
      ring

end EAS.SingularBallMass

#print axioms EAS.SingularBallMass.kernel_integrableOn_ball
#print axioms EAS.SingularBallMass.kernel_ball_scale
