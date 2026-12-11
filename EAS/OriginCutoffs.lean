import EAS.OriginIntegral

namespace EAS

open MeasureTheory Metric Filter
open scoped Topology

/-- Volume scaling expressed through the integral of a constant on a ball. -/
private theorem cutoff_ball_scale {d : ℕ} (a : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ _y in ball (0 : OriginSpace d) (2 * r), a) =
      r ^ (d + 1) * (∫ _y in ball (0 : OriginSpace d) 2, a) := by
  let f := (ball (0 : OriginSpace d) (2 * r)).indicator
    (fun _ : OriginSpace d => a)
  have heq : (fun y : OriginSpace d => f (r • y)) =
      (ball (0 : OriginSpace d) 2).indicator (fun _ => a) := by
    funext y
    have hm : r • y ∈ ball (0 : OriginSpace d) (2 * r) ↔
        y ∈ ball (0 : OriginSpace d) 2 := by
      simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mul_comm 2 r, mul_lt_mul_iff_right₀ hr]
    by_cases hy : y ∈ ball (0 : OriginSpace d) 2
    · rw [Set.indicator_of_mem hy]
      exact Set.indicator_of_mem (hm.mpr hy) _
    · rw [Set.indicator_of_notMem hy]
      exact Set.indicator_of_notMem (mt hm.mp hy) _
  have h := Measure.integral_comp_smul volume f r
  rw [heq] at h
  simp only [f, integral_indicator measurableSet_ball, OriginSpace,
    finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos hr, smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- At fixed time, C absorbs the cutoff profile, the density bound and
the Lipschitz constant of the velocity. The factor ‖y‖ comes from u 0 = 0. -/
theorem origin_inner_cutoff_bound {d : ℕ} {σ C ε : ℝ}
    (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hε : 0 < ε)
    {F : OriginSpace d → ℝ} (hm : AEStronglyMeasurable F volume)
    (hs : ∀ y, F y ≠ 0 → ε ≤ ‖y‖ ∧ ‖y‖ < 2 * ε)
    (hb : ∀ y, F y ≠ 0 → |F y| ≤ (C / ε) * ‖y‖ * ‖y‖ ^ (-σ)) :
    Integrable F ∧ |∫ y, F y| ≤
      (2 * C * (∫ _y in ball (0 : OriginSpace d) 2, (1 : ℝ))) *
        ε ^ (((d + 1 : ℕ) : ℝ) - σ) := by
  let B := ball (0 : OriginSpace d) (2 * ε)
  let a := 2 * C * ε ^ (-σ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hB : MeasurableSet B := measurableSet_ball
  have hmajor : Integrable (B.indicator (fun _ => a)) volume := by
    apply (integrable_indicator_iff hB).2
    have hfinite : volume (ball (0 : OriginSpace d) (2 * ε)) < ⊤ := measure_ball_lt_top
    exact integrableOn_const hfinite.ne
  have hbound (y : OriginSpace d) : ‖F y‖ ≤ B.indicator (fun _ => a) y := by
    rw [Real.norm_eq_abs]
    by_cases hz : F y = 0
    · rw [hz, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => ha) y
    obtain ⟨hl, hu⟩ := hs y hz
    have hy : y ∈ B := by simpa [B, mem_ball] using hu
    rw [Set.indicator_of_mem hy]
    have hlin : C / ε * ‖y‖ ≤ 2 * C := by
      calc
        _ ≤ C / ε * (2 * ε) := mul_le_mul_of_nonneg_left hu.le (by positivity)
        _ = 2 * C := by
          rw [mul_comm 2 ε, ← mul_assoc, div_mul_cancel₀ _ hε.ne', mul_comm]
    exact (hb y hz).trans (mul_le_mul hlin
      (Real.rpow_le_rpow_of_nonpos hε hl (neg_nonpos.mpr hσ))
      (Real.rpow_nonneg (norm_nonneg y) _) (by positivity))
  have hi := hmajor.mono' hm (Eventually.of_forall hbound)
  refine ⟨hi, ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, ‖F y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, B.indicator (fun _ => a) y := integral_mono hi.norm hmajor hbound
    _ = ∫ _y in B, a := integral_indicator hB
    _ = _ := by
      unfold B a
      rw [cutoff_ball_scale _ hε, Real.rpow_sub hε, Real.rpow_natCast,
        Real.rpow_neg hε.le]
      simp only [setIntegral_const, smul_eq_mul, div_eq_mul_inv]
      ring

/-- The outer error is controlled by the total L¹ mass at this time. -/
theorem origin_outer_cutoff_bound {d : ℕ} {σ C R : ℝ}
    (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hR : 0 < R)
    {ρ F : OriginSpace d → ℝ} (hρ : Integrable ρ)
    (hm : AEStronglyMeasurable F volume)
    (hs : ∀ y, F y ≠ 0 → R ≤ ‖y‖)
    (hb : ∀ y, F y ≠ 0 → |F y| ≤ C / R * ‖y‖ ^ (-σ) * |ρ y|) :
    Integrable F ∧ |∫ y, F y| ≤ (C * (∫ y, |ρ y|)) * R ^ (-(σ + 1)) := by
  let a := C / R * R ^ (-σ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hmajor := hρ.abs.const_mul a
  have hbound (y : OriginSpace d) : ‖F y‖ ≤ a * |ρ y| := by
    rw [Real.norm_eq_abs]
    by_cases hz : F y = 0
    · rw [hz, abs_zero]
      exact mul_nonneg ha (abs_nonneg _)
    exact (hb y hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR (hs y hz) (neg_nonpos.mpr hσ))
        (div_nonneg hC hR.le)) (abs_nonneg _))
  have hi := hmajor.mono' hm (Eventually.of_forall hbound)
  refine ⟨hi, ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, ‖F y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, a * |ρ y| := integral_mono hi.norm hmajor hbound
    _ = _ := by
      unfold a
      rw [integral_const_mul, show -(σ + 1) = -σ + -1 by ring,
        Real.rpow_add hR, Real.rpow_neg_one, div_eq_mul_inv]
      ring

/-- Apply to the signed inner integral with a uniform constant. -/
theorem origin_inner_cutoff_limit {n σ A : ℝ} {e : ℝ → ℝ}
    (hdim : σ < n) (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), |e r| ≤ A * r ^ (n - σ)) :
    Tendsto e (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp : Continuous (fun r : ℝ => A * r ^ (n - σ)) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (sub_pos.mpr hdim).le))
  have ht : Tendsto (fun r : ℝ => A * r ^ (n - σ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (sub_pos.mpr hdim).ne'] using
      (hp.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hb) ht

/-- Apply to the signed outer integral with a uniform mass bound. -/
theorem origin_outer_cutoff_limit {σ A : ℝ} {e : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hb : ∀ᶠ r in atTop, |e r| ≤ A * r ^ (-(σ + 1))) :
    Tendsto e atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => A * r ^ (-(σ + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show 0 < σ + 1 by linarith)).const_mul A
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hb) ht

end EAS
