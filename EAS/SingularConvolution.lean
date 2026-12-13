import EAS.OriginConvolution

namespace EAS.SingularConvolution

open MeasureTheory Set Metric

/-- The locally integrable kernel mass at unit scale. -/
noncomputable def unitKernelMass (d : ℕ) (σ : ℝ) : ℝ :=
  ∫ y in ball (0 : OriginSpace d) 1, ‖y‖ ^ (-σ)

/-- The convolution with the singular kernel at an arbitrary point. -/
noncomputable def convolution {d : ℕ} (σ : ℝ) (ρ : OriginSpace d → ℝ)
    (x : OriginSpace d) : ℝ :=
  ∫ y, ‖x - y‖ ^ (-σ) * ρ y

/-- Absolute convergence is uniform in the observation point in the full
locally integrable range; signed densities are allowed. -/
theorem integrable_kernel_density {d : ℕ} {σ M : ℝ}
    {ρ : OriginSpace d → ℝ} (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) (x : OriginSpace d) :
    Integrable (fun y => ‖x - y‖ ^ (-σ) * ρ y) := by
  have hi := EAS.origin_convolution_integrable hσ hdim (hρ.comp_sub_left x)
    (fun z => hM (x - z))
  simpa only [sub_sub_self] using hi.comp_sub_left x

/-- The near-field/far-field convolution estimate at zero. -/
theorem origin_abs_bound {d : ℕ} {σ M : ℝ}
    {ρ : OriginSpace d → ℝ} (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) :
    (∫ y : OriginSpace d, ‖y‖ ^ (-σ) * |ρ y|) ≤
      M * unitKernelMass d σ + ∫ y, |ρ y| := by
  let B : Set (OriginSpace d) := ball 0 1
  let k : OriginSpace d → ℝ := B.indicator (fun y => ‖y‖ ^ (-σ))
  have hk : Integrable k :=
    (integrable_indicator_iff measurableSet_ball).mpr (EAS.origin_kernel_integrableOn hdim)
  have hi : Integrable (fun y : OriginSpace d => ‖y‖ ^ (-σ) * |ρ y|) :=
    EAS.origin_convolution_integrable hσ hdim hρ.abs (fun y => by simpa using hM y)
  have hmajor := (hk.const_mul M).add hρ.abs
  calc
    _ ≤ ∫ y : OriginSpace d, M * k y + |ρ y| := by
      apply integral_mono hi hmajor
      intro y
      change ‖y‖ ^ (-σ) * |ρ y| ≤ M * k y + |ρ y|
      have hp := Real.rpow_nonneg (norm_nonneg y) (-σ)
      by_cases hy : y ∈ B
      · rw [show k y = ‖y‖ ^ (-σ) from Set.indicator_of_mem hy _]
        calc
          _ ≤ M * ‖y‖ ^ (-σ) := by
            simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hM y) hp
          _ ≤ _ := le_add_of_nonneg_right (abs_nonneg _)
      · rw [show k y = 0 from Set.indicator_of_notMem hy _]
        simp only [mul_zero, zero_add]
        have hr : 1 ≤ ‖y‖ := by simpa [B, mem_ball, dist_zero_right] using hy
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos hr (neg_nonpos.mpr hσ))
    _ = _ := by
      rw [integral_add (hk.const_mul M) hρ.abs, integral_const_mul]
      simp only [k, B, integral_indicator measurableSet_ball, unitKernelMass]

/-- The constant in the near-field/far-field bound does not depend on x. -/
theorem uniform_abs_bound {d : ℕ} {σ M : ℝ}
    {ρ : OriginSpace d → ℝ} (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) (x : OriginSpace d) :
    (∫ y : OriginSpace d, ‖x - y‖ ^ (-σ) * |ρ y|) ≤
      M * unitKernelMass d σ + ∫ y, |ρ y| := by
  have h := origin_abs_bound hσ hdim (hρ.comp_sub_left x) (fun z => hM (x - z))
  have hchange := integral_sub_left_eq_self
    (fun z : OriginSpace d => ‖z‖ ^ (-σ) * |ρ (x - z)|) volume x
  simp only [sub_sub_self] at hchange
  rw [hchange]
  rw [show (∫ y : OriginSpace d, |ρ (x - y)|) = ∫ y, |ρ y| from
    integral_sub_left_eq_self (fun y : OriginSpace d => |ρ y|) volume x] at h
  exact h

/-- Signed convolution is bounded by the same uniform constant. -/
theorem norm_convolution_le {d : ℕ} {σ M : ℝ}
    {ρ : OriginSpace d → ℝ} (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) (x : OriginSpace d) :
    |convolution σ ρ x| ≤ M * unitKernelMass d σ + ∫ y, |ρ y| := by
  calc
    _ ≤ ∫ y, ‖‖x - y‖ ^ (-σ) * ρ y‖ := norm_integral_le_integral_norm _
    _ = ∫ y, ‖x - y‖ ^ (-σ) * |ρ y| := by
      congr 1
      funext y
      simp only [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (x - y)) (-σ))]
    _ ≤ _ := uniform_abs_bound hσ hdim hρ hM x

end EAS.SingularConvolution

#print axioms EAS.SingularConvolution.integrable_kernel_density
#print axioms EAS.SingularConvolution.uniform_abs_bound
#print axioms EAS.SingularConvolution.norm_convolution_le
