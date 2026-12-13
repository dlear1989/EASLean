import EAS.OriginTruncation
import EAS.OriginExteriorMass

namespace EAS

open MeasureTheory Set Metric Filter
open scoped Topology

/-- The density convolution at the stationary origin. -/
noncomputable def originConvolution {d : ℕ} (σ : ℝ) (ρ : OriginSpace d → ℝ) : ℝ :=
  ∫ y, ‖y‖ ^ (-σ) * ρ y

/-- Absolute integrability of the convolution at the origin for the
full locally integrable range. The density need not be nonnegative. -/
theorem origin_convolution_integrable {d : ℕ} {σ M : ℝ}
    {ρ : OriginSpace d → ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) :
    Integrable (fun y => ‖y‖ ^ (-σ) * ρ y) := by
  let f : OriginSpace d → ℝ := fun y => ‖y‖ ^ (-σ) * ρ y
  let B : Set (OriginSpace d) := ball 0 1
  have hk : Measurable (fun y : OriginSpace d => ‖y‖ ^ (-σ)) := by fun_prop
  have hm : AEStronglyMeasurable f volume :=
    hk.aestronglyMeasurable.mul hρ.aestronglyMeasurable
  have hn : IntegrableOn f B := by
    apply ((origin_kernel_integrableOn (d := d) hdim).const_mul M).mono' hm.restrict
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    exact (mul_le_mul_of_nonneg_left (hM y)
      (Real.rpow_nonneg (norm_nonneg y) _)).trans_eq (mul_comm _ _)
  have hf : IntegrableOn f Bᶜ := by
    apply hρ.abs.integrableOn.mono' hm.restrict
    filter_upwards [ae_restrict_mem (measurableSet_ball.compl)] with y hy
    have hr : 1 ≤ ‖y‖ := by simpa [B, mem_ball, dist_zero_right] using hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    exact mul_le_of_le_one_left (abs_nonneg _) <|
      Real.rpow_le_one_of_one_le_of_nonpos hr (neg_nonpos.mpr hσ)
  exact integrableOn_univ.mp (by simpa only [B, union_compl_self] using hn.union hf)

/-- Nonnegative density gives a nonnegative damping coefficient. -/
theorem originConvolution_nonneg {d : ℕ} {σ : ℝ} {ρ : OriginSpace d → ℝ}
    (hρ : ∀ᵐ y ∂volume, 0 ≤ ρ y) : 0 ≤ originConvolution σ ρ := by
  apply integral_nonneg_of_ae
  filter_upwards [hρ] with y hy
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg y) _) hy

/-- Convergence of the actual truncated endpoint convolution. -/
theorem origin_convolution_truncation {d : ℕ} {σ M : ℝ}
    {ρ : OriginSpace d → ℝ} {e r : ℕ → ℝ}
    (ep : ∀ k, 0 < e k) (rp : ∀ k, 0 < r k)
    (ez : Tendsto e atTop (𝓝 0)) (ri : Tendsto r atTop atTop)
    (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) :
    Tendsto (fun k => ∫ y : OriginSpace d,
      cutoffPair (ep k) (rp k) y * (‖y‖ ^ (-σ) * ρ y)) atTop
      (𝓝 (originConvolution σ ρ)) := by
  apply origin_truncation_limit ep rp ez ri
    (origin_convolution_integrable hσ.le hdim hρ hM)
  simp [Real.zero_rpow (neg_ne_zero.mpr hσ.ne')]

end EAS

#print axioms EAS.origin_convolution_integrable
#print axioms EAS.originConvolution_nonneg
#print axioms EAS.origin_convolution_truncation
