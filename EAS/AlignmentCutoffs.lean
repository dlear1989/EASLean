import EAS.SmoothCutoffs
import EAS.OriginIntegral

namespace EAS.AlignmentCutoffs

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

/-- A fixed profile, so all derivative bounds can be scaled uniformly. -/
noncomputable def profile (d : ℕ) : ContDiffBump (0 : OriginSpace d) :=
  EAS.originBump (OriginSpace d) zero_lt_one

noncomputable def cutoff {d : ℕ} (ε : ℝ) (z : OriginSpace d) : ℝ :=
  1 - profile d (ε⁻¹ • z)

noncomputable def cutoffDeriv {d : ℕ} (ε : ℝ) (z : OriginSpace d) :
    OriginSpace d →L[ℝ] ℝ :=
  -((fderiv ℝ (profile d) (ε⁻¹ • z)).comp
    (ε⁻¹ • ContinuousLinearMap.id ℝ (OriginSpace d)))

/-- Smoothness is obtained from a single fixed bump by linear scaling. -/
theorem cutoff_smooth {d : ℕ} (ε : ℝ) : ContDiff ℝ ∞ (cutoff (d := d) ε) := by
  have hs : ContDiff ℝ ∞ (fun z : OriginSpace d => ε⁻¹ • z) :=
    contDiff_id.const_smul ε⁻¹
  exact contDiff_const.sub ((profile d).contDiff.comp hs)

theorem cutoff_hasFDerivAt {d : ℕ} (ε : ℝ) (z : OriginSpace d) :
    HasFDerivAt (cutoff ε) (cutoffDeriv ε z) z := by
  have hscale : HasFDerivAt (fun y : OriginSpace d => ε⁻¹ • y)
      (ε⁻¹ • ContinuousLinearMap.id ℝ (OriginSpace d)) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have hc : ContDiff ℝ 1 (profile d) := (profile d).contDiff
  have hb := (hc.differentiable one_ne_zero (ε⁻¹ • z)).hasFDerivAt
  have h := (hasFDerivAt_const (1 : ℝ) z).sub (hb.comp z hscale)
  convert h using 1 <;> ext y <;> simp [cutoff, cutoffDeriv]

theorem cutoff_bounds {d : ℕ} (ε : ℝ) (z : OriginSpace d) :
    cutoff ε z ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (profile d).le_one, sub_le_self _ (profile d).nonneg⟩

private theorem scaled_norm {d : ℕ} {ε : ℝ} (hε : 0 < ε) (z : OriginSpace d) :
    ‖ε⁻¹ • z‖ = ‖z‖ / ε := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, div_eq_mul_inv, mul_comm]

theorem cutoff_inner {d : ℕ} {ε : ℝ} (hε : 0 < ε) {z : OriginSpace d}
    (hz : ‖z‖ ≤ ε) : cutoff ε z = 0 := by
  have hscaled : ‖ε⁻¹ • z‖ ≤ 1 := by
    rw [scaled_norm hε, div_le_one hε]
    exact hz
  have h := EAS.originBump_inside (E := OriginSpace d) zero_lt_one hscaled
  simp only [cutoff, profile, h, sub_self]

theorem cutoff_outer {d : ℕ} {ε : ℝ} (hε : 0 < ε) {z : OriginSpace d}
    (hz : 2 * ε ≤ ‖z‖) : cutoff ε z = 1 := by
  have hscaled : 2 ≤ ‖ε⁻¹ • z‖ := by
    rw [scaled_norm hε, le_div_iff₀ hε]
    exact hz
  have h := EAS.originBump_outside (E := OriginSpace d) zero_lt_one (by simpa only [mul_one] using hscaled)
  simp only [cutoff, profile, h, sub_zero]

/-- The derivative of the fixed compactly supported profile is bounded. -/
theorem profile_derivative_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : OriginSpace d, ‖fderiv ℝ (profile d) z‖ ≤ C := by
  have hc : ContDiff ℝ 1 (profile d) := (profile d).contDiff
  obtain ⟨C, hC⟩ := ((profile d).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv one_ne_zero)
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro z
  exact (hC z).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))

theorem cutoffDeriv_norm_le {d : ℕ} {C ε : ℝ} (hε : 0 < ε)
    (hC : ∀ z : OriginSpace d, ‖fderiv ℝ (profile d) z‖ ≤ C) (z : OriginSpace d) :
    ‖cutoffDeriv ε z‖ ≤ C / ε := by
  calc
    _ = ‖(fderiv ℝ (profile d) (ε⁻¹ • z)).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ (OriginSpace d))‖ := norm_neg _
    _ ≤ ‖fderiv ℝ (profile d) (ε⁻¹ • z)‖ *
        ‖ε⁻¹ • ContinuousLinearMap.id ℝ (OriginSpace d)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * ‖ε⁻¹ • ContinuousLinearMap.id ℝ (OriginSpace d)‖ :=
      mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    _ = C / ε := by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_eq_abs, abs_inv, abs_of_pos hε, div_eq_mul_inv]

/-- At profile value one, global maximality forces its derivative to vanish. -/
private theorem profile_deriv_zero_of_one {d : ℕ} {z : OriginSpace d}
    (hz : profile d z = 1) : fderiv ℝ (profile d) z = 0 := by
  have hm : IsLocalMax (profile d) z := by
    apply Filter.Eventually.of_forall
    intro y
    rw [hz]
    exact (profile d).le_one
  exact hm.fderiv_eq_zero

private theorem profile_deriv_zero_of_zero {d : ℕ} {z : OriginSpace d}
    (hz : profile d z = 0) : fderiv ℝ (profile d) z = 0 := by
  have hm : IsLocalMin (profile d) z := by
    apply Filter.Eventually.of_forall
    intro y
    rw [hz]
    exact (profile d).nonneg
  exact hm.fderiv_eq_zero

/-- The derivative is supported in the annulus, including the endpoint
checks supplied by the extremum argument rather than an informal support claim. -/
theorem cutoffDeriv_support {d : ℕ} {ε : ℝ} (hε : 0 < ε) (z : OriginSpace d)
    (hz : cutoffDeriv ε z ≠ 0) : ε < ‖z‖ ∧ ‖z‖ < 2 * ε := by
  constructor
  · by_contra! h
    have hb : profile d (ε⁻¹ • z) = 1 := by
      apply EAS.originBump_inside zero_lt_one
      rw [scaled_norm hε, div_le_one hε]
      exact h
    have hd := profile_deriv_zero_of_one hb
    apply hz
    simp only [cutoffDeriv, hd, ContinuousLinearMap.zero_comp, neg_zero]
  · by_contra! h
    have hb : profile d (ε⁻¹ • z) = 0 := by
      apply EAS.originBump_outside zero_lt_one
      rw [scaled_norm hε, le_div_iff₀ hε]
      simpa only [mul_one] using h
    have hd := profile_deriv_zero_of_zero hb
    apply hz
    simp only [cutoffDeriv, hd, ContinuousLinearMap.zero_comp, neg_zero]

/-- Continuity of the scaled cutoff derivative. -/
theorem cutoffDeriv_continuous {d : ℕ} (ε : ℝ) :
    Continuous (cutoffDeriv (d := d) ε) := by
  have heq : cutoffDeriv (d := d) ε = fderiv ℝ (cutoff (d := d) ε) := by
    funext z
    exact (cutoff_hasFDerivAt ε z).fderiv.symm
  rw [heq]
  exact (cutoff_smooth ε).continuous_fderiv (by simp)

/-- The derivative vanishes throughout the closed inner ball. -/
theorem cutoffDeriv_inner {d : ℕ} {ε : ℝ} (hε : 0 < ε) {z : OriginSpace d}
    (hz : ‖z‖ ≤ ε) : cutoffDeriv ε z = 0 := by
  by_contra h
  exact (not_lt_of_ge hz) (cutoffDeriv_support hε z h).1

end EAS.AlignmentCutoffs

#print axioms EAS.AlignmentCutoffs.cutoff_hasFDerivAt
#print axioms EAS.AlignmentCutoffs.profile_derivative_bound
#print axioms EAS.AlignmentCutoffs.cutoffDeriv_norm_le
#print axioms EAS.AlignmentCutoffs.cutoffDeriv_support
