import EAS.AlignmentCutoffs
import EAS.OriginCutoffs
import EAS.RegularizedKernel

namespace EAS.OriginDensityCutoffs

open MeasureTheory Set Metric
open scoped NNReal RealInnerProductSpace

/-- The fixed profile used for the alignment regularization agrees with
our original density cutoff, including its normalization at each scale. -/
theorem profile_scaled {d : ℕ} {r : ℝ} (hr : 0 < r) (y : OriginSpace d) :
    EAS.AlignmentCutoffs.profile d (r⁻¹ • y) = EAS.originBump (OriginSpace d) hr y := by
  simp [EAS.AlignmentCutoffs.profile, EAS.originBump, ContDiffBump.apply,
    hr.ne']

theorem cutoff_eq {d : ℕ} {r : ℝ} (hr : 0 < r) (y : OriginSpace d) :
    EAS.AlignmentCutoffs.cutoff r y = 1 - EAS.originBump (OriginSpace d) hr y := by
  simp only [EAS.AlignmentCutoffs.cutoff, profile_scaled hr]

noncomputable def innerError {d : ℕ} (ε R σ : ℝ)
    (ρ : OriginSpace d → ℝ) (u : OriginSpace d → OriginSpace d) (y : OriginSpace d) : ℝ :=
  EAS.AlignmentCutoffs.cutoffDeriv ε y (u y) *
    (1 - EAS.AlignmentCutoffs.cutoff R y) * ‖y‖ ^ (-σ) * ρ y

noncomputable def outerError {d : ℕ} (ε R σ : ℝ)
    (ρ : OriginSpace d → ℝ) (u : OriginSpace d → OriginSpace d) (y : OriginSpace d) : ℝ :=
  -(EAS.AlignmentCutoffs.cutoff ε y *
    EAS.AlignmentCutoffs.cutoffDeriv R y (u y)) * ‖y‖ ^ (-σ) * ρ y

/-- The actual inner cutoff term, with the velocity zero at the origin,
satisfies the epsilon^(n-sigma) estimate required by the density identity. -/
theorem inner_bound {d : ℕ} {ε R σ C M : ℝ} {K : ℝ≥0}
    {ρ : OriginSpace d → ℝ} {u : OriginSpace d → OriginSpace d}
    (hε : 0 < ε) (hσ : 0 ≤ σ) (hC0 : 0 ≤ C)
    (hC : ∀ z : OriginSpace d, ‖fderiv ℝ (EAS.AlignmentCutoffs.profile d) z‖ ≤ C)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hu : LipschitzWith K u) (hu0 : u 0 = 0) :
    Integrable (innerError ε R σ ρ u) ∧
      |∫ y, innerError ε R σ ρ u y| ≤
        (2 * (C * (K : ℝ) * M) * (∫ _y in ball (0 : OriginSpace d) 2, (1 : ℝ))) *
          ε ^ (((d + 1 : ℕ) : ℝ) - σ) := by
  have hM0 : 0 ≤ M := (abs_nonneg (ρ 0)).trans (hM 0)
  have hD : Continuous (fun y : OriginSpace d =>
      EAS.AlignmentCutoffs.cutoffDeriv ε y (u y)) :=
    (EAS.AlignmentCutoffs.cutoffDeriv_continuous ε).clm_apply hu.continuous
  have hm : AEStronglyMeasurable (innerError ε R σ ρ u) volume := by
    have hk : Measurable (fun y : OriginSpace d =>
        EAS.AlignmentCutoffs.cutoffDeriv ε y (u y) *
          (1 - EAS.AlignmentCutoffs.cutoff R y) * ‖y‖ ^ (-σ)) := by
      apply Measurable.mul
      · exact hD.measurable.mul ((continuous_const.sub
          (EAS.AlignmentCutoffs.cutoff_smooth R).continuous).measurable)
      · fun_prop
    exact hk.aestronglyMeasurable.mul hρ.aestronglyMeasurable
  apply EAS.origin_inner_cutoff_bound hσ (by positivity) hε hm
  · intro y hy
    have hne : EAS.AlignmentCutoffs.cutoffDeriv ε y ≠ 0 := by
      intro hz
      exact hy (by simp [innerError, hz])
    exact ⟨(EAS.AlignmentCutoffs.cutoffDeriv_support hε y hne).1.le,
      (EAS.AlignmentCutoffs.cutoffDeriv_support hε y hne).2⟩
  · intro y _
    have hvel : ‖u y‖ ≤ (K : ℝ) * ‖y‖ := by
      simpa [hu0, dist_zero_right] using hu.dist_le_mul y 0
    have hd : |EAS.AlignmentCutoffs.cutoffDeriv ε y (u y)| ≤
        (C / ε) * ((K : ℝ) * ‖y‖) := by
      rw [← Real.norm_eq_abs]
      exact ((EAS.AlignmentCutoffs.cutoffDeriv ε y).le_opNorm (u y)).trans
        (mul_le_mul (EAS.AlignmentCutoffs.cutoffDeriv_norm_le hε hC y) hvel
          (norm_nonneg _) (by positivity))
    have ho := EAS.AlignmentCutoffs.cutoff_bounds R y
    have ho' : |1 - EAS.AlignmentCutoffs.cutoff R y| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr ho.2)]
      exact sub_le_self _ ho.1
    dsimp only [innerError]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    calc
      _ ≤ ((C / ε) * ((K : ℝ) * ‖y‖)) * 1 * ‖y‖ ^ (-σ) * M := by
        gcongr
        exact hM y
      _ = _ := by ring


/-- The actual outer cutoff error is controlled by the L1 density mass. -/
theorem outer_bound {d : ℕ} {ε R σ C U : ℝ}
    {ρ : OriginSpace d → ℝ} {u : OriginSpace d → OriginSpace d}
    (hR : 0 < R) (hσ : 0 ≤ σ) (hC0 : 0 ≤ C)
    (hC : ∀ z : OriginSpace d, ‖fderiv ℝ (EAS.AlignmentCutoffs.profile d) z‖ ≤ C)
    (hρ : Integrable ρ) (hu : Continuous u) (hU : ∀ y, ‖u y‖ ≤ U) :
    Integrable (outerError ε R σ ρ u) ∧
      |∫ y, outerError ε R σ ρ u y| ≤
        ((C * U) * (∫ y, |ρ y|)) * R ^ (-(σ + 1)) := by
  have hU0 : 0 ≤ U := (norm_nonneg (u 0)).trans (hU 0)
  have hD : Continuous (fun y : OriginSpace d =>
      EAS.AlignmentCutoffs.cutoffDeriv R y (u y)) :=
    (EAS.AlignmentCutoffs.cutoffDeriv_continuous R).clm_apply hu
  have hm : AEStronglyMeasurable (outerError ε R σ ρ u) volume := by
    have hk : Measurable (fun y : OriginSpace d =>
        -(EAS.AlignmentCutoffs.cutoff ε y *
          EAS.AlignmentCutoffs.cutoffDeriv R y (u y)) * ‖y‖ ^ (-σ)) := by
      apply Measurable.mul
      · exact (((EAS.AlignmentCutoffs.cutoff_smooth ε).continuous.mul hD).neg).measurable
      · fun_prop
    exact hk.aestronglyMeasurable.mul hρ.aestronglyMeasurable
  apply EAS.origin_outer_cutoff_bound hσ (mul_nonneg hC0 hU0) hR hρ hm
  · intro y hy
    have hne : EAS.AlignmentCutoffs.cutoffDeriv R y ≠ 0 := by
      intro hz
      exact hy (by simp [outerError, hz])
    exact (EAS.AlignmentCutoffs.cutoffDeriv_support hR y hne).1.le
  · intro y _
    have hd : |EAS.AlignmentCutoffs.cutoffDeriv R y (u y)| ≤ C / R * U := by
      rw [← Real.norm_eq_abs]
      exact ((EAS.AlignmentCutoffs.cutoffDeriv R y).le_opNorm (u y)).trans
        (mul_le_mul (EAS.AlignmentCutoffs.cutoffDeriv_norm_le hR hC y) (hU y)
          (norm_nonneg _) (by positivity))
    have hc := EAS.AlignmentCutoffs.cutoff_bounds ε y
    have hc' : |EAS.AlignmentCutoffs.cutoff ε y| ≤ 1 := by
      simpa only [abs_of_nonneg hc.1] using hc.2
    dsimp only [outerError]
    rw [abs_mul, abs_mul, abs_neg, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    calc
      _ ≤ 1 * (C / R * U) * ‖y‖ ^ (-σ) * |ρ y| := by gcongr
      _ = _ := by ring

end EAS.OriginDensityCutoffs

#print axioms EAS.OriginDensityCutoffs.profile_scaled
#print axioms EAS.OriginDensityCutoffs.inner_bound

#print axioms EAS.OriginDensityCutoffs.outer_bound
