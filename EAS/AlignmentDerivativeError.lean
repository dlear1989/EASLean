import EAS.AlignmentCutoffErrors

namespace EAS.AlignmentDerivativeError

open MeasureTheory Set Metric
open scoped NNReal

/-- The extra term created when differentiating the inner cutoff. -/
noncomputable def errorTerm {d : ℕ} (i : Fin (d + 1)) (ε σ : ℝ)
    (ρ v : OriginSpace d → ℝ) (x y : OriginSpace d) : ℝ :=
  EAS.AlignmentCutoffs.cutoffDeriv ε (x - y) (EuclideanSpace.single i 1) *
    ‖x - y‖ ^ (-σ) * (v y - v x) * ρ y

/-- The cutoff derivative contributes O(ε^(n-σ)), uniformly in x.
The velocity increment supplies the factor of ε that cancels the 1/ε
from differentiating the cutoff. -/
theorem integral_error_bound {d : ℕ} {σ M C ε : ℝ} {K : ℝ≥0}
    (i : Fin (d + 1)) {ρ v : OriginSpace d → ℝ}
    (hdim : σ < (d : ℝ) + 1) (hε : 0 < ε) (hC0 : 0 ≤ C)
    (hC : ∀ z : OriginSpace d, ‖fderiv ℝ (EAS.AlignmentCutoffs.profile d) z‖ ≤ C)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) (hv : LipschitzWith K v)
    (x : OriginSpace d) :
    Integrable (errorTerm i ε σ ρ v x) ∧
      |∫ y, errorTerm i ε σ ρ v x y| ≤
        (2 * C * (K : ℝ) * M) * ε ^ (((d + 1 : ℕ) : ℝ) - σ) *
          (∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (ρ x)).trans (hM x)
  have hvC := hv.continuous
  have hD : Continuous (fun y : OriginSpace d =>
      EAS.AlignmentCutoffs.cutoffDeriv ε (x - y) (EuclideanSpace.single i 1)) := by
    have hc : Continuous (fun y : OriginSpace d => EAS.AlignmentCutoffs.cutoffDeriv ε (x - y)) :=
      (EAS.AlignmentCutoffs.cutoffDeriv_continuous (d := d) ε).comp
      (continuous_const.sub continuous_id)
    exact hc.clm_apply continuous_const
  have hk : Measurable (fun y : OriginSpace d =>
      EAS.AlignmentCutoffs.cutoffDeriv ε (x - y) (EuclideanSpace.single i 1) *
        ‖x - y‖ ^ (-σ) * (v y - v x)) := by
    have hp : Measurable (fun y : OriginSpace d => ‖x - y‖ ^ (-σ)) := by fun_prop
    exact (hD.measurable.mul hp).mul (hvC.measurable.sub measurable_const)
  have hm : AEStronglyMeasurable (errorTerm i ε σ ρ v x) volume :=
    hk.aestronglyMeasurable.mul hρ.aestronglyMeasurable
  have hsupport (y : OriginSpace d) (hy : errorTerm i ε σ ρ v x y ≠ 0) :
      ε < ‖x - y‖ ∧ ‖x - y‖ < 2 * ε := by
    have hne : EAS.AlignmentCutoffs.cutoffDeriv ε (x - y) ≠ 0 := by
      intro hz
      exact hy (by simp only [errorTerm, hz, zero_apply, zero_mul])
    exact EAS.AlignmentCutoffs.cutoffDeriv_support hε (x - y) hne
  apply EAS.AlignmentCutoffErrors.localized_integral_bound hdim (by positivity) hε x hm
    (fun y hy => (hsupport y hy).2)
  intro y hy
  have hp := Real.rpow_nonneg (norm_nonneg (x - y)) (-σ)
  have hDb : |EAS.AlignmentCutoffs.cutoffDeriv ε (x - y) (EuclideanSpace.single i 1)| ≤ C / ε := by
    have h := (EAS.AlignmentCutoffs.cutoffDeriv ε (x - y)).le_opNorm
      (EuclideanSpace.single i (1 : ℝ))
    have he : ‖(EuclideanSpace.single i (1 : ℝ) : OriginSpace d)‖ = 1 := by simp
    rw [Real.norm_eq_abs, he, mul_one] at h
    exact h.trans (EAS.AlignmentCutoffs.cutoffDeriv_norm_le hε hC (x - y))
  have hinc : |v y - v x| ≤ (K : ℝ) * ‖x - y‖ := by
    have h := hv.dist_le_mul y x
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at h
    exact h
  have hmain : |errorTerm i ε σ ρ v x y| ≤
      (C / ε) * ((K : ℝ) * ‖x - y‖) * M * ‖x - y‖ ^ (-σ) := by
    dsimp only [errorTerm]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp]
    calc
      _ = |EAS.AlignmentCutoffs.cutoffDeriv ε (x - y) (EuclideanSpace.single i 1)| *
          |v y - v x| * |ρ y| * ‖x - y‖ ^ (-σ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hDb hinc (abs_nonneg _) (div_nonneg hC0 hε.le))
          (hM y) (abs_nonneg _) (by positivity)) hp
  calc
    _ ≤ (C / ε) * ((K : ℝ) * ‖x - y‖) * M * ‖x - y‖ ^ (-σ) := hmain
    _ ≤ (C / ε) * ((K : ℝ) * (2 * ε)) * M * ‖x - y‖ ^ (-σ) := by
      gcongr
      exact (hsupport y hy).2.le
    _ = _ := by
      field_simp [hε.ne']

end EAS.AlignmentDerivativeError

#print axioms EAS.AlignmentDerivativeError.integral_error_bound
