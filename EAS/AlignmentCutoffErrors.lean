import EAS.AlignmentCutoffs
import EAS.SingularBallMass
import EAS.AlignmentIntegrability

namespace EAS.AlignmentCutoffErrors

open MeasureTheory Set Metric
open scoped NNReal

/-- A localized singular majorant gives an error of order ε^(n-σ),
uniformly in the center of the ball. -/
theorem localized_integral_bound {d : ℕ} {σ C ε : ℝ}
    (hdim : σ < (d : ℝ) + 1) (hC : 0 ≤ C) (hε : 0 < ε)
    (x : OriginSpace d) {f : OriginSpace d → ℝ}
    (hm : AEStronglyMeasurable f volume)
    (hs : ∀ y, f y ≠ 0 → ‖x - y‖ < 2 * ε)
    (hb : ∀ y, f y ≠ 0 → |f y| ≤ C * ‖x - y‖ ^ (-σ)) :
    Integrable f ∧ |∫ y, f y| ≤
      C * ε ^ (((d + 1 : ℕ) : ℝ) - σ) *
        (∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ)) := by
  let k : OriginSpace d → ℝ :=
    (ball (0 : OriginSpace d) (2 * ε)).indicator (fun z => ‖z‖ ^ (-σ))
  have hk : Integrable k :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (EAS.SingularBallMass.kernel_integrableOn_ball hdim (by positivity))
  have hmajor : Integrable (fun y => C * k (x - y)) := (hk.comp_sub_left x).const_mul C
  have hbound (y : OriginSpace d) : ‖f y‖ ≤ C * k (x - y) := by
    rw [Real.norm_eq_abs]
    by_cases hz : f y = 0
    · rw [hz, abs_zero]
      apply mul_nonneg hC
      exact Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) _
    · have hmem : x - y ∈ ball (0 : OriginSpace d) (2 * ε) := by
        simpa only [mem_ball, dist_zero_right] using hs y hz
      rw [show k (x - y) = ‖x - y‖ ^ (-σ) from Set.indicator_of_mem hmem _]
      exact hb y hz
  have hi := hmajor.mono' hm (Filter.Eventually.of_forall hbound)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y, ‖f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * k (x - y) := integral_mono hi.norm hmajor hbound
    _ = _ := by
      rw [integral_const_mul, integral_sub_left_eq_self k volume x]
      simp only [k, integral_indicator measurableSet_ball]
      rw [EAS.SingularBallMass.kernel_ball_scale σ hε]
      ring

/-- A uniform singular bound controls the part omitted by the smooth cutoff. -/
theorem omitted_integral_bound {d : ℕ} {σ C ε : ℝ}
    (hdim : σ < (d : ℝ) + 1) (hC : 0 ≤ C) (hε : 0 < ε)
    (x : OriginSpace d) {f : OriginSpace d → ℝ}
    (hm : AEStronglyMeasurable f volume)
    (hb : ∀ y, |f y| ≤ C * ‖x - y‖ ^ (-σ)) :
    Integrable (fun y => (1 - EAS.AlignmentCutoffs.cutoff ε (x - y)) * f y) ∧
      |∫ y, (1 - EAS.AlignmentCutoffs.cutoff ε (x - y)) * f y| ≤
        C * ε ^ (((d + 1 : ℕ) : ℝ) - σ) *
          (∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ)) := by
  have hχ : Continuous (fun y : OriginSpace d =>
      1 - EAS.AlignmentCutoffs.cutoff ε (x - y)) :=
    continuous_const.sub ((EAS.AlignmentCutoffs.cutoff_smooth ε).continuous.comp
      (continuous_const.sub continuous_id))
  apply localized_integral_bound hdim hC hε x (hχ.aestronglyMeasurable.mul hm)
  · intro y hy
    by_contra! h
    have hχ1 := EAS.AlignmentCutoffs.cutoff_outer hε h
    exact hy (by
      change (1 - EAS.AlignmentCutoffs.cutoff ε (x - y)) * f y = 0
      rw [hχ1, sub_self, zero_mul])
  · intro y _
    have hχb := EAS.AlignmentCutoffs.cutoff_bounds ε (x - y)
    calc
      _ = |1 - EAS.AlignmentCutoffs.cutoff ε (x - y)| * |f y| := abs_mul _ _
      _ ≤ |f y| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hχb.2)]
        exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hχb.1)
      _ ≤ _ := hb y

/-- Difference between regularized and unregularized integrals. -/
theorem regularization_error_bound {d : ℕ} {σ C ε : ℝ}
    (hdim : σ < (d : ℝ) + 1) (hC : 0 ≤ C) (hε : 0 < ε)
    (x : OriginSpace d) {f : OriginSpace d → ℝ} (hi : Integrable f)
    (hb : ∀ y, |f y| ≤ C * ‖x - y‖ ^ (-σ)) :
    |(∫ y, EAS.AlignmentCutoffs.cutoff ε (x - y) * f y) - ∫ y, f y| ≤
      C * ε ^ (((d + 1 : ℕ) : ℝ) - σ) *
        (∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ)) := by
  have hχ : Continuous (fun y : OriginSpace d => EAS.AlignmentCutoffs.cutoff ε (x - y)) :=
    (EAS.AlignmentCutoffs.cutoff_smooth ε).continuous.comp (continuous_const.sub continuous_id)
  have hiχ : Integrable (fun y => EAS.AlignmentCutoffs.cutoff ε (x - y) * f y) :=
    hi.bdd_mul hχ.aestronglyMeasurable (Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (EAS.AlignmentCutoffs.cutoff_bounds ε (x - y)).1]
      exact (EAS.AlignmentCutoffs.cutoff_bounds ε (x - y)).2))
  have h := (omitted_integral_bound hdim hC hε x hi.aestronglyMeasurable hb).2
  rw [abs_sub_comm, ← integral_sub hi hiχ]
  convert h using 1
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  ring

/-- Uniform error for the convolution coefficient. -/
theorem convolution_error {d : ℕ} {σ M ε : ℝ}
    {ρ : OriginSpace d → ℝ} (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hε : 0 < ε) (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) (x : OriginSpace d) :
    |(∫ y, EAS.AlignmentCutoffs.cutoff ε (x - y) * (‖x - y‖ ^ (-σ) * ρ y)) -
      EAS.SingularConvolution.convolution σ ρ x| ≤
      M * ε ^ (((d + 1 : ℕ) : ℝ) - σ) *
        (∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ)) := by
  apply regularization_error_bound hdim ((abs_nonneg (ρ x)).trans (hM x)) hε x
    (EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ hM x)
  intro y
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (x - y)) _)]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left (hM y) (Real.rpow_nonneg (norm_nonneg (x - y)) _)

/-- Uniform error for the main singular derivative integral. -/
theorem gradient_error {d : ℕ} {σ M ε : ℝ} {K : ℝ≥0}
    (i : Fin (d + 1)) {ρ v : OriginSpace d → ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hε : 0 < ε)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) (hv : LipschitzWith K v)
    (x : OriginSpace d) :
    |(∫ y, EAS.AlignmentCutoffs.cutoff ε (x - y) *
      EAS.AlignmentIntegrability.gradientTerm i σ ρ v x y) -
      ∫ y, EAS.AlignmentIntegrability.gradientTerm i σ ρ v x y| ≤
      ((K : ℝ) * M) * ε ^ (((d + 1 : ℕ) : ℝ) - σ) *
        (∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (ρ x)).trans (hM x)
  apply regularization_error_bound hdim (mul_nonneg K.coe_nonneg hM0) hε x
    (EAS.AlignmentIntegrability.gradientTerm_integrable i hσ hdim hρ hM hv x)
  intro y
  calc
    _ ≤ (K : ℝ) * ‖x - y‖ ^ (-σ) * |ρ y| :=
      EAS.AlignmentIntegrability.gradientTerm_abs_le i σ ρ v hv x y
    _ ≤ (K : ℝ) * ‖x - y‖ ^ (-σ) * M :=
      mul_le_mul_of_nonneg_left (hM y) (mul_nonneg K.coe_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by ring

/-- Uniform error for the alignment operator itself. -/
theorem alignment_error {d : ℕ} {σ M U ε : ℝ} {K : ℝ≥0}
    {ρ v : OriginSpace d → ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hε : 0 < ε)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hv : LipschitzWith K v) (hU : ∀ y, |v y| ≤ U) (x : OriginSpace d) :
    |(∫ y, EAS.AlignmentCutoffs.cutoff ε (x - y) *
      (‖x - y‖ ^ (-σ) * (v y - v x) * ρ y)) -
      EAS.AlignmentIntegrability.alignment σ ρ v x| ≤
      (2 * U * M) * ε ^ (((d + 1 : ℕ) : ℝ) - σ) *
        (∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (ρ x)).trans (hM x)
  have hU0 : 0 ≤ U := (abs_nonneg (v x)).trans (hU x)
  apply regularization_error_bound hdim (by positivity) hε x
    (EAS.AlignmentIntegrability.alignment_integrable hσ hdim hρ hM hv hU x)
  intro y
  have hinc : |v y - v x| ≤ 2 * U := by
    calc
      _ ≤ |v y| + |v x| := abs_sub _ _
      _ ≤ _ := by linarith [hU y, hU x]
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (x - y)) _)]
  calc
    _ ≤ (‖x - y‖ ^ (-σ) * (2 * U)) * M :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinc (Real.rpow_nonneg (norm_nonneg _) _))
        (hM y) (abs_nonneg _) (by positivity)
    _ = _ := by ring

end EAS.AlignmentCutoffErrors

#print axioms EAS.AlignmentCutoffErrors.localized_integral_bound
#print axioms EAS.AlignmentCutoffErrors.regularization_error_bound
#print axioms EAS.AlignmentCutoffErrors.convolution_error
#print axioms EAS.AlignmentCutoffErrors.gradient_error

#print axioms EAS.AlignmentCutoffErrors.alignment_error
