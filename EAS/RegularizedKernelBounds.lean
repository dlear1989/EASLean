import EAS.RegularizedKernel

namespace EAS.RegularizedKernel

open scoped RealInnerProductSpace

noncomputable def derivativeBound (ε σ C : ℝ) : ℝ :=
  (C / ε) * ε ^ (-σ) + σ * ε ^ (-(σ + 1))

private theorem cutoff_part_bound {d : ℕ} {ε σ C : ℝ}
    (hε : 0 < ε) (hσ : 0 ≤ σ) (hC0 : 0 ≤ C)
    (hC : ∀ z : OriginSpace d, ‖fderiv ℝ (EAS.AlignmentCutoffs.profile d) z‖ ≤ C)
    (z h : OriginSpace d) :
    |EAS.AlignmentCutoffs.cutoffDeriv ε z h * ‖z‖ ^ (-σ)| ≤
      ((C / ε) * ε ^ (-σ)) * ‖h‖ := by
  by_cases hz : EAS.AlignmentCutoffs.cutoffDeriv ε z h = 0
  · simp only [hz, zero_mul, abs_zero]
    positivity
  · have hD : EAS.AlignmentCutoffs.cutoffDeriv ε z ≠ 0 := by
      intro hzero
      exact hz (by rw [hzero, zero_apply])
    have hr := (EAS.AlignmentCutoffs.cutoffDeriv_support hε z hD).1
    have hb : |EAS.AlignmentCutoffs.cutoffDeriv ε z h| ≤ (C / ε) * ‖h‖ := by
      exact (EAS.AlignmentCutoffs.cutoffDeriv ε z).le_opNorm h |>.trans
        (mul_le_mul_of_nonneg_right (EAS.AlignmentCutoffs.cutoffDeriv_norm_le hε hC z) (norm_nonneg h))
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    calc
      _ ≤ ((C / ε) * ‖h‖) * ε ^ (-σ) :=
        mul_le_mul hb (Real.rpow_le_rpow_of_nonpos hε hr.le (neg_nonpos.mpr hσ))
          (Real.rpow_nonneg (norm_nonneg z) _) (by positivity)
      _ = _ := by ring

private theorem main_part_bound {d : ℕ} {ε σ : ℝ}
    (hε : 0 < ε) (hσ : 0 ≤ σ) (z h : OriginSpace d) :
    |EAS.AlignmentCutoffs.cutoff ε z * ⟪z, h⟫ / ‖z‖ ^ (σ + 2)| ≤
      ε ^ (-(σ + 1)) * ‖h‖ := by
  have hχ := EAS.AlignmentCutoffs.cutoff_bounds ε z
  by_cases hz : EAS.AlignmentCutoffs.cutoff ε z = 0
  · simp only [hz, zero_mul, zero_div, abs_zero]
    positivity
  · have hr : ε < ‖z‖ := by
      by_contra! h
      exact hz (EAS.AlignmentCutoffs.cutoff_inner hε h)
    have hrpos : 0 < ‖z‖ := hε.trans hr
    have hden : 0 < ‖z‖ ^ (σ + 2) := Real.rpow_pos_of_pos hrpos _
    have hratio : ‖z‖ / ‖z‖ ^ (σ + 2) = ‖z‖ ^ (-(σ + 1)) := by
      calc
        _ = ‖z‖ ^ (1 : ℝ) / ‖z‖ ^ (σ + 2) := by rw [Real.rpow_one]
        _ = ‖z‖ ^ ((1 : ℝ) - (σ + 2)) := (Real.rpow_sub hrpos 1 (σ + 2)).symm
        _ = _ := by congr 1; ring
    rw [abs_div, abs_mul, abs_of_nonneg hχ.1, abs_of_pos hden]
    calc
      _ ≤ EAS.AlignmentCutoffs.cutoff ε z * (‖z‖ * ‖h‖) / ‖z‖ ^ (σ + 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z h) hχ.1) hden.le
      _ ≤ (‖z‖ * ‖h‖) / ‖z‖ ^ (σ + 2) :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hχ.2) hden.le
      _ = (‖z‖ / ‖z‖ ^ (σ + 2)) * ‖h‖ := by ring
      _ = ‖z‖ ^ (-(σ + 1)) * ‖h‖ := by rw [hratio]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hε hr.le (by linarith)) (norm_nonneg h)

/-- The derivative of the regularized kernel has a finite bound for fixed
ε, suitable for differentiation under the spatial integral. -/
theorem directionalDerivative_abs_le {d : ℕ} {ε σ C : ℝ}
    (hε : 0 < ε) (hσ : 0 ≤ σ) (hC0 : 0 ≤ C)
    (hC : ∀ z : OriginSpace d, ‖fderiv ℝ (EAS.AlignmentCutoffs.profile d) z‖ ≤ C)
    (z h : OriginSpace d) :
    |directionalDerivative ε σ z h| ≤ derivativeBound ε σ C * ‖h‖ := by
  dsimp only [directionalDerivative]
  calc
    _ ≤ |EAS.AlignmentCutoffs.cutoffDeriv ε z h * ‖z‖ ^ (-σ)| +
        |σ * EAS.AlignmentCutoffs.cutoff ε z * ⟪z, h⟫ / ‖z‖ ^ (σ + 2)| := abs_sub _ _
    _ = |EAS.AlignmentCutoffs.cutoffDeriv ε z h * ‖z‖ ^ (-σ)| +
        σ * |EAS.AlignmentCutoffs.cutoff ε z * ⟪z, h⟫ / ‖z‖ ^ (σ + 2)| := by
      congr 1
      calc
        _ = |σ * (EAS.AlignmentCutoffs.cutoff ε z * ⟪z, h⟫ / ‖z‖ ^ (σ + 2))| := by
          congr 1
          ring
        _ = _ := by rw [abs_mul, abs_of_nonneg hσ]
    _ ≤ ((C / ε) * ε ^ (-σ)) * ‖h‖ + σ * (ε ^ (-(σ + 1)) * ‖h‖) :=
      add_le_add (cutoff_part_bound hε hσ hC0 hC z h)
        (mul_le_mul_of_nonneg_left (main_part_bound hε hσ z h) hσ)
    _ = derivativeBound ε σ C * ‖h‖ := by dsimp only [derivativeBound]; ring

end EAS.RegularizedKernel

#print axioms EAS.RegularizedKernel.directionalDerivative_abs_le
