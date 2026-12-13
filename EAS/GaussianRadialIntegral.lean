import EAS.OriginConvolution
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace EAS.GaussianRadialIntegral

open MeasureTheory Set Metric Real
open scoped NNReal

/-- The polar-coordinate Gaussian moment in arbitrary positive dimension. -/
theorem weighted_integral {d : ℕ} {σ : ℝ} (hdim : σ < (d : ℝ) + 1) :
    (∫ x : OriginSpace d, ‖x‖ ^ (-σ) * Real.exp (-‖x‖^2)) =
      (Real.sqrt Real.pi)^(d+1) * Real.Gamma (((d : ℝ) + 1 - σ)/2) /
        Real.Gamma (((d : ℝ) + 1)/2) := by
  have hn : 0 < ((d : ℝ) + 1)/2 := by positivity
  have hg : Real.Gamma (((d : ℝ) + 1)/2) ≠ 0 := (Real.Gamma_pos_of_pos hn).ne'
  have he (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r^d * (r^(-σ) * Real.exp (-r^2)) =
        r^((d : ℝ)-σ) * Real.exp (-r^(2:ℝ)) := by
    rw [← Real.rpow_natCast r d, ← mul_assoc, ← Real.rpow_add hr, Real.rpow_two]
    congr 2
  have hrad := MeasureTheory.integral_fun_norm_addHaar (volume : Measure (OriginSpace d))
    (fun r : ℝ => r^(-σ) * Real.exp (-r^2))
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul, Nat.cast_add,
    Nat.cast_one, nsmul_eq_mul] at hrad
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_rpow_mul_exp_neg_rpow (by norm_num : (0 : ℝ)<2) (by linarith : -1 < (d : ℝ)-σ)] at hrad
  have hvol : volume.real (ball (0 : OriginSpace d) 1) =
      (Real.sqrt Real.pi)^(d+1) / Real.Gamma (((d : ℝ)+1)/2+1) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [hvol, Real.Gamma_add_one hn.ne'] at hrad
  have harg : ((d : ℝ)-σ+1)/2 = ((d : ℝ)+1-σ)/2 := by ring
  rw [harg] at hrad
  convert hrad using 1 <;> field_simp [hg, hn.ne'] <;> ring

/-- Absolute integrability of the same Gaussian moment. -/
theorem weighted_integrable {d : ℕ} {σ : ℝ} (hdim : σ < (d : ℝ) + 1) :
    Integrable (fun x : OriginSpace d => ‖x‖^(-σ) * Real.exp (-‖x‖^2)) := by
  apply (MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (OriginSpace d))
    (f := fun r : ℝ => r^(-σ) * Real.exp (-r^2))).mpr
  have h := integrableOn_rpow_mul_exp_neg_rpow (p := (2 : ℝ))
    (s := (d : ℝ)-σ) (by linarith : -1 < (d : ℝ)-σ) (by norm_num : (0 : ℝ)<2)
  apply h.congr_fun _ measurableSet_Ioi
  intro r hr
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul]
  rw [← Real.rpow_natCast r d, ← mul_assoc, ← Real.rpow_add hr, Real.rpow_two]
  rfl

end EAS.GaussianRadialIntegral

#print axioms EAS.GaussianRadialIntegral.weighted_integral

#print axioms EAS.GaussianRadialIntegral.weighted_integrable
