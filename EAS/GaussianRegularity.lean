import EAS.GaussianData

namespace EAS.GaussianRegularity

open MeasureTheory Set Real
open scoped NNReal Topology BoundedContinuousFunction
open EAS.GaussianData

/-- The normalization used in Lean is exactly pi^(-n/2) in the article. -/
theorem normalization_eq (d : ℕ) : normalization d = Real.pi ^ (-((d : ℝ)+1)/2) := by
  have he : (Real.sqrt Real.pi)^(d+1) = Real.pi ^ (((d : ℝ)+1)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 1
    push_cast
    ring
  rw [normalization, he, ← Real.rpow_neg Real.pi_nonneg]
  congr 1
  ring

/-- Every nonnegative polynomial moment of the density is integrable. -/
theorem density_moment {d : ℕ} (k : ℕ) :
    Integrable (fun x : OriginSpace d => ‖x‖^k * density x) := by
  have hi := EAS.GaussianRadialIntegral.weighted_integrable (d := d) (σ := -(k : ℝ)) (by linarith [show 0 ≤ (k : ℝ) from Nat.cast_nonneg k, show 0 ≤ (d : ℝ) from Nat.cast_nonneg d])
  have he : (fun x : OriginSpace d => ‖x‖^k * density x) =
      fun x => normalization d * (‖x‖^(-(-(k : ℝ))) * Real.exp (-‖x‖^2)) := by
    funext x
    rw [neg_neg, Real.rpow_natCast]
    dsimp only [density, base]
    ring
  rw [he]
  exact hi.const_mul _

/-- A Gaussian times a linear map is bounded on the whole space. -/
theorem velocity_norm_bound {d : ℕ} (lam : ℝ) (c : Fin d → ℝ) (x : OriginSpace d) :
    ‖velocity lam c x‖ ≤ ‖diagonal (coefficients lam c)‖ := by
  have hb : ‖x‖ * Real.exp (-‖x‖^2) ≤ 1 := by
    have hl : ‖x‖ ≤ Real.exp (‖x‖^2) := by
      have he := Real.add_one_le_exp (‖x‖^2)
      nlinarith [sq_nonneg (‖x‖ - 1)]
    have he := mul_le_mul_of_nonneg_right hl (Real.exp_pos (-‖x‖^2)).le
    simpa only [← Real.exp_add, add_neg_cancel, Real.exp_zero] using he
  calc
    _ = Real.exp (-‖x‖^2) * ‖diagonal (coefficients lam c) x‖ := by
      rw [velocity, base, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-‖x‖^2) * (‖diagonal (coefficients lam c)‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((diagonal (coefficients lam c)).le_opNorm x) (Real.exp_pos _).le
    _ = ‖diagonal (coefficients lam c)‖ * (‖x‖ * Real.exp (-‖x‖^2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_one _)

/-- The example gives actual bounded continuous data, rather than only
assuming that a hypothetical solution has bounded initial values. -/
noncomputable def velocityBCF {d : ℕ} (lam : ℝ) (c : Fin d → ℝ) : OriginSpace d →ᵇ OriginSpace d :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (velocity_smooth lam c).continuous _
    (velocity_norm_bound lam c)

noncomputable def densityBCF (d : ℕ) : OriginSpace d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (density_smooth d).continuous _
    (fun x => by simpa only [Real.norm_eq_abs] using density_bound (d := d) x)

/-- Every polynomial moment of the vector velocity is integrable as well. -/
theorem velocity_moment {d : ℕ} (lam : ℝ) (c : Fin d → ℝ) (k : ℕ) :
    Integrable (fun x : OriginSpace d => ‖x‖^k • velocity lam c x) := by
  have hi := EAS.GaussianRadialIntegral.weighted_integrable (d := d) (σ := -((k+1 : ℕ) : ℝ)) (by linarith [show 0 ≤ ((k+1 : ℕ) : ℝ) from Nat.cast_nonneg (k+1), show 0 ≤ (d : ℝ) from Nat.cast_nonneg d])
  have hm : AEStronglyMeasurable (fun x : OriginSpace d => ‖x‖^k • velocity lam c x) volume :=
    ((continuous_norm.pow k).smul (velocity_smooth lam c).continuous).aestronglyMeasurable
  apply (hi.const_mul ‖diagonal (coefficients lam c)‖).mono' hm
  filter_upwards with x
  simp only [neg_neg, Real.rpow_natCast]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), velocity, base,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ ‖x‖^k * (Real.exp (-‖x‖^2) * (‖diagonal (coefficients lam c)‖ * ‖x‖)) := by
      gcongr
      exact (diagonal (coefficients lam c)).le_opNorm x
    _ = _ := by rw [pow_succ]; ring

end EAS.GaussianRegularity

#print axioms EAS.GaussianRegularity.normalization_eq
#print axioms EAS.GaussianRegularity.density_moment
#print axioms EAS.GaussianRegularity.velocity_moment
