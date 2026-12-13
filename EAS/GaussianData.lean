import EAS.GaussianRadialIntegral
import EAS.Reflection
import EAS.CoordinateDual

namespace EAS.GaussianData

open MeasureTheory Set Real
open scoped NNReal Topology BigOperators RealInnerProductSpace

noncomputable def base {d : ℕ} (x : OriginSpace d) : ℝ := Real.exp (-‖x‖^2)
noncomputable def normalization (d : ℕ) : ℝ := ((Real.sqrt Real.pi)^(d+1))⁻¹
noncomputable def density {d : ℕ} (x : OriginSpace d) : ℝ := normalization d * base x
noncomputable def coefficients {d : ℕ} (lam : ℝ) (c : Fin d → ℝ) : Fin (d+1) → ℝ := Fin.cases (-lam) c
noncomputable def diagonal {d : ℕ} (a : Fin (d+1) → ℝ) : OriginSpace d →L[ℝ] OriginSpace d :=
  ∑ j : Fin (d+1), (a j) • (EuclideanSpace.proj j).smulRight (EuclideanSpace.single j 1)
noncomputable def velocity {d : ℕ} (lam : ℝ) (c : Fin d → ℝ) (x : OriginSpace d) : OriginSpace d :=
  base x • diagonal (coefficients lam c) x

@[simp] theorem diagonal_apply {d : ℕ} (a : Fin (d+1) → ℝ) (x : OriginSpace d) (j : Fin (d+1)) :
    diagonal a x j = a j * x j := by simp [diagonal, Pi.single_apply, mul_ite]
@[simp] theorem velocity_apply {d : ℕ} (lam : ℝ) (c : Fin d → ℝ) (x : OriginSpace d) (j : Fin (d+1)) :
    velocity lam c x j = base x * (coefficients lam c j * x j) := by simp [velocity]

theorem normalization_pos (d : ℕ) : 0 < normalization d := by
  exact inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
theorem density_pos {d : ℕ} (x : OriginSpace d) : 0 < density x :=
  mul_pos (normalization_pos d) (Real.exp_pos _)
theorem density_bound {d : ℕ} (x : OriginSpace d) : |density x| ≤ normalization d := by
  rw [abs_of_pos (density_pos x)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
    (normalization_pos d).le).trans_eq (mul_one _)

theorem base_smooth (d : ℕ) : ContDiff ℝ ⊤ (base (d := d)) :=
  (contDiff_norm_sq ℝ).neg.exp

theorem density_smooth (d : ℕ) : ContDiff ℝ ⊤ (density (d := d)) :=
  contDiff_const.mul (base_smooth d)
theorem velocity_smooth {d : ℕ} (lam : ℝ) (c : Fin d → ℝ) : ContDiff ℝ ⊤ (velocity lam c) :=
  (base_smooth d).smul (diagonal (coefficients lam c)).contDiff

theorem density_integrable (d : ℕ) : Integrable (density (d := d)) := by
  change Integrable (fun x : OriginSpace d => normalization d * base x)
  have h := EAS.GaussianRadialIntegral.weighted_integrable (d := d) (σ := 0) (by positivity)
  simpa only [neg_zero, Real.rpow_zero, one_mul, density, base] using h.const_mul (normalization d)

theorem convolution_eq_gamma {d : ℕ} {σ : ℝ} (hdim : σ < (d : ℝ)+1) :
    EAS.originConvolution σ (density (d := d)) =
      Real.Gamma (((d : ℝ)+1-σ)/2) / Real.Gamma (((d : ℝ)+1)/2) := by
  have hn : (Real.sqrt Real.pi)^(d+1) ≠ 0 := (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _).ne'
  have he : (fun x : OriginSpace d => ‖x‖^(-σ) * density x) =
      fun x => normalization d * (‖x‖^(-σ) * Real.exp (-‖x‖^2)) := by
    funext x; dsimp only [density, base]; ring
  rw [EAS.originConvolution, he, integral_const_mul, EAS.GaussianRadialIntegral.weighted_integral hdim]
  dsimp only [normalization]
  field_simp

theorem density_mass (d : ℕ) : (∫ x : OriginSpace d, density x) = 1 := by
  have h := convolution_eq_gamma (d := d) (σ := 0) (by positivity)
  have hg : Real.Gamma (((d : ℝ)+1)/2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  simpa only [EAS.originConvolution, neg_zero, Real.rpow_zero, one_mul, sub_zero, div_self hg] using h

theorem base_reflection {d : ℕ} (j : Fin (d+1)) (x : OriginSpace d) : base (EAS.reflectCoord j x) = base x := by
  have hz : EAS.reflectCoord j (0 : OriginSpace d) = 0 := by ext i; simp
  have hn := (EAS.reflectCoord_isometry j).dist_eq x 0
  simp only [hz, dist_zero_right] at hn
  simp only [base, hn]

theorem density_even {d : ℕ} (j : Fin (d+1)) (x : OriginSpace d) :
    density (EAS.reflectCoord j x) = density x := by simp only [density, base_reflection]

theorem velocity_reflection {d : ℕ} (lam : ℝ) (c : Fin d → ℝ) (j : Fin (d+1)) (x : OriginSpace d) :
    velocity lam c (EAS.reflectCoord j x) = EAS.reflectCoord j (velocity lam c x) := by
  ext i
  simp only [velocity_apply, base_reflection, EAS.reflectCoord_apply]
  split_ifs <;> ring

theorem outward_sign {d : ℕ} (lam : ℝ) (c : Fin d → ℝ) (hc : ∀ j, 0 ≤ c j)
    (j : Fin d) (x : OriginSpace d) : 0 ≤ x j.succ * velocity lam c x j.succ := by
  simp only [velocity_apply, coefficients, Fin.cases_succ]
  have he : x j.succ * (base x * (c j * x j.succ)) = c j * base x * (x j.succ)^2 := by ring
  rw [he]
  exact mul_nonneg (mul_nonneg (hc j) (Real.exp_pos _).le) (sq_nonneg _)

/-- The genuine derivative at the origin is the diagonal linear map. -/
theorem velocity_hasFDerivAt_zero {d : ℕ} (lam : ℝ) (c : Fin d → ℝ) :
    HasFDerivAt (velocity lam c) (diagonal (coefficients lam c)) 0 := by
  have hnorm := (hasFDerivAt_id (0 : OriginSpace d)).inner ℝ (hasFDerivAt_id (0 : OriginSpace d))
  have hg : HasFDerivAt (𝕜 := ℝ) (base (d := d)) 0 0 := by
    convert hnorm.neg.exp using 1 <;> ext x <;> simp [base, real_inner_self_eq_norm_sq]
  have h := hg.smul (diagonal (coefficients lam c)).hasFDerivAt
  convert h using 1 <;> first | rfl | simp [velocity, base]

theorem longitudinal_derivative {d : ℕ} (lam : ℝ) (c : Fin d → ℝ) :
    (fderiv ℝ (velocity lam c) 0 (EuclideanSpace.single (0 : Fin (d+1)) 1)) 0 = -lam := by
  rw [(velocity_hasFDerivAt_zero lam c).fderiv, diagonal_apply]
  simp [coefficients]

end EAS.GaussianData

#print axioms EAS.GaussianData.density_mass
#print axioms EAS.GaussianData.convolution_eq_gamma
#print axioms EAS.GaussianData.velocity_hasFDerivAt_zero
