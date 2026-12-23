import EASD.HomogeneousParametrix

open MeasureTheory Set SobolevSpace.Approximation
open scoped ENNReal

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Outside the correction ball the regularized denominator is the exact homogeneous symbol. -/
theorem denominator_eq_energy {n : ℕ} (k : ℕ) {ξ : Point n} (hx : 2 < ‖ξ‖) :
    regularizedDenominator k ξ = pureEnergy k ξ := by
  have hη : radialCutoff 1 ξ = 0 := by
    by_contra hne
    have hb := tsupport_radialCutoff_subset (n := n) (by norm_num : (0 : ℝ) < 1)
      (subset_tsupport _ hne)
    have hb' : ‖ξ‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
    linarith
  simp [regularizedDenominator, hη]

/-- Uniform weighted bound for each real reconstruction coefficient. -/
theorem real_coefficient_weight_bound {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) (ξ : Point n) :
    (1 + ‖ξ‖ ^ 2) ^ k * (realCoefficient k j ξ) ^ 2 ≤
      (2 : ℝ) ^ k * ((n : ℝ) ^ k) ^ 2 := by
  by_cases hx : ‖ξ‖ ≤ 2
  · have hχ := radialCutoff_eq_one (n := n) (by norm_num : (0 : ℝ) < 2) hx
    simp only [realCoefficient, highCutoff, hχ, sub_self, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    positivity
  · have hx' : 2 < ‖ξ‖ := lt_of_not_ge hx
    have hd := denominator_eq_energy k hx'
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hq : 0 < pureEnergy k ξ := by
      rw [← hd]
      exact lt_of_lt_of_le (inv_pos.mpr (pow_pos hn k)) (denominator_lower_bound k ξ)
    have hrad : ‖ξ‖ ^ (2 * k) ≤ (n : ℝ) ^ k * pureEnergy k ξ := by
      simpa only [pureEnergy, pow_mul, Real.norm_eq_abs, sq_abs] using
        EAS.FrequencyDecomposition.norm_power_le_coordinate_powers k ξ
    have hcoord2 : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun i _ => sq_nonneg ‖ξ i‖) (Finset.mem_univ j)
    have hcoord : (ξ j) ^ (2 * k) ≤ ‖ξ‖ ^ (2 * k) := by
      rw [pow_mul, pow_mul]
      gcongr
    have hraw : 0 ≤ (ξ j) ^ (2 * k) := by rw [pow_mul]; positivity
    have hprod : 0 ≤ (1 - highCutoff ξ) ^ 2 * (ξ j) ^ (2 * k) :=
      mul_nonneg (sq_nonneg _) hraw
    have hχ := radialCutoff_mem_Icc (n := n) 2 ξ
    have hfactor : (1 - highCutoff ξ) ^ 2 ≤ 1 := by
      dsimp [highCutoff]
      nlinarith [hχ.1, hχ.2]
    have hbase : 1 + ‖ξ‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 := by nlinarith
    have hweight : (1 + ‖ξ‖ ^ 2) ^ k ≤ (2 : ℝ) ^ k * ‖ξ‖ ^ (2 * k) := by
      calc
        _ ≤ (2 * ‖ξ‖ ^ 2) ^ k := by gcongr
        _ = _ := by rw [mul_pow, ← pow_mul]
    have ha : (realCoefficient k j ξ) ^ 2 =
        ((1 - highCutoff ξ) ^ 2 * (ξ j) ^ (2 * k)) / (pureEnergy k ξ) ^ 2 := by
      simp only [realCoefficient, hd, mul_pow, inv_pow, ← pow_mul, div_eq_mul_inv]
      rw [Nat.mul_comm k 2]
    rw [ha, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hq)).mpr
    calc
      _ ≤ ((2 : ℝ) ^ k * ‖ξ‖ ^ (2 * k)) * (1 * ‖ξ‖ ^ (2 * k)) := by gcongr
      _ = (2 : ℝ) ^ k * (‖ξ‖ ^ (2 * k)) ^ 2 := by ring
      _ ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k * pureEnergy k ξ) ^ 2 := by gcongr
      _ = _ := by ring

/-- The order-k Bessel weight. -/
def besselWeight {n : ℕ} (k : ℕ) (ξ : Point n) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2)

theorem besselWeight_square {n : ℕ} (k : ℕ) (ξ : Point n) :
    (besselWeight k ξ) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ k := by
  calc
    _ = ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2)) ^ (2 : ℝ) :=
      (Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2)) 2).symm
    _ = (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) / 2) * 2) :=
      (Real.rpow_mul (by positivity) _ _).symm
    _ = (1 + ‖ξ‖ ^ 2) ^ (k : ℝ) := by congr 1; ring
    _ = _ := Real.rpow_natCast _ k

/-- One finite constant controls all Bessel-weighted complex coefficients. -/
theorem weighted_coefficient_bound {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : Fin n, ∀ ξ : Point n,
      ‖(besselWeight k ξ : ℂ) * coefficient k j ξ‖ ≤ B := by
  let C : ℝ := (2 : ℝ) ^ k * ((n : ℝ) ^ k) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨‖(phase k)⁻¹‖ * (C + 1), mul_nonneg (norm_nonneg _) (by positivity), ?_⟩
  intro j ξ
  have hz : (besselWeight k ξ * realCoefficient k j ξ) ^ 2 ≤ C := by
    rw [mul_pow, besselWeight_square]
    exact real_coefficient_weight_bound k j ξ
  have habs : |besselWeight k ξ * realCoefficient k j ξ| ≤ C + 1 := by
    nlinarith [sq_abs (besselWeight k ξ * realCoefficient k j ξ),
      sq_nonneg (|besselWeight k ξ * realCoefficient k j ξ| - 1 / 2)]
  calc
    _ = ‖(phase k)⁻¹‖ * |besselWeight k ξ * realCoefficient k j ξ| := by
      simp only [coefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left habs (norm_nonneg _)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.real_coefficient_weight_bound
#print axioms EAS.HomogeneousEmbedding.weighted_coefficient_bound
