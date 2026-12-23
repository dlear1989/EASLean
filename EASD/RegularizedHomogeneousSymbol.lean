import EASD.CoordinateFrequency
import EASD.PositiveTemperateInverse
import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoff

open MeasureTheory Set SobolevSpace.Approximation
open scoped ENNReal

namespace EAS.HomogeneousEmbedding
noncomputable section

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The sum of the symbols of the pure even coordinate derivatives. -/
def pureEnergy {n : ℕ} (k : ℕ) (ξ : Point n) : ℝ :=
  ∑ j : Fin n, (ξ j) ^ (2 * k)

/-- A compact regularization only near the origin. -/
def regularizedDenominator {n : ℕ} (k : ℕ) (ξ : Point n) : ℝ :=
  pureEnergy k ξ + radialCutoff 1 ξ

theorem pureEnergy_nonneg {n : ℕ} (k : ℕ) (ξ : Point n) : 0 ≤ pureEnergy k ξ := by
  apply Finset.sum_nonneg
  intro j _
  rw [pow_mul]
  positivity

theorem coordinate_temperate {n : ℕ} (j : Fin n) :
    (fun ξ : Point n => ξ j).HasTemperateGrowth := by
  simpa [EuclideanSpace.inner_single_right] using
    Function.hasTemperateGrowth_inner_left (EuclideanSpace.single j (1 : ℝ))

theorem pureEnergy_temperate {n : ℕ} (k : ℕ) :
    (pureEnergy (n := n) k).HasTemperateGrowth := by
  exact Function.HasTemperateGrowth.sum (fun j _ => (coordinate_temperate j).pow (2 * k))

theorem denominator_temperate {n : ℕ} (k : ℕ) :
    (regularizedDenominator (n := n) k).HasTemperateGrowth := by
  exact (pureEnergy_temperate k).add
    ((radialCutoff_hasCompactSupport (n := n) (by norm_num : (0 : ℝ) < 1)).hasTemperateGrowth
      (radialCutoff_contDiff 1))

/-- The regularized denominator stays uniformly away from zero in every positive dimension. -/
theorem denominator_lower_bound {n : ℕ} [NeZero n] (k : ℕ) (ξ : Point n) :
    ((n : ℝ) ^ k)⁻¹ ≤ regularizedDenominator k ξ := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
  have hnpos : 0 < (n : ℝ) ^ k := pow_pos (lt_of_lt_of_le zero_lt_one hn) _
  have hc : ((n : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn)
  have hη : 0 ≤ radialCutoff (n := n) 1 ξ := (radialCutoff_mem_Icc 1 ξ).1
  by_cases hx : ‖ξ‖ ≤ 1
  · have hflat := radialCutoff_eq_one (n := n) (by norm_num : (0 : ℝ) < 1) hx
    dsimp [regularizedDenominator]
    rw [hflat]
    exact hc.trans (le_add_of_nonneg_left (pureEnergy_nonneg k ξ))
  · have hnorm : 1 ≤ ‖ξ‖ ^ (2 * k) := one_le_pow₀ (le_of_not_ge hx)
    have hcoord : ‖ξ‖ ^ (2 * k) ≤ (n : ℝ) ^ k * pureEnergy k ξ := by
      simpa only [pureEnergy, pow_mul, Real.norm_eq_abs, sq_abs] using
        EAS.FrequencyDecomposition.norm_power_le_coordinate_powers k ξ
    have hq : ((n : ℝ) ^ k)⁻¹ ≤ pureEnergy k ξ := by
      rw [inv_le_iff_one_le_mul₀ hnpos]
      simpa only [mul_comm] using hnorm.trans hcoord
    exact hq.trans (le_add_of_nonneg_right hη)

/-- The reciprocal is now an admissible multiplier of tempered distributions. -/
theorem denominator_inv_temperate {n : ℕ} [NeZero n] (k : ℕ) :
    (fun ξ : Point n => (regularizedDenominator k ξ)⁻¹).HasTemperateGrowth := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact inv_temperate_of_lower_bound (denominator_temperate k)
    (c := ((n : ℝ) ^ k)⁻¹) (inv_pos.mpr (pow_pos hn k)) (denominator_lower_bound k)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.denominator_lower_bound
#print axioms EAS.HomogeneousEmbedding.denominator_inv_temperate
