import EASD.RegularizedHomogeneousSymbol
import EASD.MixedTemperedDerivative

open MeasureTheory Set SobolevSpace.Approximation FourierTransform
open scoped ENNReal SchwartzMap Distributions

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The outer cutoff leaves the origin unchanged and removes the low frequencies. -/
def highCutoff {n : ℕ} : Point n → ℝ := radialCutoff 2

def realCoefficient {n : ℕ} (k : ℕ) (j : Fin n) (ξ : Point n) : ℝ :=
  (1 - highCutoff ξ) * (ξ j) ^ k * (regularizedDenominator k ξ)⁻¹

def phase (k : ℕ) : ℂ := (2 * Real.pi * Complex.I) ^ k

def coefficient {n : ℕ} (k : ℕ) (j : Fin n) (ξ : Point n) : ℂ :=
  (phase k)⁻¹ * (realCoefficient k j ξ : ℂ)

def pureSymbol {n : ℕ} (k : ℕ) (j : Fin n) (ξ : Point n) : ℂ :=
  phase k * (ξ j : ℂ) ^ k

theorem cutoff_temperate {n : ℕ} : (highCutoff (n := n)).HasTemperateGrowth :=
  (radialCutoff_hasCompactSupport (by norm_num : (0 : ℝ) < 2)).hasTemperateGrowth
    (radialCutoff_contDiff 2)

/-- The denominator correction is confined to the region removed by the high cutoff. -/
theorem cutoffs_separate {n : ℕ} (ξ : Point n) :
    (1 - highCutoff ξ) * radialCutoff 1 ξ = 0 := by
  by_cases hη : radialCutoff 1 ξ = 0
  · simp [hη]
  · have hb := tsupport_radialCutoff_subset (n := n) (by norm_num : (0 : ℝ) < 1)
      (subset_tsupport _ hη)
    have hx : ‖ξ‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
    have hχ := radialCutoff_eq_one (n := n) (by norm_num : (0 : ℝ) < 2) hx
    simp [highCutoff, hχ]

theorem realCoefficient_temperate {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    (realCoefficient k j).HasTemperateGrowth :=
  (((Function.HasTemperateGrowth.const 1).sub cutoff_temperate).mul
    ((coordinate_temperate j).pow k)).mul (denominator_inv_temperate k)

theorem coefficient_temperate {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    (coefficient k j).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const (phase k)⁻¹).mul
    (Complex.ofRealCLM.hasTemperateGrowth.comp (realCoefficient_temperate k j))

theorem symbol_temperate {n : ℕ} (k : ℕ) (j : Fin n) :
    (pureSymbol k j).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const (phase k)).mul
    ((Complex.ofRealCLM.hasTemperateGrowth.comp (coordinate_temperate j)).pow k)

theorem phase_ne_zero (k : ℕ) : phase k ≠ 0 := by
  apply pow_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

/-- Algebraic reconstruction by the pure coordinate derivatives, with a globally
smooth denominator rather than division by a coordinate that may vanish. -/
theorem real_coefficient_identity {n : ℕ} [NeZero n] (k : ℕ) (ξ : Point n) :
    (∑ j : Fin n, realCoefficient k j ξ * (ξ j) ^ k) = 1 - highCutoff ξ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : regularizedDenominator k ξ ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (inv_pos.mpr (pow_pos hn k)) (denominator_lower_bound k ξ))
  calc
    _ = ((1 - highCutoff ξ) * pureEnergy k ξ) / regularizedDenominator k ξ := by
      simp only [pureEnergy, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [realCoefficient]
      rw [pow_mul]
      ring
    _ = 1 - highCutoff ξ := by
      apply (div_eq_iff hd).mpr
      rw [regularizedDenominator, mul_add, cutoffs_separate, add_zero]

theorem coefficient_identity {n : ℕ} [NeZero n] (k : ℕ) (ξ : Point n) :
    (∑ j : Fin n, coefficient k j ξ * pureSymbol k j ξ) = 1 - (highCutoff ξ : ℂ) := by
  calc
    _ = ∑ j : Fin n, ((realCoefficient k j ξ * (ξ j) ^ k : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [coefficient, pureSymbol]
      push_cast
      calc
        _ = ((phase k)⁻¹ * phase k) * ((realCoefficient k j ξ : ℂ) * (ξ j : ℂ) ^ k) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (phase_ne_zero k), one_mul]
    _ = ((∑ j : Fin n, realCoefficient k j ξ * (ξ j) ^ k : ℝ) : ℂ) := by simp
    _ = 1 - (highCutoff ξ : ℂ) := by rw [real_coefficient_identity]; push_cast; rfl

/-- The true high-frequency part of any tempered distribution is reconstructed
by these admissible multipliers applied to its pure derivative symbols. -/
theorem reconstruct_tempered {n : ℕ} [NeZero n] (k : ℕ) (T : 𝓢'(Point n, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - (highCutoff ξ : ℂ)) T =
      ∑ j : Fin n, TemperedDistribution.smulLeftCLM ℂ (coefficient k j)
        (TemperedDistribution.smulLeftCLM ℂ (pureSymbol k j) T) := by
  have hsum : (fun ξ : Point n => ∑ j : Fin n, coefficient k j ξ * pureSymbol k j ξ) =
      fun ξ => 1 - (highCutoff ξ : ℂ) := funext (coefficient_identity k)
  rw [← hsum]
  calc
    _ = ∑ j : Fin n, TemperedDistribution.smulLeftCLM ℂ
        (fun ξ => coefficient k j ξ * pureSymbol k j ξ) T := by
      have hs := TemperedDistribution.smulLeftCLM_sum (F := ℂ)
        (s := Finset.univ)
        (g := fun j : Fin n => fun ξ : Point n => coefficient k j ξ * pureSymbol k j ξ)
        (fun j _ => (coefficient_temperate k j).mul (symbol_temperate k j))
      simpa only [sum_apply] using congrArg (fun L => L T) hs
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
        (symbol_temperate k j) (coefficient_temperate k j)]
      exact congrArg (fun f : Point n → ℂ => TemperedDistribution.smulLeftCLM ℂ f T)
        (funext fun ξ => mul_comm (coefficient k j ξ) (pureSymbol k j ξ))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.coefficient_identity
#print axioms EAS.HomogeneousEmbedding.reconstruct_tempered
