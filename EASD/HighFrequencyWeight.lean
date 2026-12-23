import EASD.FrequencySplitReduction

namespace EAS.FrequencyDecomposition

/-- The pointwise weight estimate used in the manuscript's high-frequency Hk bound.
The cutoff is bounded and equals one on a ball; no square integrability of u is assumed. -/
theorem high_frequency_weight {V : Type*} [NormedAddCommGroup V]
    (k : ℕ) (χ : V → ℝ) {r B : ℝ} (hr : 0 < r)
    (hχ : ∀ ξ, |χ ξ| ≤ B) (hnear : ∀ ξ, ‖ξ‖ < r → χ ξ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : V,
      (1 + ‖ξ‖ ^ 2) ^ k * |1 - χ ξ| ^ 2 ≤ C * ‖ξ‖ ^ (2 * k) := by
  let A : ℝ := 1 + (r ^ 2)⁻¹
  let C : ℝ := A ^ k * (1 + B) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg hA _) (sq_nonneg _)
  refine ⟨C, hC, fun ξ => ?_⟩
  by_cases hx : ‖ξ‖ < r
  · rw [hnear ξ hx]
    have hh : 0 ≤ C * ‖ξ‖ ^ (2 * k) := mul_nonneg hC (pow_nonneg (norm_nonneg ξ) _)
    simpa only [sub_self, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using hh
  · have hrx : r ≤ ‖ξ‖ := le_of_not_gt hx
    have hsq : r ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
    have hone : 1 ≤ ‖ξ‖ ^ 2 / r ^ 2 := (one_le_div₀ (by positivity)).mpr hsq
    have hbase : 1 + ‖ξ‖ ^ 2 ≤ A * ‖ξ‖ ^ 2 := by
      dsimp [A]
      rw [div_eq_mul_inv] at hone
      nlinarith
    have hpow : (1 + ‖ξ‖ ^ 2) ^ k ≤ A ^ k * ‖ξ‖ ^ (2 * k) := by
      calc
        _ ≤ (A * ‖ξ‖ ^ 2) ^ k := by gcongr
        _ = _ := by rw [mul_pow, ← pow_mul]
    have habs : |1 - χ ξ| ≤ 1 + B := by
      exact (abs_sub 1 (χ ξ)).trans (by simpa using add_le_add_left (hχ ξ) 1)
    have hsquare : |1 - χ ξ| ^ 2 ≤ (1 + B) ^ 2 := by gcongr
    calc
      _ ≤ (A ^ k * ‖ξ‖ ^ (2 * k)) * (1 + B) ^ 2 :=
        mul_le_mul hpow hsquare (sq_nonneg _) (by positivity)
      _ = C * ‖ξ‖ ^ (2 * k) := by dsimp [C]; ring

end EAS.FrequencyDecomposition

#print axioms EAS.FrequencyDecomposition.high_frequency_weight
