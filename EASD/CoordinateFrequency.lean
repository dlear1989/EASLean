import EASD.HighFrequencyEnergy

open scoped BigOperators

namespace EAS.FrequencyDecomposition

/-- Pure coordinate derivatives control the full homogeneous Fourier weight,
in arbitrary positive dimension and arbitrary natural order. -/
theorem norm_power_le_coordinate_powers {n : ℕ} [NeZero n] (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖ξ‖ ^ (2 * k) ≤ (n : ℝ) ^ k * ∑ j : Fin n, ‖ξ j‖ ^ (2 * k) := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin n => ‖ξ j‖ ^ 2) Finset.univ_nonempty
  have hsq : ‖ξ‖ ^ 2 ≤ (n : ℝ) * ‖ξ j‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      (∑ i : Fin n, ‖ξ i‖ ^ 2) ≤ ∑ _i : Fin n, ‖ξ j‖ ^ 2 :=
        Finset.sum_le_sum fun i hi => hmax i hi
      _ = _ := by simp
  have hp : ‖ξ‖ ^ (2 * k) ≤ (n : ℝ) ^ k * ‖ξ j‖ ^ (2 * k) := by
    calc
      _ = (‖ξ‖ ^ 2) ^ k := by rw [pow_mul]
      _ ≤ ((n : ℝ) * ‖ξ j‖ ^ 2) ^ k := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hjS : ‖ξ j‖ ^ (2 * k) ≤ ∑ i : Fin n, ‖ξ i‖ ^ (2 * k) :=
    Finset.single_le_sum (fun i _ => pow_nonneg (norm_nonneg _) _) hj
  exact hp.trans (mul_le_mul_of_nonneg_left hjS (pow_nonneg (Nat.cast_nonneg _) _))

end EAS.FrequencyDecomposition

#print axioms EAS.FrequencyDecomposition.norm_power_le_coordinate_powers
