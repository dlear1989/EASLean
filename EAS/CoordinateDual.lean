import EAS.CoordinateLipschitz

namespace EAS.CoordinateDual

open scoped BigOperators

/-- Reconstruct a real covector from its coordinate values. -/
noncomputable def ofCoefficients {d : ℕ} (a : Fin (d + 1) → ℝ) :
    OriginSpace d →L[ℝ] ℝ :=
  ∑ i, a i • EuclideanSpace.proj i

@[simp] theorem apply_single {d : ℕ} (a : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    ofCoefficients a (EuclideanSpace.single i 1) = a i := by
  simp [ofCoefficients, EuclideanSpace.proj]

theorem reconstruction {d : ℕ} (D : OriginSpace d →L[ℝ] ℝ) :
    ofCoefficients (fun i => D (EuclideanSpace.single i 1)) = D := by
  ext x
  have hx : x = ∑ i : Fin (d + 1), (x i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply, mul_ite]
  conv_rhs => rw [hx]
  simp [ofCoefficients, map_sum, mul_comm]

/-- A dimensional sum of coordinate errors controls the operator norm. -/
theorem norm_le_sum {d : ℕ} (D : OriginSpace d →L[ℝ] ℝ) :
    ‖D‖ ≤ ∑ i : Fin (d + 1), |D (EuclideanSpace.single i 1)| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  intro x
  have hx : x = ∑ i : Fin (d + 1), (x i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply, mul_ite]
  calc
    ‖D x‖ = ‖∑ i : Fin (d + 1), (x i) • D (EuclideanSpace.single i 1)‖ := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul]
    _ ≤ ∑ i : Fin (d + 1), ‖(x i) • D (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (d + 1), |D (EuclideanSpace.single i 1)| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

end EAS.CoordinateDual

#print axioms EAS.CoordinateDual.reconstruction
#print axioms EAS.CoordinateDual.norm_le_sum
