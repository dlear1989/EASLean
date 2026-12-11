import Mathlib

namespace EAS

variable {n : ℕ}

/-- Reflection across the hyperplane whose j-th coordinate is zero. -/
noncomputable def reflectCoord (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if i = j then -y i else y i)

@[simp] theorem reflectCoord_apply (j : Fin n) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : reflectCoord j y i = if i = j then -y i else y i := rfl

@[simp] theorem reflectCoord_twice (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    reflectCoord j (reflectCoord j y) = y := by
  ext i
  by_cases h : i = j <;> simp [h]

theorem reflectCoord_isometry (j : Fin n) : Isometry (reflectCoord j) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖reflectCoord j x - reflectCoord j y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change (reflectCoord j x i - reflectCoord j y i) ^ 2 = (x i - y i) ^ 2
    by_cases h : i = j
    · simp only [reflectCoord_apply, if_pos h]
      ring
    · simp only [reflectCoord_apply, if_neg h]
  nlinarith [norm_nonneg (reflectCoord j x - reflectCoord j y), norm_nonneg (x - y)]

/-- Exact change of squared distance under reflection of just one point. -/
theorem reflected_dist_sq (j : Fin n) (x y : EuclideanSpace ℝ (Fin n)) :
    dist x (reflectCoord j y) ^ 2 - dist x y ^ 2 = 4 * x j * y j := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · change (x j - reflectCoord j y j) ^ 2 - (x j - y j) ^ 2 = _
    simp only [reflectCoord_apply, if_true]
    ring
  · intro i _ hij
    change (x i - reflectCoord j y i) ^ 2 - (x i - y i) ^ 2 = 0
    simp only [reflectCoord_apply, if_neg hij, sub_self]
  · simp

theorem dist_le_reflected_dist (j : Fin n) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : 0 ≤ x j) (hy : 0 ≤ y j) : dist x y ≤ dist x (reflectCoord j y) := by
  have hp : 0 ≤ 4 * x j * y j := mul_nonneg (by positivity) hy
  rw [← reflected_dist_sq j x y] at hp
  have hr : 0 ≤ dist x (reflectCoord j y) := dist_nonneg
  have hd : 0 ≤ dist x y := dist_nonneg
  nlinarith

/-- The singular kernel comparison is used away from the diagonal. -/
theorem reflected_kernel_nonneg (j : Fin n) {x y : EuclideanSpace ℝ (Fin n)}
    {σ : ℝ} (hσ : 0 ≤ σ) (hx : 0 ≤ x j) (hy : 0 ≤ y j) (hne : x ≠ y) :
    0 ≤ dist x y ^ (-σ) - dist x (reflectCoord j y) ^ (-σ) := by
  exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (dist_pos.mpr hne)
    (dist_le_reflected_dist j hx hy) (neg_nonpos.mpr hσ))

theorem reflected_weight_bounds (j : Fin n) {x y : EuclideanSpace ℝ (Fin n)}
    {σ ρ : ℝ} (hσ : 0 ≤ σ) (hx : 0 ≤ x j) (hy : 0 ≤ y j)
    (hne : x ≠ y) (hρ : 0 ≤ ρ) :
    0 ≤ (dist x y ^ (-σ) - dist x (reflectCoord j y) ^ (-σ)) * ρ ∧
    (dist x y ^ (-σ) - dist x (reflectCoord j y) ^ (-σ)) * ρ ≤
      (dist x y ^ (-σ) + dist x (reflectCoord j y) ^ (-σ)) * ρ := by
  refine ⟨mul_nonneg (reflected_kernel_nonneg j hσ hx hy hne) hρ, ?_⟩
  apply mul_le_mul_of_nonneg_right _ hρ
  have hp : 0 ≤ dist x (reflectCoord j y) ^ (-σ) :=
    Real.rpow_nonneg dist_nonneg _
  linarith

end EAS
