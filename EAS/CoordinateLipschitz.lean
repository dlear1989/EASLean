import EAS.ClassicalSpatialBounds

namespace EAS.CoordinateLipschitz

open scoped NNReal

theorem norm_le_sum_abs {d : ℕ} (v : OriginSpace d) :
    ‖v‖ ≤ ∑ i : Fin (d + 1), |v i| := by
  have hv : v = ∑ i : Fin (d + 1), EuclideanSpace.single i (v i) := by
    ext j
    simp
  calc
    _ = ‖∑ i : Fin (d + 1), EuclideanSpace.single i (v i)‖ := congrArg norm hv
    _ ≤ ∑ i : Fin (d + 1), ‖EuclideanSpace.single i (v i)‖ := norm_sum_le _ _
    _ = _ := by simp only [PiLp.norm_single, Real.norm_eq_abs]

/-- Uniform Lipschitz estimates on coordinate lines yield a global
Euclidean Lipschitz estimate. The harmless dimensional factor avoids
requiring continuity of the partial derivatives. -/
theorem of_axes {d : ℕ} {F : Type*} [PseudoMetricSpace F] {K : ℝ≥0}
    (f : OriginSpace d → F)
    (haxis : ∀ i x, LipschitzWith K (fun r => f (EAS.RegularizedAlignment.axis i x r))) :
    LipschitzWith (((d + 1 : ℕ) : ℝ≥0) * K) f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let z (s : Finset (Fin (d + 1))) : OriginSpace d :=
    WithLp.toLp 2 (fun i => if i ∈ s then y i else x i)
  have hz0 : z ∅ = x := by ext i; simp [z]
  have hzall : z Finset.univ = y := by ext i; simp [z]
  have hzinsert (s : Finset (Fin (d + 1))) (i : Fin (d + 1)) (hi : i ∉ s) :
      z (insert i s) = EAS.RegularizedAlignment.axis i (z s) (y i - x i) := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [z, EAS.RegularizedAlignment.axis, hi]
    · simp [z, EAS.RegularizedAlignment.axis, hji, Ne.symm hji]
  have hstep (s : Finset (Fin (d + 1))) (i : Fin (d + 1)) (hi : i ∉ s) :
      dist (f (z (insert i s))) (f (z s)) ≤ (K : ℝ) * |y i - x i| := by
    rw [hzinsert s i hi]
    simpa [EAS.RegularizedAlignment.axis, Real.dist_eq] using
      (haxis i (z s)).dist_le_mul (y i - x i) 0
  have hfin (s : Finset (Fin (d + 1))) :
      dist (f (z s)) (f x) ≤ (K : ℝ) * ∑ i ∈ s, |y i - x i| := by
    induction s using Finset.induction_on with
    | empty => simp only [hz0, dist_self, Finset.sum_empty, mul_zero, le_rfl]
    | @insert i s hi ih =>
      calc
        _ ≤ dist (f (z (insert i s))) (f (z s)) + dist (f (z s)) (f x) := dist_triangle _ _ _
        _ ≤ (K : ℝ) * |y i - x i| + (K : ℝ) * ∑ j ∈ s, |y j - x j| := add_le_add (hstep s i hi) ih
        _ = _ := by rw [Finset.sum_insert hi]; ring
  have hsum : (∑ i : Fin (d + 1), |y i - x i|) ≤ ((d : ℝ) + 1) * dist x y := by
    calc
      _ ≤ ∑ _i : Fin (d + 1), dist x y := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ = ‖(y - x) i‖ := by simp only [PiLp.sub_apply, Real.norm_eq_abs]
          _ ≤ ‖y - x‖ := PiLp.norm_apply_le _ _
          _ = dist x y := (dist_eq_norm y x).symm.trans (dist_comm y x)
      _ = _ := by simp
  calc
    _ = dist (f y) (f x) := dist_comm _ _
    _ ≤ (K : ℝ) * ∑ i : Fin (d + 1), |y i - x i| := by simpa only [hzall] using hfin Finset.univ
    _ ≤ (K : ℝ) * (((d : ℝ) + 1) * dist x y) := mul_le_mul_of_nonneg_left hsum K.coe_nonneg
    _ = _ := by push_cast; ring

/-- Componentwise Lipschitz bounds control the vector Euclidean norm. -/
theorem of_components {d : ℕ} {K : ℝ≥0} (f : OriginSpace d → OriginSpace d)
    (hc : ∀ i, LipschitzWith K (fun x => (f x) i)) :
    LipschitzWith (((d + 1 : ℕ) : ℝ≥0) * K) f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ = ‖f x - f y‖ := dist_eq_norm _ _
    _ ≤ ∑ i : Fin (d + 1), |(f x - f y) i| := norm_le_sum_abs _
    _ ≤ ∑ _i : Fin (d + 1), (K : ℝ) * dist x y := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [PiLp.sub_apply, Real.dist_eq] using (hc i).dist_le_mul x y
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast]; ring

end EAS.CoordinateLipschitz

#print axioms EAS.CoordinateLipschitz.of_axes
