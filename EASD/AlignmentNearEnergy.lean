import EASD.AlignmentVectorLift

open MeasureTheory EAS.MixedSobolev SobolevSpace.Approximation SobolevSpace
open scoped ENNReal Sobolev
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)


omit [NeZero n] in
theorem nearConstant_nonneg (σ : ℝ) (i : Fin n) : 0 ≤ nearConstant σ i := by
  unfold nearConstant
  exact add_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)

theorem nearDataRate_nonneg (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n)) :
    0 ≤ nearDataRate hk U R :=
  add_nonneg (mul_nonneg (weakJacobianSize_nonneg hk U) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

omit [NeZero n] in
theorem topWordEnergy_le_uniform (U : VelocitySpace n k (Point n)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ a, ‖U.val.2 a‖ ≤ B) :
    topWordEnergy U ≤ Real.sqrt (Fintype.card (Fin k → Fin n) : ℝ) * B := by
  unfold topWordEnergy
  apply (Real.sqrt_le_sqrt (Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2))).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]

include hk0 in
/-- The order k+1 estimate for the near force, conditional only on the
first-order distributional representation for the given bounded field f. -/
theorem near_energy_of_test {σ : ℝ} (hs : 0 < σ) (hd : σ < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
      (f : Lp (Point n) ∞ (volume : Measure (Point n))),
      (∀ j, NearGradientIdentity hk σ U R j
        ((EuclideanSpace.proj j : Point n →L[ℝ] ℝ).compLp f)) →
      ∃ V : VelocitySpace n (k+1) (Point n), V.val.1 = f ∧
        topWordEnergy V ≤ C * nearDataRate hk U R := by
  obtain ⟨K,hK,hb⟩ := nearForceRow_bound hk0 hk hs.le hd
  let M := ∑ i : Fin n, nearConstant σ i
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => nearConstant_nonneg _ _
  have hk' : 0 ≤ K := zero_le_one.trans hK
  let N := Real.sqrt (Fintype.card (Fin (k+1) → Fin n) : ℝ)
  have hn : 0 ≤ N := Real.sqrt_nonneg _
  refine ⟨N * (n * (M * K)), by positivity, fun U R f ht => ?_⟩
  choose S hS hT using fun j => nearForce_exists_of_test hk0 hk hs.le hd U R j _ (ht j)
  refine ⟨assembleAxes S, assembleAxes_base f S hS, ?_⟩
  have hr := nearDataRate_nonneg hk U R
  have hi (i : Fin n) : nearConstant σ i ≤ M :=
    Finset.single_le_sum (s := Finset.univ) (fun j _ => nearConstant_nonneg σ j) (Finset.mem_univ i)
  have hrow (a : Fin (k+1) → Fin n) :
      ‖(assembleAxes S).val.2 a‖ ≤ n * (M * (K * nearDataRate hk U R)) := by
    apply (assembleAxes_top S a).trans
    calc
      _ ≤ ∑ _j : Fin n, M * (K * nearDataRate hk U R) := by
        apply Finset.sum_le_sum
        intro j _
        rw [hT j a]
        exact (hb U R (a 0) j (Fin.tail a)).trans
          (mul_le_mul_of_nonneg_right (hi _) (mul_nonneg hk' hr))
      _ = _ := by simp
  exact (topWordEnergy_le_uniform _ (by positivity) hrow).trans_eq (by unfold N; ring)

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.nearConstant_nonneg
#print axioms EAS.HomogeneousInterpolation.nearDataRate_nonneg
#print axioms EAS.HomogeneousInterpolation.topWordEnergy_le_uniform
#print axioms EAS.HomogeneousInterpolation.near_energy_of_test
