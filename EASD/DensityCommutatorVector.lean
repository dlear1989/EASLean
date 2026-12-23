import EASD.DensityCommutatorScalar
import EASD.VectorHomogeneousInterpolation

open MeasureTheory SobolevSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Component projection contracts the actual quadratic top-word energy. -/
theorem topWordEnergy_projection_le {n m : ℕ} (U : VelocitySpace n m (Point n)) (j : Fin n) :
    topWordEnergy (mapHomogeneous (EuclideanSpace.proj j) U) ≤ topWordEnergy U := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro a _
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (mapHomogeneous_top_norm (EuclideanSpace.proj j) U a).trans
    (mul_le_of_le_one_left (norm_nonneg _) (euclidean_projection_norm_le_one j))

/-- A component gradient sum is dominated by the full finite-coordinate Jacobian norm. -/
theorem gradient_projection_sum_le {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (U : VelocitySpace n (m+1) (Point n)) (j : Fin n) :
    (∑ i : Fin n, ‖homogeneousGradientBaseCLM hm i (mapHomogeneous (EuclideanSpace.proj j) U)‖) ≤
      weakJacobianSize hm U := by
  exact Finset.sum_le_sum (fun i _ => Finset.single_le_sum (s := Finset.univ)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j))

/-- Complete spatial transport commutator for an arbitrary weak Hm density
and the ORIGINAL vector velocity in LInfinity intersect homogeneous H(m+1).
All directions are summed, with no velocity L2 or extra density derivative. -/
theorem density_commutator_vector_estimate {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VelocitySpace n (k+2) (Point n)) (R : W^{k+1,2}(ℝ^n))
      (α : List (Fin n)), α.length ≤ k+1 →
      ∃ W : Lp ℝ 2 (volume : Measure (Point n)),
        (∀ φ : Test n, testPairing 2 φ W = ∑ j : Fin n,
          densityTransportClasses (mapHomogeneous (EuclideanSpace.proj j) U).val.1
            (homogeneousGradientBaseCLM (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) j
              (mapHomogeneous (EuclideanSpace.proj j) U)) R α j φ) ∧
        ‖W‖ ≤ C * (weakJacobianSize (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U * ‖R‖ +
          densityGradientSize hk R * topWordEnergy U) := by
  classical
  have hm : (n : ℝ) < 2 * (k+1 : ℕ) := by push_cast; linarith
  obtain ⟨K, hK, hb⟩ := density_commutator_scalar_estimate (n := n) hk
  refine ⟨n * K, mul_nonneg (Nat.cast_nonneg n) hK, fun U R α hα => ?_⟩
  have he (j : Fin n) := hb (mapHomogeneous (EuclideanSpace.proj j) U) R α hα j
  choose W hw hn using he
  refine ⟨∑ j, W j, ?_, ?_⟩
  · intro φ
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => hw j φ)
  · have hG : 0 ≤ densityGradientSize hk R := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have ht (j : Fin n) : ‖W j‖ ≤ K * (weakJacobianSize hm U * ‖R‖ + densityGradientSize hk R * topWordEnergy U) := by
      apply (hn j).trans
      apply mul_le_mul_of_nonneg_left _ hK
      exact add_le_add (mul_le_mul_of_nonneg_right (gradient_projection_sum_le hm U j) (norm_nonneg R))
        (mul_le_mul_of_nonneg_left (topWordEnergy_projection_le U j) hG)
    calc
      ‖∑ j, W j‖ ≤ ∑ j, ‖W j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, K * (weakJacobianSize hm U * ‖R‖ + densityGradientSize hk R * topWordEnergy U) :=
        Finset.sum_le_sum (fun j _ => ht j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.topWordEnergy_projection_le
#print axioms EAS.HomogeneousEmbedding.gradient_projection_sum_le
#print axioms EAS.HomogeneousEmbedding.density_commutator_vector_estimate
