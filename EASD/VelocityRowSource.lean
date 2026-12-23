import EASD.VelocityRowNorm

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

def velocityRowSource (U F : VelocitySpace n (k+1) (Point n)) (p : VelocityIndex n k) :=
  velocityRow p.2 (F.val.2 p.1 - vectorWeakTransportRemainder hk0 hk p.1 U U)

omit [NeZero n] in
theorem velocityWord_le (U : VelocitySpace n (k+1) (Point n)) (a : Fin (k+1) → Fin n) :
    ‖U.val.2 a‖ ≤ topWordEnergy U := by
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (s := Finset.univ) (fun b _ => sq_nonneg ‖U.val.2 b‖) (Finset.mem_univ a)

include hk0 hk in
theorem velocity_source_work :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U F : VelocitySpace n (k+1) (Point n),
    (∑ p : VelocityIndex n k, ‖velocityRowSource hk0 hk U F p‖ *
      ‖velocityRow p.2 (U.val.2 p.1)‖) ≤
    ((n : ℝ) * Fintype.card (Fin (k+1) → Fin n) * topWordEnergy F +
      C * weakJacobianSize hk U * topWordEnergy U) * topWordEnergy U := by
  obtain ⟨K,hK,hb⟩ := weak_velocity_commutator_energy hk0 hk
  refine ⟨n*K, by positivity, fun U F => ?_⟩
  let R := fun a => vectorWeakTransportRemainder hk0 hk a U U
  have hn : 0 ≤ topWordEnergy U := Real.sqrt_nonneg _
  calc
    _ ≤ ∑ p : VelocityIndex n k, (topWordEnergy F + ‖R p.1‖) * topWordEnergy U := by
      apply Finset.sum_le_sum
      intro p _
      refine mul_le_mul ?_ ((velocityRow_le _ _).trans (velocityWord_le U _))
        (norm_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      exact (velocityRow_le _ _).trans ((norm_sub_le _ _).trans
        (add_le_add_left (velocityWord_le F _) _))
    _ = ((n : ℝ) * Fintype.card (Fin (k+1) → Fin n) * topWordEnergy F +
        n * ∑ a, ‖R a‖) * topWordEnergy U := by
      rw [← Finset.sum_mul, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib]
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (hb U) (Nat.cast_nonneg (α := ℝ) n)
      apply mul_le_mul_of_nonneg_right _ hn
      apply add_le_add_right
      simpa only [mul_assoc, R] using hh

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.velocityWord_le
#print axioms EAS.HomogeneousEmbedding.velocity_source_work
