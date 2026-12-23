import EASD.DensityCommutatorVector
import EASD.SobolevMollification

open MeasureTheory SobolevSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

set_option maxHeartbeats 800000 in
/-- The manuscript density commutator estimate, summed over all derivative
orders through m, for the actual compatible density and homogeneous velocity
data spaces. Ordered words retain finite repetitions of multiindices. -/
theorem density_commutator_data_estimate {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : DensitySpace n (k+1)) (U : VelocitySpace n (k+2) (Point n)),
      ∃ W : JetIndex n (k+1) → Lp ℝ 2 (volume : Measure (Point n)),
        (∀ (a : JetIndex n (k+1)) (φ : Test n), testPairing 2 φ (W a) = ∑ j : Fin n,
          densityTransportClasses (mapHomogeneous (EuclideanSpace.proj j) U).val.1
            (homogeneousGradientBaseCLM (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) j
              (mapHomogeneous (EuclideanSpace.proj j) U)) (densityHGraphCLM R) (jetWord a) j φ) ∧
        (∑ a : JetIndex n (k+1), ‖W a‖) ≤
          C * (weakJacobianSize (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U * ‖R.val.1‖ +
            densityGradientSize hk (densityHGraphCLM R) * topWordEnergy U) := by
  classical
  have hm : (n : ℝ) < 2 * (k+1 : ℕ) := by push_cast; linarith
  obtain ⟨K, hK, hb⟩ := density_commutator_vector_estimate (n := n) hk
  refine ⟨(Fintype.card (JetIndex n (k+1)) : ℝ) * K,
    mul_nonneg (Nat.cast_nonneg _) hK, fun R U => ?_⟩
  have he (a : JetIndex n (k+1)) := hb U (densityHGraphCLM R) (jetWord a)
    (by simpa only [jetWord, List.length_ofFn] using Nat.le_of_lt_succ a.1.isLt)
  choose W hw hn using he
  refine ⟨W, hw, ?_⟩
  calc
    (∑ a : JetIndex n (k+1), ‖W a‖) ≤ ∑ _a : JetIndex n (k+1),
        K * (weakJacobianSize hm U * ‖R.val.1‖ + densityGradientSize hk (densityHGraphCLM R) * topWordEnergy U) :=
      Finset.sum_le_sum (fun a _ => by simpa only [norm_densityHGraph] using hn a)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_commutator_data_estimate
