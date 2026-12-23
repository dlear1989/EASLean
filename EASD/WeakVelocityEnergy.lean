import EASD.VectorWeakTransport
import EASD.DensityDivergenceData

open MeasureTheory
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The manuscript's full weak velocity commutator estimate, summed over
all ordered top derivative words, in norms of the original weak data only.
Each summand is identified distributionally by vectorWeakTransportRemainder_test.
Ordered words retain finite repetitions of unordered multiindices. -/
theorem weak_velocity_commutator_energy {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ U : EAS.MixedSobolev.VelocitySpace n (k + 1) (Point n),
      (∑ a : Fin (k + 1) → Fin n, ‖vectorWeakTransportRemainder hk0 hk a U U‖) ≤
        C * weakJacobianSize hk U * EAS.MixedSobolev.topWordEnergy U := by
  obtain ⟨K, hK, hbound⟩ := vectorWeakTransportRemainder_bound (n := n) hk0 hk
  refine ⟨(Fintype.card (Fin (k + 1) → Fin n) : ℝ) * (2 * K), by positivity, fun U => ?_⟩
  have ht (a : Fin (k + 1) → Fin n) : ‖U.val.2 a‖ ≤ EAS.MixedSobolev.topWordEnergy U := by
    change ‖U.val.2 a‖ ≤ Real.sqrt (∑ b : Fin (k + 1) → Fin n, ‖U.val.2 b‖ ^ 2)
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (s := Finset.univ) (fun b _ => sq_nonneg ‖U.val.2 b‖) (Finset.mem_univ a)
  have he (a : Fin (k + 1) → Fin n) := hbound U U
    (weakJacobianSize hk U) (weakJacobianSize hk U)
    (EAS.MixedSobolev.topWordEnergy U) (EAS.MixedSobolev.topWordEnergy U)
    (weakJacobianSize_nonneg hk U) (weakJacobianSize_nonneg hk U)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ht ht
    (fun i b => weakJacobianSize_coordinate hk U b i)
    (fun l j => weakJacobianSize_coordinate hk U j l) a
  calc
    _ ≤ ∑ _a : Fin (k + 1) → Fin n,
        K * (weakJacobianSize hk U * EAS.MixedSobolev.topWordEnergy U +
          weakJacobianSize hk U * EAS.MixedSobolev.topWordEnergy U) :=
      Finset.sum_le_sum (fun a _ => he a)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.weak_velocity_commutator_energy
