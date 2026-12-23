import EASD.VelocityAlignmentSplit
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

open SobolevSpace.VectorValued

omit [NeZero n] in
theorem test_word_commute (a : List (Fin n)) (i : Fin n) (φ : Test n) :
    iteratedPartialDerivTest [i] (iteratedPartialDerivTest a φ) =
    iteratedPartialDerivTest a (iteratedPartialDerivTest [i] φ) := by
  ext x
  exact (congrFun (smooth_gradient_word_eq φ.toFun φ.contDiff i a) x).symm

omit [NeZero n] in
theorem velocity_laplace_test (W : W^{2,2}(ℝ^n)) (φ : Test n) :
    testPairing 2 φ (wholeSpaceL2Equiv (wkpLaplacianCLM W)) =
    ∑ i : Fin n, testPairing 2 (iteratedPartialDerivTest [i,i] φ)
      (wholeSpaceL2Equiv (wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) W))) := by
  rw [wkpLaplacianCLM_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := sobolev_word_test_identity W [i,i] (by simp) φ
  simp only [sobolevWordVolumeCLM, ContinuousLinearMap.comp_apply, wordCoordinateCLM_of_le [] (by simp),
    wordCoordinateCLM_of_le [i,i] (by simp : [i,i].length ≤ 2), wholeSpaceRowCLM_eq_equiv, List.length_cons,
    List.length_nil, wkpCoordinateCLM_apply, derivIndexOfList_nil] at h
  norm_num at h
  exact h.symm

omit [NeZero n] in
theorem velocity_test_word (U : VField n k) (p : VelocityIndex n k) (φ : Test n) :
    testPairing ∞ (iteratedPartialDerivTest (List.ofFn p.1) φ)
      (mapHomogeneous (EuclideanSpace.proj p.2) U).val.1 =
    (-1:ℝ)^(k+1) * testPairing 2 φ (wholeSpaceL2Equiv (velocityRow p.2 (U.val.2 p.1))) := by
  have h := (mem_graph _).mp (mapHomogeneous (EuclideanSpace.proj p.2) U).property p.1 φ
  rw [velocityRow, LinearIsometryEquiv.apply_symm_apply]
  exact sub_eq_zero.mp h

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.test_word_commute
#print axioms EAS.HomogeneousEmbedding.velocity_laplace_test
#print axioms EAS.HomogeneousEmbedding.velocity_test_word
