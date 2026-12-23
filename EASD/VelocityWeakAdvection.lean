import EASD.VelocityWeakDiffusion
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

open SobolevSpace.VectorValued

def advTest (U : VField n k) (l : Fin n) (φ : Test n) :=
  ∑ j : Fin n, testedProductCLM ∞ ∞ ∞ φ
    (mapHomogeneous (EuclideanSpace.proj j) U).val.1
    (homogeneousGradientBaseCLM hk j (mapHomogeneous (EuclideanSpace.proj l) U))

def advRow (U : VField n k) (W : W^{2,2}(ℝ^n)) :=
  ∑ j : Fin n, (densityVelocityCoefficients hk U j).val (baseIndex n 1) •
    (lowerOrderCLM (by norm_num : 1 ≤ 2) W).val (singleDerivIndex n j)

set_option maxHeartbeats 850000 in
theorem advRow_test (U : VField n k) (W : W^{2,2}(ℝ^n)) (p : VelocityIndex n k)
    (hb : velocityRow p.2 (U.val.2 p.1) =
      wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) W)) (φ : Test n) :
    (-1:ℝ)^(k+1) * advTest hk U p.2 (iteratedPartialDerivTest (List.ofFn p.1) φ) =
    testPairing 2 φ (wholeSpaceL2Equiv (advRow hk U W)) +
    testPairing 2 φ ((EuclideanSpace.proj p.2 : Point n →L[ℝ] ℝ).compLp
      (vectorWeakTransportRemainder hk0 hk p.1 U U)) := by
  let Z := lowerOrderCLM (by norm_num : 1 ≤ 2) W
  let V := mapHomogeneous (EuclideanSpace.proj p.2) U
  have he : wholeSpaceRowCLM 2 (Z.val (baseIndex n 1)) = homogeneousTopWordCLM p.1 V := by
    rw [wholeSpaceRowCLM_eq_equiv]
    change wholeSpaceL2Equiv (wkpBaseCoordinateCLM Z) = _
    rw [← hb, velocityRow, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [vectorWeakTransportRemainder_test hk0 hk, ← wholeSpaceRowCLM_eq_equiv, advRow,
    map_sum, map_sum, ← Finset.sum_add_distrib, advTest, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj := density_transport_weak_identity (densityVelocityCoefficients hk U j) Z j φ
  simp_rw [domain_tested_product_pullback, he, densityVelocityCoefficients_deriv,
    densityVelocityCoefficients_base] at hj
  rw [density_pairing_pullback, domain_tested_product_pullback, densityVelocityCoefficients_base, hj]
  simp only [weakTransportTestCLM, add_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, smul_eq_mul, V]
  have hbase (X : VelocitySpace n (k+1) ℝ) : homogeneousBaseVolumeCLM X = X.val.1 := rfl
  simp only [hbase]
  ring!

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.advRow_test
