import EASD.StrongDensityTime
import EASD.MildDerivativePath
import EASD.NearRepresentatives
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {σ δ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ)
    {u : Path (StateSpace n (k+1)) T} {v : Path (StateSpace n (k+1)) T}

variable {Z : StateSpace n (k+1)} {hk : (n : ℝ) < 2 * k} {hs : 0 < σ} {hd : σ < n}
  {μ : Mollifier n} (b : TimedFamily hk hs hd μ Z)

variable {b : TimedFamily hk hs hd μ Z} (p : LocalExtraction b)

variable {p : LocalExtraction b} (w : BoundedLimit p)
open scoped NNReal
open SobolevSpace.VectorValued
variable (hk0 : 0 < k) (hm : (n : ℝ) < 2 * k)

omit [NeZero n] in
theorem vProject_eq (i : Fin n) (v : HeatLp n 2 (Pt n)) : vProject i v = velocityRow i v := by
  apply wholeSpaceL2Equiv.injective
  rw [velocityRow,LinearIsometryEquiv.apply_symm_apply]
  exact Lp.ext ((wholeSpaceL2Equiv_ae _).trans (toDomain_ae _))

theorem adv_pair (U : VField n k) (p : VelocityIndex n k) (φ : Test n) :
    (-1:ℝ)^(k+1) * advTest hm U p.2 (iteratedPartialDerivTest (List.ofFn p.1) φ) =
    -transportPair (densityVelocityCoefficients hm U) (velocityRow p.2 (U.val.2 p.1)) φ +
    testPairing 2 φ ((EuclideanSpace.proj p.2 : Pt n →L[ℝ] ℝ).compLp
      (vectorWeakTransportRemainder hk0 hm p.1 U U)) := by
  let V := mapHomogeneous (EuclideanSpace.proj p.2) U
  have he : wholeSpaceRowCLM 2 (velocityRow p.2 (U.val.2 p.1)) = homogeneousTopWordCLM p.1 V := by
    rw [wholeSpaceRowCLM_eq_equiv,velocityRow,LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [vectorWeakTransportRemainder_test hk0 hm,transportPair,← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib,advTest,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [row_mul_pair,he,densityVelocityCoefficients_deriv,densityVelocityCoefficients_base,
    weakTransportTestCLM, add_apply, smul_apply,ContinuousLinearMap.bilinearComp_apply,
    smul_eq_mul,V]
  have hbase (X : VelocitySpace n (k+1) ℝ) : homogeneousBaseVolumeCLM X = X.val.1 := rfl
  simp only [hbase]
  ring!

theorem velocity_pair (U F : VField n k) (p : VelocityIndex n k) (φ : Test n) :
    transportPair (densityVelocityCoefficients hm U) (velocityRow p.2 (U.val.2 p.1)) φ +
      rowTest φ (velocityRowSource hk0 hm U F p) =
    (-1:ℝ)^(k+1) * (-advTest hm U p.2 (iteratedPartialDerivTest (List.ofFn p.1) φ) +
      baseTestU F p.2 (iteratedPartialDerivTest (List.ofFn p.1) φ)) := by
  rw [mul_add,mul_neg,adv_pair hk0 hm,baseTestU,velocity_test_word F p,← mul_assoc,← mul_pow,
    rowTest_volume,velocityRowSource,velocityRow_sub,map_sub]
  norm_num
  ring

end
end EAS.Mild
#print axioms EAS.Mild.vProject_eq
#print axioms EAS.Mild.adv_pair
#print axioms EAS.Mild.velocity_pair

