import EASD.AlignmentNearGraph

open MeasureTheory EAS.MixedSobolev SobolevSpace.Approximation SobolevSpace
open scoped ENNReal Sobolev
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

open SobolevSpace.GraphSpace
theorem shiftedProduct_ae (G D : VelocitySpace n k ℝ) (y z : Point n) :
    ((homogeneousProductCLM hk0 hk (standardMollifier n) (shiftGraph y G) (shiftGraph z D)).val.1 :
      Point n → ℝ) =ᵐ[volume] fun x => G.val.1 (x+y) * D.val.1 (x+z) := by
  have he (V : VelocitySpace n k ℝ) (v : Point n) :
      ((shiftGraph v V).val.1 : Point n → ℝ) =ᵐ[volume] fun x => V.val.1 (x+v) :=
    Lp.coeFn_compMeasurePreserving V.val.1 (measurePreserving_add_right volume v)
  rw [homogeneousProductCLM_eq]
  exact (homogeneousProductAmbient_base_ae hk0 (shiftGraph y G) (shiftGraph z D)).trans
    ((he G y).mul (he D z))

set_option maxHeartbeats 800000 in
theorem shiftedGradientDensity_ae (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) (y z : Point n) :
    ((shiftedGradientDensity hk0 hk U R i j y z).val.1 : Point n → ℝ) =ᵐ[volume]
      fun x => homogeneousGradientBaseCLM hk i (mapHomogeneous (EuclideanSpace.proj j) U) (x+y) *
        baseRepresentative R (x+z) := by
  let G := homogeneousGradientCLM hk i (mapHomogeneous (EuclideanSpace.proj j) U)
  let D := densityHomogeneousGraph R (densityBoundedClass hk R) (densityBoundedClass_ae hk R)
  have hm : MeasurePreserving (fun x : Point n => x+z) volume volume :=
    measurePreserving_add_right volume z
  have hr := hm.quasiMeasurePreserving.ae (densityBoundedClass_ae hk R)
  have he := shiftedProduct_ae hk0 hk G D y z
  have hG : G.val.1 = homogeneousGradientBaseCLM hk i
      (mapHomogeneous (EuclideanSpace.proj j) U) := homogeneousGradientCLM_base _ _ _
  have hD : D.val.1 = densityBoundedClass hk R := rfl
  rw [hG,hD] at he
  apply he.trans
  filter_upwards [hr] with x hx
  exact congrArg (fun r : ℝ => homogeneousGradientBaseCLM hk i
    (mapHomogeneous (EuclideanSpace.proj j) U) (x+y) * r) hx.symm

def nearTestIntegral (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) (w : Point n → ℝ) (y : Point n × ℝ → Point n) (φ : Test n) :=
  ∫ p, w p.1 • (∫ x, φ x • (homogeneousGradientBaseCLM hk i
    (mapHomogeneous (EuclideanSpace.proj j) U) (x+y p) * baseRepresentative R (x + -p.1)))
      ∂segmentVolume n

def nearBaseTest (k : ℕ) (φ : Test n) : VelocitySpace n k ℝ →L[ℝ] ℝ :=
  (testPairing ∞ φ).comp homogeneousBaseVolumeCLM

set_option maxHeartbeats 800000 in
theorem nearGraphAverage_test (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) {w : Point n → ℝ} {y : Point n × ℝ → Point n} (φ : Test n)
    (hw : Integrable w) (hy : Continuous y) :
    nearBaseTest k φ (nearGraphAverage hk0 hk U R i j w y) =
      nearTestIntegral hk U R i j w y φ := by
  unfold nearGraphAverage nearTestIntegral
  rw [← (nearBaseTest k φ).integral_comp_comm (nearGraphProduct_integrable hk0 hk U R i j hw hy)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  dsimp only
  rw [map_smul]
  congr 1
  change testPairing ∞ φ (shiftedGradientDensity hk0 hk U R i j (y p) (-p.1)).val.1 = _
  rw [testPairing_apply]
  apply integral_congr_ae
  filter_upwards [shiftedGradientDensity_ae hk0 hk U R i j (y p) (-p.1)] with x hx
  exact congrArg (fun t : ℝ => φ x • t) hx

theorem nearGradientGraph_test {σ : ℝ} (hs : 0 ≤ σ) (hd : σ < n)
    (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n)) (i j : Fin n) (φ : Test n) :
    nearBaseTest k φ (nearGradientGraph hk0 hk σ U R i j) =
      -(∑ l : Fin n, nearTestIntegral hk U R l j (weightedPartial σ i l)
        (fun p => -(p.2 • p.1)) φ) - nearTestIntegral hk U R i j (smoothNear σ) (fun _ => 0) φ := by
  unfold nearGradientGraph
  rw [map_sub, map_neg, map_sum,
    nearGraphAverage_test hk0 hk U R i j φ (smoothNear_integrable hs hd).1 continuous_const]
  congr 2
  exact Finset.sum_congr rfl fun l _ =>
    nearGraphAverage_test hk0 hk U R l j φ (weightedPartial_integrable hs hd i l)
      (continuous_snd.smul continuous_fst).neg

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.shiftedGradientDensity_ae
#print axioms EAS.HomogeneousInterpolation.nearGraphAverage_test
#print axioms EAS.HomogeneousInterpolation.nearGradientGraph_test

#print axioms EAS.HomogeneousInterpolation.shiftedProduct_ae
