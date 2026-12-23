import EASD.DensityTransportWeakIdentity
import EASD.RegularizedDensityRows

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Weak pairings commute with identity pullback to whole-space volume. -/
theorem density_pairing_pullback {n : ℕ} (u : DerivLp n 2 Set.univ) (φ : Test n) :
    testPairing 2 φ (wholeSpaceRowCLM 2 u) = testPairingOn 2 (domainMeasure n Set.univ) φ u := by
  rw [testPairing_apply, testPairingOn_apply]
  simp only [domainMeasure, Measure.restrict_univ]
  apply integral_congr_ae
  filter_upwards [wholeSpaceRowCLM_ae 2 u] with x hx
  rw [hx]

/-- Transport of the ACTUAL derivative row extracted from the density. -/
def regularizedDensityTransport {n m : ℕ} (A : Fin n → W^{1,∞}(ℝ^n))
    (R : W^{m+2,2}(ℝ^n)) (a : JetIndex n m) : Lp ℝ 2 (volume : Measure (Point n)) :=
  wholeSpaceRowCLM 2 (∑ j : Fin n, (A j).val (baseIndex n 1) •
    (lowerOrderCLM (by norm_num : 1 ≤ 2) (regularizedDensityRowCLM a R)).val (singleDerivIndex n j))

/-- Integration by parts identifies htransport of the differentiated PDE
with the true transport of the extracted density row. No such identity is assumed. -/
theorem regularizedDensityTransport_test {n m : ℕ} (A : Fin n → W^{1,∞}(ℝ^n))
    (R : W^{m+2,2}(ℝ^n)) (a : JetIndex n m) (φ : Test n) :
    testPairing 2 φ (regularizedDensityTransport A R a) =
      -(∑ j : Fin n, testedProductCLM ∞ 2 2 φ
        (wholeSpaceRowCLM ∞ ((A j).val (singleDerivIndex n j)))
        (sobolevWordVolumeCLM (jetWord a) (lowerOrderCLM (by omega : m ≤ m+2) R))) -
      ∑ j : Fin n, testedProductCLM ∞ 2 2 (VectorValued.iteratedPartialDerivTest [j] φ)
        (wholeSpaceRowCLM ∞ ((A j).val (baseIndex n 1)))
        (sobolevWordVolumeCLM (jetWord a) (lowerOrderCLM (by omega : m ≤ m+2) R)) := by
  let Z := lowerOrderCLM (by norm_num : 1 ≤ 2) (regularizedDensityRowCLM a R)
  have hb : wholeSpaceRowCLM 2 (Z.val (baseIndex n 1)) =
      sobolevWordVolumeCLM (jetWord a) (lowerOrderCLM (by omega : m ≤ m+2) R) :=
    congrArg (wholeSpaceRowCLM 2) (regularizedDensityRow_base a R)
  have hj (j : Fin n) := density_transport_weak_identity (A j) Z j φ
  simp_rw [domain_tested_product_pullback, hb] at hj
  change testPairing 2 φ (wholeSpaceRowCLM 2 (∑ j : Fin n,
    (A j).val (baseIndex n 1) • Z.val (singleDerivIndex n j))) = _
  rw [map_sum, map_sum]
  simp_rw [density_pairing_pullback, domain_tested_product_pullback, hj]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_pairing_pullback
#print axioms EAS.HomogeneousEmbedding.regularizedDensityTransport_test
