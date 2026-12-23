import EASD.StrongAdjointRows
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


open SobolevSpace.VectorValued
variable (μ : Mollifier n) {ε : ℝ} (he : 0 < ε)

def transportPair (A : Fin n → W^{1,∞}(ℝ^n)) (u : Row2 n) (φ : Test n) :=
  ∑ j : Fin n, (rowTest (iteratedPartialDerivTest [j] φ) ((A j).val (baseIndex n 1) • u)
    + rowTest φ ((A j).val (singleDerivIndex n j) • u))

def smoothTransport (μ : Mollifier n) {ε : ℝ} (he : 0 < ε)
    (A : Fin n → W^{1,∞}(ℝ^n)) (u : Row2 n) :=
  rowDrift A (mollifierH1CLM μ he u) +
    ∑ j : Fin n, mollifierTransportCommutatorCLM μ he (A j) j u

theorem smoothTransport_pair (A : Fin n → W^{1,∞}(ℝ^n)) (u : Row2 n) (φ : Test n) :
    rowTest φ (smoothTransport μ he A u) = transportPair A u (adjTest μ he φ) := by
  unfold smoothTransport rowDrift transportPair
  rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hh : (mollifierH1CLM μ he u).val (singleDerivIndex n j) =
      mollifierDerivativeRowCLM μ he j u := mollifierH1CLM_derivative μ he u j
  rw [hh,mollifierTransportCommutatorCLM_apply,← add_assoc,← add_sub_assoc,
    neg_add_cancel,zero_sub,map_add,map_neg,rowTest_deriv,neg_neg,rowTest_smooth]

end
end EAS.Mild
#print axioms EAS.Mild.smoothTransport_pair

