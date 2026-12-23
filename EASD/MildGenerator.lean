import EASD.MildHeatIntegral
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
variable [NeZero n] (hk : (n : ℝ) < 2 * k)
omit [NeZero n] in
theorem freeOp_zero (Z : StateSpace n k) : freeOp n k 0 Z = Z := by
  simp [freeOp]

include hk in
theorem freeOp_gaussian_at (Z : StateSpace n k) (s : ℝ) (hs : 0 < s) (a : Pt n) :
    gaussianFlow s (shiftState Z) a = freeOp n k s (shiftState Z a) := by
  rw [← freeOp_gaussian hk _ hs]
  simp only [gaussianFlow,ite_eq_left hs,convolution_def,ContinuousLinearMap.lsmul_apply]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [shiftState_add,zero_add,sub_eq_add_neg]

def stateLap (Z : StateSpace n k) := PDE.laplacian (shiftState Z) 0

include hk in
theorem freeOp_integral {Z : StateSpace n k} (hz : ContDiff ℝ (⊤ : ℕ∞) (shiftState Z))
    (ht : 0 ≤ t) :
    freeOp n k t Z = Z + ∫ s in (0:ℝ)..t, freeOp n k s (stateLap Z) := by
  have hh := @orbit_heat_integral n t (StateSpace n k) _ (stateNormed n k)
    (state_complete n k) (freeOp n k) (freeOp_continuous hk) freeOp_zero
    (shiftState Z) ‖Z‖ (fun a => shiftState_bound a Z) (freeOp_gaussian_at hk Z) hz ht
  simp only [shiftState_zero] at hh
  exact hh

include hk in
theorem freeOp_derivative {Z : StateSpace n k} (hz : ContDiff ℝ (⊤ : ℕ∞) (shiftState Z))
    (ht : 0 < t) :
    HasDerivAt (fun s => freeOp n k s Z) (freeOp n k t (stateLap Z)) t :=
  @derivative_of_integrated t (StateSpace n k) _ (stateNormed n k) (state_complete n k)
    (fun s => freeOp n k s Z) (fun s => freeOp n k s (stateLap Z))
    (freeOp_continuous hk _) (fun _ hs => by rw [freeOp_zero]; exact freeOp_integral hk hz hs) ht

end
end EAS.Mild
#print axioms EAS.Mild.freeOp_zero
#print axioms EAS.Mild.freeOp_gaussian_at
#print axioms EAS.Mild.stateLap
#print axioms EAS.Mild.freeOp_integral
#print axioms EAS.Mild.freeOp_derivative