import EASD.MildLinearDuhamel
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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]


attribute [local instance] stateNormed
variable [NeZero n] (hk : (n : ℝ) < 2 * k)
include hk in
theorem freeOp_joint :
    Continuous fun q : ℝ × StateSpace n k => freeOp n k q.1 q.2 :=
  @joint_contract (StateSpace n k) _ (stateNormed n k)
    (freeOp n k) (freeOp_continuous hk) (freeOp_bound hk)

include hk in
theorem heat_duhamel_deriv {v : ℝ → StateSpace n k} (hv : Continuous v)
    (hs : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (shiftState (v s)))
    (hw : Continuous fun s => stateLap (v s)) {ε : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun r => ∫ s in (0:ℝ)..r, freeOp n k (ε * (r-s)) (v s))
      (v t + ∫ s in (0:ℝ)..t, ε • freeOp n k (ε * (t-s)) (stateLap (v s))) t :=
  @linear_duhamel t (StateSpace n k) _ (stateNormed n k) (state_complete n k)
    (freeOp n k) (freeOp_joint hk) freeOp_zero v _ hv hw
    (fun s _ hr => freeOp_derivative hk (hs s) hr) ε hε ht

end
end EAS.Mild
#print axioms EAS.Mild.freeOp_joint
#print axioms EAS.Mild.heat_duhamel_deriv