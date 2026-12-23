import EASD.MildDensityPhysical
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
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}
variable {σ δ : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ) {v : Path (StateSpace n k) T}

include hk in
theorem freeOp_partial (hz : ContDiff ℝ (⊤ : ℕ∞) (shiftState Z))
    (α : List (Fin n)) (r : ℝ) :
    freeOp n k r (iteratedPartialDeriv α (shiftState Z) 0) =
      iteratedPartialDeriv α (shiftState (freeOp n k r Z)) 0 := by
  have he : shiftState (freeOp n k r Z) = freeOp n k r ∘ shiftState Z :=
    funext (freeOp_shift hk Z r)
  have hh := @map_partials n (StateSpace n k) (StateSpace n k) _ (stateNormed n k)
    _ (stateNormed n k) (freeOp n k r) (shiftState Z) hz α
  rw [he]
  exact (congrFun hh 0).symm

include hk in
theorem freeOp_path_partial (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (s : Icc (0:ℝ) T) (α : List (Fin n)) (r : ℝ) :
    freeOp n k r (derivativePath u α s) =
      iteratedPartialDeriv α (shiftState (freeOp n k r (u s))) 0 :=
  (congrArg (freeOp n k r) (derivativePath_apply hu α s)).trans
    (freeOp_partial hk (smooth_at_time hu s) α r)

end
end EAS.Mild
#print axioms EAS.Mild.freeOp_partial
#print axioms EAS.Mild.freeOp_path_partial