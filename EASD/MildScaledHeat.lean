import EASD.MildForcedHeat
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

omit [NeZero n] in
theorem stateLap_add (hz : ContDiff ℝ (⊤ : ℕ∞) (shiftState Z))
    (hw : ContDiff ℝ (⊤ : ℕ∞) (shiftState W)) :
    stateLap (Z+W) = stateLap Z + stateLap W := by
  have he : shiftState (Z+W) = shiftState Z + shiftState W :=
    funext fun a => map_add (stateTranslation n k a) Z W
  unfold stateLap PDE.laplacian
  rw [he,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => congrFun
    (iteratedPartialDeriv_add_of_contDiff [i,i] (hz.of_le (by simp)) (hw.of_le (by simp))) 0

omit [NeZero n] in
theorem map_orbit {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {f : Pt n → X}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (L ∘ f) :=
  L.contDiff.comp hf

omit [NeZero n] in
theorem scale_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℝ → X) (v : X) (ε t : ℝ) (hd : HasDerivAt f v (ε*t)) :
    HasDerivAt (fun r => f (ε*r)) (ε • v) t := by
  have hu : HasDerivAt (fun r => ε*r) ε t := by
    simpa using (hasDerivAt_id' t).const_mul ε
  exact hd.scomp t hu

include hk in
theorem freeOp_orbit (hz : ContDiff ℝ (⊤ : ℕ∞) (shiftState Z)) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftState (freeOp n k r Z)) := by
  have he : shiftState (freeOp n k r Z) = freeOp n k r ∘ shiftState Z :=
    funext (freeOp_shift hk Z r)
  rw [he]
  exact @map_orbit n (StateSpace n k) (StateSpace n k) _ (stateNormed n k)
    _ (stateNormed n k) (freeOp n k r) (shiftState Z) hz

include hk in
theorem freeOp_lap (hz : ContDiff ℝ (⊤ : ℕ∞) (shiftState Z)) (r : ℝ) :
    stateLap (freeOp n k r Z) = freeOp n k r (stateLap Z) := by
  have he : shiftState (freeOp n k r Z) = freeOp n k r ∘ shiftState Z :=
    funext (freeOp_shift hk Z r)
  have hh := @lap_map n (StateSpace n k) (StateSpace n k) _ (stateNormed n k)
    _ (stateNormed n k) (freeOp n k r) (shiftState Z) hz
  exact (congrArg (fun f : Pt n → StateSpace n k => PDE.laplacian f 0) he).trans hh

include hk in
theorem scaled_heat_deriv (hz : ContDiff ℝ (⊤ : ℕ∞) (shiftState Z))
    (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun r => freeOp n k (ε*r) Z) (ε • stateLap (freeOp n k (ε*t) Z)) t := by
  rw [freeOp_lap hk hz]
  exact @scale_deriv (StateSpace n k) _ (stateNormed n k)
    (fun s => freeOp n k s Z) _ ε t (freeOp_derivative hk hz (mul_pos hε ht))

end
end EAS.Mild
#print axioms EAS.Mild.stateLap_add
#print axioms EAS.Mild.map_orbit
#print axioms EAS.Mild.scale_deriv
#print axioms EAS.Mild.freeOp_orbit
#print axioms EAS.Mild.freeOp_lap
#print axioms EAS.Mild.scaled_heat_deriv