import EASD.MildScaledHeat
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

theorem heatSource_orbit (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (ε t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftState (heatSource hT hk ε t u)) := by
  rw [heatSource_shift]
  exact @map_orbit n (Path (StateSpace n k) T) (StateSpace n k) _
    (@pathNormed (StateSpace n k) _ (stateNormed n k) T) _
    (stateNormed n k) (heatSource hT hk ε t) (shiftPath u) hu

omit [NeZero n] in
theorem combine_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : ℝ → X) (x y z w : X) (ε t : ℝ) (hw : w = x+y)
    (hf : HasDerivAt f (ε • x) t) (hg : HasDerivAt g (z + ε • y) t) :
    HasDerivAt (fun r => f r + g r) (z + ε • w) t := by
  rw [hw,smul_add,add_left_comm]
  exact hf.add hg

theorem forced_heat_deriv (hz : ContDiff ℝ (⊤ : ℕ∞) (shiftState Z))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun r => freeOp n k (ε*r) Z + heatSource hT hk ε r u)
      (curve hT u t + ε • stateLap (freeOp n k (ε*t) Z + heatSource hT hk ε t u)) t := by
  have hw := stateLap_add (freeOp_orbit hk hz (ε*t)) (heatSource_orbit hT hk hu ε t)
  exact @combine_deriv (StateSpace n k) _ (stateNormed n k)
    (fun r => freeOp n k (ε*r) Z) (fun r => heatSource hT hk ε r u)
    _ _ _ _ ε t hw (scaled_heat_deriv hk hz hε ht) (heatSource_deriv hT hk hu hε ht)

omit [NeZero n] in
theorem deriv_local {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v f : ℝ → X) (z : X) (t T : ℝ) (ht : t ∈ Ioo (0:ℝ) T)
    (he : ∀ r ∈ Ioo (0:ℝ) T, v r = f r) (hd : HasDerivAt f z t) :
    HasDerivAt v z t := by
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact he r hr

theorem mild_to_strong {v : ℝ → StateSpace n k}
    (hz : ContDiff ℝ (⊤ : ℕ∞) (shiftState Z))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (hε : 0 < ε)
    (he : ∀ r ∈ Ioo (0:ℝ) T, v r = freeOp n k (ε*r) Z + heatSource hT hk ε r u)
    (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt v (curve hT u t + ε • stateLap (v t)) t := by
  rw [he t ht]
  exact @deriv_local (StateSpace n k) _ (stateNormed n k) v
    (fun r => freeOp n k (ε*r) Z + heatSource hT hk ε r u)
    _ t T ht he (forced_heat_deriv hT hk hz hu hε ht.1)

end
end EAS.Mild
#print axioms EAS.Mild.heatSource_orbit
#print axioms EAS.Mild.combine_deriv
#print axioms EAS.Mild.forced_heat_deriv
#print axioms EAS.Mild.deriv_local
#print axioms EAS.Mild.mild_to_strong