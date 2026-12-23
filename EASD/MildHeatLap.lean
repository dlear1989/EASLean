import EASD.MildHeatSource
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

def pathLap (u : Path (StateSpace n k) T) := PDE.laplacian (shiftPath u) 0

omit [NeZero n] in
theorem pathLap_apply (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (s : Icc (0:ℝ) T) :
    pathLap u s = stateLap (u s) := by
  change (∑ i : Fin n, derivativePath u [i,i]) s =
    ∑ i : Fin n, iteratedPartialDeriv [i,i] (shiftState (u s)) 0
  rw [ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => derivativePath_apply hu [i,i] s

omit [NeZero n] in
theorem lap_map {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {f : Pt n → X}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    PDE.laplacian (L ∘ f) 0 = L (PDE.laplacian f 0) := by
  change (∑ i : Fin n, iteratedPartialDeriv [i,i] (L ∘ f) 0) =
    L (∑ i : Fin n, iteratedPartialDeriv [i,i] f 0)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => congrFun (map_partials L hf [i,i]) 0

omit [NeZero n] in
theorem commute_source {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (L : X →L[ℝ] X) (t : ℝ) (f g : ℝ → X) (hc : Continuous f) (he : ∀ s, L (f s) = g s) :
    L (∫ s in (0:ℝ)..t, f s) = ∫ s in (0:ℝ)..t, g s := by
  rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun s _ => he s

theorem heatSource_shift (u : Path (StateSpace n k) T) (ε t : ℝ) :
    shiftState (heatSource hT hk ε t u) = heatSource hT hk ε t ∘ shiftPath u := by
  funext a
  exact @commute_source (StateSpace n k) _ (stateNormed n k) (state_complete n k)
    (stateTranslation n k a) t (fun s => freeOp n k (ε * (t-s)) (curve hT u s))
    (fun s => freeOp n k (ε * (t-s)) (curve hT (shiftPath u a) s))
    (heat_source_cont hT hk u ε t) (fun s => freeOp_shift hk (curve hT u s) _ a)

theorem heatSource_lap (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (ε t : ℝ) :
    stateLap (heatSource hT hk ε t u) = heatSource hT hk ε t (pathLap u) := by
  refine (congrArg (fun f : Pt n → StateSpace n k => PDE.laplacian f 0)
    (heatSource_shift hT hk u ε t)).trans ?_
  have hh := @lap_map n (Path (StateSpace n k) T) (StateSpace n k) _
    (@pathNormed (StateSpace n k) _ (stateNormed n k) T) _
    (stateNormed n k) (heatSource hT hk ε t) (shiftPath u) hu
  exact hh

end
end EAS.Mild
#print axioms EAS.Mild.pathLap
#print axioms EAS.Mild.pathLap_apply
#print axioms EAS.Mild.lap_map
#print axioms EAS.Mild.commute_source
#print axioms EAS.Mild.heatSource_shift
#print axioms EAS.Mild.heatSource_lap