import EASD.MildHeatLap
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

omit [NeZero n] in
theorem curve_lap (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) :
    (fun s => stateLap (curve hT u s)) = curve hT (pathLap u) :=
  funext fun _ => (pathLap_apply hu _).symm

omit [NeZero n] in
theorem scalar_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ε t : ℝ) (f : ℝ → X) :
    (∫ s in (0:ℝ)..t, ε • f s) = ε • ∫ s in (0:ℝ)..t, f s :=
  intervalIntegral.integral_smul _ _

theorem heatSource_deriv (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun r => heatSource hT hk ε r u)
      (curve hT u t + ε • stateLap (heatSource hT hk ε t u)) t := by
  have hc : Continuous (fun s => stateLap (curve hT u s)) :=
    (curve_lap hT hu).symm ▸ curve_continuous hT (pathLap u)
  have hh := heat_duhamel_deriv hk (curve_continuous hT u)
    (fun s => smooth_at_time hu (projIcc 0 T hT s)) hc hε ht
  have he : (∫ s in (0:ℝ)..t, ε • freeOp n k (ε * (t-s)) (stateLap (curve hT u s))) =
      ε • stateLap (heatSource hT hk ε t u) := by
    refine (@scalar_integral (StateSpace n k) _ (stateNormed n k) ε t
      (fun s => freeOp n k (ε * (t-s)) (stateLap (curve hT u s)))).trans ?_
    apply congrArg (fun z : StateSpace n k => ε • z)
    refine Eq.trans ?_ (heatSource_lap hT hk hu ε t).symm
    rw [heatSource_apply]
    simp only [← pathLap_apply hu,curve]
    rfl
  rw [he] at hh
  exact hh

end
end EAS.Mild
#print axioms EAS.Mild.curve_lap
#print axioms EAS.Mild.scalar_integral
#print axioms EAS.Mild.heatSource_deriv