import EASD.MildHeatDuhamel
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

include hk in
theorem heat_source_cont (u : Path (StateSpace n k) T) (ε t : ℝ) :
    Continuous fun s => freeOp n k (ε * (t-s)) (curve hT u s) :=
  (freeOp_joint hk).comp ((continuous_const.mul
    (continuous_const.sub continuous_id)).prodMk (curve_continuous hT u))

def sourceMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hT : 0 ≤ T) (A : ℝ → X →L[ℝ] X)
    (hc : ∀ u : Path X T, Continuous fun s => A s (u (projIcc 0 T hT s)))
    (hb : ∀ s x, ‖A s x‖ ≤ ‖x‖) (t : ℝ) : Path X T →L[ℝ] X := by
  let f := fun u : Path X T => ∫ s in (0:ℝ)..t, A s (u (projIcc 0 T hT s))
  have ha (u v) : f (u+v) = f u + f v := by
    simp only [f,ContinuousMap.add_apply,map_add]
    exact intervalIntegral.integral_add ((hc u).intervalIntegrable _ _)
      ((hc v).intervalIntegrable _ _)
  have hs (r : ℝ) (u) : f (r • u) = r • f u := by
    simp only [f,ContinuousMap.smul_apply,map_smul,intervalIntegral.integral_smul]
  refine LinearMap.mkContinuous (⟨⟨f,ha⟩,hs⟩ : Path X T →ₗ[ℝ] X) |t-0| ?_
  intro u
  rw [mul_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
    (hb _ _).trans (u.norm_coe_le_norm _)

def heatSource (hT : 0 ≤ T) (hk : (n : ℝ) < 2 * k) (ε t : ℝ) :
    Path (StateSpace n k) T →L[ℝ] StateSpace n k :=
  @sourceMap T (StateSpace n k) _ (stateNormed n k) hT
    (fun s => freeOp n k (ε * (t-s))) (fun u => heat_source_cont hT hk u ε t)
    (fun _ z => freeOp_bound hk z _) t

theorem heatSource_apply (u : Path (StateSpace n k) T) (ε t : ℝ) :
    heatSource hT hk ε t u =
      ∫ s in (0:ℝ)..t, freeOp n k (ε * (t-s)) (curve hT u s) := rfl

end
end EAS.Mild
#print axioms EAS.Mild.heat_source_cont
#print axioms EAS.Mild.sourceMap
#print axioms EAS.Mild.heatSource
#print axioms EAS.Mild.heatSource_apply