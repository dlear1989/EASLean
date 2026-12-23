import EASD.MildAlignPath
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


theorem advected_eq_heat (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (q : Spatial u) (s : Icc (0:ℝ) T) (r : PosTime) :
    (advected hk (advectionLift hk (advection_regular hk))).op r (u s).2 (u s).2 =
      velocityHeat n k r.property (-(advectSource hk μ u s).2) := by
  have he : ⇑(baseMap (-(advectSource hk μ u s).2)) =ᵐ[volume]
      vectorAdvection (u s).2.val.1 (fun y => q.V y s) := by
    rw [map_neg]
    have h := (advectSource_ae hk μ hu q s).neg
    rw [neg_neg] at h
    exact (Lp.coeFn_neg _).trans h
  have hv := velocityHeat_base r.property (-(advectSource hk μ u s).2)
  have he' := heat_congr r.property he
  change gaussianFlow r.val (-(advectSource hk μ u s).2).val.1 = _ at he'
  rw [he'] at hv
  apply velocity_ext
  exact Lp.ext ((advected_physical hk (advection_regular hk) r (u s).2 (u s).2
    (fun y => q.V y s) ((eval_spatial q.smoothV s).of_le (by simp)) (q.repV s)).trans hv.symm)

def velocitySource (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (μ : Mollifier n) (u : Path (StateSpace n k) T) :=
  stateProduct (stateAlign hk0 hk hs hd) u u + advectSource hk μ u

theorem velocity_heat_eq (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (q : Spatial u) (s : Icc (0:ℝ) T) (r : PosTime) :
    alignmentHeat hk0 hk hs hd r.property (u s).1 (u s).2 -
      (advected hk (advectionLift hk (advection_regular hk))).op r (u s).2 (u s).2 =
      velocityHeat n k r.property (velocitySource hk0 hk hs hd μ u s).2 := by
  rw [advected_eq_heat hk μ hu q s r,map_neg,sub_neg_eq_add]
  exact (map_add (velocityHeat n k r.property)
    (forceCLM hk0 hk hs hd (u s).1 (u s).2) (advectSource hk μ u s).2).symm

end
end EAS.Mild
#print axioms EAS.Mild.advected_eq_heat
#print axioms EAS.Mild.velocitySource
#print axioms EAS.Mild.velocity_heat_eq

