import EASD.MildJointDerivatives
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
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

variable {F G : Rows n}

def primitiveRows (F G : Rows n) : Rows n :=
  fun a x t => F a x 0 + ∫ s in (0:ℝ)..t, G a x s

theorem primitive_time (F : Rows n) (h : SpatialRows G) (a : List (Fin n)) (x : Pt n) (t : ℝ) :
    HasDerivAt (primitiveRows F G a x) (G a x t) t := by
  have hc : Continuous (G a x) := (h.cont a).comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

theorem primitive_space (hf : SpatialRows F) (hg : SpatialRows G)
    (a : List (Fin n)) (x : Pt n) (t : ℝ) :
    HasFDerivAt (fun y => primitiveRows F G a y t)
      (spaceD F a x 0 + ∫ s in (0:ℝ)..t, spaceD G a x s) x := by
  refine (hf.diff a 0 x).hasFDerivAt.add ?_
  exact intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (f := G a) univ_mem (hg.cont a).continuousOn
    (fun s _ => (hg.diff a s).differentiableOn) (spaceD_cont hg a).continuousOn

theorem primitive_spatial (hf : SpatialRows F) (hg : SpatialRows G) :
    SpatialRows (primitiveRows F G) := by
  constructor
  · intro a
    have hc : Continuous (fun z : (Pt n × ℝ) × ℝ => G a z.1.1 z.2) :=
      (hg.cont a).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    exact ((hf.cont a).comp (continuous_fst.prodMk continuous_const)).add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun z : Pt n × ℝ => G a z.1) hc continuous_snd)
  · exact fun a s x => (primitive_space hf hg a x s).differentiableAt
  · intro a i x t
    have hc : Continuous (spaceD G a x) :=
      (spaceD_cont hg a).comp (continuous_const.prodMk continuous_id)
    rw [PDE.partialDeriv,(primitive_space hf hg a x t).fderiv,add_apply,
      ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
    exact congrArg₂ (· + ·) (hf.axis a i x 0)
      (intervalIntegral.integral_congr fun s _ => hg.axis a i x s)

end
end EAS.Mild
#print axioms EAS.Mild.primitiveRows
#print axioms EAS.Mild.primitive_time
#print axioms EAS.Mild.primitive_space
#print axioms EAS.Mild.primitive_spatial

