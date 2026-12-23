import EASD.IntervalFields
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

open scoped NNReal
variable {T : ℝ}

open EAS.DMirror
open scoped BoundedContinuousFunction
variable {d : ℕ} {σ : ℝ} {Z : StateSpace (d+1) (k+1)}
    (hk : ((d+1 : ℕ) : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < (d+1 : ℕ))
    (c : EulerPath σ Z T)

include hk hs hd
theorem EulerPath.scalar_force (j : Fin (d+1)) (a : t ∈ Icc (0:ℝ) T) (x : OriginSpace d) :
    (physicalAlignment σ (c.rho t) (c.vel t) x) j =
      AlignmentIntegrability.alignment σ (c.rho t) (fun y => (c.vel t y) j) x := by
  let l : OriginSpace d →L[ℝ] ℝ := EuclideanSpace.proj j
  obtain ⟨M,_,hm⟩ := c.rho_bounds hk
  have hi : Integrable (c.rho t) := (density_L1_representative _ _ (c.density ⟨t,a⟩)).1
  have he := (alignment_zero hs hd hi (fun y => (hm t a y).1)
    (c.spaceV t).continuous (c.speed t a) x).1
  change l (∫ y, alignmentIntegrand σ (c.rho t) (c.vel t) x y) = _
  rw [← l.integral_comp_comm he]
  apply integral_congr_ae
  filter_upwards with y
  rw [alignmentIntegrand,map_smul,smul_eq_mul,map_sub]
  change _ * ((c.vel t y) j - (c.vel t x) j) = _
  ring

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.scalar_force

