import EASD.MildMerge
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


def easSource (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (μ : Mollifier n) (u : Path (StateSpace n k) T) :=
  mergePath (densitySource hk u) (velocitySource hk0 hk hs hd μ u)

theorem easSource_orbit (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath (easSource hk0 hk hs hd μ u)) :=
  merge_orbit (densitySource_orbit hk hu)
    (add_orbit (alignment_orbit hk hk0 hs hd hu) (advectSource_orbit hk μ hu))

omit [NeZero n] in
theorem heat_pair (ht : 0 < t) (R : DensitySpace n k) (U : VField n k) :
    freeOp n k t (R,U) = (densityHeat n k ht R,velocityHeat n k ht U) := by
  rw [freeOp_apply]
  simp only [freeDensity,freeVelocity,dite_eq_left ht]

theorem easSource_eq (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (q : Spatial u) : SourceFor hk0 hk hs hd hε u (easSource hk0 hk hs hd μ u) := by
  intro s r hr
  have he := mixedKernel_apply hk0 hk hs hd
    (advected hk (advectionLift hk (advection_regular hk))) hε hr (u s) (u s)
  have ht := mul_pos hε hr
  have hD := density_div_eq hk ht hu s
  have hV := velocity_heat_eq hk hk0 hs hd μ hu q s ⟨ε*r,ht⟩
  have hm := heat_pair ht (densitySource hk u s).1 (velocitySource hk0 hk hs hd μ u s).2
  have hR := congrArg Prod.fst (heat_pair ht (densitySource hk u s).1 (densitySource hk u s).2)
  exact he.trans ((Prod.ext (hD.trans hR) hV).trans hm.symm)

theorem mollified_strong (Z : StateSpace n k)
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T (mollifyState μ hδ Z)) u)
    (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (curve hT u)
      (curve hT (easSource hk0 hk hs hd μ u) t + ε • stateLap (curve hT u t)) t := by
  have hc := shiftPath_smooth hT hk hk0 hs hd hε μ hδ Z hu
  exact viscous_strong hT hk hk0 hs hd hε μ hδ Z hu
    (easSource_eq hk hk0 hs hd hε μ hc (Classical.choice (spatial_of_orbit hk hc)))
    (easSource_orbit hk hk0 hs hd μ hc) ht

end
end EAS.Mild
#print axioms EAS.Mild.easSource
#print axioms EAS.Mild.easSource_orbit
#print axioms EAS.Mild.heat_pair
#print axioms EAS.Mild.easSource_eq
#print axioms EAS.Mild.mollified_strong

