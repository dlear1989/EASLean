import EASD.MildForceLinear
open SobolevSpace.Approximation Filter
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
variable {n k m : ℕ}

open EAS.UniformTime
variable [NeZero n] {σ : ℝ} (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
  (hs : 0 < σ) (hd : σ < n)

def forceBounded (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < n) :
    DensitySpace n k →L[ℝ] VField n k →L[ℝ] Lp (Pt n) ∞ (volume : Measure (Pt n)) :=
  @LinearMap.mkContinuous₂ ℝ ℝ ℝ (DensitySpace n k) (VField n k) (Lp (Pt n) ∞ (volume : Measure (Pt n))) _ _ _ _ _ _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ _ (forceLinear hk0 hk hs hd)
    ((‖sobolevBoundedBaseCLM hk‖ * |∫ z : Pt n, nearKernel σ z| + 1) * 2)
    (fun R U => (force_exists hk0 hk hs hd R U).choose_spec.2.2)

include hk0 hk hs hd in
theorem force_range (R : DensitySpace n k) (U : VField n k) :
    ∃ F : VField n k, baseMap F = forceBounded hk0 hk hs hd R U :=
  ⟨(force_exists hk0 hk hs hd R U).choose,rfl⟩

/-- The actual singular alignment is a bounded bilinear map on the
mixed state, valued in the full homogeneous velocity graph. -/
def forceCLM (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < n) :
    DensitySpace n k →L[ℝ] VField n k →L[ℝ] VField n k :=
  @closedGraphBilinearLift (DensitySpace n k) (VField n k) (Lp (Pt n) ∞ (volume : Measure (Pt n))) (VField n k) _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ _ _ _ _ _ (forceBounded hk0 hk hs hd) baseMap
    velocity_base_injective (force_range hk0 hk hs hd)

theorem forceCLM_ae (R : DensitySpace n k) (U : VField n k) :
    ((forceCLM hk0 hk hs hd R U).val.1 : Pt n → Pt n) =ᵐ[volume]
      physicalAlignment σ (massClass R) U.val.1 := by
  have he : baseMap (forceCLM hk0 hk hs hd R U) = forceBounded hk0 hk hs hd R U :=
    @closedGraphBilinearLift_base (DensitySpace n k) (VField n k) (Lp (Pt n) ∞ (volume : Measure (Pt n))) (VField n k) _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ _ _ _ _ _ (forceBounded hk0 hk hs hd) baseMap velocity_base_injective (force_range hk0 hk hs hd) R U
  change (baseMap (forceCLM hk0 hk hs hd R U) : Pt n → Pt n) =ᵐ[volume] _
  rw [he]
  exact forceBase_ae hk0 hk hs hd R U

def stateForce (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < n) :
    StateSpace n k →L[ℝ] StateSpace n k →L[ℝ] VField n k :=
  (forceCLM hk0 hk hs hd).bilinearComp (ContinuousLinearMap.fst ℝ _ _)
    (ContinuousLinearMap.snd ℝ _ _)

end
end EAS.Mild
#print axioms EAS.Mild.forceBounded
#print axioms EAS.Mild.force_range
#print axioms EAS.Mild.forceCLM
#print axioms EAS.Mild.forceCLM_ae
#print axioms EAS.Mild.stateForce
