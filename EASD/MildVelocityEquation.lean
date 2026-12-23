import EASD.MildVelocityTerms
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


omit [NeZero n] in
theorem test_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X →L[ℝ] ℝ) (f : ℝ → X) (F D : X) (ε t A B C : ℝ)
    (h : HasDerivAt f (F + ε • D) t) (hF : M F = A - B) (hD : M D = C) :
    HasDerivAt (fun r => M (f r)) (-B + ε*C + A) t := by
  have hh := M.hasFDerivAt.comp_hasDerivAt t h
  have he : M (F + ε • D) = -B + ε*C + A := by
    rw [map_add,map_smul,hF,hD,smul_eq_mul]
    ring
  rw [← he]
  exact hh

theorem mollified_velocity_equation (Z : StateSpace n k)
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T (mollifyState μ hδ Z)) u)
    (ht : t ∈ Ioo (0:ℝ) T) :
    PhysicalVelocityPDE hk σ (fun s => (curve hT u s).2) (densityCurve hT u t) t ε := by
  have hc := shiftPath_smooth hT hk hk0 hs hd hε μ hδ Z hu
  let q := Classical.choice (spatial_of_orbit hk hc)
  let s := projIcc 0 T hT t
  intro l φ
  exact @test_deriv (StateSpace n k) _ (stateNormed n k) (testState n k l φ)
    (curve hT u) (curve hT (easSource hk0 hk hs hd μ u) t)
    (stateLap (curve hT u t)) ε t _ _ _ (mollified_strong hT hk hk0 hs hd hε μ hδ Z hu ht)
    (test_source hk hk0 hs hd μ hc q s l φ) (test_state_lap hk hc q s l φ)

end
end EAS.Mild
#print axioms EAS.Mild.test_deriv
#print axioms EAS.Mild.mollified_velocity_equation

