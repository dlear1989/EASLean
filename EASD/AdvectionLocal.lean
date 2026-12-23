import EASD.AdvectionLift
import EASD.HeatDifference
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}

variable [NeZero n] (hk : (n : ℝ) < 2 * k)

variable {σ ε : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)

theorem local_of_advection_regular (h : AdvectionRegular hk) {M : ℝ} (hM : 0 ≤ M) :
    ∃ T : ℝ, ∃ ht : 0 < T, ∀ Z : StateSpace n k, ‖Z‖ ≤ M →
      ∃! u : Path (StateSpace n k) T, ‖u‖ ≤ 2*M ∧
        (mixedKernel hk0 hk hs hd (advected hk (advectionLift hk h)) hε).Solves
          ht.le (freePath hk ε T Z) u ∧ u ⟨0,le_rfl,ht.le⟩ = Z :=
  solution_of_advection hk hk0 hs hd hε (advectionLift hk h) hM

end
end EAS.Mild
#print axioms EAS.Mild.local_of_advection_regular