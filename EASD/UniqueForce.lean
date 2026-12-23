import EASD.UniqueControl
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

variable [NeZero n] {σ K ε : ℝ} {ρ r : Pt n → ℝ} {u v : Pt n → Pt n}

def forceDiff (σ : ℝ) (ρ r : Pt n → ℝ) (u v : Pt n → Pt n) :=
  physicalAlignment σ ρ u - physicalAlignment σ r v

theorem force_diff_bounds (hs : 0 < σ) (hd : σ < n)
    (h : PairControl K ρ u) (g : PairControl K r v)
    (d : PairControl ε (ρ-r) (u-v)) (x y : Pt n) :
    ‖forceDiff σ ρ r u v x‖ ≤ forceConst n σ K * ε ∧
    ‖forceDiff σ ρ r u v x - forceDiff σ ρ r u v y‖ ≤
      forceConst n σ K * ε * ‖x-y‖ := by
  have he (z) := alignment_split hs hd h.int g.int h.rho g.rho
    h.lipschitz.continuous g.lipschitz.continuous h.vel g.vel z
  obtain ⟨ha,hb⟩ := cross_force hs hd d h x y
  obtain ⟨hc,hd'⟩ := cross_force hs hd g d x y
  unfold forceDiff
  rw [Pi.sub_apply,Pi.sub_apply,he x,he y]
  constructor
  · exact (norm_add_le _ _).trans ((add_le_add ha hc).trans
      (le_of_eq (by unfold forceConst; ring)))
  · rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add hb hd').trans
      (le_of_eq (by unfold forceConst; ring)))

end
end EAS.Mild
#print axioms EAS.Mild.force_diff_bounds

