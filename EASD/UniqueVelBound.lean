import EASD.UniqueVelRate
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

variable {σ K ε : ℝ} {ρ r : ℝ → Pt n → ℝ} {u v : ℝ → Pt n → Pt n}

theorem PairControl.deriv {a : Pt n → ℝ} {b : Pt n → Pt n}
    (h : PairControl K a b) (x : Pt n) : ‖fderiv ℝ b x‖ ≤ K :=
  norm_fderiv_le_of_lipschitz ℝ h.lipschitz

variable [NeZero n]

theorem velocity_material_bounds (hs : 0 < σ) (hd : σ < n)
    (hu : Differentiable ℝ (u t)) (hv : Differentiable ℝ (v t))
    (h : PairControl K (ρ t) (u t)) (g : PairControl K (r t) (v t))
    (d : PairControl ε (ρ t-r t) (u t-v t))
    (hl : ∀ x y, ‖fderiv ℝ (v t) x - fderiv ℝ (v t) y‖ ≤ K * ‖x-y‖)
    (x y : Pt n) :
    let F := material (u-v) (velRate σ ρ u - velRate σ r v) u t
    ‖F x‖ ≤ (forceConst n σ K + K)*ε ∧
    ‖F x - F y‖ ≤ (forceConst n σ K + 2*K)*ε*‖x-y‖ := by
  dsimp only
  rw [velocity_material σ ρ r hu hv,velocity_material σ ρ r hu hv]
  obtain ⟨ha,hb⟩ := force_diff_bounds hs hd h g d x y
  obtain ⟨hc,he⟩ := transport_product h.pos g.deriv hl d.vel d.lip x y
  constructor
  · rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add ha hc)
  · rw [sub_sub_sub_comm,add_mul,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hb he)

end
end EAS.Mild
#print axioms EAS.Mild.PairControl.deriv
#print axioms EAS.Mild.velocity_material_bounds

