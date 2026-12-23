import EASD.UniqueForce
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

variable {K ε : ℝ} {w v : Pt n → Pt n}

theorem transport_product (hK : 0 ≤ K)
    (hv : ∀ x, ‖fderiv ℝ v x‖ ≤ K)
    (hl : ∀ x y, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ K * ‖x-y‖)
    (hw : ∀ x, ‖w x‖ ≤ ε)
    (hd : ∀ x y, ‖w x - w y‖ ≤ ε * ‖x-y‖) (x y : Pt n) :
    ‖fderiv ℝ v x (w x)‖ ≤ K*ε ∧
    ‖fderiv ℝ v x (w x) - fderiv ℝ v y (w y)‖ ≤ 2*K*ε*‖x-y‖ := by
  constructor
  · exact ((fderiv ℝ v x).le_opNorm _).trans (mul_le_mul (hv x) (hw x) (norm_nonneg _) hK)
  have he : fderiv ℝ v x (w x) - fderiv ℝ v y (w y) =
      (fderiv ℝ v x - fderiv ℝ v y) (w x) + fderiv ℝ v y (w x - w y) := by
    rw [sub_apply,map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have ha := ((fderiv ℝ v x - fderiv ℝ v y).le_opNorm (w x)).trans
    (mul_le_mul (hl x y) (hw x) (norm_nonneg _) (by positivity))
  have hb := ((fderiv ℝ v y).le_opNorm (w x - w y)).trans
    (mul_le_mul (hv y) (hd x y) (norm_nonneg _) hK)
  exact (add_le_add ha hb).trans (le_of_eq (by ring))

variable {σ : ℝ} {ρ r : ℝ → Pt n → ℝ} {u b : ℝ → Pt n → Pt n}

theorem velocity_material (σ : ℝ) (ρ r : ℝ → Pt n → ℝ)
    (hu : Differentiable ℝ (u t)) (hb : Differentiable ℝ (b t)) (x : Pt n) :
    material (u-b) (velRate σ ρ u - velRate σ r b) u t x =
      forceDiff σ (ρ t) (r t) (u t) (b t) x -
      fderiv ℝ (b t) x ((u t - b t) x) := by
  unfold material forceDiff
  simp only [Pi.sub_apply,velRate]
  rw [((hu x).hasFDerivAt.sub (hb x).hasFDerivAt).fderiv,sub_apply,map_sub]
  abel

end
end EAS.Mild
#print axioms EAS.Mild.transport_product
#print axioms EAS.Mild.velocity_material

