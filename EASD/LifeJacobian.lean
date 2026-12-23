import EASD.LifeLowUniform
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

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

open SobolevSpace.GraphSpace.DifferenceQuotient
variable (c : EulerPath σ Z T)

omit [NeZero n] in
theorem jacobian_by_speed {v : Pt n → Pt n} {V : ℝ} {H : ℝ≥0}
    (hv : Differentiable ℝ v) (hd : LipschitzWith H (fderiv ℝ v))
    (hb : ∀ x, ‖v x‖ ≤ V) (x : Pt n) : ‖fderiv ℝ v x‖ ≤ 2*V+H := by
  have hp := (norm_nonneg _).trans (hb x)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  have h (y) (j : y ∈ Metric.closedBall x 1) :
      ‖fderiv ℝ v y - fderiv ℝ v x‖ ≤ (H:ℝ) := by
    rw [← dist_eq_norm]
    exact (hd.dist_le_mul y x).trans
      (mul_le_of_le_one_right H.coe_nonneg (Metric.mem_closedBall.mp j))
  have hj : x+w ∈ Metric.closedBall x 1 := by
    simp [Metric.mem_closedBall,dist_eq_norm,hw]
  have he := (convex_closedBall x (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hv z) h (Metric.mem_closedBall_self zero_le_one) hj
  rw [add_sub_cancel_left,hw,mul_one,norm_sub_rev] at he
  have ht := norm_le_norm_sub_add (fderiv ℝ v x w) (v (x+w)-v x)
  linarith only [ht,he,(norm_sub_le _ _).trans (add_le_add (hb (x+w)) (hb x))]

include hk hs hd
theorem EulerPath.G_bound (hp : NonnegativeData Z) (t : ℝ) :
    c.G t ≤ 2*‖Z.2.val.1‖+c.H t :=
  supSize_le (jacobian_by_speed (v:=c.V t) ((c.spaceV _).differentiable (by norm_num))
    (c.DV_lip hk t) (c.basic_bounds hk hs hd hp _ (projIcc 0 T c.positive.le t).property).2)

end
end EAS.Mild
#print axioms EAS.Mild.jacobian_by_speed
#print axioms EAS.Mild.EulerPath.G_bound

