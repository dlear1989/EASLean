import EASD.ViscousLimitMaximum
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

variable {σ V M d : ℝ} {u v : Pt n → Pt n} {f g : Pt n → ℝ}
open Metric

theorem kernel_comparison (hs : 0 ≤ σ) (x y : Pt n)
    (F : Pt n → ℝ) (A : ℝ) (hf : 0 ≤ F y)
    (hb : ‖x-y‖ < 1 → F y ≤ A) :
    ‖x-y‖^(-σ) * F y ≤ A * nearKernel σ (x-y) + F y := by
  unfold nearKernel
  by_cases h : ‖x-y‖ < 1
  · rw [indicator_of_mem (mem_ball_zero_iff.mpr h)]
    exact (mul_le_mul_of_nonneg_left (hb h) (Real.rpow_nonneg (norm_nonneg _) _)).trans
      (by rw [mul_comm]; exact le_add_of_nonneg_right hf)
  rw [indicator_of_notMem (mt mem_ball_zero_iff.mp h),mul_zero,zero_add]
  exact mul_le_of_le_one_left hf (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt h) (neg_nonpos.mpr hs))

theorem force_difference (hs : 0 ≤ σ) (x y : Pt n)
    (hu : ∀ z, ‖u z‖ ≤ V) (hv : ∀ z, ‖v z‖ ≤ V)
    (hM : ∀ z, |f z| ≤ M) (_hd : 0 ≤ d)
    (hρ : ‖x-y‖ < 1 → |f y - g y| ≤ d)
    (hx : ‖u x - v x‖ ≤ d) (hy : ‖x-y‖ < 1 → ‖u y - v y‖ ≤ d)
    (D : ℝ) (hD : ‖u y - v y‖ ≤ D) :
    ‖alignmentIntegrand σ f u x y - alignmentIntegrand σ g v x y‖ ≤
      (2*V) * (d * nearKernel σ (x-y) + |f y - g y|) +
      (M*(d+d) * nearKernel σ (x-y) + |f y| * (D+d)) := by
  have hm := (abs_nonneg _).trans (hM y)
  let r := ‖x-y‖^(-σ)
  have hr : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) _
  have he : alignmentIntegrand σ f u x y - alignmentIntegrand σ g v x y =
      (r*(f y-g y)) • (v y-v x) + (r*f y) • ((u y-v y)-(u x-v x)) := by
    unfold alignmentIntegrand r
    simp only [mul_sub,sub_smul,smul_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hr,mul_comm]
    exact mul_le_mul (by linarith [norm_sub_le (v y) (v x),hv x,hv y])
      (kernel_comparison hs x y (fun z => |f z-g z|) d (abs_nonneg _) hρ)
      (mul_nonneg hr (abs_nonneg _)) (by linarith [hu x,norm_nonneg (u x)])
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hr,mul_assoc]
  have hb : ‖(u y-v y)-(u x-v x)‖ ≤ ‖u y-v y‖+d :=
    (norm_sub_le _ _).trans (add_le_add le_rfl hx)
  apply (kernel_comparison hs x y (fun z => |f z| * ‖(u z-v z)-(u x-v x)‖)
    (M*(d+d)) (by positivity) (fun h => mul_le_mul (hM y)
      (hb.trans (add_le_add (hy h) le_rfl)) (norm_nonneg _) hm)).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb.trans (add_le_add hD le_rfl)) (abs_nonneg _))

end
end EAS.Mild
#print axioms EAS.Mild.kernel_comparison
#print axioms EAS.Mild.force_difference

