import EASD.UniqueVector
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f D : ℝ → Pt n → E} {u : ℝ → Pt n → Pt n}
    {U V L C : ℝ}
def incSpace (f : ℝ → Pt n → E) (z : Pt n) (t : ℝ) (x : Pt n) := f t (x+z) - f t x
def material (f D : ℝ → Pt n → E) (u : ℝ → Pt n → Pt n) (t : ℝ) (x : Pt n) :=
  D t x + fderiv ℝ (f t) x (u t x)

theorem inc_fderiv (z : Pt n) (hx : Differentiable ℝ (f t)) (x : Pt n) :
    HasFDerivAt (incSpace f z t) (fderiv ℝ (f t) (x+z) - fderiv ℝ (f t) x) x := by
  have ha := (hx (x+z)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const z)
  simp at ha
  exact ha.sub (hx x).hasFDerivAt

theorem inc_material (z : Pt n) (hx : Differentiable ℝ (f t)) (x : Pt n)
    (hv : ‖fderiv ℝ (f t) (x+z)‖ ≤ V)
    (hu : ‖u t (x+z) - u t x‖ ≤ L*‖z‖)
    (hc : ‖material f D u t (x+z) - material f D u t x‖ ≤ C*‖z‖) :
    ‖material (incSpace f z) (incSpace D z) u t x‖ ≤ (C+V*L)*‖z‖ := by
  have he : material (incSpace f z) (incSpace D z) u t x =
      material f D u t (x+z) - material f D u t x -
      fderiv ℝ (f t) (x+z) (u t (x+z) - u t x) := by
    unfold material
    rw [(inc_fderiv z hx x).fderiv,sub_apply,map_sub]
    unfold incSpace
    abel
  rw [he,add_mul,mul_assoc]
  exact (norm_sub_le _ _).trans (add_le_add hc
    (((fderiv ℝ (f t) (x+z)).le_opNorm _).trans
      (mul_le_mul hv hu (norm_nonneg _) ((norm_nonneg _).trans hv))))

theorem inc_estimate 
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hL : 0 ≤ L)
    (hc : Continuous f.uncurry)
    (hb : ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖f t x‖ ≤ U)
    (hi : ∀ x, f 0 x = 0)
    (hu : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hx : ∀ t ∈ Ioo (0:ℝ) T, Differentiable ℝ (f t))
    (ht : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun s => f s x) (D t x) t)
    (hv : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖fderiv ℝ (f t) x‖ ≤ V)
    (hl : ∀ t ∈ Ioo (0:ℝ) T, ∀ x y, ‖u t x - u t y‖ ≤ L*‖x-y‖)
    (he : ∀ t ∈ Ioo (0:ℝ) T, ∀ x y,
      ‖material f D u t x - material f D u t y‖ ≤ C*‖x-y‖) (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) (x y : Pt n) :
    ‖f a x - f a y‖ ≤ ((C+V*L)*a)*‖x-y‖ := by
  let z := x-y
  have hj : Continuous (incSpace f z).uncurry :=
    (hc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hc
  have hs : ‖incSpace f z a y‖ ≤ 0 + ((C+V*L)*‖z‖)*a := by
    refine forced_vector (D:=incSpace D z) (M:=U+U) le_rfl (by positivity) hj
      (fun t h r => (norm_sub_le _ _).trans (add_le_add (hb t h _) (hb t h _)))
      (fun r => by simp [incSpace,hi]) hu
      (fun t h r => (inc_fderiv z (hx t h) r).differentiableAt)
      (fun t h r => (ht t h (r+z)).sub (ht t h r)) ?_ a ha y
    intro t h r
    apply inc_material z (hx t h) r (hv t h _)
    · simpa only [add_sub_cancel_left] using hl t h (r+z) r
    · simpa only [add_sub_cancel_left] using he t h (r+z) r
  simpa only [incSpace,z,add_sub_cancel,zero_add,mul_right_comm (C+V*L) ‖x-y‖ a] using hs

end
end EAS.Mild
#print axioms EAS.Mild.inc_fderiv
#print axioms EAS.Mild.inc_material
#print axioms EAS.Mild.inc_estimate

