import EASD.LifePCont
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
    {U B : ℝ} {C : ℝ → ℝ}

theorem variable_inc
    (hB : 0 ≤ B) (hC : ∀ t, 0 ≤ C t) (hcont : Continuous C)
    (hc : Continuous f.uncurry)
    (hb : ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖f t x‖ ≤ U)
    (hi : ∀ x y, ‖f 0 x - f 0 y‖ ≤ B*‖x-y‖)
    (hu : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hx : ∀ t ∈ Ioo (0:ℝ) T, Differentiable ℝ (f t))
    (ht : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun s => f s x) (D t x) t)
    (he : ∀ t ∈ Ioo (0:ℝ) T, ∀ z x,
      ‖material (incSpace f z) (incSpace D z) u t x‖ ≤ C t*‖z‖)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) (x y : Pt n) :
    ‖f a x - f a y‖ ≤ (B+accum C a)*‖x-y‖ := by
  let z := x-y
  have hj : Continuous (incSpace f z).uncurry :=
    (hc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hc
  have hs : ‖incSpace f z a y‖ ≤ B*‖z‖ + accum (fun t => C t*‖z‖) a := by
    refine variable_vector (D:=incSpace D z) (M:=U+U) (by positivity)
      (fun t => mul_nonneg (hC t) (norm_nonneg _)) (hcont.mul continuous_const) hj
      (fun t h r => (norm_sub_le _ _).trans (add_le_add (hb t h _) (hb t h _)))
      (fun r => ?_) hu
      (fun t h r => (inc_fderiv z (hx t h) r).differentiableAt)
      (fun t h r => (ht t h (r+z)).sub (ht t h r)) (fun t j => he t j z) a ha y
    simpa only [incSpace,add_sub_cancel_left] using hi (r+z) r
  simpa only [accum,intervalIntegral.integral_mul_const,incSpace,z,add_sub_cancel,add_mul] using hs

theorem variable_gradient
    (hB : 0 ≤ B) (hC : ∀ t, 0 ≤ C t) (hcont : Continuous C)
    (hc : Continuous f.uncurry)
    (hb : ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖f t x‖ ≤ U)
    (hi : ∀ x y, ‖f 0 x - f 0 y‖ ≤ B*‖x-y‖)
    (hu : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hx : ∀ t ∈ Ioo (0:ℝ) T, Differentiable ℝ (f t))
    (ht : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun s => f s x) (D t x) t)
    (he : ∀ t ∈ Ioo (0:ℝ) T, ∀ z x,
      ‖material (incSpace f z) (incSpace D z) u t x‖ ≤ C t*‖z‖)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) (y : Pt n) :
    ‖fderiv ℝ (f a) y‖ ≤ B+accum C a := by
  let K : ℝ≥0 := ⟨_,add_nonneg hB (accum_pos hC ha.1)⟩
  have hh : LipschitzWith K (f a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [dist_eq_norm,dist_eq_norm]
    exact variable_inc hB hC hcont hc hb hi hu hx ht he a ha x z
  exact norm_fderiv_le_of_lipschitz ℝ hh

end
end EAS.Mild
#print axioms EAS.Mild.variable_inc
#print axioms EAS.Mild.variable_gradient

