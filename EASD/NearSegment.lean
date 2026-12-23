import EASD.NearIncrementParts
import EASD.AlignmentNearEnergy

open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}
open EAS.MixedSobolev
open scoped ENNReal

def axisD (u : Point n → ℝ) (i : Fin n) (x : Point n) :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

theorem axisD_cont {u : Point n → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) :
    Continuous (axisD u i) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem near_product_rule {φ u : Point n → ℝ} (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u)
    (y z : Point n) (i : Fin n) :
    axisD (fun w => φ (y+w) * (u y - u (y+w))) i z =
      axisD φ i (y+z) * (u y - u (y+z)) - φ (y+z) * axisD u i (y+z) := by
  have ht : HasFDerivAt (fun w => y+w) (ContinuousLinearMap.id ℝ (Point n)) z :=
    (hasFDerivAt_id z).const_add y
  have h := (((hφ.differentiable one_ne_zero (y+z)).hasFDerivAt.comp z ht).mul
    (((hu.differentiable one_ne_zero (y+z)).hasFDerivAt.comp z ht).const_sub (u y))).fderiv
  unfold axisD
  rw [show (fun w => φ (y+w) * (u y - u (y+w))) =
      (φ ∘ (fun w => y+w)) * (fun w => u y - (u ∘ (fun w => y+w)) w) from rfl, h]
  simp [smul_eq_mul]
  ring

def unitSeg := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)

theorem velocity_segment {u : Point n → ℝ} (hu : ContDiff ℝ 1 u) (x z : Point n) :
    u x - u (x-z) = ∑ l : Fin n, z l * ∫ t, axisD u l (x + -(t • z)) ∂unitSeg := by
  let c := fun t : ℝ => x + -(t • z)
  have hc : Continuous c := by unfold c; fun_prop
  have hd (t : ℝ) : HasDerivAt c (-z) t := by
    simpa [c] using (((hasDerivAt_id' t).smul_const z).neg.const_add x)
  have hq : Continuous (fun t => fderiv ℝ u (c t) (-z)) :=
    ((hu.continuous_fderiv one_ne_zero).comp hc).clm_apply continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := u ∘ c) (f' := fun t => fderiv ℝ u (c t) (-z))
    (fun t _ => (hu.differentiable one_ne_zero (c t)).hasFDerivAt.comp_hasDerivAt t (hd t))
    (hq.intervalIntegrable (0:ℝ) 1)
  have hz : (∑ i : Fin n, z i • EuclideanSpace.single i (1:ℝ)) = z := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z
  have hf (t : ℝ) : fderiv ℝ u (c t) (-z) = -(∑ i, z i * axisD u i (c t)) := by
    rw [map_neg]
    congr 1
    calc
      _ = fderiv ℝ u (c t) (∑ i, z i • EuclideanSpace.single i (1:ℝ)) := by rw [hz]
      _ = _ := by simp [map_sum, map_smul, axisD, smul_eq_mul]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at he
  simp_rw [hf] at he
  have hi (i : Fin n) : IntegrableOn (fun t => z i * axisD u i (c t)) (Icc (0:ℝ) 1) volume :=
    ((axisD_cont hu i).comp hc).continuousOn.integrableOn_Icc.const_mul _
  rw [integral_neg, integral_finsetSum Finset.univ (fun i _ => hi i)] at he
  simp only [integral_const_mul, Function.comp_apply, c, one_smul, zero_smul,
    sub_zero, ← sub_eq_add_neg] at he
  unfold unitSeg
  simp only [← sub_eq_add_neg]
  linarith only [he]

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.axisD_cont
#print axioms EAS.HomogeneousInterpolation.near_product_rule
#print axioms EAS.HomogeneousInterpolation.velocity_segment
