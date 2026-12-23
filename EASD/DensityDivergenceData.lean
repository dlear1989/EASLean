import EASD.DensityDivergenceEstimate
import EASD.VelocityTopEnergy

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The bounded class is supplied by the actual Hm density, without an extra
regularity hypothesis or a separately chosen physical density. -/
def densityBoundedClass {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (R : W^{m,2}(ℝ^n)) : Lp ℝ ∞ (volume : Measure (Point n)) :=
  (exists_bounded_density_class hm R).choose

theorem densityBoundedClass_ae {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (R : W^{m,2}(ℝ^n)) : baseRepresentative R =ᵐ[volume] densityBoundedClass hm R :=
  (exists_bounded_density_class hm R).choose_spec

/-- A finite-coordinate norm of the actual weak Jacobian. -/
def weakJacobianSize {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (U : EAS.MixedSobolev.VelocitySpace n (m + 1) (Point n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ‖homogeneousGradientBaseCLM hm i
    (EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj j) U)‖

theorem weakJacobianSize_nonneg {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (U : EAS.MixedSobolev.VelocitySpace n (m + 1) (Point n)) : 0 ≤ weakJacobianSize hm U := by
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem weakJacobianSize_coordinate {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (U : EAS.MixedSobolev.VelocitySpace n (m + 1) (Point n)) (i j : Fin n) :
    ‖homogeneousGradientBaseCLM hm i
      (EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj j) U)‖ ≤ weakJacobianSize hm U := by
  apply (Finset.single_le_sum (s := Finset.univ) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
  exact Finset.single_le_sum (s := Finset.univ)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)

set_option maxHeartbeats 800000 in
/-- Density-divergence estimate entirely in the manuscript's actual data spaces.
The finite-coordinate Jacobian and ordered-word top energy are explicit norm
conventions; no independent bounds or auxiliary density class are assumed. -/
theorem density_divergence_data_estimate {n m : ℕ} [NeZero n] (hm0 : 0 < m)
    (hm : (n : ℝ) < 2 * m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : EAS.MixedSobolev.DensitySpace n m)
      (U : EAS.MixedSobolev.VelocitySpace n (m + 1) (Point n)),
      ∃ Q : W^{m,2}(ℝ^n),
        baseRepresentative Q =ᵐ[volume] (fun x => EAS.MixedSobolev.densityBase 2 R.val.1 x *
          ∑ j : Fin n, (divergenceCoefficient hm U j).val.1 x) ∧
        ‖Q‖ ≤ C * (weakJacobianSize hm U * ‖R.val.1‖ +
          ‖densityBoundedClass hm (EAS.MixedSobolev.densityHGraphCLM R)‖ * EAS.MixedSobolev.topWordEnergy U) := by
  obtain ⟨C, hC, hbound⟩ := exists_density_divergence_Hm_estimate (n := n) hm0 hm
  refine ⟨C, hC, fun R U => ?_⟩
  have ht (a : Fin (m + 1) → Fin n) : ‖U.val.2 a‖ ≤ EAS.MixedSobolev.topWordEnergy U := by
    change ‖U.val.2 a‖ ≤ Real.sqrt (∑ b : Fin (m + 1) → Fin n, ‖U.val.2 b‖ ^ 2)
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (s := Finset.univ) (fun b _ => sq_nonneg ‖U.val.2 b‖) (Finset.mem_univ a)
  obtain ⟨Q, hq, hn⟩ := hbound (EAS.MixedSobolev.densityHGraphCLM R) _
    (densityBoundedClass_ae hm _) U (weakJacobianSize hm U) (EAS.MixedSobolev.topWordEnergy U)
    (weakJacobianSize_nonneg hm U) (Real.sqrt_nonneg _)
    (fun j => weakJacobianSize_coordinate hm U j j) ht
  refine ⟨Q, hq, ?_⟩
  simpa only [EAS.MixedSobolev.norm_densityHGraph] using hn

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.densityBoundedClass
#print axioms EAS.HomogeneousInterpolation.densityBoundedClass_ae
#print axioms EAS.HomogeneousInterpolation.weakJacobianSize
#print axioms EAS.HomogeneousInterpolation.weakJacobianSize_nonneg
#print axioms EAS.HomogeneousInterpolation.weakJacobianSize_coordinate
#print axioms EAS.HomogeneousInterpolation.density_divergence_data_estimate
