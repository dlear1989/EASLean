import EASD.RegularizedDensityEquation

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The W1Infinity coefficient is extracted from the original homogeneous
velocity, with no global L2 assumption on that velocity. -/
def densityVelocityCoefficients {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (U : VelocitySpace n (m+1) (Point n)) (j : Fin n) : W^{1,∞}(ℝ^n) :=
  homogeneousSobolevCLM (by push_cast; linarith : (n : ℝ) < 2 * ((m+1 : ℕ) - (1 : ℝ)))
    (mapHomogeneous (EuclideanSpace.proj j) U)

/-- The coefficient base is the original component of velocity. -/
theorem densityVelocityCoefficients_base {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (U : VelocitySpace n (m+1) (Point n)) (j : Fin n) :
    wholeSpaceRowCLM ∞ ((densityVelocityCoefficients hm U j).val (baseIndex n 1)) =
      (mapHomogeneous (EuclideanSpace.proj j) U).val.1 := by
  have he : wkpBaseCoordinateCLM (densityVelocityCoefficients hm U j) =
      homogeneousBaseCLM (mapHomogeneous (EuclideanSpace.proj j) U) := by
    apply closedGraphInclusion_base
  apply Lp.ext
  have hb := homogeneousBaseCLM_ae (mapHomogeneous (EuclideanSpace.proj j) U)
  simp only [domainMeasure, Measure.restrict_univ] at hb
  exact (wholeSpaceRowCLM_ae ∞ _).trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun f : DerivLp n ∞ Set.univ => (f : Point n → ℝ)) he)).trans hb)

/-- Its derivative is the very same weak gradient used by the conmutator
and divergence estimates. -/
theorem densityVelocityCoefficients_deriv {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (U : VelocitySpace n (m+1) (Point n)) (i j : Fin n) :
    wholeSpaceRowCLM ∞ ((densityVelocityCoefficients hm U j).val (singleDerivIndex n i)) =
      homogeneousGradientBaseCLM hm i (mapHomogeneous (EuclideanSpace.proj j) U) := by
  rfl

/-- The diagonal coefficient sum of the energy estimate is controlled by the
original velocity's finite-coordinate Jacobian norm. -/
theorem densityVelocityCoefficients_div_bound {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (U : VelocitySpace n (m+1) (Point n)) :
    (∑ j : Fin n, ‖(densityVelocityCoefficients hm U j).val (singleDerivIndex n j)‖) ≤
      weakJacobianSize hm U := by
  calc
    _ = ∑ j : Fin n, ‖homogeneousGradientBaseCLM hm j (mapHomogeneous (EuclideanSpace.proj j) U)‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← densityVelocityCoefficients_deriv hm U j j]
      exact ((Lp.compMeasurePreservingₗᵢ ℝ id _).norm_map _).symm
    _ ≤ _ := by
      unfold weakJacobianSize
      apply Finset.sum_le_sum
      intro j _
      exact Finset.single_le_sum (s := Finset.univ)
        (fun (i : Fin n) _ => norm_nonneg (homogeneousGradientBaseCLM hm j (mapHomogeneous (EuclideanSpace.proj i) U)))
        (Finset.mem_univ j)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityVelocityCoefficients_base
#print axioms EAS.HomogeneousEmbedding.densityVelocityCoefficients_deriv
#print axioms EAS.HomogeneousEmbedding.densityVelocityCoefficients_div_bound
