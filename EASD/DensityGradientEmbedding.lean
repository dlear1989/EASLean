import EASD.RegularizedDensityTameEnergy

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The selected bounded representative agrees with the continuous Sobolev
embedding operator, so its norm has a uniform operator bound. -/
theorem densityBoundedClass_eq_operator {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (S : W^{m,2}(ℝ^n)) : densityBoundedClass hm S = sobolevBoundedBaseCLM hm S := by
  apply Lp.ext
  exact (densityBoundedClass_ae hm S).symm.trans (sobolevBoundedBaseCLM_ae hm S).symm

/-- The weak density gradient is obtained by the bounded Sobolev embedding
of its true partial derivative, not by an extra boundedness assumption. -/
theorem densityGradientClass_eq_operator {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (S : W^{k+1,2}(ℝ^n)) (i : Fin n) :
    homogeneousGradientBaseCLM hk i (densityHomogeneousClass (by push_cast; linarith) S) =
      sobolevBoundedBaseCLM hk (partialDerivCLM i S) := by
  have he := sobolevGradientHomogeneousCLM_base (s := 0) hk (Nat.zero_le k) i S
  exact he.symm

/-- Hm, m>n/2+1, controls the exact bounded base and gradient classes that
appear in the temporal density estimate. -/
theorem density_gradient_embedding_bound {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : W^{k+1,2}(ℝ^n),
      densityGradientSize hk S + ‖densityBoundedClass (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) S‖ ≤ C * ‖S‖ := by
  have hm : (n : ℝ) < 2 * (k+1 : ℕ) := by push_cast; linarith
  let L : Fin n → W^{k+1,2}(ℝ^n) →L[ℝ] Lp ℝ ∞ (volume : Measure (Point n)) :=
    fun i => (sobolevBoundedBaseCLM hk).comp (partialDerivCLM i)
  refine ⟨(∑ i : Fin n, ‖L i‖) + ‖sobolevBoundedBaseCLM hm‖,
    add_nonneg (Finset.sum_nonneg (fun i _ => (L i).opNorm_nonneg)) (sobolevBoundedBaseCLM hm).opNorm_nonneg, fun S => ?_⟩
  have hg : densityGradientSize hk S ≤ (∑ i : Fin n, ‖L i‖) * ‖S‖ := by
    unfold densityGradientSize
    simp only [densityGradientClass_eq_operator]
    calc
      _ ≤ ∑ i : Fin n, ‖L i‖ * ‖S‖ := Finset.sum_le_sum (fun i _ => (L i).le_opNorm S)
      _ = _ := (Finset.sum_mul _ _ _).symm
  rw [densityBoundedClass_eq_operator]
  calc
    _ ≤ (∑ i : Fin n, ‖L i‖) * ‖S‖ + ‖sobolevBoundedBaseCLM hm‖ * ‖S‖ :=
      add_le_add hg ((sobolevBoundedBaseCLM hm).le_opNorm S)
    _ = _ := (add_mul _ _ _).symm

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityBoundedClass_eq_operator
#print axioms EAS.HomogeneousEmbedding.densityGradientClass_eq_operator
#print axioms EAS.HomogeneousEmbedding.density_gradient_embedding_bound
