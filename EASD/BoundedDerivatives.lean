import EASD.HomogeneousUniform

open Real MeasureTheory FourierTransform VectorFourier
open scoped ENNReal Convolution SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Every derivative through the available Fourier moment order is globally
bounded. This applies to the actual high-frequency inverse transform. -/
theorem inverse_fourier_derivatives_bounded {n r : ℕ}
    (g : Lp ℂ 1 (volume : Measure (Point n)))
    (hmom : ∀ j ≤ r, Integrable (fun ξ : Point n => ‖ξ‖ ^ j * ‖g ξ‖)) :
    ∀ j ≤ r, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Point n,
      ‖iteratedFDeriv ℝ j (Lp.fourierTransformInv g : Point n → ℂ) x‖ ≤ C := by
  have hm (j : ℕ) (hj : j ≤ (r : ℕ∞)) :
      Integrable (fun ξ : Point n => ‖ξ‖ ^ j * ‖g (-ξ)‖) := by
    simpa only [Function.comp_def, norm_neg] using
      (hmom j (by exact_mod_cast hj)).comp_neg
  have hmeas : AEStronglyMeasurable (fun ξ : Point n => g (-ξ)) volume :=
    (Lp.aestronglyMeasurable g).comp_measurePreserving (Measure.measurePreserving_neg volume)
  intro j hj
  let G := fun ξ : Point n => fourierPowSMulRight (innerSL ℝ) (fun ξ => g (-ξ)) ξ j
  refine ⟨∫ ξ, ‖G ξ‖, integral_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro x
  rw [Lp.coe_fourierTransformInv, Real.fourierInv_eq_fourier_comp_neg,
    Real.iteratedFDeriv_fourier (N := (r : ℕ∞)) hm hmeas (by exact_mod_cast hj)]
  exact Real.norm_fourier_le_integral_norm G x

/-- A Schwartz convolution of a bounded field has bounded derivatives of every
finite order. The derivative data need no global integrability of the field. -/
theorem schwartz_convolution_derivatives_bounded {n : ℕ} {A F G : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (j : ℕ) (L : A →L[ℝ] F →L[ℝ] G) (K : 𝓢(Point n, A))
    (f : Lp F ⊤ (volume : Measure (Point n))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Point n,
      ‖iteratedFDeriv ℝ j (K ⋆[L, volume] f) x‖ ≤ C := by
  induction j generalizing A G with
  | zero =>
    refine ⟨‖L‖ * (∫ y, ‖K y‖) * ‖f‖, by positivity, ?_⟩
    intro x
    rw [norm_iteratedFDeriv_zero]
    exact EAS.FrequencyDecomposition.convolution_bound L K f x
  | succ j ih =>
    let D := SchwartzMap.fderivCLM ℝ (Point n) A K
    let L' : (Point n →L[ℝ] A) →L[ℝ] F →L[ℝ] Point n →L[ℝ] G :=
      ContinuousLinearMap.precompL (Point n) L
    obtain ⟨C, hC, hbound⟩ := ih L' D
    refine ⟨C, hC, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have hw := PDE.integrable_polynomialWeight_smul_of_memLp le_top (Lp.memLp f)
    rw [SchwartzMap.fderiv_convolution L K hw]
    exact hbound x

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.inverse_fourier_derivatives_bounded
#print axioms EAS.HomogeneousEmbedding.schwartz_convolution_derivatives_bounded
