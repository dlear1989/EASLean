import EASD.HomogeneousParametrix

open MeasureTheory FourierTransform SobolevSpace.VectorValued
open scoped ENNReal SchwartzMap Distributions

namespace EAS.HomogeneousEmbedding

/-- The Fourier identity for a pure order-k weak derivative of an Lp input. -/
theorem pure_fourier_of_weak {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k : ℕ) (j : Fin n) (u : Lp ℂ p (volume : Measure (Point n)))
    (v : Lp ℂ 2 (volume : Measure (Point n)))
    (h : HasWeakDerivativeOn ⊤ (List.replicate k j) u v) :
    TemperedDistribution.smulLeftCLM ℂ (pureSymbol k j) (𝓕 (u : 𝓢'(Point n, ℂ))) =
      ((𝓕 v : Lp ℂ 2 (volume : Measure (Point n))) : 𝓢'(Point n, ℂ)) := by
  have hd := fourier_weak_derivative_mixed (List.replicate k j) u v h
  have heq : (fun ξ : Point n => ∏ i : Fin (List.replicate k j).length,
      (2 * Real.pi * Complex.I) * (ξ ((List.replicate k j).get i) : ℂ)) = pureSymbol k j := by
    funext ξ
    simp [pureSymbol, phase, List.get_eq_getElem, mul_pow]
  rw [heq] at hd
  exact hd

/-- High frequencies of the bounded input are genuinely reconstructed from its L²
pure weak derivatives. The input itself is never put in L². -/
theorem high_frequency_from_derivatives {n : ℕ} [NeZero n] (k : ℕ)
    (u : Lp ℂ ⊤ (volume : Measure (Point n)))
    (v : Fin n → Lp ℂ 2 (volume : Measure (Point n)))
    (h : ∀ j, HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) :
    TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - (highCutoff ξ : ℂ))
      (𝓕 (u : 𝓢'(Point n, ℂ))) =
      ∑ j : Fin n, TemperedDistribution.smulLeftCLM ℂ (coefficient k j)
        ((𝓕 (v j) : Lp ℂ 2 (volume : Measure (Point n))) : 𝓢'(Point n, ℂ)) := by
  rw [reconstruct_tempered]
  apply Finset.sum_congr rfl
  intro j _
  rw [pure_fourier_of_weak k j u (v j) (h j)]

end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.pure_fourier_of_weak
#print axioms EAS.HomogeneousEmbedding.high_frequency_from_derivatives
