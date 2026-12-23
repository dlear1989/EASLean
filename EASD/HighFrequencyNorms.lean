import EASD.HighFrequencySobolev

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The multiplier estimate gives a quantitative L² Bessel bound, uniformly in
the derivative data. This is the norm estimate behind the high-frequency Hk
construction, rather than only its membership assertion. -/
theorem weighted_high_frequency_norm {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : Fin n → Lp ℂ 2 (volume : Measure (Point n)),
      ‖weightedHighFrequencyLp k g‖ ≤ B * ∑ j : Fin n, ‖g j‖ := by
  obtain ⟨B, hB, hcoef⟩ := weighted_coefficient_bound (n := n) k
  refine ⟨B, hB, fun g => ?_⟩
  have hmul (j : Fin n) : ‖(weightedCoefficientLp k j • g j : Lp ℂ 2 (volume : Measure (Point n)))‖ ≤ B * ‖g j‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (weightedCoefficientLp k j) (g j),
      (coefficients_memLp_top k j).2.coeFn_toLp] with ξ hξ hcoeff
    rw [hξ]
    simp only [smul_eq_mul, Pi.mul_apply, norm_mul]
    change weightedCoefficientLp k j ξ = weightedCoefficient k j ξ at hcoeff
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_right (hcoef j ξ) (norm_nonneg _)
  calc
    _ ≤ ∑ j : Fin n, ‖(weightedCoefficientLp k j • g j : Lp ℂ 2 (volume : Measure (Point n)))‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, B * ‖g j‖ := Finset.sum_le_sum fun j _ => hmul j
    _ = _ := (Finset.mul_sum _ _ _).symm


/-- The weighted Fourier representative of the true high part obeys the bound
by the original weak derivative norms, using L² Plancherel only on derivatives. -/
theorem high_part_weighted_bound {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Lp ℂ ⊤ (volume : Measure (Point n)))
      (v : Fin n → Lp ℂ 2 (volume : Measure (Point n))),
      (∀ j, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) →
      ∃ G : Lp ℂ 2 (volume : Measure (Point n)),
        TemperedDistribution.smulLeftCLM ℂ (fun ξ => (besselWeight k ξ : ℂ))
          (TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - (highCutoff ξ : ℂ))
            (𝓕 (u : 𝓢'(Point n, ℂ)))) = (G : 𝓢'(Point n, ℂ)) ∧
          ‖G‖ ≤ B * ∑ j : Fin n, ‖v j‖ := by
  obtain ⟨B, hB, hbound⟩ := weighted_high_frequency_norm (n := n) k
  refine ⟨B, hB, fun u v hv => ?_⟩
  refine ⟨weightedHighFrequencyLp k (fun j => 𝓕 (v j)), ?_, ?_⟩
  · rw [high_frequency_from_derivatives k u v hv, ← highFrequency_toTempered]
    exact highFrequency_weighted_identity k (fun j => 𝓕 (v j))
  · simpa only [Lp.norm_fourier_eq] using hbound (fun j => 𝓕 (v j))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.weighted_high_frequency_norm

#print axioms EAS.HomogeneousEmbedding.high_part_weighted_bound
