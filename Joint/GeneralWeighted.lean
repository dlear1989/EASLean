import GeneralSymbols
open MeasureTheory FourierTransform SobolevSpace.Approximation
open scoped ENNReal SchwartzMap
namespace EAS.HomogeneousEmbedding
noncomputable section
variable {n : ℕ} [NeZero n]

/-- Quantitative H^k bound in the Bessel potential norm, with no L²
assumption on the undifferentiated datum. -/
theorem arbitrary_weighted_bound (χ : 𝓢(Point n, ℂ)) {r : ℝ} (hr : 0 < r)
    (hc : ∀ ξ, ‖ξ‖ < r → χ ξ = 1) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Lp ℂ ⊤ (volume : Measure (Point n)))
      (v : Fin n → Lp ℂ 2 (volume : Measure (Point n))),
      (∀ j, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) →
      ∃ G : Lp ℂ 2 (volume : Measure (Point n)),
        TemperedDistribution.smulLeftCLM ℂ (fun ξ => (besselWeight k ξ : ℂ))
          (TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - χ ξ)
            (𝓕 (u : 𝓢'(Point n, ℂ)))) = (G : 𝓢'(Point n, ℂ)) ∧
          ‖G‖ ≤ B * ∑ j : Fin n, ‖v j‖ := by
  obtain ⟨B,c,hB,ht,hb,he⟩ := arbitrary_symbols χ hr hc k
  refine ⟨B,hB,fun u v hv => ?_⟩
  let w (ξ : Point n) := (besselWeight k ξ : ℂ)
  have hw : w.HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (weight_temperate k)
  let a (j : Fin n) (ξ : Point n) := c j ξ * w ξ
  have ha (j : Fin n) (ξ : Point n) : ‖a j ξ‖ ≤ B := by
    unfold a
    rw [mul_comm]
    exact hb j ξ
  have hl (j : Fin n) : MemLp (a j) ∞ volume :=
    memLp_top_of_bound ((ht j).mul hw).1.continuous.aestronglyMeasurable B (ae_of_all _ (ha j))
  let C (j : Fin n) := (hl j).toLp (a j)
  let g (j : Fin n) := 𝓕 (v j)
  refine ⟨∑ j, C j • g j, ?_, ?_⟩
  · rw [he, map_sum]
    change _ = (Lp.toTemperedDistributionCLM ℂ volume 2) (∑ j, C j • g j)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pure_fourier_of_weak k j u (v j) (hv j)]
    change TemperedDistribution.smulLeftCLM ℂ w
      (TemperedDistribution.smulLeftCLM ℂ (c j) (g j : 𝓢'(Point n, ℂ))) =
      ((C j • g j : Lp ℂ 2 volume) : 𝓢'(Point n, ℂ))
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (ht j) hw]
    exact (Lp.toTemperedDistribution_smul_eq (show (a j).HasTemperateGrowth from (ht j).mul hw)
      (hl j) (g j)).symm
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Lp.norm_fourier_eq (v j)]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_lpSMul (r:=2) (C j) (g j), (hl j).coeFn_toLp] with ξ hξ heq
    rw [hξ]
    simp only [smul_eq_mul,Pi.mul_apply,norm_mul]
    change C j ξ = a j ξ at heq
    rw [heq]
    exact mul_le_mul_of_nonneg_right (ha j ξ) (norm_nonneg _)

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.arbitrary_weighted_bound
