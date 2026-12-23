import EASD.HighFrequencyWeight

open MeasureTheory

namespace EAS.FrequencyDecomposition

/-- The actual weighted high-frequency energy is finite and controlled by the
homogeneous energy, even if the unweighted frequency representative is not in L². -/
theorem high_frequency_energy {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (k : ℕ) (χ : EuclideanSpace ℝ (Fin n) → ℝ) (hχcont : Continuous χ)
    {r B : ℝ} (hr : 0 < r) (hχ : ∀ ξ, |χ ξ| ≤ B)
    (hnear : ∀ ξ, ‖ξ‖ < r → χ ξ = 1)
    (g : EuclideanSpace ℝ (Fin n) → F) (hg : AEStronglyMeasurable g volume)
    (henergy : Integrable (fun ξ => ‖ξ‖ ^ (2 * k) * ‖g ξ‖ ^ 2) volume) :
    ∃ C : ℝ, 0 ≤ C ∧
      Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ k * |1 - χ ξ| ^ 2 * ‖g ξ‖ ^ 2) volume ∧
      (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ k * |1 - χ ξ| ^ 2 * ‖g ξ‖ ^ 2) ≤
        C * ∫ ξ, ‖ξ‖ ^ (2 * k) * ‖g ξ‖ ^ 2 := by
  obtain ⟨C, hC, hweight⟩ := high_frequency_weight k χ hr hχ hnear
  have hw : Continuous (fun ξ => (1 + ‖ξ‖ ^ 2) ^ k * |1 - χ ξ| ^ 2) := by fun_prop
  have hm : AEStronglyMeasurable
      (fun ξ => (1 + ‖ξ‖ ^ 2) ^ k * |1 - χ ξ| ^ 2 * ‖g ξ‖ ^ 2) volume :=
    hw.aestronglyMeasurable.mul ((continuous_pow 2).comp_aestronglyMeasurable hg.norm)
  have hbound (ξ : EuclideanSpace ℝ (Fin n)) :
      (1 + ‖ξ‖ ^ 2) ^ k * |1 - χ ξ| ^ 2 * ‖g ξ‖ ^ 2 ≤
        C * (‖ξ‖ ^ (2 * k) * ‖g ξ‖ ^ 2) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hweight ξ) (sq_nonneg ‖g ξ‖)
  have hint : Integrable
      (fun ξ => (1 + ‖ξ‖ ^ 2) ^ k * |1 - χ ξ| ^ 2 * ‖g ξ‖ ^ 2) volume := by
    apply (henergy.const_mul C).mono' hm
    exact ae_of_all _ fun ξ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbound ξ
  refine ⟨C, hC, hint, ?_⟩
  simpa only [integral_const_mul] using integral_mono hint (henergy.const_mul C) hbound

end EAS.FrequencyDecomposition

#print axioms EAS.FrequencyDecomposition.high_frequency_energy
