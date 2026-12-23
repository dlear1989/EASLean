import EASD.HomogeneousCoefficientBounds
import EASD.PureDerivativeReconstruction
import Mathlib.Analysis.Distribution.Sobolev

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The order-k Fourier weight is itself an admissible tempered multiplier. -/
theorem weight_temperate {n : ℕ} (k : ℕ) :
    (besselWeight (n := n) k).HasTemperateGrowth :=
  Function.hasTemperateGrowth_one_add_norm_sq_rpow (Point n) ((k : ℝ) / 2)

def weightedCoefficient {n : ℕ} (k : ℕ) (j : Fin n) (ξ : Point n) : ℂ :=
  (besselWeight k ξ : ℂ) * coefficient k j ξ

theorem weightedCoefficient_temperate {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    (weightedCoefficient k j).HasTemperateGrowth :=
  (Complex.ofRealCLM.hasTemperateGrowth.comp (weight_temperate k)).mul (coefficient_temperate k j)

/-- Both the coefficient and its weighted version are bounded multipliers on L². -/
theorem coefficients_memLp_top {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    MemLp (coefficient k j) ⊤ volume ∧ MemLp (weightedCoefficient k j) ⊤ volume := by
  obtain ⟨B, _, hB⟩ := weighted_coefficient_bound (n := n) k
  have hw (ξ : Point n) : 1 ≤ besselWeight k ξ := by
    exact Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg ‖ξ‖))
      (by positivity : 0 ≤ (k : ℝ) / 2)
  constructor
  · apply memLp_top_of_bound (coefficient_temperate k j).1.continuous.aestronglyMeasurable B
    apply ae_of_all
    intro ξ
    calc
      ‖coefficient k j ξ‖ ≤ besselWeight k ξ * ‖coefficient k j ξ‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (hw ξ)
      _ = ‖(besselWeight k ξ : ℂ) * coefficient k j ξ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((zero_le_one).trans (hw ξ))]
      _ ≤ B := hB j ξ
  · exact memLp_top_of_bound (weightedCoefficient_temperate k j).1.continuous.aestronglyMeasurable B
      (ae_of_all _ (hB j))

def coefficientLp {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    Lp ℂ ⊤ (volume : Measure (Point n)) :=
  (coefficients_memLp_top k j).1.toLp (coefficient k j)

def weightedCoefficientLp {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    Lp ℂ ⊤ (volume : Measure (Point n)) :=
  (coefficients_memLp_top k j).2.toLp (weightedCoefficient k j)

/-- The reconstructed high-frequency L² class from the derivative Fourier classes. -/
def highFrequencyLp {n : ℕ} [NeZero n] (k : ℕ)
    (g : Fin n → Lp ℂ 2 (volume : Measure (Point n))) : Lp ℂ 2 (volume : Measure (Point n)) :=
  ∑ j : Fin n, coefficientLp k j • g j

def weightedHighFrequencyLp {n : ℕ} [NeZero n] (k : ℕ)
    (g : Fin n → Lp ℂ 2 (volume : Measure (Point n))) : Lp ℂ 2 (volume : Measure (Point n)) :=
  ∑ j : Fin n, weightedCoefficientLp k j • g j

theorem highFrequency_toTempered {n : ℕ} [NeZero n] (k : ℕ)
    (g : Fin n → Lp ℂ 2 (volume : Measure (Point n))) :
    (highFrequencyLp k g : 𝓢'(Point n, ℂ)) =
      ∑ j : Fin n, TemperedDistribution.smulLeftCLM ℂ (coefficient k j) (g j : 𝓢'(Point n, ℂ)) := by
  change (Lp.toTemperedDistributionCLM ℂ volume 2) (∑ j : Fin n, coefficientLp k j • g j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact Lp.toTemperedDistribution_smul_eq (coefficient_temperate k j)
    (coefficients_memLp_top k j).1 (g j)

theorem weightedHighFrequency_toTempered {n : ℕ} [NeZero n] (k : ℕ)
    (g : Fin n → Lp ℂ 2 (volume : Measure (Point n))) :
    (weightedHighFrequencyLp k g : 𝓢'(Point n, ℂ)) =
      ∑ j : Fin n, TemperedDistribution.smulLeftCLM ℂ (weightedCoefficient k j) (g j : 𝓢'(Point n, ℂ)) := by
  change (Lp.toTemperedDistributionCLM ℂ volume 2) (∑ j : Fin n, weightedCoefficientLp k j • g j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact Lp.toTemperedDistribution_smul_eq (weightedCoefficient_temperate k j)
    (coefficients_memLp_top k j).2 (g j)

/-- The Bessel-weighted high-frequency distribution has the constructed L² representative. -/
theorem highFrequency_weighted_identity {n : ℕ} [NeZero n] (k : ℕ)
    (g : Fin n → Lp ℂ 2 (volume : Measure (Point n))) :
    TemperedDistribution.smulLeftCLM ℂ (fun ξ => (besselWeight k ξ : ℂ))
      (highFrequencyLp k g : 𝓢'(Point n, ℂ)) =
        (weightedHighFrequencyLp k g : 𝓢'(Point n, ℂ)) := by
  rw [highFrequency_toTempered, map_sum, weightedHighFrequency_toTempered]
  apply Finset.sum_congr rfl
  intro j _
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
    (g₂ := fun ξ : Point n => (besselWeight k ξ : ℂ)) (coefficient_temperate k j)
    (Complex.ofRealCLM.hasTemperateGrowth.comp (weight_temperate k))]
  have heq : coefficient k j * (fun ξ : Point n => (besselWeight k ξ : ℂ)) =
      weightedCoefficient k j := by
    funext ξ
    exact mul_comm _ _
  rw [heq]

/-- The actual reconstructed spatial high-frequency part belongs to Hk. -/
theorem highFrequency_memSobolev {n : ℕ} [NeZero n] (k : ℕ)
    (g : Fin n → Lp ℂ 2 (volume : Measure (Point n))) :
    TemperedDistribution.MemSobolev (k : ℝ) 2
      (𝓕⁻ (highFrequencyLp k g : 𝓢'(Point n, ℂ))) := by
  apply TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier.mpr
  refine ⟨weightedHighFrequencyLp k g, ?_⟩
  rw [fourier_fourierInv_eq]
  exact highFrequency_weighted_identity k g

/-- For the bounded original datum, its genuine high-frequency part is Hk. -/
theorem high_part_memSobolev {n : ℕ} [NeZero n] (k : ℕ)
    (u : Lp ℂ ⊤ (volume : Measure (Point n)))
    (v : Fin n → Lp ℂ 2 (volume : Measure (Point n)))
    (h : ∀ j, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) :
    TemperedDistribution.MemSobolev (k : ℝ) 2
      (𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - (highCutoff ξ : ℂ))
        (𝓕 (u : 𝓢'(Point n, ℂ))))) := by
  rw [high_frequency_from_derivatives k u v h, ← highFrequency_toTempered]
  exact highFrequency_memSobolev k (fun j => 𝓕 (v j))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.highFrequency_memSobolev
#print axioms EAS.HomogeneousEmbedding.high_part_memSobolev
