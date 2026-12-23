import EASD.HighFrequencySobolev
import EASD.LowPassConvolution

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The spatial-radius R cutoff on the Fourier side. -/
def scaledCutoff {n : ℕ} (R : ℝ) (ξ : Point n) : ℝ := highCutoff (R • ξ)

/-- The fixed parametrix re-used at frequency R*xi, with its homogeneous factor. -/
def scaledCoefficient {n : ℕ} (R : ℝ) (k : ℕ) (j : Fin n) (ξ : Point n) : ℂ :=
  (R : ℂ) ^ k * coefficient k j (R • ξ)

theorem dilation_temperate {n : ℕ} (R : ℝ) :
    (fun ξ : Point n => R • ξ).HasTemperateGrowth :=
  (R • ContinuousLinearMap.id ℝ (Point n)).hasTemperateGrowth

theorem scaledCutoff_temperate {n : ℕ} (R : ℝ) :
    (scaledCutoff (n := n) R).HasTemperateGrowth :=
  cutoff_temperate.comp (dilation_temperate R)

theorem scaledCoefficient_temperate {n : ℕ} [NeZero n] (R : ℝ) (k : ℕ) (j : Fin n) :
    (scaledCoefficient R k j).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const ((R : ℂ) ^ k)).mul
    ((coefficient_temperate k j).comp (dilation_temperate R))

theorem pureSymbol_dilation {n : ℕ} (R : ℝ) (k : ℕ) (j : Fin n) (ξ : Point n) :
    pureSymbol k j (R • ξ) = (R : ℂ) ^ k * pureSymbol k j ξ := by
  simp only [pureSymbol, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow]
  ring

/-- Reconstruction remains exact at every scale; it never divides by a coordinate. -/
theorem scaled_coefficient_identity {n : ℕ} [NeZero n] (R : ℝ) (k : ℕ) (ξ : Point n) :
    (∑ j : Fin n, scaledCoefficient R k j ξ * pureSymbol k j ξ) =
      1 - (scaledCutoff R ξ : ℂ) := by
  have h := coefficient_identity k (R • ξ)
  calc
    _ = ∑ j : Fin n, coefficient k j (R • ξ) * pureSymbol k j (R • ξ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pureSymbol_dilation]
      dsimp [scaledCoefficient]
      ring
    _ = _ := h

theorem besselWeight_dilation_mono {n : ℕ} {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (ξ : Point n) :
    besselWeight k ξ ≤ besselWeight k (R • ξ) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hx : ‖ξ‖ ≤ ‖R • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg hR0]
    exact le_mul_of_one_le_left (norm_nonneg ξ) hR
  apply Real.rpow_le_rpow (by positivity)
  · exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg ξ) hx 2)
  · positivity

/-- Weighted coefficients are bounded at each fixed radius. Their constants may
 depend on R: only the eventual endpoint derivative estimates need be uniform. -/
theorem scaled_weighted_coefficient_bound {n : ℕ} [NeZero n] {R : ℝ}
    (hR : 1 ≤ R) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : Fin n, ∀ ξ : Point n,
      ‖(besselWeight k ξ : ℂ) * scaledCoefficient R k j ξ‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := weighted_coefficient_bound (n := n) k
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  refine ⟨R ^ k * B, by positivity, fun j ξ => ?_⟩
  have hw (ζ : Point n) : 0 ≤ besselWeight k ζ := Real.rpow_nonneg (by positivity) _
  calc
    _ = R ^ k * (besselWeight k ξ * ‖coefficient k j (R • ξ)‖) := by
      simp only [scaledCoefficient, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hR0, Real.norm_of_nonneg (hw ξ)]
      ring
    _ ≤ R ^ k * (besselWeight k (R • ξ) * ‖coefficient k j (R • ξ)‖) := by
      gcongr
      exact besselWeight_dilation_mono hR k ξ
    _ = R ^ k * ‖(besselWeight k (R • ξ) : ℂ) * coefficient k j (R • ξ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw (R • ξ))]
    _ ≤ R ^ k * B := mul_le_mul_of_nonneg_left (hbound j (R • ξ)) (by positivity)

theorem scaled_reconstruct_tempered {n : ℕ} [NeZero n] (R : ℝ) (k : ℕ)
    (T : 𝓢'(Point n, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - (scaledCutoff R ξ : ℂ)) T =
      ∑ j : Fin n, TemperedDistribution.smulLeftCLM ℂ (scaledCoefficient R k j)
        (TemperedDistribution.smulLeftCLM ℂ (pureSymbol k j) T) := by
  have hsum : (fun ξ : Point n => ∑ j : Fin n, scaledCoefficient R k j ξ * pureSymbol k j ξ) =
      fun ξ => 1 - (scaledCutoff R ξ : ℂ) := funext (scaled_coefficient_identity R k)
  rw [← hsum]
  calc
    _ = ∑ j : Fin n, TemperedDistribution.smulLeftCLM ℂ
        (fun ξ => scaledCoefficient R k j ξ * pureSymbol k j ξ) T := by
      have hs := TemperedDistribution.smulLeftCLM_sum (F := ℂ)
        (s := Finset.univ)
        (g := fun j : Fin n => fun ξ : Point n => scaledCoefficient R k j ξ * pureSymbol k j ξ)
        (fun j _ => (scaledCoefficient_temperate R k j).mul (symbol_temperate k j))
      simpa only [sum_apply] using congrArg (fun L => L T) hs
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
        (symbol_temperate k j) (scaledCoefficient_temperate R k j)]
      exact congrArg (fun f : Point n → ℂ => TemperedDistribution.smulLeftCLM ℂ f T)
        (funext fun ξ => mul_comm (scaledCoefficient R k j ξ) (pureSymbol k j ξ))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.scaled_coefficient_identity
#print axioms EAS.HomogeneousEmbedding.scaled_weighted_coefficient_bound
#print axioms EAS.HomogeneousEmbedding.scaled_reconstruct_tempered
