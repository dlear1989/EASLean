import EASD.LowFrequencyPairing
import EASD.MixedTemperedDerivative
import PDE.DistributionTheory.TemperedDistribution.Convolution

open MeasureTheory FourierTransform EAS.MixedSobolev
open scoped ENNReal Convolution SchwartzMap Distributions

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The physical Schwartz low cutoff of bounded data has a bounded Lp class. -/
theorem lowCutoff_memLp {n : ℕ} (χ : 𝓢(Point n, ℂ))
    (u : Lp ℂ ∞ (volume : Measure (Point n))) :
    MemLp ((𝓕⁻ χ : 𝓢(Point n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) ∞ volume := by
  apply memLp_top_of_bound (low_part_uniform χ u).continuous.aestronglyMeasurable
    (‖ContinuousLinearMap.mul ℝ ℂ‖ * (∫ y, ‖(𝓕⁻ χ : 𝓢(Point n, ℂ)) y‖) * ‖u‖)
  exact ae_of_all _ (fun x => EAS.FrequencyDecomposition.convolution_bound
    (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ) u x)

/-- Canonical bounded representative of the physical low cutoff. -/
def lowCutoffClass {n : ℕ} (χ : 𝓢(Point n, ℂ))
    (u : Lp ℂ ∞ (volume : Measure (Point n))) : Lp ℂ ∞ (volume : Measure (Point n)) :=
  (lowCutoff_memLp χ u).toLp _

theorem lowCutoffClass_ae {n : ℕ} (χ : 𝓢(Point n, ℂ))
    (u : Lp ℂ ∞ (volume : Measure (Point n))) :
    (lowCutoffClass χ u : Point n → ℂ) =ᵐ[volume]
      (𝓕⁻ χ : 𝓢(Point n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u :=
  (lowCutoff_memLp χ u).coeFn_toLp

/-- The bounded physical cutoff is exactly the Fourier cutoff distribution. -/
theorem lowCutoffClass_distribution {n : ℕ} (χ : 𝓢(Point n, ℂ))
    (u : Lp ℂ ∞ (volume : Measure (Point n))) :
    (lowCutoffClass χ u : 𝓢'(Point n, ℂ)) =
      TemperedDistribution.convolutionSchwartzCLM (𝓕⁻ χ) (u : 𝓢'(Point n, ℂ)) := by
  ext φ
  simp only [TemperedDistribution.convolutionSchwartzCLM, ContinuousLinearMap.comp_apply,
    fourier_fourierInv_eq]
  change (lowCutoffClass χ u : 𝓢'(Point n, ℂ)) φ =
    (𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ χ (𝓕 (u : 𝓢'(Point n, ℂ))))) φ
  rw [low_part_pairing, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [lowCutoffClass_ae χ u] with x hx
  simp only [smul_eq_mul, hx]

/-- The physical low cutoff has its kernel L1 operator bound on LInfinity. -/
theorem lowCutoffClass_norm {n : ℕ} (χ : 𝓢(Point n, ℂ))
    (u : Lp ℂ ∞ (volume : Measure (Point n))) :
    ‖lowCutoffClass χ u‖ ≤
      ‖ContinuousLinearMap.mul ℝ ℂ‖ * (∫ y, ‖(𝓕⁻ χ : 𝓢(Point n, ℂ)) y‖) * ‖u‖ := by
  have hn : 0 ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ *
      (∫ y, ‖(𝓕⁻ χ : 𝓢(Point n, ℂ)) y‖) * ‖u‖ :=
    mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
      (integral_nonneg (fun _ => norm_nonneg _))) (norm_nonneg u)
  have hb : ∀ᵐ x ∂volume, ‖lowCutoffClass χ u x‖ ≤
      ‖ContinuousLinearMap.mul ℝ ℂ‖ * (∫ y, ‖(𝓕⁻ χ : 𝓢(Point n, ℂ)) y‖) * ‖u‖ := by
    filter_upwards [lowCutoffClass_ae χ u] with x hx
    rw [hx]
    exact EAS.FrequencyDecomposition.convolution_bound (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ) u x
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hb)).trans_eq (ENNReal.toReal_ofReal hn)

/-- The derivative falls on the ORIGINAL bounded weak derivative before the
cutoff. This is the cancellation needed to bound positive low-frequency
velocity derivatives by the gradient, rather than by velocity itself. -/
theorem lowCutoffClass_derivative {n : ℕ} (χ : 𝓢(Point n, ℂ)) (i : Fin n)
    (u g : Lp ℂ ∞ (volume : Measure (Point n)))
    (h : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ [i] u g) :
    LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ))
      (lowCutoffClass χ u : 𝓢'(Point n, ℂ)) =
        (lowCutoffClass χ g : 𝓢'(Point n, ℂ)) := by
  have hd : LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ))
      (u : 𝓢'(Point n, ℂ)) = (g : 𝓢'(Point n, ℂ)) := by
    simpa using tempered_derivative_of_weak [i] u g h
  rw [lowCutoffClass_distribution, TemperedDistribution.lineDerivOp_convolutionSchwartzCLM,
    hd, lowCutoffClass_distribution]

/-- The high cutoff gradient is the difference of the original gradient and
its low cutoff, with the required uniform gradient bound. -/
theorem highCutoffClass_derivative_bound {n : ℕ} (χ : 𝓢(Point n, ℂ)) (i : Fin n)
    (u g : Lp ℂ ∞ (volume : Measure (Point n)))
    (h : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ [i] u g) :
    ∃ q : Lp ℂ ∞ (volume : Measure (Point n)),
      LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ))
        ((u - lowCutoffClass χ u : Lp ℂ ∞ volume) : 𝓢'(Point n, ℂ)) =
          (q : 𝓢'(Point n, ℂ)) ∧
      ‖q‖ ≤ (1 + ‖ContinuousLinearMap.mul ℝ ℂ‖ *
        (∫ y, ‖(𝓕⁻ χ : 𝓢(Point n, ℂ)) y‖)) * ‖g‖ := by
  have hd : LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ))
      (u : 𝓢'(Point n, ℂ)) = (g : 𝓢'(Point n, ℂ)) := by
    simpa using tempered_derivative_of_weak [i] u g h
  refine ⟨g - lowCutoffClass χ g, ?_, ?_⟩
  · change (LineDeriv.lineDerivOpCLM ℂ 𝓢'(Point n, ℂ) (EuclideanSpace.single i (1 : ℝ)))
      ((Lp.toTemperedDistributionCLM ℂ volume ∞) (u - lowCutoffClass χ u)) =
        (Lp.toTemperedDistributionCLM ℂ volume ∞) (g - lowCutoffClass χ g)
    simp only [map_sub]
    change LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) (u : 𝓢'(Point n, ℂ)) -
      LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) (lowCutoffClass χ u : 𝓢'(Point n, ℂ)) =
        (g : 𝓢'(Point n, ℂ)) - (lowCutoffClass χ g : 𝓢'(Point n, ℂ))
    rw [hd, lowCutoffClass_derivative χ i u g h]
  · calc
      ‖g - lowCutoffClass χ g‖ ≤ ‖g‖ + ‖lowCutoffClass χ g‖ := norm_sub_le _ _
      _ ≤ ‖g‖ + ‖ContinuousLinearMap.mul ℝ ℂ‖ *
          (∫ y, ‖(𝓕⁻ χ : 𝓢(Point n, ℂ)) y‖) * ‖g‖ := add_le_add le_rfl (lowCutoffClass_norm χ g)
      _ = _ := by ring

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.lowCutoff_memLp
#print axioms EAS.HomogeneousEmbedding.lowCutoffClass
#print axioms EAS.HomogeneousEmbedding.lowCutoffClass_ae
#print axioms EAS.HomogeneousEmbedding.lowCutoffClass_distribution
#print axioms EAS.HomogeneousEmbedding.lowCutoffClass_derivative

#print axioms EAS.HomogeneousEmbedding.lowCutoffClass_norm
#print axioms EAS.HomogeneousEmbedding.highCutoffClass_derivative_bound
