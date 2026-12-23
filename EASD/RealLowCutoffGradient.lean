import EASD.BoundedTemperedWeak
import EASD.SchwartzLowGraph
import EASD.HomogeneousGradientOperator

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.HomogeneousInterpolation
open scoped ENNReal Convolution SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Smooth real physical representative of a Fourier cutoff. -/
def realLowCutoff {n : ℕ} (χ : 𝓢(Point n, ℂ))
    (u : Lp ℂ ∞ (volume : Measure (Point n))) : Point n → ℝ :=
  fun x => (((𝓕⁻ χ : 𝓢(Point n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) x).re

theorem realLowCutoff_smooth {n : ℕ} (χ : 𝓢(Point n, ℂ))
    (u : Lp ℂ ∞ (volume : Measure (Point n))) :
    ContDiff ℝ (⊤ : ℕ∞) (realLowCutoff χ u) :=
  Complex.reCLM.contDiff.comp (SchwartzMap.contDiff_convolution
    (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ)
    (PDE.integrable_polynomialWeight_smul_of_memLp le_top (Lp.memLp u)))

/-- The classical derivative of the smooth real cutoff equals the physical
cutoff applied to the original bounded weak derivative, everywhere. -/
theorem realLowCutoff_partial {n : ℕ} (χ : 𝓢(Point n, ℂ)) (i : Fin n)
    (u g : Lp ℂ ∞ (volume : Measure (Point n)))
    (h : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ [i] u g) :
    PDE.partialDeriv i (realLowCutoff χ u) = realLowCutoff χ g := by
  have hw := (lowCutoffClass_weak χ i u g h).1
  have heq (v : Lp ℂ ∞ (volume : Measure (Point n))) :
      (fun x => (lowCutoffClass χ v x).re) =ᵐ[domainMeasure n Set.univ] realLowCutoff χ v := by
    rw [domainMeasure, Measure.restrict_univ]
    filter_upwards [lowCutoffClass_ae χ v] with x hx
    exact congrArg Complex.re hx
  have hb := heq u
  have hg := heq g
  have hc := hasWeakDerivativeOn_iteratedPartialDeriv (Ω := Set.univ) (realLowCutoff_smooth χ u) [i]
  have he : PDE.partialDeriv i (realLowCutoff χ u) =ᵐ[volume] realLowCutoff χ g := by
    simpa only [domainMeasure, Measure.restrict_univ, PDE.iteratedPartialDeriv] using
      hc.unique_ae isOpen_univ (hw.congr_ae hb hg)
  exact Measure.eq_of_ae_eq he
    (PDE.contDiff_top_iteratedPartialDeriv (realLowCutoff_smooth χ u) [i]).continuous
    (realLowCutoff_smooth χ g).continuous

/-- Uniform derivative constants for a fixed Schwartz kernel, with the input
LInfinity norm factored out. This is stronger than mere boundedness for each input. -/
theorem schwartz_convolution_derivative_operator_bound {n : ℕ} {A F G : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (j : ℕ) (L : A →L[ℝ] F →L[ℝ] G) (K : 𝓢(Point n, A)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Lp F ∞ (volume : Measure (Point n))) (x : Point n),
      ‖iteratedFDeriv ℝ j (K ⋆[L, volume] f) x‖ ≤ C * ‖f‖ := by
  induction j generalizing A G with
  | zero =>
    refine ⟨‖L‖ * (∫ y, ‖K y‖), mul_nonneg (ContinuousLinearMap.opNorm_nonneg L)
      (integral_nonneg (fun _ => norm_nonneg _)), fun f x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact EAS.FrequencyDecomposition.convolution_bound L K f x
  | succ j ih =>
    let D := SchwartzMap.fderivCLM ℝ (Point n) A K
    let L' := ContinuousLinearMap.precompL (Point n) L
    obtain ⟨C, hC, hbound⟩ := ih L' D
    refine ⟨C, hC, fun f x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    rw [SchwartzMap.fderiv_convolution L K
      (PDE.integrable_polynomialWeight_smul_of_memLp le_top (Lp.memLp f))]
    exact hbound f x

/-- Every further derivative of the cutoff gradient is controlled by the
original gradient norm, uniformly in the field and the spatial point. -/
theorem realLowCutoff_gradient_word_bound {n : ℕ} (χ : 𝓢(Point n, ℂ)) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u g : Lp ℂ ∞ (volume : Measure (Point n))) (i : Fin n),
      SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ [i] u g →
      ∀ (α : List (Fin n)), α.length = r → ∀ x,
        ‖PDE.iteratedPartialDeriv α (PDE.partialDeriv i (realLowCutoff χ u)) x‖ ≤ C * ‖g‖ := by
  obtain ⟨C, hC, hb⟩ := schwartz_convolution_derivative_operator_bound r
    (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ)
  refine ⟨‖Complex.reCLM‖ * C, mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hC,
    fun u g i hi α hα x => ?_⟩
  rw [realLowCutoff_partial χ i u g hi]
  have hs := SchwartzMap.contDiff_convolution (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ)
    (PDE.integrable_polynomialWeight_smul_of_memLp le_top (Lp.memLp g))
  calc
    _ ≤ ‖iteratedFDeriv ℝ α.length (realLowCutoff χ g) x‖ :=
      PDE.norm_iteratedPartialDeriv_le_norm_iteratedFDeriv α
        ((realLowCutoff_smooth χ g).contDiffAt.of_le (by simp))
    _ ≤ ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ α.length
        ((𝓕⁻ χ : 𝓢(Point n, ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) x‖ :=
      Complex.reCLM.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp)
    _ ≤ ‖Complex.reCLM‖ * (C * ‖g‖) := mul_le_mul_of_nonneg_left
      (by rw [hα]; exact hb g x) (ContinuousLinearMap.opNorm_nonneg _)
    _ = _ := by ring

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.realLowCutoff_partial
#print axioms EAS.HomogeneousEmbedding.schwartz_convolution_derivative_operator_bound
#print axioms EAS.HomogeneousEmbedding.realLowCutoff_gradient_word_bound
