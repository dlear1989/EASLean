import EASD.HomogeneousGraphMollification
import PDE.Analysis.Distribution.Schwartz.KernelConvolution
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory
open scoped ENNReal NNReal Convolution SchwartzMap

namespace EAS.FrequencyDecomposition
noncomputable section

/-- A Schwartz convolution of a bounded field is bounded, without L² of the field. -/
theorem convolution_bound {n : ℕ} {A F G : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : A →L[ℝ] F →L[ℝ] G) (K : 𝓢(EAS.MixedSobolev.Point n, A))
    (f : Lp F ⊤ (volume : Measure (EAS.MixedSobolev.Point n))) (x : EAS.MixedSobolev.Point n) :
    ‖(K ⋆[L, volume] f) x‖ ≤ ‖L‖ * (∫ y, ‖K y‖) * ‖f‖ := by
  have hshift : ∀ᵐ y ∂volume, ‖f (x - y)‖ ≤ ‖f‖ :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      (p := fun z : EAS.MixedSobolev.Point n => ‖f z‖ ≤ ‖f‖)
      (EAS.MixedSobolev.base_ae_bound f)
  have hk : Integrable (fun y => ‖K y‖) volume := K.integrable.norm
  have hbound : ∀ᵐ y ∂volume,
      ‖L (K y) (f (x - y))‖ ≤ ‖L‖ * ‖K y‖ * ‖f‖ := by
    filter_upwards [hshift] with y hy
    have hn : 0 ≤ ‖L‖ * ‖K y‖ :=
      mul_nonneg (ContinuousLinearMap.opNorm_nonneg L) (norm_nonneg (K y))
    exact (L.le_opNorm₂ (K y) (f (x - y))).trans (mul_le_mul_of_nonneg_left hy hn)
  have h := norm_integral_le_of_norm_le ((hk.const_mul ‖L‖).mul_const ‖f‖) hbound
  simpa only [MeasureTheory.convolution_def, integral_mul_const, integral_const_mul] using h

/-- The low-frequency Schwartz convolution is globally Lipschitz, hence uniformly
continuous. This is the low-frequency half of the manuscript's decomposition. -/
theorem schwartz_convolution_uniform {n : ℕ} {A F G : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : A →L[ℝ] F →L[ℝ] G) (K : 𝓢(EAS.MixedSobolev.Point n, A))
    (f : Lp F ⊤ (volume : Measure (EAS.MixedSobolev.Point n))) :
    UniformContinuous (K ⋆[L, volume] f) := by
  have hw := PDE.integrable_polynomialWeight_smul_of_memLp le_top (Lp.memLp f)
  let : NormedAddCommGroup (EAS.MixedSobolev.Point n →L[ℝ] A) := inferInstance
  let : NormedSpace ℝ (EAS.MixedSobolev.Point n →L[ℝ] A) := inferInstance
  let : NormedAddCommGroup (F →L[ℝ] EAS.MixedSobolev.Point n →L[ℝ] G) := inferInstance
  let : NormedSpace ℝ (F →L[ℝ] EAS.MixedSobolev.Point n →L[ℝ] G) := inferInstance
  let D := SchwartzMap.fderivCLM ℝ (EAS.MixedSobolev.Point n) A K
  let L' : (EAS.MixedSobolev.Point n →L[ℝ] A) →L[ℝ] F →L[ℝ] EAS.MixedSobolev.Point n →L[ℝ] G :=
    ContinuousLinearMap.precompL (EAS.MixedSobolev.Point n) L
  let C : ℝ≥0 := ⟨‖L'‖ * (∫ y, ‖D y‖) * ‖f‖,
    mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
      (integral_nonneg fun y => ContinuousLinearMap.opNorm_nonneg (D y))) (norm_nonneg f)⟩
  have hD (x : EAS.MixedSobolev.Point n) : ‖fderiv ℝ (K ⋆[L, volume] f) x‖ ≤ C := by
    rw [SchwartzMap.fderiv_convolution L K hw]
    exact convolution_bound L' D f x
  have hLip := lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (SchwartzMap.differentiable_convolution L K hw) (C := C) fun x => by
      exact_mod_cast hD x
  exact hLip.uniformContinuous

end
end EAS.FrequencyDecomposition

#print axioms EAS.FrequencyDecomposition.schwartz_convolution_uniform
