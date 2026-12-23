import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

open Real MeasureTheory FourierTransform Filter

namespace EAS.FrequencyDecomposition

/-- The inverse Fourier transform of an L1 frequency datum is uniformly continuous
in every finite Euclidean dimension. -/
theorem inverse_fourier_uniform {n : ℕ}
    (g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    UniformContinuous (Lp.fourierTransformInv g : EuclideanSpace ℝ (Fin n) → ℂ) := by
  have hz : Tendsto (Lp.fourierTransform g : EuclideanSpace ℝ (Fin n) → ℂ)
      (cocompact (EuclideanSpace ℝ (Fin n))) (nhds 0) := by
    change Tendsto (fun w : EuclideanSpace ℝ (Fin n) =>
      ∫ v, Real.fourierChar (-inner ℝ v w) • g v) _ _
    exact tendsto_integral_exp_inner_smul_cocompact (g : EuclideanSpace ℝ (Fin n) → ℂ)
  have hu : UniformContinuous (Lp.fourierTransform g : EuclideanSpace ℝ (Fin n) → ℂ) :=
    (Lp.fourierTransform g).continuous.uniformContinuous_of_tendsto_cocompact hz
  have heq : (Lp.fourierTransformInv g : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun w => Lp.fourierTransform g (-w) := by
    funext w
    simp only [Lp.fourierTransformInv_apply, Lp.fourierTransform_apply]
    exact Real.fourierInv_eq_fourier_neg _ w
  rw [heq]
  exact hu.comp uniformContinuous_neg

/-- Real parts retain uniform continuity of the reconstructed representative. -/
theorem real_inverse_fourier_uniform {n : ℕ}
    (g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    UniformContinuous (fun x => (Lp.fourierTransformInv g x).re) :=
  Complex.reCLM.uniformContinuous.comp (inverse_fourier_uniform g)

end EAS.FrequencyDecomposition

#print axioms EAS.FrequencyDecomposition.inverse_fourier_uniform
